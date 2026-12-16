// Body/term checker: types inferred through a body to a fixpoint; only the last pass reports.

import { catalogueEntry } from '../../core/catalogue.js';
import { CODES } from '../../core/errors.js';
import { KEYWORDS } from '../../core/syntax.js';
import { refPathText, textOf } from '../../core/text.js';
import { isNumber, keyOf, typeName } from '../../core/value.js';
import { functionArityError, invalidFunctionArgs, recordConstraint } from './function-args.js';
import {
  bindPattern, checkMember, comprMisparse, groundTermUnifies, objectType, patternType, reportInvalid, resetShadow, shadowMap,
} from './patterns.js';
import { isFunctionRef, nodeAt, packageType, refType, shadowBody } from './refs.js';
import {
  ANY, BOOLEAN, DECLARED, STRING, arrayOfType, elementType, keyType, narrow, objectOfType,
  NEVER, eqOverlaps, setOfType, typeKey, unionOf, unifies,
} from './types.js';

export const writtenKey = (value) => (isNumber(value) ? `n:${value.text}` : keyOf(value));
/** A rule set's arity: its first definition's, else its default's, else 0 (a non-function rule). */
export const ruleArity = (ruleSet) => ruleSet?.rules[0]?.args?.length ?? ruleSet?.default?.args?.length ?? 0;

const IDENT_SEG = /^[A-Za-z_][A-Za-z0-9_]*$/;
const KEYWORD_SET = new Set(KEYWORDS);
export function functionName(fn) {
  if (fn.kind !== 'Ref' || fn.head.kind !== 'Var') return fn.text ?? '';
  let name = fn.head.name;
  for (const seg of fn.path) {
    if (seg.kind === 'Scalar' && typeof seg.value === 'string'
      && IDENT_SEG.test(seg.value) && !KEYWORD_SET.has(seg.value)) {
      name += `.${seg.value}`;
    } else if (seg.kind === 'Scalar') {
      name += `[${textOf(seg.value)}]`;
    } else if (seg.kind === 'Call') {
      name += `[${seg.target?.name ?? seg.fn?.text ?? ''}(${seg.args.map((a) => a.text).join(', ')})]`;
    } else {
      return fn.text ?? name;
    }
  }
  return name;
}
const snapshot = (env) => [...env].map(([name, t]) => `${name}:${typeKey(t)}`).sort().join('|');
export class Checker {
  constructor(program, ruleTypes, functionArgTypes = new Map()) {
    this.program = program;
    this.ruleTypes = ruleTypes;
    this.functionArgTypes = functionArgTypes;
    this.argConstraints = null; // per definition: argument variable -> fixed type, null while untyped
    this.errors = []; this.collect = false; this.inQuery = false;
    this.reported = new Map(); // node -> messages already reported for that very node
    this.badTerms = new Set(); this.ownBad = new Set(); // ownBad: errored itself, type any
    this.packageTypes = new Map();
    this.shadow = null; // declared name -> captured outer type, inside a comprehension
    this.firstConstraints = null; // argument variable -> first fixed type
  }
  report(message, node) {
    if (node?.kind === 'Call') this.ownBad.add(node);
    if (!this.collect) return;
    const seen = this.reported.get(node) ?? new Set();
    if (seen.has(message)) return;
    seen.add(message);
    this.reported.set(node, seen);
    this.errors.push({ code: CODES.type, message });
  }
  matchError(term, args, mark) {
    const before = this.errors.length;
    this.report('match error', term);
    if (this.errors.length > before && !this.inQuery && !(term.infix && args[0].kind === 'Ref')) this.errors.splice(mark, 0, this.errors.pop());
  }
  hasBad(term) {
    if (term === null || term === undefined || typeof term !== 'object') return false;
    if (this.badTerms.has(term)) return true;
    const children = term.args ?? term.items ?? term.entries?.flat() ?? term.path ?? [];
    return children.some((child) => this.hasBad(child)) || this.hasBad(term.head);
  }
  bindVar(env, name, type) {
    const old = env.get(name);
    env.set(name, old === undefined ? type : narrow(old, type));
  }
  recordConstraint(term, wanted) { recordConstraint(this, term, wanted); }

  patternType(term, env) { return patternType(this, term, env); }
  objectType(term, env, pattern) { return objectType(this, term, env, pattern); }
  bindPattern(term, type, env, declare = false) { bindPattern(this, term, type, env, declare); }

  packageType(node) { return packageType(this, node); }
  nodeAt(path) { return nodeAt(this, path); }
  refType(term, env) { return refType(this, term, env); }

  specialCall(name, term, env, top) {
    const args = term.args;
    if (name === 'assign' && args.length === 2) {
      const valueType = this.typeOf(args[1], env, false);
      const composite = ['ArrayTerm', 'SetTerm', 'ObjectTerm'].includes(args[0].kind);
      this.recordConstraint(args[1], composite ? this.patternType(args[0], env) : ANY);
      this.bindPattern(args[0], valueType, env, this.shadow !== null);
      return BOOLEAN;
    }
    if (name === 'eq' && args.length === 2) {
      const mark = this.errors.length;
      const left = this.typeOf(args[0], env, false);
      const right = this.typeOf(args[1], env, false);
      if (!eqOverlaps(left, right)) {
        this.matchError(term, args, mark);
      }
      this.recordConstraint(args[0], right);
      this.recordConstraint(args[1], left);
      this.bindPattern(args[0], right, env);
      this.bindPattern(args[1], left, env);
      return BOOLEAN;
    }
    const member = checkMember(this, name, term, env, top);
    if (member !== null) return member;
    for (const arg of args) this.typeOf(arg, env, false);
    this.report(name === 'eq' && args.length > 2 ? 'eq: too many arguments' : `${name}: arity mismatch`, term);
    return BOOLEAN;
  }

  builtinCall(name, term, env, top) {
    const entry = catalogueEntry(name);
    const args = term.args;
    const hasOutput = args.length === entry.arity + 1 && top;
    const mark = this.errors.length;
    const argTypes = args.slice(0, entry.arity).map((arg) => this.typeOf(arg, env, false));
    if (args.length !== entry.arity && !hasOutput) {
      for (const arg of args.slice(entry.arity)) this.typeOf(arg, env, false);
      this.report(`${name}: arity mismatch`, term);
      return entry.decl.result;
    }
    const equalTop = name === 'equal' && top && !this.inQuery && args.length === 2;
    if (equalTop) {
      this.recordConstraint(args[0], argTypes[1]);
      this.recordConstraint(args[1], argTypes[0]);
    } else {
      args.slice(0, entry.arity).forEach((arg, i) => this.recordConstraint(arg, entry.decl.args[i]));
    }
    let invalid = !equalTop && argTypes.some((have, i) => !unifies(have, entry.decl.args[i])
      || !groundTermUnifies(args[i], entry.decl.args[i]));
    if (equalTop && !eqOverlaps(argTypes[0], argTypes[1])) this.matchError(term, args, mark);
    if (hasOutput) {
      const output = args[entry.arity];
      this.recordConstraint(output, entry.decl.result);
      if (!eqOverlaps(this.patternType(output, env), entry.decl.result, true)
        || !groundTermUnifies(output, entry.decl.result)) invalid = true;
      this.bindPattern(output, entry.decl.result, env);
    }
    if (invalid) reportInvalid(this, name, term, mark);
    return entry.decl.result;
  }

  functionCall(term, env, top) {
    const { path } = term.target;
    const node = this.nodeAt(path);
    const arity = ruleArity(node?.rules ?? null);
    const result = node === undefined ? ANY : (this.ruleTypes.get(node) ?? ANY);
    const args = term.args;
    const hasOutput = args.length === arity + 1 && top;
    const argTypes = args.slice(0, arity).map((arg) => this.typeOf(arg, env, false));
    const wanted = node === undefined ? [] : (this.functionArgTypes.get(node) ?? []);
    if (args.length !== arity && !hasOutput) {
      return functionArityError(this, term, env, args, arity, path, result);
    }
    args.slice(0, arity).forEach((arg, i) => this.recordConstraint(arg, wanted[i]));
    if (invalidFunctionArgs(this, args, argTypes, wanted)) {
      this.report(`${refPathText(path)}: invalid argument(s)`, term);
    }
    if (hasOutput) this.bindFunctionOutput(term, env, arity, result, path);
    return result;
  }

  bindFunctionOutput(term, env, arity, result, path) {
    const output = term.args[arity];
    this.recordConstraint(output, result);
    if (!eqOverlaps(this.patternType(output, env), result, true)
      || !groundTermUnifies(output, result)) {
      this.report(`${refPathText(path)}: invalid argument(s)`, term);
    }
    this.bindPattern(output, result, env);
  }

  callTypeInner(term, env, top) {
    for (const seg of term.fn.path ?? []) if (seg.kind !== 'Scalar' && (term.target !== null || catalogueEntry(functionName(term.fn)) !== undefined)) this.typeOf(seg, env, false);
    const { target } = term;
    if (target === null) {
      const name = functionName(term.fn);
      if (catalogueEntry(name) !== undefined) {
        return ['assign', 'eq', 'internal.member_2', 'internal.member_3'].includes(name)
          ? this.specialCall(name, term, env, top)
          : this.builtinCall(name, term, env, top);
      }
      for (const arg of term.args) this.typeOf(arg, env, false);
      this.report(`undefined function ${name}`, term);
      return ANY;
    }
    if (target.kind === 'function') return this.functionCall(term, env, top);
    if (['assign', 'eq', 'internal.member_2', 'internal.member_3'].includes(target.name)) {
      return this.specialCall(target.name, term, env, top);
    }
    return this.builtinCall(target.name, term, env, top);
  }

  callType(term, env, top) {
    const before = this.errors.length;
    const type = this.callTypeInner(term, env, top);
    if (this.errors.length > before || term.args.some((arg) => this.badTerms.has(arg))) {
      this.badTerms.add(term);
    }
    // Own-error poison: x := count(1) makes x any; count(count(1)) stays a number.
    return this.ownBad.has(term) ? ANY : type;
  }

  comprType(term, env) {
    const inner = new Map(env);
    const constraints = this.argConstraints;
    const shadow = this.shadow;
    this.argConstraints = null;
    this.shadow = shadowMap(term.body, env);
    this.checkBody(term.body, inner);
    this.argConstraints = constraints;
    this.shadow = shadow;
    if (term.kind === 'ArrayCompr') return arrayOfType(this.typeOf(term.term, inner, false));
    if (term.kind === 'SetCompr') return setOfType(this.typeOf(term.term, inner, false));
    return objectOfType(this.typeOf(term.key, inner, false), this.typeOf(term.value, inner, false));
  }

  typeOf(term, env, top) {
    switch (term.kind) {
      case 'Scalar': return { kind: typeName(term.value) };
      case 'Var': return env.get(term.name) ?? ANY;
      case 'Ref': return this.refType(term, env);
      case 'Call': return this.callType(term, env, top);
      case 'ArrayTerm':
        if (comprMisparse(this, term, env)) return arrayOfType(ANY);
        return { kind: 'array', static: term.items.map((item) => this.typeOf(item, env, false)), dynamic: null };
      case 'SetTerm':
        if (comprMisparse(this, term, env)) return setOfType(ANY);
        return term.items.length === 0 ? { kind: 'set', of: NEVER, direct: true } : setOfType(unionOf(term.items.map((item) => this.typeOf(item, env, false))));
      case 'ObjectTerm': return this.objectType(term, env, false);
      case 'ArrayCompr':
      case 'SetCompr':
      case 'ObjectCompr': return this.comprType(term, env);
      case 'Template':
        for (const part of term.parts) if (typeof part !== 'string') this.typeOf(part, env, false);
        return STRING;
      default: return ANY;
    }
  }

  literal(lit, env) {
    const inner = lit.negated ? new Map(env) : env;
    switch (lit.kind) {
      case 'Expr': this.typeOf(lit.term, inner, true); break;
      case 'Some': for (const v of lit.vars) inner.set(v.name, DECLARED); break;
      case 'SomeIn': {
        this.recordConstraint(lit.domain, ANY);
        const domain = this.typeOf(lit.domain, inner, false);
        if (lit.key !== null) this.bindPattern(lit.key, keyType(domain), inner, this.shadow !== null);
        this.bindPattern(lit.value, elementType(domain), inner, this.shadow !== null);
        break;
      }
      case 'Every':
        this.recordConstraint(lit.domain, ANY); this.typeOf(lit.domain, inner, false);
        shadowBody(this, lit.body, inner); break;
      case 'And':
      case 'Or': shadowBody(this, lit.left, inner); shadowBody(this, lit.right, inner); break;
      default: break;
    }
    for (const modifier of lit.with ?? []) {
      for (const seg of modifier.target.path ?? []) if (seg.kind !== 'Scalar') this.typeOf(seg, env, false);
      if (!isFunctionRef(this, modifier.value)) this.typeOf(modifier.value, env, false);
    }
  }

  checkBody(body, env) {
    const working = new Map(env);
    const collect = this.collect;
    this.collect = false;
    const passes = Math.max(3, body.length + 2);
    const resetConstraints = () => {
      if (this.argConstraints !== null) for (const k of this.argConstraints.keys()) this.argConstraints.set(k, null);
      if (this.firstConstraints !== null) this.firstConstraints.clear();
    };
    for (let pass = 0; pass < passes; pass++) {
      resetShadow(this.shadow, working);
      const before = snapshot(working);
      resetConstraints();
      for (const lit of body) this.literal(lit, working);
      if (snapshot(working) === before) break;
    }
    this.collect = collect;
    if (collect) {
      resetShadow(this.shadow, working);
      resetConstraints();
      for (const lit of body) this.literal(lit, working);
    }
    for (const [name, type] of working) {
      if (this.shadow?.has(name)) env.set(name, type); else this.bindVar(env, name, type);
    }
  }
}
