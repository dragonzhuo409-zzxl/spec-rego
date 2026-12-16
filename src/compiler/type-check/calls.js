// The call check of L035-type-check's `functions` stage, as OPA's checkUndefinedFuncs: a call of an
// undefined function, and a call with the wrong number of arguments -- including a call of a complete,
// set or object rule, which has arity 0, so an argument is an arity error, not an undefined function.
// A nested call has its output appended (OPA's generated expression), so it must give exactly the
// arity; a top call may give the output itself. Calling a non-function rule as a statement (f(1))
// or nested with no argument (x := f()) passes here and the types stage refuses it as undefined.

import { catalogueEntry } from '../../core/catalogue.js';
import { CODES } from '../../core/errors.js';
import { refPathText } from '../../core/text.js';
import { functionName, ruleArity, writtenKey } from './checker.js';

// The rule set a call's function ref names exactly, if any: data.test.f where f is a rule (OPA's
// GetArity). A complete, set or object rule has arity 0, so calling it with an argument is an arity
// error, not an undefined function; calling it as a statement (f(1), where the argument could be the
// output) or nested with none (x := f()) passes this stage and the types stage refuses it as undefined.
function exactRuleSet(program, fn) {
  if (fn.kind !== 'Ref' || fn.head.kind !== 'Var' || fn.head.name !== 'data') return null;
  if (!fn.path.every((seg) => seg.kind === 'Scalar')) return null;
  let node = program.tree;
  for (const seg of fn.path) {
    if (node === undefined) return null;
    node = node.children.get(writtenKey(seg.value));
  }
  return node?.rules ?? null;
}

const arityError = (name, arity, given) => `function ${name} has arity ${arity}, got ${given} ${given === 1 ? 'argument' : 'arguments'}`;

// A call resolved to a function rule: only its arity can be wrong here.
function functionCallError(program, node, given, fits, inQuery) {
  const arity = ruleArity(exactRuleSet(program, node.fn));
  if (fits(arity)) return null;
  const name = refPathText(node.target.path);
  return inQuery ? `${name}: arity mismatch` : arityError(name, arity, given);
}

// A call resolved to nothing: a builtin by name passes, a rule it names exactly is an arity
// error when called with the wrong count, anything else is an undefined function.
function unresolvedCallError(program, node, given, fits) {
  if (catalogueEntry(functionName(node.fn)) !== undefined) return null;
  const ruleSet = exactRuleSet(program, node.fn);
  if (ruleSet === null) return `undefined function ${functionName(node.fn)}`;
  const arity = ruleArity(ruleSet);
  if (fits(arity)) return null;
  return arityError(refPathText(node.fn.path.map((seg) => seg.value)), arity, given);
}

function callError(program, node, top, inQuery) {
  const given = node.args.length;
  // A nested call has its output appended (OPA's generated expression), so it must give exactly the
  // arity; a top call may give the output itself, arity or arity + 1.
  const fits = (arity) => (top ? (given === arity || given === arity + 1) : given === arity);
  if (node.target?.kind === 'builtin') {
    const entry = catalogueEntry(node.target.name);
    return entry !== undefined && !fits(entry.arity) ? `${node.target.name}: arity mismatch` : null;
  }
  if (node.target?.kind === 'function') return functionCallError(program, node, given, fits, inQuery);
  return unresolvedCallError(program, node, given, fits);
}

function visitCall(program, term, top, errors, inQuery) {
  const message = callError(program, term, top, inQuery);
  // In a module a call error precedes its arguments; in the query it follows them
  // (foo(bar(1)) and data.test.p(bar(1), 2) for a complete p report bar first).
  // An undefined function's name is reported whole: a call in one of its segments
  // (data.lib[foo(1)].f) is not also reported of its own.
  const outerFirst = !inQuery;
  if (outerFirst && message !== null) errors.push({ code: CODES.type, message });
  if (message === null || !message.startsWith('undefined function')) {
    visitTerm(program, term.fn, false, errors, inQuery);
  }
  for (const arg of term.args) visitTerm(program, arg, false, errors, inQuery);
  if (!outerFirst && message !== null) errors.push({ code: CODES.type, message });
}

function visitTerm(program, term, top, errors, inQuery = false) {
  if (term === null || term === undefined) return;
  switch (term.kind) {
    case 'Call': visitCall(program, term, top, errors, inQuery); break;
    case 'Ref':
      visitTerm(program, term.head, false, errors, inQuery);
      for (const seg of term.path) visitTerm(program, seg, false, errors, inQuery);
      break;
    case 'ArrayTerm':
    case 'SetTerm':
      for (const item of term.items) visitTerm(program, item, false, errors, inQuery);
      break;
    case 'ObjectTerm':
      for (const [key, value] of term.entries) {
        visitTerm(program, key, false, errors, inQuery);
        visitTerm(program, value, false, errors, inQuery);
      }
      break;
    case 'ArrayCompr':
    case 'SetCompr':
      visitTerm(program, term.term, false, errors, inQuery);
      visitBody(program, term.body, errors, inQuery);
      break;
    case 'ObjectCompr':
      visitTerm(program, term.key, false, errors, inQuery);
      visitTerm(program, term.value, false, errors, inQuery);
      visitBody(program, term.body, errors, inQuery);
      break;
    case 'Template':
      for (const part of term.parts) if (typeof part !== 'string') visitTerm(program, part, false, errors, inQuery);
      break;
    default: break;
  }
}

function visitBody(program, body, errors, inQuery = false) {
  for (const lit of body) {
    switch (lit.kind) {
      case 'Expr': visitTerm(program, lit.term, true, errors, inQuery); break;
      case 'SomeIn':
        visitTerm(program, lit.key, false, errors, inQuery);
        visitTerm(program, lit.value, false, errors, inQuery);
        visitTerm(program, lit.domain, false, errors, inQuery);
        break;
      case 'Every':
        visitTerm(program, lit.key, false, errors, inQuery);
        visitTerm(program, lit.value, false, errors, inQuery);
        visitTerm(program, lit.domain, false, errors, inQuery);
        visitBody(program, lit.body, errors, inQuery);
        break;
      case 'And':
      case 'Or':
        visitBody(program, lit.left, errors, inQuery);
        visitBody(program, lit.right, errors, inQuery);
        break;
      default: break;
    }
    for (const modifier of lit.with ?? []) {
      visitTerm(program, modifier.target, false, errors, inQuery);
      visitTerm(program, modifier.value, false, errors, inQuery);
    }
  }
}

function visitRule(program, rule, errors) {
  for (const seg of rule.ref.path) visitTerm(program, seg, false, errors);
  for (const arg of rule.args ?? []) visitTerm(program, arg, false, errors);
  // An object rule's key is its head's last segment (cloned apart by resolve): visit it once.
  if (!(rule.kind === 'object' && rule.ref.path.length > 0)) visitTerm(program, rule.key, false, errors);
  visitTerm(program, rule.value, false, errors);
  visitBody(program, rule.body, errors);
  if (rule.else !== null) visitRule(program, rule.else, errors);
}

/** Every undefined-function and arity error in the program, modules in order and the query last
 * (the query only when `includeQuery`, as OPA never reaches it once a module has failed). */
export function collectCallErrors(program, orderedModules, includeQuery = true) {
  const errors = [];
  for (const mod of orderedModules) {
    for (const rule of mod.rules) visitRule(program, rule, errors);
  }
  if (includeQuery) visitBody(program, program.query, errors, true);
  return errors;
}
