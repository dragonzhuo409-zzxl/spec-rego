// Walking a ref's segments over a known type for L035-type-check: the type a segment selects, a variable segment
// bound to the key type it iterates, and the undefined-ref error when a constant segment selects nothing the type
// can hold (obj.bar where obj is {"foo": 1}, [1, 2]["a"], [][0]). A variable segment over an empty collection is
// no error: it simply iterates nothing (OPA v1.22.1). Segments over `any` (input, base data) select `any`.

import { KEYWORDS } from '../../core/syntax.js';
import { textOf } from '../../core/text.js';
import { RegoObject, RegoSet, isNumber, keyOf, typeName } from '../../core/value.js';

const writtenKey = (value) => (isNumber(value) ? `n:${value.text}` : keyOf(value));
import { groundKeyId } from './patterns.js';
import {
  ANY, FUNCTION, NUMBER, STRING, elementType, isUnion, keyType, overlaps, storedType, unionOf,
} from './types.js';

const scalarType = (seg) => ({ kind: typeName(seg.value) });
const isIntegerSeg = (seg) => isNumber(seg.value) && /^-?\d+$/.test(seg.value.text);

const BAD = Object.freeze({ type: ANY, bad: true, bind: null });
// A bad segment into a collection still selects its element type downstream (x[y] with y a
// number into {"a": 1} is undefined, and count of it is invalid too).
const badElem = (type) => ({ type: elementType(type), bad: true, bind: null });
const good = (type, bind = null) => ({ type, bad: false, bind });

function arrayStep(type, seg, segType) {
  if (seg.kind !== 'Scalar') {
    return overlaps(segType, NUMBER) ? good(elementType(type), NUMBER) : badElem(type);
  }
  if (!isIntegerSeg(seg)) return BAD;
  if (type.static === null) return good(type.dynamic);
  const index = Number(seg.value.text);
  return index >= 0 && index < type.static.length ? good(type.static[index]) : BAD;
}

function setStep(type, seg, segType) {
  if (seg.kind === 'Scalar' && type.of.kind === 'never') return BAD; // set().a selects nothing
  const keyTypeOfSeg = seg.kind === 'Scalar' ? scalarType(seg) : segType;
  return overlaps(keyTypeOfSeg, type.of) ? good(type.of, type.of) : badElem(type);
}

function objectStep(type, seg, segType) {
  if (seg.kind !== 'Scalar') {
    const keys = keyType(type);
    if (keys.kind !== 'never' && !overlaps(segType, keys)) return badElem(type);
    return good(elementType(type), keys);
  }
  const field = typeof seg.value === 'string'
    ? (type.static ?? []).find((f) => f.key === seg.value)
    : (type.consts ?? []).find((c) => c.id === groundKeyId(seg));
  if (field !== undefined) return good(field.value);
  if (type.dynamic !== null && overlaps(scalarType(seg), type.dynamic.key)) return good(type.dynamic.value);
  return BAD;
}

// One segment over one non-union type: {type, bad, bind} where bind is the key type a variable segment takes.
function stepOne(type, seg, segType) {
  switch (type.kind) {
    case 'any':
    case 'never': return good(type);
    case 'array': return arrayStep(type, seg, segType);
    case 'set': return setStep(type, seg, segType);
    case 'object': return objectStep(type, seg, segType);
    default: return BAD;
  }
}

function step(type, seg, segType) {
  if (!isUnion(type)) return stepOne(type, seg, segType);
  const results = type.of.map((member) => stepOne(member, seg, segType));
  const good = results.filter((r) => !r.bad);
  if (good.length === 0) return { type: unionOf(results.map((r) => r.type)), bad: true, bind: null };
  return {
    type: unionOf(good.map((r) => r.type)),
    bad: false,
    bind: unionOf(good.map((r) => r.bind).filter((t) => t !== null)),
  };
}

// The ref as OPA prints it in an undefined-ref message (ast.Ref String): a string segment that is a plain
// identifier and not a keyword is dotted, every other segment bracketed, whatever form was written
// (x["b"] is x.b, x["if"] stays x["if"]); a ground composite head or segment is written as its value
// ({"b": 2, "a": 1}["c"] is {"a": 1, "b": 2}.c, {2, 1}["a"] is {1, 2}.a).
const IDENT_SEG = /^[A-Za-z_][A-Za-z0-9_]*$/;
const KEYWORD_SET = new Set(KEYWORDS);

function termText(term) {
  const ground = groundValue(term);
  if (ground !== undefined) return textOf(ground);
  switch (term.kind) {
    case 'Var': return term.name;
    case 'ArrayTerm': return `[${term.items.map(termText).join(', ')}]`;
    case 'SetTerm': return `{${term.items.map(termText).join(', ')}}`;
    case 'ObjectTerm':
      return `{${term.entries.map(([key, value]) => `${termText(key)}: ${termText(value)}`).join(', ')}}`;
    case 'Call':
      return `${term.target?.name ?? termText(term.fn)}(${term.args.map(termText).join(', ')})`;
    case 'Ref': return refText(term);
    default: return term.text ?? '';
  }
}

// The value of a ground term, written by core's textOf as OPA writes a value (sorted, de-duplicated);
// undefined for a term that is not ground, whose parts are then written recursively above.
function groundValue(term) {
  switch (term.kind) {
    case 'Scalar': return term.value;
    case 'ArrayTerm': {
      const items = term.items.map(groundValue);
      return items.includes(undefined) ? undefined : items;
    }
    case 'SetTerm': {
      const items = term.items.map(groundValue);
      return items.includes(undefined) ? undefined
        : new RegoSet(new Map(items.map((item) => [keyOf(item), item])));
    }
    case 'ObjectTerm': {
      const entries = term.entries.map(([key, value]) => [groundValue(key), groundValue(value)]);
      return entries.some(([key, value]) => key === undefined || value === undefined) ? undefined
        : new RegoObject(new Map(entries.map(([key, value]) => [keyOf(key), [key, value]])));
    }
    default: return undefined;
  }
}

function refText(term) {
  let text = termText(term.head);
  for (const seg of term.path) {
    if (seg.kind === 'Scalar' && typeof seg.value === 'string'
      && IDENT_SEG.test(seg.value) && !KEYWORD_SET.has(seg.value)) {
      text += `.${seg.value}`;
    } else {
      text += `[${termText(seg)}]`;
    }
  }
  return text;
}

/**
 * The type of `term` (a Ref) whose head has type `headType`, walking `segments` (the ref's path, or the part of
 * it past a rule). `host` is the checker: typeOf(term, env), bindVar(env, name, type), report(message, node).
 */
export function walkSegments(host, headType, segments, term, env) {
  let type = headType;
  for (const seg of segments) {
    const segType = seg.kind === 'Var' ? (env.get(seg.name) ?? ANY) : host.typeOf(seg, env, false);
    const result = step(type, seg, segType);
    if (result.bad) {
      if (!host.hasBad?.(seg)) host.report(`undefined ref: ${refText(term)}`, term);
      // A variable segment (or a dynamic type) keeps the element type; a ground segment
      // into a static shape selects nothing and the ref is any (count(x.b) adds nothing).
      const dynamic = isUnion(type) ? type.of.some((m) => m.dynamic !== null) : type.dynamic !== null;
      if (seg.kind !== 'Var' && (seg.kind === 'Scalar' || !dynamic)) return ANY;
    }
    if (seg.kind === 'Var' && result.bind !== null && result.bind.kind !== 'never') {
      host.recordConstraint(seg, result.bind);
      host.bindVar(env, seg.name, result.bind);
    }
    type = result.type;
  }
  return storedType(type);
}

// The type of a ref term: a data ref descends the rule tree while segments name children (a child
// rule overrides the type of the rule above it), then walks the rule's or package's type; a ref
// headed by a variable fixes that variable as any and walks its environment type. `host` is the checker.
export function packageType(host, node) {
  let type = host.packageTypes.get(node);
  if (type !== undefined) return type;
  const fields = [];
  for (const child of node.children.values()) {
    if (typeof child.key !== 'string') continue;
    if (child.rules !== null && child.rules.kind === 'function') continue;
    fields.push({ key: child.key, value: child.rules !== null ? (host.ruleTypes.get(child) ?? ANY) : packageType(host, child) });
  }
  type = { kind: 'object', static: fields, dynamic: { key: STRING, value: ANY } };
  host.packageTypes.set(node, type);
  return type;
}

export function nodeAt(host, path) {
  let node = host.program.tree;
  for (const seg of path) {
    if (node === undefined) return undefined;
    node = node.children.get(writtenKey(seg));
  }
  return node;
}

// A package's keys are strings: a non-string segment into a package selects nothing
// (data.test[1]), unlike a general ref head's interior (p.q := 1 leaves data.test.p[1]
// any). At the root in a module it may select base data (data[2]).
function packageUndefined(host, node, seg, i) {
  if (seg.kind !== 'Scalar' || typeof seg.value === 'string' || node.children.size === 0) return false;
  const isPackage = host.program.modules.some((mod) => {
    const pkg = mod.package.path.map((s) => s.value);
    return node.path.length <= pkg.length
      && node.path.every((s, j) => writtenKey(s) === writtenKey(pkg[j]));
  });
  return (i > 0 || host.inQuery) && isPackage
    && [...node.children.values()].every((child) => typeof child.key === 'string');
}

// A data ref: descend the rule tree while segments name children; past it, walk the rule/package type.
export function dataRefType(host, term, env) {
  const { path } = term;
  let node = host.program.tree;
  for (let i = 0; i < path.length; i++) {
    const seg = path[i];
    const child = seg.kind === 'Scalar' ? node.children.get(writtenKey(seg.value)) : undefined;
    if (child !== undefined) {
      node = child;
      continue;
    }
    if (node.rules !== null && node.rules.kind === 'function') {
      host.report(`function ${refText(term)} used as reference, not called`, term);
      return ANY;
    }
    if (node.rules !== null) {
      return walkSegments(host, host.ruleTypes.get(node) ?? ANY, path.slice(i), term, env);
    }
    if (packageUndefined(host, node, seg, i)) {
      host.report(`undefined ref: ${refText(term)}`, term);
      return ANY;
    }
    for (const rest of path.slice(i)) if (rest.kind !== 'Var') host.typeOf(rest, env, false);
    return ANY;
  }
  if (node.rules !== null && node.rules.kind === 'function') {
    host.report(`function ${refText(term)} used as reference, not called`, term);
    return FUNCTION;
  }
  return node.rules !== null ? (host.ruleTypes.get(node) ?? ANY) : packageType(host, node);
}

export function refType(host, term, env) {
  const { head, path } = term;
  if (head.kind === 'Var' && head.name === 'data') return dataRefType(host, term, env);
  if (head.kind === 'Var' && head.name === 'input') {
    for (const seg of path) if (seg.kind !== 'Var') host.typeOf(seg, env, false);
    return ANY;
  }
  if (head.kind === 'Var') host.recordConstraint(head, ANY);
  const headType = head.kind === 'Var' ? (env.get(head.name) ?? ANY) : host.typeOf(head, env, false);
  return walkSegments(host, headType, path, term, env);
}

// An every/and/or body is not type-checked in OPA -- an invalid argument or a match error inside
// one is no error -- but its refs are still judged (an undefined ref or a function used as a
// reference inside one stands), and so are the comprehensions and templates inside it, in the
// scope outside the body. This shadow walk is that judgement: refs with a variable head are
// walked over the outer environment (nothing the body binds is known to it), a composite head
// is only searched for refs inside it, calls contribute their arguments, and a comprehension
// or template is checked in full. Nothing here constrains a function argument.
function shadowTerm(host, term, env) {
  if (term === null || term === undefined) return;
  if (term.kind === 'Ref' && term.head.kind === 'Var') { refType(host, term, env); return; }
  if (term.kind === 'Template') {
    for (const part of term.parts) if (typeof part !== 'string') host.typeOf(part, env, false);
    return;
  }
  if (term.kind.endsWith('Compr')) { host.comprType(term, env); return; }
  const fnParts = term.kind !== 'Call' ? []
    : term.fn.kind === 'Ref' ? term.fn.path.filter((seg) => seg.kind !== 'Scalar') : [term.fn];
  const children = term.kind === 'Call' ? [...fnParts, ...term.args]
    : term.kind === 'Ref' ? [term.head, ...term.path]
      : term.items ?? term.entries?.flat() ?? [];
  for (const child of children) shadowTerm(host, child, env);
}
function shadowLiteral(host, lit, env) {
  switch (lit.kind) {
    case 'Expr': shadowTerm(host, lit.term, env); break;
    case 'SomeIn':
      for (const part of [lit.key, lit.value, lit.domain]) shadowTerm(host, part, env);
      break;
    case 'Every': shadowTerm(host, lit.domain, env); shadowBody(host, lit.body, env); break;
    case 'And':
    case 'Or': shadowBody(host, lit.left, env); shadowBody(host, lit.right, env); break;
    default: break;
  }
  for (const modifier of lit.with ?? []) {
    for (const seg of modifier.target.path ?? []) if (seg.kind !== 'Scalar') shadowTerm(host, seg, env);
    if (!isFunctionRef(host, modifier.value)) shadowTerm(host, modifier.value, env);
  }
}

/** The refs, comprehensions and templates of an every/and/or body, judged in the outer scope. */
export function shadowBody(host, body, env) {
  const constraints = host.argConstraints;
  host.argConstraints = null;
  const inner = new Map(env);
  for (const lit of body) shadowLiteral(host, lit, inner);
  host.argConstraints = constraints;
}

/** Whether `term` names a function rule exactly (a `with` replacement names it, not calls it). */
export function isFunctionRef(host, term) {
  return term.kind === 'Ref' && term.head.kind === 'Var' && term.head.name === 'data'
    && term.path.every((seg) => seg.kind === 'Scalar')
    && host.nodeAt(term.path.map((seg) => seg.value))?.rules?.kind === 'function';
}
