// Read/bind analysis for negation (not.js): which variables a term reads that are not yet bound and which
// it binds; reorder.js lifts it to literals and bodies. A wildcard (`_$n`, one per `_`) is a
// variable like any other here: `input.xs[_] == 2` binds it by iteration, `x == _` only reads it. The
// distinction is what lets a plain negation tell a self-bound wildcard from a truly unbound one, and what
// lets reordering follow a chain (`x = y` binds neither side until one is bound, then it binds the other).

import { catalogueEntry } from '../../core/catalogue.js';

const ROOTS = new Set(['data', 'input']);
const COMPREHENSIONS = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr']);
export const isWildcard = (name) => name.startsWith('_$');
export const union = (...sets) => new Set(sets.flatMap((s) => [...s]));
export const minus = (set, other) => new Set([...set].filter((name) => !other.has(name)));

/** The variable names under `node`, roots and a call's function name aside, comprehension and `every` locals aside. */
export function namesIn(node, out = new Set()) {
  if (Array.isArray(node)) {
    for (const item of node) namesIn(item, out);
    return out;
  }
  if (node === null || typeof node !== 'object') return out;
  if (COMPREHENSIONS.has(node.kind)) {
    const local = union(declaredIn(node.body), bindersOfBody(node.body));
    for (const name of namesIn([node.term, node.key, node.value, node.body])) {
      if (!local.has(name)) out.add(name);
    }
    return out;
  }
  if (node.kind === 'Every') {
    const local = union(patternNames(node.key), patternNames(node.value),
      declaredIn(node.body), bindersOfBody(node.body));
    for (const name of namesIn([node.domain, node.body])) if (!local.has(name)) out.add(name);
    return out;
  }
  if (node.kind === 'Var') {
    if (!ROOTS.has(node.name)) out.add(node.name);
    return out;
  }
  for (const [field, value] of Object.entries(node)) {
    if (field !== 'fn' && field !== 'target') namesIn(value, out);
  }
  return out;
}

/** The names a pattern term binds: itself, an array's items, an object's values. */
export function patternNames(term, out = new Set()) {
  if (term?.kind === 'Var') out.add(term.name);
  else if (term?.kind === 'ArrayTerm') for (const item of term.items) patternNames(item, out);
  else if (term?.kind === 'ObjectTerm') for (const [, value] of term.entries) patternNames(value, out);
  return out;
}

export const builtinName = (term) => (term?.kind === 'Call' && term.target?.kind === 'builtin' ? term.target.name : null);
const isAssign = (literal) => literal.kind === 'Expr' && builtinName(literal.term) === 'assign';

/** The parts of a membership call: its key pattern (or null), value pattern and domain, or null. */
export function memberParts(term) {
  const name = builtinName(term);
  if (name === 'internal.member_2') return { key: null, value: term.args[0], domain: term.args[1] };
  if (name === 'internal.member_3') return { key: term.args[0], value: term.args[1], domain: term.args[2] };
  return null;
}

// The output pattern of a builtin call with one argument too many (`count(xs, x)`), or null.
function outputPattern(term) {
  const name = builtinName(term);
  const arity = name === null ? undefined : catalogueEntry(name)?.arity;
  return arity !== undefined && term.args.length === arity + 1 ? term.args[arity] : null;
}

/** The names the literals of `body` declare with `:=`, `some` or `some … in`, at that body's own level. */
export function declaredIn(body) {
  const out = new Set();
  for (const literal of body ?? []) {
    if (literal.kind === 'Some') for (const v of literal.vars) out.add(v.name);
    else if (isAssign(literal)) patternNames(literal.term.args[0], out);
    else if (literal.kind === 'SomeIn') {
      patternNames(literal.key, out);
      patternNames(literal.value, out);
    }
  }
  return out;
}

/** The names `literal` declares, an `and`/`or` operand's sides included. */
export function declaredOf(literal) {
  if (literal.kind === 'And' || literal.kind === 'Or') {
    return union(declaredIn(literal.left), declaredIn(literal.right));
  }
  return declaredIn([literal]);
}

/** The variables evaluating `term` may bind: ref segments, patterns of `=`/`:=`/`in`, a call's output. */
export function termBinders(term, out = new Set()) {
  if (term === null || typeof term !== 'object') return out;
  if (COMPREHENSIONS.has(term.kind)) return out;
  if (term.kind === 'Ref') {
    if (term.head.kind !== 'Var') termBinders(term.head, out);
    for (const seg of term.path) {
      if (seg.kind === 'Var') out.add(seg.name);
      else termBinders(seg, out);
    }
    return out;
  }
  if (term.kind === 'Call') {
    const name = builtinName(term);
    const member = memberParts(term);
    const output = outputPattern(term);
    if (name === 'eq' || name === 'assign') patternNames(term.args[0], out);
    if (name === 'eq') patternNames(term.args[1], out);
    if (member !== null) {
      patternNames(member.key, out);
      patternNames(member.value, out);
    }
    if (output !== null) patternNames(output, out);
    for (const arg of term.args) termBinders(arg, out);
    return out;
  }
  if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') {
    for (const item of term.items) termBinders(item, out);
  } else if (term.kind === 'ObjectTerm') {
    for (const part of term.entries.flat()) termBinders(part, out);
  } else if (term.kind === 'Template') {
    for (const part of term.parts) termBinders(part, out);
  }
  return out;
}

/** The wildcards `term` binds itself, as opposed to reading: the ones a negation need not have bound. */
export const binderWildcards = (term) => new Set([...termBinders(term)].filter(isWildcard));

/** The variables one literal may bind for the literals after it; a negation and an `every` bind none. */
export function bindersOf(literal) {
  if (literal.negated) return new Set();
  if (literal.kind === 'SomeIn') return union(patternNames(literal.key), patternNames(literal.value));
  if (literal.kind === 'And') return union(bindersOfBody(literal.left), bindersOfBody(literal.right));
  if (literal.kind !== 'Expr') return new Set();
  return termBinders(literal.term);
}

export function bindersOfBody(body) {
  const out = new Set();
  for (const literal of body ?? []) for (const name of bindersOf(literal)) out.add(name);
  return out;
}

// The variables bound inside an explicit body or grouping, an `every`'s and a comprehension's locals aside:
// the ones that are the outer variable of that name when the outer body also reads it (capture).
export function innerBinders(literal) {
  const out = new Set();
  for (const side of [literal.left, literal.right]) {
    for (const inner of side ?? []) {
      if (inner.kind === 'And' || inner.kind === 'Or') for (const n of innerBinders(inner)) out.add(n);
      else if (!inner.negated) for (const n of bindersOf(inner)) out.add(n);
    }
  }
  return out;
}

// Reads of a pattern term that are not its own pattern variables: an object's keys, a ref inside it.
const patternReads = (term, bound) => minus(termReads(term, bound), patternNames(term));

// Reads of `terms` in order, each term's own binders bound for the next when the term itself is safe.
export function foldReads(terms, bound) {
  const have = new Set(bound);
  const reads = new Set();
  for (const term of terms) {
    const termRead = termReads(term, have);
    for (const name of termRead) reads.add(name);
    if (termRead.size === 0) for (const name of termBinders(term)) have.add(name);
  }
  return reads;
}

// The pairs a unification of two patterns breaks into, or null when it is one pair itself.
function pairsOf(a, b) {
  if (a.kind === 'ArrayTerm' && b.kind === 'ArrayTerm' && a.items.length === b.items.length) {
    return a.items.map((item, i) => [item, b.items[i]]);
  }
  const scalarKeys = (t) => t.entries.every(([key]) => key.kind === 'Scalar');
  if (a.kind === 'ObjectTerm' && b.kind === 'ObjectTerm' && a.entries.length === b.entries.length
    && scalarKeys(a) && scalarKeys(b)) {
    const right = new Map(b.entries.map(([key, value]) => [key.text, value]));
    if (a.entries.every(([key]) => right.has(key.text))) {
      return a.entries.map(([key, value]) => [value, right.get(key.text)]);
    }
  }
  return null;
}

// One unification pair: the variables it binds safely given `bound`, and the ones it still reads.
function eqPair(a, b, bound) {
  const readsA = patternReads(a, bound);
  const readsB = patternReads(b, bound);
  if (readsA.size > 0 || readsB.size > 0) return { binds: new Set(), reads: union(readsA, readsB) };
  if (termReads(a, bound).size > 0 && termReads(b, bound).size > 0) {
    return { binds: new Set(), reads: union(termReads(a, bound), termReads(b, bound)) };
  }
  return { binds: union(patternNames(a), patternNames(b), termBinders(a), termBinders(b)), reads: new Set() };
}

// A unification's binds and reads, pair by pair: a pair whose side is known binds, and may free another.
export function eqAnalysis(a, b, bound) {
  const have = new Set(bound);
  const binds = new Set();
  let pairs = [[a, b]];
  for (let progress = true; progress && pairs.length > 0;) {
    progress = false;
    const waiting = [];
    for (const [x, y] of pairs) {
      const parts = pairsOf(x, y);
      if (parts !== null) {
        waiting.push(...parts);
        progress = true;
        continue;
      }
      const pair = eqPair(x, y, have);
      if (pair.reads.size === 0) {
        for (const name of pair.binds) {
          binds.add(name);
          have.add(name);
        }
        progress = true;
      } else waiting.push([x, y]);
    }
    pairs = waiting;
  }
  const reads = new Set();
  for (const [x, y] of pairs) for (const name of eqPair(x, y, have).reads) reads.add(name);
  return { binds, reads };
}

function callReads(term, bound) {
  const name = builtinName(term);
  const member = memberParts(term);
  const output = outputPattern(term);
  if (name === 'eq') return eqAnalysis(term.args[0], term.args[1], bound).reads;
  if (name === 'assign') return union(termReads(term.args[1], bound), patternReads(term.args[0], bound));
  if (member !== null) {
    return union(termReads(member.domain, bound), patternReads(member.key, bound),
      patternReads(member.value, bound));
  }
  if (output !== null) {
    return union(foldReads(term.args.slice(0, -1), bound), patternReads(output, bound));
  }
  return foldReads(term.args, bound);
}

// The variables a ref reads: its head when nothing binds it, and a segment variable only when the head
// does not iterate (a safe head binds its segment variables, as `input.xs[i]` binds `i`).
function refReads(term, bound) {
  const have = new Set(bound);
  const reads = new Set();
  let headSafe;
  if (term.head.kind === 'Var') {
    headSafe = ROOTS.has(term.head.name) || bound.has(term.head.name);
    if (!headSafe) reads.add(term.head.name);
  } else {
    for (const name of termReads(term.head, have)) reads.add(name);
    headSafe = reads.size === 0;
    if (headSafe) for (const name of termBinders(term.head)) have.add(name);
  }
  for (const seg of term.path) {
    if (seg.kind === 'Var') {
      if (headSafe) have.add(seg.name);
      else if (!bound.has(seg.name)) reads.add(seg.name);
    } else {
      const segReads = termReads(seg, have);
      for (const name of segReads) reads.add(name);
      if (segReads.size === 0) for (const name of termBinders(seg)) have.add(name);
    }
  }
  return reads;
}

/** The variables `term` reads that `bound` does not bind and the term does not bind itself. */
export function termReads(term, bound) {
  if (term === null || typeof term !== 'object') return new Set();
  if (term.kind === 'Var') {
    return ROOTS.has(term.name) || bound.has(term.name) ? new Set() : new Set([term.name]);
  }
  if (term.kind === 'Ref') return refReads(term, bound);
  if (term.kind === 'Call') return callReads(term, bound);
  if (COMPREHENSIONS.has(term.kind)) {
    const local = union(declaredIn(term.body), bindersOfBody(term.body));
    const head = [term.term, term.key, term.value].filter(Boolean);
    return union(minus(minus(namesIn(term.body), local), bound),
      foldReads(head, union(bound, local)));
  }
  if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') return foldReads(term.items, bound);
  if (term.kind === 'ObjectTerm') return foldReads(term.entries.flat(), bound);
  if (term.kind === 'Template') return foldReads(term.parts.filter((part) => typeof part !== 'string'), bound);
  return minus(namesIn(term), bound);
}
