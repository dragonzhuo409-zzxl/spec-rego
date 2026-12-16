// The one reordering negation needs before the safety leaf lands (DESIGN.md "Compile stages"): a literal is
// evaluated once the variables it reads are bound, so `not a = f(1); a = f(2)` reads the negation after the
// unification that binds `a`, as OPA's safety stage orders the body. The chain is followed: in
// `not x == 1; x = y; y = 2` the negation needs `x`, `x = y` binds `x` only once `y` is bound, and `y = 2`
// binds `y`, so the segment is emitted `y = 2; x = y; not x == 1`. Only a literal whose reads a later
// literal of its own body binds moves, only within that segment, and never past a declaration (`:=`,
// `some`) of a variable it needs: a reference before a declaration is the outer variable, and moving past
// the declaration would change which it reads. A variable nothing later binds stays where it is, and the
// unsafe check refuses it as before. The same move serves a plain literal in the same fix
// (`x == 1; x = 2`), which is the chain a negation's segment may itself contain.

import { CODES, regoError } from '../../core/errors.js';
import {
  bindersOf, builtinName, declaredOf, eqAnalysis, foldReads, innerBinders, isWildcard, minus, namesIn,
  patternNames, termBinders, termReads, union,
} from './binders.js';

const COMPREHENSIONS = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr']);

/** The names in scope around `literal` that it mentions: what a negation beside it may capture. */
export function outerNamesOf(literal) {
  if (literal.kind === 'And' || literal.kind === 'Or') {
    const sides = [...literal.left, ...literal.right];
    return union(...sides.map(outerNamesOf), namesIn((literal.with ?? []).map((m) => m.value)));
  }
  if (literal.kind === 'Every') {
    const pattern = union(patternNames(literal.key), patternNames(literal.value));
    return union(namesIn(literal.domain), new Set(requiredInBody(literal.body, pattern, new Set())));
  }
  if (literal.kind === 'SomeIn') {
    return union(namesIn(literal.domain), patternNames(literal.key), patternNames(literal.value));
  }
  if (literal.kind === 'Some') return new Set(literal.vars.map((v) => v.name));
  return namesIn([literal.term, ...(literal.with ?? []).map((m) => m.value)]);
}

/** The outer names for the `at`-th literal of `body`: the inherited ones and its siblings'. */
export function bodyOuter(body, at, outer) {
  const out = new Set(outer);
  body.forEach((literal, i) => {
    if (i !== at) for (const name of outerNamesOf(literal)) out.add(name);
  });
  return out;
}

/** What a negated literal needs bound around it, given `bound` and the `outer` names it may capture. */
export function neededFor(literal, bound, outer = new Set()) {
  const withReads = foldReads((literal.with ?? []).map((m) => m.value), bound);
  if (literal.kind === 'Expr') {
    const read = termReads(literal.term, bound);
    const needed = [...namesIn([literal.term, ...(literal.with ?? []).map((m) => m.value)])]
      .filter((name) => !bound.has(name) && (!isWildcard(name) || read.has(name) || withReads.has(name)));
    return needed;
  }
  const rightBound = literal.kind === 'And' && !literal.explicitLeft
    ? union(bound, safeBindersBody(literal.left, bound)) : bound;
  const required = [...requiredInBody(literal.left, bound, outer),
    ...requiredInBody(literal.right, rightBound, outer), ...withReads];
  const declared = declaredOf(literal);
  for (const name of innerBinders(literal)) {
    if (outer.has(name) && !declared.has(name) && !bound.has(name)) required.push(name);
  }
  return [...new Set(required)];
}

/** The variables `literal` reads that `bound` does not bind: what must bind before it may run. */
export function literalReads(literal, bound, outer = new Set()) {
  if (literal.negated) return new Set(neededFor(literal, bound, outer));
  const withReads = foldReads((literal.with ?? []).map((m) => m.value), bound);
  if (literal.kind === 'Expr') return union(termReads(literal.term, bound), withReads);
  if (literal.kind === 'SomeIn') return union(termReads(literal.domain, bound), withReads);
  if (literal.kind === 'Every') {
    const pattern = union(patternNames(literal.key), patternNames(literal.value));
    const inner = requiredInBody(literal.body, union(bound, pattern), outer);
    return union(termReads(literal.domain, bound), minus(new Set(inner), bound), withReads);
  }
  if (literal.kind === 'And' || literal.kind === 'Or') {
    const rightBound = literal.kind === 'And' && !literal.explicitLeft
      ? union(bound, safeBindersBody(literal.left, bound)) : bound;
    return union(new Set(requiredInBody(literal.left, bound, outer)),
      new Set(requiredInBody(literal.right, rightBound, outer)), withReads);
  }
  return withReads;
}

/** The variables `literal` binds once its reads are bound, given `bound` before it. */
export function safeBinders(literal, bound) {
  if (literal.negated || literalReads(literal, bound).size > 0) return new Set();
  if (literal.kind === 'SomeIn') return bindersOf(literal);
  if (literal.kind === 'And' && !literal.explicitLeft) {
    const left = safeBindersBody(literal.left, bound);
    return union(left, safeBindersBody(literal.right, union(bound, left)));
  }
  if (literal.kind !== 'Expr') return new Set();
  const { term } = literal;
  if (builtinName(term) === 'eq') return eqAnalysis(term.args[0], term.args[1], bound).binds;
  return termBinders(term);
}

export function safeBindersBody(body, bound) {
  const have = new Set(bound);
  const out = new Set();
  for (const literal of body ?? []) {
    for (const name of safeBinders(literal, have)) {
      out.add(name);
      have.add(name);
    }
  }
  return out;
}

/**
 * The variables `body` reads before anything in it binds them, in reading order, given `bound` around it
 * and the `outer` names a negation in it may capture.
 */
export function requiredInBody(body, bound, outer = new Set()) {
  const produced = new Set(bound);
  const required = [];
  (body ?? []).forEach((literal, at) => {
    for (const name of literalReads(literal, produced, bodyOuter(body, at, outer))) {
      if (!required.includes(name)) required.push(name);
    }
    for (const name of safeBinders(literal, produced)) produced.add(name);
  });
  return required;
}

// The segment starting at `at` reordered so the literal there runs once its reads are bound, or null when
// no later literal of the body binds them. The dependency closure of its reads decides the segment: a
// literal that may bind a needed variable is in, and its own reads are needed too, until every needed
// variable is bound already, by the literal itself, or by a literal of the segment. The segment is then
// emitted in dependency order, literals that stay unsafe left after the moved one, where they were.
function reorderedSegment(body, at, bound, outer) {
  const literal = body[at];
  const reads = literalReads(literal, bound, bodyOuter(body, at, outer));
  if (reads.size === 0) return null;
  const pending = new Set(reads);
  const chain = new Set();
  for (let grew = true; grew;) {
    grew = false;
    for (let i = at + 1; i < body.length; i += 1) {
      if (chain.has(i) || ![...bindersOf(body[i])].some((name) => pending.has(name))) continue;
      chain.add(i);
      grew = true;
      for (const name of literalReads(body[i], bound, bodyOuter(body, i, outer))) pending.add(name);
    }
  }
  const provided = new Set([...bound, ...bindersOf(literal)]);
  for (const i of chain) for (const name of bindersOf(body[i])) provided.add(name);
  if (chain.size === 0 || ![...pending].every((name) => provided.has(name))) return null;
  const place = Math.max(...chain);
  const segment = body.slice(at + 1, place + 1).map((inner, i) => [at + 1 + i, inner]);
  if (segment.some(([, inner]) => [...declaredOf(inner)].some((name) => pending.has(name)))) return null;
  const have = new Set(bound);
  const emitted = [];
  let placed = false;
  while (segment.length > 0 || !placed) {
    const ready = segment.findIndex(([i, inner]) => literalReads(inner, have, bodyOuter(body, i, outer)).size === 0);
    if (ready !== -1) {
      const [, inner] = segment.splice(ready, 1)[0];
      emitted.push(inner);
      for (const name of safeBinders(inner, have)) have.add(name);
    } else if (!placed && literalReads(literal, have, bodyOuter(body, at, outer)).size === 0) {
      emitted.push(literal);
      placed = true;
      for (const name of safeBinders(literal, have)) have.add(name);
    } else break;
  }
  if (!placed) return null;
  return { place, segment: [...emitted, ...segment.map(([, inner]) => inner)] };
}

// The bodies nested in `node` (an `every`'s, an `and`/`or` operand's, a comprehension's), each visited
// with the variables bound around it and the outer names a negation in it may capture.
function nested(node, bound, outer, visit) {
  if (Array.isArray(node)) {
    for (const item of node) nested(item, bound, outer, visit);
    return;
  }
  if (node === null || typeof node !== 'object') return;
  if (node.kind === 'Every') {
    const inner = new Set([...bound, ...patternNames(node.key), ...patternNames(node.value)]);
    visit(node.body, inner, new Set([...outer, ...namesIn(node.domain)]));
    nested(node.domain, bound, outer, visit);
    return;
  }
  if (COMPREHENSIONS.has(node.kind)) {
    visit(node.body, bound, new Set([...outer, ...namesIn([node.term, node.key, node.value])]));
    nested([node.term, node.key, node.value], bound, outer, visit);
    return;
  }
  if (node.kind === 'And' || node.kind === 'Or') {
    const sideOuter = (side) => new Set([...outer, ...side.flatMap((inner) => [...outerNamesOf(inner)])]);
    visit(node.left, bound, sideOuter(node.right));
    const rightBound = node.kind === 'And' && !node.explicitLeft
      ? new Set([...bound, ...safeBindersBody(node.left, bound)]) : bound;
    visit(node.right, rightBound, sideOuter(node.left));
    nested(node.with ?? [], bound, outer, visit);
    return;
  }
  for (const [field, value] of Object.entries(node)) {
    if (field !== 'fn' && field !== 'target') nested(value, bound, outer, visit);
  }
}

// One body, each literal moved after the literals that bind what it reads, left to right. A literal that
// is not moved binds what it binds for the rest; a moved one is met again at its new place, bound by then.
function reorderBody(body, initial, outer = new Set()) {
  const bound = new Set(initial);
  let at = 0;
  for (let guard = 0; at < body.length && guard <= body.length * body.length + body.length; guard += 1) {
    const moved = reorderedSegment(body, at, bound, outer);
    if (moved !== null) {
      body.splice(at, moved.place - at + 1, ...moved.segment);
      continue;
    }
    nested(body[at], bound, bodyOuter(body, at, outer), reorderBody);
    for (const name of safeBinders(body[at], bound)) bound.add(name);
    at += 1;
  }
}

function ruleScope(rule) {
  const initial = new Set();
  for (const arg of rule.args ?? []) patternNames(arg, initial);
  return { initial, outer: namesIn([rule.ref, rule.key, rule.value]) };
}

function reorderRule(rule) {
  const { initial, outer } = ruleScope(rule);
  reorderBody(rule.body, initial, outer);
  if (rule.else) reorderRule(rule.else);
}

/** Every body of the program, reordered as above. Used on a copy for the unsafe check, and on the program. */
export function reorderProgram(program) {
  for (const mod of program.modules) for (const rule of mod.rules) reorderRule(rule);
  reorderBody(program.query, new Set());
}

// One body checked for a negation whose variables nothing binds: the compile's own unsafe check reads a
// negated expression at the body's own level only, so `not { x == 1 }` and a wildcard nothing binds
// inside an explicit body are refused here, in OPA's words, once the reordering above has had its chance
// to bind them from a later literal.
function checkBody(body, initial, outer = new Set()) {
  const bound = new Set(initial);
  body.forEach((literal, at) => {
    const here = bodyOuter(body, at, outer);
    if (literal.negated) {
      const needed = neededFor(literal, bound, here);
      if (needed.length > 0) {
        const name = isWildcard(needed[0]) ? '_' : needed[0];
        throw regoError(CODES.unsafeVar, `var ${name} is unsafe`);
      }
    }
    nested(literal, bound, here, checkBody);
    for (const name of safeBinders(literal, bound)) bound.add(name);
  });
}

function checkRule(rule) {
  const { initial, outer } = ruleScope(rule);
  checkBody(rule.body, initial, outer);
  if (rule.else) checkRule(rule.else);
}

/** Every negation of the program, checked as above. */
export function checkNegatedBodies(program) {
  for (const mod of program.modules) for (const rule of mod.rules) checkRule(rule);
  checkBody(program.query, new Set());
}
