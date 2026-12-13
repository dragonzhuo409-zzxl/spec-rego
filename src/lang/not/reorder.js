// The one reordering negation needs before the safety leaf lands (DESIGN.md "Compile stages"): a negated
// expression is evaluated once the variables it reads are bound, so `not a = f(1); a = f(2)` reads the
// negation after the unification that binds `a`, as OPA's safety stage orders the body. Only a negated
// literal moves, only past literals of its own body, and only when every variable it still needs is bound
// by a later literal of that body and no literal it passes declares one of them (`:=`, `some`): a reference
// before a declaration is the outer variable, and moving past the declaration would change which it reads.
// A variable nothing later binds stays where it is, and the unsafe check refuses it as before.

import { catalogueEntry } from '../../core/catalogue.js';
import { CODES, regoError } from '../../core/errors.js';

const ROOTS = new Set(['data', 'input']);
const COMPREHENSIONS = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr']);

// The variable names under `node`, a call's function name and a `with` target aside (neither is a variable
// read), and a comprehension's own declared locals aside (they are bound inside it, not read from outside).
function namesIn(node, out = new Set()) {
  if (Array.isArray(node)) {
    for (const item of node) namesIn(item, out);
    return out;
  }
  if (node === null || typeof node !== 'object') return out;
  if (COMPREHENSIONS.has(node.kind)) {
    const declared = new Set([...declaredIn(node.body), ...bindersOfBody(node.body)]);
    for (const name of namesIn([node.term, node.key, node.value, node.body])) {
      if (!declared.has(name)) out.add(name);
    }
    return out;
  }
  if (node.kind === 'Var') {
    if (!ROOTS.has(node.name) && !node.name.startsWith('_$')) out.add(node.name);
    return out;
  }
  for (const [field, value] of Object.entries(node)) {
    if (field === 'fn' || field === 'target') continue;
    namesIn(value, out);
  }
  return out;
}

// The names a pattern term binds: itself, an array's items, an object's values.
function patternNames(term, out = new Set()) {
  if (term?.kind === 'Var') out.add(term.name);
  else if (term?.kind === 'ArrayTerm') for (const item of term.items) patternNames(item, out);
  else if (term?.kind === 'ObjectTerm') for (const [, value] of term.entries) patternNames(value, out);
  return out;
}

// The names the literals of `body` declare with `:=` or `some`, at that body's own level.
function declaredIn(body) {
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

const isCall = (literal, name) => literal.kind === 'Expr' && literal.term.kind === 'Call'
  && literal.term.target?.kind === 'builtin' && literal.term.target.name === name;
const isAssign = (literal) => isCall(literal, 'assign');

// The variables a ref's segments bind as it iterates (`input.xs[i]` binds `i`), under `node`.
function refNames(node, out = new Set()) {
  if (Array.isArray(node)) {
    for (const item of node) refNames(item, out);
    return out;
  }
  if (node === null || typeof node !== 'object' || COMPREHENSIONS.has(node.kind)) return out;
  if (node.kind === 'Ref') {
    for (const seg of node.path) {
      if (seg.kind === 'Var' && !seg.name.startsWith('_$')) out.add(seg.name);
      else refNames(seg, out);
    }
    refNames(node.head, out);
    return out;
  }
  for (const [field, value] of Object.entries(node)) {
    if (field !== 'fn' && field !== 'target') refNames(value, out);
  }
  return out;
}

// The variables one literal binds for the literals after it, a negated literal and an `every` binding none.
function bindersOf(literal) {
  if (literal.negated) return new Set();
  if (literal.kind === 'SomeIn') {
    const out = patternNames(literal.key);
    return patternNames(literal.value, out);
  }
  if (literal.kind !== 'Expr') return new Set();
  const { term } = literal;
  const out = refNames(term);
  if (term.kind !== 'Call') return out;
  const name = term.target?.kind === 'builtin' ? term.target.name : null;
  if (name === 'eq') for (const arg of term.args) patternNames(arg, out);
  else if (name === 'assign') patternNames(term.args[0], out);
  else if (name === 'internal.member_2') patternNames(term.args[0], out);
  else if (name === 'internal.member_3') {
    patternNames(term.args[0], out);
    patternNames(term.args[1], out);
  } else if (name !== null && term.args.length === (catalogueEntry(name)?.arity ?? -1) + 1) {
    patternNames(term.args[term.args.length - 1], out);
  }
  return out;
}

function bindersOfBody(body) {
  const out = new Set();
  for (const literal of body) for (const name of bindersOf(literal)) out.add(name);
  return out;
}

// The variables `body` reads that neither `bound` nor an earlier literal of the body binds, in reading
// order: what a negation of the body needs bound around it. A negated literal inside binds none of its
// own, and an `or`'s sides bind nothing for each other.
function requiredInBody(body, bound) {
  const produced = new Set(bound);
  const required = [];
  const need = (names) => {
    for (const name of names) if (!produced.has(name) && !required.includes(name)) required.push(name);
  };
  for (const literal of body) {
    if (literal.negated && literal.kind === 'Expr') need(namesIn(literal.term));
    else if (literal.kind === 'And' || literal.kind === 'Or') {
      need(requiredInBody(literal.left, produced));
      const rightBound = literal.kind === 'And' && !literal.explicitLeft
        ? new Set([...produced, ...bindersOfBody(literal.left)]) : produced;
      need(requiredInBody(literal.right, rightBound));
    } else if (literal.kind === 'Every') {
      need([...namesIn(literal.domain)].filter((name) => !refNames(literal.domain).has(name)));
      const inner = new Set([...produced, ...refNames(literal.domain)]);
      patternNames(literal.key, inner);
      patternNames(literal.value, inner);
      need(requiredInBody(literal.body, inner));
    } else if (literal.kind === 'SomeIn') {
      need([...namesIn(literal.domain)].filter((name) => !refNames(literal.domain).has(name)));
    } else if (literal.kind === 'Expr') {
      const binds = bindersOf(literal);
      need([...namesIn([literal.term, ...(literal.with ?? []).map((m) => m.value)])]
        .filter((name) => !binds.has(name)));
    }
    for (const name of bindersOf(literal)) produced.add(name);
  }
  return required;
}

// What a negated literal needs bound around it: every variable of a negated expression, and whatever an
// explicit body or grouping reads that it does not bind itself.
function neededFor(literal, bound) {
  if (literal.kind === 'Expr') return [...namesIn(literal.term)].filter((name) => !bound.has(name));
  return requiredInBody([literal], bound);
}

// Whether `literal` may be passed by a negation that needs `needed`: it declares none of them. Another
// negation may be passed freely, binding nothing itself; it moves in its turn when its variables bind.
function passable(literal, needed) {
  const declared = declaredIn([literal]);
  for (const name of needed) if (declared.has(name)) return false;
  return true;
}

// The place in `body` a negated literal at `at` belongs: just after the first later literal by which every
// variable it needs and does not yet have is bound, or `at` when there is no such place.
function placeFor(body, at, bound) {
  const literal = body[at];
  const needed = neededFor(literal, bound);
  if (needed.length === 0) return at;
  const have = new Set(bound);
  for (let i = at + 1; i < body.length; i += 1) {
    if (!passable(body[i], needed)) return at;
    for (const name of bindersOf(body[i])) have.add(name);
    if (needed.every((name) => have.has(name))) return i;
  }
  return at;
}

// The bodies nested in `node` (an `every`'s, an `and`/`or` operand's, a comprehension's), each visited
// with the variables bound around it.
function nested(node, bound, visit) {
  if (Array.isArray(node)) {
    for (const item of node) nested(item, bound, visit);
    return;
  }
  if (node === null || typeof node !== 'object') return;
  if (node.kind === 'Every') {
    const inner = new Set(bound);
    patternNames(node.key, inner);
    patternNames(node.value, inner);
    visit(node.body, inner);
    nested(node.domain, bound, visit);
    return;
  }
  if (COMPREHENSIONS.has(node.kind)) {
    visit(node.body, bound);
    nested([node.term, node.key, node.value], bound, visit);
    return;
  }
  if (node.kind === 'And' || node.kind === 'Or') {
    visit(node.left, bound);
    const rightBound = node.kind === 'And' && !node.explicitLeft
      ? new Set([...bound, ...bindersOfBody(node.left)]) : bound;
    visit(node.right, rightBound);
    nested(node.with ?? [], bound, visit);
    return;
  }
  for (const [field, value] of Object.entries(node)) {
    if (field !== 'fn' && field !== 'target') nested(value, bound, visit);
  }
}

// One body, its negated literals moved to where their variables are bound, left to right. A literal that
// is not moved binds what it binds for the rest; a moved one is met again at its new place, bound by then.
function reorderBody(body, initial) {
  const bound = new Set(initial);
  let at = 0;
  while (at < body.length) {
    const literal = body[at];
    if (literal.negated) {
      const place = placeFor(body, at, bound);
      if (place !== at) {
        body.splice(at, 1);
        body.splice(place, 0, literal);
        continue;
      }
    }
    nested(literal, bound, reorderBody);
    for (const name of bindersOf(literal)) bound.add(name);
    at += 1;
  }
}

function reorderRule(rule) {
  const initial = new Set();
  for (const arg of rule.args ?? []) patternNames(arg, initial);
  reorderBody(rule.body, initial);
  if (rule.else) reorderRule(rule.else);
}

/** Every body of the program, reordered as above. Used on a copy for the unsafe check, and on the program. */
export function reorderProgram(program) {
  for (const mod of program.modules) for (const rule of mod.rules) reorderRule(rule);
  reorderBody(program.query, new Set());
}

// One body checked for a negation of an explicit body or grouping whose variables nothing binds: the
// compile's own unsafe check reads a negated expression only, so `not { x == 1 }` is refused here, in
// OPA's words, once the reordering above has had its chance to bind `x` from a later literal.
function checkBody(body, initial) {
  const bound = new Set(initial);
  for (const literal of body) {
    if (literal.negated && literal.kind !== 'Expr') {
      const needed = neededFor(literal, bound);
      if (needed.length > 0) throw regoError(CODES.unsafeVar, `var ${needed[0]} is unsafe`);
    }
    nested(literal, bound, checkBody);
    for (const name of bindersOf(literal)) bound.add(name);
  }
}

function checkRule(rule) {
  const initial = new Set();
  for (const arg of rule.args ?? []) patternNames(arg, initial);
  checkBody(rule.body, initial);
  if (rule.else) checkRule(rule.else);
}

/** Every explicit negated body and grouping of the program, checked as above. */
export function checkNegatedBodies(program) {
  for (const mod of program.modules) for (const rule of mod.rules) checkRule(rule);
  checkBody(program.query, new Set());
}
