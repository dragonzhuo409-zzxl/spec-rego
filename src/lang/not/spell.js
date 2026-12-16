// How negation is spelled for the compile's own unsafe check (core/respell.js), which was written before
// this leaf and refuses programs OPA accepts. The copy is first reordered as the program itself is
// (reorder.js), then three constructs are spelled in terms the check knows:
//
// - a wildcard a negated expression binds itself (`not input.xs[_] == 2`, `not count([1], _)`) is renamed
//   to the `$` form the check lets pass; a wildcard it only reads (`not x == _`, `not count(_, 1)`) keeps
//   its name, and the check refuses it as OPA does;
// - a membership literal (`x in xs`) is spelled `some x in xs`, which is how the check reads a pattern
//   bound by a domain; a pattern variable the domain itself reads (`x in [x]`) is renamed in the pattern,
//   so it does not count as binding itself and the check still refuses it;
// - an `every` whose body binds a variable the body reads (`every v in xs { not v == x; x = 3 }`, the
//   chain binding `x` included) has that variable added to its value pattern, so the check sees it bound
//   inside the body; a variable nothing in the body binds is not added, and stays unsafe.
//
// Nothing here touches the program that runs: evaluation, and the check of explicit bodies in reorder.js,
// read the original.

import {
  binderWildcards, bindersOf, innerBinders, isWildcard, memberParts, namesIn, patternNames, termBinders,
} from './binders.js';
import { outerNamesOf, reorderProgram } from './reorder.js';

const COMPREHENSIONS = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr']);

// Every body in the program: rule bodies, the query, and the bodies nested in literals and comprehensions.
function bodiesOf(program) {
  const bodies = [program.query];
  const fromTerm = (term) => {
    if (Array.isArray(term)) {
      for (const item of term) fromTerm(item);
      return;
    }
    if (term === null || typeof term !== 'object') return;
    if (COMPREHENSIONS.has(term.kind)) {
      bodies.push(term.body);
      for (const inner of term.body) fromLiteral(inner);
      fromTerm([term.term, term.key, term.value]);
      return;
    }
    for (const [field, value] of Object.entries(term)) {
      if (field !== 'fn' && field !== 'target') fromTerm(value);
    }
  };
  const fromLiteral = (literal) => {
    if (literal.kind === 'And' || literal.kind === 'Or') {
      bodies.push(literal.left, literal.right);
      for (const inner of [...literal.left, ...literal.right]) fromLiteral(inner);
    } else if (literal.kind === 'Every') {
      bodies.push(literal.body);
      for (const inner of literal.body) fromLiteral(inner);
      fromTerm(literal.domain);
    } else if (literal.kind === 'SomeIn') fromTerm(literal.domain);
    else if (literal.kind === 'Expr') fromTerm(literal.term);
    for (const mod of literal.with ?? []) fromTerm(mod.value);
  };
  const fromRule = (rule) => {
    bodies.push(rule.body);
    for (const literal of rule.body) fromLiteral(literal);
    fromTerm([rule.ref, rule.key, rule.value]);
    if (rule.else) fromRule(rule.else);
  };
  for (const mod of program.modules) for (const rule of mod.rules) fromRule(rule);
  for (const literal of program.query) fromLiteral(literal);
  return bodies;
}

// The variables under `node` renamed by `rename(name)`, in place.
function renameVars(node, rename) {
  if (Array.isArray(node)) {
    for (const item of node) renameVars(item, rename);
    return;
  }
  if (node === null || typeof node !== 'object') return;
  if (node.kind === 'Var') {
    node.name = rename(node.name);
    return;
  }
  for (const [field, value] of Object.entries(node)) {
    if (field !== 'fn' && field !== 'target') renameVars(value, rename);
  }
}

// A negated expression's self-bound wildcards renamed to the `$` form, its `with` values' included.
function spellWildcards(literal) {
  const bound = new Set(binderWildcards(literal.term));
  for (const mod of literal.with ?? []) for (const name of binderWildcards(mod.value)) bound.add(name);
  if (bound.size === 0) return;
  const rename = (name) => (bound.has(name) ? `$${name.slice(2)}` : name);
  renameVars(literal.term, rename);
  for (const mod of literal.with ?? []) renameVars(mod.value, rename);
}

// A membership literal spelled as the `some … in` the check reads it as, or the literal itself.
function spellMember(literal) {
  if (literal.negated || literal.kind !== 'Expr') return literal;
  const member = memberParts(literal.term);
  if (member === null) return literal;
  const domainReads = new Set([...namesIn(member.domain)].filter((name) => !termBinders(member.domain).has(name)));
  const overlap = new Set([...patternNames(member.key), ...patternNames(member.value)]
    .filter((name) => domainReads.has(name)));
  if (overlap.size > 0) {
    const rename = (name) => (overlap.has(name) ? `$${name}` : name);
    renameVars(member.key, rename);
    renameVars(member.value, rename);
  }
  return {
    kind: 'SomeIn', text: literal.text, key: member.key, value: member.value,
    domain: member.domain, negated: false, with: literal.with,
  };
}

// The variables a literal of the `every` body binds and the body reads (a negation's included, and the
// chain that binds it), nested scopes aside.
function everyWidening(literal) {
  const read = new Set();
  const bound = new Set();
  for (const inner of literal.body) {
    for (const name of outerNamesOf(inner)) read.add(name);
    const binds = inner.kind === 'And' || inner.kind === 'Or' ? innerBinders(inner) : bindersOf(inner);
    for (const name of binds) bound.add(name);
  }
  const pattern = new Set([...patternNames(literal.key), ...patternNames(literal.value)]);
  return [...read].filter((name) => bound.has(name) && !pattern.has(name) && !isWildcard(name));
}

function spellEvery(literal) {
  const widen = everyWidening(literal);
  if (widen.length === 0) return;
  literal.value = {
    kind: 'ArrayTerm', text: literal.value.text,
    items: [literal.value, ...widen.map((name) => ({ kind: 'Var', name, text: name }))],
  };
}

/** The copy of the program the unsafe check is asked about again, spelled as above. */
export function spellProgram(program) {
  reorderProgram(program);
  for (const body of bodiesOf(program)) {
    body.forEach((literal, at) => {
      if (literal.negated && literal.kind === 'Expr') spellWildcards(literal);
      else if (literal.kind === 'Every') spellEvery(literal);
      else body[at] = spellMember(literal);
    });
  }
}
