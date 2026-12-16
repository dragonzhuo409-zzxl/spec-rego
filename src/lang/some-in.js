// L024-some-in: `some x in xs` and `some k, v in xs`, iteration with patterns (DESIGN.md
// "Leaves", claim group G02-membership with L023-in). OPA writes it as a call of
// internal.member_2 / internal.member_3 with the key and value declared: the domain is
// evaluated (once per value it takes), and each of its pairs is matched against the key and
// value patterns, which bind their variables as unification does. An array's pairs are its
// indices and elements, an object's its entries in key order, a set's each member with
// itself; any other domain, or an undefined one, yields nothing. Repeated elements yield
// repeated envs. A pattern whose shape no pair fits — an array pattern of another length, an
// object pattern with other keys, either against a value of another kind — is OPA's
// `match error` (rego_type_error) when nothing matched at all; one pair that fits, or a
// ground mismatch of the right shape, is only undefined. The declared variables' scope and
// its errors are the locals stage's (L012-assign, with L022-some).
//
// The parser core's `some` reads its variables and hands over here when `in` follows; the
// key and value are terms, not only variables (`some {"foo": x} in xs`, `some "foo", x in
// obj`), read tighter than `in` itself, and the domain is a whole term, `in` and `==`
// chains included, as OPA reads it. The head this lands over answers SomeIn literals in
// its evaluation core, wrongly for a key over an object, so the evaluator here stands in
// front of it by intercept, as L023-in's does.

import { CODES, regoError } from '../core/errors.js';
import { evaluate, intercept, match } from '../core/eval.js';
import { num } from '../core/number.js';
import { defineNode, defineSyntax } from '../core/registry.js';
import { equal, isArray, isObject, isSet } from '../core/value.js';

// The `some in` entry of the literal table. `token` is the `some` token; `first` and
// `second` are the key/value terms the `some` entry already read, when it read them (an
// array of them, or neither), and the parser stands before the comma or the `in`.
function parseSomeIn(p, token, first, second) {
  let terms = Array.isArray(first) ? [...first] : [first, second].filter((t) => t !== undefined);
  if (terms.length === 0) terms = [p.parseTerm(11)];
  if (terms.length === 1 && p.accept(',')) terms.push(p.parseTerm(11));
  p.expect('in');
  const domain = p.parseTerm(0);
  const [key, value] = terms.length === 2 ? terms : [null, terms[0]];
  return { kind: 'SomeIn', text: p.text(token), key, value, domain, negated: false, with: [] };
}

defineSyntax('literal', 'some in', parseSomeIn);

// The [key, value] pairs of a domain value, or null when it is no collection.
function pairsOf(domain) {
  if (isArray(domain)) return domain.map((value, index) => [num(BigInt(index)), value]);
  if (isObject(domain)) return domain.entries();
  if (isSet(domain)) return domain.values().map((value) => [value, value]);
  return null;
}

// Whether `pattern` can never match `value` for its shape alone: an array pattern against a
// non-array or another length, an object pattern against a non-object or other keys, either
// nested. A variable, a scalar or any other term is never a shape mismatch.
function shapeMismatch(pattern, value) {
  if (pattern === null) return false;
  if (pattern.kind === 'ArrayTerm') {
    return !isArray(value) || value.length !== pattern.items.length
      || pattern.items.some((item, i) => shapeMismatch(item, value[i]));
  }
  if (pattern.kind === 'ObjectTerm') {
    if (!isObject(value)) return true;
    const entries = value.entries();
    if (entries.length !== pattern.entries.length) return true;
    return pattern.entries.some(([key, val]) => {
      if (key.kind !== 'Scalar') return false;
      const found = entries.find(([k]) => equal(k, key.value));
      return found === undefined || shapeMismatch(val, found[1]);
    });
  }
  return false;
}

function* evalSomeIn(literal, env) {
  let matched = false;
  let mismatched = false;
  for (const [domain, e] of evaluate(literal.domain, env)) {
    const pairs = pairsOf(domain);
    if (pairs === null) continue;
    for (const [key, value] of pairs) {
      if (shapeMismatch(literal.key, key) || shapeMismatch(literal.value, value)) mismatched = true;
      const keyEnvs = literal.key === null ? [e] : match(literal.key, key, e);
      for (const e1 of keyEnvs) {
        for (const e2 of match(literal.value, value, e1)) {
          matched = true;
          yield e2;
        }
      }
    }
  }
  if (!matched && mismatched) throw regoError(CODES.type, 'match error');
}

defineNode('SomeIn', evalSomeIn);

intercept('literal', 'SomeIn', (literal, env) => evalSomeIn(literal, env));
