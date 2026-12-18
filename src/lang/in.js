// L023-in: Membership: `x in xs` and `k, v in xs` over arrays, objects, sets and other values
// (DESIGN.md "Leaves", claim group G02-membership with L024-some-in). OPA writes both as calls of
// internal.member_2 / internal.member_3, boolean-valued builtins: over an array the value is among
// its elements (with a key, at that index), over an object among its values (with a key, under
// that key), over a set among its members (with a key, the key is the member itself), and over
// anything else false. An undefined operand makes the call undefined; nothing binds, so an
// unbound variable here is the safety stage's error, not this leaf's.
//
// The head this lands over answers these calls in its evaluation core, before the registry, and
// its stub registers them as specials, which would also block the query capture of a false
// `1 in [2]`. So they are registered as plain builtins here and stand in front of the core's
// answer by intercept, as L013-unify's eq does.

import { intercept, match } from '../core/eval.js';
import { evalArgs } from '../eval/eval/builtins.js';
import { isInteger, toBigInt } from '../core/number.js';
import { defineBuiltin, defineSyntax } from '../core/registry.js';
import { equal, holds as holdsValue, isArray, isNumber, isObject, isSet } from '../core/value.js';

// The index `key` names in an array of `length` elements, or -1: a number of integer value
// written with no exponent, as OPA's ast.Value Get reads one (`1.0` and `-0` index, `1e0` does not).
function arrayIndex(key, length) {
  if (!isNumber(key) || /[eE]/.test(key.text) || !isInteger(key)) return -1;
  const index = toBigInt(key);
  return index === null || index < 0n || index >= BigInt(length) ? -1 : Number(index);
}

// internal.member_2(x, xs): x among xs's elements, values or members.
function member2(x, xs) {
  if (isArray(xs)) return xs.some((element) => equal(element, x));
  if (isObject(xs)) return xs.entries().some(([, value]) => equal(value, x));
  if (isSet(xs)) return xs.has(x);
  return false;
}

// internal.member_3(k, v, xs): v at k in xs; a set's key is its member.
function member3(k, v, xs) {
  if (isArray(xs)) {
    const index = arrayIndex(k, xs.length);
    return index >= 0 && equal(xs[index], v);
  }
  if (isObject(xs)) {
    const value = xs.get(k);
    return value !== undefined && equal(value, v);
  }
  if (isSet(xs)) return equal(k, v) && xs.has(v);
  return false;
}

const MEMBERS = {
  'internal.member_2': { arity: 2, of: ([x, xs]) => member2(x, xs) },
  'internal.member_3': { arity: 3, of: ([k, v, xs]) => member3(k, v, xs) },
};

for (const [name, { of }] of Object.entries(MEMBERS)) {
  defineBuiltin(name, { fn: (args) => of(args) });
}

// The [boolean, env] pairs of a member call, its output argument matched when it has one.
function* evalMember(call, env) {
  const { arity, of } = MEMBERS[call.target.name];
  if (call.args.length !== arity && call.args.length !== arity + 1) return;
  const operands = call.args.slice(0, arity);
  const output = call.args.length > arity ? call.args[arity] : null;
  for (const [values, e] of evalArgs(operands, env)) {
    const result = of(values);
    if (output === null) yield [result, e];
    else for (const bound of match(output, result, e)) yield [true, bound];
  }
}

const isMember = (term) => term.kind === 'Call' && term.target?.kind === 'builtin'
  && Object.hasOwn(MEMBERS, term.target.name);

intercept('node', 'Call', (call, env, next) => (isMember(call) ? evalMember(call, env) : next()));

intercept('literal', 'Expr', function* memberLiteral(literal, env, next) {
  if (!isMember(literal.term)) {
    yield* next();
    return;
  }
  for (const [value, e] of evalMember(literal.term, env)) if (holdsValue(value)) yield e;
});

// A negated member literal: the core's negation answers nothing for any call, so `not x in xs`
// is decided here, for member calls alone; every other negated literal is left to its own leaf.
intercept('literal', 'Not', function* memberNot(literal, env, next) {
  if (literal.kind !== 'Expr' || !isMember(literal.term)) {
    yield* next();
    return;
  }
  const inner = evalMember(literal.term, env)[Symbol.iterator]();
  let holds = false;
  for (let step = inner.next(); !step.done; step = inner.next()) {
    if (holdsValue(step.value[0])) holds = true;
  }
  if (!holds) yield env;
});

// A member call node as the parser core builds one: fn a ref of the builtin's name, infix `in`.
function memberCall(name, args, text) {
  const fn = { kind: 'Ref', text: name, head: { kind: 'Var', name, text: name }, path: [] };
  return { kind: 'Call', text, fn, args, target: null, infix: 'in' };
}

// The infix table's `in` entry, called with the token consumed: `in` itself for `x in xs`, or
// the comma for `k, v in xs`, where no `in` after the second term answers null and the parser
// backs out. A comma after a member call is no membership (`(1 in [1], 2 in [2])` is a parse
// error in OPA), and a chained `in` after the comma form binds left, as the operator does.
function parseIn(p, left, token) {
  if (token.value === 'in') {
    const right = p.parseTerm(11);
    return memberCall('internal.member_2', [left, right], `${left.text} in ${right.text}`);
  }
  if (left.kind === 'Call' && left.infix === 'in') return null;
  const second = p.parseTerm(11);
  if (!p.at('in')) return null;
  p.next();
  const domain = p.parseTerm(11);
  let term = memberCall('internal.member_3', [left, second, domain],
    `${left.text}, ${second.text} in ${domain.text}`);
  while (p.at('in')) {
    p.next();
    const right = p.parseTerm(11);
    term = memberCall('internal.member_2', [term, right], `${term.text} in ${right.text}`);
  }
  return term;
}

defineSyntax('infix', 'in', parseIn);
