// L035-type-check: the type checker (DESIGN.md "Compile stages"): undefined functions, arguments against the
// catalogue's declarations, rule and function result types, match errors and undefined refs, all as
// rego_type_error with OPA's message. There is no examples/L035-type-check.json; these cases are built from
// DESIGN.md and OPA's documented checker behaviour (the match-error and empty-literal rules included).

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const run = (modules, query, extra = {}) => rego({ modules, query, ...extra });
const typeError = (modules, query, message) => assert.throws(
  () => run(modules, query),
  (err) => err.code === 'rego_type_error' && err.message === message,
  `${query} should be ${message}`,
);
const queryError = (query, message) => typeError([], query, message);

test('undefined functions, in a query, a module and a dotted name', () => {
  queryError('foo(1)', 'undefined function foo');
  queryError('object.gett({}, "a", 1)', 'undefined function object.gett');
  queryError('data.test.foo(1)', 'undefined function data.test.foo');
  typeError(['package test\np := foo(1)'], 'data.test.p', 'undefined function foo');
});

test('arity: builtins, functions in a module and in the query, the output argument', () => {
  queryError('count()', 'count: arity mismatch');
  queryError('count([1], 2, 3)', 'count: arity mismatch');
  queryError('x := count([1], y)', 'count: arity mismatch');
  typeError(['package test\nf(x) := x\np := f(1, 2, 3)'], 'data.test.p',
    'function data.test.f has arity 1, got 3 arguments');
  typeError(['package test\nf(x) := x'], 'data.test.f(1, 2, 3)', 'data.test.f: arity mismatch');
  typeError(['package test\nf(x, y) := x\np := f(1)'], 'data.test.p',
    'function data.test.f has arity 2, got 1 argument');
  assert.match(run([], 'count([1, 2], x)'), /"x":2/);
  // A complete, set or object rule has arity 0: calling it with an argument is an arity error,
  // not an undefined function (OPA #7463). As a statement, or nested with no argument, the call
  // could be giving the output, so it is refused as an undefined function instead.
  typeError(['package test\nf := 1\nf := 2\np := f(1)'], 'data.test.p',
    'function data.test.f has arity 0, got 1 argument');
  typeError(['package test\nf contains 1\np := f(1, 2)'], 'data.test.p',
    'function data.test.f has arity 0, got 2 arguments');
  typeError(['package test\nf := 1\np if { f(1, 2) }'], 'data.test.p',
    'function data.test.f has arity 0, got 2 arguments');
  typeError(['package test\nf := 1\np if { f(1) }'], 'data.test.p', 'undefined function data.test.f');
  typeError(['package test\nf := 1\np := f()'], 'data.test.p', 'undefined function data.test.f');
  typeError(['package test\nf := 1'], 'x := data.test.f(1)',
    'function data.test.f has arity 0, got 1 argument');
});

test('arguments against builtin declarations, through variables and collections', () => {
  queryError('x := "a"; y := x + 1', 'plus: invalid argument(s)');
  queryError('x = "a"; y := x + 1', 'plus: invalid argument(s)');
  queryError('y := x + 1; x = "a"', 'plus: invalid argument(s)');
  queryError('x := concat(",", [1])', 'concat: invalid argument(s)');
  queryError('x := sum(["a"])', 'sum: invalid argument(s)');
  queryError('x := [1] & {2}', 'and: invalid argument(s)');
  queryError('x := glob.match("a*", [1], "abc")', 'glob.match: invalid argument(s)');
  queryError('x := time.clock([1, 2])', 'time.clock: invalid argument(s)');
  queryError('x := json.marshal_with_options(1, {"indent": 1})',
    'json.marshal_with_options: invalid argument(s)');
  queryError('x := json.patch({}, [{"op": 1}])', 'json.patch: invalid argument(s)');
  queryError('count([1], "s")', 'count: invalid argument(s)');
  // What may be valid compiles: input and base data are any, a union with a fitting member may fit.
  assert.equal(run([], 'x := input.a + 1'), '[]');
  assert.equal(run([], 'x := data.foo + 1'), '[]');
});

test('rule and function result types', () => {
  typeError(['package test\nf(x) := "s"\np := f(1) + 1'], 'data.test.p', 'plus: invalid argument(s)');
  typeError(['package test\nq if { true }\np := q + 1'], 'data.test.p', 'plus: invalid argument(s)');
  typeError(['package test\nq[k] := "s" if { k := "a" }\np := q.a + 1'], 'data.test.p',
    'plus: invalid argument(s)');
  typeError(['package test\nf(x) := "s"'], 'data.test.f(1, 2)', 'data.test.f: invalid argument(s)');
  // A function argument type is inferred from its uses in the body, as OPA infers it.
  typeError(['package test\nf(x) := x + 1\np := f("s")'], 'data.test.p',
    'data.test.f: invalid argument(s)');
  typeError(['package test\nf(x) := x + 1\np := f({1})'], 'data.test.p',
    'data.test.f: invalid argument(s)');
  typeError(['package test\nf(x) := count(x)\np := f(1)'], 'data.test.p',
    'data.test.f: invalid argument(s)');
  typeError(['package test\nf([a, b]) := a + 1\np := f(["s", 2])'], 'data.test.p',
    'data.test.f: invalid argument(s)');
  typeError(['package test\nf({"k": a}) := a + 1\np := f({"k": 1, "z": 2})'], 'data.test.p',
    'data.test.f: invalid argument(s)');
  typeError(['package test\ng(y) := y + 1\nf(x) := g(x)\np := f("s")'], 'data.test.p',
    'data.test.f: invalid argument(s)');
  // Definitions union their argument types; an unused or only-compared argument stays any, and a
  // use through a ref or an alias constrains nothing.
  const twoDefs = 'package test\nf(x) := x + 1 if { input.v > 9 }\n'
    + 'f(x) := upper(x) if { input.v <= 9 }\np := f({1})';
  typeError([twoDefs], 'data.test.p', 'data.test.f: invalid argument(s)');
  assert.match(run(['package test\nf(x) := x\np := f({1})'], 'data.test.p'), /"value":\[1\]/);
  assert.equal(run(['package test\nf(x) := x.a + 1\np := f(1)'], 'data.test.p'), '[]');
  assert.equal(run(['package test\nf(x) := y if { y := x; y + 1 > 0 }\np := f("s")'],
    'data.test.p'), '[]');
  // The first use fixes the argument type: == against a string, membership in a number array and
  // a pattern assignment all fix it, while a comparison expects any and fixes it as any, so a
  // later x + 1 no longer constrains it.
  typeError(['package test\nf(x) := 1 if { x == "a" }\np := f(1)'], 'data.test.p',
    'data.test.f: invalid argument(s)');
  typeError(['package test\nf(x) := 1 if { x in [1, 2] }\np := f("a")'], 'data.test.p',
    'data.test.f: invalid argument(s)');
  typeError(['package test\nf(x) := y if { [y, _] := x }\np := f(1)'], 'data.test.p',
    'data.test.f: invalid argument(s)');
  assert.equal(run(['package test\nf(x) := x + 1 if { x > 0 }\np := f("s")'], 'data.test.p'), '[]');
  // A conflicting later use is reported against the type the first use fixed.
  typeError(['package test\nf(x) := y if { y := x + 1; z := count(x) }\np := f(1)'], 'data.test.p',
    'count: invalid argument(s)');
  // A result that may be a number may be added to.
  const union = ['package test\nf(x) := "s" if { x == 1 }\nf(x) := 1 if { x == 2 }\np := f(1) + 1'];
  assert.equal(run(union, 'data.test.p'), '[]');
  assert.match(run(['package test\nq contains "s"\np := count(q)'], 'data.test.p'), /"value":1/);
});

test('match errors: unification whose inner kinds can never match', () => {
  queryError('1 = "a"', 'match error');
  queryError('{"a": 1} = {"a": 1, "b": 2}', 'match error');
  queryError('[1, 2] = [1, 2, 3]', 'match error');
  queryError('[1, "a"] = [1, 2]', 'match error');
  queryError('{"a": [1]} = {"a": ["s"]}', 'match error');
  queryError('{1, 2} = {"a"}', 'match error');
  queryError('x := {"a": 1}; x = {"b": 1}', 'match error');
  // A ground non-string key is part of the shape, like a static field; a variable or comprehension
  // key is dynamic and may or may not occur, so those unifications merely do not hold.
  queryError('{2: 1} = {3: 1}', 'match error');
  queryError('{2: 1} = {}', 'match error');
  queryError('{"c": 1, 2: 1} = {"c": 1}', 'match error');
  queryError('x := {2: 1}; x = {}', 'match error');
  queryError('{[1, 2]: 1} = {[1, 3]: 1}', 'match error');
  queryError('{true: 1} = {false: 1}', 'match error');
  assert.equal(run([], '{2: 1} = {2: 2}'), '[]');
  assert.equal(run([], 'k := 2; x := {k: 1}; x = {}'), '[]');
  assert.equal(run([], 'k := 2; x := {k: 1}; x = {"a": 1}'), '[]');
  typeError(['package test\nf(x) := true if { x = {2: 1} }\np := f({3: 1})'], 'data.test.p',
    'data.test.f: invalid argument(s)');
  typeError(['package test\nf(x) := true if { x = {2: 1} }\np := f({})'], 'data.test.p',
    'data.test.f: invalid argument(s)');
  // A union needs one fitting member, the empty set fits every set, != is true.
  assert.equal(run([], 'set() = {"a"}'), '[]');
  assert.equal(run([], '{1, "a"} = {1}'), '[]');
  assert.match(run([], 'x := 1 != "a"'), /"x":true/);
  assert.match(run([], 'x := 1 < "a"'), /"x":true/);
});

test('== is a match error only as a module body top expression', () => {
  typeError(['package test\np if { 1 == "a" }'], 'data.test.p', 'match error');
  typeError(['package test\np if { {"a": 1} == {"b": 1} }'], 'data.test.p', 'match error');
  typeError(['package test\np if { not 1 == "a" }'], 'data.test.p', 'match error');
  // In a query, nested in a term, or with an output argument, == is the lenient equal builtin.
  assert.match(run([], 'x := 1 == "a"'), /"x":false/);
  assert.match(run([], '1 == "a"'), /false/);
  assert.match(run(['package test\np := 1 == "a"'], 'data.test.p'), /false/);
  assert.match(run(['package test\np := [1 == "a"]'], 'data.test.p'), /false/);
  assert.match(run([], 'equal(1, "a", x)'), /"x":false/);
});

test('in operands are checked against the collection type', () => {
  queryError('"a" in [1, 2]', 'match error');
  queryError('"a" in {1, 2}', 'match error');
  queryError('"x" in {"a": 1}', 'match error');
  queryError('1, "x" in {"a": 1}', 'match error');
  queryError('"a", 1 in [1]', 'match error');
  queryError('x := "a"; x in [1]', 'match error');
  queryError('["a"] in [[1]]', 'match error');
  queryError('{1, "a"} in [{1}]', 'match error');
  queryError('true in [1, "a"]', 'match error');
  typeError(['package test\np if { "a" in [1] }'], 'data.test.p', 'match error');
  // A scalar or empty domain enumerates nothing; a fitting operand compiles.
  assert.doesNotThrow(() => run([], '1 in 2'));
  assert.doesNotThrow(() => run([], '"a" in []'));
  assert.doesNotThrow(() => run([], '"a" in set()'));
  assert.match(run([], '1 in [1, 2]'), /true/);
  assert.doesNotThrow(() => run([], '"a", 1 in {"a": 1}'));
  // Const-key objects as operands; a repeated key keeps its last entry.
  queryError('x := {} in [{2: 1}]', 'match error');
  queryError('x := {2: 1} in [{}]', 'match error');
  assert.match(run([], 'x := {2: 1, 2: "a"} in [{2: "a"}]'), /"x":true/);
});

test('a ground set literal argument is checked element by element', () => {
  queryError('x := sum({1, "a"})', 'sum: invalid argument(s)');
  queryError('x := concat(",", {"a", 1})', 'concat: invalid argument(s)');
  queryError('x := product({2, "a"})', 'product: invalid argument(s)');
  // A set holding a variable is a local of union type first: no type error, as in OPA (sum itself is
  // another leaf's stub in this tree, so evaluation stops there).
  for (const [modules, query] of [
    [[], 's := "a"; x := sum({1, s})'],
    [['package test\nq contains 1\nq contains "s"\np := sum(q)'], 'data.test.p'],
  ]) {
    assert.throws(() => run(modules, query), (err) => err.code === 'spec_rego_not_implemented');
  }
});

test('undefined refs into known shapes, empty literals included', () => {
  queryError('x := {"a": 1}.b', 'undefined ref: {"a": 1}.b');
  queryError('x := {}.b', 'undefined ref: {}.b');
  queryError('x := [][0]', 'undefined ref: [][0]');
  queryError('x := [1, 2]["a"]', 'undefined ref: [1, 2].a');
  queryError('x := [1, 2][5]', 'undefined ref: [1, 2][5]');
  queryError('x := "s"; y := x.foo', 'undefined ref: x.foo');
  // Rendered as OPA writes a ref, whatever form was written: identifier segments dotted, keywords bracketed,
  // a ground composite head written as its value.
  queryError('x := {"a": 1}; y := x["b"]', 'undefined ref: x.b');
  queryError('x := {"a": 1}; y := x["if"]', 'undefined ref: x["if"]');
  queryError('x := {"a": 1}["b"]', 'undefined ref: {"a": 1}.b');
  queryError('x := [1, 2]["a"]', 'undefined ref: [1, 2].a');
  queryError('x := { "b" : 2, "a" : 1 }["c"]', 'undefined ref: {"a": 1, "b": 2}.c');
  queryError('x := {2, 1}["a"]', 'undefined ref: {1, 2}.a');
  typeError(['package test\nq := {"a": 1}\np := q["with"]'], 'data.test.p',
    'undefined ref: data.test.q["with"]');
  typeError(['package test\nq := {"a": 1}\np := q.b'], 'data.test.p', 'undefined ref: data.test.q.b');
  queryError('x := {2: 1}[3]', 'undefined ref: {2: 1}[3]');
  typeError(['package test\nq := {2: 1}\np := q[3]'], 'data.test.p', 'undefined ref: data.test.q[3]');
  assert.match(run([], 'x := {2: 1}[2]'), /"x":1/);
  // Iterating an empty collection, and selecting a present field, compile.
  assert.equal(run([], 'some x in []; y := x'), '[]');
  assert.match(run([], 'x := {"a": 1}.a'), /"x":1/);
  const override = ['package test\np[k] := v if { v := ["a", "b"][k] }\np["foo"] := "bar"'];
  assert.match(run(override, 'data.test.p.foo = x'), /"x":"bar"/);
});

test('bindings through patterns and domains type their variables', () => {
  queryError('[x, y] := ["a", 2]; z := x + 1', 'plus: invalid argument(s)');
  queryError('{"k": x} := {"k": "s"}; z := x + 1', 'plus: invalid argument(s)');
  queryError('some x in ["a"]; y := x + 1', 'plus: invalid argument(s)');
  // An every body is not type-checked in OPA; its domain is.
  assert.equal(run([], 'every x in ["a"] { x + 1 > 0 }'), '[]');
  queryError('every x in {"a": 1}.b { x == 1 }', 'undefined ref: {"a": 1}.b');
  queryError('x := ["a"][0] + 1', 'plus: invalid argument(s)');
  queryError('x := {"a": "s"}.a + 1', 'plus: invalid argument(s)');
  queryError('not count(1)', 'count: invalid argument(s)');
});

test('valid programs still evaluate', () => {
  assert.match(run([], 'x := count("abc")'), /"x":3/);
  assert.match(run([], 'x := [1, 2][1] + 1'), /"x":3/);
  const modules = ['package test\nf(x) := x * 2\np := f(20) + 1'];
  assert.match(run(modules, 'data.test.p'), /"value":41/);
});

test('duel regressions: render, union with default/else, anti-cascade, every, no-narrow', () => {
  const errorsOf = (modules, query = 'x := 1') => {
    try {
      run(modules, query);
      return [];
    } catch (err) {
      return err.errors.map((e) => e.message);
    }
  };
  // Undefined-function rendering brackets non-identifier and keyword segments.
  assert.deepEqual(errorsOf(['package test\np := data.lib["my-fn"](1)']),
    ['undefined function data.lib["my-fn"]']);
  assert.deepEqual(errorsOf(['package test\np := data.lib.if(1)']),
    ['undefined function data.lib["if"]']);
  // A default or else definition unions into the rule type, so count may fit.
  assert.deepEqual(errorsOf(['package test\ndefault q := "a"\nq := 1 if { input.x }\np := count(q)']), []);
  assert.deepEqual(errorsOf(['package test\np := 1 if { input.x } else := "a" if { true }\nq := count(p)']), []);
  // One error, no cascade from a bad inner call; independent errors are all reported.
  assert.deepEqual(errorsOf(['package test\np := lower(count(1))']), ['count: invalid argument(s)']);
  assert.deepEqual(errorsOf(['package test\np if { 1 = "a"; y := count(1) }']),
    ['match error', 'count: invalid argument(s)']);
  assert.deepEqual(errorsOf(['package test\np := count(1) if { x := lower(1) }']),
    ['count: invalid argument(s)', 'lower: invalid argument(s)']);
  // An every body is not type-checked, even on face evidence.
  assert.deepEqual(errorsOf(['package test\np if { every x in [1] { x = 1; y := count(1) } }']), []);
  // A variable first bound at any is not narrowed by a later unification.
  assert.deepEqual(errorsOf(['package test\np if { x := input.v; x = "a"; y := x + 1 }']), []);
  assert.deepEqual(errorsOf(['package test\np if { some x; x = 1; y := count(x) }']),
    ['count: invalid argument(s)']);
  // A function used as a reference is refused by this leaf, not swallowed.
  assert.deepEqual(errorsOf(['package test\nf(x) := x\np := f']),
    ['function data.test.f used as reference, not called']);
});

test('mutasi-D: binding, equal, dynamic keys, defined calls and element types', () => {
  // A first binding takes the value's type; a defined builtin call is not undefined, and an
  // array or object argument unifies as that collection kind.
  assert.match(run([], 'x := 1; y := x + 1'), /"y":2/);
  assert.match(run([], 'x := count([1, 2])'), /"x":2/);
  assert.match(run([], 'x := count({"a": 1})'), /"x":1/);
  // `==` between overlapping types at a module body's top level is no match error.
  assert.match(run(['package test\np if { 1 == 1 }'], 'data.test.p'), /true/);
  // A non-string scalar key makes the object dynamic: its key type is number, not string, so
  // adding to the key is no type error.
  assert.doesNotThrow(() => run([], 'some k, v in {1: "s"}; y := k + 1'));
  // The element type of a dynamic object is its dynamic value type.
  queryError('some v in {1: "s"}; y := v + 1', 'plus: invalid argument(s)');
});

test('modules face check appealed: kinds/refs judged in full, OPA order', () => {
  assert.match(run(['package test\np := "s" if { input.x } else := 1 if { true }\nq := p + 1'], 'data.test.q'), /"value":2/); assert.match(run(['package test\np := 1 if { input.x }\ndefault p := "ab"\nq := count(p)'], 'data.test.q'), /"value":2/);
  assert.match(run(['package test\np := "s" if { input.x } else := {"x": 7} if { true }\nq := p.x'], 'data.test.q'), /"value":7/); typeError(['package test\nq := "s"\np := q.x\nr := count(1)'], 'data.test', 'undefined ref: data.test.q.x');
  typeError(['package test\np if { 1 = "a" }\nr := count(1)'], 'data.test', 'match error'); typeError(['package test\nr if { x := "s"; y := x + 1 }\ns := count(1)'], 'data.test', 'plus: invalid argument(s)');
  assert.equal(run(['package test\np if { every x in [1] { x = 1; y := count(1); y = 1 } }'], 'data.test.p'), '[]'); typeError(['package test\nq := {"a": 1}\np if { every x in [1] { x = 1; q.b = 1 } }'], 'data.test.p', 'undefined ref: data.test.q.b');
  typeError(['package test\nf(x) := x\np if { every x in [1] { x = 1; y := f; y = 1 } }'], 'data.test.p', 'function data.test.f used as reference, not called'); typeError(['package test\np := 1\nq := data.test[1]'], 'data.test.q', 'undefined ref: data.test[1]');
  typeError(['package test\np := 1'], 'x := data.test[1]', 'undefined ref: data.test[1]'); assert.equal(run([], 'x := data[1]'), '[]');
});

