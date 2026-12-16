// L035-type-check audit regressions (14 Des 2026, oracle OPA v1.23.0): a stored empty set
// unifies with anything as a builtin argument, set() itself does not; and the invalid-argument
// error precedes a function-as-reference inside the call, except infix f + 1.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const run = (modules, query) => rego({ modules, query });
const errors = (modules, query) => {
  try {
    run(modules, query);
  } catch (err) {
    return err.errors.map((e) => e.message);
  }
  return [];
};

test('stored empty set unifies as an argument; direct set() does not', () => {
  assert.equal(run(['package test\nq := set()\np := q + 1'], 'data.test.p'), '[]');
  assert.equal(run(['package test\nq := [set()]\np := q + 1'], 'data.test.p'), '[]');
  assert.equal(run(['package test\nq contains set()\np := q + 1'], 'data.test.p'), '[]');
  assert.equal(run([], 'x := [set()][0] + 1'), '[]');
  assert.deepEqual(errors([], 'x := set() + 1'), ['plus: invalid argument(s)']);
  assert.deepEqual(errors([], 'y := set(); x := y + 1'), ['plus: invalid argument(s)']);
  assert.deepEqual(errors(['package test\nf(x) := set()\np := f(1) + 1'], 'data.test.p'),
    ['plus: invalid argument(s)']);
  // Refs and match errors still see the set.
  assert.deepEqual(errors(['package test\nq := set()\np := q.a'], 'data.test.p'),
    ['undefined ref: data.test.q.a']);
  assert.deepEqual(errors(['package test\nq := set()\np if { q == 1 }'], 'data.test.p'),
    ['match error']);
  assert.equal(run(['package test\nq := set()\np if { [q] = [1] }'], 'data.test.p'), '[]');
});

test('invalid argument precedes function-as-reference, except infix', () => {
  assert.deepEqual(errors(['package test\nf(x) := x\np := count(f)'], 'data.test.p'),
    ['count: invalid argument(s)', 'function data.test.f used as reference, not called']);
  assert.deepEqual(errors(['package test\nf(x) := x\np := f + 1'], 'data.test.p'),
    ['function data.test.f used as reference, not called', 'plus: invalid argument(s)']);
});

test('mutant survivors: undefined functions in segments, keys and domains', () => {
  assert.deepEqual(errors([], 'x := [1][foo(1)]'), ['undefined function foo']);
  assert.deepEqual(errors(['package test\nq contains foo(1)\np := 1'], 'data.test.p'),
    ['undefined function foo']);
  assert.deepEqual(errors(['package test\np if { some x in foo(1) }'], 'data.test.p'),
    ['undefined function foo']);
  assert.deepEqual(errors(['package test\np := 1\nq := p[foo(1)]'], 'data.test.q'),
    ['undefined function foo']);
});

test('mutant survivors: output argument, arity and stored-set output', () => {
  assert.equal(run(['package test\nq := set()\np if { plus(1, 2, q) }'], 'data.test.p'), '[]');
  assert.deepEqual(errors(['package test\nf(x) := x\np := f(1, 2)'], 'data.test.p'),
    ['function data.test.f has arity 1, got 2 arguments']);
  assert.equal(run(['package test\nf(x) := x\np if { f(1, 2) }'], 'data.test.p'), '[]');
  assert.deepEqual(errors([], 'count([1], "s")'), ['count: invalid argument(s)']);
});

test('mutant survivors: non-string keys, set segments and pattern constraints', () => {
  assert.deepEqual(errors([], 'x := {2: "a"}; y := x[2] + 1'), ['plus: invalid argument(s)']);
  assert.deepEqual(errors([], '[{2: a}] = [{2: "s"}]; y := a + 1'), ['plus: invalid argument(s)']);
  assert.deepEqual(errors([], 'some k, v in {"a": "s"}; y := v + 1'), ['plus: invalid argument(s)']);
  assert.deepEqual(errors([], 'x := {1, 2}[1]; y := x + "a"'), ['plus: invalid argument(s)']);
  assert.deepEqual(
    errors(['package test\nf([a, {"k": b}]) := a + b\np := f([1, {"k": "s"}])'], 'data.test.p'),
    ['data.test.f: invalid argument(s)'],
  );
  assert.equal(run([], 'x := input.a + 1'), '[]');
});

test('counterexamples: member output argument is checked against boolean', () => {
  assert.deepEqual(errors([], 'internal.member_2(1, [1], 3)'),
    ['internal.member_2: invalid argument(s)']);
  assert.deepEqual(errors([], 'internal.member_3(0, 1, [1], "s")'),
    ['internal.member_3: invalid argument(s)']);
  assert.deepEqual(errors([], 'internal.member_2(count(1), [1], 3)'),
    ['count: invalid argument(s)', 'internal.member_2: invalid argument(s)']);
  assert.deepEqual(errors([], 'internal.member_2("a", [1], 3)'), ['match error']);
  assert.match(run([], 'internal.member_2(1, [1], true)'), /"value":true/);
  assert.match(run([], 'internal.member_3(0, 1, [1], true)'), /"value":true/);
  assert.deepEqual(errors([], 'eq(1, 1, true)'), ['eq: too many arguments']);
  assert.deepEqual(errors([], 'internal.member_2(1, [1], count(1))'),
    ['count: invalid argument(s)']);
});

test('counterexamples: head segment that is the object key is reported once', () => {
  assert.deepEqual(errors(['package test\np[foo(1)] := 1'], 'data.test.p'),
    ['undefined function foo']);
  assert.deepEqual(errors(['package test\np.q[foo(bar(1))] := foo(2)'], 'data.test.p'),
    ['undefined function foo', 'undefined function bar', 'undefined function foo']);
  assert.deepEqual(errors(['package test\np[count(1, 2, 3)] := 1'], 'data.test.p'),
    ['count: arity mismatch']);
});

test('counterexamples: segment call inside an undefined function name stands alone', () => {
  assert.deepEqual(errors([], 'x := data.lib[foo(1)].f(1)'),
    ['undefined function data.lib[foo(1)].f']);
  assert.deepEqual(errors(['package test\np := data.lib[foo(1)].f(count(1))'], 'data.test.p'),
    ['undefined function data.lib[foo(1)].f']);
});

test('counterexamples: module type errors suppress query errors (bad chain)', () => {
  assert.deepEqual(errors(['package test\nq := count(1)'], 'x := data.test.q + "s"'),
    ['count: invalid argument(s)']);
  assert.deepEqual(
    errors(['package test\nq := count(1)\np := q + "s"'], 'x := data.test.p + "s"'),
    ['count: invalid argument(s)', 'plus: invalid argument(s)']);
  assert.deepEqual(errors(['package test\nq := count(1)'], 'x := foo(1)'),
    ['count: invalid argument(s)']);
  assert.deepEqual(errors(['package test\nq := foo(1)'], 'x := bar(1)'),
    ['undefined function foo']);
  assert.deepEqual(errors(['package test\nq := "s"'], 'x := count(1)'),
    ['count: invalid argument(s)']);
  assert.deepEqual(errors(['package test\nq := count(1)'], 'x := y'),
    ['count: invalid argument(s)']);
});

test('counterexamples: identical errors at distinct sites both stand, inner first', () => {
  assert.deepEqual(errors([], 'x := count(1); y := count(1)'),
    ['count: invalid argument(s)', 'count: invalid argument(s)']);
  assert.deepEqual(errors([], 'x := foo(bar(1))'),
    ['undefined function bar', 'undefined function foo']);
  assert.deepEqual(errors([], 'x := count(foo(1), 2, 3)'),
    ['undefined function foo', 'count: arity mismatch']);
  assert.deepEqual(errors(['package test\nf(x) := x\np := f(foo(1), 2)'], 'data.test.p'),
    ['function data.test.f has arity 1, got 2 arguments', 'undefined function foo']);
  assert.deepEqual(errors([], 'internal.member_2("a", [1], count(1))'),
    ['count: invalid argument(s)', 'match error']);
  assert.deepEqual(errors([], 'internal.member_2(count(1), ["a"], 3)'),
    ['count: invalid argument(s)', 'internal.member_2: invalid argument(s)']);
  assert.deepEqual(errors(['package test\np[count(1)] := 1'], 'data.test.p'),
    ['count: invalid argument(s)']);
});

test('survivor calls: query call errors are inner-first, module outer-first', () => {
  assert.deepEqual(errors(['package test\np := 1'], 'data.test.p(bar(1), 2)'),
    ['undefined function bar', 'function data.test.p has arity 0, got 2 arguments']);
  assert.deepEqual(errors(['package test\np contains 1'], 'data.test.p(bar(1), 2)'),
    ['undefined function bar', 'function data.test.p has arity 0, got 2 arguments']);
  assert.deepEqual(errors(['package test\np := 1'], 'x := data.test.p(bar(1), 2)'),
    ['undefined function bar', 'function data.test.p has arity 0, got 2 arguments']);
  assert.deepEqual(errors(['package test\nf(x) := x'], 'data.test.f(bar(1), 2, 3)'),
    ['undefined function bar', 'data.test.f: arity mismatch']);
  assert.deepEqual(errors(['package test\np := 1\nq := p(bar(1), 2)'], 'data.test.q'),
    ['function data.test.p has arity 0, got 2 arguments', 'undefined function bar']);
});

test('survivor member: an errored operand still match-errors; a bad call is any', () => {
  assert.deepEqual(errors([], 'x := {"a": 1}; [x.b] in ["a"]'),
    ['undefined ref: x.b', 'match error']);
  assert.deepEqual(errors(['package test\nf(x) := x\np if { f in ["a"] }'], 'data.test.p'),
    ['function data.test.f used as reference, not called', 'match error']);
  assert.deepEqual(errors([], '[count(1)] in ["a"]'),
    ['count: invalid argument(s)', 'match error']);
  assert.deepEqual(errors([], 'count(count(1)) in ["a"]'),
    ['count: invalid argument(s)', 'match error']);
  assert.deepEqual(errors([], 'x := {"a": 1}; "k", [x.b] in {"k": "a"}'),
    ['undefined ref: x.b', 'match error']);
  assert.deepEqual(errors([], 'x := {"a": 1}; internal.member_2([x.b], ["a"], 3)'),
    ['undefined ref: x.b', 'match error']);
  // The bad call itself, and anything taken from it, is any: no cascade.
  assert.deepEqual(errors([], 'count(1) in ["a"]'), ['count: invalid argument(s)']);
  assert.deepEqual(errors([], 'x := count(1); x in ["a"]'), ['count: invalid argument(s)']);
  assert.deepEqual(errors([], '"s" in [count(1)]'), ['count: invalid argument(s)']);
  assert.deepEqual(errors([], 'x := count(1); y := count(x)'), ['count: invalid argument(s)']);
  assert.deepEqual(errors([], 'x := [count(1)]; y := count(x[0])'),
    ['count: invalid argument(s)']);
  assert.deepEqual(errors([], 'some v in [count(1)]; v in ["a"]'),
    ['count: invalid argument(s)']);
  // A composite holding the error keeps its shape for the parent check.
  assert.deepEqual(errors([], 'x := [count(1)] + 1'),
    ['count: invalid argument(s)', 'plus: invalid argument(s)']);
  assert.deepEqual(errors([], 'count(count(1)) = "a"'),
    ['count: invalid argument(s)', 'match error']);
  // Query eq match follows its operand errors; module eq match precedes them.
  assert.deepEqual(errors([], 'x := {"a": 1}; [x.b] = "a"'),
    ['undefined ref: x.b', 'match error']);
  assert.deepEqual(errors(['package test\np if { x := {"a": 1}; [x.b] = "a" }'], 'data.test.p'),
    ['match error', 'undefined ref: x.b']);
});

test('survivor ref head: segments past a dynamic segment are dynamic', () => {
  const dyn = ['package test\np[x].q := 1 if { x := "a" }'];
  assert.deepEqual(errors(dyn, 'x := count(data.test.p.a.other)'),
    ['count: invalid argument(s)']);
  assert.deepEqual(errors(dyn, 'x := count(data.test.p[1].other)'),
    ['undefined ref: data.test.p[1].other']);
  assert.deepEqual(errors(['package test\np[x].q := 1 if { x := 1 }'],
    'x := count(data.test.p.a.other)'), ['undefined ref: data.test.p.a.other']);
  assert.deepEqual(errors(['package test\np[x][y] := 1 if { x := "a"; y := 2 }'],
    'x := count(data.test.p.a.other)'), ['undefined ref: data.test.p.a.other']);
  assert.deepEqual(errors(['package test\np[x].q := "s" if { x := "a" }'],
    'x := data.test.p.a.other + 1'), ['plus: invalid argument(s)']);
  // A ground-prefix head keeps its dynamic-any tail: other keys may exist.
  assert.equal(run(['package test\np.q := 1'], 'x := count(data.test.p.other)'), '[]');
  assert.equal(run(['package test\np.q := 1'], 'x := count(data.test.p[1].other)'), '[]');
  assert.deepEqual(errors(['package test\np.q := 1'], 'x := count(data.test.p.q)'),
    ['count: invalid argument(s)']);
  // An undefined variable segment still selects the element type downstream.
  assert.deepEqual(errors([], 'x := {"a": 1}; y := 1; z := count(x[y])'),
    ['undefined ref: x[y]', 'count: invalid argument(s)']);
  assert.deepEqual(errors([], 'x := {"a": 1}; z := count(x.b)'), ['undefined ref: x.b']);
});
