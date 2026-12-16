// L031-safety: Body reordering for safety and `rego_unsafe_var_error` (DESIGN.md "Compile stages").
// Every expectation below was cross-checked directly against OPA v1.23.0.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { checkSafety } from '../src/compiler/safety.js';
import { rego } from '../src/index.js';

const evalValue = (modules, query, opts = {}) => {
  const rows = JSON.parse(rego({ modules, query, ...opts }));
  return rows.map((r) => r.expressions[0].value);
};

const evalRows = (query, opts = {}) => JSON.parse(rego({ modules: [], query, ...opts }));

function expectErr(modules, query, code, message, opts = {}) {
  assert.throws(
    () => rego({ modules, query, ...opts }),
    (err) => {
      assert.equal(err.name, 'RegoError');
      assert.equal(err.code, code);
      assert.equal(err.message, message);
      return true;
    },
  );
}

const unsafe = (modules, query, message, opts = {}) => (
  expectErr(modules, query, 'rego_unsafe_var_error', message, opts)
);

test('basic body reordering: eq chains, comparisons, assign, templates, and queries', () => {
  assert.equal(typeof checkSafety, 'function');
  assert.deepEqual(evalValue(['package t\np := y if { y = x + 1; x = 2 }'], 'data.t.p'), [3]);
  assert.deepEqual(evalValue(['package t\np := z if { z = y + 1; y = x + 1; x = 1 }'], 'data.t.p'), [3]);
  assert.deepEqual(evalValue(['package t\np if { x > 1; x = 2 }'], 'data.t.p'), [true]);
  assert.deepEqual(evalValue(['package t\np := y if { y := x + 1; x = 2 }'], 'data.t.p'), [3]);
  assert.deepEqual(evalValue(['package t\np := a if { a = b; b = c; c = d; d = 7 }'], 'data.t.p'), [7]);
  assert.deepEqual(evalValue(['package t\np := s if { s = $"hi {x}"; x = "bob" }'], 'data.t.p'), ['hi bob']);
  assert.deepEqual(evalRows('y = x + 1; x = 2'), [
    { bindings: { x: 2, y: 3 }, expressions: [{ text: 'x = 2', value: true }, { text: 'y = x + 1', value: true }] },
  ]);
  assert.deepEqual(evalRows('x + 1; x = 2'), [
    { bindings: { x: 2 }, expressions: [{ text: 'x = 2', value: true }, { text: 'x + 1', value: 3 }] },
  ]);
});

test('ref iteration, ref heads, and builtin/function output arguments reorder cleanly', () => {
  assert.deepEqual(evalValue(['package t\np := i if { a[i] == 2; a = [1, 2, 3] }'], 'data.t.p'), [1]);
  assert.deepEqual(
    evalValue(['package t\np := v if { v = a[i][j]; a = [[10, 20]]; i == 0; j == 1 }'], 'data.t.p'),
    [20],
  );
  assert.deepEqual(
    evalValue(['package t\nf(a) := [a, a + 1]\np := i if { f(x)[i] == 4; x = 3 }'], 'data.t.p'),
    [1],
  );
  assert.deepEqual(evalValue(['package t\np := i if { [a, b][i] == 2; a = 1; b = 2 }'], 'data.t.p'), [1]);
  assert.deepEqual(
    evalValue(['package t\np := k if { {"x": a, "y": b}[k] == 2; a = 1; b = 2 }'], 'data.t.p'),
    ['y'],
  );
  assert.deepEqual(evalValue(['package t\np := x if { [x][x] == 0; x = 0 }'], 'data.t.p'), [0]);
  assert.deepEqual(
    evalValue(['package t\nf(a) := a + 1\np := z if { z = y * 2; f(x, y); x = 3 }'], 'data.t.p'),
    [8],
  );
  assert.deepEqual(
    evalValue(['package t\np := z if { z = y + 1; plus(x, 10, y); x = 5 }'], 'data.t.p'),
    [16],
  );
  assert.deepEqual(
    evalValue(['package t\np := k if { k == "a"; data.items[k] == 1 }'], 'data.t.p', { data: '{"items":{"a":1,"b":2}}' }),
    ['a'],
  );
  assert.deepEqual(
    evalValue(
      ['package t\np := [i, j] if { i == 0; j == 1; input.a[i].b[j] == 99 }'],
      'data.t.p',
      { input: '{"a":[{"b":[10,99]}]}' },
    ),
    [[0, 1]],
  );
});

test('pattern unification and destructuring reordering', () => {
  assert.deepEqual(evalValue(['package t\np := [x, y] if { [x, y] = [1, z]; z = 2 }'], 'data.t.p'), [[1, 2]]);
  assert.deepEqual(evalValue(['package t\np := [x, y] if { [x, y] = [y, z]; z = 5 }'], 'data.t.p'), [[5, 5]]);
  assert.deepEqual(
    evalValue(['package t\np := v if { {k: v} = o; o = {"a": 1}; k = "a" }'], 'data.t.p'),
    [1],
  );
  assert.deepEqual(evalValue(['package t\np := v if { {k: v} = {k: 1}; k = "a" }'], 'data.t.p'), [1]);
  assert.deepEqual(evalValue(['package t\np if { {x, 2} = s; x = 1; s = {1, 2} }'], 'data.t.p'), [true]);
  assert.deepEqual(evalValue(['package t\np := x if { [x, x + 1] = [1, 2] }'], 'data.t.p'), [1]);
  assert.deepEqual(evalValue(['package t\np := x if { [x + 1, x] = [2, 1] }'], 'data.t.p'), [1]);
  assert.deepEqual(evalValue(['package t\np := [x, y] if { [x, y] := z; z = [1, 2] }'], 'data.t.p'), [[1, 2]]);
  assert.deepEqual(
    evalValue(['package t\np := v if { {k: v} := o; o = {"a": 9}; k = "a" }'], 'data.t.p'),
    [9],
  );
  assert.deepEqual(
    evalValue(['package t\nf(a) := {"k": a}\np := v if { f(1, {k: v}); k = "k" }'], 'data.t.p'),
    [1],
  );
});

test('reordering pass order matches OPA reorderBodyForSafety', () => {
  assert.deepEqual(
    evalValue(['package t\np := [[x, y] | x = a[_]; b = [3, 4]; y = b[_]; a = [1, 2]]'], 'data.t.p'),
    [[[1, 3], [2, 3], [1, 4], [2, 4]]],
  );
  assert.deepEqual(
    evalValue(['package t\np := [[x, y] | x = a[_]; y = b[_]; b = [3, 4]; a = [1, 2]]'], 'data.t.p'),
    [[[1, 3], [1, 4], [2, 3], [2, 4]]],
  );
  assert.deepEqual(
    evalValue(['package t\np := [[x, y] | x = a[_]; y = b[_]; a = [1, 2]; b = [x, x + 10]]'], 'data.t.p'),
    [[[1, 1], [1, 11], [2, 2], [2, 12]]],
  );
});

test('comprehensions: body reordering, outer capture, nested closures, and dynamic heads', () => {
  assert.deepEqual(evalValue(['package t\np := [y | y = x + 1; x = [1, 2][_]]'], 'data.t.p'), [[2, 3]]);
  assert.deepEqual(evalValue(['package t\np := {y | y = x + 1; x = [1, 2][_]}'], 'data.t.p'), [[2, 3]]);
  assert.deepEqual(
    evalValue(['package t\np := {k: v | v = x + 1; x = input[k]}'], 'data.t.p', { input: '{"a":1}' }),
    [{ a: 2 }],
  );
  assert.deepEqual(
    evalValue(['package t\np := r if { r = [v | v = x + z; x = [1, 2][_]]; z = 10 }'], 'data.t.p'),
    [[11, 12]],
  );
  assert.deepEqual(
    evalValue(['package t\np := r if { r = [s | s = [v | v = x + y; y = [1, 2][_]]; x = 10] }'], 'data.t.p'),
    [[[11, 12]]],
  );
  assert.deepEqual(
    evalValue(['package t\np := [input[k] | k == 0]'], 'data.t.p', { input: '[10]' }),
    [[10]],
  );
  assert.deepEqual(
    evalValue(['package t\np := {input[k] | k == 0}'], 'data.t.p', { input: '[10]' }),
    [[10]],
  );
  assert.deepEqual(
    evalValue(['package t\np := {input[k]: y | y = k + 1}'], 'data.t.p', { input: '["a"]' }),
    [{ a: 1 }],
  );
  assert.deepEqual(
    evalValue(['package t\np := {y: input[k] | y = k + 1}'], 'data.t.p', { input: '[10]' }),
    [{ 1: 10 }],
  );
  assert.deepEqual(
    evalValue(['package t\np := i if { [y | y = x][i] == 5; x = 5 }'], 'data.t.p'),
    [0],
  );
});

test('rule heads: dynamic terms, partial objects, ref heads, and else chains', () => {
  assert.deepEqual(evalValue(['package t\np[k] := input[k]'], 'data.t.p', { input: '{"a":1}' }), [{ a: 1 }]);
  assert.deepEqual(evalValue(['package t\np[input[k]] := k'], 'data.t.p', { input: '{"a":"b"}' }), [{ b: 'a' }]);
  assert.deepEqual(evalValue(['package t\np[k + 1] := input[k]'], 'data.t.p', { input: '[10]' }), [{ 1: 10 }]);
  assert.deepEqual(
    evalValue(['package t\np[k] := input[k] if { k != "b" }'], 'data.t.p', { input: '{"a":1,"b":2}' }),
    [{ a: 1 }],
  );
  assert.deepEqual(
    evalValue(['package t\np[k1][k2] := input[k1][k2]'], 'data.t.p', { input: '{"a":{"b":1}}' }),
    [{ a: { b: 1 } }],
  );
  assert.deepEqual(
    evalValue(['package t\np[x] contains input[x]'], 'data.t.p', { input: '{"a":1,"b":2}' }),
    [{ a: [1], b: [2] }],
  );
  assert.deepEqual(evalValue(['package t\np := [input[k] + 1, k + 1]'], 'data.t.p', { input: '[10]' }), [[11, 1]]);
  assert.deepEqual(
    evalValue(['package t\nf(x) := y if { x == 0; y = 1 } else := y if { y = z + 1; z = x }'], 'data.t.f(5)'),
    [6],
  );
});

test('unsafe variable errors: wildcards, unification, calls, not, with, and closures', () => {
  unsafe(['package t\np if { _ == 1 }'], 'data.t.p', 'var _ is unsafe');
  unsafe(['package t\np if { x := _ }'], 'data.t.p', 'var _ is unsafe');
  unsafe(['package t\np if { not input[_] }'], 'data.t.p', 'var _ is unsafe', { input: '{}' });
  unsafe(['package t\np := _'], 'data.t.p', 'var _ is unsafe');
  unsafe(['package t\np := [_ | true]'], 'data.t.p', 'var _ is unsafe');
  unsafe(['package t\np if { x = x }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np if { x = [x] }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np if { x = {x}[x] }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np if { [x, y][i] = 1 }'], 'data.t.p', 'var i is unsafe');
  unsafe(['package t\np if { {k: v} = {"a": 1} }'], 'data.t.p', 'var k is unsafe');
  unsafe(['package t\np := v if { {k: v} = {"a": 1}; k = "a" }'], 'data.t.p', 'var v is unsafe');
  unsafe(['package t\np if { {x} = {1} }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np if { y = x }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np if { [x, y] = [y, x] }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np := [x, y] if { [x, y] = [1, x + 1] }'], 'data.t.p', 'var y is unsafe');
  unsafe(['package t\np if { k + 1 == input[k] }'], 'data.t.p', 'var k is unsafe', { input: '[1]' });
  unsafe(['package t\np := [input[k], k + 1]'], 'data.t.p', 'var k is unsafe', { input: '[10]' });
  unsafe(['package t\np if { not x = 1 }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np if { not input[x] }'], 'data.t.p', 'var x is unsafe', { input: '{}' });
  unsafe(['package t\np if { not plus(1, 2, x) }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np if { plus(x, 1, y) }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np if { a := [1, 2]; a[b[i]] }'], 'data.t.p', 'var b is unsafe');
  unsafe(['package t\np if { o := {"a": 1}; {k: v} = o }'], 'data.t.p', 'var k is unsafe');
  unsafe(['package t\np if { y := x + 1 }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np if { input == 1 with input as count }'], 'data.t.p', 'var count is unsafe');
  unsafe(['package t\np if { input.a == 2 with input[x] as 2 }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np := $"{x}"'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np := [z | a == 1]'], 'data.t.p', 'var z is unsafe');
  unsafe(['package t\np := {z: a | true}'], 'data.t.p', 'var a is unsafe');
  unsafe(['package t\np := x if { _ = [x | x = 1] }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np := r if { r = [x | x = y] }'], 'data.t.p', 'var x is unsafe');
  unsafe([], 'z := a', 'var a is unsafe');
  unsafe([], 'not input[x]', 'var x is unsafe');
  unsafe(
    ['package t\np if { and == 1 }'],
    'data.t.p',
    'var and is unsafe (hint: `import future.keywords.and` to import a future keyword)',
  );
  unsafe(
    [],
    'z := or',
    'var or is unsafe (hint: `import future.keywords.or` to import a future keyword)',
  );
  unsafe(['package t\np := and'], 'data.t.p', 'var and is unsafe');
});

test('OPA stage ordering, CheckSafetyRuleHeads vs bodies, and file-name ordering', () => {
  unsafe(['package t\np[v] := k'], 'data.t.p', 'var v is unsafe');
  unsafe(['package t\np[z].q[a] := m'], 'data.t.p', 'var z is unsafe');
  unsafe(['package t\np := [z, a]'], 'data.t.p', 'var z is unsafe');
  unsafe(['package t\np := z + a'], 'data.t.p', 'var a is unsafe');
  unsafe(['package a\nr1 if { a == 1 }', 'package b\nr2 := z'], 'data.a.r1', 'var z is unsafe');
  unsafe(['package t\nr1 := [x | x = y]\nr2 := z'], 'data.t.r1', 'var z is unsafe');
  unsafe(['package t\nr1 if { a == 1 }\nr2 := x if { some x }'], 'data.t.r1', 'var x is unsafe');
  unsafe(['package t\nr1 if { a == 1 }\nr2 := x if { x == 1 }'], 'data.t.r1', 'var a is unsafe');
  unsafe(['package t\nf(input[x]) := x'], 'data.t.f(1)', 'var input is unsafe', { input: '[1]' });
  unsafe(['package t\np := 1 if { x = 2; false } else := x'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np := 1 if { a == 1 } else := z'], 'data.t.p', 'var z is unsafe');
  // module-10.rego sorts before module-2.rego (file-name order).
  const mods = Array.from({ length: 11 }, (_, i) => (
    i === 2 ? 'package p2\nr2 := var_2'
      : i === 10 ? 'package p10\nr10 := var_10'
        : `package p${i}\nr${i} := ${i}`
  ));
  unsafe(mods, 'data.p0.r0', 'var var_10 is unsafe');
  // Cross-stage precedence matches OPA v1.23.0.
  expectErr(['package t\np := 1 + "a"'], 'z := x', 'rego_type_error', 'plus: invalid argument(s)');
  expectErr(['package t\np := p'], 'z := x', 'rego_recursion_error', 'rule data.t.p is recursive: data.t.p -> data.t.p');
  unsafe([], 'z := x; 1 + "a"', 'var x is unsafe');
  expectErr([], 'z := x; no_such_fn(1)', 'rego_type_error', 'undefined function no_such_fn');
  unsafe(['package t\np if { x == 1 }'], 'no_such_fn(1)', 'var x is unsafe');
  unsafe(['package t\np := 1 + "a"\nq if { x == 1 }'], 'data.t.p', 'var x is unsafe');
  unsafe(['package t\np := p\nq if { x == 1 }'], 'data.t.p', 'var x is unsafe');
  expectErr(['package t\np := no_such_fn(1)\nq if { x == 1 }'], 'data.t.p', 'rego_type_error', 'undefined function no_such_fn');
  expectErr(['package t\np := 1\np contains 2\nq if { x == 1 }'], 'data.t.p', 'rego_type_error', 'conflicting rules data.t.p found');
  expectErr(['package t\np if { 1 := 2 }\nq if { x == 1 }'], 'data.t.p', 'rego_compile_error', 'cannot assign to number');
  // Reordering exposes downstream type and recursion errors.
  expectErr(['package t\np := y if { y = x + 1; x = "hi" }'], 'data.t.p', 'rego_type_error', 'plus: invalid argument(s)');
  expectErr([], 'y = x + 1; x = "hi"', 'rego_type_error', 'plus: invalid argument(s)');
  expectErr(
    ['package t\na := y if { y = x + 1; x = 1 }\np := p'],
    'data.t.a',
    'rego_recursion_error',
    'rule data.t.p is recursive: data.t.p -> data.t.p',
  );
});
