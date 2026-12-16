// L023-in: membership `x in xs` and `k, v in xs` (DESIGN.md "Leaves"). Expected outcomes are
// OPA v1.23.0's.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const input = '{"xs":[1,2,3],"xss":[[1],[2]],"o":{"a":1},"n":2}';
const run = (query) => rego({ query, input, data: '{"xs":[1,2]}' });
const bound = (query) => JSON.parse(run(query)).map((row) => row.bindings?.x);

test('member_2 over arrays, objects, sets and other values', () => {
  assert.deepEqual(bound('x := (1 in [1, 2])'), [true]);
  assert.deepEqual(bound('x := (3 in [1, 2])'), [false]);
  assert.deepEqual(bound('x := (1 in {"a": 1, "b": 2})'), [true]);
  assert.deepEqual(bound('x := (3 in {"a": 1})'), [false]);
  assert.deepEqual(bound('x := (1 in {1, 2})'), [true]);
  assert.deepEqual(bound('x := (1.0 in {1})'), [true]);
  assert.deepEqual(bound('x := (1 in "foo")'), [false]);
  assert.deepEqual(bound('x := (1 in 42)'), [false]);
  assert.deepEqual(bound('x := (1 in null)'), [false]);
  assert.deepEqual(bound('x := (1 in [])'), [false]);
  assert.deepEqual(bound('x := (1 in {})'), [false]);
  assert.deepEqual(bound('x := (1 in set())'), [false]);
  assert.deepEqual(bound('x := ([1, 2] in [[1, 2]])'), [true]);
  assert.deepEqual(bound('x := ({"a": 1} in {{"a": 1}})'), [true]);
});

test('member_3 with a key: index, object key, set member', () => {
  assert.deepEqual(bound('x := (1, "two" in ["one", "two"])'), [true]);
  assert.deepEqual(bound('x := (0, "two" in ["one", "two"])'), [false]);
  assert.deepEqual(bound('x := (1.0, "two" in ["one", "two"])'), [true]);
  assert.deepEqual(bound('x := (1e0, "two" in ["one", "two"])'), [false]);
  assert.deepEqual(bound('x := (-0, "one" in ["one", "two"])'), [true]);
  assert.deepEqual(bound('x := (-1, "one" in ["one"])'), [false]);
  assert.deepEqual(bound('x := ("a", 1 in {"a": 1})'), [true]);
  assert.deepEqual(bound('x := ("a", 2 in {"a": 1})'), [false]);
  assert.deepEqual(bound('x := ("c", 1 in {"a": 1})'), [false]);
  assert.deepEqual(bound('x := (1.0, "a" in {1: "a"})'), [true]);
  assert.deepEqual(bound('x := ([1], "a" in {[1]: "a"})'), [true]);
  assert.deepEqual(bound('x := ("foo", "foo" in {"foo", "bar"})'), [true]);
  assert.deepEqual(bound('x := ("foo", "bar" in {"foo", "bar"})'), [false]);
  assert.deepEqual(bound('x := (1, 2 in "foo")'), [false]);
});

test('precedence, chaining and the comma form', () => {
  assert.equal(run('1 in [1]'), '[{"expressions":[{"text":"1 in [1]","value":true}]}]');
  assert.equal(run('1 in [2]'), '[{"expressions":[{"text":"1 in [2]","value":false}]}]');
  assert.deepEqual(bound('x := [1, 1 in [2]]'), [[1, false]]);
  assert.deepEqual(bound('x := [(1, 1 in [2])]'), [[false]]);
  assert.deepEqual(bound('x := {1, 1 in [2]}'), [[false, 1]]);
  assert.deepEqual(bound('x := {(1, 1 in [2])}'), [[false]]);
  assert.equal(run('1, 2 in [2] in [false, true]'),
    '[{"expressions":[{"text":"1, 2 in [2] in [false, true]","value":true}]}]');
  assert.deepEqual(bound('x := (0, 2 in [2]) in [true]'), [true]);
  assert.deepEqual(bound('x := {1, 2} in [{1, 2}] in [true]'), [true]);
  assert.throws(() => run('x := (1 in [1], 2 in [2])'),
    (err) => err.name === 'RegoError' && err.code === 'rego_parse_error');
});

test('undefined operands, documents and iteration', () => {
  assert.deepEqual(bound('x := (1 in input.missing)'), []);
  assert.deepEqual(bound('x := (input.missing in [1])'), []);
  assert.deepEqual(bound('x := (input.n in input.xs)'), [true]);
  assert.deepEqual(bound('x := (1, 2 in input.xs)'), [true]);
  assert.deepEqual(bound('x := ("a", 1 in input.o)'), [true]);
  assert.deepEqual(bound('x := (1 in data.xs)'), [true]);
  assert.deepEqual(JSON.parse(run('input.xs[i] in [2]; i = j')).map((row) => row.bindings.j), [1]);
  assert.deepEqual(JSON.parse(run('1 in input.xss[i]; i = j')).map((row) => row.bindings.j), [0]);
});

test('negation and rules', () => {
  assert.equal(run('not 1 in [2]'), '[{"expressions":[{"text":"not 1 in [2]","value":true}]}]');
  assert.equal(run('not 1 in [1]'), '[]');
  assert.equal(run('not 1, 2 in [2, 3]'), '[{"expressions":[{"text":"not 1, 2 in [2, 3]","value":true}]}]');
  const p = (module) => JSON.parse(rego({ modules: [module], query: 'data.test.p = x' }))
    .map((row) => row.bindings?.x);
  assert.deepEqual(p('package test\np if { not "foo" in ["fox"] }\n'), [true]);
  assert.deepEqual(p('package test\np := x if { x := 1 in {2} }\n'), [false]);
  assert.deepEqual(p('package test\nxs contains 1\nxs contains 2\np if { 2 in xs }\n'), [true]);
  assert.deepEqual(p('package test\nf(a) := a in [1, 2]\np := f(3)\n'), [false]);
});
