// L024-some-in: `some x in xs` and `some k, v in xs`, iteration with patterns (DESIGN.md
// "Leaves"). Expected outcomes are OPA v1.23.0's.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const bindings = (query, extra = {}) => JSON.parse(rego({ query, ...extra }))
  .map((row) => JSON.stringify(row.bindings ?? {}));

test('iteration over arrays, objects and sets', () => {
  assert.deepEqual(bindings('some x in [3, 1, 2]'), ['{"x":1}', '{"x":2}', '{"x":3}']);
  assert.deepEqual(bindings('some k, v in ["a", "b"]'), ['{"k":0,"v":"a"}', '{"k":1,"v":"b"}']);
  assert.deepEqual(bindings('some k, v in {"b": 2, "a": 1}'), ['{"k":"a","v":1}', '{"k":"b","v":2}']);
  assert.deepEqual(bindings('some x in {"b": 2, "a": 1}'), ['{"x":1}', '{"x":2}']);
  assert.deepEqual(bindings('some x in {3, 1, 2}'), ['{"x":1}', '{"x":2}', '{"x":3}']);
  assert.deepEqual(bindings('some k, v in {3, 1}'), ['{"k":1,"v":1}', '{"k":3,"v":3}']);
  assert.deepEqual(bindings('some x in [1, 1]'), ['{"x":1}', '{"x":1}']);
});

test('no pairs: empty, scalar and undefined domains', () => {
  assert.deepEqual(bindings('some x in []'), []);
  assert.deepEqual(bindings('some k, v in {}'), []);
  assert.deepEqual(bindings('some x in set()'), []);
  assert.deepEqual(bindings('some x in 5'), []);
  assert.deepEqual(bindings('some x in "abc"'), []);
  assert.deepEqual(bindings('some x in null'), []);
  assert.deepEqual(bindings('some x in input.xs', { input: '{}' }), []);
});

test('patterns as key and value', () => {
  assert.deepEqual(bindings('some [a, b] in [[1, 2], [3]]'), ['{"a":1,"b":2}']);
  assert.deepEqual(bindings('some {"a": a} in [{"a": 1}, {"b": 2}]'), ['{"a":1}']);
  assert.deepEqual(bindings('some "foo" in ["foo", "bar"]'), ['{}']);
  assert.deepEqual(bindings('some "foo" in ["bar"]'), []);
  assert.deepEqual(bindings('some "a", v in {"a": 1, "b": 2}'), ['{"v":1}']);
  assert.deepEqual(bindings('some k, 2 in {"a": 1, "b": 2}'), ['{"k":"b"}']);
  assert.deepEqual(bindings('some {"a": a}, v in {{"a": 1}: "x"}'), ['{"a":1,"v":"x"}']);
  assert.deepEqual(bindings('some x, x in {10, 20}'), ['{"x":10}', '{"x":20}']);
  assert.deepEqual(bindings('some x, x in [10, 20]'), []);
  assert.deepEqual(bindings('some _, v in {"a": 1}'), ['{"v":1}']);
});

test('domains from documents and locals, then filtering', () => {
  assert.deepEqual(bindings('some x in input', { input: '[1, 2]' }), ['{"x":1}', '{"x":2}']);
  assert.deepEqual(bindings('xs := [1, 2]; some x in xs; x == 2'), ['{"x":2,"xs":[1,2]}']);
  assert.deepEqual(bindings('some k, v in {"a": [1, 2]}; some x in v'),
    ['{"k":"a","v":[1,2],"x":1}', '{"k":"a","v":[1,2],"x":2}']);
});

test('in rules', () => {
  const modules = ['package test\n\np contains x if {\n\tsome x in [1, 2, 3]\n}\n'];
  assert.deepEqual(bindings('data.test.p = x', { modules }), ['{"x":[1,2,3]}']);
  const object = ['package test\n\np[k] := v if {\n\tsome k, v in {"a": 1, "b": 2}\n}\n'];
  assert.deepEqual(bindings('data.test.p = x', { modules: object }), ['{"x":{"a":1,"b":2}}']);
});
