// L023-in: membership over arrays, objects, sets and other values.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const run = (query, modules = []) => rego({ query, modules });

test('member_2 matches values, not object keys', () => {
  assert.equal(run('x := 1 in [1, 2]'), '[{"bindings":{"x":true},"expressions":[{"text":"x := 1 in [1, 2]","value":true}]}]');
  assert.equal(run('x := "a" in {"a": 1}'), '[{"bindings":{"x":false},"expressions":[{"text":"x := \\"a\\" in {\\"a\\": 1}","value":true}]}]');
  assert.equal(run('x := 1 in {1, 2}'), '[{"bindings":{"x":true},"expressions":[{"text":"x := 1 in {1, 2}","value":true}]}]');
  assert.equal(run('x := 1 in "foo"'), '[{"bindings":{"x":false},"expressions":[{"text":"x := 1 in \\"foo\\"","value":true}]}]');
});

test('member_3 matches key and value pairs', () => {
  assert.equal(run('data.test.p = x', ['package test\np if { "foo", 1 in {"foo": 1} }']), '[{"bindings":{"x":true},"expressions":[{"text":"data.test.p = x","value":true}]}]');
  assert.equal(run('data.test.p = x', ['package test\np if { 1, 2 in [2] in [false, true] }']), '[{"bindings":{"x":true},"expressions":[{"text":"data.test.p = x","value":true}]}]');
});
