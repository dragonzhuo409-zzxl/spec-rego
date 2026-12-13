// L054-types: every is_* and type_name over each Rego type.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const value = (query) => JSON.parse(rego({ query }))[0].bindings.x;

test('type_name names each type', () => {
  assert.equal(value('x := type_name(null)'), 'null');
  assert.equal(value('x := type_name(true)'), 'boolean');
  assert.equal(value('x := type_name(1.5)'), 'number');
  assert.equal(value('x := type_name("s")'), 'string');
  assert.equal(value('x := type_name([1])'), 'array');
  assert.equal(value('x := type_name({"a": 1})'), 'object');
  assert.equal(value('x := type_name({1, 2})'), 'set');
});

test('is_* agree with type_name, collections are not objects', () => {
  assert.equal(value('x := is_object([1])'), false);
  assert.equal(value('x := is_object({1})'), false);
  assert.equal(value('x := is_object({"a": 1})'), true);
  assert.equal(value('x := is_null(null)'), true);
  assert.equal(value('x := is_number("1")'), false);
  assert.equal(value('x := is_array({1})'), false);
  assert.equal(value('x := is_set({1})'), true);
});
