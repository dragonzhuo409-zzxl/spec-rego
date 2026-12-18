// L065-json-marshal: json.marshal, Go's encoding/json over ast.JSON (DESIGN.md "Leaves").

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const marshal = (query, opts = {}) => {
  const rows = JSON.parse(rego({ modules: [], query: `x := json.marshal(${query})`, ...opts }));
  return rows[0].bindings.x;
};

test('scalars, numbers keep their text, sets and objects', () => {
  assert.equal(marshal('null'), 'null');
  assert.equal(marshal('true'), 'true');
  assert.equal(marshal('1.50e3'), '1.50e3');
  assert.equal(marshal('"a"'), '"a"');
  assert.equal(marshal('[1, {2, 1}, {"b": 1, "a": 2}]'), '[1,[1,2],{"a":2,"b":1}]');
  assert.equal(marshal('set()'), '[]');
  assert.equal(marshal('{}'), '{}');
  assert.equal(marshal('[]'), '[]');
});

test('non-string keys are their JSON text; a collision keeps the later', () => {
  assert.equal(marshal('{1: "a", "1": "b"}'), '{"1":"b"}');
  assert.equal(marshal('{[1, 2]: "a", true: "b", null: "c"}'), '{"[1,2]":"a","null":"c","true":"b"}');
  assert.equal(marshal('{{1, 2}: "a"}'), '{"[1,2]":"a"}');
});

test('Go string escaping: HTML, controls, U+2028, DEL as itself', () => {
  assert.equal(marshal('"<a>&"'), '"\\u003ca\\u003e\\u0026"');
  assert.equal(marshal('"a\\nb\\tc\\rd"'), '"a\\nb\\tc\\rd"');
  assert.equal(marshal('"\\u0008\\u000c\\u0001"'), '"\\u0008\\u000c\\u0001"');
  assert.equal(marshal('"\\u2028\\u2029"'), '"\\u2028\\u2029"');
  assert.equal(marshal('"\\u007f"'), '"\u007f"');
  assert.equal(marshal('{"<k>": 1}'), '{"\\u003ck\\u003e":1}');
});
