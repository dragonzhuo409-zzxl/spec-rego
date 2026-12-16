// L017-else: keywords as names. A rule or a literal that opens with a keyword and a dot (`else.x := 1`,
// `default.y := 2`, `not.z`) is over a ref, as OPA reads it (src/core/keyword-refs.js, which this leaf carries).

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const moduleOf = (text) => [`package t\n\n${text}\n`];

// A rule beside a default rule: one that never holds.
const OTHER = '\n\nx := 2 if {\n\tfalse\n}';

// The bindings of the query's one answer, as JSON text; the error's code where it throws.
const answer = (query, text) => {
  try {
    const rows = JSON.parse(rego({ query, modules: text === undefined ? [] : moduleOf(text) }));
    return JSON.stringify(rows.map((row) => row.bindings ?? true));
  } catch (error) {
    return error.code;
  }
};

test('a rule head that opens with a keyword and a dot is a ref', () => {
  const text = 'default.x := 1\n\nimport.y := 2\n\np := 3\nin.z := 4\n\nq if {\n\ttrue\n}\n\nelse.w := 5';
  assert.equal(answer('data.t = v', text), '[{"v":{"default":{"x":1},"else":{"w":5},"import":{"y":2},"in":{"z":4},"p":3,"q":true}}]');
  assert.equal(answer('data.t.in.z = v; data.t.default.x = w', text), '[{"v":4,"w":1}]');
});

test('a body literal that opens with a keyword and a dot is an expression over a ref', () => {
  const heads = 'not.a := true\n\nsome.b := 1\n\nevery.c := 2\n\nwith.d := 3\n\ntrue.e := 4\n\nnull.f := 5\n\nif.g := 6';
  const body = 'p if {\n\tnot.a\n\tsome.b == 1\n\tevery.c == 2\n\twith.d == 3\n\ttrue.e == 4\n\tnull.f == 5\n\tif.g == 6\n}';
  assert.equal(answer('data.t.p = v', `${heads}\n\n${body}`), '[{"v":true}]');
  assert.equal(answer('data.t.p = v', `${heads.replace('some.b := 1', 'some.b := 0')}\n\n${body}`), '[]');
});

test('the keywords keep their meaning where no dot follows', () => {
  assert.equal(answer('data.t = v', `default x := 1${OTHER}`), '[{"v":{"x":1}}]');
  assert.equal(answer('data.t.p = v', 'p if {\n\tnot x\n}\n\nx := false'), '[{"v":true}]');
  assert.equal(answer('data.t.p = v', 'p if {\n\tnot.x\n}\n\nnot.x := false'), '[]');
  assert.equal(answer('data.t.q = v', 'import data.t.p\n\np := 1\n\nq := p'), '[{"v":1}]');
});

test('a text read after a keyword-ref text is read on its own', () => {
  // The same keyword at the same place, with and without the dot, one text after the other.
  assert.equal(answer('data.t = v', `default.x := 1${OTHER}`), '[{"v":{"default":{"x":1}}}]');
  assert.equal(answer('data.t = v', `default x := 1${OTHER}`), '[{"v":{"x":1}}]');
  assert.equal(answer('data.t = v', `default.x := 1${OTHER}`), '[{"v":{"default":{"x":1}}}]');
  // After a parse that stopped halfway, and after a text the lexer refused.
  assert.equal(answer('v = 1', 'default.x := ['), 'rego_parse_error');
  assert.equal(answer('data.t = v', `default x := 1${OTHER}`), '[{"v":{"x":1}}]');
  assert.equal(answer('v = 1', 'p if {\n\tnot.a "'), 'rego_parse_error');
  assert.equal(answer('data.t.p = v', 'p if {\n\tnot x\n}\n\nx := false'), '[{"v":true}]');
  assert.equal(answer('data.if.q ] x'), 'rego_parse_error');
  assert.equal(answer('"ab" if'), 'rego_parse_error');
  assert.equal(answer('not.x ] 1'), 'rego_parse_error');
  assert.equal(answer('not input'), '[true]');
});

test('a ref through a keyword reads the rule', () => {
  assert.equal(answer('data.t.p = v', 'p := data.t.in.x\n\nin.x := 7'), '[{"v":7}]');
  assert.equal(answer('data.t.with.x = v', 'with.x := "w"'), '[{"v":"w"}]');
});
