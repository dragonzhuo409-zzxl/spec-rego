// L017-else: `else` chains of complete rules and functions. Expected outcomes are OPA v1.23.0's; a row is written as
// [its expressions' values, its bindings], an error as its code and message (a parse error as its code alone).

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const rowsOf = (arg) => JSON.parse(rego(arg)).map((row) => [row.expressions.map((e) => e.value), row.bindings ?? {}]);
const failure = (err) => (err.code === 'rego_parse_error' ? err.code : `${err.code}: ${err.message}`);

test('the first rule of the chain that holds gives the value', () => {
  assert.equal(JSON.stringify(rowsOf({ modules: ['package t\np := 1 if { input.a } else := 2 if { input.b } else := 3'], query: 'data.t.p', input: '{"a":true,"b":true}' })), '[[[1],{}]]');
});

test('the second', () => {
  assert.equal(JSON.stringify(rowsOf({ modules: ['package t\np := 1 if { input.a } else := 2 if { input.b } else := 3'], query: 'data.t.p', input: '{"b":true}' })), '[[[2],{}]]');
});

test('the last, which has no body', () => {
  assert.equal(JSON.stringify(rowsOf({ modules: ['package t\np := 1 if { input.a } else := 2 if { input.b } else := 3'], query: 'data.t.p', input: '{}' })), '[[[3],{}]]');
});

test('a chain none of whose rules holds is undefined', () => {
  assert.equal(JSON.stringify(rowsOf({ modules: ['package t\np := 1 if { input.a } else := 2 if { input.b }'], query: 'data.t.p', input: '{}' })), '[]');
});

test('an else with no value is true', () => {
  assert.equal(JSON.stringify(rowsOf({ modules: ['package t\np := "x" if { input.a } else if { input.b }'], query: 'data.t.p', input: '{"b":1}' })), '[[[true],{}]]');
});

test('a false value is a value: the chain stops there', () => {
  assert.equal(JSON.stringify(rowsOf({ modules: ['package t\np := false if { input.a } else := 2'], query: 'data.t.p', input: '{"a":1}' })), '[[[false],{}]]');
});

test('a function chain, first rule', () => {
  assert.equal(JSON.stringify(rowsOf({ modules: ['package t\nf(x) := "one" if { x = 1 } else := "two" if { x = 2 } else := "many"'], query: 'data.t.f(1)' })), '[[["one"],{}]]');
});

test('a function chain, last rule', () => {
  assert.equal(JSON.stringify(rowsOf({ modules: ['package t\nf(x) := "one" if { x = 1 } else := "two" if { x = 2 } else := "many"'], query: 'data.t.f(7)' })), '[[["many"],{}]]');
});

test('a function chain with patterns in the arguments', () => {
  assert.equal(JSON.stringify(rowsOf({ modules: ['package t\nf(1) := "one"\nf(x) := "two" if { x = 2 } else := "other"'], query: 'data.t.f(2)' })), '[[["two"],{}]]');
});

test('two chains that give different values conflict', () => {
  assert.throws(() => rego({ modules: ['package t\np := 1 if { input.a } else := 2\np := 3 if { input.b } else := 4'], query: 'data.t.p', input: '{}' }), (err) => err.name === 'RegoError' && failure(err) === 'eval_conflict_error: rule data.t.p produced conflicting values:\n  2 at module-0.rego:2\n  4 at module-0.rego:3');
});

test('rule sets are settled in the order they are read: the first conflict is the first rule\'s', () => {
  const text = 'c := input.x\n\nc := "s"\n\nd := 1 if false else := {"k": 1}\n\nd := [1, 2]';
  const answer = (query) => {
    try {
      return rego({ modules: [`package t\n\n${text}\n`], query, input: '{"x": "a"}' });
    } catch (error) {
      return `${error.code}: ${error.message.split('\n')[0]}`;
    }
  };
  assert.equal(answer('data.t = x'), 'eval_conflict_error: rule data.t.c produced conflicting values:');
  assert.equal(answer('data.t.d = x'), 'eval_conflict_error: rule data.t.d produced conflicting values:');
});

// A conflict names the rule a value came from: for a value of a chain, the `else`, at its keyword's line.
const conflictOf = (module, query) => {
  try {
    rego({ modules: [module], query });
  } catch (err) {
    return `${err.code}: ${err.message}`;
  }
  return null;
};

test('a function conflict lists the lines of the else that gave each value', () => {
  const module = 'package test\n\nq(_) if {\n\tfalse\n}\n\nelse := true\n\nq(_) if {\n\tfalse\n}\n\nelse := false\n';
  assert.equal(conflictOf(module, 'data.test.q(1)'), 'eval_conflict_error: function data.test.q produced conflicting values for the same inputs:\n  true at module-0.rego:7\n  false at module-0.rego:13');
});

test('a definition without a chain keeps its own line beside one with a chain', () => {
  const module = 'package test\n\nq(_) := 3\n\nq(_) := 1 if {\n\tfalse\n} else := 2\n';
  assert.equal(conflictOf(module, 'data.test.q(1)'), 'eval_conflict_error: function data.test.q produced conflicting values for the same inputs:\n  3 at module-0.rego:3\n  2 at module-0.rego:7');
});

test('the line of an else is its own: equal texts earlier, comments and lines before the package do not move it', () => {
  const module = '\n# lead\npackage test\n\np := 0 if { false }\nelse := 1\n\nq := 7 if { false }\n# else := 1\nelse := 1\n\nq := 2 if { false }\nelse := 3\n';
  assert.equal(conflictOf(module, 'data.test.q'), 'eval_conflict_error: rule data.test.q produced conflicting values:\n  1 at module-0.rego:10\n  3 at module-0.rego:13');
});
