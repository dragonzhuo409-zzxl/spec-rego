import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const rowsOf = (query, setup = {}) => JSON.parse(rego({ query, ...setup }));
const valuesOf = (query, setup) => rowsOf(query, setup).map(({ expressions }) => expressions.at(-1).value);
const numbers = ['package app\nfirst := 1\nsecond := 2\n'];
const nested = ['package app.sub\nfirst := 1\nsecond := 2\n'];
const policy = ['package policy\nread := input.x\nconfig := data.settings.x\n'];
const conflicts = ['package app\np := 1\np := 2\n'];
const defaulted = ['package app\ndefault p := 1\np := 2 if input.enabled\n'];

const values = [
  ['whole input, including false', 'input with input as false', [false], { input: 'true' }],
  ['input path on absent input', 'input with input.a.b as 1', [{ a: { b: 1 } }]],
  ['input path on a non-object', 'input with input.x as null', [{ x: null }], { input: '[1,2]' }],
  ['input siblings and untouched keys', 'input with input.a.x as 1 with input.a.y as 2',
    [{ a: { old: 3, x: 1, y: 2 }, keep: true }], { input: '{"a":{"old":3},"keep":true}' }],
  ['same input target', 'input with input.x as 1 with input.x as 2', [{ x: 2 }]],
  ['input parent before child', 'input with input.a as {"y": 1} with input.a.x as 2', [{ a: { x: 2, y: 1 } }]],
  ['input scalar parent before child', 'input with input.a as 1 with input.a.x as 2', [{ a: { x: 2 } }]],
  ['input child before scalar parent', 'input with input.a.x as 1 with input.a as 2', [{ a: 2 }]],
  ['replacement terms see the original input', 'input with input.x as 9 with input.y as input.x',
    [{ x: 9, y: 4 }], { input: '{"x":4}' }],
  ['later terms cannot read earlier data or input replacements',
    '[input, data.a] with input.x as data.a with data.a as input.x',
    [[{ x: 5 }, 8]], { data: '{"a":5}', input: '{"x":8}' }],
  ['undefined replacement', 'true with input as input.missing', [], { input: '{}' }],
  ['undefined replacement on the same target', 'input with input as input.missing with input as 1', []],
  ['undefined replacement under not', 'not input.x with input as input.missing', []],
  ['negation sees the replacement', 'not input.x with input.x as false', [true], { input: '{"x":true}' }],
  ['negation fails against the replacement', 'not input.x with input.x as true', [], { input: '{"x":false}' }],
  ['negated calls read their arguments under the replacement', 'not input.x == 1 with input as {"x":2}', [true]],
  ['a missing eager argument keeps a negated call undefined', 'not input.x == 1 with input as {}', []],
  ['only an equality can negate an undefined direct operand', 'not input.x = 1 with input as {}', [true]],
  ['boolean false with an iterating replacement', 'input with input as [false, 2][_]', [2]],
  ['base data siblings', 'data.cfg with data.cfg.a as 1 with data.cfg.b as 2', [{ a: 1, b: 2, old: 0 }],
    { data: '{"cfg":{"old":0}}' }],
  ['base data duplicate target', 'data.cfg with data.cfg.a as 1 with data.cfg.a as 2', [{ a: 2 }]],
  ['base data scalar ancestor at read time', 'data.cfg with data.cfg.a as 1', [{ a: 1 }], { data: '{"cfg":0}' }],
  ['data parent before child', 'data.cfg with data.cfg as {"a":1} with data.cfg.b as 2', [{ a: 1, b: 2 }]],
  ['data child before parent', 'data.cfg with data.cfg.b as 2 with data.cfg as {"a":1}', [{ a: 1 }]],
  ['direct base lookup uses only the replacement', 'data.cfg.a with data.cfg.a as {"new":1}', [{ new: 1 }],
    { data: '{"cfg":{"a":{"old":2}}}' }],
  ['ancestor base lookup merges the replacement and base data', 'data.cfg with data.cfg.a as {"new":1}',
    [{ a: { new: 1, old: 2 } }], { data: '{"cfg":{"a":{"old":2}}}' }],
  ['data root replacement masks base and virtual children', 'data with data as {"only":1}', [{ only: 1 }],
    { modules: numbers, data: '{"old":2}' }],
  ['data root can be an array', 'data[1] with data as [10,20]', [20], { modules: numbers }],
  ['package replacement masks every rule in the package', 'data.app with data.app as {"third":3}', [{ third: 3 }],
    { modules: numbers }],
  ['a package extent includes base, mocked and surviving virtual siblings', 'data.app with data.app.first as 8',
    [{ first: 8, real: 4, second: 2 }], { data: '{"app":{"real":4}}', modules: numbers }],
  ['a data patch can be read above nested virtual children', 'data.app with data.app.sub.extra as 3',
    [{ sub: { extra: 3, first: 1, second: 2 } }], { modules: nested }],
  ['a replacement bypasses a conflicting complete rule', 'data.app with data.app.p as 9', [{ p: 9 }],
    { modules: conflicts }],
  ['a replacement can change a rule from scalar to object', 'data.app.first.name with data.app.first as {"name":4}',
    [4], { modules: numbers }],
  ['a replacement bypasses a default rule', 'data.app.p with data.app.p as 9', [9], { modules: defaulted }],
  ['a data document mock can replace a partial set', 'data.app.p with data.app.p as {3, 4}', [[3, 4]],
    { modules: ['package app\np contains 1\np contains 2\n'] }],
  ['a data document mock can replace a partial object', 'data.app.p with data.app.p as {"b":3}', [{ b: 3 }],
    { modules: ['package app\np[k] := 1 if k := "a"\n'] }],
  ['a document mock is visible in an unchanged user function', 'data.app.f(1) with data.app as {"a":2}', [2],
    { modules: ['package app\na := 1\nf(x) := a if x = 1\n'] }],
  ['named literal stays evaluable with document replacements', 'data.policy.config with data.settings.x as 3', [3],
    { modules: policy }],
  ['a replacement rule reads original documents', 'input with data.settings.x as 3 with input as data.policy.config',
    [2], { modules: policy, data: '{"settings":{"x":2}}' }],
  ['a non-strict division error makes the replacement undefined', 'input with input.x as input.x / 0', [],
    { input: '{"x":1}' }],
  ['a failing builtin tuple leaves later replacement values available', 'input with input as 12 / input.values[_]',
    [3, 6], { input: '{"values":[0,2,4]}' }],
];

for (const [name, query, expected, setup] of values) {
  test(name, () => assert.deepEqual(valuesOf(query, setup), expected));
}

test('the next literal sees the original input and data', () => {
  const query = 'a = data.policy.read with input.x as 9; b = data.policy.read; '
    + 'c = data.policy.config with data.settings.x as 8; d = data.policy.config';
  const setup = { modules: policy, input: '{"x":1}', data: '{"settings":{"x":2}}' };
  assert.deepEqual(rowsOf(query, setup)[0].bindings, { a: 9, b: 1, c: 8, d: 2 });
});

test('nested modifiers read and restore the enclosing document scope', () => {
  const modules = ['package policy\nread := input\n'
    + 'env := [inner, outer, a, b] if {\n'
    + '  inner = read with input.b as input.a\n'
    + '  outer = input\n'
    + '  a = data.cfg with data.cfg.y as data.cfg.x\n'
    + '  b = data.cfg\n'
    + '}\n'];
  const query = 'data.policy.env with input.a as 9 with data.cfg.x as 8';
  assert.deepEqual(valuesOf(query, { modules }), [[{ a: 9, b: 9 }, { a: 9 }, { x: 8, y: 8 }, { x: 8 }]]);
});

test('replacement values keep their named index bindings and expression text', () => {
  const query = 'x = input.x with input.x as [false, 4][i]';
  assert.deepEqual(rowsOf(query), [
    { bindings: { i: 0, x: false }, expressions: [{ text: query, value: true }] },
    { bindings: { i: 1, x: 4 }, expressions: [{ text: query, value: true }] },
  ]);
});

test('each replacement tuple has a fresh rule cache', () => {
  const query = 'val = data.policy.read with input.x as [4, 5][_]';
  assert.deepEqual(rowsOf(query, { modules: policy }).map((row) => row.bindings), [{ val: 4 }, { val: 5 }]);
});

test('dynamic data dispatch stays lazy across replaced and surviving packages', () => {
  const modules = ['package app.bad\nx := 1\nx := 2\n', 'package app.ok\ny := 3\n'];
  const query = 'v = data.app[k].y with data.app.mock as {"y":4}';
  assert.deepEqual(rowsOf(query, { modules }).map((row) => row.bindings), [{ k: 'mock', v: 4 }, { k: 'ok', v: 3 }]);
});

const errors = [
  ['virtual document parts cannot be replaced', 'true with data.app.p.x as 9',
    'rego_compile_error', 'with keyword cannot partially replace virtual document(s)', { modules: conflicts }],
  ['unused bodies still validate document targets', 'true',
    'rego_compile_error', 'with keyword cannot partially replace virtual document(s)',
    { modules: ['package app\np := {}\nbad if { false; true with p.x as 9 }\n'] }],
  ['non-string target segment', 'true with input[0] as 9', 'eval_conflict_error', 'bad document path'],
  ['bound variable target segment', 'k := "z"; true with data.cfg[k] as 9', 'eval_conflict_error', 'bad document path'],
  ['unknown document target', 'true with cfg.x as 9',
    'rego_type_error', 'with keyword target must reference existing input, data, or a function'],
  ['a strict error in the replacement propagates', 'input with input.x as input.x / 0',
    'eval_builtin_error', 'div: divide by zero', { input: '{"x":1}', strict: true }],
  ['a sibling mock does not mask a rule conflict', 'data.app with data.app.other as 0', 'eval_conflict_error',
    'rule data.app.p produced conflicting values:\n  1 at module-0.rego:2\n  2 at module-0.rego:3',
    { modules: conflicts }],
];

for (const [name, query, code, message, setup] of errors) {
  test(name, () => assert.throws(() => rowsOf(query, setup), { name: 'RegoError', code, message }));
}
