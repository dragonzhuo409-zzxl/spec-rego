import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const functions = `package app
f(x) := x
g(x) := [x]
h(x) := {"h": x}
fixed(0) := "zero"
two(a, b) := [a, b]
length(xs) := count(xs)
add(a, b) := a + b
`;

function run(query, options = {}) {
  return JSON.parse(rego({ modules: [functions], ...options, query }));
}

function values(query, options) {
  return run(query, options).map(({ expressions }) => expressions.at(-1).value);
}

const replacements = [
  ['qualified user function', 'data.app.f(3) with data.app.f as data.app.g', [[3]]],
  ['builtin for a user function', 'data.app.f([1, 2]) with data.app.f as count', [2]],
  ['user function for a builtin', 'count([1, 2]) with count as data.app.g', [[[1, 2]]]],
  ['call builtin directly', 'plus(1, 2) with plus as 9', [9]],
  ['arithmetic infix operator', '1 + 2 with plus as 9', [9]],
  ['comparison infix operator', '1 == 2 with equal as true', [true]],
  ['builtin to builtin', 'plus(9, 4) with plus as minus', [5]],
  ['boolean value returned by a mock', 'count([1]) with count as false', [false]],
  ['null value returned by a mock', 'data.app.f(1) with data.app.f as null', [null]],
  ['constant bypasses the original argument pattern', 'data.app.fixed(1) with data.app.fixed as "mock"', ['mock']],
  ['user replacement checks its own argument pattern', 'data.app.f(1) with data.app.f as data.app.fixed', []],
  ['constant mock requires defined arguments', 'count(input.missing) with count as 42', []],
  ['undefined RHS aborts the literal', 'true with plus as input.missing', []],
  ['an earlier undefined RHS still aborts a repeated target', 'count([]) with count as input.missing with count as 5', []],
  ['same target twice uses the later constant', 'count([]) with count as 5 with count as 7', [7]],
  ['same target twice uses the later replacement function', 'data.app.f(1) with data.app.f as 5 with data.app.f as data.app.g', [[1]]],
  ['assignment target is accepted and assignment still binds', 'x := 3 with assign as 9; x', [3]],
  ['negated call can see false returned by the mock', 'not count([]) with count as false', [true]],
  ['negated call still requires its lifted argument', 'not count(input.missing) with count as false', []],
];

for (const [name, query, expected] of replacements) {
  test(name, () => assert.deepEqual(values(query), expected));
}

test('module-local target and replacement names are resolved', () => {
  const modules = [`${functions}result := v if v := f(2) with f as g`];
  assert.deepEqual(values('data.app.result', { modules }), [[2]]);
});

test('import aliases identify the same function as qualified refs', () => {
  const modules = [functions, 'package policy\nimport data.app.f as original\nimport data.app.g as substitute\n'
    + 'v := x if x = original(3) with original as substitute'];
  assert.deepEqual(values('data.policy.v', { modules }), [[3]]);
});

test('a bare builtin name can be a declared local replacement value', () => {
  const rows = run('count := 8; data.app.f(5, out) with data.app.f as count');
  assert.deepEqual(rows[0].bindings, { count: 8, out: 8 });
});

test('aliases execute the original replacement function even if that name is also mocked', () => {
  const query = '[data.app.f(2), data.app.g(3)] with data.app.f as data.app.g with data.app.g as data.app.h';
  assert.deepEqual(values(query), [[[2], { h: 3 }]]);
});

test('a chain back to the original function terminates', () => {
  const query = '[data.app.f(2), data.app.g(3)] with data.app.f as data.app.g with data.app.g as data.app.f';
  assert.deepEqual(values(query), [[[2], 3]]);
});

test('a replacement can call the original target and can introduce a new inner mock', () => {
  const modules = [`${functions}mock(x) := [before, nested, after] if {
  before = f(x)
  nested = f(x) with f as 7
  after = f(x)
}`];
  assert.deepEqual(values('data.app.f(2) with data.app.f as data.app.mock', { modules }), [[2, 7, 2]]);
});

test('function and builtin aliases suspend surrounding mocks while keeping document replacements', () => {
  const modules = [`${functions}mock(x) := [f(x), length([x]), input.v, data.cfg.v]`];
  const query = 'data.app.f(3) with data.app.f as data.app.mock with count as 20 with input.v as 4 with data.cfg.v as 5';
  assert.deepEqual(values(query, { modules }), [[3, 1, 4, 5]]);
});

test('all modifier terms see the caller scope and restore it for the next literal', () => {
  const query = 'a = [data.app.f(1), input.x, data.cfg] with input.x as 8 '
    + 'with data.app.f as input.x with data.cfg as data.app.f(6); b = data.app.f(4)';
  const [row] = run(query, { input: '{"x":3}' });
  assert.deepEqual(row.bindings, { a: [3, 8, 6], b: 4 });
});

test('an inner document-only with retains the enclosing mock', () => {
  const modules = [`${functions}inner := v if v = f(input.v) with input.v as 7 with data.cfg as 8`];
  const query = 'first = data.app.inner with data.app.f as 4; last = data.app.inner';
  assert.deepEqual(run(query, { modules })[0].bindings, { first: 4, last: 7 });
});

test('the output argument unifies and retains the original expression text', () => {
  const query = 'data.app.f(1, [a, b]) with data.app.f as [2, 3]';
  assert.deepEqual(run(query), [{ bindings: { a: 2, b: 3 }, expressions: [{ text: query, value: true }] }]);
});

test('a builtin statement can bind its output under a mock', () => {
  const modules = [`${functions}size := n if count([1], n) with count as 42`];
  assert.deepEqual(values('data.app.size', { modules }), [42]);
  assert.deepEqual(values('count([1], 1) with count as 42'), []);
});

test('an explicit output can capture false for every backtracking replacement', () => {
  const query = 'count([1], n) with count as [false, 8][i]';
  assert.deepEqual(run(query).map(({ bindings }) => bindings), [{ i: 0, n: false }, { i: 1, n: 8 }]);
});

test('an iterating RHS filters a false expression result but preserves the other binding', () => {
  const query = 'data.app.f(1) with data.app.f as [false, 8][i]';
  assert.deepEqual(run(query), [{ bindings: { i: 1 }, expressions: [{ text: query, value: 8 }] }]);
});

test('output matching uses the caller mocks after returning from an alias', () => {
  const query = 'data.app.f(3, data.app.h(2)) with data.app.f as data.app.g with data.app.h as [3]';
  assert.deepEqual(values(query), [true]);
});

test('dependent virtual rules are evaluated once per replacement alternative', () => {
  const modules = [`${functions}v := f(0)\nsnapshot := v`];
  const query = 'x = data.app.snapshot with data.app.f as input.mocks[_]';
  assert.deepEqual(run(query, { modules, input: '{"mocks":[5,6]}' }).map(({ bindings }) => bindings), [{ x: 5 }, { x: 6 }]);
});

test('virtual replacement values can read the installed document overrides', () => {
  const modules = [`${functions}replacement := input.v`];
  const query = 'count([], n) with count as data.app.replacement with input.v as 5';
  assert.deepEqual(run(query, { modules, input: '{"v":2}' })[0].bindings, { n: 5 });
});

test('non-strict builtin errors skip one alternative of a replacement value', () => {
  const query = 'data.app.f(1) with data.app.f as 12 / input.divisors[_]';
  assert.deepEqual(values(query, { input: '{"divisors":[0,2,4]}' }), [3, 6]);
});

const type = 'rego_type_error';
const compile = 'rego_compile_error';
const prefix = 'with keyword replacing built-in function: ';
const errors = [
  ['user to user arity mismatch', 'true with data.app.f as data.app.two', type, 'data.app.f: arity mismatch'],
  ['user to builtin arity mismatch', 'true with data.app.f as plus', type, 'data.app.f: arity mismatch'],
  ['builtin to user arity mismatch', 'true with count as data.app.two', type, 'count: arity mismatch'],
  ['builtin to builtin arity mismatch', 'true with count as plus', type, 'count: arity mismatch'],
  ['incompatible builtin input signatures', 'true with count as abs', type, 'count: arity mismatch'],
  ['incompatible user function and builtin input signatures', 'true with count as data.app.numeric', type,
    'count: arity mismatch', { modules: [`${functions}numeric(x) := x + 1`] }],
  ['equality cannot be replaced', 'true with eq as 1', compile, `${prefix}replacement of "eq" invalid`],
  ['internal member_2 cannot be replaced', 'true with internal.member_2 as 1', compile,
    `${prefix}replacement of internal function "internal.member_2" invalid`],
  ['internal member_3 cannot be replaced', 'true with internal.member_3 as data.app.two', compile,
    `${prefix}replacement of internal function "internal.member_3" invalid`],
  ['walk is a relation', 'true with walk as 1', compile, `${prefix}target must not be a relation`],
  ['metadata chain cannot be replaced', 'true with rego.metadata.chain as []', compile,
    `${prefix}replacement of "rego.metadata.chain" invalid`],
  ['metadata rule cannot be replaced', 'true with rego.metadata.rule as {}', compile,
    `${prefix}replacement of "rego.metadata.rule" invalid`],
  ['unknown targets retain the target error', 'true with nothing as 1', type,
    'with keyword target must reference existing input, data, or a function'],
  ['an unbound replacement variable is unsafe', 'true with data.app.f as missing', 'rego_unsafe_var_error',
    'var missing is unsafe'],
  ['strict builtin error evaluates the RHS before applying the mock', 'count([]) with count as 1 / input.zero',
    'eval_builtin_error', 'div: divide by zero', { strict: true, input: '{"zero":0}' }],
  ['a mismatch in an unused branch fails compilation', 'true', type, 'data.app.f: arity mismatch',
    { modules: [`${functions}unused if { false; f(1) with f as two }`] }],
];

for (const [name, query, code, message, options] of errors) {
  test(name, () => assert.throws(() => run(query, options), { name: 'RegoError', code, message }));
}
