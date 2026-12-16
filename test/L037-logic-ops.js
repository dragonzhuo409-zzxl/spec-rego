// L037-logic-ops: `and` and `or` under `import rego.v2` or `future.keywords.and`/`.or`, grouping, `not (…)`
// (DESIGN.md "Leaves"). Expected outcomes are OPA v1.23.0's: an operand is a body, it holds when the body holds
// under some environment, and the whole literal then holds once with the environment around it unchanged.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const run = (body, { imports = 'import rego.v2', input = '{"a":true,"b":false,"x":5,"y":0}', strict } = {}) => {
  const modules = [`package test\n${imports}\np if {\n${body}\n}`];
  return JSON.parse(rego({ modules, query: 'data.test.p = x', input, strict })).map((row) => row.bindings.x);
};
const fails = (body, code, message, opts) => {
  assert.throws(() => run(body, opts), (err) => {
    assert.equal(err.code, code);
    if (message !== undefined) assert.equal(err.message, message);
    return true;
  });
};

test('and and or over values, undefined and false', () => {
  assert.deepEqual(run('true and true'), [true]);
  assert.deepEqual(run('true and false'), []);
  assert.deepEqual(run('false or true'), [true]);
  assert.deepEqual(run('false or false'), []);
  assert.deepEqual(run('1 and "x"'), [true]);
  assert.deepEqual(run('null or false'), [true]);
  assert.deepEqual(run('input.zzz or true'), [true]);
  assert.deepEqual(run('input.zzz and true'), []);
  assert.deepEqual(run('input.a and input.x > 0'), [true]);
  assert.deepEqual(run('input.b or input.x < 0'), []);
});

test('the words are enabled per module, by rego.v2 or their own future keyword', () => {
  assert.deepEqual(run('true and true', { imports: 'import future.keywords.and' }), [true]);
  assert.deepEqual(run('false or true', { imports: 'import future.keywords.or' }), [true]);
  fails('true and true', 'rego_parse_error', undefined, { imports: '' });
  fails('true or true', 'rego_parse_error', undefined, { imports: 'import future.keywords.and' });
  fails('true and true', 'rego_parse_error', undefined, { imports: 'import rego.v1' });
  const modules = [
    'package test\nimport rego.v2\np if { input.a or input.b }',
    'package test\nq := or if { or := 1 }',
  ];
  const out = rego({ modules, query: 'data.test = x', input: '{"a":false,"b":true}' });
  assert.deepEqual(JSON.parse(out).map((row) => row.bindings.x), [{ p: true, q: 1 }]);
});

test('and binds tighter than or, not tighter than both, grouping overrides', () => {
  assert.deepEqual(run('true or false and false'), [true]);
  assert.deepEqual(run('false and true or true'), [true]);
  assert.deepEqual(run('not true or true'), [true]);
  assert.deepEqual(run('(true or false) and false'), []);
  assert.deepEqual(run('true and (false or true)'), [true]);
  assert.deepEqual(run('((false or true)) and true'), [true]);
  assert.deepEqual(run('input.a and input.b and input.x > 0'), []);
  assert.deepEqual(run('input.b or input.b or input.a'), [true]);
});

test('explicit bodies are a scope of their own, and bindings do not escape an operand', () => {
  assert.deepEqual(run('{ a := 1; a > 0 } and { a := -1; a < 0 }'), [true]);
  assert.deepEqual(run('a := -100\n{ a := 1; a > 0 } and a == -100'), [true]);
  assert.deepEqual(run('a := 5\n{ a == 5; a := 1; a == 1 } and a == 5'), [true]);
  assert.deepEqual(run('{ x = [1, 2][_]; x == 2 } and true'), [true]);
  fails('x = 1 and x == 1', 'rego_unsafe_var_error', 'var x is unsafe');
  fails('true and x == 1', 'rego_unsafe_var_error', 'var x is unsafe');
  fails('x := 1 and true', 'rego_compile_error', 'cannot assign vars inside implicit and operand');
  fails('true or x := 1', 'rego_compile_error', 'cannot assign vars inside implicit or operand');
});

test('not over a body and over a group, as an operand', () => {
  // A standalone `not { … }` is the negation literal's (L021); as an operand or in a group it is read here.
  assert.deepEqual(run('true and not { input.a; input.b }'), [true]);
  assert.deepEqual(run('true and not { input.a; input.x > 0 }'), []);
  assert.deepEqual(run('true and not (input.b or input.x < 0)'), [true]);
  assert.deepEqual(run('true and not (input.a or input.b)'), []);
  assert.deepEqual(run('(not { false }) and true', { imports: 'import future.keywords.not\nimport future.keywords.and' }), [true]);
  assert.deepEqual(run('true and not { not { false } }'), []);
  assert.deepEqual(run('(not (input.b or input.x < 0)) and true'), [true]);
});

test('short-circuit: the unread operand raises no error, the read one does', () => {
  const modules = ['package test\nimport rego.v2\nq := 1\nq := 2\np if { false and data.test.q == 1 }'
    + '\nr if { true or data.test.q == 1 }\ns if { true and data.test.q == 1 }'];
  const ask = (query) => JSON.parse(rego({ modules, query })).map((row) => row.bindings.x);
  assert.deepEqual(ask('data.test.p = x'), []);
  assert.deepEqual(ask('data.test.r = x'), [true]);
  assert.throws(() => ask('data.test.s = x'), (err) => err.code === 'eval_conflict_error');
});

test('with belongs to the whole literal, or inside the operand it scopes', () => {
  assert.deepEqual(run('input.x > 0 and input.y > 0 with input as {"x": 1, "y": 2}'), [true]);
  assert.deepEqual(run('(input.x > 0 with input.x as 1) and input.x == 5'), [true]);
  assert.deepEqual(run('{ input.x < 2 with input.x as 1 } and input.x == 5'), [true]);
  assert.deepEqual(run('(input.x > 0 or input.y > 0 with input as {"x": 0, "y": 1})'), [true]);
  fails('input.x > 0 with input.x as 1 and true', 'rego_parse_error',
    '`with` modifier is not allowed on operand of `and` (hint: Wrap the operand in `(...)` or `{...}` to scope,'
    + ' or move `with` after the `and` expression to apply it to the whole expression)');
});

test('a set or object operand needs wrapping, some and every belong in braces', () => {
  assert.deepEqual(run('({1, 2}) and true'), [true]);
  assert.deepEqual(run('({"a": 1}) or false'), [true]);
  fails('{1, 2} and true', 'rego_parse_error');
  fails('{} and true', 'rego_parse_error');
  fails('some x in [1] and true', 'rego_parse_error');
  fails('true and every x in [1] { x > 0 }', 'rego_parse_error');
  assert.deepEqual(run('{ some x in [1, 2]; x == 2 } and true'), [true]);
});

test('in a function body, a partial set and under a default', () => {
  const fn = ['package test\nimport rego.v2\nf(x) := y if { y := x + 1; input.a and input.b }\np := f(1)'];
  assert.deepEqual(JSON.parse(rego({ modules: fn, query: 'data.test.p = x', input: '{"a":true,"b":true}' }))
    .map((row) => row.bindings.x), [2]);
  assert.deepEqual(JSON.parse(rego({ modules: fn, query: 'data.test.p = x', input: '{"a":true,"b":false}' })), []);
  const set = ['package test\nimport rego.v2\np contains x if { x := input.xs[_]; x > 0 and x < 10 }'];
  assert.deepEqual(JSON.parse(rego({ modules: set, query: 'data.test.p = x', input: '{"xs":[-1,5,12]}' }))
    .map((row) => row.bindings.x), [[5]]);
  const def = ['package test\nimport rego.v2\ndefault p := false\np if { input.a or input.b }'];
  assert.deepEqual(JSON.parse(rego({ modules: def, query: 'data.test.p = x', input: '{"a":false,"b":false}' }))
    .map((row) => row.bindings.x), [false]);
});
