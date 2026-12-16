// L021-not: negation. Undefined and `false` are true under `not`, every other defined value is not, and
// bindings made while trying the inner expression never leak out.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const run = (query, extra = {}) => rego({ query, ...extra });
const row = (text) => `[{"expressions":[{"text":${JSON.stringify(text)},"value":true}]}]`;

function fails(query, code, message, extra = {}) {
  assert.throws(() => rego({ query, ...extra }), (err) => {
    assert.deepEqual([err.name, err.code, err.message], ['RegoError', code, message]);
    return true;
  });
}

test('undefined and false hold, every other value does not', () => {
  assert.equal(run('not false'), row('not false'));
  assert.equal(run('not input.missing', { input: '{}' }), row('not input.missing'));
  assert.equal(run('not 1 == 2'), row('not 1 == 2'));
  assert.equal(run('not true = false'), row('not true = false'));
  for (const query of ['not true', 'not 0', 'not ""', 'not null', 'not []', 'not 1 == 1', 'not true = true']) {
    assert.equal(run(query), '[]', query);
  }
});

test('a call, a membership and a rule are negated by their answer', () => {
  assert.equal(run('x := 1; not x in [2, 3]'),
    '[{"bindings":{"x":1},"expressions":[{"text":"x := 1","value":true},{"text":"not x in [2, 3]","value":true}]}]');
  assert.equal(run('not "foo" in ["fox"]'), row('not "foo" in ["fox"]'));
  const modules = ['package t\np if { not q }\nq := false\nr if { not s }\ns := 1 if { false }'];
  assert.equal(run('data.t = x', { modules }),
    '[{"bindings":{"x":{"p":true,"q":false,"r":true}},"expressions":[{"text":"data.t = x","value":true}]}]');
});

test('bindings do not leak, and the bound variable is the one read', () => {
  assert.equal(run('y := "v0"; not data.q[y]', { data: '{"q":{"v1":true}}' }),
    '[{"bindings":{"y":"v0"},"expressions":[{"text":"y := \\"v0\\"","value":true},{"text":"not data.q[y]","value":true}]}]');
  assert.equal(run('y := "v1"; not data.q[y]', { data: '{"q":{"v1":true}}' }), '[]');
  assert.equal(run('not { y := 2; y == 3 }'), row('not { y := 2; y == 3 }'));
});

test('a variable a later literal binds is read after it', () => {
  const modules = ['package t\np := a if { not a = f(1); a = f(2) }\nf(x) := x'];
  assert.equal(run('data.t.p = x', { modules }),
    '[{"bindings":{"x":2},"expressions":[{"text":"data.t.p = x","value":true}]}]');
  fails('not x == 1', 'rego_unsafe_var_error', 'var x is unsafe');
  fails('not { x == 1 }', 'rego_unsafe_var_error', 'var x is unsafe');
  fails('x := 1; not y := x', 'rego_compile_error', 'cannot assign vars inside negated expression');
});

test('the explicit body enumerates, and grouping negates the whole', () => {
  assert.equal(run('not { some x in [1, 2]; x == 3 }'), row('not { some x in [1, 2]; x == 3 }'));
  assert.equal(run('not { some x in [1, 2]; x == 2 }'), '[]');
  assert.equal(run('not { input.a; input.b }', { input: '{"a":true}' }), row('not { input.a; input.b }'));
  assert.equal(run('not (input.a or input.b)', { input: '{}' }), row('not (input.a or input.b)'));
  assert.equal(run('not (input.a or input.b)', { input: '{"b":true}' }), '[]');
  assert.equal(run('a := 2; not { a := 1; a == 3 }; a == 2'),
    '[{"bindings":{"a":2},"expressions":[{"text":"a := 2","value":true},'
    + '{"text":"not { a := 1; a == 3 }","value":true},{"text":"a == 2","value":true}]}]');
});

test('a builtin error inside is undefined, strict makes it the answer', () => {
  // In a query the erroring term is taken out of the negation and evaluated around it, so the
  // query is undefined; in a rule `==` reads as unification and the negation holds.
  assert.equal(run('not 1 / 0 == 1'), '[]');
  fails('not 1 / 0 == 1', 'eval_builtin_error', 'div: divide by zero', { strict: true });
  const modules = ['package t\nimport future.keywords.not\np if { not 1 / 0 == 1 }'];
  assert.equal(run('data.t.p = x', { modules }),
    '[{"bindings":{"x":true},"expressions":[{"text":"data.t.p = x","value":true}]}]');
});

test('a conflict inside passes through, and `with` applies inside', () => {
  const modules = ['package t\np if { not q }\nq := 1\nq := 2'];
  fails('data.t.p = x', 'eval_conflict_error',
    'rule data.t.q produced conflicting values:\n  1 at module-0.rego:3\n  2 at module-0.rego:4', { modules });
  assert.equal(run('not input.x with input as {"x": false}'), row('not input.x with input as {"x": false}'));
  assert.equal(run('not input.x with input as {"x": true}'), '[]');
});

test('a wildcard in a plain negation is unsafe', () => {
  fails('not input.xs[_] == 2', 'rego_unsafe_var_error', 'var _ is unsafe', { input: '{"xs":[1,3]}' });
  fails('not count([1], _)', 'rego_unsafe_var_error', 'var _ is unsafe');
  fails('x := 1; not x == _', 'rego_unsafe_var_error', 'var _ is unsafe');
  fails('not count(_, 1)', 'rego_unsafe_var_error', 'var _ is unsafe');
  fails('not {x := 1; x == _}', 'rego_unsafe_var_error', 'var _ is unsafe');
});

test('a `with` value and a captured variable are bound around the negation', () => {
  assert.equal(run('not input.x with input as y; y = {"x": false}'),
    '[{"bindings":{"y":{"x":false}},"expressions":[{"text":"y = {\\"x\\": false}","value":true},'
    + '{"text":"not input.x with input as y","value":true}]}]');
  assert.equal(run('not {x = 1}; x = 3'),
    '[{"bindings":{"x":3},"expressions":[{"text":"x = 3","value":true},{"text":"not {x = 1}","value":true}]}]');
  assert.equal(run('not (x = 1 or x = 2); x = 3'),
    '[{"bindings":{"x":3},"expressions":[{"text":"x = 3","value":true},'
    + '{"text":"not (x = 1 or x = 2)","value":true}]}]');
  assert.equal(run('not {x = 1}'), '[]');
});

test('a chain of unifications binds the negation in dependency order', () => {
  assert.equal(run('not x == 1; x = y; y = 2'),
    '[{"bindings":{"x":2,"y":2},"expressions":[{"text":"y = 2","value":true},'
    + '{"text":"x = y","value":true},{"text":"not x == 1","value":true}]}]');
  assert.equal(run('not x == 1; x = y; y = 1'), '[]');
});

test('a grouping or explicit body stands as an operand inside a negation', () => {
  assert.equal(run('not {(input.a or input.b); input.c}', { input: '{}' }),
    row('not {(input.a or input.b); input.c}'));
  assert.equal(run('not ((input.a or input.b) and input.c)', { input: '{}' }),
    row('not ((input.a or input.b) and input.c)'));
  assert.equal(run('not ({input.a; input.b} or input.c)', { input: '{}' }),
    row('not ({input.a; input.b} or input.c)'));
  assert.equal(run('not {{1} == {1}}'), '[]');
});

test('a builtin error in an explicit body ends only its branch', () => {
  assert.equal(run('not {some x in [0, 1]; y := 1 / x; y == 1}'), '[]');
  fails('not {some x in [0, 1]; y := 1 / x; y == 1}', 'eval_builtin_error', 'div: divide by zero',
    { strict: true });
});

test('a negation in an `every` reads a later binding, and membership does not bind', () => {
  assert.equal(run('every v in [1, 2] {not v == x; x = 3}'),
    row('every v in [1, 2] {not v == x; x = 3}'));
  fails('every v in [1] {not v == x}', 'rego_unsafe_var_error', 'var x is unsafe');
  fails('every v in [1] {v > x}', 'rego_unsafe_var_error', 'var x is unsafe');
  fails('x in [1, 2]', 'rego_unsafe_var_error', 'var x is unsafe');
  fails('not x == 3; x in ys; ys = [1]', 'rego_unsafe_var_error', 'var x is unsafe');
  fails('x in [x]', 'rego_unsafe_var_error', 'var x is unsafe');
});

test('not.foo is a ref, and a set or object term is a term', () => {
  const modules = ['package t\np if { not.foo == 1 }\nnot.foo := 1'];
  assert.equal(run('data.t.p = x', { modules }),
    '[{"bindings":{"x":true},"expressions":[{"text":"data.t.p = x","value":true}]}]');
  assert.equal(run('not {1, 2}'), '[]');
  assert.equal(run('not {"a": 1}'), '[]');
});
