// L017-else: `else` chains on complete rules and functions (DESIGN.md "Rules and documents").
// The first branch that gives a value answers; a branch giving none hands over to the next.

import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';

const run = (modules, query, extra = {}) => rego({ modules, query, ...extra });
const bound = (text, value) =>
  `[{"bindings":{"x":${value}},"expressions":[{"text":${JSON.stringify(text)},"value":true}]}]`;
const x = (modules, extra) => run(modules, 'data.test.p = x', extra);

test('a complete rule takes the first branch that gives a value', () => {
  assert.equal(x(['package test\np := 1 if { true } else := 2']), bound('data.test.p = x', '1'));
  assert.equal(x(['package test\np := 1 if { false } else := 2']), bound('data.test.p = x', '2'));
  const chain = ['package test\np := 1 if { false } else := 2 if { false } else := 3'];
  assert.equal(x(chain), bound('data.test.p = x', '3'));
  const first = ['package test\np := 1 if { false } else := 2 if { true } else := 3'];
  assert.equal(x(first), bound('data.test.p = x', '2'));
  assert.equal(x(['package test\np if { false } else if { true }']), bound('data.test.p = x', 'true'));
  assert.equal(x(['package test\np = 1 if { false } else = [2]']), bound('data.test.p = x', '[2]'));
  const ground = ['package test\np.q := 1 if { false } else := 2 if { false } else := 3'];
  assert.equal(run(ground, 'data.test.p.q = x'), bound('data.test.p.q = x', '3'));
});

test('a branch whose head is undefined hands over, as one whose body does not hold', () => {
  assert.equal(x(['package test\np := input.x if { true } else := 2']), bound('data.test.p = x', '2'));
  const chain = ['package test\np := 1 if { false } else := input.x if { true } else := 3'];
  assert.equal(x(chain), bound('data.test.p = x', '3'));
  assert.equal(x(['package test\np := 1 if { false } else := 2 if { false }']), '[]');
  const vars = ['package test\np := [1, y] if { y := 0; false } else := [2, y] if { y := input.y }'];
  assert.equal(x(vars, { input: '{"y":7}' }), bound('data.test.p = x', '[2,7]'));
});

test('a builtin failure in a branch is undefined, and strict makes it the answer', () => {
  const modules = ['package test\np := 1 if { 1 / 0 == 1 } else := 2 if { false } else := 3'];
  assert.equal(x(modules), bound('data.test.p = x', '3'));
  assert.throws(
    () => x(modules, { strict: true }),
    (err) => err.code === 'eval_builtin_error' && err.message === 'div: divide by zero',
  );
  const head = ['package test\np := 1 / 0 if { true } else := 2'];
  assert.equal(x(head), bound('data.test.p = x', '2'));
});

test('definitions with chains agree, conflict, and fall back to the default', () => {
  const agree = ['package test\np := 1 if { false } else := 2 if { false } else := 3\np := 3'];
  assert.equal(x(agree), bound('data.test.p = x', '3'));
  const clash = ['package test\np if { false } else := true\np if { false } else := false'];
  assert.throws(
    () => x(clash),
    (err) => err.code === 'eval_conflict_error'
      && err.message === 'rule data.test.p produced conflicting values:\n'
        + '  true at module-0.rego:2\n  false at module-0.rego:3',
  );
  const many = ['package test\nxs := {1, 2}\np := 0 if { false } else := xs[_]'];
  assert.throws(() => x(many), (err) => err.code === 'eval_conflict_error');
  const defaulted = ['package test\ndefault p := 9\np := 1 if { false } else := 2 if { false }'];
  assert.equal(x(defaulted), bound('data.test.p = x', '9'));
});

test('a later branch is not read once an earlier one answers', () => {
  const modules = ['package test\nq := 1\nq := 2\np := 1 if { true } else := data.test.q'];
  assert.equal(x(modules), bound('data.test.p = x', '1'));
  const nested = ['package test\nq := 1\nq := 2\np := 1 if { false } else := data.test.q'];
  assert.throws(
    () => x(nested),
    (err) => err.code === 'eval_conflict_error' && err.message.includes('rule data.test.q'),
  );
});

test('a function chain sees the matched arguments and the output argument', () => {
  const modules = ['package test\nf(a) := "large" if { a > 100 } else := "small" if { a > 0 } else := "other"'];
  assert.equal(run(modules, 'data.test.f(101) = x'), bound('data.test.f(101) = x', '"large"'));
  assert.equal(run(modules, 'data.test.f(1) = x'), bound('data.test.f(1) = x', '"small"'));
  assert.equal(run(modules, 'data.test.f(0) = x'), bound('data.test.f(0) = x', '"other"'));
  const pattern = ['package test\nf([a, b]) := a if { a > 10 } else := b if { b > 10 } else := 0'];
  assert.equal(run(pattern, 'data.test.f([1, 2]) = x'), bound('data.test.f([1, 2]) = x', '0'));
  const output = ['package test\nf(a) := 1 if { false } else := 2\np := y if { data.test.f(1, y) }'];
  assert.equal(x(output), bound('data.test.p = x', '2'));
  const mismatch = ['package test\nf(a) := 1 if { true } else := 2\np if { data.test.f(1, 2) }'];
  assert.equal(x(mismatch), '[]');
});

test('a function branch giving nothing reaches its chain and then its default', () => {
  const undef = ['package test\nf(a) := input.x if { a == 1 } else := 2'];
  assert.equal(run(undef, 'data.test.f(1) = x'), bound('data.test.f(1) = x', '2'));
  const builtin = ['package test\nf(a) := 1 if { 1 / 0 == 1 } else := 2'];
  assert.equal(run(builtin, 'data.test.f(1) = x'), bound('data.test.f(1) = x', '2'));
  assert.throws(
    () => run(builtin, 'data.test.f(1) = x', { strict: true }),
    (err) => err.code === 'eval_builtin_error',
  );
  const defaulted = ['package test\ndefault f(_) := 9\nf(a) := 1 if { false } else := 2 if { false }'];
  assert.equal(run(defaulted, 'data.test.f(1) = x'), bound('data.test.f(1) = x', '9'));
  const clash = ['package test\nf(a) if { false } else := true\nf(a) if { false } else := false'];
  assert.throws(
    () => run(clash, 'data.test.f(1) = x'),
    (err) => err.code === 'eval_conflict_error'
      && err.message.startsWith('function data.test.f produced conflicting values for the same inputs'),
  );
});

test('a function conflict names the branch that gave each value, at its own line', () => {
  const modules = ['package test\nf(a) := 1 if { false }\nelse := 2\nf(a) := 3'];
  assert.throws(
    () => run(modules, 'data.test.f(1) = x'),
    (err) => err.code === 'eval_conflict_error'
      && err.message === 'function data.test.f produced conflicting values for the same inputs:\n'
        + '  2 at module-0.rego:3\n  3 at module-0.rego:4',
  );
});

test('an else line is its own, past equal texts and comments naming one', () => {
  const text = '\n# lead\npackage test\n\np := 0 if { false }\nelse := 1\n\n'
    + 'q := 7 if { false }\n# else := 1\nelse := 1\n\nq := 2 if { false }\nelse := 3\n';
  assert.throws(
    () => run([text], 'data.test.q'),
    (err) => err.code === 'eval_conflict_error'
      && err.message === 'rule data.test.q produced conflicting values:\n'
        + '  1 at module-0.rego:10\n  3 at module-0.rego:13',
  );
});
