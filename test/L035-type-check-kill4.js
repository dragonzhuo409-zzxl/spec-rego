// L035-type-check mutant-kill battery round 4 (14 Des 2026): survivors of the
// full whip over the error-ordering fix (710/737 killed by leaf tests plus the
// 2637-case oracle suite) that are not equivalent, pinned here. E2e cases were
// verified against the OPA v1.23.0 oracle (exact error lists); unit cases pin
// checker/program branches the full pipeline masks behind an earlier stage.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';
import { collectCallErrors } from '../src/compiler/type-check/calls.js';
import { Checker } from '../src/compiler/type-check/checker.js';
import { checkFunctions, checkTypes } from '../src/compiler/type-check/program.js';
import { ANY, FUNCTION, meet } from '../src/compiler/type-check/types.js';
import { Arr, N, S, V } from './L035-type-check-kill-helpers.js';

const errors = (modules, query) => {
  try {
    rego({ modules, query });
  } catch (err) {
    return err.errors.map((e) => e.message);
  }
  return [];
};
const call = (name, args, target = null) => ({
  kind: 'Call', fn: { kind: 'Ref', head: V(name), path: [] }, target, args, text: `${name}(...)`,
});
const countBad = () => call('count', [N(1)], { kind: 'builtin', name: 'count' });
const node = (key, children, rules) => ({ key, children: new Map(children), rules });

test('kill4: query call errors follow their arguments, both reported', () => {
  assert.deepEqual(errors([], 'foo(bar(1))'),
    ['undefined function bar', 'undefined function foo']);
  assert.deepEqual(errors(['package test\nf(x) := x'], 'data.test.f(bar(1), 2, 3)'),
    ['undefined function bar', 'data.test.f: arity mismatch']);
});

test('kill4: member operands and output argument are judged exactly', () => {
  // A composite operand holding an error still match-errors (oracle: both stand).
  assert.deepEqual(errors([], '[count(1)] in ["a"]'),
    ['count: invalid argument(s)', 'match error']);
  // A number-typed output variable is an invalid argument.
  assert.deepEqual(errors([], 'x := 1; internal.member_2(1, [1], x)'),
    ['internal.member_2: invalid argument(s)']);
  // A stored empty set as the output argument unifies with boolean.
  assert.deepEqual(errors(
    ['package test\np := set()\nq if { internal.member_2(1, [1], data.test.p) }'],
    'data.test.q'), []);
});

test('kill4: ref-head shape and set-head key are checked nested', () => {
  // p.q := 1 gives p a dynamic string->any shape: p.other may be counted.
  assert.deepEqual(errors(['package test\np.q := 1\nr := count(data.test.p.other)'],
    'data.test.r'), []);
  // A set head key is nested: count's extra argument is no output there.
  assert.deepEqual(errors(['package test\np contains count([1], x)'], 'data.test.p'),
    ['count: arity mismatch']);
});

test('kill4: bad-rule iteration runs to the stable set, cascade counted once', () => {
  // a is bad, so b is clean downstream; c counts b (a number) and is bad too.
  assert.deepEqual(errors(
    ['package test\na := count(1)\nb := count(a)\nc := count(b)'], 'data.test'),
    ['count: invalid argument(s)', 'count: invalid argument(s)']);
});

test('kill4: meet with a function type is never', () => {
  assert.equal(meet(FUNCTION, ANY).kind, 'never');
  assert.equal(meet(ANY, FUNCTION).kind, 'never');
});

test('kill4 unit: special-call arity messages, member_3 nested output', () => {
  const checker = new Checker({ tree: null }, new Map());
  checker.collect = true;
  checker.specialCall('internal.member_2',
    { args: [N(1), Arr(N(1)), S(true), N(9)] }, new Map(), true);
  assert.deepEqual(checker.errors.map((e) => e.message),
    ['internal.member_2: arity mismatch']);
  const checker2 = new Checker({ tree: null }, new Map());
  checker2.collect = true;
  checker2.specialCall('internal.member_3',
    { args: [N(1), N(1), Arr(N(1)), S(true)] }, new Map(), false);
  assert.deepEqual(checker2.errors.map((e) => e.message),
    ['internal.member_3: arity mismatch']);
});

test('kill4 unit: call segments are checked only for a resolved or builtin name', () => {
  const fNode = node('f', [], { kind: 'function', rules: [{ args: [V('x')] }] });
  const tree = node(null, [['s"lib"', node('lib', [['s"f"', fNode]], null)]], null);
  const checker = new Checker({ tree }, new Map());
  checker.collect = true;
  checker.callTypeInner({
    kind: 'Call',
    target: { kind: 'function', path: ['lib', 'f'] },
    fn: { kind: 'Ref', head: V('data'), path: [S('lib'), countBad(), S('f')] },
    args: [N(1)],
  }, new Map(), false);
  assert.deepEqual(checker.errors.map((e) => e.message),
    ['count: invalid argument(s)']);
  // An undefined function's name is reported whole: its segment call is not
  // also judged (oracle: the single undefined-function error).
  const checker2 = new Checker({ tree }, new Map());
  checker2.collect = true;
  checker2.callTypeInner({
    kind: 'Call',
    target: null,
    fn: { kind: 'Ref', head: V('data'), path: [S('lib'), countBad(), S('f')] },
    args: [N(1)],
  }, new Map(), false);
  assert.deepEqual(checker2.errors.map((e) => e.message),
    ['undefined function data.lib[count(1)].f']);
});

test('kill4 unit: query call errors are collected after their arguments', () => {
  const query = [{ kind: 'Expr', term: call('foo', [call('bar', [N(1)])]) }];
  const found = collectCallErrors({ tree: null, query }, [], true);
  assert.deepEqual(found.map((e) => e.message),
    ['undefined function bar', 'undefined function foo']);
});

test('kill4 unit: a set rule key is visited for call errors', () => {
  const rule = {
    kind: 'set', ref: { path: [S('q')] }, args: null,
    key: call('foo', [N(1)]), value: null, body: [], else: null,
  };
  const found = collectCallErrors({ tree: null }, [{ rules: [rule] }], false);
  assert.deepEqual(found.map((e) => e.message), ['undefined function foo']);
});

test('kill4 unit: program guards and module-error gating', () => {
  const ruleP = {
    kind: 'complete', ref: { head: { name: 'p' }, path: [] }, args: null,
    key: null, value: countBad(), body: [], else: null,
  };
  const pNode = node('p', [], { kind: 'complete', rules: [ruleP] });
  const tree = node(null, [['s"test"', node('test', [['s"p"', pNode]], null)]], null);
  const modules = [{ package: { path: [S('test')] }, rules: [ruleP] }];
  // A query call error stands only where the modules are clean: here the
  // module type error is the types stage's to report, not this stage's.
  assert.doesNotThrow(() => checkFunctions({
    tree, modules, query: [{ kind: 'Expr', term: call('foo', [N(1)]) }],
  }));
  // A rule whose tree node holds no rule set contributes nothing, no crash.
  const orphan = { ...ruleP, value: N(1) };
  const orphanTree = node(null,
    [['s"test"', node('test', [['s"p"', node('p', [], null)]], null)]], null);
  assert.doesNotThrow(() => checkTypes({
    tree: orphanTree,
    modules: [{ package: { path: [S('test')] }, rules: [orphan] }],
    query: [],
  }));
  // A general-ref set rule's key is nested: count's extra arg is no output.
  const setRule = {
    kind: 'ref', ref: { head: { name: 'p' }, path: [V('x')] }, args: null,
    key: call('count', [Arr(N(1)), V('y')], { kind: 'builtin', name: 'count' }),
    value: null, body: [], else: null,
  };
  const setNode = node('p', [], { kind: 'ref', rules: [setRule] });
  const setTree = node(null, [['s"test"', node('test', [['s"p"', setNode]], null)]], null);
  assert.throws(() => checkTypes({
    tree: setTree,
    modules: [{ package: { path: [S('test')] }, rules: [setRule] }],
    query: [],
  }), (err) => err.errors?.[0]?.message === 'count: arity mismatch');
  // An object rule's key fallback is nested: count's extra arg is no output.
  const objectRule = {
    kind: 'object', ref: { head: { name: 'p' }, path: [] }, args: null,
    key: call('count', [Arr(N(1)), V('x')], { kind: 'builtin', name: 'count' }),
    value: N(1), body: [], else: null,
  };
  const objectNode = node('p', [], { kind: 'object', rules: [objectRule] });
  const objectTree = node(null,
    [['s"test"', node('test', [['s"p"', objectNode]], null)]], null);
  assert.throws(() => checkTypes({
    tree: objectTree,
    modules: [{ package: { path: [S('test')] }, rules: [objectRule] }],
    query: [],
  }), (err) => err.errors?.[0]?.message === 'count: arity mismatch');
});
