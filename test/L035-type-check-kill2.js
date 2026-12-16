// L035 mutant-kill battery round 2: survivors of the first whip, pinned by
// hand-built ASTs (positions a program cannot reach standalone) and units.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { collectCallErrors } from '../src/compiler/type-check/calls.js';
import { Checker } from '../src/compiler/type-check/checker.js';
import {
  bindPattern, checkMember, groundKeyId, groundTermUnifies,
} from '../src/compiler/type-check/patterns.js';
import { checkFunctions, reviewModulesError } from '../src/compiler/type-check/program.js';
import { recordConstraint } from '../src/compiler/type-check/function-args.js';
import { walkSegments } from '../src/compiler/type-check/refs.js';
import {
  ANY, BOOLEAN, NEVER, NUMBER, STRING, arrayOfType, eqOverlaps, narrow, objectOfType, setOfType,
  storedType, typeKey, unionOf,
} from '../src/compiler/type-check/types.js';
import { Arr, N, ObjT, S, SetT, V, arr, fakeHost, obj } from './L035-type-check-kill-helpers.js';

test('kill2: nested empty set in eqOverlaps composites', () => {
  const empty = { kind: 'set', of: NEVER };
  const direct = { kind: 'set', of: NEVER, direct: true };
  assert.equal(eqOverlaps(arr(empty), arr(NUMBER)), true);
  assert.equal(eqOverlaps(arr(NUMBER), arr(empty)), true);
  assert.equal(eqOverlaps(arr(arr(empty)), arr(arr(NUMBER))), true);
  assert.equal(eqOverlaps(arrayOfType(empty), arrayOfType(NUMBER)), true);
  assert.equal(eqOverlaps(obj([['a', empty]]), obj([['a', NUMBER]])), true);
  assert.equal(eqOverlaps(obj([], null, [{ id: 'n:2', key: NUMBER, value: empty }]),
    obj([], null, [{ id: 'n:2', key: NUMBER, value: NUMBER }])), true);
  assert.equal(eqOverlaps(objectOfType(STRING, empty), objectOfType(STRING, NUMBER)), true);
  assert.equal(eqOverlaps(setOfType(empty), setOfType(NUMBER)), true);
  assert.equal(eqOverlaps(arr(direct), arr(NUMBER)), false);
  assert.equal(eqOverlaps(storedType(arr(direct)), NUMBER, true), true);
});

test('kill2: refs segment kinds and ground-head rendering', () => {
  const ref = (head, ...path) => ({ kind: 'Ref', head, path, text: 'r' });
  const host = fakeHost();
  walkSegments(host, arr(NUMBER, STRING),
    [{ kind: 'Scalar', value: N('1.5').value, text: '1.5' }], ref(V('x'), N(1)), new Map());
  assert.equal(host.errors.length, 1);
  const varHost = fakeHost();
  const env = new Map([['k', STRING]]);
  walkSegments(varHost, arr(NUMBER), [V('k')], ref(V('x'), V('k')), env);
  assert.equal(varHost.errors.length, 1);
  const groundHost = fakeHost();
  walkSegments(groundHost, obj([['a', NUMBER]]), [S('b')],
    ref(ObjT([S('a'), V('x')]), S('b')), new Map());
  assert.equal(groundHost.errors[0].message, 'undefined ref: {"a": x}.b');
  const callHost = fakeHost({ typeOf: () => NUMBER });
  callHost.hasBad = () => true;
  const out = walkSegments(callHost, obj([['a', NUMBER]]),
    [{ kind: 'Call', target: { name: 'count' }, args: [N(1)], text: 'count(1)' }],
    ref(V('x'), S('b')), new Map());
  assert.equal(typeKey(out), 'any');
  assert.equal(callHost.errors.length, 0);
});

test('kill2: patterns declare-shadow, member binds, ground object fields', () => {
  const host = fakeHost();
  host.shadow = new Map();
  host.bindVar = (env, name, type) => env.set(name, env.has(name) ? narrow(env.get(name), type) : type);
  const env = new Map([['x', NUMBER]]);
  bindPattern(host, V('x'), STRING, env, true);
  assert.equal(typeKey(env.get('x')), 'number');
  const memberHost = fakeHost({ typeOf: () => obj([['a', STRING]]) });
  const memberEnv = new Map();
  checkMember(memberHost, 'internal.member_3',
    { kind: 'Call', args: [V('k'), V('v'), V('domain')] }, memberEnv, false);
  assert.equal(typeKey(memberEnv.get('k')), 'string');
  assert.equal(typeKey(memberEnv.get('v')), 'string');
  const constWant = obj([], null, [{ id: groundKeyId(N(2)), key: NUMBER, value: STRING }]);
  assert.equal(groundTermUnifies(ObjT([N(2), S('s')]), constWant), true);
  assert.equal(groundTermUnifies(ObjT([N(2), N(1)]), constWant), false);
  assert.equal(groundTermUnifies(ObjT([S('a'), S('s')]), obj([['a', STRING]])), true);
  assert.equal(groundTermUnifies(ObjT([S('a'), N(1)]), obj([['a', STRING]])), false);
  const recHost = fakeHost();
  recHost.argConstraints = new Map([['x', null]]);
  recordConstraint(recHost, Arr(V('x')), setOfType(STRING));
  assert.equal(recHost.argConstraints.get('x'), null);
  recordConstraint(recHost, SetT(V('x')), arrayOfType(STRING));
  assert.equal(recHost.argConstraints.get('x'), null);
  recordConstraint(recHost, ObjT([S('a'), V('x')]), arrayOfType(STRING));
  assert.equal(recHost.argConstraints.get('x'), null);
  recordConstraint(recHost, Arr(V('x')), ANY);
  assert.equal(typeKey(recHost.argConstraints.get('x')), 'any');
});

const callTerm = (name, args, target = null) => ({
  kind: 'Call', target, text: `${name}(...)`,
  fn: { kind: 'Ref', head: V('data'), path: [S('test'), S(name)], text: `data.test.${name}` },
  args,
});
function programWith(body, ruleOver = {}) {
  const ruleNode = { key: 'f', rules: { kind: 'complete', rules: [{}] }, children: new Map() };
  const testNode = { key: 'test', rules: null, children: new Map([['s"f"', ruleNode]]) };
  const tree = { key: 'data', rules: null, children: new Map([['s"test"', testNode]]) };
  const rule = {
    kind: 'complete', ref: { head: V('p'), path: [] }, args: null, key: null,
    value: N(1), body, else: null, ...ruleOver,
  };
  return { tree, modules: [{ package: { path: [S('test')] }, rules: [rule] }], query: [] };
}

test('kill2: complete-rule call arity in every visit position', () => {
  const f = () => callTerm('f', [N(1)]);
  const expr = (term) => [{ kind: 'Expr', term }];
  const bodies = [
    expr(Arr(f())), expr(SetT(f())), expr(ObjT([f(), N(1)])), expr(ObjT([S('a'), f()])),
    expr({ kind: 'Ref', head: V('x'), path: [f()] }),
    expr({ kind: 'Ref', head: f(), path: [S('a')] }),
    expr({ kind: 'ArrayCompr', term: f(), body: [] }),
    expr({ kind: 'SetCompr', term: f(), body: [] }),
    expr({ kind: 'ObjectCompr', key: f(), value: N(1), body: [] }),
    expr({ kind: 'ObjectCompr', key: S('a'), value: f(), body: [] }),
    expr({ kind: 'Template', parts: ['a', f()] }),
    [{ kind: 'SomeIn', key: f(), value: V('v'), domain: Arr(N(1)) }],
    [{ kind: 'SomeIn', key: V('k'), value: f(), domain: Arr(N(1)) }],
    [{ kind: 'SomeIn', key: V('k'), value: V('v'), domain: Arr(f()) }],
    [{ kind: 'Every', key: f(), value: V('v'), domain: Arr(N(1)), body: [] }],
    [{ kind: 'Every', key: V('k'), value: f(), domain: Arr(N(1)), body: [] }],
    [{ kind: 'Every', key: V('k'), value: V('v'), domain: Arr(f()), body: [] }],
    [{ kind: 'Expr', term: V('x'), with: [{ target: { kind: 'Ref', head: V('data'), path: [f()] }, value: N(1) }] }],
    [{ kind: 'Expr', term: V('x'), with: [{ target: { kind: 'Ref', head: V('data'), path: [S('a')] }, value: f() }] }],
    [{ kind: 'Expr', term: V('x'), with: [{ target: f(), value: N(1) }] }],
  ];
  for (const body of bodies) {
    const program = programWith(body);
    const errors = collectCallErrors(program, program.modules);
    assert.deepEqual(errors.map((e) => e.message),
      ['function data.test.f has arity 0, got 1 argument'], JSON.stringify(body).slice(0, 80));
  }
  for (const over of [
    { value: f() }, { key: f() }, { args: [f()] },
    { ref: { head: V('p'), path: [f()] } },
    { else: { kind: 'complete', ref: { head: V('p'), path: [] }, args: null, key: null, value: f(), body: [], else: null } },
  ]) {
    const program = programWith([], over);
    const errors = collectCallErrors(program, program.modules);
    assert.equal(errors.length, 1, JSON.stringify(over).slice(0, 80));
  }
  // A builtin target the catalogue does not know is not an arity error here.
  const unknown = programWith(expr(callTerm('nope', [N(1)], { kind: 'builtin', name: 'nope' })));
  assert.deepEqual(collectCallErrors(unknown, unknown.modules), []);
});

test('kill2: checker special/builtin arity, comprehension, checkBody fixpoint', () => {
  const checker = new Checker(programWith([]), new Map());
  checker.collect = true;
  const env = new Map();
  checker.specialCall('assign', { args: [V('x')], text: 'assign' }, env, true);
  checker.specialCall('eq', { args: [N(1), N(2), N(3)], text: 'eq' }, env, true);
  checker.specialCall('internal.member_2', { args: [N(1)], text: 'member' }, env, true);
  assert.deepEqual(checker.errors.map((e) => e.message),
    ['assign: arity mismatch', 'eq: too many arguments', 'internal.member_2: arity mismatch']);
  const builtin = new Checker(programWith([]), new Map());
  builtin.collect = true;
  builtin.builtinCall('count', { args: [], text: 'count()' }, new Map(), true);
  assert.deepEqual(builtin.errors.map((e) => e.message), ['count: arity mismatch']);
  const compr = new Checker(programWith([]), new Map());
  const assign = (name, term) => ({
    kind: 'Expr',
    term: { kind: 'Call', target: { name: 'assign' }, fn: { kind: 'Ref', head: V('assign'), path: [] }, args: [V(name), term], text: 'assign' },
  });
  const outer = new Map([['y', NUMBER]]);
  assert.equal(typeKey(compr.comprType(
    { kind: 'ArrayCompr', term: V('y'), body: [assign('y', S('s'))] }, outer)), 'array[string]');
  assert.equal(typeKey(compr.comprType(
    { kind: 'SetCompr', term: N(1), body: [] }, new Map())), 'set[number]');
  assert.equal(typeKey(compr.comprType(
    { kind: 'ObjectCompr', key: S('a'), value: N(1), body: [] }, new Map())),
  'object[string:number]');
});

test('kill2: checkFunctions null tree and review same-errors', () => {
  const program = programWith([{ kind: 'Expr', term: callTerm('foo', [N(1)]) }]);
  assert.doesNotThrow(() => checkFunctions({ ...program, tree: null }));
  const refusal = (message) => ({ errors: [{ code: 'rego_type_error', message }] });
  assert.equal(reviewModulesError('modules', refusal('undefined function data.test.foo'), program), false);
  const matchProgram = programWith([{
    kind: 'Expr',
    term: {
      kind: 'Call', target: { name: 'eq' }, text: '1 = "a"',
      fn: { kind: 'Ref', head: V('eq'), path: [] }, args: [N(1), S('a')],
    },
  }]);
  // p rule node for checkTypes inside the review
  const pNode = { key: 'p', rules: { kind: 'complete', rules: [{}] }, children: new Map() };
  matchProgram.tree.children.get('s"test"').children.set('s"p"', pNode);
  assert.equal(reviewModulesError('modules', refusal('match error'), matchProgram), false);
  assert.equal(typeKey(unionOf([NUMBER, BOOLEAN])), 'any<number,boolean>');
});
