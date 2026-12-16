// L035 mutant-kill battery (patterns.js).
import assert from 'node:assert/strict';
import { test } from 'node:test';
import {
  bindPattern, checkMember, comprMisparse, declaredNames, groundKeyId, groundTermUnifies,
  groundType, objectType, patternType, reportInvalid, resetShadow, shadowMap,
} from '../src/compiler/type-check/patterns.js';
import {
  ANY, BOOLEAN, NEVER, NUMBER, STRING, arrayOfType, objectOfType, setOfType, typeKey, unionOf,
} from '../src/compiler/type-check/types.js';
import { Arr, N, ObjT, S, SetT, V, arr, fakeHost, obj } from './L035-type-check-kill-helpers.js';

test('kill: patternType, groundKeyId, groundType, objectType', () => {
  const host = fakeHost({ typeOf: () => BOOLEAN });
  const env = new Map([['x', NUMBER]]);
  assert.equal(typeKey(patternType(host, V('x'), env)), 'number');
  assert.equal(typeKey(patternType(host, V('y'), env)), 'any');
  assert.equal(typeKey(patternType(host, S('a'), env)), 'string');
  assert.equal(typeKey(patternType(host, Arr(N(1), S('a')), env)), '[number,string]');
  assert.equal(typeKey(patternType(host, SetT(N(1), S('a')), env)), 'set[any<number,string>]');
  assert.equal(typeKey(patternType(host, ObjT([S('a'), N(1)]), env)), 'object{"a":number}');
  assert.equal(typeKey(patternType(host, { kind: 'Call' }, env)), 'boolean');
  assert.equal(groundKeyId(S('a')), groundKeyId(S('a')));
  assert.notEqual(groundKeyId(N(2)), groundKeyId(N(3)));
  assert.equal(groundKeyId(Arr(N(1), S('a'))), groundKeyId(Arr(N(1), S('a'))));
  assert.equal(groundKeyId(Arr(V('x'))), null);
  assert.equal(groundKeyId(SetT(N(2), N(1), N(2))), groundKeyId(SetT(N(1), N(2))));
  assert.equal(groundKeyId(SetT(V('x'))), null);
  assert.equal(groundKeyId(ObjT([S('b'), N(2)], [S('a'), N(1)])),
    groundKeyId(ObjT([S('a'), N(1)], [S('b'), N(2)])));
  assert.equal(groundKeyId(ObjT([V('k'), N(1)])), null);
  assert.equal(groundKeyId(ObjT([S('a'), V('v')])), null);
  assert.equal(groundKeyId(V('x')), null);
  assert.equal(typeKey(groundType(S(true))), 'boolean');
  assert.equal(typeKey(groundType(Arr(N(1)))), '[number]');
  assert.equal(typeKey(groundType(SetT())), 'set[never]');
  const gt = groundType(ObjT([S('a'), N(1)], [N(2), S('s')], [S('a'), S('x')]));
  assert.equal(gt.static[0].value.kind, 'string');
  assert.equal(gt.consts.length, 1);
  assert.equal(gt.consts[0].key.kind, 'number');
  assert.equal(typeKey(groundType(V('x'))), 'any');
  const dyn = objectType(host, ObjT([V('k'), N(1)], [N(2), S('s')], [S('a'), V('x')]), env, true);
  assert.equal(typeKey(dyn.dynamic.key), 'boolean');
  assert.equal(typeKey(dyn.dynamic.value), 'number');
  assert.equal(dyn.consts[0].value.kind, 'string');
  assert.equal(typeKey(dyn.static[0].value), 'number');
  const nonPattern = objectType(host, ObjT([S('a'), N(1)]), env, false);
  assert.equal(typeKey(nonPattern.static[0].value), 'boolean');
  assert.equal(nonPattern.dynamic, null);
});

test('kill: bindPattern, declaredNames, comprMisparse, shadow helpers', () => {
  const host = fakeHost();
  const env = new Map();
  bindPattern(host, V('x'), NUMBER, env);
  assert.equal(typeKey(env.get('x')), 'number');
  host.shadow = new Map([['y', STRING]]);
  bindPattern(host, V('y'), NUMBER, env, true);
  assert.equal(typeKey(env.get('y')), 'number');
  assert.equal(host.bound.length, 1);
  bindPattern(host, Arr(V('a'), V('b'), V('c')), arr(NUMBER, STRING), env);
  assert.equal(typeKey(env.get('a')), 'number');
  assert.equal(typeKey(env.get('c')), 'never');
  bindPattern(host, Arr(V('d')), arrayOfType(BOOLEAN), env);
  assert.equal(typeKey(env.get('d')), 'boolean');
  bindPattern(host, Arr(V('e')), unionOf([arr(NUMBER), arr(STRING)]), env);
  assert.equal(typeKey(env.get('e')), 'any<number,string>');
  bindPattern(host, Arr(V('f')), NUMBER, env);
  assert.equal(typeKey(env.get('f')), 'any');
  bindPattern(host, ObjT([S('a'), V('g')], [S('z'), V('h')]),
    obj([['a', NUMBER]], { key: STRING, value: BOOLEAN }), env);
  assert.equal(typeKey(env.get('g')), 'number');
  assert.equal(typeKey(env.get('h')), 'boolean');
  bindPattern(host, ObjT([S('z'), V('i')]), obj([['a', NUMBER]]), env);
  assert.equal(typeKey(env.get('i')), 'never');
  bindPattern(host, ObjT([S('a'), V('j')]),
    unionOf([obj([['a', NUMBER]]), obj([['a', STRING]])]), env);
  assert.equal(typeKey(env.get('j')), 'any<number,string>');
  bindPattern(host, ObjT([S('a'), V('k')]), NUMBER, env);
  assert.equal(typeKey(env.get('k')), 'any');
  const before = host.seen.length;
  bindPattern(host, ObjT([V('key'), V('l')]), setOfType(STRING), env);
  assert.equal(host.seen.length, before + 1);
  assert.equal(typeKey(env.get('l')), 'string');
  bindPattern(host, S('a'), NUMBER, env);
  assert.equal(host.seen.length, before + 1);
  bindPattern(host, { kind: 'Ref' }, NUMBER, env);
  assert.equal(host.seen.length, before + 2);
  const body = [
    { kind: 'Some', vars: [V('a')] },
    { kind: 'SomeIn', key: Arr(V('b')), value: ObjT([S('x'), V('c')]) },
    { kind: 'Expr', term: { kind: 'Call', target: { name: 'assign' }, args: [Arr(V('d'))] } },
    { kind: 'Expr', term: { kind: 'Call', target: { name: 'eq' }, args: [V('e')] } },
    { kind: 'Expr', term: { kind: 'Scalar' } },
    { kind: 'Every', body: [] },
  ];
  assert.deepEqual([...declaredNames(body)].sort(), ['a', 'b', 'c', 'd']);
  const call = (args, name = 'or', infix = '|') => ({ kind: 'Call', target: { name }, infix, args });
  assert.equal(comprMisparse(host, Arr(V('x'), V('y')), env), false);
  assert.equal(comprMisparse(host, Arr(V('x')), env), false);
  assert.equal(comprMisparse(host, Arr(call([V('x'), V('y')], 'and')), env), false);
  assert.equal(comprMisparse(host, Arr(call([V('x'), V('y')], 'or', '+')), env), false);
  assert.equal(comprMisparse(host, Arr(call([SetT(N(1)), SetT(N(2))])), env), false);
  assert.equal(comprMisparse(host, Arr(call([SetT(N(1)), V('y')])), env), true);
  const working = new Map([['a', NUMBER], ['b', NUMBER]]);
  resetShadow(null, working);
  assert.equal(working.size, 2);
  resetShadow(shadowMap(body, new Map([['a', STRING]])), working);
  assert.equal(typeKey(working.get('a')), 'string');
  assert.equal(working.has('b'), false);
});

test('kill: groundTermUnifies and checkMember', () => {
  assert.equal(groundTermUnifies(N(1), ANY), true);
  assert.equal(groundTermUnifies(N(1), NEVER), true);
  assert.equal(groundTermUnifies(S('a'), unionOf([NUMBER, STRING])), true);
  assert.equal(groundTermUnifies(S('a'), unionOf([NUMBER, BOOLEAN])), false);
  assert.equal(groundTermUnifies(N(1), STRING), false);
  assert.equal(groundTermUnifies(SetT(N(1), S('a')), setOfType(NUMBER)), false);
  assert.equal(groundTermUnifies(SetT(N(1), V('x')), setOfType(NUMBER)), true);
  assert.equal(groundTermUnifies(SetT(N(1)), arrayOfType(NUMBER)), false);
  assert.equal(groundTermUnifies(Arr(N(1), S('a')), arr(NUMBER)), false);
  assert.equal(groundTermUnifies(Arr(N(1)), arr(STRING)), false);
  assert.equal(groundTermUnifies(Arr(N(1), V('x')), arr(STRING, STRING)), true);
  assert.equal(groundTermUnifies(Arr(N(1)), setOfType(NUMBER)), false);
  assert.equal(groundTermUnifies(ObjT([S('a'), N(1)]), obj([['a', STRING]])), false);
  assert.equal(groundTermUnifies(ObjT([S('a'), N(1)]), obj([['b', STRING]])), false);
  assert.equal(groundTermUnifies(ObjT([N(2), N(1)]),
    obj([], null, [{ id: groundKeyId(N(2)), key: NUMBER, value: STRING }])), false);
  assert.equal(groundTermUnifies(ObjT([S('a'), N(1)]), objectOfType(STRING, NUMBER)), true);
  assert.equal(groundTermUnifies(ObjT([N(2), N(1)]), objectOfType(STRING, NUMBER)), false);
  assert.equal(groundTermUnifies(ObjT([S('a'), S('x')]), objectOfType(STRING, NUMBER)), false);
  assert.equal(groundTermUnifies(ObjT([V('k'), N(1)]), obj([['a', STRING]])), true);
  assert.equal(groundTermUnifies(ObjT([S('a'), N(1)]), NUMBER), false);
  assert.equal(groundTermUnifies(V('x'), NUMBER), true);
  const host = fakeHost({ typeOf: () => arr(NUMBER) });
  const env = new Map();
  const member2 = { kind: 'Call', args: [S('a'), V('domain')] };
  assert.equal(typeKey(checkMember(host, 'internal.member_2', member2, env, false)), 'boolean');
  assert.deepEqual(host.errors.map((e) => e.message), ['match error']);
  host.errors = [];
  assert.equal(checkMember(host, 'internal.member_2',
    { kind: 'Call', args: [V('v'), V('domain'), V('out')] }, env, false), null);
  assert.equal(typeKey(checkMember(host, 'internal.member_2',
    { kind: 'Call', args: [V('v'), V('domain'), V('out')] }, env, true)), 'boolean');
  assert.equal(typeKey(env.get('out')), 'boolean');
  assert.equal(typeKey(env.get('v')), 'number');
  assert.equal(checkMember(host, 'internal.member_2', { kind: 'Call', args: [V('v')] }, env, true), null);
  const objHost = fakeHost({ typeOf: () => obj([['a', STRING]]) });
  assert.equal(typeKey(checkMember(objHost, 'internal.member_3',
    { kind: 'Call', args: [N(1), N(2), V('domain')] }, new Map(), false)), 'boolean');
  assert.equal(objHost.errors.length, 1); // one match error, both operands wrong
  assert.equal(checkMember(objHost, 'internal.member_3',
    { kind: 'Call', args: [V('k'), V('v')] }, new Map(), false), null);
  assert.equal(checkMember(objHost, 'other', { kind: 'Call', args: [] }, new Map(), false), null);
  const emptyHost = fakeHost({ typeOf: () => arr() });
  checkMember(emptyHost, 'internal.member_2', member2, new Map(), false);
  assert.equal(emptyHost.errors.length, 0);
});

test('kill: reportInvalid ordering', () => {
  const host = fakeHost();
  host.errors = [{ message: 'function f used as reference, not called' }];
  reportInvalid(host, 'count', { infix: undefined }, 0);
  assert.deepEqual(host.errors.map((e) => e.message),
    ['count: invalid argument(s)', 'function f used as reference, not called']);
  const infix = fakeHost();
  infix.errors = [{ message: 'function f used as reference, not called' }];
  reportInvalid(infix, 'plus', { infix: '+' }, 0);
  assert.deepEqual(infix.errors.map((e) => e.message),
    ['function f used as reference, not called', 'plus: invalid argument(s)']);
  const equal = fakeHost();
  equal.errors = [{ message: 'function f used as reference, not called' }];
  reportInvalid(equal, 'equal', { infix: '==' }, 0);
  assert.equal(equal.errors[0].message, 'equal: invalid argument(s)');
  const marked = fakeHost();
  marked.errors = [{ message: 'function f used as reference, not called' }];
  reportInvalid(marked, 'count', {}, 1);
  assert.equal(marked.errors[1].message, 'count: invalid argument(s)');
  const clean = fakeHost();
  reportInvalid(clean, 'count', {}, 0);
  assert.deepEqual(clean.errors.map((e) => e.message), ['count: invalid argument(s)']);
});

