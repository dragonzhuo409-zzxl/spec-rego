// L035 mutant-kill battery (function-args.js).
import assert from 'node:assert/strict';
import { test } from 'node:test';
import {
  argPatternType, functionArityError, invalidFunctionArgs, patternVarNames, recordConstraint,
} from '../src/compiler/type-check/function-args.js';
import { groundKeyId } from '../src/compiler/type-check/patterns.js';
import {
  ANY, BOOLEAN, NUMBER, STRING, arrayOfType, setOfType, typeKey, unionOf,
} from '../src/compiler/type-check/types.js';
import { Arr, N, ObjT, S, SetT, V, arr, fakeHost, obj } from './L035-type-check-kill-helpers.js';

test('kill: function-args recordConstraint, argPatternType, arity, invalid', () => {
  const host = fakeHost();
  host.argConstraints = new Map([['x', null], ['y', NUMBER], ['z', null]]);
  recordConstraint(host, V('x'), STRING);
  assert.equal(typeKey(host.argConstraints.get('x')), 'string');
  recordConstraint(host, V('y'), STRING);
  assert.equal(typeKey(host.argConstraints.get('y')), 'number');
  recordConstraint(host, V('missing'), STRING);
  recordConstraint(host, Arr(V('z')), unionOf([STRING, arrayOfType(NUMBER)]));
  assert.equal(typeKey(host.argConstraints.get('z')), 'number');
  const widen = fakeHost();
  widen.argConstraints = new Map([['x', NUMBER]]);
  recordConstraint(widen, Arr(V('x')), unionOf([arrayOfType(STRING), setOfType(BOOLEAN)]));
  assert.equal(typeKey(widen.argConstraints.get('x')), 'any<number,string>');
  const noWiden = fakeHost();
  noWiden.argConstraints = new Map([['x', NUMBER]]);
  recordConstraint(noWiden, Arr(V('x')), unionOf([arrayOfType(NUMBER)]));
  assert.equal(typeKey(noWiden.argConstraints.get('x')), 'number');
  const anyHost = fakeHost();
  anyHost.argConstraints = new Map([['a', null], ['b', null], ['c', null]]);
  recordConstraint(anyHost, ObjT([S('k'), Arr(V('a'))], [N(1), SetT(V('b'))]), ANY);
  assert.equal(typeKey(anyHost.argConstraints.get('a')), 'any');
  assert.equal(typeKey(anyHost.argConstraints.get('b')), 'any');
  recordConstraint(anyHost, Arr(V('c')), arr(STRING));
  assert.equal(typeKey(anyHost.argConstraints.get('c')), 'string');
  const setHost = fakeHost();
  setHost.argConstraints = new Map([['x', null]]);
  recordConstraint(setHost, SetT(V('x')), setOfType(BOOLEAN));
  assert.equal(typeKey(setHost.argConstraints.get('x')), 'boolean');
  const objHost = fakeHost();
  objHost.argConstraints = new Map([['a', null], ['b', null], ['c', null]]);
  recordConstraint(objHost, ObjT([S('a'), V('a')], [N(2), V('b')], [S('z'), V('c')]),
    obj([['a', NUMBER]], { key: STRING, value: BOOLEAN },
      [{ id: groundKeyId(N(2)), key: NUMBER, value: STRING }]));
  assert.equal(typeKey(objHost.argConstraints.get('a')), 'number');
  assert.equal(typeKey(objHost.argConstraints.get('b')), 'string');
  assert.equal(typeKey(objHost.argConstraints.get('c')), 'boolean');
  const nullHost = fakeHost();
  nullHost.argConstraints = null;
  recordConstraint(nullHost, V('x'), STRING);
  recordConstraint(host, V('x'), undefined);
  assert.deepEqual(patternVarNames(ObjT([S('a'), Arr(V('a'), SetT(V('b')))], [V('k'), V('c')])),
    ['a', 'b', 'c']);
  assert.deepEqual(patternVarNames(S('a')), []);
  const constraints = new Map([['x', NUMBER], ['y', STRING]]);
  assert.equal(typeKey(argPatternType(V('x'), constraints)), 'number');
  assert.equal(typeKey(argPatternType(V('missing'), constraints)), 'any');
  assert.equal(typeKey(argPatternType(S('a'), constraints)), 'string');
  assert.equal(typeKey(argPatternType(Arr(V('x'), V('y')), constraints)), '[number,string]');
  assert.equal(typeKey(argPatternType(SetT(V('x')), constraints)), 'set[number]');
  const objPattern = argPatternType(
    ObjT([S('a'), V('x')], [N(2), V('y')], [V('k'), V('x')]), constraints);
  assert.equal(typeKey(objPattern.static[0].value), 'number');
  assert.equal(objPattern.consts[0].key.kind, 'number');
  assert.equal(typeKey(objPattern.dynamic.key), 'any');
  assert.equal(typeKey(objPattern.dynamic.value), 'number');
  assert.equal(typeKey(argPatternType({ kind: 'Ref' }, constraints)), 'any');
  const arityHost = fakeHost();
  const term = { kind: 'Call', args: [N(1), N(2)] };
  assert.equal(typeKey(functionArityError(arityHost, term, new Map(), term.args, 1,
    ['test', 'f'], STRING)), 'string');
  assert.equal(arityHost.errors[0].message,
    'function data.test.f has arity 1, got 2 arguments');
  assert.equal(arityHost.seen.length, 1);
  arityHost.inQuery = true;
  functionArityError(arityHost, term, new Map(), [N(1)], 2, ['test', 'f'], STRING);
  assert.equal(arityHost.errors[1].message, 'data.test.f: arity mismatch');
  const invHost = fakeHost();
  assert.equal(invalidFunctionArgs(invHost, [S('a')], [STRING], [NUMBER]), true);
  assert.equal(invalidFunctionArgs(invHost, [N(1)], [NUMBER], [NUMBER]), false);
  assert.equal(invalidFunctionArgs(invHost, [N(1)], [NUMBER], [undefined]), false);
  assert.equal(invalidFunctionArgs(invHost, [SetT(N(1), S('a'))],
    [setOfType(unionOf([NUMBER, STRING]))], [setOfType(NUMBER)]), true);
  invHost.badTerms.add(invHost.badTerms);
  const badArg = S('a');
  invHost.badTerms = new Set([badArg]);
  // A bad-marked argument of a concrete wrong type still counts (poison is in its type).
  assert.equal(invalidFunctionArgs(invHost, [badArg], [STRING], [NUMBER]), true);
});
