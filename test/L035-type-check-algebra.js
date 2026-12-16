// L035-type-check algebra: hand-stated semantics of the type algebra and comprehension
// shadowing helpers, checked directly (the oracle corpora check them through programs).
import assert from 'node:assert/strict';
import test from 'node:test';
import { declaredNames, resetShadow, shadowMap } from '../src/compiler/type-check/patterns.js';
import {
  ANY, BOOLEAN, FUNCTION, NEVER, NUMBER, STRING, arrayOfType, elementType, eqOverlaps, isAny,
  isUnion, keyType, meet, narrow, objectOfType, overlaps, setOfType, typeKey, unifies, unionOf,
} from '../src/compiler/type-check/types.js';

const NULL = { kind: 'null' };
const arrS = { kind: 'array', static: [NUMBER, STRING], dynamic: null };
const arrN = arrayOfType(NUMBER);
const setN = setOfType(NUMBER);
const objA = { kind: 'object', static: [{ key: 'a', value: NUMBER }], dynamic: null };
const unionNS = unionOf([NUMBER, STRING]);

test('unifies is existential over unions and every static part must fit', () => {
  assert.equal(unifies(ANY, NUMBER), true);
  assert.equal(unifies(NEVER, NUMBER), true);
  assert.equal(unifies(FUNCTION, ANY), false);
  assert.equal(unifies(ANY, FUNCTION), false);
  assert.equal(unifies(unionNS, NUMBER), true);
  assert.equal(unifies(unionNS, BOOLEAN), false);
  assert.equal(unifies(BOOLEAN, unionNS), false);
  assert.equal(unifies(arrS, arrN), false);
  assert.equal(unifies(arrS, arrayOfType(unionNS)), true);
  assert.equal(unifies(setOfType(NEVER), setOfType(STRING)), true);
  assert.equal(unifies(setN, setOfType(NUMBER)), true);
  assert.equal(unifies(setN, setOfType(STRING)), false);
  assert.equal(unifies(objA, objectOfType(STRING, NUMBER)), true);
  assert.equal(unifies(objA, { kind: 'object', static: [{ key: 'b', value: NUMBER }], dynamic: null }), false);
  assert.equal(unifies(NULL, BOOLEAN), false);
});

test('overlaps and eqOverlaps refuse shapes that can never be equal', () => {
  assert.equal(overlaps(NUMBER, STRING), false);
  assert.equal(overlaps(unionNS, STRING), true);
  assert.equal(overlaps(arrS, { kind: 'array', static: [NUMBER], dynamic: null }), false);
  assert.equal(eqOverlaps(objA, {
    kind: 'object', static: [{ key: 'a', value: NUMBER }, { key: 'b', value: NUMBER }], dynamic: null,
  }), false);
  assert.equal(eqOverlaps(arrS, arrS), true);
  assert.equal(eqOverlaps(FUNCTION, FUNCTION), false);
});

test('narrow, meet, element and key types', () => {
  assert.equal(typeKey(narrow(ANY, STRING)), 'any');
  assert.equal(typeKey(narrow(unionNS, STRING)), 'string');
  assert.equal(typeKey(narrow(NUMBER, STRING)), 'number');
  assert.equal(meet(NUMBER, STRING).kind, 'never');
  assert.equal(typeKey(meet(unionNS, STRING)), 'string');
  assert.equal(typeKey(elementType(arrS)), 'any<number,string>');
  assert.equal(elementType(NUMBER).kind, 'never');
  assert.equal(typeKey(keyType(arrN)), 'number');
  assert.equal(keyType({ kind: 'array', static: [], dynamic: null }).kind, 'never');
  assert.equal(typeKey(keyType(objA)), 'string');
  assert.equal(isAny(unionOf([ANY, NUMBER])), true);
  assert.equal(isUnion(unionOf([NUMBER, NUMBER])), false);
});

test('comprehension declared names shadow outer variables', () => {
  const body = [
    { kind: 'Expr', term: { kind: 'Call', target: { name: 'assign' }, args: [{ kind: 'Var', name: 'y' }] } },
    { kind: 'Some', vars: [{ name: 'x' }] },
    { kind: 'SomeIn', key: { kind: 'Var', name: 'k' }, value: { kind: 'Var', name: 'v' } },
  ];
  assert.deepEqual([...declaredNames(body)].sort(), ['k', 'v', 'x', 'y']);
  const working = new Map([['y', STRING], ['k', NUMBER]]);
  resetShadow(shadowMap(body, new Map([['y', NUMBER]])), working);
  assert.equal(typeKey(working.get('y')), 'number');
  assert.equal(working.has('k'), false);
});

test('mutant survivors: dynamic objects, arrays and meet', () => {
  const dynObj = objectOfType(STRING, NUMBER);
  assert.equal(unifies(objA, dynObj), true);
  assert.equal(unifies(objectOfType(STRING, STRING), dynObj), false);
  assert.equal(unifies(objectOfType(NUMBER, NUMBER), dynObj), false);
  assert.equal(unifies(arrS, { kind: 'array', static: [NUMBER], dynamic: null }), false);
  assert.equal(unifies(arrayOfType(NUMBER), arrayOfType(STRING)), false);
  assert.equal(overlaps(objA, { kind: 'object', static: [{ key: 'a', value: STRING }], dynamic: null }), false);
  assert.equal(overlaps(dynObj, objectOfType(STRING, STRING)), false);
  assert.equal(overlaps(NEVER, NUMBER), true);
  assert.equal(overlaps(NUMBER, { kind: 'array', static: [], dynamic: null }), false);
  assert.equal(eqOverlaps(arrayOfType(NUMBER), arrayOfType(STRING)), false);
  assert.equal(eqOverlaps(NUMBER, STRING), false);
  assert.equal(typeKey(meet(arrayOfType(NUMBER), arrayOfType(STRING))), 'array[never]');
  assert.equal(meet(NEVER, NUMBER).kind, 'never');
  assert.equal(meet(NUMBER, NEVER).kind, 'never');
});
