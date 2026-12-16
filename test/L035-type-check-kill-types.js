// L035-type-check mutant-kill battery (types.js): every branch of the type
// algebra pinned by hand-stated semantics (docs/leaves/L035-type-check.md);
// the program-level equivalents are oracle-checked in the e2e battery.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import {
  ANY, BOOLEAN, DECLARED, FUNCTION, NEVER, NUMBER, STRING, arrayOfType, elementType,
  eqOverlaps, isAny, isEmptySet, isUnion, keyType, meet, narrow, objectOfType, overlaps,
  setOfType, storedType, typeKey, unifies, unionOf,
} from '../src/compiler/type-check/types.js';

const NULL = { kind: 'null' };
const arr = (...static_) => ({ kind: 'array', static: static_, dynamic: null });
const obj = (fields, dynamic = null, consts = []) => ({
  kind: 'object',
  static: fields.map(([key, value]) => ({ key, value })),
  consts,
  dynamic,
});
const dynObj = (key, value) => objectOfType(key, value);
const constObj = (id, key, value) => obj([], null, [{ id, key, value }]);
const NS = unionOf([NUMBER, STRING]);
const key = (t) => typeKey(t);

test('kill: typeKey, isAny/isUnion, unionOf, constructors', () => {
  assert.equal(isAny(ANY), true);
  assert.equal(isAny(NS), false);
  assert.equal(isAny(NUMBER), false);
  assert.equal(isUnion(NS), true);
  assert.equal(isUnion(ANY), false);
  assert.equal(isUnion(NUMBER), false);
  const keys = [
    [ANY, 'any'], [NS, 'any<number,string>'], [arr(NUMBER, STRING), '[number,string]'],
    [arrayOfType(NUMBER), 'array[number]'], [setOfType(STRING), 'set[string]'],
    [obj([['a', NUMBER]]), 'object{"a":number}'],
    [obj([], { key: STRING, value: NUMBER }), 'object{}[string:number]'],
    [constObj('n:2', NUMBER, STRING), 'object{}<n:2:string>'],
    [{ kind: 'object', static: null, dynamic: null }, 'object'],
    [NULL, 'null'], [NEVER, 'never'], [FUNCTION, 'function'],
  ];
  for (const [t, want] of keys) assert.equal(key(t), want);
  assert.equal(key(unionOf([])), 'never');
  assert.equal(key(unionOf([NEVER, NEVER])), 'never');
  assert.equal(key(unionOf([NUMBER])), 'number');
  assert.equal(key(unionOf([NUMBER, NUMBER, STRING])), 'any<number,string>');
  assert.equal(key(unionOf([NS, BOOLEAN])), 'any<number,string,boolean>');
  assert.equal(key(unionOf([NUMBER, ANY])), 'any');
  assert.equal(key(unionOf([ANY, NUMBER])), 'any');
  assert.equal(key(unionOf([NEVER, STRING])), 'string');
  assert.deepEqual(arrayOfType(NUMBER), { kind: 'array', static: null, dynamic: NUMBER });
  assert.deepEqual(setOfType(NUMBER), { kind: 'set', of: NUMBER });
  assert.deepEqual(objectOfType(STRING, NUMBER),
    { kind: 'object', static: null, dynamic: { key: STRING, value: NUMBER } });
});

test('kill: storedType strips direct and poisons empty-set containers', () => {
  const direct = { kind: 'set', of: NEVER, direct: true };
  assert.equal(isEmptySet(direct), true);
  assert.equal(isEmptySet(setOfType(NUMBER)), false);
  assert.equal(isEmptySet(NUMBER), false);
  const stored = storedType(direct);
  assert.equal(stored.direct, undefined);
  assert.equal(stored.poison, true);
  const containers = [
    arr(direct), arrayOfType(direct), setOfType(direct), unionOf([direct, NUMBER]),
    obj([['a', direct]]), constObj('n:2', NUMBER, direct),
    dynObj(direct, NUMBER), dynObj(STRING, direct),
  ];
  for (const t of containers) {
    const s = storedType(t);
    assert.equal(s.poison, true, key(t));
    assert.equal(JSON.stringify(s).includes('direct'), false, key(t));
  }
  for (const t of [NUMBER, arr(NUMBER), setOfType(NUMBER), obj([['a', NUMBER]]), ANY, NS]) {
    assert.equal(storedType(t).poison, undefined, key(t));
  }
  // A stored empty set unifies with anything as an argument; a direct one does not.
  assert.equal(unifies(stored, NUMBER), true);
  assert.equal(unifies(direct, NUMBER), false);
  assert.equal(unifies(storedType(arr(direct)), NUMBER), true);
});

test('kill: unifies scalars, unions, arrays, sets', () => {
  const cases = [
    [FUNCTION, ANY, false], [ANY, FUNCTION, false], [FUNCTION, FUNCTION, false],
    [ANY, NUMBER, true], [NUMBER, ANY, true], [NEVER, NUMBER, true], [NUMBER, NEVER, true],
    [NS, NUMBER, true], [NS, BOOLEAN, false], [BOOLEAN, NS, false], [STRING, NS, true],
    [NULL, NULL, true], [NULL, BOOLEAN, false], [NUMBER, STRING, false],
    [arr(NUMBER), arr(NUMBER, STRING), false],
    [arr(NUMBER, STRING), arr(NUMBER, STRING), true],
    [arr(NUMBER, STRING), arr(NUMBER, NUMBER), false],
    [arr(NUMBER, STRING), arrayOfType(NS), true],
    [arr(NUMBER, STRING), arrayOfType(NUMBER), false],
    [arrayOfType(NUMBER), arr(NUMBER, STRING), false],
    [arrayOfType(NS), arr(NUMBER, STRING), true],
    [arrayOfType(NS), arr(BOOLEAN), false],
    [arrayOfType(NUMBER), arrayOfType(STRING), false],
    [arr(NUMBER), setOfType(NUMBER), false],
    [setOfType(NUMBER), setOfType(NS), true],
    [setOfType(NS), setOfType(NUMBER), true],
    [setOfType(BOOLEAN), setOfType(NS), false],
  ];
  for (const [have, want, expected] of cases) {
    assert.equal(unifies(have, want), expected, `${key(have)} vs ${key(want)}`);
  }
});

test('kill: unifies objects static, consts and dynamic', () => {
  const cases = [
    [obj([['a', NUMBER]]), obj([['a', NUMBER]]), true],
    [obj([['a', STRING]]), obj([['a', NUMBER]]), false],
    [obj([['a', NUMBER]]), obj([['a', NUMBER], ['b', STRING]]), true],
    [obj([['a', NUMBER], ['b', STRING]]), obj([['a', NUMBER]]), false],
    [obj([['a', NUMBER]]), dynObj(STRING, NUMBER), true],
    [obj([['a', STRING]]), dynObj(STRING, NUMBER), false],
    [constObj('n:2', NUMBER, STRING), dynObj(NUMBER, STRING), true],
    [constObj('n:2', NUMBER, STRING), dynObj(STRING, STRING), false],
    [constObj('n:2', NUMBER, STRING), constObj('n:2', NUMBER, STRING), true],
    [constObj('n:2', NUMBER, STRING), constObj('n:3', NUMBER, STRING), false],
    [dynObj(STRING, NUMBER), dynObj(STRING, NUMBER), true],
    [dynObj(NUMBER, NUMBER), dynObj(STRING, NUMBER), false],
    [dynObj(STRING, STRING), dynObj(STRING, NUMBER), false],
    [dynObj(STRING, NUMBER), obj([['a', NUMBER], ['b', NUMBER]]), true],
    [dynObj(STRING, NUMBER), obj([['a', STRING]]), false],
    [dynObj(STRING, NS), obj([['a', NUMBER]]), true],
    [{ kind: 'object', static: null, dynamic: null }, obj([['a', NUMBER]]), true],
  ];
  for (const [have, want, expected] of cases) {
    assert.equal(unifies(have, want), expected, `${key(have)} vs ${key(want)}`);
  }
});

test('kill: overlaps and eqOverlaps shapes', () => {
  const both = [
    [FUNCTION, ANY, false], [ANY, FUNCTION, false], [ANY, NUMBER, true],
    [NEVER, STRING, true], [NS, BOOLEAN, false], [BOOLEAN, NS, false],
    [NULL, BOOLEAN, false], [arr(NUMBER), setOfType(NUMBER), false],
    [setOfType(NUMBER), setOfType(STRING), false],
    [setOfType(NS), setOfType(STRING), true],
  ];
  for (const [a, b, expected] of both) {
    assert.equal(overlaps(a, b), expected, `overlaps ${key(a)} ${key(b)}`);
    assert.equal(eqOverlaps(a, b), expected, `eq ${key(a)} ${key(b)}`);
  }
  // overlaps: static lengths and elements, dynamic either side
  assert.equal(overlaps(arr(NUMBER), arr(NUMBER, STRING)), false);
  assert.equal(overlaps(arr(NUMBER, STRING), arrayOfType(NS)), true);
  assert.equal(overlaps(arr(NUMBER, STRING), arrayOfType(NUMBER)), false);
  assert.equal(overlaps(arrayOfType(NUMBER), arr(NUMBER, STRING)), false);
  assert.equal(overlaps(arrayOfType(NS), arrayOfType(BOOLEAN)), false);
  assert.equal(overlaps(obj([['a', NUMBER]]), obj([['a', NUMBER], ['b', STRING]])), false);
  assert.equal(overlaps(obj([['a', NUMBER]]), dynObj(STRING, NUMBER)), true);
  assert.equal(overlaps(obj([['a', STRING]]), dynObj(STRING, NUMBER)), false);
  assert.equal(overlaps(dynObj(STRING, NUMBER), dynObj(NUMBER, NUMBER)), false);
  assert.equal(overlaps(dynObj(STRING, NUMBER), dynObj(STRING, STRING)), false);
  assert.equal(overlaps(dynObj(STRING, NUMBER), obj([['a', NUMBER]])), true);
  assert.equal(overlaps(constObj('n:2', NUMBER, STRING), dynObj(NUMBER, STRING)), true);
  assert.equal(overlaps(constObj('n:2', NUMBER, STRING), constObj('n:3', NUMBER, STRING)), false);
  // eqOverlaps: a static array may equal a longer dynamic one elementwise, not a shorter static
  assert.equal(eqOverlaps(arr(NUMBER), arrayOfType(STRING)), false);
  assert.equal(eqOverlaps(arrayOfType(NUMBER), arr(NUMBER, NUMBER)), true);
  assert.equal(eqOverlaps(arrayOfType(NUMBER), arr(STRING)), false);
  assert.equal(eqOverlaps(arrayOfType(NS), arrayOfType(BOOLEAN)), false);
  assert.equal(eqOverlaps(arr(NUMBER, STRING), arr(NUMBER)), false);
  assert.equal(eqOverlaps(obj([['a', NUMBER]]), dynObj(STRING, STRING)), false);
  assert.equal(eqOverlaps(obj([['a', NUMBER]]), dynObj(STRING, NUMBER)), true);
  assert.equal(eqOverlaps(dynObj(STRING, NUMBER), dynObj(STRING, STRING)), false);
  assert.equal(eqOverlaps(constObj('n:2', NUMBER, STRING), dynObj(NUMBER, NUMBER)), false);
  assert.equal(eqOverlaps(constObj('n:2', NUMBER, STRING), obj([])), false);
  // nested stored empty set unifies with anything; at the top and direct it does not
  const stored = storedType({ kind: 'set', of: NEVER, direct: true });
  const direct = { kind: 'set', of: NEVER, direct: true };
  assert.equal(eqOverlaps(arr(stored), arr(NUMBER)), true);
  assert.equal(eqOverlaps(stored, NUMBER), false);
  assert.equal(eqOverlaps(arr(direct), arr(NUMBER)), false);
  assert.equal(eqOverlaps(arr(storedType(arr(direct))), arr(NUMBER)), true);
  assert.equal(eqOverlaps(unionOf([stored, BOOLEAN]), NUMBER, true), true);
  assert.equal(eqOverlaps(NUMBER, unionOf([stored, BOOLEAN]), true), true);
});

test('kill: narrow, elementType, keyType, meet', () => {
  assert.equal(key(narrow(DECLARED, STRING)), 'string');
  assert.equal(key(narrow(ANY, STRING)), 'any');
  assert.equal(key(narrow(NUMBER, ANY)), 'number');
  assert.equal(key(narrow(NUMBER, NUMBER)), 'number');
  assert.equal(key(narrow(NS, STRING)), 'string');
  assert.equal(key(narrow(NS, BOOLEAN)), 'any<number,string>');
  assert.equal(key(narrow(STRING, NS)), 'string');
  assert.equal(key(narrow(BOOLEAN, NS)), 'boolean');
  assert.equal(key(narrow(arr(NUMBER), arr(STRING))), '[number]');
  const elems = [
    [ANY, 'any'], [NS, 'never'], [arr(NUMBER, STRING), 'any<number,string>'],
    [arr(), 'never'], [arrayOfType(NUMBER), 'number'], [setOfType(STRING), 'string'],
    [obj([['a', NUMBER]]), 'number'], [constObj('n:2', NUMBER, STRING), 'string'],
    [dynObj(STRING, BOOLEAN), 'boolean'], [obj([]), 'never'], [NUMBER, 'never'],
    [unionOf([arr(NUMBER), setOfType(STRING)]), 'any<number,string>'],
  ];
  for (const [t, want] of elems) assert.equal(key(elementType(t)), want, `elem ${key(t)}`);
  const keys = [
    [ANY, 'any'], [arr(NUMBER), 'number'], [arr(), 'never'],
    [arrayOfType(STRING), 'number'], [setOfType(STRING), 'string'],
    [obj([['a', NUMBER]]), 'string'], [constObj('n:2', NUMBER, STRING), 'number'],
    [dynObj(BOOLEAN, NUMBER), 'boolean'], [obj([]), 'never'], [STRING, 'never'],
    [unionOf([arr(NUMBER), obj([['a', NUMBER]])]), 'any<number,string>'],
  ];
  for (const [t, want] of keys) assert.equal(key(keyType(t)), want, `key ${key(t)}`);
  const meets = [
    [FUNCTION, NUMBER, 'never'], [NUMBER, FUNCTION, 'never'],
    [ANY, STRING, 'string'], [STRING, ANY, 'string'],
    [NEVER, STRING, 'never'], [STRING, NEVER, 'never'],
    [NS, STRING, 'string'], [STRING, NS, 'string'], [NS, BOOLEAN, 'never'],
    [NUMBER, NUMBER, 'number'], [NUMBER, STRING, 'never'],
    [arr(NUMBER), setOfType(NUMBER), 'never'],
    [arr(NUMBER, STRING), arr(NUMBER), 'never'],
    [arr(NS), arr(STRING), '[string]'],
    [arr(NS, NUMBER), arrayOfType(STRING), '[string,never]'],
    [arrayOfType(STRING), arr(NS), '[string]'],
    [arrayOfType(NS), arrayOfType(STRING), 'array[string]'],
    [setOfType(NS), setOfType(STRING), 'set[string]'],
    [obj([['a', NS]]), obj([['a', STRING], ['b', NUMBER]]), 'object{"a":string,"b":number}'],
    [constObj('n:2', NUMBER, NS), constObj('n:2', NUMBER, STRING), 'object{}<n:2:string>'],
    [constObj('n:2', NUMBER, NS), constObj('n:3', NUMBER, STRING),
      'object{}<n:2:any<number,string>><n:3:string>'],
    [dynObj(NS, NS), dynObj(STRING, NUMBER), 'object{}[string:number]'],
    [dynObj(STRING, NUMBER), obj([['a', NUMBER]]), 'object{"a":number}'],
  ];
  for (const [a, b, want] of meets) assert.equal(key(meet(a, b)), want, `meet ${key(a)} ${key(b)}`);
});
