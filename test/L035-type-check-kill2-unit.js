// L035-type-check mutant-kill battery round 2 (unit): survivor branches of
// whip1 (556/699 killed by the earlier batteries) pinned directly -- nested
// positions are checked with top=false, member/output binds happen, and the
// type algebra's stored-empty-set nesting is exact. Program-level equivalents
// are oracle-checked in L035-type-check-kill2-e2e.js.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import {
  ANY, NEVER, NUMBER, STRING, arrayOfType, eqOverlaps, meet, objectOfType, setOfType,
} from '../src/compiler/type-check/types.js';
import {
  bindPattern, checkMember, comprMisparse, groundKeyId, groundTermUnifies, objectType, patternType,
} from '../src/compiler/type-check/patterns.js';
import {
  functionArityError, recordConstraint,
} from '../src/compiler/type-check/function-args.js';
import {
  dataRefType, refType, shadowBody, walkSegments,
} from '../src/compiler/type-check/refs.js';
import { Arr, N, ObjT, S, SetT, V, arr, fakeHost, obj } from './L035-type-check-kill-helpers.js';

const storedEmpty = { kind: 'set', of: NEVER };
const captureHost = (over = {}) => {
  const host = fakeHost(over);
  host.tops = [];
  host.typeOf = (term, env, top) => { host.seen.push(term); host.tops.push(top); return over.typeOf ? over.typeOf(term) : ANY; };
  return host;
};
const countCall = () => ({
  kind: 'Call', fn: { kind: 'Ref', head: V('count'), path: [] },
  target: { kind: 'builtin', name: 'count' }, args: [Arr(N(1)), N(2)], text: 'count([1], 2)',
});

test('kill2: eqOverlaps nested stored empty set, meet any/never', () => {
  assert.equal(eqOverlaps(storedEmpty, NUMBER, true), true);
  assert.equal(eqOverlaps({ kind: 'number', poison: true }, STRING, true), true);
  assert.equal(eqOverlaps(arrayOfType(storedEmpty), arrayOfType(NUMBER)), true);
  assert.equal(eqOverlaps(obj([['a', storedEmpty]]), obj([['a', NUMBER]])), true);
  assert.equal(eqOverlaps(obj([], null, [{ id: 'n:1', key: NUMBER, value: storedEmpty }]),
    obj([], null, [{ id: 'n:1', key: NUMBER, value: NUMBER }])), true);
  assert.equal(eqOverlaps(objectOfType(STRING, storedEmpty), objectOfType(STRING, NUMBER)), true);
  assert.equal(eqOverlaps(setOfType(storedEmpty), setOfType(NUMBER)), true);
  assert.equal(eqOverlaps(storedEmpty, NUMBER), false);
  assert.equal(meet(NUMBER, ANY), NUMBER);
  assert.equal(meet(ANY, NUMBER), NUMBER);
  assert.equal(meet(NEVER, NUMBER), NEVER);
  assert.equal(meet(NUMBER, NEVER), NEVER);
});

test('kill2: patterns nested top=false, declare/shadow binds', () => {
  let host = captureHost();
  patternType(host, countCall(), new Map());
  assert.deepEqual(host.tops, [false]);
  host = captureHost();
  objectType(host, ObjT([V('k'), countCall()]), new Map(), false);
  assert.deepEqual(host.tops, [false, false]);
  host = captureHost();
  host.shadow = new Map([['x', STRING]]);
  const env = new Map([['x', STRING]]);
  bindPattern(host, V('x'), NUMBER, env);
  assert.equal(host.bound.length, 1);
  host = captureHost();
  host.shadow = null;
  bindPattern(host, V('x'), NUMBER, new Map(), true);
  assert.equal(host.bound.length, 1);
  host = captureHost();
  bindPattern(host, ObjT([countCall(), V('v')]), objectOfType(STRING, NUMBER), new Map());
  assert.deepEqual(host.tops, [false]);
  host = captureHost();
  bindPattern(host, SetT(V('x')), setOfType(NUMBER), new Map());
  assert.deepEqual(host.tops, [false]);
  host = captureHost();
  const misparse = Arr({
    kind: 'Call', target: { name: 'or' }, infix: '|', args: [V('x'), countCall()],
  });
  assert.equal(comprMisparse(host, misparse, new Map()), true);
  assert.deepEqual(host.tops, [false, false]);
});

test('kill2: ground object field/const selection, member binds', () => {
  assert.equal(groundTermUnifies(ObjT([S('a'), S('s')]),
    obj([['a', NUMBER], ['b', STRING]])), false);
  const consts = [
    { id: groundKeyId(N(1)), key: NUMBER, value: NUMBER },
    { id: groundKeyId(N(2)), key: NUMBER, value: STRING },
  ];
  assert.equal(groundTermUnifies(ObjT([N(1), S('s')]), obj([], null, consts)), false);
  const host = captureHost({ typeOf: () => obj([['a', NUMBER]]) });
  const env = new Map();
  const term = { kind: 'Call', args: [V('k'), V('v'), ObjT([S('a'), N(1)])] };
  assert.equal(checkMember(host, 'internal.member_3', term, env, true).kind, 'boolean');
  assert.deepEqual(host.tops, [false]);
  assert.equal(env.get('k').kind, 'string');
  assert.equal(env.get('v').kind, 'number');
  const host2 = captureHost({ typeOf: () => arr(NUMBER) });
  checkMember(host2, 'internal.member_2', { kind: 'Call', args: [V('v'), Arr(N(1))] }, new Map(), true);
  assert.deepEqual(host2.tops, [false]);
});

test('kill2: function-args kind-mismatched constraints are no-ops', () => {
  const host = fakeHost();
  host.argConstraints = new Map([['x', null]]);
  host.firstConstraints = new Map();
  recordConstraint(host, S('s'), arr(NUMBER));
  recordConstraint(host, S('s'), setOfType(NUMBER));
  recordConstraint(host, S('s'), obj([['a', NUMBER]]));
  recordConstraint(host, Arr(V('x')), setOfType(NUMBER));
  assert.equal(host.argConstraints.get('x'), null);
  const host2 = captureHost();
  host2.inQuery = false;
  const result = functionArityError(host2,
    { kind: 'Call', args: [N(1), countCall()], text: 'f(1, count([1], 2))' },
    new Map(), [N(1), countCall()], 1, ['test', 'f'], STRING);
  assert.equal(result, STRING);
  assert.deepEqual(host2.tops, [false]);
  assert.equal(host2.errors[0].message, 'function data.test.f has arity 1, got 2 arguments');
});

test('kill2: refs segment types, rendering, input/data heads', () => {
  let host = captureHost();
  const env = new Map([['k', STRING]]);
  walkSegments(host, arr(NUMBER), [V('k')], { kind: 'Ref', head: V('x'), path: [V('k')] }, env);
  assert.equal(host.errors[0].message, 'undefined ref: x[k]');
  host = captureHost();
  walkSegments(host, ANY, [countCall()], { kind: 'Ref', head: V('x'), path: [countCall()] }, new Map());
  assert.deepEqual(host.tops, [false]);
  host = captureHost();
  const head = ObjT([S('a'), N(1)], [V('k'), N(2)]);
  walkSegments(host, obj([['a', NUMBER]]), [S('b')], { kind: 'Ref', head, path: [S('b')] }, new Map());
  assert.equal(host.errors[0].message, 'undefined ref: {"a": 1, k: 2}.b');
  host = captureHost();
  refType(host, { kind: 'Ref', head: V('input'), path: [V('k')] }, new Map());
  assert.equal(host.constraints.length, 0);
  host = captureHost();
  refType(host, { kind: 'Ref', head: V('x'), path: [V('k')] }, new Map());
  assert.equal(host.constraints.length, 1);
  host = captureHost();
  refType(host, { kind: 'Ref', head: V('input'), path: [countCall()] }, new Map());
  assert.deepEqual(host.tops, [false]);
  host = captureHost();
  refType(host, { kind: 'Ref', head: countCall(), path: [] }, new Map());
  assert.deepEqual(host.tops, [false]);
});

test('kill2: dataRefType past a function, rest segments, shadow template', () => {
  const fNode = { key: 'f', children: new Map(), rules: { kind: 'function', rules: [{ args: [V('x')] }] } };
  const testNode = { key: 'test', children: new Map([['s"f"', fNode]]), rules: null };
  const tree = { children: new Map([['s"test"', testNode]]), rules: null };
  let host = captureHost();
  host.program = { tree };
  host.ruleTypes = new Map();
  dataRefType(host, { kind: 'Ref', head: V('data'), path: [S('test'), S('f'), S('x')] }, new Map());
  assert.equal(host.errors[0].message, 'function data.test.f.x used as reference, not called');
  host = captureHost();
  host.program = { tree };
  host.ruleTypes = new Map();
  dataRefType(host, { kind: 'Ref', head: V('data'), path: [S('test'), V('k'), countCall()] }, new Map());
  assert.deepEqual(host.tops, [false]);
  assert.equal(host.seen.length, 1);
  host = captureHost();
  shadowBody(host, [{ kind: 'Expr', term: { kind: 'Template', parts: ['x', V('y')] } }], new Map());
  assert.deepEqual(host.tops, [false]);
});
