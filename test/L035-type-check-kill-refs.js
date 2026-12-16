// L035 mutant-kill battery (refs.js).
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { num } from '../src/core/number.js';
import { groundKeyId } from '../src/compiler/type-check/patterns.js';
import {
  dataRefType, isFunctionRef, nodeAt, packageType, refType, shadowBody, walkSegments,
} from '../src/compiler/type-check/refs.js';
import {
  ANY, BOOLEAN, NEVER, NUMBER, STRING, arrayOfType, objectOfType, setOfType, typeKey, unionOf,
} from '../src/compiler/type-check/types.js';
import { Arr, N, ObjT, S, V, arr, fakeHost, obj } from './L035-type-check-kill-helpers.js';

test('kill: walkSegments steps, binds and rendering', () => {
  const ref = (head, ...path) => ({ kind: 'Ref', head, path, text: 'r' });
  const walk = (type, seg, env = new Map()) => {
    const host = fakeHost();
    const out = walkSegments(host, type, [seg], ref(V('x'), seg), env);
    return { host, out, env };
  };
  assert.equal(typeKey(walk(arr(NUMBER, STRING), N(1)).out), 'string');
  assert.equal(walk(arr(NUMBER), N(1)).host.errors[0].message, 'undefined ref: x[1]');
  assert.equal(walk(arr(NUMBER), N(-1)).host.errors.length, 1);
  assert.equal(typeKey(walk(arrayOfType(STRING), N(9)).out), 'string');
  assert.equal(walk(arr(NUMBER), S('a')).host.errors[0].message, 'undefined ref: x.a');
  assert.equal(walk(arr(NUMBER), { kind: 'Scalar', value: num('1.5'), text: '1.5' }).host.errors.length, 1);
  const varArr = walk(arr(NUMBER), V('k'));
  assert.equal(typeKey(varArr.env.get('k')), 'number');
  assert.equal(varArr.host.constraints.length, 1);
  const badVar = fakeHost({ typeOf: () => STRING });
  const envBad = new Map([['k', STRING]]);
  walkSegments(badVar, arr(NUMBER), [V('k')], ref(V('x'), V('k')), envBad);
  assert.equal(badVar.errors.length, 1);
  assert.equal(typeKey(walk(setOfType(NUMBER), N(2)).out), 'number');
  assert.equal(walk(setOfType(NUMBER), S('a')).host.errors.length, 1);
  assert.equal(walk(setOfType(NEVER), S('a')).host.errors.length, 1);
  const varSet = walk(setOfType(STRING), V('k'));
  assert.equal(typeKey(varSet.env.get('k')), 'string');
  assert.equal(typeKey(walk(obj([['a', NUMBER]]), S('a')).out), 'number');
  assert.equal(walk(obj([['a', NUMBER]]), S('if')).host.errors[0].message, 'undefined ref: x["if"]');
  assert.equal(typeKey(walk(objectOfType(STRING, BOOLEAN), S('z')).out), 'boolean');
  assert.equal(walk(objectOfType(NUMBER, BOOLEAN), S('z')).host.errors.length, 1);
  const constType = obj([], null, [{ id: groundKeyId(N(2)), key: NUMBER, value: STRING }]);
  assert.equal(typeKey(walk(constType, N(2)).out), 'string');
  assert.equal(walk(constType, N(3)).host.errors.length, 1);
  const varObj = walk(obj([['a', NUMBER]]), V('k'));
  assert.equal(typeKey(varObj.env.get('k')), 'string');
  assert.equal(walk(obj([]), V('k')).host.errors.length, 0);
  assert.equal(typeKey(walk(ANY, S('a')).out), 'any');
  assert.equal(typeKey(walk(NEVER, S('a')).out), 'never');
  assert.equal(walk(NUMBER, S('a')).host.errors.length, 1);
  const unionWalk = walk(unionOf([obj([['a', NUMBER]]), obj([['b', STRING]])]), S('a'));
  assert.equal(typeKey(unionWalk.out), 'number');
  assert.equal(walk(unionOf([obj([['a', NUMBER]]), NUMBER]), S('z')).host.errors.length, 1);
  const groundHead = fakeHost();
  walkSegments(groundHead, obj([['a', NUMBER]]), [S('b')],
    ref(ObjT([S('b'), N(2)], [S('a'), N(1)]), S('b')), new Map());
  assert.equal(groundHead.errors[0].message, 'undefined ref: {"a": 1, "b": 2}.b');
});

test('kill: packageType, nodeAt, dataRefType, refType, isFunctionRef', () => {
  const ruleNode = { key: 'q', rules: { kind: 'complete' }, children: new Map() };
  const fnNode = { key: 'f', rules: { kind: 'function' }, children: new Map() };
  const subNode = { key: 'sub', path: ['sub'], rules: null, children: new Map([['s"q"', ruleNode]]) };
  const numNode = { key: 2, rules: { kind: 'complete' }, children: new Map() };
  const root = {
    key: 'data', path: [], rules: null,
    children: new Map([['s"q"', ruleNode], ['s"f"', fnNode], ['s"sub"', subNode], ['n:2', numNode]]),
  };
  const host = fakeHost();
  host.program = { tree: root, modules: [{ package: { path: [{ value: 'sub' }] } }] };
  host.ruleTypes = new Map([[ruleNode, NUMBER]]);
  host.nodeAt = (path) => nodeAt(host, path);
  const pkg = packageType(host, root);
  assert.deepEqual(pkg.static.map((f) => f.key), ['q', 'sub']);
  assert.equal(typeKey(pkg.static[0].value), 'number');
  assert.equal(packageType(host, root), pkg);
  assert.equal(nodeAt(host, ['sub', 'q']), ruleNode);
  assert.equal(nodeAt(host, ['nope', 'q']), undefined);
  assert.equal(nodeAt(host, [num(2)]), numNode);
  const dataRef = (...path) => ({ kind: 'Ref', head: V('data'), path, text: 'data' });
  assert.equal(typeKey(dataRefType(host, dataRef(S('q')), new Map())), 'number');
  assert.equal(typeKey(dataRefType(host, dataRef(S('f')), new Map())), 'function');
  assert.match(host.errors.at(-1).message, /used as reference/);
  assert.equal(typeKey(dataRefType(host, dataRef(S('f'), S('x')), new Map())), 'any');
  assert.equal(typeKey(dataRefType(host, dataRef(S('q'), S('x')), new Map())), 'any');
  assert.match(host.errors.at(-1).message, /undefined ref/);
  const before = host.errors.length;
  assert.equal(typeKey(dataRefType(host, dataRef(N(2)), new Map())), 'any');
  assert.equal(host.errors.length, before);
  dataRefType(host, dataRef(S('sub'), N(1)), new Map());
  assert.match(host.errors.at(-1).message, /undefined ref/);
  host.inQuery = true;
  const rootOnly = fakeHost();
  rootOnly.program = {
    tree: { key: 'data', path: [], rules: null, children: new Map([['s"q"', ruleNode]]) },
    modules: [{ package: { path: [] } }],
  };
  rootOnly.inQuery = true;
  dataRefType(rootOnly, dataRef(N(1)), new Map());
  assert.equal(rootOnly.errors.length, 1);
  rootOnly.inQuery = false;
  dataRefType(rootOnly, dataRef(N(1)), new Map());
  assert.equal(rootOnly.errors.length, 1);
  const emptyRoot = fakeHost();
  emptyRoot.program = { tree: { key: 'data', rules: null, children: new Map() } };
  emptyRoot.inQuery = true;
  dataRefType(emptyRoot, dataRef(N(1)), new Map());
  assert.equal(emptyRoot.errors.length, 0);
  assert.equal(typeKey(refType(host, { kind: 'Ref', head: V('input'), path: [S('a'), V('k')] },
    new Map())), 'any');
  const varHost = fakeHost();
  const env = new Map([['x', obj([['a', STRING]])]]);
  assert.equal(typeKey(refType(varHost, { kind: 'Ref', head: V('x'), path: [S('a')] }, env)), 'string');
  assert.equal(varHost.constraints.length, 1);
  assert.equal(isFunctionRef(host, dataRef(S('f'))), true);
  assert.equal(isFunctionRef(host, dataRef(S('q'))), false);
  assert.equal(isFunctionRef(host, dataRef(V('k'))), false);
  assert.equal(isFunctionRef(host, { kind: 'Ref', head: V('x'), path: [S('f')] }), false);
  assert.equal(isFunctionRef(host, V('f')), false);
});

test('kill: shadowBody walks refs, comprehensions, templates, with', () => {
  const host = fakeHost();
  host.program = { tree: { key: 'data', rules: null, children: new Map() } };
  host.argConstraints = new Map([['x', null]]);
  const tpl = (name) => ({ kind: 'Template', parts: ['a', V(name), 'b'] });
  const compr = { kind: 'ArrayCompr', term: V('x'), body: [] };
  const call = {
    kind: 'Call',
    fn: { kind: 'Ref', head: V('data'), path: [S('test'), tpl('fnseg')] },
    args: [Arr(tpl('arr')), ObjT([S('k'), tpl('obj')]), compr, tpl('arg')],
  };
  const lit = {
    kind: 'Expr', term: call,
    with: [{ target: { path: [S('a'), tpl('withseg')] }, value: tpl('mock') }],
  };
  host.nodeAt = () => undefined;
  shadowBody(host, [lit,
    { kind: 'SomeIn', key: tpl('skey'), value: tpl('sval'), domain: tpl('sdom') },
    { kind: 'Every', domain: tpl('edom'), body: [{ kind: 'Expr', term: tpl('ebody') }] },
    { kind: 'And', left: [{ kind: 'Expr', term: tpl('left') }],
      right: [{ kind: 'Expr', term: tpl('right') }] },
    { kind: 'Or', left: [], right: [{ kind: 'Expr', term: null }] },
    { kind: 'Some', vars: [V('s')] },
  ], new Map());
  const seenNames = host.seen.map((t) => t.name ?? t.kind);
  for (const name of ['fnseg', 'arr', 'obj', 'ArrayCompr', 'arg', 'withseg', 'mock',
    'skey', 'sval', 'sdom', 'edom', 'ebody', 'left', 'right']) {
    assert.ok(seenNames.includes(name), `seen ${name}`);
  }
  assert.equal(host.argConstraints.size, 1);
  const fnHost = fakeHost();
  fnHost.nodeAt = () => ({ rules: { kind: 'function' } });
  shadowBody(fnHost, [{
    kind: 'Expr', term: V('x'),
    with: [{
      target: { path: [] },
      value: { kind: 'Ref', head: V('data'), path: [S('f')] },
    }],
  }], new Map());
  assert.equal(fnHost.seen.length, 0);
});

