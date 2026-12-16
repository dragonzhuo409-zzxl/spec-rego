// L035 mutant-kill battery round 3: the `top` flag contract. A nested term is
// never a top expression (only there may a call give its output, `==` be a
// match error, or `in` bind its result), pinned at every call site.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { Checker } from '../src/compiler/type-check/checker.js';
import { functionArityError } from '../src/compiler/type-check/function-args.js';
import {
  bindPattern, checkMember, comprMisparse, objectType, patternType,
} from '../src/compiler/type-check/patterns.js';
import { dataRefType, refType, shadowBody, walkSegments } from '../src/compiler/type-check/refs.js';
import { ANY, NUMBER, STRING, typeKey } from '../src/compiler/type-check/types.js';
import { Arr, N, ObjT, S, SetT, V, fakeHost } from './L035-type-check-kill-helpers.js';

function recordingHost(over = {}) {
  const host = fakeHost(over);
  host.tops = [];
  const typeOf = host.typeOf;
  host.typeOf = (term, env, top) => { host.tops.push([term, top]); return typeOf(term, env, top); };
  return host;
}
const topOf = (host, term) => host.tops.find(([t]) => t === term)?.[1];

test('kill3: patterns and refs pass top=false for nested terms', () => {
  const host = recordingHost();
  const env = new Map();
  const call = { kind: 'Call', text: 'c' };
  patternType(host, call, env);
  assert.equal(topOf(host, call), false);
  const value = { kind: 'Call', text: 'v' };
  objectType(host, ObjT([S('a'), value]), env, false);
  assert.equal(topOf(host, value), false);
  const dynKey = { kind: 'Call', text: 'k' };
  objectType(host, ObjT([dynKey, N(1)]), env, true);
  assert.equal(topOf(host, dynKey), false);
  const bindKey = { kind: 'Call', text: 'bk' };
  bindPattern(host, ObjT([bindKey, V('x')]), ANY, env);
  assert.equal(topOf(host, bindKey), false);
  const other = { kind: 'Ref', text: 'r' };
  bindPattern(host, other, ANY, env);
  assert.equal(topOf(host, other), false);
  const comprArg = { kind: 'Call', text: 'ca' };
  comprMisparse(host, Arr({
    kind: 'Call', target: { name: 'or' }, infix: '|', args: [comprArg, V('y')],
  }), env);
  assert.equal(topOf(host, comprArg), false);
  const domain2 = { kind: 'Call', text: 'd2' };
  checkMember(host, 'internal.member_2', { args: [V('v'), domain2] }, new Map(), false);
  assert.equal(topOf(host, domain2), false);
  const domain3 = { kind: 'Call', text: 'd3' };
  checkMember(host, 'internal.member_3', { args: [V('k'), V('v'), domain3] }, new Map(), false);
  assert.equal(topOf(host, domain3), false);
  const seg = { kind: 'Call', text: 'seg' };
  walkSegments(host, ANY, [seg], { kind: 'Ref', head: V('x'), path: [seg] }, env);
  assert.equal(topOf(host, seg), false);
  const rest = { kind: 'Call', text: 'rest' };
  const dataHost = recordingHost();
  dataHost.program = { tree: { key: 'data', rules: null, children: new Map() } };
  dataRefType(dataHost, { kind: 'Ref', head: V('data'), path: [S('nope'), rest] }, env);
  assert.equal(topOf(dataHost, rest), false);
  const inputSeg = { kind: 'Call', text: 'iseg' };
  refType(host, { kind: 'Ref', head: V('input'), path: [inputSeg] }, env);
  assert.equal(topOf(host, inputSeg), false);
  const head = { kind: 'Call', text: 'head' };
  refType(host, { kind: 'Ref', head, path: [] }, env);
  assert.equal(topOf(host, head), false);
  const part = { kind: 'Call', text: 'part' };
  shadowBody(host, [{ kind: 'Expr', term: { kind: 'Template', parts: ['a', part] } }], env);
  assert.equal(topOf(host, part), false);
  const extra = { kind: 'Call', text: 'extra' };
  functionArityError(host, { args: [N(1), extra] }, env, [N(1), extra], 1, ['test', 'f'], ANY);
  assert.equal(topOf(host, extra), false);
  // bindPattern's declare defaults to false: a shadowed name still narrows.
  const shadowHost = fakeHost();
  shadowHost.shadow = new Map([['x', STRING]]);
  shadowHost.bindVar = (e, name, _type) => e.set(name, NUMBER);
  const shadowEnv = new Map([['x', NUMBER]]);
  bindPattern(shadowHost, V('x'), STRING, shadowEnv);
  assert.equal(typeKey(shadowEnv.get('x')), 'number');
});

test('kill3: checker passes top=false for nested terms', () => {
  const program = { tree: { key: 'data', rules: null, children: new Map() }, modules: [], query: [] };
  const checker = new Checker(program, new Map());
  checker.collect = true;
  const tops = [];
  const orig = checker.typeOf.bind(checker);
  checker.typeOf = (term, env, top) => { tops.push([term, top]); return orig(term, env, top); };
  const topOfTerm = (term) => tops.find(([t]) => t === term)?.[1];
  const env = new Map();
  const marked = (text) => ({ kind: 'Call', target: { name: 'count' }, text, fn: { kind: 'Ref', head: V('count'), path: [] }, args: [Arr(N(1))] });
  const rhs = marked('rhs');
  checker.specialCall('assign', { args: [V('x'), rhs], text: 'assign' }, env, true);
  assert.equal(topOfTerm(rhs), false);
  const left = marked('left'); const right = marked('right');
  checker.specialCall('eq', { args: [left, right], text: 'eq' }, env, true);
  assert.equal(topOfTerm(left), false);
  assert.equal(topOfTerm(right), false);
  const arityArg = marked('arity');
  checker.specialCall('assign', { args: [arityArg], text: 'assign1' }, env, true);
  assert.equal(topOfTerm(arityArg), false);
  const builtinArg = marked('barg');
  checker.builtinCall('count', { args: [builtinArg], text: 'count' }, env, true);
  assert.equal(topOfTerm(builtinArg), false);
  const extraArg = marked('extra');
  checker.builtinCall('count', { args: [Arr(N(1)), N(2), extraArg], text: 'count3' }, env, true);
  assert.equal(topOfTerm(extraArg), false);
  const fnArg = marked('fnarg');
  checker.functionCall({
    target: { kind: 'function', path: ['test', 'f'] }, args: [fnArg], text: 'f',
    fn: { kind: 'Ref', head: V('data'), path: [S('test'), S('f')] },
  }, env, true);
  assert.equal(topOfTerm(fnArg), false);
  const seg = marked('fnseg');
  checker.callTypeInner({
    target: { name: 'count' }, args: [Arr(N(1))], text: 'count',
    fn: { kind: 'Ref', head: V('data'), path: [seg] },
  }, env, true);
  assert.equal(topOfTerm(seg), false);
  const undefArg = marked('undef');
  checker.callTypeInner({
    target: null, args: [undefArg], text: 'foo',
    fn: { kind: 'Ref', head: V('foo'), path: [] },
  }, env, true);
  assert.equal(topOfTerm(undefArg), false);
  const comprTerm = marked('compr');
  checker.comprType({ kind: 'ArrayCompr', term: comprTerm, body: [] }, env);
  assert.equal(topOfTerm(comprTerm), false);
  const setComprTerm = marked('setcompr');
  checker.comprType({ kind: 'SetCompr', term: setComprTerm, body: [] }, env);
  assert.equal(topOfTerm(setComprTerm), false);
  const comprKey = marked('ckey'); const comprValue = marked('cvalue');
  checker.comprType({ kind: 'ObjectCompr', key: comprKey, value: comprValue, body: [] }, env);
  assert.equal(topOfTerm(comprKey), false);
  assert.equal(topOfTerm(comprValue), false);
  const setItem = marked('setitem');
  checker.typeOf(SetT(setItem), env, true);
  assert.equal(topOfTerm(setItem), false);
  const objValue = marked('objvalue');
  checker.typeOf(ObjT([S('a'), objValue]), env, true);
  assert.equal(topOfTerm(objValue), false);
  const part = marked('part');
  checker.typeOf({ kind: 'Template', parts: ['a', part] }, env, true);
  assert.equal(topOfTerm(part), false);
  const domain = marked('domain');
  checker.literal({ kind: 'SomeIn', key: null, value: V('v'), domain }, new Map());
  assert.equal(topOfTerm(domain), false);
  const everyDomain = marked('edom');
  checker.literal({ kind: 'Every', domain: everyDomain, body: [] }, new Map());
  assert.equal(topOfTerm(everyDomain), false);
  const withSeg = marked('wseg'); const withValue = marked('wvalue');
  checker.literal({
    kind: 'Expr', term: N(1),
    with: [{ target: { path: [withSeg] }, value: withValue }],
  }, new Map());
  assert.equal(topOfTerm(withSeg), false);
  assert.equal(topOfTerm(withValue), false);
  // Checker.bindPattern declare defaults to false even inside a comprehension.
  checker.shadow = new Map([['x', STRING]]);
  const shadowEnv = new Map([['x', NUMBER]]);
  checker.bindPattern(V('x'), STRING, shadowEnv);
  assert.equal(typeKey(shadowEnv.get('x')), 'number');
});
