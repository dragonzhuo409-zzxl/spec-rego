// L035 mutant-kill round 2 (calls/checker/program): a nested call is never a
// top call, so an output-argument form nested anywhere is an arity error.
// E2E cases verified vs OPA v1.23.0 oracle, normal and strict; [] compiles.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';
import { collectCallErrors } from '../src/compiler/type-check/calls.js';
import { Checker, writtenKey } from '../src/compiler/type-check/checker.js';
import { checkFunctions, checkTypes, reviewModulesError } from '../src/compiler/type-check/program.js';
import { ANY, NEVER, NUMBER, STRING, } from '../src/compiler/type-check/types.js';
import { Arr, N, ObjT, S, SetT, V } from './L035-type-check-kill-helpers.js';
const ref = (head, ...path) => ({ kind: 'Ref', head: V(head), path });
const nested = () => ({
  kind: 'Call', fn: ref('count'), target: { kind: 'builtin', name: 'count' },
  args: [Arr(N(1)), N(2)], text: 'count([1], 2)',
});
const fNode = { key: 'f', children: new Map(), rules: { kind: 'function', rules: [{ args: [V('x')] }], default: null } };
const testNode = { key: 'test', children: new Map([['s"f"', fNode]]), rules: null };
const tree = { children: new Map([['s"test"', testNode]]), rules: null };
const ruleWith = (over) => ({
  kind: 'complete', ref: ref('p'), args: null, key: null, value: N(1), body: [], else: null, ...over,
});
const errorsIn = (rule, query = []) => collectCallErrors(
  { tree, modules: [], query }, [{ package: { path: [S('test')] }, rules: [rule] }],
).map((e) => e.message);
const expr = (term, over = {}) => ({ kind: 'Expr', term, ...over });
test('kill2: nested output-form call is an arity error in every container', () => {
  const terms = [
    Arr(nested()), SetT(nested()), ObjT([nested(), N(1)]), ObjT([S('a'), nested()]),
    ref('x', nested()), { kind: 'Ref', head: nested(), path: [] },
    { kind: 'Call', fn: nested(), target: { kind: 'builtin', name: 'count' }, args: [Arr(N(1))] },
    { kind: 'ArrayCompr', term: nested(), body: [] },
    { kind: 'ObjectCompr', key: nested(), value: N(1), body: [] },
    { kind: 'ObjectCompr', key: S('a'), value: nested(), body: [] },
    { kind: 'Template', parts: ['x', nested()] },
  ];
  for (const term of terms) assert.deepEqual(errorsIn(ruleWith({ value: term })), ['count: arity mismatch']);
  const bodies = [
    [{ kind: 'SomeIn', key: nested(), value: V('v'), domain: Arr(N(1)) }],
    [{ kind: 'SomeIn', key: null, value: nested(), domain: Arr(N(1)) }],
    [{ kind: 'SomeIn', key: null, value: V('v'), domain: nested() }],
    [{ kind: 'Every', key: nested(), value: V('v'), domain: Arr(N(1)), body: [] }],
    [{ kind: 'Every', key: null, value: nested(), domain: Arr(N(1)), body: [] }],
    [{ kind: 'Every', key: null, value: V('v'), domain: nested(), body: [] }],
    [expr(N(1), { with: [{ target: ref('input', nested()), value: N(1) }] })],
    [expr(N(1), { with: [{ target: ref('input'), value: nested() }] })],
    [expr(N(1), { with: [{ target: nested(), value: N(1) }] })],
    [{ kind: 'ArrayCompr', term: N(1), body: [expr(nested())] }],
  ];
  for (const body of bodies.slice(0, -1)) {
    assert.deepEqual(errorsIn(ruleWith({ body })), ['count: arity mismatch']);
  }
  assert.deepEqual(errorsIn(ruleWith({
    value: { kind: 'ArrayCompr', term: N(1), body: [{ kind: 'SomeIn', key: null, value: V('v'), domain: nested() }] },
  })), ['count: arity mismatch']);
  assert.deepEqual(errorsIn(ruleWith({ ref: ref('p', nested()) })), ['count: arity mismatch']);
  assert.deepEqual(errorsIn(ruleWith({ args: [nested()] })), ['count: arity mismatch']);
  assert.deepEqual(errorsIn(ruleWith({ kind: 'set', key: nested(), value: null })), ['count: arity mismatch']);
});
test('kill2: call resolution -- exact rule, unknown builtin, module arity text', () => {
  const wrongHead = {
    kind: 'Call', fn: ref('y', S('test'), S('f')), target: null, args: [N(1), N(2), N(3)],
  };
  assert.deepEqual(errorsIn(ruleWith({ value: wrongHead })), ['undefined function y.test.f']);
  const scalarHead = { kind: 'Call', fn: { ...S('f'), text: 'f' }, target: null, args: [N(1)] };
  assert.deepEqual(errorsIn(ruleWith({ value: scalarHead })), ['undefined function f']);
  const unknownBuiltin = { kind: 'Call', fn: ref('nope'), target: { kind: 'builtin', name: 'nope.x' }, args: [] };
  assert.deepEqual(errorsIn(ruleWith({ value: unknownBuiltin })), []);
  const fnCall = {
    kind: 'Call', fn: ref('data', S('test'), S('f')), target: { kind: 'function', path: ['test', 'f'] }, args: [N(1), N(2), N(3)],
  };
  assert.deepEqual(errorsIn(ruleWith({ body: [expr(fnCall)] })),
    ['function data.test.f has arity 1, got 3 arguments']);
});
const checker = () => {
  const c = new Checker({ tree, modules: [], query: [] }, new Map([[fNode, STRING]]),
    new Map([[fNode, [ANY]]]));
  c.collect = true;
  c.nodeAt = () => fNode;
  return c;
};
const builtin = (name, args, text) => ({
  kind: 'Call', fn: ref(name), target: { kind: 'builtin', name }, args, text,
});
test('kill2: checker nested top=false, arity reports, output binds', () => {
  let c = checker();
  c.specialCall('assign', builtin('assign', [V('x'), nested()]), new Map(), true);
  assert.deepEqual(c.errors.map((e) => e.message), ['count: arity mismatch']);
  c = checker();
  c.specialCall('eq', builtin('eq', [nested(), N(1)]), new Map(), true);
  assert.deepEqual(c.errors.map((e) => e.message), ['count: arity mismatch']);
  c = checker();
  const env = new Map();
  c.specialCall('eq', builtin('eq', [S('s'), V('x')]), env, true);
  assert.equal(env.get('x').kind, 'string');
  c = checker();
  c.specialCall('internal.member_2', builtin('internal.member_2', [nested()]), new Map(), true);
  assert.deepEqual(c.errors.map((e) => e.message),
    ['count: arity mismatch', 'internal.member_2: arity mismatch']);
  c = checker();
  c.builtinCall('count', builtin('count', [nested()]), new Map(), false);
  assert.deepEqual(c.errors.map((e) => e.message), ['count: arity mismatch']);
  c = checker();
  c.builtinCall('count', builtin('count', [Arr(N(1)), nested(), N(3)], 'outer'), new Map(), true);
  assert.deepEqual(c.errors.map((e) => e.message), ['count: arity mismatch', 'count: arity mismatch']);
  c = checker();
  const env2 = new Map();
  c.builtinCall('count', builtin('count', [Arr(N(1)), V('x')]), env2, true);
  assert.equal(env2.get('x').kind, 'number');
  assert.deepEqual(c.errors, []);
});
test('kill2: checker function calls, shadow assign, comprehension kinds', () => {
  let c = checker();
  const fnTerm = (args) => ({
    kind: 'Call', fn: ref('f'), target: { kind: 'function', path: ['test', 'f'] }, args, text: 'f(...)',
  });
  c.functionCall(fnTerm([nested()]), new Map(), false);
  assert.deepEqual(c.errors.map((e) => e.message), ['count: arity mismatch']);
  c = checker();
  c.functionCall(fnTerm([N(1), N(2)]), new Map(), false);
  assert.deepEqual(c.errors.map((e) => e.message),
    ['function data.test.f has arity 1, got 2 arguments']);
  c = checker();
  const env = new Map();
  c.functionCall(fnTerm([N(1), V('y')]), env, true);
  assert.equal(env.get('y').kind, 'string');
  c = checker();
  const env2 = new Map([['q', { kind: 'set', of: NEVER }]]);
  c.bindFunctionOutput(fnTerm([N(1), V('q')]), env2, 1, NUMBER, ['test', 'f']);
  assert.deepEqual(c.errors, []);
  c = checker();
  c.shadow = new Map([['x', STRING]]);
  const env3 = new Map([['x', STRING]]);
  c.specialCall('assign', builtin('assign', [V('x'), N(1)]), env3, true);
  assert.equal(env3.get('x').kind, 'number');
  c = checker();
  c.shadow = new Map([['x', STRING]]);
  const env4 = new Map([['x', STRING]]);
  c.bindPattern(V('x'), NUMBER, env4);
  assert.equal(env4.get('x').kind, 'string');
  c = checker();
  assert.equal(c.hasBad(undefined), false);
  assert.equal(c.hasBad(42), false);
  assert.equal(c.comprType({ kind: 'ArrayCompr', body: [], term: N(1) }, new Map()).kind, 'array');
  assert.equal(c.comprType({ kind: 'SetCompr', body: [], term: N(1) }, new Map()).kind, 'set');
  const oc = c.comprType({ kind: 'ObjectCompr', body: [], key: S('a'), value: N(1) }, new Map());
  assert.equal(oc.kind, 'object');
  assert.equal(oc.dynamic.key.kind, 'string');
  const tops = [];
  c.typeOf = (term, e, top) => { tops.push(top); return NUMBER; };
  c.comprType({ kind: 'ObjectCompr', body: [], key: V('k'), value: V('v') }, new Map());
  assert.deepEqual(tops, [false, false]);
  tops.length = 0;
  c.comprType({ kind: 'SetCompr', body: [], term: V('x') }, new Map());
  c.comprType({ kind: 'ArrayCompr', body: [], term: V('x') }, new Map());
  assert.deepEqual(tops, [false, false]);
  c = checker();
  const collects = [];
  const literal2 = c.literal.bind(c);
  c.literal = (lit, env5) => { collects.push(c.collect); literal2(lit, env5); };
  c.checkBody([expr(builtin('assign', [V('x'), S('s')]))], new Map());
  assert.deepEqual(collects, [false, false, true]);
});
test('kill2: checker template/object/set terms, some-in/every/with, fixpoint', () => {
  let c = checker();
  c.typeOf({ kind: 'Template', parts: ['x', nested()] }, new Map(), false);
  assert.deepEqual(c.errors.map((e) => e.message), ['count: arity mismatch']);
  c = checker();
  const objType = c.typeOf(ObjT([S('a'), SetT()]), new Map(), false);
  assert.equal(objType.static[0].value.direct, true);
  c = checker();
  c.typeOf(SetT(nested()), new Map(), false);
  assert.deepEqual(c.errors.map((e) => e.message), ['count: arity mismatch']);
  c = checker();
  c.literal({ kind: 'SomeIn', key: null, value: V('v'), domain: nested() }, new Map());
  assert.deepEqual(c.errors.map((e) => e.message), ['count: arity mismatch']);
  c = checker();
  c.shadow = new Map([['k', NUMBER], ['v', STRING]]);
  const env = new Map([['k', NUMBER], ['v', STRING]]);
  c.literal({ kind: 'SomeIn', key: V('k'), value: V('v'), domain: ObjT([S('a'), N(1)]) }, env);
  assert.equal(env.get('k').kind, 'string');
  assert.equal(env.get('v').kind, 'number');
  c = checker();
  c.literal({ kind: 'Every', key: null, value: V('v'), domain: nested(), body: [] }, new Map());
  assert.deepEqual(c.errors.map((e) => e.message), ['count: arity mismatch']);
  c = checker();
  c.literal(expr(N(1), {
    with: [{ target: ref('input', { ...nested(), text: 'seg' }), value: { ...nested(), text: 'val' } }],
  }), new Map());
  assert.deepEqual(c.errors.map((e) => e.message), ['count: arity mismatch', 'count: arity mismatch']);
  c = checker();
  const env2 = new Map();
  c.checkBody([expr(builtin('assign', [V('x'), S('s')]))], env2);
  assert.equal(env2.get('x').kind, 'string');
  c = checker();
  let passes = 0;
  const literal = c.literal.bind(c);
  c.literal = (lit, env3) => { passes++; literal(lit, env3); };
  c.checkBody([expr(builtin('assign', [V('x'), S('s')]))], new Map());
  assert.equal(passes, 3);
  c = checker();
  c.checkBody([expr(builtin('plus', [builtin('count', [N(1)]), S('s')]))], new Map());
  assert.deepEqual(c.errors.map((e) => e.message),
    ['count: invalid argument(s)', 'plus: invalid argument(s)']);
});
test('kill2: program stages, modules review, orphan rule', () => {
  const fooQuery = [expr({ kind: 'Call', fn: ref('data', S('test'), S('foo')), target: null, args: [N(1)] })];
  checkFunctions({ tree: null, modules: [], query: fooQuery });
  checkFunctions({ tree: undefined, modules: [], query: fooQuery });
  checkTypes({ tree: null, modules: [], query: fooQuery });
  checkTypes({ tree: undefined, modules: [], query: fooQuery });
  const refusal = (message) => ({ errors: [{ code: 'rego_type_error', message }] });
  const fooMod = [{ package: { path: [S('test')] }, rules: [ruleWith({
    value: { kind: 'Call', fn: ref('foo'), target: null, args: [N(1)] },
  })] }];
  const fooProgram = { tree, modules: fooMod, query: [] };
  assert.throws(() => reviewModulesError('modules', refusal('undefined function bar'), fooProgram),
    (e) => e.errors[0].message === 'undefined function foo');
  assert.equal(reviewModulesError('modules', refusal('undefined function foo'), fooProgram), false);
  const matchMod = [{ package: { path: [S('test')] }, rules: [ruleWith({
    body: [expr(builtin('eq', [N(1), S('s')]))],
  })] }];
  assert.equal(reviewModulesError('modules', refusal('match error'),
    { tree, modules: matchMod, query: [] }), false);
  const orphan = { tree: { children: new Map(), rules: null }, modules: [
    { package: { path: [S('test')] }, rules: [ruleWith({})] }], query: [] };
  checkTypes(orphan);
});
const CASES = [
  [[], 'x := [count([1], 2)]', ['count: arity mismatch']],
  [[], 'x := {count([1], 2)}', ['count: arity mismatch']],
  [[], 'x := {"a": count([1], 2)}', ['count: arity mismatch']],
  [[], 'x := {count([1], 2): 1}', ['count: arity mismatch']],
  [[], 'x := [1][count([1], 2)]', ['count: arity mismatch']],
  [[], 'x := count(count([1], 2))', ['count: arity mismatch']],
  [[], 'count()', ['count: arity mismatch']],
  [[], 'internal.member_2(1)', ['internal.member_2: arity mismatch']],
  [['package test\nf(x) := x\np := f(1, 2)'], 'x := 1',
    ['function data.test.f has arity 1, got 2 arguments']],
  [[], 'some v in count([1], 2)', ['count: arity mismatch']],
  [[], 'every v in count([1], 2) { v == 1 }', ['count: arity mismatch']],
  [[], 'count([1], x); y := x + "s"', ['plus: invalid argument(s)']],
  [['package test\nq := set()\nf(x) := 1\np if { f(1, q) }'], 'x := 1', []],
  [['package test\nq.a := "s"\np := q.a + 1'], 'x := 1', ['plus: invalid argument(s)']],
  [['package test\nq.a if { true }\np := q.a + 1'], 'x := 1', ['plus: invalid argument(s)']],
  [['package test\np contains count([1], 2)'], 'x := 1', ['count: arity mismatch']],
  [['package test\np["a"] := count([1], 2)'], 'x := 1', ['count: arity mismatch']],
  [['package test\na := "s"\nb := a\nc := b\nd := c + 1'], 'x := 1', ['plus: invalid argument(s)']],
  [['package test\nq := "s" if { count(1) > 0 }\np := q\nr := p + 1\ns := r + 1'], 'x := 1',
    ['count: invalid argument(s)']],
];
test('kill2: oracle-verified e2e cases, normal and strict', () => {
  const errorsOf = (modules, query, strict) => {
    try { rego({ modules, query, strict }); return []; }
    catch (err) { return err.errors.map((e) => e.message); }
  };
  for (const [modules, query, expected] of CASES) {
    assert.deepEqual(errorsOf(modules, query, false), expected, query);
    assert.deepEqual(errorsOf(modules, query, true), expected, `strict ${query}`);
  }
});
test('kill2: program ref-head and object rule types, direct stage', () => {
  const stage = (rules) => {
    const root = { children: new Map(), rules: null };
    for (const rule of rules) {
      const segs = ['test', rule.ref.head.name];
      for (const seg of rule.ref.path) { if (seg.kind !== 'Scalar') break; segs.push(seg.value); }
      let node = root;
      for (const seg of segs) {
        if (!node.children.has(writtenKey(seg))) {
          node.children.set(writtenKey(seg), { key: seg, children: new Map(), rules: null });
        }
        node = node.children.get(writtenKey(seg));
      }
      node.rules = { kind: rule.kind === 'ref' ? 'complete' : rule.kind, rules: [{}], default: null };
    }
    const program = { tree: root, modules: [{ package: { path: [S('test')] }, rules }], query: [] };
    try { checkTypes(program); return []; } catch (e) { return e.errors.map((x) => x.message); }
  };
  const refRule = (path, key, value) => ({
    kind: 'ref', ref: { head: V('q'), path }, args: null, key, value, body: [], else: null,
  });
  const qRef = (...path) => ({ kind: 'Ref', head: V('data'), path: [S('test'), S('q'), ...path] });
  const use = (term) => ruleWith({ value: term });
  assert.deepEqual(stage([refRule([S('a')], null, S('s')), use(builtin('lower', [qRef(S('a'))]))]), []);
  assert.deepEqual(stage([refRule([S('a')], S('s'), null), use(builtin('count', [qRef(S('a'))]))]), []);
  assert.deepEqual(stage([refRule([S('a')], null, nested())]), ['count: arity mismatch']);
  assert.deepEqual(stage([refRule([N(1)], null, S('s')),
    use(builtin('plus', [qRef(N(1)), N(1)]))]), ['plus: invalid argument(s)']);
  assert.deepEqual(stage([ruleWith({ kind: 'object', key: S('a'), value: nested() })]), ['count: arity mismatch']);
  assert.deepEqual(stage([{ ...refRule([V('x'), N(1)], null, S('s')),
    body: [expr(builtin('assign', [V('x'), S('a')]))] }, use(qRef(S('a'), S('b')))]),
  ['undefined ref: data.test.q.a.b']);
  const chain = (name, value) => ({ ...ruleWith({ value }), ref: { head: V(name), path: [] } });
  const q = (name) => ({ kind: 'Ref', head: V('data'), path: [S('test'), S(name)] });
  assert.deepEqual(stage([chain('q1', Arr(S('s'))), chain('q2', Arr(q('q1'))),
    chain('q3', Arr(q('q2'))),
    chain('p', builtin('plus', [{ kind: 'Ref', head: q('q3'), path: [N(0), N(0), N(0)] }, N(1)]))]),
  ['plus: invalid argument(s)']);
});