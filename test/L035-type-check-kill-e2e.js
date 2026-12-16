// L035-type-check mutant-kill battery (e2e): every case's expected error list
// was verified against the OPA v1.23.0 oracle (tools-opa/opa eval), normal and
// strict where marked; [] means the program compiles.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';
import { Checker, functionName, ruleArity, writtenKey } from '../src/compiler/type-check/checker.js';
import { checkFunctions, checkTypes, reviewModulesError } from '../src/compiler/type-check/program.js';
import { NUMBER, STRING, typeKey, unionOf } from '../src/compiler/type-check/types.js';
import { N, S, V } from './L035-type-check-kill-helpers.js';

// [modules, query, expected type-error messages, strict gives the same]
const CASES = [
  [[], "x := [foo(1)]", ["undefined function foo"], true],
  [[], "x := {foo(1)}", ["undefined function foo"], true],
  [[], "x := {foo(1): 1}", ["undefined function foo"], true],
  [[], "x := {\"a\": foo(1)}", ["undefined function foo"], true],
  [[], "x := {\"a\": 1}[foo(1)]", ["undefined function foo"], true],
  [[], "x := input[foo(1)]", ["undefined function foo"], true],
  [["package test\np if { every x in foo(1) { x == 1 } }"], "x := 1", ["undefined function foo"], true],
  [["package test\np if { some x in foo(1) }"], "x := 1", ["undefined function foo"], true],
  [[], "count([1], [x])", ["count: invalid argument(s)"], true],
  [[], "count([1], {\"a\": x})", ["count: invalid argument(s)"], true],
  [[], "equal(1, 2, [x])", ["equal: invalid argument(s)"], true],
  [[], "x := 1; count([1], x)", [], true],
  [["package test\nf(x) := \"s\"\np if { f(1, [y]) }"], "x := 1", ["data.test.f: invalid argument(s)"], true],
  [["package test\nf(x) := \"s\"\np if { f(1, \"s\") }"], "x := 1", [], true],
  [["package test\nf(x) := x + 1\np := f(1, 2, 3)"], "x := 1", ["function data.test.f has arity 1, got 3 arguments"], true],
  [["package test\nf(x) := x + 1"], "data.test.f()", ["data.test.f: arity mismatch"], true],
  [["package test\nf(x) := x + 1"], "x := data.test.f()", ["data.test.f: arity mismatch"], true],
  [["package test\nf(x) := x + 1"], "data.test.f(1, 2, 3)", ["data.test.f: arity mismatch"], true],
  [["package test\nf contains 1\np if { f(1) }"], "x := 1", ["undefined function data.test.f"], true],
  [["package test\nf[\"a\"] := 1\np := f(1)"], "x := 1", ["undefined function data.test.f"], true],
  [["package test\ndefault f(x) := 1\nf(x) := 2 if { x > 0 }\np := f(\"s\")"], "x := 1", [], true],
  [["package test\np := data.lib[1](2)"], "x := 1", ["undefined function data.lib[1]"], true],
  [["package test\np := data.lib[\"a b\"](2)"], "x := 1", ["undefined function data.lib[\"a b\"]"], true],
  [["package test\np := data.lib[\"if\"](2)"], "x := 1", ["undefined function data.lib[\"if\"]"], true],
  [["package test\ncount(x) := 1\np := count(\"s\")"], "x := 1", [], true],
  [["package test\nf(x) := concat(\"\", [x])\np := f(1)"], "x := 1", ["data.test.f: invalid argument(s)"], true],
  [["package test\nf(x) := y if { y := x + 1; z := concat(\"\", [x]) }\np := f(true)"], "x := 1", ["concat: invalid argument(s)"], true],
  [["package test\nf(x) := y if { y := x + 1; z := concat(\"\", [x]) }\np := f(1)"], "x := 1", ["concat: invalid argument(s)"], true],
  [["package test\nf({k: v}) := v + 1\np := f({\"a\": \"s\"})"], "x := 1", ["data.test.f: invalid argument(s)"], true],
  [["package test\nf({1: v}) := v + 1\np := f({1: \"s\"})"], "x := 1", ["data.test.f: invalid argument(s)"], true],
  [["package test\nf({x}) := x + 1\np := f({\"s\"})"], "x := 1", ["data.test.f: invalid argument(s)"], true],
  [["package test\nf(1) := 2\nf(x) := 3 if { x > 0 }\np := f(\"s\")"], "x := 1", [], true],
  [["package test\nf(x) := g(x)\ng(y) := y + 1\np := f(\"s\")"], "x := 1", ["data.test.f: invalid argument(s)"], true],
  [["package test\nf(x) := 1 if { some v in x }\np := f(1)"], "x := 1", [], true],
  [["package test\nf(x) := 1 if { x in [1, 2] }\np := f(\"s\")"], "x := 1", ["data.test.f: invalid argument(s)"], true],
  [["package test\nf(x) := y if { count(x, y) }\np := f(1)"], "x := 1", ["data.test.f: invalid argument(s)"], true],
  [["package test\nf(x) := 1 if { x == [1, \"s\"] }\np := f([1, 2])"], "x := 1", ["data.test.f: invalid argument(s)"], true],
  [["package test\nq contains \"s\"\np := q[0] + 1"], "x := 1", ["undefined ref: data.test.q[0]"], true],
  [["package test\nq[k] := \"s\" if { k := \"a\" }\np := q.b + 1"], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\nq.a.b := \"s\"\np := q.a.b + 1"], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\nq[1] := \"s\"\np := q[1] + 1"], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\nq[x] := \"s\" if { x := \"a\" }\np := q.a + 1"], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\nq[[1]] := \"s\"\np := q[[1]] + 1"], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\np := q + 1\nq := \"s\""], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\nq := \"s\" if { input.x }\ndefault q := 1\np := q + 1"], "x := 1", [], true],
  [["package test\nq := 1 if { input.x } else := \"s\" if { true }\np := count(q)"], "x := 1", [], true],
  [[], "some x; x = \"s\"; y := x + 1", ["plus: invalid argument(s)"], true],
  [[], "some v in {\"a\": \"s\"}; y := v + 1", ["plus: invalid argument(s)"], true],
  [[], "some k in {\"a\": 1}; y := k + 1", [], true],
  [[], "x := data[1]", [], true],
  [["package test\np := data[1]"], "x := 1", [], true],
  [["package test\nq := 1\np := data.test[1]"], "x := 1", ["undefined ref: data.test[1]"], true],
  [["package test\np := count(1)\nq if { 1 = \"a\" }"], "x := 1", ["count: invalid argument(s)", "match error"], true],
  [["package test\np := foo(1) if { y := count(1) }"], "x := 1", ["undefined function foo"], true],
  [[], "x := lower(count(1))", ["count: invalid argument(s)"], true],
  [[], "[x, y] = [1, \"s\"]; z := y + 1", ["plus: invalid argument(s)"], true],
  [[], "{\"a\": x} = {\"a\": \"s\"}; z := x + 1", ["plus: invalid argument(s)"], true],
  [[], "x = [1, \"s\"]; z := x[1] + 1", ["plus: invalid argument(s)"], true],
  [[], "x := [1, \"s\"]; z := x[0] + 1", [], true],
  [[], "x := {\"a\": [1]}; z := x.a[0] + 1", [], true],
  [[], "x := {1, \"s\"}; z := count(x)", [], true],
  [[], "x := time.clock([2020, 1, 1, 0, 0, 0])", ["time.clock: invalid argument(s)"], true],
  [[], "x := [1, 2] & {1}", ["and: invalid argument(s)"], true],
  [[], "x := {1, 2} - {1}", [], true],
  [[], "x := {1, 2} - 1", [], false],
  [["package test\nf(x) := set()\np := count(f(1))"], "x := 1", [], true],
  [["package test\nq := [set()]\np := q[0] + 1"], "x := 1", [], true],
  [["package test\np if { q := set(); q = 1 }"], "x := 1", ["match error"], true],
  [["package test\nf(x) := x\np := [f]"], "x := 1", ["function data.test.f used as reference, not called"], true],
  [["package test\nf(x) := x\np := {\"a\": f}"], "x := 1", ["function data.test.f used as reference, not called"], true],
  [["package test\nf(x) := x\np if { f = 1 }"], "x := 1", ["function data.test.f used as reference, not called", "match error"], true],
  [["package test\nf(x) := x\np if { 1 = f }"], "x := 1", ["match error", "function data.test.f used as reference, not called"], true],
  [["package test\nf(x) := x\np := f == 1"], "x := 1", ["equal: invalid argument(s)", "function data.test.f used as reference, not called"], true],
  [["package test\nf(x) := x\np if { f == 1 }"], "x := 1", ["function data.test.f used as reference, not called", "match error"], true],
  [[], "x := 1 in [1, 2]", [], true],
  [[], "x := \"a\" in {\"a\": 1}", ["match error"], true],
  [[], "internal.member_2(1, [1])", [], true],
  [["package test\np := 1\np := 2"], "x := 1", [], true],
  [["package test\nq := {\"a\": 1}\np := q.b.c"], "x := 1", ["undefined ref: data.test.q.b.c"], true],
  [[], "x := [[1]][0][1]", ["undefined ref: [[1]][0][1]"], true],
  [[], "x := {\"a\": {\"b\": 1}}.a.c", ["undefined ref: {\"a\": {\"b\": 1}}.a.c"], true],
  [[], "x := [1, 2][k]", [], true],
  [[], "x := {\"a\": 1}[k]", [], true],
  [[], "x := {1, 2}[k]", [], true],
  [[], "x := count(1) + \"s\"", ["count: invalid argument(s)", "plus: invalid argument(s)"], true],
  [["package test\nf(x) := y if { y := x + 1; z := concat(\"\", [x]) }\np := f(true)"], "x := 1", ["concat: invalid argument(s)"], true],
  [["package test\nf(x) := y if { y := concat(\"\", [x]); z := x + 1 }\np := f(1)"], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\nf(x) := x + 1 if { count(1) > 0 }\np := f(\"s\")"], "x := 1", ["count: invalid argument(s)"], true],
  [["package test\nq := \"s\" if { count(1) > 0 }\np := q\nr := p + 1"], "x := 1", ["count: invalid argument(s)"], true],
  [["package test\nq := \"s\" if { count(1) > 0 }\np := q + 1\nr := p + \"s\""], "x := 1", ["count: invalid argument(s)", "plus: invalid argument(s)"], true],
  [["package test\nf(x) := x\np if { 1 = f }"], "x := 1", ["match error", "function data.test.f used as reference, not called"], true],
  [["package test\nf(x) := x\np if { f == 1 }"], "x := 1", ["function data.test.f used as reference, not called", "match error"], true],
  [["package test\nf(x) := x\np if { equal(f, 1) }"], "x := 1", ["match error", "function data.test.f used as reference, not called"], true],
  [[], "x := {1 == \"a\"}", [], true],
  [[], "x := {(1 == \"a\"): 1}", [], true],
  [[], "x := {\"a\": 1 == \"a\"}", [], true],
  [[], "x := input[1 == \"a\"]", [], true],
  [[], "x := count(1 == \"a\")", ["count: invalid argument(s)"], true],
  [[], "count([1], 1 == \"a\")", ["count: invalid argument(s)"], true],
  [["package test\nf(x) := x\np := f(1 == \"a\")"], "x := 1", [], true],
  [[], "x := foo(1 == \"a\")", ["undefined function foo"], true],
  [["package test\np contains 1 == \"a\""], "x := 1", [], true],
  [["package test\np[\"a\"] := 1 == \"a\""], "x := 1", [], true],
  [["package test\np[1 == \"a\"] := 1"], "x := 1", [], true],
  [["package test\nf(x) := 1 == \"a\""], "x := 1", [], true],
  [[], "some v in [1 == \"a\"]", [], true],
  [[], "every v in [1 == \"a\"] { v == true }", [], true],
  [["package test\np if { x := 1 with input as [1 == \"a\"] }"], "x := 1", [], true],
  [[], "[1 == \"a\"] = [true]", [], true],
  [[], "x := [1 == \"a\"]; y := x[0]", [], true],
  [["package test\nf := 1\np := [f(1)]"], "x := 1", ["function data.test.f has arity 0, got 1 argument"], true],
  [["package test\nf := 1\np := {f(1)}"], "x := 1", ["function data.test.f has arity 0, got 1 argument"], true],
  [["package test\nf := 1\np := {f(1): 1}"], "x := 1", ["function data.test.f has arity 0, got 1 argument"], true],
  [["package test\nf := 1\np := {\"a\": f(1)}"], "x := 1", ["function data.test.f has arity 0, got 1 argument"], true],
  [["package test\nf := 1\np := {\"a\": 1}[f(1)]"], "x := 1", ["function data.test.f has arity 0, got 1 argument"], true],
  [["package test\nf := 1\np if { some v in [f(1)] }"], "x := 1", ["function data.test.f has arity 0, got 1 argument"], true],
  [["package test\nf := 1\np if { every v in [f(1)] { v == 1 } }"], "x := 1", ["function data.test.f has arity 0, got 1 argument"], true],
  [["package test\nf := 1\np if { x := 1 with input as f(1) }"], "x := 1", ["function data.test.f has arity 0, got 1 argument"], true],
  [["package test\nf := 1\np contains f(1)"], "x := 1", ["function data.test.f has arity 0, got 1 argument"], true],
  [["package test\nf := 1\np[\"a\"] := f(1)"], "x := 1", ["function data.test.f has arity 0, got 1 argument"], true],
  [["package test\nf := 1\ng(x) := f(1)"], "x := 1", ["function data.test.f has arity 0, got 1 argument"], true],
  [[], "count([1], x); y := lower(x)", ["lower: invalid argument(s)"], true],
  [["package test\nf(x) := \"s\"\np if { f(1, y); z := y + 1 }"], "x := 1", ["plus: invalid argument(s)"], true],
  [[], "\"s\" = x; y := x + 1", ["plus: invalid argument(s)"], true],
  [["package test\nq.a contains \"s\"\np := q.a[0] + 1"], "x := 1", ["undefined ref: data.test.q.a[0]"], true],
  [["package test\nq.a contains \"s\"\np := count(q.a)"], "x := 1", [], true],
  [["package test\nq[\"a\"] if { true }\np := q.a + 1"], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\nq[count(1)] := 1"], "x := 1", ["count: invalid argument(s)"], true],
  [["package test\nq[1 == \"a\"] := 1"], "x := 1", [], true],
  [["package test\nf(x) := \"s\""], "x := data.test.f(1, y); z := y + 1", ["data.test.f: arity mismatch"], true],
  [[], "x := input[count(1)]", ["count: invalid argument(s)"], true],
  [["package test\nf(x) := x\np := y.test.f(1, 2)"], "x := 1", ["undefined function y.test.f"], true],
  [[], "x := [count([1], 2)]", ["count: arity mismatch"], true],
  [[], "x := count([1], [y]); z := y + 1", ["count: arity mismatch"], true],
  [["package test\np if { x := count(1); y := \"s\" + 1 }"], "x := 1", ["count: invalid argument(s)", "plus: invalid argument(s)"], true],
  [["package test\nq := {\"a\": 1}\np := q.b\nr := count(1)"], "x := 1", ["undefined ref: data.test.q.b", "count: invalid argument(s)"], true],
  [["package test\np if { y := count(1); x := \"s\"; z := x + 1 }"], "x := 1", ["count: invalid argument(s)", "plus: invalid argument(s)"], true],
  [[], "x := {\"a\": 1}[1 == \"a\"]", ["undefined ref: {\"a\": 1}[equal(1, \"a\")]"], true],
  [["package test\np := data.lib[1 == \"a\"].f(1)"], "x := 1", ["undefined function data.lib[equal(1, \"a\")].f"], true],
  [["package test\nf(x) := x\np := f.x + 1"], "x := 1", ["function data.test.f.x used as reference, not called"], true],
  [["package test\nq := {\"a\": 1}\np := data.test.q[count(1)]"], "x := 1", ["count: invalid argument(s)"], true],
  [["package test\nq.a.b := \"s\"\np := q.a.c + 1"], "x := 1", [], true],
  [["package test\nq.a.b := \"s\"\np := q.a.b + 1"], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\nq[1].b := \"s\"\np := q[1].b + 1"], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\nq[x].b := \"s\" if { x := \"a\" }\np := q.a.b + 1"], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\nq[[1]].b := \"s\"\np := q[[1]].b + 1"], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\nq.a if { true }\np := q.a + 1"], "x := 1", ["plus: invalid argument(s)"], true],
  [["package test\nq[count(1)].b := 1"], "x := 1", ["count: invalid argument(s)"], true],
  [["package test\nq[1 == \"a\"].b := 1"], "x := 1", [], true],
  [["package test\nq.a := 1 == \"a\""], "x := 1", [], true],
];
const errorsOf = (modules, query, strict) => {
  try {
    rego({ modules, query, strict });
    return [];
  } catch (err) {
    return err.errors.map((e) => e.message);
  }
};
test('kill: oracle-verified e2e type-check cases, normal and strict', () => {
  for (const [modules, query, expected, strictSame] of CASES) {
    assert.deepEqual(errorsOf(modules, query, false), expected, query);
    if (strictSame) assert.deepEqual(errorsOf(modules, query, true), expected, `strict ${query}`);
  }
});
test('kill: checker helpers and modules-review gate', () => {
  assert.equal(writtenKey('q'), 's"q"');
  assert.equal(writtenKey(N(2).value), 'n:2');
  assert.equal(ruleArity(null), 0);
  assert.equal(ruleArity({ rules: [{ args: [1, 2] }], default: null }), 2);
  assert.equal(ruleArity({ rules: [], default: { args: [1] } }), 1);
  assert.equal(ruleArity({ rules: [{}], default: null }), 0);
  const ref = (...path) => ({ kind: 'Ref', head: V('data'), path, text: 'data.x' });
  assert.equal(functionName(ref(S('test'), S('f'))), 'data.test.f');
  assert.equal(functionName(ref(S('if'))), 'data["if"]');
  assert.equal(functionName(ref(N(1))), 'data[1]');
  assert.equal(functionName(ref(V('k'))), 'data.x');
  assert.equal(functionName({ kind: 'Var', name: 'f', text: 'f' }), 'f');
  assert.equal(functionName({ kind: 'Call' }), '');
  const checker = new Checker({ tree: null, modules: [], query: [] }, new Map());
  checker.report('match error', { text: 'x' });
  assert.equal(checker.errors.length, 0);
  checker.collect = true;
  const site = { text: 'x' };
  checker.report('match error', site);
  checker.report('match error', site);
  checker.report('match error', { text: 'x' });
  assert.equal(checker.errors.length, 2);
  const env = new Map();
  checker.bindVar(env, 'x', unionOf([NUMBER, STRING]));
  checker.bindVar(env, 'x', STRING);
  assert.equal(typeKey(env.get('x')), 'string');
  const bad = { kind: 'Call', args: [] };
  checker.badTerms.add(bad);
  assert.equal(checker.hasBad({ kind: 'ArrayTerm', items: [bad] }), true);
  assert.equal(checker.hasBad({ kind: 'ObjectTerm', entries: [[S('a'), bad]] }), true);
  assert.equal(checker.hasBad({ kind: 'Ref', head: bad, path: [] }), true);
  assert.equal(checker.hasBad(null), false);
  assert.equal(checker.hasBad(S('a')), false);
  checkFunctions({ tree: null, modules: [], query: [] });
  checkTypes({ tree: undefined, modules: [], query: [] });
  const refusal = (message) => ({ errors: [{ code: 'rego_type_error', message }] });
  const empty = { tree: { children: new Map(), rules: null }, modules: [], query: [] };
  assert.equal(reviewModulesError('modules', refusal('conflicting rules data.test.p'), empty), false);
  assert.equal(reviewModulesError('modules', refusal('multiple default rules data.test.p'), empty), false);
  assert.equal(reviewModulesError('modules', { errors: [{ code: 'rego_compile_error', message: 'x' }] }, empty), false);
  assert.equal(reviewModulesError('modules', {}, empty), false);
  assert.equal(reviewModulesError('modules', refusal('match error'), empty), true);
  const badAssign = {
    tree: { children: new Map(), rules: null },
    modules: [{ package: { path: [] }, rules: [{ kind: 'complete', body: [
      { kind: 'Expr', term: { kind: 'Call', target: { name: 'assign' }, args: [S('a'), N(1)] } },
    ] }] }],
    query: [],
  };
  assert.equal(reviewModulesError('modules', refusal('match error'), badAssign), false);
});
