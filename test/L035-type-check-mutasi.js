// L035-type-check mutation-regression tests (split from L035-type-check.js for the 300-line house cap).
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { rego } from '../src/index.js';
import { resetShadow } from '../src/compiler/type-check/patterns.js';
import { reviewModulesError } from '../src/compiler/type-check/program.js';
import { shadowBody } from '../src/compiler/type-check/refs.js';
import {
  BOOLEAN, NEVER, NUMBER, STRING, meet, setOfType,
} from '../src/compiler/type-check/types.js';

const run = (modules, query, extra = {}) => rego({ modules, query, ...extra });
const typeError = (modules, query, message) => assert.throws(
  () => run(modules, query),
  (err) => err.code === 'rego_type_error' && err.message === message,
  `${query} should be ${message}`,
);

test('mutasi-ulang: shadow reset, template parts in a shadow body, and meet', () => {
  // A comprehension-declared name resets to its captured outer type before each
  // pass; a name with no outer type is removed, not set to undefined.
  const working = new Map([['x', NUMBER], ['y', NUMBER], ['z', BOOLEAN]]);
  resetShadow(new Map([['x', STRING], ['y', undefined]]), working);
  assert.deepEqual([...working], [['x', STRING], ['z', BOOLEAN]]);
  // A template inside an every/and/or body is checked in full: its expression
  // parts are typed, its string parts are not terms. (OPA v1.23.0 reports
  // `count: invalid argument(s)` for the same template inside an every body;
  // hand-built here because template syntax is not this leaf's to parse.)
  const v = (name) => ({ kind: 'Var', name, text: name });
  const part = {
    kind: 'Call', text: 'count(1)',
    fn: { kind: 'Ref', text: 'count', head: v('count'), path: [] },
    args: [{ kind: 'Scalar', value: 1, text: '1' }],
  };
  const seen = [];
  shadowBody({ typeOf: (term) => seen.push(term) }, [{
    kind: 'Expr',
    term: {
      kind: 'Call', text: 't = "a"',
      fn: { kind: 'Ref', text: 'eq', head: v('eq'), path: [] },
      args: [{ kind: 'Template', parts: ['', part, ''] }, { kind: 'Scalar', value: 'a', text: '"a"' }],
    },
  }], new Map());
  assert.deepEqual(seen, [part]);
  // The meet of two array types meets elementwise; of two set types, their elements.
  assert.deepEqual(
    meet({ kind: 'array', static: [NUMBER], dynamic: null },
      { kind: 'array', static: [STRING], dynamic: null }),
    { kind: 'array', static: [NEVER], dynamic: null },
  );
  assert.deepEqual(meet(setOfType(NUMBER), setOfType(STRING)), setOfType(NEVER));
  // A rule ref path segment that is a variable or a scalar is judged by the
  // rule's result type, as a ground segment is.
  typeError(['package test\np[x] := "s" if { x := "a" }\nq := p.a + 1'], 'data.test.q',
    'plus: invalid argument(s)');
  assert.match(run(['package test\np[x] := 1 if { x := "a" }\nq := p.a + 1'], 'data.test.q'),
    /"value":2/);
});

test('mutasi-ulang: a variable segment over any, and the modules review gate', () => {
  // OPA v1.23.0: x is any, so x[k] iterates it and binds k; no type error.
  assert.match(run([], 'x := input.v; y := x[k]', { input: '{"v":{"a":1}}' }), /"k":"a"/);
  // The face-evidence review answers only the modules stage, and only with a
  // rule tree: another stage's refusal, or no tree, is not this leaf's to judge.
  const refusal = { errors: [{ code: 'rego_type_error', message: 'match error' }] };
  assert.equal(reviewModulesError('locals', refusal, { tree: {}, modules: [], query: [] }), false);
  assert.equal(reviewModulesError('modules', refusal, { tree: null, modules: [], query: [] }), false);
  assert.equal(reviewModulesError('modules', refusal, { modules: [], query: [] }), false);
});
