// L029-with-docs: document replacements for the duration of one literal.

import { mapChildren } from '../core/ast.js';
import { catalogueEntry } from '../core/catalogue.js';
import { CODES, RegoError, regoError } from '../core/errors.js';
import { evalLiteral, evaluate, intercept } from '../core/eval.js';
import { landedNode } from '../core/landed.js';
import { defineNode } from '../core/registry.js';
import { iteratingReplacements, targetOf } from './with-docs/compile.js';
import { addDataReplacement, replacePath, withDataRef } from './with-docs/data.js';

function* evaluateTerm(term, env) {
  try {
    yield* evaluate(term, env);
  } catch (error) {
    if (env.ctx.strict || !(error instanceof RegoError)
      || (error.code !== CODES.evalType && error.code !== CODES.evalBuiltin)) throw error;
    env.ctx.builtinErrors.push(error);
  }
}

function* termValues(term, env) {
  const builtin = term.kind === 'Call' && term.target?.kind === 'builtin' ? catalogueEntry(term.target.name) : undefined;
  if (env.ctx.strict || builtin === undefined || builtin.arity !== term.args.length) {
    yield* evaluateTerm(term, env);
    return;
  }
  // A failed builtin invocation drops this argument tuple, while other tuples can still answer.
  for (const [values, bound] of termTuples(term.args, env)) {
    const args = values.map((value, index) => ({ kind: 'Scalar', value, text: term.args[index].text }));
    yield* evaluateTerm({ ...term, args }, bound);
  }
}

function* termTuples(terms, env, index = 0, values = []) {
  if (index === terms.length) {
    yield [values, env];
    return;
  }
  for (const [value, bound] of termValues(terms[index], env)) {
    yield* termTuples(terms, bound, index + 1, [...values, value]);
  }
}

function replaceDocuments(ctx, mods, values) {
  let { input, overrides } = ctx;
  for (const [index, { kind, path }] of mods.entries()) {
    if (path.some((key) => typeof key !== 'string')) throw regoError(CODES.evalConflict, 'bad document path');
    const value = values[index];
    if (kind === 'input') input = replacePath(input, path, value);
    else overrides = { ...overrides, withData: addDataReplacement(overrides?.withData, path, value) };
  }
  return ctx.derive({ input, overrides });
}

function eagerTerms(term) {
  const terms = [];
  const collect = (node, eager) => {
    if (eager && (node.kind === 'Ref' || node.kind === 'Call' || node.kind.endsWith('Compr'))) {
      terms.push(node);
    } else if (node.kind === 'Call') {
      for (const arg of node.args) collect(arg, node.target?.name !== 'eq');
    } else if (node.kind === 'Ref') {
      collect(node.head, true);
      for (const part of node.path) collect(part, true);
    } else if (!node.kind.endsWith('Compr')) {
      mapChildren(node, (child) => collect(child, true));
    }
    return node;
  };
  collect(term, false);
  return terms;
}

// A standalone negated call evaluates lifted arguments under the replacements before testing the call.
// Use this only for a modified literal when the seed has no negation leaf.
function* negateWithinWith(literal, env) {
  const lifted = literal.kind === 'Expr' ? eagerTerms(literal.term) : [];
  for (const [values, bound] of termTuples(lifted, env)) {
    const known = new Map(lifted.map((term, index) => [term, values[index]]));
    const plug = (node) => (known.has(node)
      ? { kind: 'Scalar', value: known.get(node), text: node.text }
      : mapChildren(node, plug));
    const positive = plug({ ...literal, negated: false });
    const answers = evalLiteral(positive, bound)[Symbol.iterator]();
    if (answers.next().done) yield env;
    else answers.return?.();
  }
}

function* evalDocuments(literal, env, mods) {
  const inner = { ...literal, with: [] };
  const run = inner.negated && landedNode('Not') === undefined ? negateWithinWith : evalLiteral;
  const rejectFalse = iteratingReplacements.has(literal.with);
  // All replacement terms see the caller's context, including any outer with replacements.
  for (const [values, bound] of termTuples(literal.with.map(({ value }) => value), env)) {
    const ctx = replaceDocuments(env.ctx, mods, values);
    for (const result of run(inner, bound.withContext(ctx))) {
      if (!rejectFalse || result.lookup('$capture') !== false) yield result.withContext(env.ctx);
    }
  }
}

function evalWith(literal, env, next = () => []) {
  const mods = literal.with.map(({ target }) => targetOf(target, env.ctx.program.tree));
  // Until L030 handles such a literal, keep the evaluator's existing path for it.
  if (mods.some(({ kind }) => kind === 'function')) return next();
  return evalDocuments(literal, env, mods);
}

defineNode('With', evalWith);
intercept('literal', 'With', evalWith);
intercept('node', 'Ref', withDataRef);
