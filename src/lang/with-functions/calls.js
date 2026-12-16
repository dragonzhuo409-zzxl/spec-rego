import { CODES, regoError } from '../../core/errors.js';
import { match } from '../../core/eval.js';
import { holds } from '../../core/value.js';
import { arityOf, constant, nameOf } from './targets.js';
import { argumentValues, evaluateValue, replacementValues } from './values.js';

const MOCKS = Symbol('with-function');

/** Add a replacement without mutating the caller's overrides or any document replacements. */
export function addFunctionOverride(target, replacement, ctx) {
  const functions = new Map(ctx.overrides?.[MOCKS]);
  functions.set(nameOf(target), replacement);
  return { ...ctx.overrides, [MOCKS]: functions };
}

function replacementOf(call, ctx) {
  const mocks = ctx.overrides?.[MOCKS];
  if (!mocks || !call.target || call.target.name === 'assign') return undefined;
  return mocks.get(nameOf(call.target));
}

function* invokeReplacement(replacement, call, args, env, testOnly) {
  if (replacement.kind === 'value') {
    yield [replacement.value, env];
    return;
  }
  if (replacement.kind === 'virtual') {
    if (testOnly) yield [true, env];
    else yield* evaluateValue(replacement.term, env);
    return;
  }
  const { target } = replacement;
  if (target.kind === 'builtin' && (target.name === 'eq' || target.name === 'assign')) {
    throw regoError(CODES.evalInternal, `unsupported built-in: ${target.name}`);
  }
  // A function replacement runs with all surrounding function mocks suspended. Its own withs can add new mocks.
  const ctx = env.ctx.derive({ overrides: { ...env.ctx.overrides, [MOCKS]: undefined } });
  const term = replacement.term;
  const fn = term.kind === 'Ref' ? term : { kind: 'Ref', head: term, path: [], text: term.text };
  const redirected = { ...call, fn, target, args: args.map(constant), infix: null };
  for (const [value] of evaluateValue(redirected, env.withContext(ctx))) yield [value, env];
}

function* evalMockedCall(call, replacement, env, testOnly = false) {
  const arity = arityOf(call.target, env.ctx.program.tree);
  if (call.args.length !== arity && call.args.length !== arity + 1) return;
  const output = call.args[arity];
  const inputs = call.args.slice(0, arity);
  for (const [args, bound] of argumentValues(inputs, env, replacementValues)) {
    for (const [value, result] of invokeReplacement(replacement, call, args, bound, testOnly && !output)) {
      if (output === undefined) yield [value, result];
      else for (const unified of match(output, value, result)) yield [true, unified];
    }
  }
}

export function interceptCall(call, env, next) {
  const replacement = replacementOf(call, env.ctx);
  return replacement === undefined ? next() : evalMockedCall(call, replacement, env);
}

function* holding(results) {
  for (const [value, env] of results) if (holds(value)) yield env;
}

/** Some builtin statements are dispatched directly by Expr without visiting the Call evaluator. */
export function interceptExpr(literal, env, next) {
  const { term } = literal;
  const replacement = term.kind === 'Call' ? replacementOf(term, env.ctx) : undefined;
  return replacement === undefined ? next() : holding(evalMockedCall(term, replacement, env, true));
}
