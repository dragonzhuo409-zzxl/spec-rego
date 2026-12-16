import { catalogueEntry } from '../../core/catalogue.js';
import { CODES, RegoError } from '../../core/errors.js';
import { evaluate } from '../../core/eval.js';
import { constant } from './targets.js';

/** A builtin error drops only the current alternative in non-strict evaluation. */
export function* evaluateValue(term, env) {
  try {
    yield* evaluate(term, env);
  } catch (error) {
    const failedBuiltin = error instanceof RegoError && [CODES.evalBuiltin, CODES.evalType].includes(error.code);
    if (env.ctx.strict || !failedBuiltin) throw error;
    env.ctx.builtinErrors.push(error);
  }
}

export function* replacementValues(term, env) {
  const name = term.kind === 'Call' && term.target?.kind === 'builtin' ? term.target.name : undefined;
  if (env.ctx.strict || name === undefined || catalogueEntry(name)?.arity !== term.args.length) {
    yield* evaluateValue(term, env);
    return;
  }
  // Some builtin evaluators throw from their iterator, so evaluate one input tuple at a time.
  for (const [parts, bound] of argumentValues(term.args, env, replacementValues)) {
    yield* evaluateValue({ ...term, args: parts.map(constant) }, bound);
  }
}

export function* argumentValues(terms, env, read = evaluate, index = 0, parts = []) {
  if (index === terms.length) yield [parts, env];
  else for (const [value, bound] of read(terms[index], env)) {
    yield* argumentValues(terms, bound, read, index + 1, [...parts, value]);
  }
}
