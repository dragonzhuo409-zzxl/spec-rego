// Rule sets settled ahead of the evaluation core (DESIGN.md "Rules and documents"). The core a rule leaf lands over
// keeps a rule set's value in the context's cache (`ctx.cache`) and asks the cache whether it holds one before it
// works one out; the cache may work one out itself when asked. A leaf that owns a rule form stands in front of that
// question: the moment the cache is asked about a rule set the leaf wants, the leaf's value is put there. So rule
// sets are settled one by one, in the order the core reads them, and the first of several errors is the core's.

import { intercept } from './eval.js';

// What every leaf standing in front of the cache does to one rule set before the cache answers for it.
const settlers = [];
const guarded = new WeakSet();

// Puts the settlers in front of the cache of `ctx`, once.
function guard(ctx) {
  const { cache } = ctx;
  if (guarded.has(cache)) return;
  guarded.add(cache);
  const has = cache.has.bind(cache);
  cache.has = (set) => {
    for (const settle of settlers) settle(set, ctx);
    return has(set);
  };
}

/**
 * settledValue(set, ctx, otherwise): the value of the rule set `set` as a leaf reads it without a ref (a ref to it
 * would come back to the reader): what the cache holds, the leaves in front of it asked first, and `otherwise()`
 * for a set the cache has no value of. The cache is asked, never the evaluator behind it, which may hand a set it
 * is asked for twice during one run back to the run for ever.
 */
export function settledValue(set, ctx, otherwise) {
  guard(ctx);
  return ctx.cache.has(set) ? ctx.cache.get(set) : otherwise();
}

/**
 * settleAhead(wants, compute): from now on, when the cache of a context is asked about a rule set that `wants(set)`
 * holds for, the value `compute(set, ctx)` is put there first, once per context. A set asked about again while its
 * own value is worked out is left to the core.
 */
export function settleAhead(wants, compute) {
  const settled = new WeakMap();
  if (settlers.length === 0) {
    intercept('node', 'Ref', (ref, env, next) => {
      guard(env.ctx);
      return next();
    });
  }
  settlers.push((set, ctx) => {
    const done = settled.get(ctx) ?? new Set();
    if (done.has(set) || !wants(set)) return;
    settled.set(ctx, done.add(set));
    try {
      ctx.cache.set(set, compute(set, ctx));
    } catch (error) {
      done.delete(set);
      throw error;
    }
  });
}
