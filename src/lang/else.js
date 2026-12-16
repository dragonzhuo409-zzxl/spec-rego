// L017-else: `else` chains on complete rules and functions (DESIGN.md "Rules and documents").
//
// A definition with an `else` chain is a row of branches: the rule itself, then each `else` in
// source order. The first branch that gives a value is the definition's answer, every value it
// gives (several are the owning rule set's conflict, as with any definition); a branch that gives
// none -- its body does not hold, or its head term is undefined under every body environment --
// hands over to the next branch, and a chain no branch of which gives a value is undefined.
// A builtin's failure inside a branch is that branch giving nothing, its error set aside, unless
// strict, when it stops the query as itself; every other error (a nested conflict, a merge
// error, a demand for another rule) passes straight through.
//
// The registry entry is `values(rule, env, args)`: the values of `rule`'s chain past `rule`
// itself, called by a caller that has already found `rule` giving none (core/definitions.js, for
// functions). `entries` is the same with the branch that gave each value beside it, for a caller
// that names a value's place (core/rule-values.js). A fourth argument, `accepts`, is a caller's
// test a value must pass to count as given at all: a branch whose values are all refused hands
// over to the next, exactly as a refused head value hands over to the chain.
//
// Complete rules are the complete leaf's, and it reads one `else` branch, only when the rule's
// own body does not hold. So a complete rule with a chain is folded, once the compile stages have
// judged the program as written, into a rule with no body whose head term is a call this leaf
// answers: that call gives the whole chain's values, head branch included, in order, and the
// complete leaf keeps the caching, the demands on other rules, the default behind an undefined
// chain and the conflict error across definitions. A function with a chain is likewise taken
// over at its call, so that a head branch giving nothing for any reason (a builtin's failure
// included) reaches its chain; the agreement of its definitions, its default and the conflict
// error naming each value's branch are core/rule-values.js's singleValue, fed the chain's
// [value, branch] pairs. A function reached any other way still gets its chain through `values`.

import { afterStages } from '../core/compile.js';
import { anyValue, headValues } from '../core/definitions.js';
import { Env } from '../core/env.js';
import { CODES, RegoError, regoError } from '../core/errors.js';
import { intercept, match } from '../core/eval.js';
import { defineRule } from '../core/registry.js';
import { argumentValues, matchAll, singleValue } from '../core/rule-values.js';
import { nodeAt } from '../core/rule-tree.js';
import { refPathText } from '../core/text.js';

const isBuiltinError = (err) => err instanceof RegoError
  && (err.code === CODES.evalType || err.code === CODES.evalBuiltin);

// Records a builtin's error and answers whether the branch it ended is simply undefined:
// not strict. Strict, the error is the query's answer and is thrown on.
function setAside(ctx, err) {
  if (!isBuiltinError(err)) throw err;
  ctx.builtinErrors.push(err);
  if (ctx.strict) throw err;
}

// The items of `items` in order, a builtin's failure among them ending the run there, set
// aside above, as the branch it ended giving nothing more; every other error, and whatever
// the consumer does with an item, passes through untouched.
function* guarded(ctx, items) {
  const it = items[Symbol.iterator]();
  for (;;) {
    let step;
    try {
      step = it.next();
    } catch (err) {
      setAside(ctx, err);
      return;
    }
    if (step.done) return;
    yield step.value;
  }
}

// The environments a branch starts from. A function's branch shares the rule's arguments, so a
// caller that matched them already hands that environment in; a caller that hands the argument
// values in beside a fresh environment gets the patterns matched here.
function startsOf(branch, env, args) {
  const patterns = branch.args ?? [];
  if (args === null || patterns.length === 0 || env.names().length > 0) return [env];
  try {
    return [...matchAll(patterns, args, 0, env)];
  } catch (err) {
    setAside(env.ctx, err);
    return [];
  }
}

// The [value, branch] pairs one branch gives from one start, and whether it gave an accepted
// one. Lazily: a consumer that stops early leaves the rest of the branch, and the chain, unread.
function* branchFrom(branch, start, accepts) {
  let given = false;
  for (const value of guarded(start.ctx, headValues(branch, start))) {
    if (!accepts(value)) continue;
    given = true;
    yield [value, branch];
  }
  return given;
}

function* branchEntries(branch, env, args, accepts) {
  let given = false;
  for (const start of startsOf(branch, env, args)) {
    if (yield* branchFrom(branch, start, accepts)) given = true;
  }
  return given;
}

/** The [value, branch] pairs of `rule`'s `else` chain under `env`, first answering branch only. */
export function* entries(rule, env, args = null, accepts = anyValue) {
  for (let branch = rule.else; branch !== null && branch !== undefined; branch = branch.else) {
    if (yield* branchEntries(branch, env, args, accepts)) return;
  }
}

/** The values of `rule`'s `else` chain under `env` (DESIGN.md "Rules and documents"). */
export function* values(rule, env, args = null, accepts = anyValue) {
  for (const [value] of entries(rule, env, args, accepts)) yield value;
}

// The values of a whole definition, its head branch first: `entries` of a rule whose chain is it.
const definitionEntries = (rule, env, args = null) => entries({ else: rule }, env, args);

// One definition of a function on the argument values `args`, as the [value, branch] pairs
// singleValue reads: its patterns matched, then its chain. A pattern that cannot be read for
// a builtin's failure leaves the definition undefined. With `once`, singleValue's early exit
// when every definition agrees on one ground value, the first pair alone is read.
function* functionEntries(rule, args, ctx, once) {
  for (const start of guarded(ctx, matchAll(rule.args ?? [], args, 0, Env.of(ctx)))) {
    for (const pair of definitionEntries(rule, start, args)) {
      yield pair;
      if (once) return;
    }
  }
}

// Calls under way in a context, so a function that calls itself through its chain without end
// is OPA's recursion error rather than the stack's, as the functions leaf counts its own.
const depths = new WeakMap();

// `run()` one call deeper in `ctx`, refusing past the depth the functions leaf allows.
function nested(ruleSet, ctx, run) {
  const depth = depths.get(ctx) ?? 0;
  if (depth >= 100) throw regoError(CODES.recursion, `function ${refPathText(ruleSet.path)} is recursive`);
  depths.set(ctx, depth + 1);
  try {
    return run();
  } finally {
    depths.set(ctx, depth);
  }
}

function functionValue(ruleSet, args, ctx) {
  const what = `function ${refPathText(ruleSet.path)} produced conflicting values for the same inputs`;
  const pairsOf = (rule, once) => functionEntries(rule, args, ctx, once);
  return nested(ruleSet, ctx, () => singleValue(ruleSet, ctx, what, pairsOf));
}

// The [value, env] pairs of a call of a function some definition of which has a chain: the
// arguments read left to right, the one agreed value, an output argument matched against it.
function* functionCall(call, ruleSet, env) {
  const arity = ruleSet.rules[0]?.args?.length ?? ruleSet.default?.args?.length ?? 0;
  const extra = call.args.length - arity;
  if (extra !== 0 && extra !== 1) return;
  const output = extra === 1 ? call.args[arity] : null;
  for (const [args, e] of argumentValues(call.args.slice(0, arity), env, 0, [])) {
    const value = functionValue(ruleSet, args, e.ctx);
    if (value === undefined) continue;
    yield* output === null ? [[value, e]] : [...match(output, value, e)].map((bound) => [true, bound]);
  }
}

// A folded complete rule's head term (below): the chain's values under a fresh environment, as
// a rule body starts, whatever environment the complete leaf read the term under.
function* foldedCall(call, env) {
  for (const [value] of entries(call.elseChain, Env.of(env.ctx))) yield [value, env];
}

intercept('node', 'Call', (call, env, next) => {
  if (call.elseChain !== undefined) return foldedCall(call, env);
  if (call.target?.kind !== 'function') return next();
  const ruleSet = nodeAt(env.ctx.program.tree, call.target.path)?.rules;
  return ruleSet?.rules.some((rule) => rule.else) ? functionCall(call, ruleSet, env) : next();
});

// The line an `else` branch starts at, which the parser leaves off it: its text, found in its
// module's text after the rule before it, counted from that rule's own line. A value a branch
// gives can then be named where it came from.
function locate(module, text, cursor) {
  if (typeof module.text !== 'string' || !text) return null;
  const at = module.text.indexOf(text, cursor);
  return at < 0 ? null : { at, line: module.text.slice(0, at).split('\n').length };
}

// Folds a complete rule with a chain into the call above, its branches kept aside whole. The
// rule keeps its ref, its place and its line, so the tree, the cache and a conflict across
// definitions read it as they read any complete rule.
function fold(rule) {
  const chain = { else: { ...rule } };
  rule.body = [];
  rule.value = {
    kind: 'Call',
    text: rule.text,
    fn: { kind: 'Ref', text: '', head: { kind: 'Var', name: '__else_chain__', text: '' }, path: [] },
    args: [],
    target: null,
    infix: null,
    elseChain: chain,
  };
  rule.assign = true;
  rule.else = null;
}

afterStages((program) => {
  for (const module of program.modules) {
    let cursor = 0;
    for (const rule of module.rules) {
      const head = locate(module, rule.text, cursor);
      if (head !== null) cursor = head.at + rule.text.length;
      const offset = head === null || !Number.isInteger(rule.line) ? 0 : rule.line - head.line;
      for (let branch = rule.else; branch !== null && branch !== undefined; branch = branch.else) {
        const at = locate(module, branch.text, cursor);
        if (at === null) continue;
        branch.line = at.line + offset;
        cursor = at.at + branch.text.length;
      }
      if (rule.kind === 'complete' && rule.else) fold(rule);
    }
  }
});

defineRule('else', { values, entries });
