// L017-else: `else` chains on complete rules and functions (DESIGN.md "Rules and documents"). The `else` evaluator
// answers for a rule that has a chain: the values of the first rule of the chain whose body holds, the rule itself
// first, then each `else` in order; a later rule runs only when every one before it gave nothing. For a function,
// each rule's arguments are matched against the argument values first.
//
// The complete leaf this one lands over computes a rule set when the context's cache is asked for it, reads the
// first `else` of a rule alone and asks no one for the rest. So this leaf stands in front of that question
// (core/settle-ahead.js): a complete rule set with a chain has its value put into the cache first: the one value
// its rules and their chains agree on, or OPA's conflict error.
//
// OPA's conflict error names, for each value, the rule that gave it: for a value of a chain, the `else` it came
// from, at the line of its `else` keyword. The parser this leaf lands over gives a rule its line and every rule and
// `else` its text; so the line of an `else` is read off the module's tokens: an `else` is the first token after the
// text of the rule or `else` before it. The function leaf lists a conflict by its definitions' own lines, so a
// conflict of a function with a chain is listed again here, as the complete rule's is.

import { Env } from '../core/env.js';
import { CODES } from '../core/errors.js';
import { intercept } from '../core/eval.js';
import { defineRule } from '../core/registry.js';
import { nodeAt } from '../core/rule-tree.js';
import {
  argumentValues, chainValues, conflictError, matchAll, refText, ruleValues, singleValue,
} from '../core/rule-values.js';
import { settleAhead } from '../core/settle-ahead.js';
import { refPathText } from '../core/text.js';
import { tokenize } from '../lexer/lexer.js';

// The envs the body of the rule `link` of a chain starts from: for a function, its arguments matched first.
function startsOf(link, ctx, args) {
  return args === null || args === undefined ? [Env.of(ctx)] : matchAll(link.args ?? [], args, 0, Env.of(ctx));
}

/** The [value, rule] pairs of the chain of `rule`: the values of its first rule that gives any, with that rule. */
function* entries(rule, env, args) {
  for (let link = rule; link !== null && link !== undefined; link = link.else) {
    const found = [...ruleValues(link, startsOf(link, env.ctx, args))];
    if (found.length > 0) {
      yield* found;
      return;
    }
  }
}

/** The values of the chain of `rule` under `env`'s context; `args` is a function's argument values, else null. */
function* values(rule, env, args) {
  for (const [value] of entries(rule, env, args)) yield value;
}

defineRule('else', { values, entries });

const hasChain = (set) => set.rules.some((rule) => rule.else !== null && rule.else !== undefined);

// The line of the `else` keyword of each `else` in the chain of `rule`, a Map from the `else` to its line. The
// module's text starts at its `package`, so its tokens' lines are off the source's by a constant, which the
// module's first rule tells: it starts at the first token its text starts at.
function chainLines(rule, program) {
  const lines = new Map();
  const module = program.modules[rule.module];
  const { text } = module;
  const { tokens } = tokenize(text);
  const startOf = (from, line) => tokens.find((token) => (line === undefined || token.line === line) && text.startsWith(from.text, token.start));
  const [first] = module.rules;
  const anchor = startOf(first);
  const start = anchor === undefined ? undefined : startOf(rule, rule.line - first.line + anchor.line);
  if (start === undefined) return lines;
  let end = start.start + rule.text.length;
  for (let link = rule.else; link !== null && link !== undefined; link = link.else) {
    const keyword = tokens.find((token) => token.start >= end);
    if (keyword === undefined) break;
    lines.set(link, keyword.line - anchor.line + first.line);
    end = keyword.start + link.text.length;
  }
  return lines;
}

// The [value, rule] pairs `pairs` of the definition `rule`, each rule of its chain with its line.
function* placed(pairs, rule, program) {
  let lines = null;
  for (const [value, from] of pairs) {
    if (from === rule) yield [value, from];
    else {
      lines ??= chainLines(rule, program);
      yield [value, { module: from.module, text: from.text, line: lines.get(from) ?? rule.line }];
    }
  }
}

// Whether `error` is the conflict error of `message`, with its values listed.
const conflictOf = (error, message) => error?.code === CODES.evalConflict && error.message.startsWith(`${message}:\n`);

const completeMessage = (set) => `rule ${refText(set.path)} produced conflicting values`;

settleAhead((set) => set?.kind === 'complete' && hasChain(set), (set, ctx) => {
  const valuesOf = (rule, once) => (rule.else ? chainValues(rule, Env.of(ctx), null) : ruleValues(rule, [Env.of(ctx)], once));
  const message = completeMessage(set);
  try {
    return singleValue(set, ctx, message, valuesOf);
  } catch (error) {
    if (!conflictOf(error, message)) throw error;
    throw conflictError(set, ctx, message, (rule) => placed(valuesOf(rule, false), rule, ctx.program));
  }
});

// The conflict error `error` of the function `set`, called as `call` under `env`, listed again with the lines of
// its chains: the arguments are evaluated again, and the first argument values the definitions disagree on tell.
function placedConflict(error, message, call, set, env) {
  const { ctx } = env;
  const arity = set.rules[0].args?.length ?? 0;
  for (const [args] of argumentValues(call.args.slice(0, arity), env)) {
    const valuesOf = (rule) => placed(rule.else ? chainValues(rule, Env.of(ctx), args) : ruleValues(rule, startsOf(rule, ctx, args)), rule, ctx.program);
    const listed = conflictError(set, ctx, message, valuesOf);
    if (conflictOf(listed, message)) return listed;
  }
  return error;
}

// The [value, env] pairs `pairs` of a call of the function `set`, its conflict error listed by its chains' lines.
function* placedCall(pairs, call, set, env) {
  const message = `function ${refPathText(set.path)} produced conflicting values for the same inputs`;
  try {
    yield* pairs;
  } catch (error) {
    throw conflictOf(error, message) ? placedConflict(error, message, call, set, env) : error;
  }
}

intercept('node', 'Call', (call, env, next) => {
  const set = call.target?.kind === 'function' ? nodeAt(env.ctx.program.tree, call.target.path)?.rules : null;
  return set !== null && set !== undefined && set.rules.length > 0 && hasChain(set) ? placedCall(next(), call, set, env) : next();
});
