// L037-logic-ops: `and` and `or` under `import rego.v2` or `future.keywords.and`/`.or`, grouping, `not (…)`. Its row
// is in DESIGN.md "Leaves".
//
// An operand is a body: an implicit one is the single literal written, an explicit one the literals in braces, and a
// grouped one the literal in parentheses. `and` binds tighter than `or`. An operand holds when its body holds under
// some environment, and the whole literal then yields the environment around it, unchanged and once: nothing an
// operand bound is visible in the other operand or after it, and an operand that would hold many ways still
// contributes one success. `or` does not read its right operand when its left holds, and `and` does not read its
// right when its left does not, so an error there is never raised. A value operand holds as any expression does:
// every value but `false`, undefined not at all.
//
// The parser core hands this leaf the literal before an `and`/`or` (the `logic` syntax table) and records the enabled
// words on the module. Grouping and explicit bodies stand at the start of a literal, so they are registered under
// the `(` and `{` literal keys, which no landed leaf owns; a parenthesised term and a set or object term keep their
// plain reading when no logic construct stands inside. `not { … }` and `not (…)` stand where the negation leaf's
// parse function would read a term, so the parser's literal and body entry points are wrapped below to dispatch
// those two forms here first, in a module that enables them (`import rego.v2`, `import future.keywords.not`, or
// `import future.keywords`, which also enables both words); every other literal goes to the entry point as it was.
// A `with` after an implicit operand is OPA's parse error; a `with` after the last operand belongs to the whole
// `and`/`or` literal, and no further word may follow it. `some` and `every` are no operand: they belong in braces.
//
// The core evaluator reads an `And` as the two bodies in sequence and an `Or` as its left body alone, so this leaf's
// evaluator stands in front of it (core/eval.js intercept), as it does for a negated `And`/`Or`. The compile stages
// already walk both operand bodies; what they do not know is that an operand's bindings do not escape it, so a last
// pass (afterStages) refuses a variable that is only bound inside an operand and read outside it, or read inside an
// operand before anything there binds it, with OPA's unsafe-variable error. A rule named by an enabled word is
// OPA's parse error there too.

import { CODES } from '../core/errors.js';
import { evalBody, intercept } from '../core/eval.js';
import { defineNode } from '../core/registry.js';
import './logic-ops/dispatch.js';
import './logic-ops/rename.js';

// ---- evaluation ----

/** Whether `body` holds under some environment, reading no further than the first one. */
function holds(body, env) {
  const it = evalBody(body, env)[Symbol.iterator]();
  try {
    return !it.next().done;
  } catch (err) {
    // A builtin's failure inside an operand leaves the operand undefined, as it leaves a call undefined;
    // strict, it stops the query. The other operand is still read.
    const builtin = err?.code === CODES.evalType || err?.code === CODES.evalBuiltin;
    if (!builtin || env.ctx.strict) throw err;
    env.ctx.builtinErrors.push(err);
    return false;
  } finally {
    it.return?.();
  }
}

/** The environments under which an `And`/`Or` literal holds: `env` itself, once, when the operands say so. */
function* evalLogic(node, env) {
  const left = holds(node.left, env);
  const ok = node.kind === 'And' ? left && holds(node.right, env) : left || holds(node.right, env);
  if (ok !== node.negated) yield env;
}

defineNode('And', evalLogic);
defineNode('Or', evalLogic);
intercept('literal', 'And', (node, env) => evalLogic(node, env));
intercept('literal', 'Or', (node, env) => evalLogic(node, env));
// A negated group or body is an `And`/`Or` with `negated` set; a plain negated expression is the negation leaf's.
intercept('literal', 'Not', (node, env, next) => (
  node.kind === 'And' || node.kind === 'Or' ? evalLogic(node, env) : next()
));

