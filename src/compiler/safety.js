// L031-safety: Safety compile stage (DESIGN.md "Compile stages"): reorders every body so all
// variables are bound before use (OPA v1.23.0 reorderBodyForSafety) and reports unsafe variables
// (`rego_unsafe_var_error`) in OPA's exact CheckSafetyRuleHeads -> CheckSafetyRuleBodies ->
// QueryCompiler.CheckSafety stage order.

import { walk } from '../core/ast-walk.js';
import { onStageError } from '../core/compile.js';
import { CODES, compileErrors } from '../core/errors.js';
import { defineStage, stageOf } from '../core/registry.js';
import {
  checkFallbackRecursion, checkQuerySafety, checkRuleBodies, checkRuleHeads, orderedModules,
  validateWithTargets,
} from './safety/program.js';

const suppressed = new WeakSet();

function hasDataWith(modules) {
  let found = false;
  walk(modules.flatMap((m) => m.rules), (node) => {
    if (node.with?.some(({ target }) => target.head?.name === 'data')) found = true;
    return !found;
  });
  return found;
}

// Runs module safety checks only (heads, then bodies). Throws on the first failing stage.
function checkModulesSafety(program) {
  const ordered = orderedModules(program.modules);
  validateWithTargets(ordered, [], program.tree);
  checkRuleHeads(ordered, program.tree);
  checkRuleBodies(ordered, program.tree);
  return ordered;
}

/**
 * The `safety` compile stage: checks rule heads across all modules, checks and reorders rule
 * bodies across all modules, then checks and reorders the query body.
 */
export function checkSafety(program) {
  if (program.tree === null || program.tree === undefined) return;
  const ordered = checkModulesSafety(program);
  if (suppressed.has(program) && stageOf('recursion') === undefined) {
    checkFallbackRecursion(ordered, program.tree);
  }
  const queryErrors = checkQuerySafety(program.query, program.tree);
  if (queryErrors.length === 0) return;
  // OPA compiles all module stages (including recursion and types) before query safety.
  const recStage = stageOf('recursion');
  if (recStage !== undefined) recStage({ ...program, query: [] });
  const typesStage = stageOf('types');
  if (typesStage !== undefined && !hasDataWith(program.modules)) {
    typesStage({ ...program, query: [] });
  }
  validateWithTargets(ordered, program.query, program.tree);
  throw compileErrors(queryErrors);
}

defineStage('safety', checkSafety);

function modulePreStagesClean(program) {
  const modOnly = { modules: program.modules, query: [], tree: program.tree };
  for (const name of ['locals', 'declarations', 'conflicts', 'functions']) {
    const fn = stageOf(name);
    if (fn === undefined) continue;
    try {
      fn(modOnly);
    } catch {
      return false;
    }
  }
  return true;
}

// Supersede `modules`'s reduced single-pass safety check so `locals`, `conflicts`, `functions`,
// `safety`, `recursion`, and `types` run in exact OPA stage order. Also ensure module safety
// errors precede query-only `functions` errors (OPA finishes module compilation before query).
onStageError((stage, error, program) => {
  if (program.tree === null || program.tree === undefined) return false;
  if (stage === 'modules' && error?.code === CODES.unsafeVar) {
    suppressed.add(program);
    return true;
  }
  if ((stage === 'modules' || stage === 'functions') && error?.code === CODES.type
    && !/^(conflicting rules|multiple default rules) /.test(error.message)
    && program.modules.length > 0 && modulePreStagesClean(program)) {
    checkModulesSafety(program);
  }
  return false;
});
