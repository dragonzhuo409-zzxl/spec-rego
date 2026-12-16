// Whole-program safety orchestration for L031-safety: OPA's CheckSafetyRuleHeads,
// CheckSafetyRuleBodies, and QueryCompiler.CheckSafety.

import { walk } from '../../core/ast-walk.js';
import { CODES, compileErrors } from '../../core/errors.js';
import { compareStrings } from '../../core/value.js';
import { checkBodySafety, makeHoistEq } from './body.js';
import { checkFallbackRecursion, validateWithTargets } from './prechecks.js';
import { unitClosures } from './unit.js';
import {
  argSeedVars, bodyMentionedVars, collectOrderedVars, collectShallowVars, displayName,
  isDynamicTerm, orderedModules, ruleHeadParts,
} from './vars.js';

let ruleHoistId = 0;

function freshRuleVar() {
  const name = `__local_r${ruleHoistId}__`;
  ruleHoistId += 1;
  return { kind: 'Var', name, text: name };
}

function dedupeErrors(errs) {
  const sorted = [...errs].sort(
    (a, b) => a.order - b.order || a.subOrder - b.subOrder || compareStrings(a.msg, b.msg),
  );
  const seen = new Set();
  const out = [];
  for (const e of sorted) {
    if (seen.has(e.name)) continue;
    seen.add(e.name);
    out.push({ code: CODES.unsafeVar, message: e.msg });
  }
  return out;
}

// OPA CheckSafetyRuleHeads: runs across ALL modules before CheckSafetyRuleBodies.
export function checkRuleHeads(ordered, tree) {
  const errors = [];
  for (const { mod } of ordered) {
    for (const first of mod.rules) {
      if (first.default) continue;
      for (let rule = first, isElse = false; rule; rule = rule.else, isElse = true) {
        checkOneRuleHead(rule, isElse, tree, errors);
      }
    }
  }
  if (errors.length > 0) throw compileErrors(errors);
}

function checkOneRuleHead(rule, isElse, tree, errors) {
  const mentioned = new Set();
  argSeedVars(rule.args, mentioned);
  for (const arg of rule.args ?? []) collectShallowVars(arg, mentioned);
  bodyMentionedVars(rule.body, tree, mentioned);
  const parts = ruleHeadParts(rule, isElse);
  for (const p of parts) {
    if (isDynamicTerm(p.term)) collectShallowVars(p.term, mentioned);
  }
  const seen = new Set();
  for (const p of parts) {
    if (isDynamicTerm(p.term)) continue;
    const vars = [];
    collectOrderedVars(p.term, vars);
    for (const v of vars) {
      if (!mentioned.has(v) && !seen.has(v)) {
        seen.add(v);
        errors.push({ code: CODES.unsafeVar, message: `var ${displayName(v)} is unsafe` });
      }
    }
  }
}

// OPA reports `var input is unsafe | var x is unsafe` for a Ref inside function args (`f(input[x])`).
function argRefErrors(args) {
  const vars = [];
  const scan = (node) => {
    if (!node || typeof node !== 'object') return;
    if (node.kind === 'Ref') {
      walk([node], (n) => {
        if (n.kind === 'Var') vars.push(n.name);
      });
      return;
    }
    if (node.kind === 'ArrayTerm' || node.kind === 'SetTerm') {
      for (const it of node.items) scan(it);
    } else if (node.kind === 'ObjectTerm') {
      for (const [k, v] of node.entries) {
        scan(k);
        scan(v);
      }
    }
  };
  for (const a of args ?? []) scan(a);
  return [...new Set(vars)]
    .sort(compareStrings)
    .map((v) => ({ code: CODES.unsafeVar, message: `var ${displayName(v)} is unsafe` }));
}

function assignHeadPart(rule, part, v) {
  if (part.role === 'value') {
    rule.value = v;
  } else if (part.role === 'key') {
    rule.key = v;
  } else if (part.role === 'seg') {
    rule.ref.path[part.index] = v;
    if (rule.kind === 'object' && part.index === rule.ref.path.length - 1) rule.key = v;
  }
}

function headNeedsHoist(rule, parts, initialSafe, tree) {
  const bodyOnly = checkBodySafety(rule.body, initialSafe, tree, { commit: false });
  if (!bodyOnly.ok) return true;
  let safeSoFar = new Set(bodyOnly.safe);
  for (const part of parts) {
    if (!isDynamicTerm(part.term)) {
      const vars = new Set();
      collectShallowVars(part.term, vars);
      for (const v of vars) if (!safeSoFar.has(v)) return true;
    } else {
      const step = checkBodySafety([], safeSoFar, tree, { commit: false, extraHeadTerms: [part.term] });
      if (!step.ok) return true;
      safeSoFar = step.safe;
    }
  }
  return false;
}

function commitRuleSafe(rule, parts, dynParts, initialSafe, tree) {
  if (dynParts.length > 0 && headNeedsHoist(rule, parts, initialSafe, tree)) {
    for (const part of dynParts) {
      const v = freshRuleVar();
      rule.body.push(makeHoistEq(v, part.term));
      assignHeadPart(rule, part, v);
    }
    checkBodySafety(rule.body, initialSafe, tree, { commit: true });
    return;
  }
  const res = checkBodySafety(rule.body, initialSafe, tree, { commit: true });
  for (const part of dynParts) {
    // Reorder any comprehension nested directly inside a kept dynamic head term.
    const closures = unitClosures({ kind: 'Expr', term: part.term, negated: false });
    if (closures.length > 0) {
      checkBodySafety([], res.safe, tree, { commit: true, extraHeadTerms: [part.term] });
    }
  }
}

// OPA CheckSafetyRuleBodies: runs across ALL modules after CheckSafetyRuleHeads.
export function checkRuleBodies(ordered, tree) {
  const errors = [];
  for (const { mod } of ordered) {
    for (const first of mod.rules) {
      if (first.default) continue;
      for (let rule = first, isElse = false; rule; rule = rule.else, isElse = true) {
        const argErrs = isElse ? [] : argRefErrors(rule.args);
        if (argErrs.length > 0) {
          errors.push(...argErrs);
          continue;
        }
        const initialSafe = new Set();
        argSeedVars(rule.args, initialSafe);
        const parts = ruleHeadParts(rule, isElse);
        const dynParts = parts.filter((p) => isDynamicTerm(p.term));
        const extraHeadTerms = dynParts.map((p) => p.term);
        const res = checkBodySafety(rule.body, initialSafe, tree, { commit: false, extraHeadTerms });
        if (!res.ok) {
          errors.push(...dedupeErrors(res.errors));
        } else {
          commitRuleSafe(rule, parts, dynParts, initialSafe, tree);
        }
      }
    }
  }
  if (errors.length > 0) throw compileErrors(errors);
}

/** Checks and reorders `query` in place; returns array of `{code, message}` errors (empty if safe). */
export function checkQuerySafety(query, tree) {
  const res = checkBodySafety(query, new Set(), tree, { commit: true, allowSplit: false });
  return res.ok ? [] : dedupeErrors(res.errors);
}

export { checkFallbackRecursion, orderedModules, validateWithTargets };
