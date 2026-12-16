// AST variable helpers for L031-safety: root/wildcard names, call arity, `with` target/value
// classification, pattern outputs, ref operand outputs, and static head variable extraction.

import { catalogueEntry } from '../../core/catalogue.js';
import { compareStrings, equal, isString } from '../../core/value.js';
import { treeNodeAt } from '../modules.js';

export const ROOT_DOCS = new Set(['data', 'input']);
export const CLOSURES = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr']);
export const SYNTH_PREFIX = '__s$';

export const isWildcard = (name) => name === '_' || name.startsWith('_$');
export const isSynth = (name) => name.startsWith(SYNTH_PREFIX);
export const displayName = (name) => (isWildcard(name) ? '_' : name);
export const unsafeBodyMessage = (name) => {
  const shown = displayName(name);
  if (shown === 'and' || shown === 'or') {
    return `var ${shown} is unsafe (hint: \`import future.keywords.${shown}\` to import a future keyword)`;
  }
  return `var ${shown} is unsafe`;
};
export const fileOf = (index) => `module-${index}.rego`;

export function orderedModules(modules) {
  return modules
    .map((mod, index) => ({ mod, index, file: fileOf(index) }))
    .sort((a, b) => compareStrings(a.file, b.file));
}

export function dottedName(term) {
  if (!term || typeof term !== 'object') return null;
  if (term.kind === 'Var') return term.name;
  if (term.kind !== 'Ref' || term.head.kind !== 'Var') return null;
  const parts = [term.head.name];
  for (const seg of term.path) {
    if (seg.kind !== 'Scalar' || !isString(seg.value)) return null;
    parts.push(seg.value);
  }
  return parts.join('.');
}

export function callArity(call, tree) {
  if (call.target?.kind === 'builtin') return catalogueEntry(call.target.name)?.arity;
  if (call.target?.kind === 'function' && tree !== null && tree !== undefined) {
    const rs = treeNodeAt(tree, call.target.path)?.rules;
    return rs?.rules[0]?.args?.length ?? rs?.default?.args?.length;
  }
  return undefined;
}

export function isBuiltinCall(term, name) {
  return term?.kind === 'Call' && term.target?.kind === 'builtin' && term.target.name === name;
}

export function isWithFnTarget(target, tree) {
  if (!target || target.kind !== 'Ref' || target.head.kind !== 'Var') return false;
  if (target.head.name === 'data' && target.path.every((s) => s.kind === 'Scalar')) {
    const node = tree ? treeNodeAt(tree, target.path.map((s) => s.value)) : undefined;
    if (node?.rules?.kind === 'function') return true;
  }
  const name = dottedName(target);
  return name !== null && catalogueEntry(name) !== undefined;
}

export function isBuiltinRefValue(term) {
  const name = dottedName(term);
  return name !== null && catalogueEntry(name) !== undefined;
}

export function termKeyEqual(a, b) {
  if (!a || !b || a.kind !== b.kind) return false;
  if (a.kind === 'Scalar') return equal(a.value, b.value);
  if (a.kind === 'Var') return a.name === b.name;
  return false;
}

export function isDynamicTerm(term) {
  if (!term || typeof term !== 'object') return false;
  const k = term.kind;
  if (k === 'Ref' || k === 'Call' || k === 'Template' || CLOSURES.has(k)) return true;
  if (k === 'ArrayTerm' || k === 'SetTerm') return term.items.some(isDynamicTerm);
  if (k === 'ObjectTerm') return term.entries.some(([key, val]) => isDynamicTerm(key) || isDynamicTerm(val));
  return false;
}

// Variables bound when matching `term` against a known-safe value (assignment/unification/output).
export function patternOutputs(term, out) {
  if (!term || typeof term !== 'object') return;
  if (term.kind === 'Var') {
    if (!ROOT_DOCS.has(term.name)) out.add(term.name);
  } else if (term.kind === 'ArrayTerm') {
    for (const item of term.items) patternOutputs(item, out);
  } else if (term.kind === 'ObjectTerm') {
    for (const [, val] of term.entries) patternOutputs(val, out);
  }
}

// Variables bound as arguments of a function rule: patterns (arrays, objects, sets, vars),
// never inside a Ref (OPA rejects `f(input[x])` as unsafe `input` and `x`).
export function argSeedVars(args, out) {
  for (const arg of args ?? []) collectArgPattern(arg, out);
}

function collectArgPattern(term, out) {
  if (!term || typeof term !== 'object') return;
  if (term.kind === 'Var') {
    if (!ROOT_DOCS.has(term.name)) out.add(term.name);
  } else if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') {
    for (const item of term.items) collectArgPattern(item, out);
  } else if (term.kind === 'ObjectTerm') {
    for (const [k, v] of term.entries) {
      collectArgPattern(k, out);
      collectArgPattern(v, out);
    }
  }
}

// Variables bound inside a Ref's operand segment `seg` when the enclosing ref head is safe.
export function refOperandOutputs(seg, out) {
  if (!seg || typeof seg !== 'object') return;
  const k = seg.kind;
  if (k === 'Var') {
    if (!ROOT_DOCS.has(seg.name)) out.add(seg.name);
  } else if (k === 'ArrayTerm' || k === 'SetTerm') {
    for (const item of seg.items) refOperandOutputs(item, out);
  } else if (k === 'ObjectTerm') {
    for (const [key, val] of seg.entries) {
      refOperandOutputs(key, out);
      refOperandOutputs(val, out);
    }
  } else if (k === 'Ref') {
    for (const inner of seg.path) refOperandOutputs(inner, out);
  }
}

// All non-root variable names directly occurring in `term` (not descending into closures or Call.fn).
export function collectShallowVars(term, out) {
  if (!term || typeof term !== 'object') return;
  const k = term.kind;
  if (k === 'Var') {
    if (!ROOT_DOCS.has(term.name)) out.add(term.name);
  } else if (k === 'Ref') {
    collectShallowVars(term.head, out);
    for (const seg of term.path) collectShallowVars(seg, out);
  } else if (k === 'Call') {
    for (const arg of term.args) collectShallowVars(arg, out);
  } else if (k === 'ArrayTerm' || k === 'SetTerm') {
    for (const item of term.items) collectShallowVars(item, out);
  } else if (k === 'ObjectTerm') {
    for (const [key, val] of term.entries) {
      collectShallowVars(key, out);
      collectShallowVars(val, out);
    }
  } else if (k === 'Template') {
    for (const part of term.parts) if (typeof part !== 'string') collectShallowVars(part, out);
  }
}

// Non-root variable names in ordered appearance inside a static head term (for CheckSafetyRuleHeads).
export function collectOrderedVars(term, out) {
  if (!term || typeof term !== 'object') return;
  const k = term.kind;
  if (k === 'Var') {
    if (!ROOT_DOCS.has(term.name)) out.push(term.name);
  } else if (k === 'ArrayTerm' || k === 'SetTerm') {
    for (const item of term.items) collectOrderedVars(item, out);
  } else if (k === 'ObjectTerm') {
    for (const [key, val] of term.entries) {
      collectOrderedVars(key, out);
      collectOrderedVars(val, out);
    }
  }
}

// Distinct head terms of `rule` in source order: ref path segments, then set/ref key, then value.
export function ruleHeadParts(rule, isElse = false) {
  const parts = [];
  if (!isElse) {
    for (let i = 0; i < rule.ref.path.length; i += 1) {
      parts.push({ role: 'seg', index: i, term: rule.ref.path[i] });
    }
    if (rule.key !== null && rule.key !== undefined && rule.kind !== 'object') {
      parts.push({ role: 'key', term: rule.key });
    }
  }
  if (rule.value !== null && rule.value !== undefined) {
    parts.push({ role: 'value', term: rule.value });
  }
  return parts;
}

// All variable names mentioned in top-level expressions of `body` (excluding `Some` and closures),
// used by CheckSafetyRuleHeads to determine which head vars are deferred to CheckSafetyRuleBodies.
export function bodyMentionedVars(body, tree, out) {
  for (const lit of body) {
    for (const m of lit.with ?? []) {
      for (const seg of m.target.path) collectShallowVars(seg, out);
      if (!(isWithFnTarget(m.target, tree) && isBuiltinRefValue(m.value))) {
        collectShallowVars(m.value, out);
      }
    }
    if (lit.kind === 'Expr') {
      collectShallowVars(lit.term, out);
    } else if (lit.kind === 'SomeIn') {
      collectShallowVars(lit.domain, out);
      if (lit.key) collectShallowVars(lit.key, out);
      collectShallowVars(lit.value, out);
    } else if (lit.kind === 'Every') {
      collectShallowVars(lit.domain, out);
    }
  }
}
