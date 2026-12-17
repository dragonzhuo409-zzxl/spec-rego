// Single-unit safety analysis for L031-safety: computes output variables and shallow unsafe
// variables for each virtual unit (Expr, Some, SomeIn, Every, And, Or) under a given `safe` set.

import {
  CLOSURES, ROOT_DOCS, callArity, collectShallowVars, isBuiltinCall, patternOutputs,
  refOperandOutputs, termKeyEqual,
} from './vars.js';

// Collects all direct comprehension closures inside a term (without descending into them).
export function collectClosures(node, out) {
  if (!node || typeof node !== 'object') return;
  const k = node.kind;
  if (CLOSURES.has(k)) {
    out.push(node);
    return;
  }
  if (k === 'Ref') {
    collectClosures(node.head, out);
    for (const seg of node.path) collectClosures(seg, out);
  } else if (k === 'Call') {
    for (const arg of node.args) collectClosures(arg, out);
  } else if (k === 'ArrayTerm' || k === 'SetTerm') {
    for (const it of node.items) collectClosures(it, out);
  } else if (k === 'ObjectTerm') {
    for (const [key, val] of node.entries) {
      collectClosures(key, out);
      collectClosures(val, out);
    }
  } else if (k === 'Template') {
    for (const p of node.parts) if (typeof p !== 'string') collectClosures(p, out);
  }
}

// Whether every non-closure shallow variable of `term` is in `known` (or ROOT_DOCS).
export function isTermShallowSafe(term, known) {
  const vars = new Set();
  collectShallowVars(term, vars);
  for (const v of vars) if (!known.has(v)) return false;
  return true;
}

// Collects ref-operand output variables from all non-closure Refs in `term` whose head is safe.
function scanTermRefs(term, known, out) {
  if (!term || typeof term !== 'object') return;
  const k = term.kind;
  if (CLOSURES.has(k)) return;
  if (k === 'Ref') {
    scanTermRefs(term.head, known, out);
    if (isTermShallowSafe(term.head, known)) {
      for (const seg of term.path) {
        refOperandOutputs(seg, out);
        scanTermRefs(seg, known, out);
      }
    }
    return;
  }
  if (k === 'Call') {
    for (const arg of term.args) scanTermRefs(arg, known, out);
  } else if (k === 'ArrayTerm' || k === 'SetTerm') {
    for (const it of term.items) scanTermRefs(it, known, out);
  } else if (k === 'ObjectTerm') {
    for (const [key, val] of term.entries) {
      scanTermRefs(key, known, out);
      scanTermRefs(val, known, out);
    }
  } else if (k === 'Template') {
    for (const p of term.parts) if (typeof p !== 'string') scanTermRefs(p, known, out);
  }
}

export function collectTermRefOutputs(terms, safe, out) {
  let grew = true;
  while (grew) {
    const before = out.size;
    const known = new Set([...safe, ...out]);
    for (const t of terms) scanTermRefs(t, known, out);
    grew = out.size > before;
  }
}

function unifyOutputs(a, b, known, out) {
  if (a.kind === 'ArrayTerm' && b.kind === 'ArrayTerm') {
    if (a.items.length === b.items.length) {
      for (let i = 0; i < a.items.length; i += 1) unifyOutputs(a.items[i], b.items[i], known, out);
    }
    return;
  }
  if (a.kind === 'ObjectTerm' && b.kind === 'ObjectTerm') {
    if (a.entries.length === b.entries.length) {
      for (const [ka, va] of a.entries) {
        const match = b.entries.find(([kb]) => termKeyEqual(ka, kb));
        if (match !== undefined) unifyOutputs(va, match[1], known, out);
      }
    }
    return;
  }
  if (isTermShallowSafe(a, known)) patternOutputs(b, out);
  if (isTermShallowSafe(b, known)) patternOutputs(a, out);
}

function eqUnitOutputs(args, safe, out) {
  const [a, b] = args;
  let grew = true;
  while (grew) {
    const before = out.size;
    const known = new Set([...safe, ...out]);
    scanTermRefs(a, known, out);
    scanTermRefs(b, known, out);
    const known2 = new Set([...safe, ...out]);
    unifyOutputs(a, b, known2, out);
    grew = out.size > before;
  }
}

// Variables required on the LHS of `:=` (only dynamic object keys in `{k: v} := ...`).
function collectAssignKeyVars(term, out) {
  if (!term || typeof term !== 'object') return;
  if (term.kind === 'ArrayTerm') {
    for (const it of term.items) collectAssignKeyVars(it, out);
  } else if (term.kind === 'ObjectTerm') {
    for (const [k, v] of term.entries) {
      collectShallowVars(k, out);
      collectAssignKeyVars(v, out);
    }
  }
}

function evalAssignUnit(term, safe) {
  const [lhs, rhs] = term.args;
  const rhsOuts = new Set();
  collectTermRefOutputs([rhs], safe, rhsOuts);
  const rhsKnown = new Set([...safe, ...rhsOuts]);
  const req = new Set();
  collectShallowVars(rhs, req);
  collectAssignKeyVars(lhs, req);
  const unsafe = new Set();
  for (const v of req) if (!rhsKnown.has(v)) unsafe.add(v);
  const outputs = new Set(rhsOuts);
  patternOutputs(lhs, outputs);
  return { outputs, unsafe };
}

function evalCallUnit(term, safe, tree) {
  const arity = callArity(term, tree);
  const hasOut = arity !== undefined && term.args.length === arity + 1;
  const inputs = hasOut ? term.args.slice(0, arity) : term.args;
  const outputs = new Set();
  collectTermRefOutputs(inputs, safe, outputs);
  const inKnown = new Set([...safe, ...outputs]);
  if (hasOut && inputs.every((arg) => isTermShallowSafe(arg, inKnown))) {
    patternOutputs(term.args[arity], outputs);
    collectTermRefOutputs([term.args[arity]], new Set([...safe, ...outputs]), outputs);
  }
  const req = new Set();
  for (const arg of term.args) collectShallowVars(arg, req);
  const allKnown = new Set([...safe, ...outputs]);
  const unsafe = new Set();
  for (const v of req) if (!allKnown.has(v)) unsafe.add(v);
  return { outputs, unsafe };
}

// Variables a membership pattern needs values for: object keys and non-pattern parts.
// Pattern variables themselves are bound by the membership, as in `some x in xs`.
function collectPatternReqVars(term, out) {
  if (!term || typeof term !== 'object') return;
  if (term.kind === 'Var' || term.kind === 'Scalar') return;
  if (term.kind === 'ArrayTerm') {
    for (const item of term.items) collectPatternReqVars(item, out);
  } else if (term.kind === 'ObjectTerm') {
    for (const [key, val] of term.entries) {
      collectShallowVars(key, out);
      collectPatternReqVars(val, out);
    }
  } else {
    collectShallowVars(term, out);
  }
}

// A top-level membership literal binds its left pattern(s) (and output pattern) once the
// domain and the patterns' dynamic parts are safe; a negated one binds nothing (handled above).
function evalMemberUnit(term, safe, arity) {
  const left = term.args.slice(0, arity - 1);
  const domain = term.args[arity - 1];
  const output = term.args.length === arity + 1 ? term.args[arity] : null;
  const patterns = output === null ? left : [...left, output];
  const outputs = new Set();
  collectTermRefOutputs([domain, ...patterns], safe, outputs);
  const req = new Set();
  collectShallowVars(domain, req);
  for (const pattern of patterns) collectPatternReqVars(pattern, req);
  const known = new Set([...safe, ...outputs]);
  const unsafe = new Set();
  for (const v of req) if (!known.has(v)) unsafe.add(v);
  if (unsafe.size === 0) {
    for (const pattern of patterns) patternOutputs(pattern, outputs);
    collectTermRefOutputs(patterns, new Set([...safe, ...outputs]), outputs);
  }
  return { outputs, unsafe };
}

function evalExprUnit(unit, safe, tree) {
  const { term, negated } = unit;
  if (negated) {
    const req = new Set();
    collectShallowVars(term, req);
    const unsafe = new Set();
    for (const v of req) if (!safe.has(v)) unsafe.add(v);
    return { outputs: new Set(), unsafe };
  }
  if (isBuiltinCall(term, 'assign') && term.args.length === 2) return evalAssignUnit(term, safe);
  if (isBuiltinCall(term, 'internal.member_2') && (term.args.length === 2 || term.args.length === 3)) {
    return evalMemberUnit(term, safe, 2);
  }
  if (isBuiltinCall(term, 'internal.member_3') && (term.args.length === 3 || term.args.length === 4)) {
    return evalMemberUnit(term, safe, 3);
  }
  if (isBuiltinCall(term, 'eq') && term.args.length === 2) {
    const outputs = new Set();
    eqUnitOutputs(term.args, safe, outputs);
    const req = new Set();
    collectShallowVars(term.args[0], req);
    collectShallowVars(term.args[1], req);
    const known = new Set([...safe, ...outputs]);
    const unsafe = new Set();
    for (const v of req) if (!known.has(v)) unsafe.add(v);
    return { outputs, unsafe };
  }
  if (term.kind === 'Call') return evalCallUnit(term, safe, tree);
  const outputs = new Set();
  collectTermRefOutputs([term], safe, outputs);
  const req = new Set();
  collectShallowVars(term, req);
  const known = new Set([...safe, ...outputs]);
  const unsafe = new Set();
  for (const v of req) if (!known.has(v)) unsafe.add(v);
  return { outputs, unsafe };
}

function evalSomeInUnit(unit, safe) {
  const outputs = new Set();
  collectTermRefOutputs([unit.domain], safe, outputs);
  const domKnown = new Set([...safe, ...outputs]);
  if (!unit.negated && isTermShallowSafe(unit.domain, domKnown)) {
    if (unit.key) patternOutputs(unit.key, outputs);
    patternOutputs(unit.value, outputs);
    const patTerms = unit.key ? [unit.key, unit.value] : [unit.value];
    collectTermRefOutputs(patTerms, new Set([...safe, ...outputs]), outputs);
  }
  const req = new Set();
  collectShallowVars(unit.domain, req);
  if (unit.key) collectShallowVars(unit.key, req);
  collectShallowVars(unit.value, req);
  const known = new Set([...safe, ...outputs]);
  const unsafe = new Set();
  for (const v of req) if (!known.has(v)) unsafe.add(v);
  return { outputs: unit.negated ? new Set() : outputs, unsafe };
}

function evalEveryUnit(unit, safe) {
  const outputs = new Set();
  if (!unit.negated) collectTermRefOutputs([unit.domain], safe, outputs);
  const req = new Set();
  collectShallowVars(unit.domain, req);
  const known = new Set([...safe, ...outputs]);
  const unsafe = new Set();
  for (const v of req) if (!known.has(v)) unsafe.add(v);
  return { outputs, unsafe };
}

/**
 * Analyzes shallow outputs and shallow unsafe variables of a single virtual unit under `safe`.
 * Also enforces that any `withTargetVars` are already in `safe`.
 */
export function analyzeUnit(unit, safe, tree) {
  let res;
  if (unit.kind === 'Some' || unit.kind === 'And' || unit.kind === 'Or') {
    res = { outputs: new Set(), unsafe: new Set() };
  } else if (unit.kind === 'Expr') {
    res = evalExprUnit(unit, safe, tree);
  } else if (unit.kind === 'SomeIn') {
    res = evalSomeInUnit(unit, safe);
  } else if (unit.kind === 'Every') {
    res = evalEveryUnit(unit, safe);
  } else {
    res = { outputs: new Set(), unsafe: new Set() };
  }
  for (const v of unit.withTargetVars ?? []) {
    if (!ROOT_DOCS.has(v) && !safe.has(v)) res.unsafe.add(v);
  }
  return res;
}

/** Collects all direct comprehension closures inside a virtual unit. */
export function unitClosures(unit) {
  const out = [];
  if (unit.kind === 'Expr') collectClosures(unit.term, out);
  else if (unit.kind === 'SomeIn') {
    collectClosures(unit.domain, out);
    if (unit.key) collectClosures(unit.key, out);
    collectClosures(unit.value, out);
  } else if (unit.kind === 'Every') {
    collectClosures(unit.domain, out);
  }
  return out;
}
