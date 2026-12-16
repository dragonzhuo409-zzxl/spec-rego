// Body safety checking & reordering (OPA v1.23.0 reorderBodyForSafety) for L031-safety.
// Reorders bodies in place (rule bodies, query bodies, comprehensions, every, and/or),
// checks closures recursively, and handles head-to-body hoisting when a comprehension or rule
// body depends on a ref in its own head.

import { compareStrings } from '../../core/value.js';
import { analyzeUnit, unitClosures } from './unit.js';
import {
  collectShallowVars, isBuiltinCall, isDynamicTerm, isSynth, patternOutputs, unsafeBodyMessage,
} from './vars.js';
import { decomposeHeadTerm, decomposeLiteral, makeSynthState } from './virtual.js';

let hoistCounter = 0;

function freshHoistVar() {
  const name = `__local_h${hoistCounter}__`;
  hoistCounter += 1;
  return { kind: 'Var', name, text: name };
}

export function makeHoistEq(lhsVar, rhs) {
  return {
    kind: 'Expr',
    text: rhs.text ?? '',
    negated: false,
    with: [],
    term: {
      kind: 'Call',
      text: rhs.text ?? '',
      fn: { kind: 'Ref', text: 'eq', head: { kind: 'Var', name: 'eq', text: 'eq' }, path: [] },
      args: [lhsVar, rhs],
      target: { kind: 'builtin', name: 'eq' },
      infix: '=',
    },
  };
}

// Checks whether a closure (comprehension, Every body, or And/Or side) is completely safe
// under `outerSafe`, optionally mutating (reordering) its inner bodies when `commit` is true.
function checkNestedBody(body, outerSafe, tree, commit, errors, order, implicit = false) {
  const res = checkBodySafety(body, outerSafe, tree, { commit, baseOrder: order, implicit });
  if (errors !== null) errors.push(...res.errors);
  return res.ok;
}

function comprHeads(node) {
  return node.kind === 'ObjectCompr' ? [node.key, node.value] : [node.term];
}

function checkComprehension(node, outerSafe, tree, commit, errors, order) {
  const heads = comprHeads(node);
  const dynParts = heads.filter(isDynamicTerm);
  const staticParts = heads.filter((h) => !isDynamicTerm(h));
  const res = checkBodySafety(node.body, outerSafe, tree, {
    commit: false, extraHeadTerms: dynParts, baseOrder: order,
  });
  const innerSafe = res.safe;
  const staticUnsafe = new Set();
  for (const h of staticParts) {
    const vars = new Set();
    collectShallowVars(h, vars);
    for (const v of vars) if (!innerSafe.has(v)) staticUnsafe.add(v);
  }
  const ok = res.ok && staticUnsafe.size === 0;
  if (!ok) {
    if (errors !== null) {
      // OPA reports comprehension head unsafe vars before comprehension body unsafe vars.
      const headErrs = [...staticUnsafe]
        .filter((v) => !isSynth(v))
        .map((v) => ({ name: v, order, subOrder: -1, msg: unsafeBodyMessage(v) }))
        .sort((a, b) => compareStrings(a.msg, b.msg));
      errors.push(...headErrs, ...res.errors);
    }
    return false;
  }
  if (commit) commitComprehension(node, outerSafe, tree, dynParts, order);
  return true;
}

function commitComprehension(node, outerSafe, tree, dynParts, order) {
  // Check whether the body alone (without dynamic head terms) is already safe and binds everything
  // needed by the other head part. If not, hoist the needed dynamic head term(s) into `node.body`.
  const bodyOnly = checkBodySafety(node.body, outerSafe, tree, { commit: false, baseOrder: order });
  let needsHoist = !bodyOnly.ok;
  if (!needsHoist && dynParts.length > 0) {
    const allHeadVars = new Set();
    for (const h of comprHeads(node)) {
      if (!isDynamicTerm(h)) collectShallowVars(h, allHeadVars);
    }
    for (const v of allHeadVars) if (!bodyOnly.safe.has(v)) needsHoist = true;
    if (!needsHoist && node.kind === 'ObjectCompr' && dynParts.length === 2) {
      const kCheck = checkBodySafety([], bodyOnly.safe, tree, { commit: false, extraHeadTerms: [node.key] });
      const vCheck = checkBodySafety([], bodyOnly.safe, tree, { commit: false, extraHeadTerms: [node.value] });
      if (!kCheck.ok || !vCheck.ok) needsHoist = true;
    }
  }
  if (needsHoist) {
    hoistComprHeads(node);
    checkBodySafety(node.body, outerSafe, tree, { commit: true, baseOrder: order });
  } else {
    checkBodySafety(node.body, outerSafe, tree, { commit: true, baseOrder: order });
    // Commit any nested comprehensions inside the dynamic head terms themselves.
    for (const h of dynParts) commitTermClosures(h, bodyOnly.safe, tree, order);
  }
}

function hoistComprHeads(node) {
  if (node.kind === 'ObjectCompr') {
    if (isDynamicTerm(node.key)) {
      const v = freshHoistVar();
      node.body.push(makeHoistEq(v, node.key));
      node.key = v;
    }
    if (isDynamicTerm(node.value)) {
      const v = freshHoistVar();
      node.body.push(makeHoistEq(v, node.value));
      node.value = v;
    }
  } else if (isDynamicTerm(node.term)) {
    const v = freshHoistVar();
    node.body.push(makeHoistEq(v, node.term));
    node.term = v;
  }
}

function commitTermClosures(term, safe, tree, order) {
  const closures = [];
  const u = { kind: 'Expr', term, negated: false };
  for (const c of unitClosures(u)) closures.push(c);
  for (const c of closures) checkComprehension(c, safe, tree, true, null, order);
}

// Checks all nested scopes of a single virtual unit under `safe`.
function checkUnitScopes(unit, outputs, safe, tree, commit, errors) {
  const scopeSafe = new Set([...safe, ...outputs]);
  let ok = true;
  for (const compr of unitClosures(unit)) {
    if (!checkComprehension(compr, scopeSafe, tree, commit, errors, unit.order)) ok = false;
  }
  if (unit.kind === 'Every') {
    const inner = new Set(scopeSafe);
    if (unit.lit.key) patternOutputs(unit.lit.key, inner);
    patternOutputs(unit.lit.value, inner);
    if (!checkNestedBody(unit.lit.body, inner, tree, commit, errors, unit.order)) ok = false;
  } else if (unit.kind === 'And' || unit.kind === 'Or') {
    const leftImp = unit.lit.grouped === true || unit.lit.explicitLeft === false;
    const rightImp = unit.lit.grouped === true || unit.lit.explicitRight === false;
    const leftOk = checkNestedBody(unit.lit.left, safe, tree, commit, errors, unit.order, leftImp);
    const rightOk = checkNestedBody(unit.lit.right, safe, tree, commit, errors, unit.order, rightImp);
    if (!leftOk || !rightOk) ok = false;
  }
  return ok;
}

function entryNeedsSplit(lit, scheduled, safe, curSafe) {
  if (lit?.kind !== 'Expr' || lit.with.length > 0) return false;
  if (!lit.negated) {
    const mainIdx = scheduled.findIndex((u) => u.subOrder === 0);
    return isBuiltinCall(lit.term, 'eq') && mainIdx >= 0 && mainIdx < scheduled.length - 1;
  }
  return scheduled.length > 1 && [...curSafe].some((v) => !safe.has(v) && !isSynth(v));
}

// Attempts to schedule all virtual units of one entry (`lit` or head term) starting from `safe`.
function tryScheduleEntry(entry, safe, tree, commit) {
  const curSafe = new Set(safe);
  let remaining = entry.units;
  const scheduled = [];
  while (remaining.length > 0) {
    const next = [];
    let progressed = false;
    for (const u of remaining) {
      const { outputs, unsafe } = analyzeUnit(u, curSafe, tree);
      if (unsafe.size === 0 && checkUnitScopes(u, outputs, curSafe, tree, false, null)) {
        for (const v of outputs) curSafe.add(v);
        scheduled.push(u);
        progressed = true;
      } else {
        next.push(u);
      }
    }
    if (!progressed) return { ok: false, safe, needsSplit: false };
    remaining = next;
  }
  if (commit) commitScheduledUnits(scheduled, safe, tree);
  return { ok: true, safe: curSafe, needsSplit: entryNeedsSplit(entry.lit, scheduled, safe, curSafe), scheduled };
}

function commitScheduledUnits(scheduled, safe, tree) {
  const commitSafe = new Set(safe);
  for (const u of scheduled) {
    const { outputs } = analyzeUnit(u, commitSafe, tree);
    checkUnitScopes(u, outputs, commitSafe, tree, true, null);
    for (const v of outputs) commitSafe.add(v);
  }
}

// Converts a split-needed `eq` entry (`[x + 1, x] = [2, 1]`) into real runtime literals
// (`[_$h0, x] = [2, 1]; plus(x, 1, _$h0)`), renaming `__s$N` vars to `_$hN`.
function materializeSplitEntry(scheduled) {
  const rename = new Map();
  const mapTerm = (t) => {
    if (!t || typeof t !== 'object') return t;
    if (t.kind === 'Var' && isSynth(t.name)) {
      if (!rename.has(t.name)) rename.set(t.name, freshHoistVar().name);
      const name = rename.get(t.name);
      return { ...t, name, text: name };
    }
    if (t.kind === 'Ref') return { ...t, head: mapTerm(t.head), path: t.path.map(mapTerm) };
    if (t.kind === 'Call') return { ...t, args: t.args.map(mapTerm) };
    if (t.kind === 'ArrayTerm' || t.kind === 'SetTerm') return { ...t, items: t.items.map(mapTerm) };
    if (t.kind === 'ObjectTerm') return { ...t, entries: t.entries.map(([k, v]) => [mapTerm(k), mapTerm(v)]) };
    return t;
  };
  return scheduled.map((u) => ({
    kind: 'Expr', text: '', negated: u.negated === true, with: [], term: mapTerm(u.term),
  }));
}

function collectRemainingErrors(remaining, safe, tree) {
  const errs = [];
  for (const entry of remaining) {
    const ordered = [...entry.units].sort((a, b) => a.subOrder - b.subOrder);
    for (const u of ordered) {
      const { outputs, unsafe } = analyzeUnit(u, safe, tree);
      const userUnsafe = [...unsafe]
        .filter((v) => !isSynth(v))
        .map((v) => ({ name: v, order: u.order, subOrder: u.subOrder, msg: unsafeBodyMessage(v) }))
        .sort((a, b) => compareStrings(a.msg, b.msg));
      errs.push(...userUnsafe);
      checkUnitScopes(u, outputs, safe, tree, false, errs);
    }
  }
  return errs;
}

function buildBodyEntries(body, extraHeadTerms, tree, baseOrder, implicit) {
  const state = makeSynthState();
  const entries = [];
  for (let i = 0; i < body.length; i += 1) {
    const order = baseOrder + i + 1;
    const lit = body[i];
    const eff = implicit && lit.kind === 'Expr' && !lit.negated ? { ...lit, negated: true } : lit;
    entries.push({ isReal: true, lit, units: decomposeLiteral(eff, state, tree, order) });
  }
  for (let i = 0; i < extraHeadTerms.length; i += 1) {
    const order = baseOrder + body.length + i + 1;
    entries.push({ isReal: false, lit: null, units: decomposeHeadTerm(extraHeadTerms[i], state, tree, order) });
  }
  return entries;
}

function appendScheduledReal(out, entry, attempt, commit, allowSplit) {
  if (!entry.isReal) return;
  if (commit && allowSplit && attempt.needsSplit) out.push(...materializeSplitEntry(attempt.scheduled));
  else out.push(entry.lit);
}

/**
 * Checks safety and (when `commit` is true) reorders `body` in place using OPA's exact
 * `reorderBodyForSafety` pass order. `extraHeadTerms` are dynamic head terms analyzed alongside
 * the body without becoming real body literals.
 */
export function checkBodySafety(body, initialSafe, tree, opts = {}) {
  const { commit = false, extraHeadTerms = [], baseOrder = 0, allowSplit = true, implicit = false } = opts;
  let remaining = buildBodyEntries(body, extraHeadTerms, tree, baseOrder, implicit);
  let safe = new Set(initialSafe);
  const reorderedReal = [];

  while (remaining.length > 0) {
    const next = [];
    let progressed = false;
    for (const entry of remaining) {
      const attempt = tryScheduleEntry(entry, safe, tree, commit);
      if (attempt.ok) {
        safe = attempt.safe;
        appendScheduledReal(reorderedReal, entry, attempt, commit, allowSplit);
        progressed = true;
      } else {
        next.push(entry);
      }
    }
    if (!progressed) break;
    remaining = next;
  }

  if (remaining.length === 0) {
    if (commit) body.splice(0, body.length, ...reorderedReal);
    return { ok: true, safe, errors: [] };
  }
  return { ok: false, safe, errors: collectRemainingErrors(remaining, safe, tree) };
}
