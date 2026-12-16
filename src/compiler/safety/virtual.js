// Virtual dynamic-term decomposition for L031-safety: models OPA's RewriteDynamicTerms and
// RewriteComprehensionTerms without mutating the real AST unnecessarily. Nested calls, non-Var
// ref heads, and `with` modifier values become virtual units with fresh synthetic vars (`__s$N`),
// so cycles like `k + 1 == input[k]` or `[x][x]` are caught identically to OPA v1.23.0.

import {
  CLOSURES, SYNTH_PREFIX, callArity, isBuiltinCall, isBuiltinRefValue, isWithFnTarget,
} from './vars.js';

export function makeSynthState() {
  return { next: 0 };
}

function synthVar(state) {
  const name = `${SYNTH_PREFIX}${state.next}`;
  state.next += 1;
  return { kind: 'Var', name, text: name };
}

function makeEqCall(lhs, rhs) {
  return {
    kind: 'Call',
    text: '',
    fn: { kind: 'Ref', text: 'eq', head: { kind: 'Var', name: 'eq', text: 'eq' }, path: [] },
    args: [lhs, rhs],
    target: { kind: 'builtin', name: 'eq' },
    infix: '=',
  };
}

function makeExprUnit(term, negated, order, subOrder) {
  return { kind: 'Expr', term, negated, withTargetVars: [], order, subOrder };
}

// Hoists nested Calls and non-Var Ref heads out of `term` into `units` (before the parent unit),
// returning the simplified term whose nested dynamic calls/ref-heads are replaced by synthetic vars.
function hoistTerm(term, units, state, tree, order) {
  if (!term || typeof term !== 'object') return term;
  const k = term.kind;
  if (k === 'Scalar' || k === 'Var' || CLOSURES.has(k)) return term;
  if (k === 'ArrayTerm' || k === 'SetTerm') {
    const items = term.items.map((it) => hoistTerm(it, units, state, tree, order));
    return { ...term, items };
  }
  if (k === 'ObjectTerm') {
    const entries = term.entries.map(([key, val]) => [
      hoistTerm(key, units, state, tree, order),
      hoistTerm(val, units, state, tree, order),
    ]);
    return { ...term, entries };
  }
  if (k === 'Template') {
    const parts = term.parts.map((p) => (typeof p === 'string' ? p : hoistTerm(p, units, state, tree, order)));
    return { ...term, parts };
  }
  if (k === 'Ref') return hoistRef(term, units, state, tree, order);
  if (k === 'Call') return hoistNestedCall(term, units, state, tree, order);
  return term;
}

function hoistRef(ref, units, state, tree, order) {
  let head = ref.head;
  if (head.kind !== 'Var') {
    if (head.kind === 'Call') {
      head = hoistNestedCall(head, units, state, tree, order);
    } else {
      const loweredHead = hoistTerm(head, units, state, tree, order);
      const v = synthVar(state);
      units.push(makeExprUnit(makeEqCall(v, loweredHead), false, order, state.next));
      head = v;
    }
  }
  const path = ref.path.map((seg) => hoistTerm(seg, units, state, tree, order));
  return { ...ref, head, path };
}

function hoistNestedCall(call, units, state, tree, order) {
  const args = call.args.map((a) => hoistTerm(a, units, state, tree, order));
  const v = synthVar(state);
  const arity = callArity(call, tree);
  if (arity !== undefined && args.length === arity) {
    units.push(makeExprUnit({ ...call, args: [...args, v] }, false, order, state.next));
  } else {
    units.push(makeExprUnit(makeEqCall(v, { ...call, args }), false, order, state.next));
  }
  return v;
}

// Lower a top-level Expr term: direct Call args are hoisted, while `x = f(...)` / `x := f(...)`
// keeps a direct top-level Call on one side attached so `assign` / `eq` matches OPA's lowering.
function hoistTopExpr(term, units, state, tree, order, negated) {
  if (term.kind !== 'Call') return hoistTerm(term, units, state, tree, order);
  if (!negated) {
    const isAssign = isBuiltinCall(term, 'assign');
    const isEq = isBuiltinCall(term, 'eq');
    if (isAssign && term.args.length === 2) {
      const [lhs, rhs] = term.args;
      const loweredRhs = rhs.kind === 'Call'
        ? { ...rhs, args: rhs.args.map((a) => hoistTerm(a, units, state, tree, order)) }
        : hoistTerm(rhs, units, state, tree, order);
      return { ...term, args: [lhs, loweredRhs] };
    }
    if (isEq && term.args.length === 2) {
      const [a, b] = term.args;
      if (a.kind === 'Call' && b.kind !== 'Call') {
        const la = { ...a, args: a.args.map((x) => hoistTerm(x, units, state, tree, order)) };
        return { ...term, args: [la, hoistTerm(b, units, state, tree, order)] };
      }
      if (b.kind === 'Call' && a.kind !== 'Call') {
        const lb = { ...b, args: b.args.map((x) => hoistTerm(x, units, state, tree, order)) };
        return { ...term, args: [hoistTerm(a, units, state, tree, order), lb] };
      }
    }
  }
  const args = term.args.map((a) => hoistTerm(a, units, state, tree, order));
  return { ...term, args };
}

// Lower `with` modifiers on `lit`: modifier values run in enclosing scope (even when `lit.negated`).
function lowerWithMods(lit, units, state, tree, order) {
  const targetVars = [];
  for (const mod of lit.with ?? []) {
    for (const seg of mod.target.path) {
      if (seg.kind === 'Var') targetVars.push(seg.name);
      else {
        const loweredSeg = hoistTerm(seg, units, state, tree, order);
        const sv = synthVar(state);
        units.push(makeExprUnit(makeEqCall(sv, loweredSeg), false, order, state.next));
      }
    }
    if (isWithFnTarget(mod.target, tree) && isBuiltinRefValue(mod.value)) continue;
    const loweredVal = hoistTerm(mod.value, units, state, tree, order);
    const wv = synthVar(state);
    units.push(makeExprUnit(makeEqCall(wv, loweredVal), false, order, state.next));
  }
  return targetVars;
}

/**
 * Decomposes a body literal `lit` into virtual units for exact safety analysis.
 * Hoisted sub-calls, non-Var ref heads, and `with` values precede the main unit.
 */
export function decomposeLiteral(lit, state, tree, order) {
  const units = [];
  const withTargetVars = lowerWithMods(lit, units, state, tree, order);
  if (lit.kind === 'Some') {
    units.push({ kind: 'Some', lit, negated: false, withTargetVars, order, subOrder: 0 });
    return units;
  }
  if (lit.kind === 'Expr') {
    const lowered = hoistTopExpr(lit.term, units, state, tree, order, lit.negated);
    units.push({ kind: 'Expr', term: lowered, negated: lit.negated, withTargetVars, order, subOrder: 0 });
    return units;
  }
  if (lit.kind === 'SomeIn') {
    const domain = hoistTerm(lit.domain, units, state, tree, order);
    const key = lit.key ? hoistTerm(lit.key, units, state, tree, order) : null;
    const value = hoistTerm(lit.value, units, state, tree, order);
    units.push({ kind: 'SomeIn', key, value, domain, negated: lit.negated, withTargetVars, order, subOrder: 0 });
    return units;
  }
  if (lit.kind === 'Every') {
    const domain = hoistTerm(lit.domain, units, state, tree, order);
    units.push({ kind: 'Every', lit, domain, negated: lit.negated, withTargetVars, order, subOrder: 0 });
    return units;
  }
  if (lit.kind === 'And' || lit.kind === 'Or') {
    units.push({ kind: lit.kind, lit, negated: lit.negated, withTargetVars, order, subOrder: 0 });
    return units;
  }
  return units;
}

/**
 * Decomposes a dynamic rule head or comprehension head term into virtual units `$h = term`.
 */
export function decomposeHeadTerm(term, state, tree, order) {
  const units = [];
  const v = synthVar(state);
  const lowered = term.kind === 'Call'
    ? { ...term, args: term.args.map((a) => hoistTerm(a, units, state, tree, order)) }
    : hoistTerm(term, units, state, tree, order);
  units.push(makeExprUnit(makeEqCall(v, lowered), false, order, 0));
  return units;
}
