// Shared hand-built terms and recording fake host for the L035 mutant-kill
// batteries (patterns/refs/function-args/checker unit tests).
import { num } from '../src/core/number.js';
import { ANY } from '../src/compiler/type-check/types.js';

export const S = (value) => ({ kind: 'Scalar', value, text: JSON.stringify(value) });
export const N = (n) => ({ kind: 'Scalar', value: num(n), text: String(n) });
export const V = (name) => ({ kind: 'Var', name, text: name });
export const Arr = (...items) => ({ kind: 'ArrayTerm', items });
export const SetT = (...items) => ({ kind: 'SetTerm', items });
export const ObjT = (...entries) => ({ kind: 'ObjectTerm', entries });
export const arr = (...s) => ({ kind: 'array', static: s, dynamic: null });
export const obj = (fields, dynamic = null, consts = []) => ({
  kind: 'object', static: fields.map(([key, value]) => ({ key, value })), consts, dynamic,
});
export function fakeHost(over = {}) {
  const host = {
    errors: [], seen: [], bound: [], constraints: [], shadow: null, inQuery: false,
    argConstraints: new Map(), badTerms: new Set(), ruleTypes: new Map(),
    packageTypes: new Map(), program: { tree: null },
    typeOf(term) { host.seen.push(term); return over.typeOf ? over.typeOf(term) : ANY; },
    report(message) { host.errors.push({ message }); },
    bindVar(env, name, type) { host.bound.push([name, type]); env.set(name, type); },
    recordConstraint(term, wanted) { host.constraints.push([term, wanted]); },
    nodeAt: over.nodeAt ?? (() => undefined),
    comprType(term) { host.seen.push(term); },
    hasBad(term) { return host.badTerms.has(term); },
  };
  return host;
}
