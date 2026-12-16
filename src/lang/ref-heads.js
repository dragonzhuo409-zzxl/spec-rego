// L018-ref-heads: General ref heads: `p.q[x].r := v`, `a.b contains x`, variables anywhere in a head
// (DESIGN.md "Rules and documents").
//
// Any rule-tree node holding a `ref`-kind rule (alone, mixed with `object` rules, or above descendant rules) is
// evaluated as one partial virtual object tree following OPA's evalVirtualPartial reduce semantics. Ground prefix
// queries filter candidate rules so conflicts on sibling branches are not raised.

import { treeNodeAt, writtenKey } from '../compiler/modules.js';
import { onStageError } from '../core/compile.js';
import { Env } from '../core/env.js';
import { CODES, RegoError, regoError } from '../core/errors.js';
import { evalBody, evaluate, intercept } from '../core/eval.js';
import { defineRule } from '../core/registry.js';
import { headValues } from '../core/rule-values.js';
import { refPathText } from '../core/text.js';
import { equal, isSet, keyOf, objectOf, setOf } from '../core/value.js';
import { valueStep, walkWithStep } from '../eval/eval/lookup.js';
import { ruleSetValue } from '../eval/eval/rules.js';

const CONFLICT = 'object keys must be unique';

const hookedCaches = new WeakSet();
const refFlags = new WeakMap();
const prefixCacheByCtx = new WeakMap();
const recursionStacks = new WeakMap();

const isRefSet = (rs) => rs !== null && (rs.kind === 'ref' || rs.kinds?.has('ref') === true);
const isContainsRule = (rule) => rule.kind === 'set' || (rule.kind === 'ref' && rule.key !== null);
const isUnbound = (seg, env) => seg.kind === 'Var' && !env.isBound(seg.name);

function dynamicTail(ref) {
  const cut = ref.path.findIndex((seg) => seg.kind !== 'Scalar');
  return cut === -1 ? [] : ref.path.slice(cut);
}

function hasRefBelow(node) {
  if (!node) return false;
  if (refFlags.has(node)) return refFlags.get(node);
  const found = isRefSet(node.rules) || [...node.children.values()].some(hasRefBelow);
  refFlags.set(node, found);
  return found;
}

function runGuarded(ctx, work) {
  try {
    work();
  } catch (err) {
    if (!(err instanceof RegoError) || (err.code !== CODES.evalType && err.code !== CODES.evalBuiltin)) throw err;
    ctx.builtinErrors.push(err);
    if (ctx.strict) throw err;
  }
}

function pushActive(rs, ctx) {
  const stack = recursionStacks.get(ctx) ?? [];
  if (!recursionStacks.has(ctx)) recursionStacks.set(ctx, stack);
  const idx = stack.indexOf(rs);
  if (idx >= 0) {
    const chain = [...stack.slice(idx), rs].map((s) => refPathText(s.path)).join(' -> ');
    throw regoError(CODES.recursion, `rule ${refPathText(rs.path)} is recursive: ${chain}`);
  }
  stack.push(rs);
  return stack;
}

function prefixFits(terms, qKeys) {
  const n = Math.min(terms.length, qKeys.length);
  for (let i = 0; i < n; i += 1) {
    if (terms[i].kind === 'Scalar' && !equal(terms[i].value, qKeys[i])) return false;
  }
  return true;
}

function gatherRules(node, extra, qKeys, out) {
  if (node.rules !== null && node.rules.kind !== 'function') {
    const fixed = extra.map((value) => ({ kind: 'Scalar', value, text: '' }));
    for (const rule of node.rules.rules) {
      const rel = [...fixed, ...dynamicTail(rule.ref)];
      if (rel.length > 0 && prefixFits(rel, qKeys)) out.push({ rule, rel });
    }
  }
  for (const child of node.children.values()) {
    if (extra.length < qKeys.length && !equal(child.key, qKeys[extra.length])) continue;
    gatherRules(child, [...extra, child.key], qKeys, out);
  }
}

function toRegoValue(cell) {
  if (cell.t === 'v') return cell.v;
  if (cell.t === 's') return setOf(cell.s);
  return objectOf([...cell.m.values()].map(([k, child]) => [k, toRegoValue(child)]));
}

function stepContainer(root, segs) {
  let cur = root;
  for (const key of segs) {
    const id = keyOf(key);
    let slot = cur.m.get(id);
    if (slot === undefined) {
      slot = [key, { t: 'o', m: new Map() }];
      cur.m.set(id, slot);
    } else if (slot[1].t !== 'o') {
      throw regoError(CODES.evalConflict, CONFLICT);
    }
    cur = slot[1];
  }
  return cur;
}

function putLeaf(container, key, value, asSet) {
  const id = keyOf(key);
  const slot = container.m.get(id);
  if (!asSet) {
    if (slot === undefined) container.m.set(id, [key, { t: 'v', v: value }]);
    else if (!equal(toRegoValue(slot[1]), value)) throw regoError(CODES.evalConflict, CONFLICT);
    return;
  }
  if (slot === undefined) {
    container.m.set(id, [key, { t: 's', s: [value] }]);
  } else if (slot[1].t === 's') {
    slot[1].s.push(value);
  } else if (slot[1].t === 'v' && isSet(slot[1].v)) {
    slot[1] = { t: 's', s: [...slot[1].v.values(), value] };
  } else {
    throw regoError(CODES.evalConflict, CONFLICT);
  }
}

function keysMatch(keys, qKeys) {
  const n = Math.min(keys.length, qKeys.length);
  for (let i = 0; i < n; i += 1) if (!equal(keys[i], qKeys[i])) return false;
  return true;
}

function reduceEntry({ rule, rel }, qKeys, ctx, root) {
  const asSet = isContainsRule(rule);
  const leafTerm = asSet ? rule.key : rule.value;
  const terms = leafTerm !== null ? [...rel, leafTerm] : rel;
  const depth = rel.length;
  runGuarded(ctx, () => {
    for (const env of evalBody(rule.body, Env.of(ctx))) {
      runGuarded(ctx, () => {
        for (const vals of headValues(terms, env)) {
          const keys = vals.slice(0, depth);
          if (qKeys.length > 0 && !keysMatch(keys, qKeys)) continue;
          const container = stepContainer(root, keys.slice(0, -1));
          putLeaf(container, keys[depth - 1], leafTerm !== null ? vals[depth] : true, asSet);
        }
      });
    }
  });
}

function evalSubtree(treeNode, qKeys, ctx) {
  const entries = [];
  gatherRules(treeNode, [], qKeys, entries);
  if (entries.length === 0) return objectOf();
  const stack = pushActive(treeNode.rules, ctx);
  try {
    const root = { t: 'o', m: new Map() };
    for (const entry of entries) reduceEntry(entry, qKeys, ctx, root);
    return toRegoValue(root);
  } finally {
    stack.pop();
  }
}

function evalRefRuleSet(rs, ctx) {
  const node = treeNodeAt(ctx.program.tree, rs.path);
  return node === undefined ? objectOf() : evalSubtree(node, [], ctx);
}

function lookupPrefix(treeNode, qKeys, ctx) {
  let byCtx = prefixCacheByCtx.get(ctx);
  if (byCtx === undefined) {
    byCtx = new Map();
    prefixCacheByCtx.set(ctx, byCtx);
  }
  let byRs = byCtx.get(treeNode.rules);
  if (byRs === undefined) {
    byRs = new Map();
    byCtx.set(treeNode.rules, byRs);
  }
  const cacheKey = qKeys.map(keyOf).join('\u0000');
  if (byRs.has(cacheKey)) return byRs.get(cacheKey);
  let cur = evalSubtree(treeNode, qKeys, ctx);
  for (const key of qKeys) {
    if (cur === undefined) break;
    cur = valueStep(cur, key);
  }
  byRs.set(cacheKey, cur);
  return cur;
}

function hookCache(ctx) {
  const { cache } = ctx;
  if (hookedCaches.has(cache)) return;
  hookedCaches.add(cache);
  const origHas = cache.has.bind(cache);
  cache.has = (rs) => {
    if (rs !== null && typeof rs === 'object' && isRefSet(rs)) {
      if (cache.get(rs) === undefined) cache.set(rs, evalRefRuleSet(rs, ctx));
      return true;
    }
    return origHas(rs);
  };
}

function* groundKeys(path, idx, env, acc) {
  if (idx === path.length || isUnbound(path[idx], env)) {
    yield [acc, idx, env];
    return;
  }
  for (const [k, e] of evaluate(path[idx], env)) yield* groundKeys(path, idx + 1, e, [...acc, k]);
}

function findRefTarget(path, root, env) {
  let cur = root;
  for (let i = 0; i < path.length; i += 1) {
    if (cur === undefined || !hasRefBelow(cur)) return null;
    if (isRefSet(cur.rules)) return { node: cur, idx: i };
    if (cur.rules !== null) return null;
    const seg = path[i];
    if (seg.kind === 'Scalar') cur = cur.children.get(writtenKey(seg.value));
    else if (seg.kind === 'Var' && env.isBound(seg.name)) cur = cur.children.get(writtenKey(env.lookup(seg.name)));
    else return null;
  }
  return cur !== undefined && isRefSet(cur.rules) ? { node: cur, idx: path.length } : null;
}

function* evalRefTarget(ref, target, env) {
  for (const [qKeys, restIdx, e2] of groundKeys(ref.path, target.idx, env, [])) {
    const val = qKeys.length === 0
      ? ruleSetValue(target.node.rules, e2.ctx)
      : lookupPrefix(target.node, qKeys, e2.ctx);
    if (val !== undefined) yield* walkWithStep(val, ref.path, restIdx, e2, valueStep);
  }
}

intercept('node', 'Ref', (ref, env, next) => {
  hookCache(env.ctx);
  if (ref.head.kind !== 'Var' || ref.head.name !== 'data' || env.isBound('data')) return next();
  const target = findRefTarget(ref.path, env.ctx.program.tree, env);
  return target === null ? next() : evalRefTarget(ref, target, env);
});

// L004-modules rejects mixed `object` and `ref` rules on one node; OPA allows them together.
function hasTrueConflict(node) {
  if (node.rules !== null) {
    const { kinds, defaults } = node.rules;
    const onlyObjRef = [...kinds].every((k) => k === 'object' || k === 'ref');
    if (defaults.length > 0 && ![...kinds].every((k) => k === 'complete' || k === 'function')) return true;
    if (kinds.size > 1 && !onlyObjRef) return true;
  }
  return [...node.children.values()].some(hasTrueConflict);
}

onStageError((name, error, program) => name === 'modules' && program.tree !== null
  && error?.code === CODES.type && error.message.startsWith('conflicting rules ') && !hasTrueConflict(program.tree));

defineRule('ref', { value: evalRefRuleSet });
