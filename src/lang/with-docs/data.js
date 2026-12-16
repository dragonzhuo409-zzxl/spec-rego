// The data patch is separate from base storage and from the compiled rule tree. A reference at or below a
// replacement walks the mock value. A reference above it still sees base values and surviving virtual documents.

import { evaluate, match } from '../../core/eval.js';
import { bareNames } from '../../core/iteration.js';
import { startsWith } from '../../core/paths.js';
import { nodeAt } from '../../core/rule-tree.js';
import { entriesOf } from '../../core/rule-values.js';
import { compare, isObject, keyOf, objectOf } from '../../core/value.js';
import { dataAt } from '../../eval/eval.js';

const constant = (value) => ({ kind: 'Scalar', value, text: '' });
const emptyTree = { key: null, path: [], children: new Map(), rules: null };

export function replacePath(doc, path, value, index = 0) {
  if (index === path.length) return value;
  const key = path[index];
  const pairs = isObject(doc) ? [...doc.entries()] : [];
  const child = isObject(doc) ? doc.get(key) : undefined;
  pairs.push([key, replacePath(child, path, value, index + 1)]);
  return objectOf(pairs);
}

export function addDataReplacement(view, path, value) {
  const targets = view?.targets ?? [];
  const covered = targets.some((target) => startsWith(path, target));
  return {
    patch: replacePath(view?.patch, path, value),
    targets: covered ? targets : [...targets.filter((target) => !startsWith(target, path)), path],
  };
}

// For an ancestor lookup OPA recursively combines objects, preferring the first value at a non-object pair.
function overlay(preferred, other) {
  if (preferred === undefined) return other;
  if (!isObject(preferred) || !isObject(other)) return preferred;
  const pairs = [...other.entries()];
  for (const [key, value] of preferred.entries()) pairs.push([key, overlay(value, other.get(key))]);
  return objectOf(pairs);
}

// Make the extent hook see only virtual children that the mock has not hidden. Rule evaluation still uses
// the original program and the scoped context, so functions and references inside the surviving rules work.
function visibleTree(node, targets, depth) {
  const children = new Map();
  for (const [key, child] of node.children) {
    const below = targets.filter((path) => path[depth] === child.key);
    if (below.some((path) => path.length === depth + 1)) continue;
    children.set(key, below.length === 0 ? child : visibleTree(child, below, depth + 1));
  }
  return { ...node, children };
}

function* branchKeys(doc, node) {
  const seen = new Set();
  for (const [key] of entriesOf(doc)) {
    seen.add(keyOf(key));
    yield key;
  }
  const children = [...(node?.children.values() ?? [])].sort((a, b) => compare(a.key, b.key));
  for (const child of children) {
    if (child.rules?.kind !== 'function' && !seen.has(keyOf(child.key))) yield child.key;
  }
}

function* readReplacement(ref, depth, patch, env) {
  if (patch !== undefined) yield* evaluate({ ...ref, head: constant(patch), path: ref.path.slice(depth) }, env);
}

function* walkData(ref, env, baseEnv, prefix, targets, patch) {
  const depth = prefix.length;
  if (targets.length === 0) {
    yield* evaluate({ ...ref, path: [...prefix.map(constant), ...ref.path.slice(depth)] }, env);
    return;
  }
  if (targets.some((path) => path.length === depth)) {
    yield* readReplacement(ref, depth, patch, env);
    return;
  }
  const node = nodeAt(env.ctx.program.tree, prefix);
  const baseDocument = () => overlay(patch, depth === 0 ? env.ctx.data : dataAt(prefix, baseEnv));
  if (depth === ref.path.length) {
    const virtual = node === undefined ? undefined : dataAt(
      [],
      env.withContext(env.ctx.derive({
        program: { ...env.ctx.program, tree: visibleTree(node, targets, depth) },
        data: objectOf([]),
      })),
    );
    yield [overlay(baseDocument(), virtual), env];
    return;
  }
  const descend = (key, bound) => walkData(
    ref, bound, baseEnv, [...prefix, key], targets.filter((path) => path[depth] === key), patch.get(key),
  );
  const part = ref.path[depth];
  const pattern = part.kind === 'Var' || part.kind === 'ArrayTerm' || part.kind === 'ObjectTerm' || part.kind === 'SetTerm';
  if (pattern && bareNames([part]).some((name) => !env.isBound(name))) {
    for (const key of branchKeys(baseDocument(), node)) {
      for (const bound of match(part, key, env)) yield* descend(key, bound);
    }
  } else {
    for (const [key, bound] of evaluate(part, env)) yield* descend(key, bound);
  }
}

function mayReach(ref, path, env) {
  const length = Math.min(ref.path.length, path.length);
  for (let index = 0; index < length; index += 1) {
    const part = ref.path[index];
    const key = part.kind === 'Scalar' ? part.value : part.kind === 'Var' ? env.lookup(part.name) : undefined;
    if (key !== undefined && key !== path[index]) return false;
  }
  return true;
}

export function withDataRef(ref, env, next) {
  const view = env.ctx.overrides?.withData;
  if (view === undefined || ref.head.kind !== 'Var' || ref.head.name !== 'data' || env.isBound('data')) return next();
  const targets = view.targets.filter((path) => mayReach(ref, path, env));
  if (targets.length === 0) return next();
  const baseEnv = env.withContext(env.ctx.derive({ program: { ...env.ctx.program, tree: emptyTree } }));
  return walkData(ref, env, baseEnv, [], targets, view.patch);
}
