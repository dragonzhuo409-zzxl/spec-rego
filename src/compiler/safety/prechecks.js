// Pre-safety with-target validation (when L029-with-docs is landed) and fallback recursion
// detection (when L033-recursion is not landed and L031 suppressed modules's unsafeVar check).

import { walk } from '../../core/ast-walk.js';
import { catalogueEntry } from '../../core/catalogue.js';
import { CODES, regoError } from '../../core/errors.js';
import { landedNode } from '../../core/landed.js';
import { refPathText } from '../../core/text.js';
import { isNumber } from '../../core/value.js';
import { treeNodeAt } from '../modules.js';
import { dottedName } from './vars.js';

function checkWithTarget(target, tree) {
  const root = target.kind === 'Var' ? target.name : target.head?.name;
  if (root === 'input') return;
  if (root === 'data') {
    let cur = tree;
    for (let i = 0; i < target.path.length - 1; i += 1) {
      const seg = target.path[i];
      if (seg.kind !== 'Scalar') return;
      cur = treeNodeAt(cur, [seg.value]);
      if (cur === undefined) return;
      if (cur.rules !== null) {
        throw regoError(CODES.compile, 'with keyword cannot partially replace virtual document(s)');
      }
    }
    return;
  }
  const name = dottedName(target);
  if (name === null || catalogueEntry(name) === undefined) {
    throw regoError(CODES.type, 'with keyword target must reference existing input, data, or a function');
  }
}

/** When L029-with-docs is landed, OPA validates `with` targets before safety errors. */
export function validateWithTargets(ordered, query, tree) {
  if (landedNode('With') === undefined || tree === null || tree === undefined) return;
  const roots = [...ordered.flatMap(({ mod }) => mod.rules), ...query];
  walk(roots, (node) => {
    for (const mod of node.with ?? []) checkWithTarget(mod.target, tree);
  });
}

function groundPrefixOf(ref) {
  const gp = [];
  for (const seg of ref.path) {
    if (seg.kind !== 'Scalar') break;
    gp.push(seg.value);
  }
  return gp;
}

function addRefEdges(ref, sets, list) {
  for (const s of sets) {
    const n = Math.min(ref.path.length, s.path.length);
    let ok = true;
    const binds = [];
    for (let i = 0; i < n; i += 1) {
      const seg = ref.path[i];
      if (seg.kind === 'Scalar') {
        const same = isNumber(seg.value) && isNumber(s.path[i])
          ? seg.value.text === s.path[i].text
          : seg.value === s.path[i];
        if (!same) { ok = false; break; }
      } else if (seg.kind === 'Var') {
        const sv = isNumber(s.path[i]) ? s.path[i].text : JSON.stringify(s.path[i]);
        binds.push(`${seg.name} is ${sv}`);
      }
    }
    if (!ok) continue;
    const may = binds.length > 0;
    const explain = may ? ` (${ref.text} refers to ${refPathText(s.path)} if ${binds.join(' and ')})` : '';
    const prev = list.find((e) => e.to === s.node);
    if (!prev) list.push({ to: s.node, may, explain });
    else if (prev.may && !may) { prev.may = false; prev.explain = ''; }
  }
}

function findShortCycle(start, byNode) {
  const path = [start];
  const edges = [];
  const onPath = new Set([start]);
  const done = new Set();
  const dfs = (cur) => {
    for (const edge of byNode.get(cur)?.edges ?? []) {
      if (edge.to === start) {
        const cycle = [...path, start];
        return cycle.length < 4 ? { cycle, edges: [...edges, edge] } : null;
      }
      if (onPath.has(edge.to) || done.has(edge.to)) continue;
      path.push(edge.to);
      edges.push(edge);
      onPath.add(edge.to);
      const hit = dfs(edge.to);
      if (hit !== null) return hit;
      path.pop();
      edges.pop();
      onPath.delete(edge.to);
    }
    done.add(cur);
    return null;
  };
  return dfs(start);
}

/** Fallback recursion check used only when L033-recursion has not landed yet. */
export function checkFallbackRecursion(ordered, tree) {
  const sets = [];
  const byNode = new Map();
  for (const { mod } of ordered) {
    const pkg = mod.package.path.map((s) => s.value);
    for (const rule of mod.rules) {
      const node = treeNodeAt(tree, [...pkg, rule.ref.head.name, ...groundPrefixOf(rule.ref)]);
      if (node?.rules && !byNode.has(node)) {
        const entry = { node, path: node.path, edges: [] };
        byNode.set(node, entry);
        sets.push(entry);
      }
    }
  }
  for (const { mod } of ordered) {
    const pkg = mod.package.path.map((s) => s.value);
    for (const rule of mod.rules) {
      const entry = byNode.get(treeNodeAt(tree, [...pkg, rule.ref.head.name, ...groundPrefixOf(rule.ref)]));
      if (!entry) continue;
      walk([rule], (node) => {
        if (node.kind === 'Ref' && node.head.kind === 'Var' && node.head.name === 'data') {
          addRefEdges(node, sets, entry.edges);
        }
      });
    }
  }
  for (const start of sets) {
    const found = findShortCycle(start.node, byNode);
    if (found !== null) {
      const mayEdge = found.edges.find((e) => e.may);
      const kind = mayEdge ? 'may be recursive' : 'is recursive';
      const chain = found.cycle.map((n) => refPathText(byNode.get(n).path)).join(' -> ');
      throw regoError(CODES.recursion, `rule ${refPathText(start.path)} ${kind}: ${chain}${mayEdge?.explain ?? ''}`);
    }
  }
}
