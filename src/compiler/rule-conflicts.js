// L034-rule-conflicts: rule conflicts at compile time, the `conflicts` stage (DESIGN.md "Compile stages"), as OPA
// v1.23.0's checkRuleConflicts reports them. At each node of the rule tree: a rule at a constant ref (a set's
// included) may have no rule below it (`rule data.t.p conflicts with:` and every rule below, each kept only when no
// other's ref is a prefix of its, in ref order); a rule whose ref holds a variable may have no function below it;
// else the rules may not mix kinds: a `contains` rule with one of a single value at a ref that may be the same, functions of two arities (a complete rule has none), a
// complete rule with an object built under a variable (`conflicting rules data.t.p found`, named by the last rule);
// else two defaults conflict (`multiple default rules data.t.p found at` each). A package may not sit at the path of
// a rule of another module. The errors go in the order of their locations, then of their text, as OPA sorts them.
// The core this leaf lands over checks a part of this inside its `modules` stage; when that stage fails with an
// error OPA reports only after this stage, this stage's errors are thrown in its place.

import { onStageError } from '../core/compile.js';
import { CODES, compileErrors } from '../core/errors.js';
import { defineStage } from '../core/registry.js';
import { refPathText } from '../core/text.js';
import { childrenOf, fileOf, fileOrder, groundRef, isPrefix, mayMeet, packagePath, refCompare, rulePath, ruleTree } from './rule-conflicts/tree.js';

const isSet = (r) => r.rule.kind === 'set';
// A multi-value rule: a set, or a `contains` rule whose ref holds a variable.
const isMulti = (r) => isSet(r) || (r.rule.kind === 'ref' && r.rule.key !== null && r.rule.key !== undefined);
const holdsExtent = (r) => isSet(r) || groundRef(r.rule);
const nameOf = (r) => r.name;

// The rules below `node` that `keep` takes, as OPA's flattenChildren gathers them: a rule whose ref another's is a
// prefix of is left out (the first of equal refs kept), in ref order.
function rulesBelow(nodes, node, keep = () => true) {
  let set = [];
  const visit = (n) => {
    for (const r of n.rules) {
      if (!keep(r)) continue;
      const { ref } = r;
      if (set.some((x) => isPrefix(x.ref, ref))) continue;
      set = [{ r, ref }, ...set.filter((x) => !isPrefix(ref, x.ref))];
    }
    for (const child of childrenOf(nodes, n)) visit(child);
  };
  for (const child of childrenOf(nodes, node)) visit(child);
  return set.sort((a, b) => refCompare(a.ref, b.ref)).map((x) => x.r);
}

const isFunction = (r) => (r.rule.args?.length ?? 0) > 0;

function kindsConflict(rules) {
  const multis = rules.filter(isMulti).length;
  // A single-value and a multi-value rule conflict where both may define the same document.
  const mixed = rules.some((a) => isMulti(a) && rules.some((b) => !isMulti(b) && (groundRef(b.rule) || mayMeet(a.ref, b.ref))));
  // A set (a multi-value rule at a constant ref) beside a multi-value rule whose ref holds a variable: one makes the
  // node a set, the other an object of sets.
  const sets = rules.filter(isSet).length;
  const arities = new Set(rules.map((r) => r.rule.args?.length ?? 0));
  const complete = rules.filter((r) => !isMulti(r) && groundRef(r.rule)).length;
  const partial = rules.filter((r) => !isMulti(r) && !groundRef(r.rule)).length;
  return mixed || (sets > 0 && sets < multis) || arities.size > 1 || (complete > 0 && partial > 0);
}

// The error of one node, or null: [file, row, message].
function nodeError(modules, nodes, node) {
  const rules = node.rules;
  const first = rules[0];
  const name = nameOf(rules[rules.length - 1]);
  let below = rules.some(holdsExtent) ? rulesBelow(nodes, node) : [];
  if (below.length === 0 && !rules.every((r) => groundRef(r.rule))) below = rulesBelow(nodes, node, isFunction);
  if (below.length > 0) {
    const list = below.map((r) => `\n  rule ${nameOf(r)} at ${r.file}:${r.line}`).join('');
    return [first.file, first.line, `rule ${name} conflicts with:${list}`];
  }
  if (kindsConflict(rules)) return [first.file, first.line, `conflicting rules ${name} found`];
  const defaults = rules.filter((r) => r.rule.default);
  if (defaults.length > 1) {
    const at = defaults.map((r) => `${r.file}:${r.line}`).join(', ');
    return [first.file, modules[first.module].package.line ?? 1, `multiple default rules ${name} found at ${at}`];
  }
  return null;
}

// The ref `ref` of a rule's head as OPA writes it: `p["a"]` is `p.a`.
const writtenName = (ref) => refPathText([ref.head.name, ...ref.path.map((seg) => seg.value)]).slice('data.'.length);

const samePath = (a, b) => a.length === b.length && a.every((v, i) => JSON.stringify(v) === JSON.stringify(b[i]));

// Each package at the path of a rule of another module: [file, row, message].
function packageErrors(modules) {
  const out = [];
  for (const i of fileOrder(modules)) {
    for (const rule of modules[i].rules) {
      if (!groundRef(rule)) continue;
      const path = rulePath(modules[i], rule);
      for (const j of fileOrder(modules)) {
        if (j === i || !samePath(packagePath(modules[j]), path)) continue;
        out.push([fileOf(i), modules[i].package.line ?? 1, `${modules[j].package.text} conflicts with rule ${writtenName(rule.ref)} defined at ${fileOf(i)}:${rule.line}`]);
      }
    }
  }
  return out;
}

/** The conflict errors of `program`, in OPA's order: [] when it has none. */
export function ruleConflicts(program) {
  const nodes = ruleTree(program.modules);
  const found = [];
  for (const node of nodes.values()) {
    if (node.rules.length === 0) continue;
    const e = nodeError(program.modules, nodes, node);
    if (e !== null) found.push(e);
  }
  found.push(...packageErrors(program.modules));
  found.sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : a[1] - b[1] || (a[2] < b[2] ? -1 : a[2] > b[2] ? 1 : 0)));
  return found.map(([, , message]) => ({ code: CODES.type, message }));
}

/** The `conflicts` stage: throws the conflicting rules of `program`. */
export function checkRuleConflicts(program) {
  const errors = ruleConflicts(program);
  if (errors.length > 0) throw compileErrors(errors);
}

defineStage('conflicts', checkRuleConflicts);

// The core's modules stage reports some conflicts itself, by other names, and its later checks before them.
const LATER = new Set([CODES.type, CODES.unsafeVar, CODES.recursion]);

onStageError((stage, error, program) => {
  if (stage === 'modules' && LATER.has(error?.code) && program.tree !== null) checkRuleConflicts(program);
  return false;
});
