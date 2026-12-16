// The rule tree as OPA's compiler builds it for its conflict checks: each rule at the node of the ground prefix of
// its ref (package path, rule name, the head's constant segments up to the first variable), the modules in the order
// of their file names (module-<i>.rego), a rule's location its file and line, and each node's packages. A rule's ref
// is the one OPA's rewrites leave: a head segment neither a variable nor a scalar is its head local, and a variable
// the rule's body declares is the local RewriteLocalVars renames it to (two rules' `p[x]` are two refs), while its
// name prints that variable as written.

import { patternNames } from '../../core/ast.js';
import { walk } from '../../core/ast-walk.js';
import { headLocals, keptSegment } from '../../core/head-locals.js';
import { refPathText, textOf } from '../../core/text.js';
import { compare } from '../../core/value.js';

/** The file name of module `i`. */
export const fileOf = (i) => `module-${i}.rego`;

const segValue = (seg) => (seg.kind === 'Scalar' ? seg.value : undefined);

/** The module indexes in the order OPA reads their files. */
export function fileOrder(modules) {
  return modules.map((_, i) => i).sort((a, b) => (fileOf(a) < fileOf(b) ? -1 : fileOf(a) > fileOf(b) ? 1 : a - b));
}

/** The package path of `module`, as its values. */
export const packagePath = (module) => module.package.path.map(segValue);

/** Whether every segment of the rule's head ref is a constant. */
export const groundRef = (rule) => rule.ref.path.every((seg) => seg.kind === 'Scalar');

function groundPrefix(rule) {
  const out = [];
  for (const seg of rule.ref.path) {
    if (seg.kind !== 'Scalar') break;
    out.push(seg.value);
  }
  return out;
}

/** The data path of the node `rule` sits at. */
export const rulePath = (module, rule) => [...packagePath(module), rule.ref.head.name, ...groundPrefix(rule)];

/** The text of `rule`'s ref under data, its variables by name (`data.t.p[k]`), a replaced segment by its local. */
export function ruleName(module, rule, locals = new Map()) {
  let text = refPathText([...packagePath(module), rule.ref.head.name]);
  for (const seg of rule.ref.path) {
    if (seg.kind === 'Scalar') text += refPathText([seg.value]).slice('data'.length);
    else if (seg.kind === 'Var') text += `[${seg.name}]`;
    else text += `[${locals.get(seg) ?? seg.text ?? textOf(seg.value)}]`;
  }
  return text;
}

const isAssignCall = (term) => term?.kind === 'Call' && term.infix === ':=';

// The variables `literal` declares in its own body: `:=`'s pattern, `some`'s names, `some … in`'s key and value.
function literalDeclares(literal) {
  if (literal.kind === 'Expr' && isAssignCall(literal.term)) return patternNames(literal.term.args[0]);
  if (literal.kind === 'Some') return literal.vars.map((v) => v.name);
  if (literal.kind === 'SomeIn' || literal.kind === 'Every') {
    return [literal.key, literal.value].filter((t) => t !== null && t !== undefined).flatMap(patternNames);
  }
  return [];
}

// Draws a local for every declaration under `nodes` in order (nested bodies too, as RewriteLocalVars numbers
// them); returns the locals of the names `nodes` declare at their own level.
function drawDeclared(nodes, fresh) {
  const top = new Map();
  for (const literal of nodes) {
    const own = literal.kind === 'Every' ? new Map() : top;
    for (const name of literalDeclares(literal)) if (name !== '_' && !own.has(name)) own.set(name, fresh());
    walk([literal], (node) => {
      if (node === literal) return true;
      for (const name of node.kind === undefined ? [] : literalDeclares(node)) if (name !== '_') fresh();
      return true;
    });
  }
  return top;
}

// The locals each rule's body declares, drawn as RewriteLocalVars draws them after the head locals: per rule in
// file then rule order, the function's arguments, its else branches, then its body.
function declaredLocals(modules, fresh) {
  const out = new Map();
  for (const i of fileOrder(modules)) {
    for (const rule of modules[i].rules) {
      const args = new Set();
      walk(rule.args ?? [], (node) => {
        if (node.kind === 'Var' && node.name !== '_') args.add(node.name);
      });
      for (let k = 0; k < args.size; k += 1) fresh();
      for (let r = rule.else; r !== null && r !== undefined; r = r.else) drawDeclared(r.body ?? [], fresh);
      out.set(rule, drawDeclared(rule.body ?? [], fresh));
    }
  }
  return out;
}

const keyOfPath = (path) => JSON.stringify(path.map((v) => (typeof v === 'string' ? v : textOf(v))));

/**
 * The tree of `modules`: a Map from a path's key to its node {path, rules: [{module, rule, file, line}], packages:
 * [module index]}, every node on the way to one holding rules or packages included. The rules of a node come as OPA's
 * rule tree gathers them, going down the tree of the packages: those of a package before those of the ones below it, then
 * in file and line order.
 */
export function ruleTree(modules) {
  const { names, fresh } = headLocals(modules);
  const declared = declaredLocals(modules, fresh);
  const nodes = new Map();
  const nodeAt = (path) => {
    for (let n = 0; n <= path.length; n += 1) {
      const key = keyOfPath(path.slice(0, n));
      if (!nodes.has(key)) nodes.set(key, { path: path.slice(0, n), rules: [], packages: [] });
    }
    return nodes.get(keyOfPath(path));
  };
  const depthOf = (i) => modules[i].package.path.length;
  for (const i of fileOrder(modules).sort((a, b) => depthOf(a) - depthOf(b))) {
    const module = modules[i];
    nodeAt(packagePath(module)).packages.push(i);
    const rules = [...module.rules].sort((a, b) => a.line - b.line);
    for (const rule of rules) {
      const ref = refOf(module, rule, names, declared.get(rule));
      nodeAt(rulePath(module, rule)).rules.push({ module: i, rule, file: fileOf(i), line: rule.line, ref, name: ruleName(module, rule, names) });
    }
  }
  return nodes;
}

/** The nodes directly under `node`, by their last key in compare order of the key's text. */
export function childrenOf(nodes, node) {
  const depth = node.path.length + 1;
  const prefix = keyOfPath(node.path).slice(0, -1);
  const out = [...nodes.values()].filter((n) => n.path.length === depth && keyOfPath(n.path).startsWith(prefix));
  return out.filter((n) => keyOfPath(n.path.slice(0, -1)) === keyOfPath(node.path)).sort((a, b) => {
    const [x, y] = [textOf(a.path[depth - 1]), textOf(b.path[depth - 1])];
    return x < y ? -1 : x > y ? 1 : 0;
  });
}

// A ref segment for comparing: a constant by its value, a variable after every string (OPA's term order).
const SCALAR = 0;
const VARIABLE = 1;
function segment(seg, locals, declared) {
  if (seg.kind === 'Scalar') return { kind: SCALAR, value: seg.value };
  if (!keptSegment(seg)) return { kind: VARIABLE, value: locals.get(seg) };
  return { kind: VARIABLE, value: declared.get(seg.name) ?? seg.name };
}

// The whole ref of `rule` under data as OPA's rewrites leave it, its segments comparable.
function refOf(module, rule, locals, declared) {
  const head = [...packagePath(module), rule.ref.head.name].map((value) => ({ kind: SCALAR, value }));
  return [...head, ...rule.ref.path.map((seg) => segment(seg, locals, declared))];
}

function segmentCompare(a, b) {
  if (a.kind !== b.kind) return a.kind === SCALAR && typeof a.value !== 'string' ? -1 : a.kind - b.kind;
  if (a.kind === SCALAR) return compare(a.value, b.value);
  return a.value < b.value ? -1 : a.value > b.value ? 1 : 0;
}

/** Whether the ref `prefix` begins the ref `ref`. */
export const isPrefix = (prefix, ref) => prefix.length <= ref.length && prefix.every((seg, i) => segmentCompare(seg, ref[i]) === 0);

/** OPA's order of two refs: segment by segment, a shorter one first. */
export function refCompare(a, b) {
  for (let i = 0; i < Math.min(a.length, b.length); i += 1) {
    const c = segmentCompare(a[i], b[i]);
    if (c !== 0) return c;
  }
  return a.length - b.length;
}

/** Whether two refs may name one document: at no segment do they hold two different constants. */
export const mayMeet = (a, b) => a.slice(0, b.length).every((seg, i) => seg.kind !== SCALAR || b[i].kind !== SCALAR || segmentCompare(seg, b[i]) === 0);
