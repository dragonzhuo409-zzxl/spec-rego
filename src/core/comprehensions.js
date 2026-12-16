// What the comprehension leaves (L026-array-compr, L027-set-compr, L028-object-compr) share: the body that follows
// the `|`, which holds at least one literal, and the safety of a comprehension, checked once the stages have passed.
//
// A comprehension's variables are safe when the comprehension's own body binds them (an `=` or `:=`, a ref that
// iterates, a builtin's output argument, `some … in`) or when the rule or query around it names them. Its head and
// body name no other: such a variable is `var <x> is unsafe` (rego_unsafe_var_error), as OPA reports it, by the name
// written.

import { walk } from './ast-walk.js';
import { catalogueEntry } from './catalogue.js';
import { CODES, compileErrors } from './errors.js';
import { evalBody, evaluate } from './eval.js';

const COMPREHENSIONS = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr']);
const BINDERS = new Set(['eq', 'assign']);

/** The body of a comprehension, up to and including `close`: at least one literal. */
export function parseComprehensionBody(p, close) {
  if (p.at(close)) p.fail(`unexpected ${close} token`);
  return p.parseBody(close);
}

/** The values of the head `term` under every env `body` holds under from `env`, in order, duplicates kept. */
export function headValues(term, body, env) {
  const values = [];
  for (const e of evalBody(body, env)) {
    for (const [value] of evaluate(term, e)) values.push(value);
  }
  return values;
}

const isVar = (node) => node?.kind === 'Var';
const ignored = (name) => name === 'data' || name === 'input' || name.startsWith('$') || name.startsWith('_');

// Every Var under `roots` that names a value: neither a called function's name nor inside a nested comprehension,
// which has its own scope.
function varsUnder(roots, out) {
  const visit = (node) => {
    if (isVar(node)) out.push(node);
    if (node.kind === 'Call') {
      walk(node.args, visit);
      return false;
    }
    return !COMPREHENSIONS.has(node.kind);
  };
  walk(roots.filter((r) => r !== null && r !== undefined), visit);
  return out;
}

// The variables a pattern binds: itself, or what a composite of them holds.
function patternVars(term, out) {
  if (isVar(term)) out.add(term.name);
  else if (term?.kind === 'ArrayTerm' || term?.kind === 'SetTerm') term.items.forEach((t) => patternVars(t, out));
  else if (term?.kind === 'ObjectTerm') term.entries.forEach(([, v]) => patternVars(v, out));
}

// The variables a ref binds by iterating: its path's variables, wherever a ref stands in `roots`.
function iterated(roots, out) {
  walk(roots, (node) => {
    if (node.kind === 'Ref') node.path.forEach((seg) => varsUnder([seg], []).forEach((v) => out.add(v.name)));
    return !COMPREHENSIONS.has(node.kind);
  });
}

// The variables a builtin call binds through its output: the argument past its arity, `plus(x, 1, s)` binding s.
function outputOf(call, out) {
  const entry = catalogueEntry(call.target?.name);
  if (entry !== undefined && call.args.length === entry.arity + 1) patternVars(call.args.at(-1), out);
}

// The variables the literals of `body` bind.
function bound(body) {
  const out = new Set();
  for (const lit of body) {
    if (lit.negated) continue;
    if (lit.kind === 'Expr') {
      const call = lit.term;
      if (call.kind === 'Call' && BINDERS.has(call.target?.name)) {
        patternVars(call.args[0], out);
        if (call.target.name === 'eq') patternVars(call.args[1], out);
      } else if (call.kind === 'Call') {
        outputOf(call, out);
      }
      iterated([call], out);
    } else if (lit.kind === 'And' || lit.kind === 'Or') {
      for (const name of [...bound(lit.left), ...bound(lit.right)]) out.add(name);
    } else if (lit.kind === 'SomeIn') {
      patternVars(lit.key, out);
      patternVars(lit.value, out);
      iterated([lit.domain], out);
    }
  }
  return out;
}

const headsOf = (node) => (node.kind === 'ObjectCompr' ? [node.key, node.value] : [node.term]);

// The first unsafe variable of the comprehension `node` whose surroundings name `outer`, or undefined.
function unsafeIn(node, outer) {
  const safe = new Set([...outer, ...bound(node.body)]);
  const named = varsUnder([...node.body, ...headsOf(node)], []);
  return named.find((v) => !safe.has(v.name) && !ignored(v.name));
}

// The names a rule or query names outside its comprehensions.
function namedOutside(roots) {
  const out = new Set();
  walk(roots.filter((r) => r !== null && r !== undefined), (node) => {
    if (isVar(node)) out.add(node.name);
    return !COMPREHENSIONS.has(node.kind);
  });
  return out;
}

function checkScope(roots, outer) {
  walk(roots.filter((r) => r !== null && r !== undefined), (node) => {
    if (!COMPREHENSIONS.has(node.kind)) return true;
    const unsafe = unsafeIn(node, outer);
    if (unsafe !== undefined) {
      throw compileErrors([{ code: CODES.unsafeVar, message: `var ${unsafe.text} is unsafe` }]);
    }
    const inner = new Set([...outer, ...namedOutside([...node.body, ...headsOf(node)])]);
    checkScope([...node.body, ...headsOf(node)], inner);
    return false;
  });
}

function ruleRoots(rule) {
  return [rule.ref, ...(rule.args ?? []), rule.key, rule.value, ...rule.body];
}

/** Throws the first unsafe variable of a comprehension of `program`, after its stages. */
export function checkComprehensions(program) {
  for (const mod of program.modules) {
    for (let rule of mod.rules) {
      for (; rule; rule = rule.else) checkScope(ruleRoots(rule), namedOutside(ruleRoots(rule)));
    }
  }
  checkScope(program.query, namedOutside(program.query));
}
