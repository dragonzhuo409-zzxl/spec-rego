// The compile checks of template strings, after OPA v1.23.0's rewriteTemplateStrings stage, which runs right after
// rewriteLocalVars: every variable of an expression part (other than a bare variable, whose safety the later checks
// judge) must be bound by the body around it, the rule's arguments or an enclosing body, else the
// rego_compile_error `var <x> is undeclared`; a part that calls a relation builtin (walk) is the rego_compile_error
// `illegal call to relation built-in 'walk' that may cause multiple outputs`. OPA sorts the errors by place: a
// called part has none, so its errors come last.

import { walk } from '../../core/ast-walk.js';
import { catalogueEntry } from '../../core/catalogue.js';
import { CODES } from '../../core/errors.js';
import { ROOT_DOCUMENTS } from '../../core/syntax.js';

const CLOSURES = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr']);
const RELATIONS = new Set(['walk']);

const fnName = (call) => (call.fn.kind === 'Ref' && call.fn.path.length === 0 ? call.fn.head.name : null);
const shownName = (v) => (v.name.startsWith('_$') ? '_' : (v.text ?? v.name));

// The variables a pattern binds: a variable, an array's items, an object's values.
function patternVars(term, out) {
  if (term?.kind === 'Var') out.add(term.name);
  else if (term?.kind === 'ArrayTerm' || term?.kind === 'SetTerm') term.items.forEach((t) => patternVars(t, out));
  else if (term?.kind === 'ObjectTerm') term.entries.forEach(([, v]) => patternVars(v, out));
}

// The variables the refs under `term` bind (a variable segment of a ref), closures and templates aside.
function refVars(term, out) {
  walk([term], (node) => {
    if (CLOSURES.has(node.kind) || node.kind === 'Template') return false;
    if (node.kind === 'Ref') node.path.forEach((seg) => seg.kind === 'Var' && out.add(seg.name));
    return true;
  });
}

function literalOutputs(lit, out) {
  if (lit.negated) return;
  if (lit.kind === 'SomeIn') {
    patternVars(lit.key, out);
    patternVars(lit.value, out);
    refVars(lit.domain, out);
    return;
  }
  if (lit.kind !== 'Expr') return;
  refVars(lit.term, out);
  if (lit.term.kind !== 'Call') return;
  const name = lit.term.target?.name ?? fnName(lit.term);
  const arity = catalogueEntry(name ?? '')?.arity;
  if (name === 'eq' || name === 'assign') lit.term.args.forEach((arg) => patternVars(arg, out));
  else if (arity !== undefined && lit.term.args.length === arity + 1) patternVars(lit.term.args[arity], out);
}

/** The variables `body` binds, as OPA's outputVarsForBody sees them, with those of `safe`. */
function outputs(body, safe) {
  const out = new Set(safe);
  for (const lit of body ?? []) {
    if (lit.kind === 'And' || lit.kind === 'Or') outputs([...lit.left, ...lit.right], []).forEach((v) => out.add(v));
    else literalOutputs(lit, out);
  }
  return out;
}

// The variables of an expression part OPA's safety visitor sees: not in closures, not a call's name.
function partVars(term) {
  const vars = [];
  walk([term], (node) => {
    if (CLOSURES.has(node.kind)) return false;
    if (node.kind === 'Var' && !ROOT_DOCUMENTS.includes(node.name)) vars.push(node);
    if (node.kind === 'Call') {
      node.args.forEach((arg) => vars.push(...partVars(arg)));
      return false;
    }
    return true;
  });
  return vars;
}

function checkPart(part, safe, errors) {
  if (part.kind === 'Var') return;
  const placed = part.kind !== 'Call';
  if (!placed && RELATIONS.has(fnName(part))) {
    errors.push({ placed, message: `illegal call to relation built-in '${fnName(part)}' that may cause multiple outputs` });
    return;
  }
  const unsafe = new Map();
  for (const v of partVars(part)) if (!safe.has(v.name)) unsafe.set(v.name, shownName(v));
  const messages = [...unsafe.values()].map((name) => `var ${name} is undeclared`).sort();
  messages.forEach((message) => errors.push({ placed, message }));
}

// Checks the templates under `nodes` against `safe`, giving each closure and `every` its own body's bindings.
function checkNodes(nodes, safe, errors) {
  walk(nodes, (node) => {
    if (node.kind === 'Template') {
      node.parts.forEach((part) => typeof part !== 'string' && part.kind !== 'Scalar' && checkPart(part, safe, errors));
    } else if (CLOSURES.has(node.kind)) {
      checkBody(node.body, safe, errors, [node.term, node.key, node.value]);
      return false;
    } else if (node.kind === 'Every') {
      checkNodes([node.domain], safe, errors);
      const inner = new Set(safe);
      patternVars(node.key, inner);
      patternVars(node.value, inner);
      checkBody(node.body, inner, errors, []);
      return false;
    }
    return true;
  });
}

function checkBody(body, safe, errors, heads) {
  const inner = outputs(body, safe);
  checkNodes(body, inner, errors);
  checkNodes(heads.filter((t) => t !== undefined && t !== null), inner, errors);
}

function checkRule(rule, errors) {
  const safe = new Set(ROOT_DOCUMENTS);
  (rule.args ?? []).forEach((arg) => patternVars(arg, safe));
  checkBody(rule.body, safe, errors, [...(rule.args ?? []), ...rule.ref.path, rule.key, rule.value]);
  if (rule.else) checkRule(rule.else, errors);
}

// The errors in OPA's order: those with a place in source order, then those without one.
function sorted(errors) {
  const placed = errors.filter((e) => e.placed);
  const unplaced = errors.filter((e) => !e.placed).sort((a, b) => (a.message < b.message ? -1 : 1));
  return [...placed, ...unplaced].map(({ message }) => ({ code: CODES.compile, message }));
}

/** The template-string errors of `program`: its modules' if any, else its query's. */
export function templateErrors(program) {
  const errors = [];
  for (const module of program.modules) module.rules.forEach((rule) => checkRule(rule, errors));
  if (errors.length === 0) checkBody(program.query ?? [], new Set(ROOT_DOCUMENTS), errors, []);
  return sorted(errors);
}
