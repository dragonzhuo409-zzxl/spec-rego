// L032-declarations: the `declarations` stage (DESIGN.md "Compile stages"): the rego_compile_error of each misused
// local, as OPA's rewriteLocalVars finds them. Within one scope a name is declared once: `x := 1; x := 2` is `var x
// assigned above`, `some x; some x` `var x declared above`, `y := x; x := 1` `var x referenced above`, a function's
// argument redeclared `arg x redeclared`; a `some … in` pattern may not reuse a variable of its domain (`var x
// assigned before`); a variable `some` or `every` declares that nothing uses is `declared var x unused`; a call of a
// name declared as a local is `called function f shadowed`. Each rule's body (each `else` too) starts from its
// arguments; a comprehension's head is checked in a scope of its own. A module's errors come out in source order (OPA
// sorts them by location, then by text), the modules in file-name order; the query is checked once the modules pass.

import { CODES, compileErrors } from '../core/errors.js';
import { onStageError } from '../core/compile.js';
import { defineStage } from '../core/registry.js';
import { ARG, Checker, Scopes, isRootRef, nameOf, namesRead } from './declarations/checker.js';

const CLOSURES = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr']);
const SKIP = new Set(['kind', 'text', 'target', 'module', 'name', 'infix', 'default', 'assign', 'negated', 'multiline', 'source', 'line', 'with']);

// The arguments of a function as OPA's ruleArgLocalRewriter declares them: each new name an argument.
function declareArgs(t, scopes) {
  if (Array.isArray(t)) {
    for (const x of t) declareArgs(x, scopes);
    return;
  }
  if (t === null || typeof t !== 'object') return;
  if (t.kind === 'Var') {
    if (scopes.lookup(nameOf(t)) === undefined) scopes.insert(nameOf(t), ARG);
  } else if (t.kind === 'ObjectTerm') declareArgs(t.entries.map((e) => e[1]), scopes);
  else if (t.kind === 'ArrayTerm') declareArgs(t.items, scopes);
  else if (t.kind === 'Ref' && !isRootRef(t)) declareArgs([t.head, ...t.path], scopes);
}

// The comprehensions of a rule's head, outside any other comprehension.
function headClosures(t, out = []) {
  if (Array.isArray(t)) t.forEach((x) => headClosures(x, out));
  else if (t !== null && typeof t === 'object' && t.kind !== 'Scalar') {
    if (CLOSURES.has(t.kind)) out.push(t);
    else for (const [k, v] of Object.entries(t)) if (!SKIP.has(k)) headClosures(v, out);
  }
  return out;
}

// The terms in the argument patterns `t` that pass `test`, in order: none of a set's or a comprehension's.
function inPatterns(t, test, out = []) {
  if (Array.isArray(t)) t.forEach((x) => inPatterns(x, test, out));
  else if (t !== null && typeof t === 'object') {
    if (test(t)) out.push(t);
    else if (t.kind === 'ArrayTerm') inPatterns(t.items, test, out);
    else if (t.kind === 'ObjectTerm') inPatterns(t.entries, test, out);
    else if (t.kind === 'Ref') inPatterns(t.path, test, out);
  }
  return out;
}

// OPA's resolveRefsInRule, its first stage: an argument named `input` or `data` is the first error of any program.
function checkArgs(modules) {
  for (const root of modules.flatMap((m) => m.rules).map((rule) => inPatterns(rule.args ?? [], isRootRef)[0])) {
    if (root !== undefined) throw compileErrors([{ code: CODES.compile, message: `args must not shadow ${root.head.name} (use a different variable name)` }]);
  }
}

// The errors of a rule and its `else` chain, [{node, message}].
function checkRule(rule) {
  const args = new Scopes();
  declareArgs(rule.args ?? [], args);
  const found = inPatterns(rule.args ?? [], (t) => t.kind === 'Call').map((node) => ({ node, message: 'rule arguments cannot contain calls' }));
  for (let r = rule; r !== null && r !== undefined; r = r.else) {
    const head = [r.ref.path, r.args ?? [], r.key, r.value];
    for (const closure of headClosures(head)) {
      const nested = new Checker();
      nested.term(closure);
      found.push(...nested.errs, ...nested.unused);
    }
    const frame = new Map([...args.top()].map(([name, entry]) => [name, { ...entry }]));
    const checker = new Checker(new Scopes(frame));
    checker.body(r.body, new Set(namesRead([r.ref.path, r.key, r.value])));
    found.push(...checker.errs, ...checker.unused);
  }
  return found;
}

// The place of every node of `module` in source order (a literal's `with` modifiers after its term).
function positions(module) {
  const pos = new Map();
  const visit = (x) => {
    if (Array.isArray(x)) x.forEach(visit);
    else if (x !== null && typeof x === 'object') {
      if (typeof x.kind === 'string' && !pos.has(x)) pos.set(x, pos.size);
      for (const [k, v] of Object.entries(x)) if (!SKIP.has(k)) visit(v);
      visit(x.with);
    }
  };
  visit(module.rules);
  return pos;
}

const byText = (a, b) => (a < b ? -1 : a > b ? 1 : 0);

function moduleErrors(module) {
  const pos = positions(module);
  const found = module.rules.flatMap(checkRule);
  return found.sort((a, b) => (pos.get(a.node) ?? 0) - (pos.get(b.node) ?? 0) || byText(a.message, b.message));
}

/** The `declarations` stage over `program`: throws the rego_compile_error of each misused local. */
export function checkDeclarations(program) {
  const order = program.modules.map((m, i) => [`module-${i}.rego`, m]).sort((a, b) => byText(a[0], b[0])).map(([, m]) => m);
  checkArgs(order);
  const errors = order.flatMap(moduleErrors);
  if (errors.length === 0 && program.query.length > 0) {
    const checker = new Checker();
    checker.body(program.query, new Set());
    errors.push(...checker.errs, ...checker.unused);
  }
  if (errors.length > 0) throw compileErrors(errors.map((e) => ({ code: CODES.compile, message: e.message })));
}

defineStage('declarations', checkDeclarations);

// The core this leaf lands over checks some declarations itself, in its `modules` and `locals` stages, before this
// one, and may report another of them first than OPA does (`every x in xs { some x }`: OPA's `var x declared above`
// before `declared var x unused`; `x := 1; not x := 2`: the negated assignment first), as OPA's rewrite of locals
// finds them in one pass. When the core refuses a program with a declaration error, this stage's first error of
// that kind is thrown in its place; other refusals stand.
const DECLARATION = /^(var .+ (declared|assigned|referenced) above|arg .+ redeclared|declared var .+ unused|cannot assign vars inside negated expression)$/;
const FIRST = /^(var .+ (declared|assigned|referenced) above|arg .+ redeclared|cannot assign vars inside negated expression)$/;
const UNUSED = /^declared var .+ unused$/;
// Refusals of the core's that this stage decides alone: a name a `some … in` takes from its own domain (one that a
// comprehension there has is none it declares: `f(x) if some x in [x | x := 1]` reads the argument), a variable only a
// `with` target uses, a call of a local.
const DECIDED = /^(var .+ assigned before|arg .+ redeclared|declared var .+ unused|called function .+ shadowed)$/;

const firstMessage = (error) => error?.errors?.[0]?.message ?? '';

// OPA rewrites locals before it checks safety: the core's own safety check, in `modules`, refuses after them.
const coreUnsafe = (stage, error, program) => stage === 'modules' && error?.code === CODES.unsafeVar && program.tree !== null;

// A declaration error the core reports in `locals` or `modules`, which this stage's own first one replaces.
const coreDeclaration = (stage, error) => (stage === 'locals' || stage === 'modules') && error?.code === CODES.compile
  && DECLARATION.test(firstMessage(error));

// Whether this stage's error `ours` goes in place of the core's `theirs`: its first error of a kind OPA finds before
// the unused declarations, an unused declaration the core reports first too (OPA's first by the variables' names), or
// any that stands before the core's error, which this stage finds as well.
const replaces = (ours, theirs) => FIRST.test(firstMessage(ours)) || ours.errors.some((e) => e.message === firstMessage(theirs))
  || (UNUSED.test(firstMessage(ours)) && UNUSED.test(firstMessage(theirs)));

// OPA rewrites locals before it checks the rules for conflicts, which the core's `modules` stage does; a declaration
// nothing uses does not end its compile, and is left to the order of the places.
const coreConflict = (stage, error) => stage === 'modules' && error?.code === CODES.type && /^(conflicting rules .+ found|rule .+ conflicts with)/.test(firstMessage(error));

// Throws this stage's error over `program`, if it has one other than of an unused declaration.
function checkMisused(program) {
  try {
    checkDeclarations(program);
  } catch (ours) {
    if (!UNUSED.test(firstMessage(ours))) throw ours;
  }
}

// Whether this stage finds nothing wrong in `program`, refused in the core's `locals` stage for what is this one's to say.
function isDecided(stage, error, program) {
  if (stage !== 'locals' || !(error?.errors ?? []).every((e) => DECIDED.test(e.message))) return false;
  checkDeclarations(program);
  return true;
}

onStageError((stage, error, program) => {
  if (stage === 'modules') checkArgs(program.modules);
  if (coreConflict(stage, error)) checkMisused(program);
  if (isDecided(stage, error, program)) return true;
  if (coreUnsafe(stage, error, program)) {
    checkDeclarations(program);
    return false;
  }
  if (!coreDeclaration(stage, error)) return false;
  try {
    checkDeclarations(program);
  } catch (ours) {
    if (replaces(ours, error)) throw ours;
  }
  return false;
});
