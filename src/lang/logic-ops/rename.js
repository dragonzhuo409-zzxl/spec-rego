// Renaming the shadowing declarations of explicit operand bodies, and the last pass (see ../logic-ops.js).

import { afterStages } from '../../core/compile.js';
import { CODES, compileErrors, regoError } from '../../core/errors.js';
import { checkBody, checkTerm, patternVars } from './check.js';

let freshCount = 0;
const freshName = () => `__l037_${freshCount++}__`;

function renameTerm(term, active) {
  if (!term || typeof term !== 'object') return;
  switch (term.kind) {
    case 'Var':
      if (active.has(term.name)) term.name = active.get(term.name);
      return;
    case 'Ref':
      if (term.head.kind === 'Var') {
        if (active.has(term.head.name)) term.head.name = active.get(term.head.name);
      } else renameTerm(term.head, active);
      term.path.forEach((seg) => renameTerm(seg, active));
      return;
    case 'Call':
      term.fn.path.forEach((seg) => renameTerm(seg, active));
      term.args.forEach((arg) => renameTerm(arg, active));
      return;
    case 'ArrayTerm':
    case 'SetTerm':
      term.items.forEach((item) => renameTerm(item, active));
      return;
    case 'ObjectTerm':
      term.entries.forEach(([k, v]) => { renameTerm(k, active); renameTerm(v, active); });
      return;
    case 'ArrayCompr':
    case 'SetCompr':
    case 'ObjectCompr': {
      const inner = renameBody(term.body, active, true);
      if (term.kind === 'ObjectCompr') {
        renameTerm(term.key, inner);
        renameTerm(term.value, inner);
      } else renameTerm(term.term, inner);
      return;
    }
    case 'Template':
      term.parts.forEach((part) => { if (typeof part !== 'string') renameTerm(part, active); });
      return;
    default:
      return;
  }
}

/**
 * `body` with its shadowing declarations renamed, given the renamed variables in scope around it (`active`, source
 * name to fresh name). `scoped` is an explicit operand, comprehension or `every` body, whose declarations are
 * renamed; a rule, query or implicit operand body keeps its names and only stops a renamed outer name at its own
 * declaration. Answers the renamed variables in scope at the body's end.
 */
function renameEvery(lit, local, declared) {
  renameTerm(lit.domain, local);
  const inner = new Map(local);
  const vars = [...(lit.key ? patternVars(lit.key) : []), ...patternVars(lit.value)];
  for (const v of vars) {
    if (!inner.has(v.name) || !declared.has(v.name)) inner.set(v.name, freshName());
    v.name = inner.get(v.text ?? v.name) ?? v.name;
  }
  renameBody(lit.body, inner, true, new Set(vars.map((v) => v.text)));
}

function renameBody(body, active, scoped, predeclared = new Set()) {
  const local = new Map(active);
  const declared = new Set(predeclared);
  const declare = (v) => {
    const source = v.name;
    if (scoped) {
      if (!declared.has(source)) {
        local.set(source, freshName());
        declared.add(source);
      }
      v.name = local.get(source);
    } else {
      local.delete(source);
      declared.add(source);
    }
  };
  for (const lit of body) {
    for (const mod of lit.with ?? []) {
      mod.target.path.forEach((seg) => renameTerm(seg, local));
      renameTerm(mod.value, local);
    }
    if (lit.kind === 'And' || lit.kind === 'Or') {
      renameBody(lit.left, local, lit.explicitLeft !== false);
      renameBody(lit.right, local, lit.explicitRight !== false);
    } else if (lit.kind === 'Every') {
      renameEvery(lit, local, declared);
    } else if (lit.kind === 'SomeIn') {
      renameTerm(lit.domain, local);
      if (lit.key) patternVars(lit.key).forEach(declare);
      patternVars(lit.value).forEach(declare);
    } else if (lit.kind === 'Some') {
      lit.vars.forEach(declare);
    } else if (lit.kind === 'Expr') {
      const term = lit.term;
      if (term.kind === 'Call' && term.target?.kind === 'builtin' && term.target.name === 'assign'
        && term.args.length === 2) {
        renameTerm(term.args[1], local);
        patternVars(term.args[0]).forEach(declare);
      } else renameTerm(term, local);
    }
  }
  return local;
}

// A variable named by a word the module enables is OPA's parse error, wherever it stands but as a call's name.
function checkLogicNames(node, logic) {
  if (!node || typeof node !== 'object') return;
  if (Array.isArray(node)) {
    node.forEach((item) => checkLogicNames(item, logic));
    return;
  }
  if (node.kind === 'Var' && logic.has(node.name)) {
    throw regoError(CODES.parse, `unexpected ${node.name} keyword`);
  }
  for (const [field, value] of Object.entries(node)) {
    if (node.kind === 'Call' && field === 'fn') {
      checkLogicNames(value?.path, logic);
    } else checkLogicNames(value, logic);
  }
}

afterStages((program) => {
  freshCount = 0;
  for (const mod of program.modules) {
    const logic = new Set(mod.logic ?? []);
    const visit = (rule, args) => {
      if (rule.args === null && logic.has(rule.ref.head.name)) {
        throw regoError(CODES.parse, `${rule.ref.head.name} keyword cannot be used for rule name`);
      }
      checkLogicNames([rule.args, rule.body, rule.ref.path, rule.key, rule.value], logic);
      renameBody(rule.body, new Map(), false);
      for (const seg of rule.ref.path) renameTerm(seg, new Map());
      if (rule.key) renameTerm(rule.key, new Map());
      if (rule.value) renameTerm(rule.value, new Map());
      const produced = new Set();
      for (const arg of args ?? []) patternVars(arg).forEach((v) => produced.add(v.name));
      const checked = checkBody(rule.body, produced, program);
      for (const seg of rule.ref.path) checkTerm(seg, checked.bound, program, false, checked.operandBound);
      if (rule.key) checkTerm(rule.key, checked.bound, program, false, checked.operandBound);
      if (rule.value) checkTerm(rule.value, checked.bound, program, false, checked.operandBound);
      if (rule.else) visit(rule.else, args);
    };
    for (const rule of mod.rules) visit(rule, rule.args);
  }
  renameBody(program.query, new Map(), false);
  try {
    checkBody(program.query, new Set(), program);
  } catch (err) {
    const word = err?.code === CODES.unsafeVar && /^var (and|or) is unsafe$/.exec(err.message)?.[1];
    if (!word) throw err;
    throw compileErrors([
      { code: CODES.unsafeVar, message: `var ${word} is unsafe (hint: \`import future.keywords.${word}\` to import a future keyword)` },
      { code: CODES.unsafeVar, message: 'var _ is unsafe' },
    ]);
  }
});
