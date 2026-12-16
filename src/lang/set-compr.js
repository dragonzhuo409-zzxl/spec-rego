// L027-set-compr. The collection parser has read the head and the separator.
import { checkDeclarations } from '../compiler/modules/calls.js';
import { checkUnsafe } from '../compiler/modules/safety.js';
import { walk } from '../core/ast-walk.js';
import { afterStages } from '../core/compile.js';
import { compileErrors } from '../core/errors.js';
import { copyOf } from '../core/respell.js';
import { evalBody, evaluate } from '../core/eval.js';
import { defineNode, defineSyntax } from '../core/registry.js';
import { setOf } from '../core/value.js';
import { rewriteLocals } from './assign.js';
import { spellRefs } from './collections/keys.js';

// The module checks stop at a comprehension boundary. Apply them in the
// inner scope, with the enclosing bindings available as rule arguments.
function checkSet(node, outer, tree) {
  const errors = [];
  const body = copyOf(node.body);
  for (const { term } of body) {
    if (term?.target?.name !== 'assign') continue;
    // In x := x the right side can refer to an x captured from outside.
    walk([term.args[1]], (v) => {
      if (v.kind === 'Var' && outer.has(v.name)) v.name = '$' + v.name;
    });
  }
  checkDeclarations([], body, errors);
  if (errors.length) throw compileErrors(errors);
  const args = [...outer].map((name) => ({ kind: 'Var', name }));
  const head = { kind: 'Expr', term: node.term, with: [], negated: false };
  // A composite key can itself bind variables, e.g. pairs[[1, x]].
  const literals = copyOf([...node.body, head]);
  spellRefs(literals);
  const rule = { args, body: literals, ref: { path: [] } };
  checkUnsafe([{ rules: [rule] }], tree, [], errors);
  if (errors.length) throw compileErrors(errors);
}

function scope(roots, outer, tree) {
  const names = new Set(outer);
  const sets = [];
  walk(roots, (node) => {
    if (node.kind === 'SetCompr') {
      sets.push(node);
      return false;
    }
    if (node.kind === 'Var') names.add(node.name);
    return true;
  });
  for (const node of sets) {
    checkSet(node, names, tree);
    scope([...node.body, node.term], names, tree);
  }
  return sets;
}

// The assignment stage checks a copy. Scope actual declarations too, so
// := shadows a captured name while = still unifies. rewriteLocals handles
// all the nested comprehensions of a term together.
afterStages(({ modules, query, tree }) => {
  const bodies = [query, ...modules.flatMap((m) => m.rules.map((rule) => [rule]))];
  for (const roots of bodies) {
    const sets = scope(roots, [], tree);
    if (!sets.length) continue;
    const terms = sets.map((term) => ({ kind: 'Expr', term, negated: false, with: [] }));
    rewriteLocals({ modules: [], query: terms });
  }
});

function parseSet(p, term, open) {
  if (p.at('}')) p.fail('expected a comprehension body');
  const body = p.parseBody('}');
  return { kind: 'SetCompr', text: p.text(open), term, body };
}

function* members({ term, body }, env) {
  for (const local of evalBody(body, env)) {
    for (const [value] of evaluate(term, local)) yield value;
  }
}

function* evalSet(node, env) {
  // Each solution contributes values, but its bindings stay inside the braces.
  yield [setOf(members(node, env)), env];
}

defineSyntax('comprehension', 'set', parseSet);
defineNode('SetCompr', evalSet);
