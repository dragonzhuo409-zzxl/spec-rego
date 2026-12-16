// L028-object-compr: Object comprehensions `{k: v | body}` and their key conflict. Its row is in DESIGN.md "Leaves".
//
// OPA (topdown/eval.go biunifyComprehensionObject) runs the body as a closure over the bindings around it and, for
// each solution, inserts the head's key and value: a key already there with another value is the conflict error
// `object keys must be unique` (eval_conflict_error, no location); an equal value replaces it under the first key's
// spelling. Before that the compiler (rewriteComprehensionTerms) moves a key or value that needs evaluation, one
// holding a ref, a call or a comprehension, to the end of the body, the key before the value; so those run first, in
// that order, and a plain key or value is read last, under the bindings they made (`{k: input.o[k] | true}`). The
// locals the body declares (rewriteLocalVars: `:=` targets, `some` and `some … in` variables) are the
// comprehension's own, so the body runs with no outer binding of them.

import { Env } from '../core/env.js';
import { CODES, regoError } from '../core/errors.js';
import { evalBody, evaluate } from '../core/eval.js';
import { defineNode, defineSyntax } from '../core/registry.js';
import { equal, keyOf, objectOf } from '../core/value.js';
import { needsEval } from './object-compr/safety.js';

// The terms a body literal declares as locals: a `:=` target, the variables of `some`, a `some … in` key and value.
function declarations(literal) {
  if (literal.kind === 'Some') return literal.vars;
  if (literal.kind === 'SomeIn') return [literal.key, literal.value].filter(Boolean);
  const { term } = literal;
  const assigns = literal.kind === 'Expr' && term.kind === 'Call' && (term.infix === ':=' || term.target?.name === 'assign');
  return assigns ? [term.args[0]] : [];
}

// The variable names under the patterns `terms` (an object pattern's values, never its keys).
function patternNames(terms) {
  const names = new Set();
  const visit = (t) => {
    if (t.kind === 'Var') names.add(t.name);
    (t.items ?? []).forEach(visit);
    (t.entries ?? []).forEach((pair) => visit(pair[1]));
  };
  terms.forEach(visit);
  return names;
}

function bodyEnv(node, env) {
  const own = patternNames(node.body.flatMap(declarations));
  const outer = env.names();
  if (!outer.some((name) => own.has(name))) return env;
  return outer.filter((name) => !own.has(name)).reverse().reduce((acc, name) => acc.bind(name, env.lookup(name)), Env.of(env.ctx));
}

// Every [key, value] of the head under `env`, its parts evaluated in OPA's order.
function* headPairs(node, env) {
  const parts = [node.key, node.value];
  const order = [...parts.filter(needsEval), ...parts.filter((t) => !needsEval(t))];
  function* run(i, e, got) {
    if (i === order.length) {
      yield [got.get(node.key), got.get(node.value)];
      return;
    }
    for (const [v, e2] of evaluate(order[i], e)) yield* run(i + 1, e2, new Map(got).set(order[i], v));
  }
  yield* run(0, env, new Map());
}

defineSyntax('comprehension', 'object', (p, [key, value], open) => {
  const body = p.parseBody('}');
  if (body.length === 0) p.fail('object comprehension needs a body');
  return { kind: 'ObjectCompr', text: p.text(open), key, value, body };
});

defineNode('ObjectCompr', function* objectComprehension(node, env) {
  const seen = new Map();
  for (const solution of evalBody(node.body, bodyEnv(node, env))) {
    for (const [k, v] of headPairs(node, solution)) {
      const id = keyOf(k);
      const had = seen.get(id);
      if (had !== undefined && !equal(had[1], v)) throw regoError(CODES.evalConflict, 'object keys must be unique');
      seen.set(id, [had?.[0] ?? k, v]);
    }
  }
  yield [objectOf(seen.values()), env];
});
