// How a negated expression holds, `not expr`: once, exactly when the expression has no solution under the bindings around
// it, what OPA takes out of it evaluated first, outside (core/negation-lift.js), binding the variables of its refs there.
// In a module that imports the keyword (`future.keywords.not`, all of `future.keywords`, `rego.v2`) OPA evaluates all of
// it inside the negation instead, so that an undefined part makes it hold. The seed's core answers a negated call as never
// holding; this stands in front of it, for the leaves whose constructs hold negations.

import { walk } from './ast-walk.js';
import { afterStages } from './compile.js';
import { evalLiteral, evaluate, intercept } from './eval.js';
import { lifted } from './negation-lift.js';

const KEYWORD_IMPORTS = new Set(['future.keywords.not', 'future.keywords', 'rego.v2']);
const pathOf = ({ path }) => [path.head.name, ...path.path.map((seg) => seg.value)].join('.');

// The negated literals of a module that imports the keyword, and those of the query: OPA's compiler reads `==`
// differently in a query and in a module.
afterStages(({ modules, query }) => {
  for (const { imports, rules } of modules) {
    if (!(imports ?? []).some((entry) => KEYWORD_IMPORTS.has(pathOf(entry)))) continue;
    walk(rules, (node) => {
      if (node.negated === true) node.liftedInside = true;
    });
  }
  walk(query, (node) => {
    if (node.negated === true) node.inQuery = true;
  });
});

const rewritten = new WeakMap();

// The negated expression of `literal` as OPA evaluates it, kept by its term.
function liftedOf(literal) {
  if (!rewritten.has(literal.term)) rewritten.set(literal.term, lifted(literal.term, literal.inQuery === true));
  return rewritten.get(literal.term);
}

// The envs of the terms taken out, each bound to its variable, in order.
function* liftedEnvs(lifts, env, i = 0) {
  if (i === lifts.length) {
    yield env;
    return;
  }
  for (const [value, e] of evaluate(lifts[i].term, env)) yield* liftedEnvs(lifts, e.bind(lifts[i].name, value), i + 1);
}

function hasSolution(literal, env) {
  const solutions = evalLiteral(literal, env)[Symbol.iterator]();
  const found = !solutions.next().done;
  solutions.return?.();
  return found;
}

// `env` with what the evaluation `outside` of the terms taken out bound there (the variables of their refs), as OPA
// binds them in the body around the negation; the names given to the terms themselves are no part of it.
function withOutside(env, outside) {
  let out = env;
  for (const name of outside.names()) {
    if (!name.startsWith('$not') && env.lookup(name) === undefined) out = out.bind(name, outside.lookup(name));
  }
  return out;
}

/**
 * The envs under which the negated literal `literal` holds: once for each evaluation of what is taken out of its
 * expression under which the rest has no solution, with what that bound; where the module imports the keyword,
 * `env` once when no evaluation of it all has a solution.
 */
function* evalNot(literal, env) {
  const { term, lifts } = liftedOf(literal);
  const positive = { ...literal, term, negated: false };
  if (literal.liftedInside === true) {
    for (const e of liftedEnvs(lifts, env)) if (hasSolution(positive, e)) return;
    yield env;
    return;
  }
  for (const e of liftedEnvs(lifts, env)) if (!hasSolution(positive, e)) yield withOutside(env, e);
}

intercept('literal', 'Not', (literal, env, next) => (literal.kind === 'Expr' ? evalNot(literal, env) : next()));
