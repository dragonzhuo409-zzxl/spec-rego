// L025-every: `every x in xs { … }` and `every k, v in xs { … }` (DESIGN.md "Leaves"), as OPA's parseEvery reads them:
// the key and the value are variables, the domain any term, the body required. The literal holds, once and binding
// nothing outside it, when the domain is an array, an object or a set and the body has a solution for every one of
// its members (the key an array's index, an object's key, a set's element). An undefined domain, or one of any other
// type, makes it fail; an empty collection makes it hold.

import { afterStages } from '../core/compile.js';
import { walk } from '../core/ast-walk.js';
import { CODES, compileErrors } from '../core/errors.js';
import { evalBody, evaluate, intercept } from '../core/eval.js';
import '../core/negation.js';
import { defineNode, defineSyntax } from '../core/registry.js';
import { INFIX } from '../core/syntax.js';
import { isArray, isObject, isSet } from '../core/value.js';
import { num } from '../core/number.js';
import { asWritten } from './every/names.js';
import './every/spell.js';

// Operands bind tighter than `in`: the landed parseTerm(min) keeps operators of power >= min.
const POWER = INFIX.in.power + 1;

// OPA negates no `every`: whichever leaf reads the `not` before it, `not every …` is a parse error.
const negated = (p, token) => p.tokens[p.tokens.indexOf(token) - 1]?.value === 'not';

function parseEvery(p, token) {
  if (negated(p, token)) p.fail('unexpected every keyword');
  if (p.peek() === token) p.next();
  let key = null;
  let value = p.parseTerm(POWER);
  if (p.accept(',')) {
    key = value;
    value = p.parseTerm(POWER);
  }
  if (!p.at('in')) p.fail('expected `x[, y] in xs { ... }` expression');
  p.next();
  const domain = p.parseTerm(POWER);
  if (key !== null && key.kind !== 'Var') p.fail('expected key to be a variable');
  if (value.kind !== 'Var') p.fail('expected value to be a variable');
  if (!p.at('{')) p.fail('missing body');
  p.next();
  if (p.at('}')) p.fail('found empty body');
  const body = p.parseBody('}');
  return { kind: 'Every', text: p.text(token), negated: false, with: [], key, value, domain, body };
}

// [key, element] of each member of a collection, in OPA's order.
function members(collection) {
  if (isArray(collection)) return collection.map((x, i) => [num(i), x]);
  if (isSet(collection)) return collection.values().map((x) => [x, x]);
  return collection.entries();
}

// Whether the body of `every` has a solution under `env` with the key and the value bound to one member. They are
// new locals of the body, as OPA rewrites them: a variable of the same name around the literal is shadowed, never
// compared.
function holdsFor(every, [k, v], env) {
  const keyed = every.key === null ? env : env.bind(every.key.name, k);
  const it = evalBody(every.body, keyed.bind(every.value.name, v))[Symbol.iterator]();
  const found = !it.next().done;
  it.return?.();
  return found;
}

function* evalEvery(every, env) {
  for (const [collection, e] of evaluate(every.domain, env)) {
    if (!isArray(collection) && !isObject(collection) && !isSet(collection)) continue;
    if (members(collection).every((m) => holdsFor(every, m, e))) yield e;
  }
}

defineSyntax('literal', 'every', parseEvery);
defineNode('Every', evalEvery);

// The core this leaf lands over runs `every` itself; this stands in front of it.
intercept('literal', 'Every', (literal, env) => evalEvery(literal, env));

const isAssign = (t) => t.kind === 'Call' && t.target?.kind === 'builtin' && t.target.name === 'assign';

function assignedVars(term, out) {
  if (term.kind === 'Var') out.push(term.name);
  else if (term.kind === 'ArrayTerm') for (const item of term.items) assignedVars(item, out);
  else if (term.kind === 'ObjectTerm') for (const [, value] of term.entries) assignedVars(value, out);
  return out;
}

// `every x in xs { x := 2 }`: the body may not declare the key or the value again (OPA's rewrite of locals).
function redeclared(program) {
  let found = null;
  walk([...program.modules, ...program.query], (node) => {
    if (found !== null) return false;
    if (node.kind !== 'Every') return true;
    const own = new Set([node.key?.name, node.value.name].filter((n) => n !== undefined && !n.startsWith('_')));
    for (const literal of node.body) {
      const term = literal.kind === 'Expr' ? literal.term : null;
      const name = term !== null && isAssign(term) ? assignedVars(term.args[0], []).find((n) => own.has(n)) : undefined;
      if (name !== undefined) {
        found = name;
        return false;
      }
    }
    return true;
  });
  return found;
}

afterStages((program) => {
  const name = redeclared(program);
  if (name !== null) throw compileErrors([{ code: CODES.compile, message: `var ${asWritten(name)} declared above` }]);
});
