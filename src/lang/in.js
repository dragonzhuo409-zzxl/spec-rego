// L023-in: Membership: `x in xs` and `k, v in xs` over arrays, objects, sets and other values.
//
// OPA writes both as calls of internal.member_2 / internal.member_3. As a body literal the call holds once
// per pair of the collection that its left side matches, binding unbound variables as it goes (`x in xs`
// iterates, which is what `some x in xs` declares); as a term it is the boolean of whether any pair matches,
// false included, and a collection that is no collection at all (a string, a number) simply holds no pair.
// An array's keys are its indices, an object's its keys, a set's each element is its own key and value.
// `x in xs` alone matches values only, never an object's keys.

import { evaluate, intercept, match } from '../core/eval.js';
import { num } from '../core/number.js';
import { defineSpecial, defineSyntax } from '../core/registry.js';
import { INFIX } from '../core/syntax.js';
import { isArray, isObject, isSet } from '../core/value.js';
import { SIMPLE_BUILTINS } from '../eval/eval/builtins.js';
import { makeBuiltinRef } from '../parser/expr.js';

// The evaluation core answers these two names inside itself as a stopgap until this leaf lands, and that
// stopgap leaves an object's pairs and the binding iteration undefined. Retiring the names hands the calls
// to the specials below (and, as terms, to the Call intercept).
SIMPLE_BUILTINS.delete('internal.member_2');
SIMPLE_BUILTINS.delete('internal.member_3');

function pairsOf(domain) {
  if (isArray(domain)) return domain.map((value, index) => [num(BigInt(index)), value]);
  if (isObject(domain)) return domain.entries();
  if (isSet(domain)) return domain.values().map((value) => [value, value]);
  return null;
}

function callOf(name, args, text) {
  return { kind: 'Call', text, fn: makeBuiltinRef(name), args, target: null, infix: 'in' };
}

// The `infix` table's `in` entry, called two ways: with the `in` token after the left term (`x in xs`), and
// with a comma after it where a comma may follow a term (`k, v in xs`); the second answers null, backing
// out to the core's mark, when no `in` follows the second term.
function parseIn(p, left, token) {
  if (token.value === ',') {
    const mark = p.mark();
    const second = p.parseTerm(INFIX.in.power + 1);
    if (!p.at('in')) {
      p.reset(mark);
      return null;
    }
    p.next();
    const right = p.parseTerm(INFIX.in.power + 1);
    let call = callOf('internal.member_3', [left, second, right], `${left.text}, ${second.text} in ${right.text}`);
    while (p.at('in')) {
      p.next();
      const outer = p.parseTerm(INFIX.in.power + 1);
      call = callOf('internal.member_2', [call, outer], `${call.text} in ${outer.text}`);
    }
    return call;
  }
  const right = p.parseTerm(INFIX.in.power + 1);
  return callOf('internal.member_2', [left, right], `${left.text} in ${right.text}`);
}

defineSyntax('infix', 'in', parseIn);

function* emit(value, outputTerm, env) {
  if (outputTerm === null) {
    yield [value, env];
    return;
  }
  for (const e of match(outputTerm, value, env)) yield [true, e];
}

// Every [holds, env] of a membership call: one true per pair the left side matches, or a single false
// when no pair matches. The domain is evaluated first, so an unbound variable on the left binds from it.
function* membership(name, args, env) {
  const arity = name === 'internal.member_3' ? 3 : 2;
  const hasOut = args.length === arity + 1;
  if (args.length !== arity && !hasOut) return;
  const terms = hasOut ? args.slice(0, arity) : args;
  const leftTerms = terms.slice(0, arity - 1);
  let any = false;
  for (const [domain, e] of evaluate(terms[arity - 1], env)) {
    const pairs = pairsOf(domain);
    if (pairs === null) continue;
    for (const pair of pairs) {
      const wanted = arity === 3 ? pair : [pair[1]];
      let envs = [e];
      for (let i = 0; i < leftTerms.length; i += 1) {
        envs = envs.flatMap((each) => [...match(leftTerms[i], wanted[i], each)]);
      }
      for (const matched of envs) {
        any = true;
        yield* emit(true, hasOut ? args[arity] : null, matched);
      }
    }
  }
  if (!any) yield* emit(false, hasOut ? args[arity] : null, env);
}

function special(name) {
  return function* evaluateMember(call, env) {
    for (const [holds, e] of membership(name, call.args, env)) {
      if (holds) yield e;
    }
  };
}

defineSpecial('internal.member_2', special('internal.member_2'));
defineSpecial('internal.member_3', special('internal.member_3'));

// As a term a membership call is its boolean, false included; the special above answers only the literal.
intercept('node', 'Call', (node, env, next) => {
  const name = node.target?.kind === 'builtin' ? node.target.name : null;
  if (name !== 'internal.member_2' && name !== 'internal.member_3') return next();
  return membership(name, node.args, env);
});
