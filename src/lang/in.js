// L023-in: Membership: `x in xs` and `k, v in xs` over arrays, objects, sets and other values.
import { afterStages, onStageError } from '../core/compile.js';
import { CODES, compileErrors } from '../core/errors.js';
import { evalLiteral, evaluate, intercept, match } from '../core/eval.js';
import { isInteger, num } from '../core/number.js';
import { defineSpecial, defineSyntax } from '../core/registry.js';
import { copyOf, spelling } from '../core/respell.js';
import { INFIX } from '../core/syntax.js';
import { equal, isArray, isNumber, isObject, isSet } from '../core/value.js';
import { rewriteChildren, walk } from '../core/ast-walk.js';
import { checkUnsafe } from '../compiler/modules/safety.js';
import { SIMPLE_BUILTINS } from '../eval/eval/builtins.js';
import { makeBuiltinRef } from '../parser/expr.js';

// The evaluation core answers these two names inside itself as a stopgap until this leaf lands, and that
// stopgap leaves an object's pairs and the binding iteration undefined. Retiring the names hands the calls
SIMPLE_BUILTINS.delete('internal.member_2');
SIMPLE_BUILTINS.delete('internal.member_3');

function pairsOf(domain) {
  if (isArray(domain)) return domain.map((value, index) => [num(BigInt(index)), value]);
  if (isObject(domain)) return domain.entries();
  if (isSet(domain)) return domain.values().map((value) => [value, value]);
  return null;
}

const callOf = (name, args, text) => ({ kind: 'Call', text, fn: makeBuiltinRef(name), args, target: null, infix: 'in' });

// The `infix` table's `in` entry, called two ways: with the `in` token after the left term (`x in xs`), and
// with a comma after it where a comma may follow a term (`k, v in xs`); the second answers null, backing
function parseIn(p, left, token) {
  if (token.value === ',') {
    if (left.kind === 'Call' && left.infix === 'in') return null;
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

const PATTERNS = new Set(['Var', 'ArrayTerm', 'ObjectTerm']);
const COMPOSITES = new Set(['ArrayTerm', 'ObjectTerm', 'SetTerm']);

// The terms inside the pattern `term` to evaluate before it can match, in order: a ref, a call or a set
// standing where a pattern may not, an object's key among them. OPA lifts each to an assignment of its own
function dynamicParts(term, out) {
  const parts = term.kind === 'ObjectTerm' ? term.entries.flat() : term.items ?? [];
  for (const part of parts) {
    if (COMPOSITES.has(part.kind)) dynamicParts(part, out);
    else if (part.kind !== 'Var' && part.kind !== 'Scalar') out.push(part);
  }
  return out;
}

// `term` with each dynamic part replaced by the value `known` holds for it.
function plugged(term, known) {
  if (known.has(term)) return { kind: 'Scalar', text: term.text, value: known.get(term) };
  if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') {
    return { ...term, items: term.items.map((item) => plugged(item, known)) };
  }
  if (term.kind === 'ObjectTerm') {
    return { ...term, entries: term.entries.map(([k, v]) => [plugged(k, known), plugged(v, known)]) };
  }
  return term;
}

function* plugParts(term, parts, index, env, known) {
  if (index === parts.length) {
    yield [{ pattern: plugged(term, known) }, env];
    return;
  }
  for (const [value, e] of evaluate(parts[index], env)) {
    known.set(parts[index], value);
    yield* plugParts(term, parts, index + 1, e, known);
  }
}

// One left term readied for matching: a pattern with its dynamic parts evaluated, or the value of a term
// that is no pattern, each with the env its evaluation bound.
function* prepared(term, env) {
  if (PATTERNS.has(term.kind) && hasVariable(term)) yield* plugParts(term, dynamicParts(term, []), 0, env, new Map());
  else for (const [value, e] of evaluate(term, env)) yield [{ value }, e];
}

function* emit(value, outputTerm, env) {
  if (outputTerm === null) yield [value, env];
  else for (const e of match(outputTerm, value, env)) yield [true, e];
}

const matchPrepared = (prep, value, env) => (prep.pattern !== undefined
  ? match(prep.pattern, value, env)
  : equal(prep.value, value) ? [env] : []);

// Every [holds, env] of a membership: one true per pair the left side matches, or a single false.
// An array key indexes only as OPA's Get reads it: integer value, no exponent (`1e0` does not).
function* overPairs(preps, pairs, env, outputTerm, arrayDomain) {
  let any = false;
  const key = preps.length === 2 ? preps[0].value : undefined;
  if (arrayDomain && isNumber(key) && (/[eE]/.test(key.text) || !isInteger(key))) pairs = null;
  if (pairs !== null) {
    for (const pair of pairs) {
      const wanted = preps.length === 2 ? pair : [pair[1]];
      let envs = [env];
      for (let i = 0; i < preps.length; i += 1) {
        envs = envs.flatMap((each) => [...matchPrepared(preps[i], wanted[i], each)]);
      }
      for (const matched of envs) {
        any = true;
        yield* emit(true, outputTerm, matched);
      }
    }
  }
  if (!any) yield* emit(false, outputTerm, env);
}

function* membershipFrom(leftTerms, index, domainTerm, outputTerm, env, preps) {
  if (index === leftTerms.length) {
    for (const [domain, e] of evaluate(domainTerm, env)) {
      yield* overPairs(preps, pairsOf(domain), e, outputTerm, isArray(domain));
    }
    return;
  }
  for (const [prep, e] of prepared(leftTerms[index], env)) {
    yield* membershipFrom(leftTerms, index + 1, domainTerm, outputTerm, e, [...preps, prep]);
  }
}

function membership(name, args, env) {
  const arity = name === 'internal.member_3' ? 3 : 2;
  if (args.length !== arity && args.length !== arity + 1) return [];
  const outputTerm = args.length === arity + 1 ? args[arity] : null;
  return membershipFrom(args.slice(0, arity - 1), 0, args[arity - 1], outputTerm, env, []);
}

const special = (name) => function* evaluateMember(call, env) {
  for (const [holds, e] of membership(name, call.args, env)) if (holds) yield e;
};

defineSpecial('internal.member_2', special('internal.member_2'));
defineSpecial('internal.member_3', special('internal.member_3'));

intercept('node', 'Call', (node, env, next) => {
  const name = node.target?.kind === 'builtin' ? node.target.name : null;
  if (name !== 'internal.member_2' && name !== 'internal.member_3') return next();
  return membership(name, node.args, env);
});

const isMember = (node) => node.kind === 'Call' && node.target?.kind === 'builtin'
  && (node.target.name === 'internal.member_2' || node.target.name === 'internal.member_3');

function containsMember(term) {
  let found = false;
  walk([term], (node) => {
    if (isMember(node)) found = true;
    return !found;
  });
  return found;
}

// `not` over a membership: it holds when the membership does not, undefined included, and binds nothing.
// The core's own negation answers no call at all until the not leaf lands, so a negated literal holding a
intercept('literal', 'Not', function* negateMember(literal, env, next) {
  if (literal.kind !== 'Expr' || !containsMember(literal.term)) {
    yield* next();
    return;
  }
  const inner = evalLiteral({ ...literal, negated: false }, env)[Symbol.iterator]();
  const holds = !inner.next().done;
  inner.return?.();
  if (!holds) yield env;
});

// A query whose one expression is a ground membership shows its boolean, false included, as OPA's capture
// rewrite does for a call given no output. The query reader leaves a special call uncaptured, so the call
function hasVariable(node) {
  if (Array.isArray(node)) return node.some(hasVariable);
  if (node === null || typeof node !== 'object' || typeof node.kind !== 'string') return false;
  if (node.kind === 'Var') return node.name !== 'data' && node.name !== 'input';
  return Object.entries(node).some(([field, value]) => field !== 'fn' && field !== 'target' && hasVariable(value));
}

afterStages(({ query }) => {
  if (query.length !== 1) return;
  const [literal] = query;
  if (literal.kind !== 'Expr' || literal.negated || !isMember(literal.term)) return;
  const arity = literal.term.target.name === 'internal.member_3' ? 3 : 2;
  if (literal.term.args.length !== arity || hasVariable(literal.term.args)) return;
  literal.term = {
    kind: 'Call',
    text: literal.text,
    fn: makeBuiltinRef('equal'),
    args: [literal.term, { kind: 'Scalar', text: 'true', value: true }],
    target: { kind: 'builtin', name: 'equal' },
    infix: '==',
  };
});

// How a membership is spelled for the compile checks that run before this leaf's construct is known to
// them (core/respell.js): the safety check reads a call's arguments as needing values, so `x in xs` calls
const NULL_TERM = { kind: 'Scalar', text: 'null', value: null };

// The pattern `term` holds, as a term of its variables alone; its non-pattern parts go to `required`.
function skeletonOf(term, required) {
  if (term.kind === 'Var') return term;
  if (term.kind === 'ArrayTerm') return { ...term, items: term.items.map((item) => skeletonOf(item, required)) };
  if (term.kind === 'ObjectTerm') {
    return {
      ...term,
      entries: term.entries.map(([key, value]) => {
        required.push(key);
        return [NULL_TERM, skeletonOf(value, required)];
      }),
    };
  }
  required.push(term);
  return NULL_TERM;
}

// The parts of a membership call `args` (already spelled) a check must read: the pattern skeleton of each
// left term and of an output term, and the terms that need values before the call.
function memberParts(args, arity) {
  const required = [];
  const skeletons = args.slice(0, arity - 1).map((term) => skeletonOf(term, required));
  if (args.length === arity + 1) skeletons.push(skeletonOf(args[arity], required));
  return { skeletons, required: [args[arity - 1], ...required] };
}

const arityOf = (node) => (node.target.name === 'internal.member_3' ? 3 : 2);
const spelledArgs = (node) => node.args.length === arityOf(node) || node.args.length === arityOf(node) + 1;

// A membership inside `not`, spelled as the array of the terms that must have values.
function spellNegated(node) {
  if (isMember(node) && spelledArgs(node)) {
    const { skeletons, required } = memberParts(node.args.map(spellNegated), arityOf(node));
    return { kind: 'ArrayTerm', text: node.text, items: [...skeletons, ...required] };
  }
  const out = { ...node };
  rewriteChildren(out, spellNegated);
  return out;
}

function spellNode(node, negated) {
  if (node.kind === 'Expr' && node.negated && containsMember(node.term)) {
    const withs = node.with.map(({ target, value }) => ({ target, value: spellNode(value, false) }));
    return { ...node, negated: false, term: spellNegated(node.term), with: withs };
  }
  if (isMember(node) && spelledArgs(node)) {
    const args = node.args.map((arg) => spellNode(arg, negated));
    if (negated) return { ...node, args };
    const { skeletons, required } = memberParts(args, arityOf(node));
    const target = skeletons.length === 1 ? skeletons[0] : { kind: 'ArrayTerm', text: node.text, items: skeletons };
    const source = required.length === 1 ? required[0] : { kind: 'ArrayTerm', text: node.text, items: required };
    return {
      kind: 'Call', text: node.text, fn: makeBuiltinRef('assign'), args: [target, source],
      target: { kind: 'builtin', name: 'assign' }, infix: ':=',
    };
  }
  const out = { ...node };
  if (Array.isArray(out.with)) {
    out.with = out.with.map(({ target, value }) => ({ target, value: spellNode(value, false) }));
  }
  rewriteChildren(out, (child) => spellNode(child, negated || node.negated === true));
  return out;
}

function spellProgram(program) {
  program.modules = program.modules.map((mod) => spellNode(mod, false));
  program.query = program.query.map((literal) => spellNode(literal, false));
}

spelling(spellProgram);

// When the safety check still refuses a program holding a membership, its error names a variable the
// membership binds (`x in [1]; y > 1` is refused for `x`, where OPA refuses it for `y`): the refusal of
onStageError((stage, error, program) => {
  if ((stage !== 'modules' && stage !== 'safety') || error?.code !== CODES.unsafeVar || program.tree === null) return false;
  if (![...program.modules, ...program.query].some((node) => containsMember(node))) return false;
  const copy = { modules: copyOf(program.modules), query: copyOf(program.query), tree: program.tree };
  spellProgram(copy);
  const errors = [];
  checkUnsafe(copy.modules, copy.tree, copy.query, errors);
  if (errors.length === 0) return true;
  throw compileErrors(errors.map(({ code, message }) => (
    { code, message: message.replace(/^var _\$\d+ /, 'var _ ') })));
});
