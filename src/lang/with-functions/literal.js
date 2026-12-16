import { mapChildren } from '../../core/ast.js';
import { evalLiteral } from '../../core/eval.js';
import { landedNode } from '../../core/landed.js';
import { hookOf } from '../../core/registry.js';
import { iteratingCapture, replacementFunction } from './compile.js';
import { arityOf, constant, functionOf, isVirtualValue } from './targets.js';
import { argumentValues, replacementValues } from './values.js';

function* pairsFor({ target, value, fn }, env) {
  const tree = env.ctx.program.tree;
  if (fn !== undefined) {
    const replacement = replacementFunction(value, tree);
    if (replacement) {
      yield [{ kind: 'function', term: value, target: replacement }, env];
      return;
    }
    if (isVirtualValue(value, tree) && (fn.kind === 'builtin' || arityOf(fn, tree) > 0)) {
      yield [{ kind: 'virtual', term: value }, env];
      return;
    }
  }
  for (const [result, bound] of replacementValues(value, env)) {
    yield [fn ? { kind: 'value', value: result } : { target, value: constant(result) }, bound];
  }
}

// Read RHS values under the caller's context. Carry installed replacements separately until the literal runs.
function* alternatives(modifiers, env, ctx, docs, index = 0) {
  if (index === modifiers.length) {
    yield [env.withContext(ctx), docs];
    return;
  }
  const modifier = modifiers[index];
  for (const [replacement, bound] of pairsFor(modifier, env)) {
    if (modifier.fn === undefined) yield* alternatives(modifiers, bound, ctx, [...docs, replacement], index + 1);
    else {
      const overrides = hookOf('with-function')(modifier.fn, replacement, ctx);
      yield* alternatives(modifiers, bound, ctx.derive({ overrides }), docs, index + 1);
    }
  }
}

function liftedForNegation(literal) {
  if (literal.kind !== 'Expr') return [];
  const args = [];
  function visit(term, isOperand) {
    if (isOperand && (term.kind === 'Call' || term.kind === 'Ref' || term.kind.endsWith('Compr'))) args.push(term);
    else if (term.kind === 'Call') term.args.forEach((arg) => visit(arg, term.target?.name !== 'eq'));
    else if (!term.kind.endsWith('Compr')) mapChildren(term, (child) => visit(child, true));
    return term;
  }
  visit(literal.term, false);
  return args;
}

function* negated(literal, env) {
  const terms = liftedForNegation(literal);
  for (const [values, bound] of argumentValues(terms, env, replacementValues)) {
    const lifted = new Map(terms.map((term, i) => [term, constant(values[i])]));
    const plug = (node) => lifted.get(node) ?? mapChildren(node, plug);
    const answers = evalLiteral(plug({ ...literal, negated: false }), bound)[Symbol.iterator]();
    if (answers.next().done) yield bound;
    else answers.return?.();
  }
}

function* runWith(literal, env, modifiers) {
  const capture = iteratingCapture(literal);
  for (const [scoped, documents] of alternatives(modifiers, env, env.ctx, [])) {
    const inner = { ...literal, with: documents };
    const useFallback = inner.negated && documents.length === 0 && landedNode('Not') === undefined;
    const results = useFallback ? negated(inner, scoped) : evalLiteral(inner, scoped);
    for (const result of results) {
      if (capture === undefined || result.lookup(capture) !== false) yield result.withContext(env.ctx);
    }
  }
}

export function interceptWith(literal, env, next) {
  const tree = env.ctx.program.tree;
  const modifiers = literal.with.map((modifier) => ({ ...modifier, fn: functionOf(modifier.target, tree) }));
  return modifiers.some(({ fn }) => fn !== undefined) ? runWith(literal, env, modifiers) : next();
}
