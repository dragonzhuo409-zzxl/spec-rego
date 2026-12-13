// L021-not: Negation: `not expr`, undefined as true (DESIGN.md "Leaves" and "Evaluation").
//
// A negated literal holds exactly once, with the bindings it was given unchanged, when its inner literal holds
// for no environment at all: the expression is undefined, or every value it takes is `false`. Bindings the inner
// literal makes while being tried never leak out. A builtin error inside is the expression being undefined when
// builtin errors are not strict (the error is set aside, as the evaluation core sets its own aside), and stops
// the query when they are; every other error of OPA's (a rule conflict, a `with` merge) passes straight through,
// as does a compile error, which the stages raise before evaluation: a variable of a negated expression that
// nothing outside it binds is unsafe, and `not x := …` is refused by the locals stage.
//
// The forms are `not expr` (an `Expr` literal with `negated` set, which is how the stages read it), the explicit
// body `not { … }` (a negated `And` of the body's literals, a scope of its own, so enumeration and `:=` are
// allowed inside it), and the grouping `not (a and b)` / `not (a or b)`. `not.foo` is no negation at all: a
// keyword before a `.` is a ref segment, as the parser core reads every other keyword there.

import { afterStages } from '../core/compile.js';
import { CODES, RegoError } from '../core/errors.js';
import { evalBody, evalLiteral, intercept } from '../core/eval.js';
import { defineNode, defineSyntax } from '../core/registry.js';
import { spelling } from '../core/respell.js';
import { ASSIGN, UNIFY } from '../core/syntax.js';
import { makeBuiltinRef, tryCommaIn } from '../parser/expr.js';
import { checkNegatedBodies, reorderProgram } from './not/reorder.js';

// One plain expression literal at the parser's place: a term (a `k, v in xs` included), then an `=` or `:=`
// and a second term when either follows, as the parser core reads a literal of no leaf's.
function parseExpr(p, start) {
  let term = tryCommaIn(p, p.parseTerm(0));
  if (p.at('=') || p.at(':=')) {
    const op = p.next();
    const right = p.parseTerm(0);
    const fn = makeBuiltinRef(op.value === ':=' ? ASSIGN : UNIFY);
    term = { kind: 'Call', text: p.text(start), fn, args: [term, right], target: null, infix: op.value };
  }
  return { kind: 'Expr', text: p.text(start), term, negated: false, with: [] };
}

// One literal of a negated body, with any `and` / `or` after it folded in (`and` binding tighter). The words
// are read here, inside a negation, whether or not the module enabled them for the body around it: the parser
// core would hand them to the logic leaf, whose grouping this is not. Its enabling is set aside for the one
// literal and restored, so a nested body reads as it did.
function parseLogic(p) {
  return foldLogic(p, parseLogicOperand(p));
}

// Any `and` / `or` after `left`, folded in left to right.
function foldLogic(p, left) {
  const next = p.peek();
  if (next.type !== 'ident' || (next.value !== 'and' && next.value !== 'or')) return left;
  const word = p.next();
  const right = word.value === 'or' ? parseLogic(p) : parseAndOperand(p);
  const node = {
    kind: word.value === 'and' ? 'And' : 'Or',
    text: `${left.text} ${word.value} ${right.text}`,
    left: [left], right: [right], explicitLeft: false, explicitRight: false, negated: false, with: [],
  };
  return word.value === 'and' ? foldLogic(p, node) : node;
}

// The right side of an `and`: one literal, and a further `and` of its own, but no `or` (that binds looser).
function parseAndOperand(p) {
  const left = parseLogicOperand(p);
  const next = p.peek();
  if (next.type !== 'ident' || next.value !== 'and') return left;
  p.next();
  const right = parseAndOperand(p);
  return {
    kind: 'And', text: `${left.text} and ${right.text}`, left: [left], right: [right],
    explicitLeft: false, explicitRight: false, negated: false, with: [],
  };
}

// One literal with the module's `and` / `or` enabling set aside, as parseLogic above explains.
function parseLogicOperand(p) {
  const enabled = [...p.logic];
  p.logic.clear();
  try {
    return p.parseLiteral();
  } finally {
    for (const word of enabled) p.logic.add(word);
  }
}

// The literals of a negated body up to `close` (consumed), separated as a body's are.
function parseBody(p, close) {
  const literals = [];
  if (p.accept(close)) return literals;
  for (;;) {
    literals.push(parseLogic(p));
    if (p.at(close)) break;
    if (p.accept(';')) {
      if (p.at(close)) p.fail('unexpected trailing semicolon');
    } else if (!p.peek().nl) {
      p.fail('expected ";" or newline between expressions');
    }
  }
  p.expect(close);
  return literals;
}

// `not { … }`: the explicit body, or null when the braces are a set or an object term after all (`not {1, 2}`,
// `not {"a": 1}`), which the caller then reads as the expression it is.
function parseBraced(p, start) {
  const mark = p.mark();
  try {
    p.next();
    const body = parseBody(p, '}');
    return {
      kind: 'And', text: p.text(start), left: body, right: [],
      explicitLeft: true, explicitRight: true, negated: true, with: [],
    };
  } catch (err) {
    if (err?.code !== CODES.parse) throw err;
    p.reset(mark);
    return null;
  }
}

// `not (a or b)`: a parenthesised grouping, or null when the parentheses hold one plain expression, which the
// caller reads as such (so `not (x := 1)` is still the refused negated assignment).
function parseGrouped(p, start) {
  const mark = p.mark();
  try {
    p.next();
    const inner = parseLogic(p);
    if ((inner.kind !== 'And' && inner.kind !== 'Or') || !p.at(')')) {
      p.reset(mark);
      return null;
    }
    p.next();
    return { ...inner, text: p.text(start), negated: true };
  } catch (err) {
    if (err?.code !== CODES.parse) throw err;
    p.reset(mark);
    return null;
  }
}

function parseNot(p, token) {
  const next = p.peek();
  if (next.value === '.' && next.start === token.end) {
    // `not.foo`: the keyword is a ref's head. Step back over it and read the plain literal it starts.
    const mark = p.mark();
    p.reset({ ...mark, pos: mark.pos - 1 });
    return parseExpr(p, token);
  }
  if (next.value === '{') {
    const braced = parseBraced(p, token);
    if (braced !== null) return braced;
  } else if (next.value === '(') {
    const grouped = parseGrouped(p, token);
    if (grouped !== null) return grouped;
  }
  return { ...parseExpr(p, token), negated: true, text: p.text(token) };
}

defineSyntax('literal', 'not', parseNot);

// Whether the inner literal of a negation holds for some environment. It is tried once, to its first answer:
// a success settles the negation, whatever a later answer or error would have been.
function innerHolds(literal, env) {
  const inner = { ...literal, negated: false };
  let it;
  try {
    it = evalLiteral(inner, env)[Symbol.iterator]();
    return !it.next().done;
  } catch (err) {
    const builtin = err instanceof RegoError && (err.code === CODES.evalType || err.code === CODES.evalBuiltin);
    if (!builtin) throw err;
    env.ctx.builtinErrors.push(err);
    if (env.ctx.strict) throw err;
    return false;
  } finally {
    it?.return?.();
  }
}

// The negation itself: one answer, the environment as it was given, when the inner literal holds for none.
// The evaluation core's own reading of a negated literal is a stopgap that refuses a call and a `false`
// outright; this leaf's stands in front of it.
function* evalNot(literal, env) {
  if (!innerHolds(literal, env)) yield env;
}

defineNode('Not', evalNot);
intercept('literal', 'Not', (literal, env) => evalNot(literal, env));

// An `or` the negation grouped (or one inside its explicit body) holds for the environments of either side,
// bindings and all. The core's reading answers with the left side alone, as a stopgap for the logic leaf.
intercept('literal', 'Or', function* evalOr(literal, env) {
  yield* evalBody(literal.left, env);
  yield* evalBody(literal.right, env);
});

// A negated expression whose variables a later literal of its body binds (`not a = f(1); a = f(2)`) is read
// after that literal, as OPA's safety stage reorders it: the compile's unsafe check is told so by the spelling
// of a copy, and the program itself is reordered once every stage has passed (not/reorder.js).
spelling(reorderProgram);
afterStages(reorderProgram);
afterStages(checkNegatedBodies);
