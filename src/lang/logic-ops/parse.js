// The parsing of `and`/`or` operands and chains (see ../logic-ops.js).

import { CODES } from '../../core/errors.js';
import { ASSIGN, UNIFY } from '../../core/syntax.js';
import { makeBuiltinRef, parseRefSuffixes, tryCommaIn } from '../../parser/expr.js';


const PREC = { or: 1, and: 2 };
const WITH_ON_OPERAND = (word) => `\`with\` modifier is not allowed on operand of \`${word}\``
  + ' (hint: Wrap the operand in `(...)` or `{...}` to scope, or move `with` after the'
  + ` \`${word}\` expression to apply it to the whole expression)`;

// ---- what a module enables ----

/** The dotted import paths written in the parser's tokens: `future.keywords.not`, `rego.v2`, and the like. */
export function importPaths(p) {
  const paths = [];
  const toks = p.tokens ?? [];
  for (let i = 0; i < toks.length; i++) {
    if (toks[i].type !== 'keyword' || toks[i].value !== 'import') continue;
    const parts = [];
    let j = i + 1;
    while (j < toks.length && (toks[j].type === 'ident' || toks[j].type === 'keyword')) {
      parts.push(toks[j].value);
      if (toks[j + 1]?.value !== '.') break;
      j += 2;
    }
    if (parts.length > 0) paths.push(parts.join('.'));
  }
  return paths;
}

/** `import future.keywords` enables both words, as `import rego.v2` does; the parser core records only the rest. */
export function enableBareFuture(p) {
  if (p.logic.has('and') && p.logic.has('or')) return;
  if (importPaths(p).includes('future.keywords')) {
    p.logic.add('and');
    p.logic.add('or');
  }
}

/** Whether `not { … }` / `not (…)` is a body or a group in this module, rather than a negated set or term. */
export function notBodyEnabled(p) {
  const paths = importPaths(p);
  return paths.includes('rego.v2') || paths.includes('future.keywords.not') || paths.includes('future.keywords');
}

export const isLogicTok = (p) => p.peek().type === 'ident' && p.logic.has(p.peek().value);

// ---- parsing ----

export function parseWithModifiers(p) {
  const mods = [];
  for (let tok = p.accept('with'); tok !== null; tok = p.accept('with')) {
    const head = p.peek();
    const dotted = head.type === 'keyword' && p.peek(1).value === '.';
    if (head.type !== 'ident' && !dotted) p.fail('expected ref after "with"');
    p.next();
    const ref = { kind: 'Ref', text: head.text, head: { kind: 'Var', name: head.value, text: head.text }, path: [] };
    const target = parseRefSuffixes(p, ref, head, false);
    p.expect('as');
    mods.push({ target, value: p.parseTerm(0) });
  }
  return mods;
}

const callOf = (p, start, name, args, infix) => ({
  kind: 'Call', text: p.text(start), fn: makeBuiltinRef(name), args, target: null, infix,
});

/** One plain expression literal, as the parser core reads one: a term, then `=` or `:=` and a second term. */
export function parsePlainLiteral(p, start) {
  const left = tryCommaIn(p, p.parseTerm(0));
  const op = p.at('=') || p.at(':=') ? p.next() : null;
  const term = op === null ? left : callOf(p, start, op.value === ':=' ? ASSIGN : UNIFY, [left, p.parseTerm(0)], op.value);
  return { kind: 'Expr', text: p.text(start), term, negated: false, with: [] };
}

const trueLiteral = (text) => ({
  kind: 'Expr',
  text,
  term: { kind: 'Scalar', value: true, text: 'true' },
  negated: false,
  with: [],
});

// An operand as this file carries it while parsing: its body, whether the body is explicit (braces or grouping,
// a scope of its own), the literal it stands as on its own, and the token it started at.
export const operandOf = (node, body, explicit, start) => ({ node, body, explicit, start });

function makeLogic(p, word, left, right) {
  return {
    kind: word === 'and' ? 'And' : 'Or',
    text: p.text(left.start),
    left: left.body,
    right: right.body,
    explicitLeft: left.explicit,
    explicitRight: right.explicit,
    negated: false,
    with: [],
  };
}

/**
 * The `and`/`or` chain whose first operand is `left` (and whose first word is `firstWord`, already consumed, when
 * the parser core handed it over), reading words that bind at least as tight as `minPrec`.
 */
export function parseChain(p, left, firstWord = null, minPrec = 1) {
  let word = firstWord;
  for (;;) {
    if (word === null) {
      if (!isLogicTok(p) || PREC[p.peek().value] < minPrec) return left;
      word = p.next().value;
    }
    if ((left.node.with ?? []).length > 0) p.fail(WITH_ON_OPERAND(word));
    let right = parseOperand(p);
    if (isLogicTok(p) && PREC[p.peek().value] > PREC[word]) {
      right = parseChain(p, right, null, PREC[word] + 1);
    }
    const node = makeLogic(p, word, left, right);
    word = null;
    if ((right.node.with ?? []).length > 0) {
      // A `with` after the last operand is the whole literal's, and the chain ends there.
      node.with = right.node.with;
      right.node.with = [];
      node.text = p.text(left.start);
      return operandOf(node, [node], false, left.start);
    }
    left = operandOf(node, [node], false, left.start);
  }
}

/** The grouped operand at the `(` the parser stands on: one literal or chain in parentheses. */
export function parseGrouped(p) {
  const start = p.expect('(');
  if (p.at(')')) p.fail('unexpected ) token');
  const inner = parseChain(p, parseOperand(p, true));
  p.expect(')');
  const node = inner.node;
  if (node.kind === 'Expr' && node.term.kind === 'Call' && (node.term.infix === '=' || node.term.infix === ':=')) {
    p.fail('non-terminated expression');
  }
  const wrapper = {
    kind: 'And',
    text: p.text(start),
    left: [node],
    right: [trueLiteral(p.text(start))],
    explicitLeft: true,
    explicitRight: false,
    negated: false,
    with: [],
    grouped: true,
  };
  return operandOf(wrapper, [wrapper], true, start);
}


/** The literals of an explicit body: the core's, plus a `not { … }`/`not (…)` literal read here. */
function parseExplicitBody(p) {
  const literals = [];
  for (;;) {
    if (p.at('not') && (p.peek(1).value === '(' || p.peek(1).value === '{') && notBodyEnabled(p)) {
      const operand = parseOperand(p);
      let node = operand.node;
      const mods = parseWithModifiers(p);
      if (mods.length > 0) node = { ...node, with: [...(node.with ?? []), ...mods] };
      literals.push(isLogicTok(p)
        ? parseChain(p, operandOf(node, [node], false, operand.start), p.next().value).node
        : node);
    } else literals.push(p.parseLiteral());
    if (p.at('}')) break;
    if (p.accept(';')) {
      if (p.at('}')) p.fail('unexpected trailing semicolon');
    } else if (!p.peek().nl) p.fail('expected ";" or newline between expressions');
  }
  p.expect('}');
  return literals;
}

/** The explicit-body operand at the `{` the parser stands on: the literals in braces, a scope of their own. */
export function parseExplicit(p) {
  const start = p.expect('{');
  if (p.at('}')) p.fail('found empty body');
  const body = parseExplicitBody(p);
  if (body.length === 0) p.fail('found empty body');
  const wrapper = {
    kind: 'And',
    text: p.text(start),
    left: body,
    right: [trueLiteral(p.text(start))],
    explicitLeft: true,
    explicitRight: false,
    negated: false,
    with: [],
    explicitBody: true,
  };
  return operandOf(wrapper, body, true, start);
}

/** The negated operand at the `not` the parser stands on. */
function parseNotOperand(p) {
  const start = p.expect('not');
  if ((p.at('(') || p.at('{')) && notBodyEnabled(p)) {
    const inner = p.at('(') ? parseGrouped(p) : parseExplicit(p);
    const node = { ...inner.node, negated: true, text: p.text(start) };
    return operandOf(node, [node], false, start);
  }
  const plain = parsePlainLiteral(p, start);
  const node = { ...plain, negated: true, text: p.text(start) };
  return operandOf(node, [node], false, start);
}

/**
 * One operand of an `and`/`or`, or the first operand of a group (`inGroup`, where a `{` may still be a set, object
 * or comprehension term, as in `({1, 2}) and …`). A trailing `with` is read onto the operand; the chain decides
 * whether it is the whole literal's or OPA's parse error.
 */
export function parseOperand(p, inGroup = false) {
  const start = p.peek();
  let operand;
  if (p.at('(')) operand = parseGrouped(p);
  else if (p.at('{')) {
    if (!inGroup) operand = parseExplicit(p);
    else {
      const mark = p.mark();
      try {
        operand = parseExplicit(p);
      } catch (err) {
        if (err?.code !== CODES.parse) throw err;
        p.reset(mark);
        const node = parsePlainLiteral(p, start);
        operand = operandOf(node, [node], false, start);
      }
    }
  } else if (p.at('not')) operand = parseNotOperand(p);
  else if (p.at('some') || p.at('every')) p.fail(`unexpected ${start.value} keyword`);
  else {
    const node = parsePlainLiteral(p, start);
    operand = operandOf(node, [node], false, start);
  }
  const mods = parseWithModifiers(p);
  if (mods.length > 0) {
    operand.node = { ...operand.node, with: [...(operand.node.with ?? []), ...mods], text: p.text(start) };
    if (operand.body.length === 1 && operand.body[0] !== operand.node && !operand.explicit) {
      operand.body = [operand.node];
    }
  }
  return operand;
}

/** The operand the parser core already read as a literal, before the `and`/`or` it hands over. */
function operandFromLiteral(left) {
  if (left.explicitBody) return operandOf(left, left.left, true, { start: 0, text: left.text });
  if (left.grouped) return operandOf(left, [left], true, { start: 0, text: left.text });
  return operandOf(left, [left], false, { start: 0, text: left.text });
}

export function parseLogic(p, left, token) {
  enableBareFuture(p);
  if (left.kind === 'Some' || left.kind === 'SomeIn' || left.kind === 'Every') {
    p.fail(`unexpected ${token.value} keyword`);
  }
  const operand = operandFromLiteral(left);
  const node = parseChain(p, operand, token.value).node;
  node.text = `${left.text} ${token.value} ${node.right.map((lit) => lit.text).join('; ')}`;
  return node;
}

