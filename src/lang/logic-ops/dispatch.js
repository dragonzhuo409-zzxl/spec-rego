// Grouping and explicit bodies at the start of a literal (see ../logic-ops.js). A standalone `not { … }` or
// `not (…)` is registered under the `logic` table's `not` key for the negation literal to hand over; inside an
// operand or a group this leaf reads it itself (parse.js).

import { defineSyntax } from '../../core/registry.js';
import { ASSIGN, INFIX, UNIFY } from '../../core/syntax.js';
import { makeBuiltinRef, parseRefSuffixes, tryCommaIn } from '../../parser/expr.js';
import {
  enableBareFuture, isLogicTok, operandOf, parseChain, parseExplicit, parseGrouped, parseLogic, parseOperand,
  parsePlainLiteral, parseWithModifiers,
} from './parse.js';

function matching(p, open) {
  const pairs = { '(': ')', '[': ']', '{': '}' };
  const stack = [pairs[p.tokens[open].value]];
  for (let i = open + 1; i < p.tokens.length; i++) {
    const v = p.tokens[i].value;
    if (pairs[v] !== undefined) stack.push(pairs[v]);
    else if (v === stack[stack.length - 1]) {
      stack.pop();
      if (stack.length === 0) return i;
    }
  }
  return -1;
}

const GROUP_WORDS = new Set(['with', 'not', 'some', 'every']);

/** Whether a logic construct stands inside the parentheses, outside any brackets. */
function isGrouped(p, open, close) {
  let brackets = 0;
  for (let i = open + 1; i < close; i++) {
    const tok = p.tokens[i];
    if (tok.value === '[' || tok.value === '{') {
      if (tok.value === '{' && brackets === 0) return true;
      brackets += 1;
    } else if (tok.value === ']' || tok.value === '}') brackets -= 1;
    else if (brackets !== 0) continue;
    else if (tok.type === 'ident' && p.logic.has(tok.value)) return true;
    else if (tok.type === 'keyword' && GROUP_WORDS.has(tok.value)) return true;
    else if (tok.value === '=' || tok.value === ':=') return true;
  }
  return false;
}

/** A parenthesised term indexed or called, `([1, 2])[0] == 1`: the term, its suffixes, then the operators. */
function parseSuffixed(p, token) {
  p.expect('(');
  const inner = p.parseTerm(0);
  p.expect(')');
  let term = parseRefSuffixes(p, inner, token, true);
  for (;;) {
    const tok = p.peek();
    const info = tok.type === 'punct' || tok.type === 'keyword' ? INFIX[tok.value] : undefined;
    if (info === undefined) break;
    p.next();
    const right = p.parseTerm(info.power + 1);
    term = {
      kind: 'Call', text: p.text(token), fn: makeBuiltinRef(info.builtin), args: [term, right],
      target: null, infix: tok.value,
    };
  }
  term = tryCommaIn(p, term);
  if (p.at('=') || p.at(':=')) {
    const op = p.next();
    const fn = makeBuiltinRef(op.value === ':=' ? ASSIGN : UNIFY);
    term = { kind: 'Call', text: p.text(token), fn, args: [term, p.parseTerm(0)], target: null, infix: op.value };
  }
  return { kind: 'Expr', text: p.text(token), term, negated: false, with: [] };
}

/**
 * A literal starting with `(`: a group when a logic word, a `with`, a `not` or an explicit body stands inside the
 * parentheses (outside any brackets), a parenthesised term otherwise.
 */
function parseParenLiteral(p, token) {
  enableBareFuture(p);
  const open = p.pos - 1;
  const close = matching(p, open);
  const grouped = close !== -1 && isGrouped(p, open, close);
  const after = close === -1 ? null : p.tokens[close + 1];
  const suffixed = after !== null && after !== undefined && after.start === p.tokens[close].end
    && (after.value === '.' || after.value === '[' || after.value === '(');
  p.reset({ pos: open, wildcardCount: p.mark().wildcardCount });
  if (grouped && !suffixed) return parseGrouped(p).node;
  return suffixed ? parseSuffixed(p, token) : parsePlainLiteral(p, token);
}

/**
 * A literal starting with `{`: an explicit body when an `and`/`or` or a `with` follows the closing brace, a set,
 * object or comprehension term otherwise.
 */
function parseBraceLiteral(p, token) {
  enableBareFuture(p);
  const open = p.pos - 1;
  const close = matching(p, open);
  const after = close === -1 ? null : p.tokens[close + 1];
  const explicit = after !== null && after !== undefined
    && ((after.type === 'ident' && p.logic.has(after.value)) || after.value === 'with');
  p.reset({ pos: open, wildcardCount: p.mark().wildcardCount });
  return explicit ? parseExplicit(p).node : parsePlainLiteral(p, token);
}

/** The `logic` table's `not`: a standalone `not { … }`/`not (…)`, handed over by the negation literal. */
function parseLogicNot(p, _left, token) {
  enableBareFuture(p);
  p.reset({ pos: p.pos - 1, wildcardCount: p.mark().wildcardCount });
  const operand = parseOperand(p);
  let node = operand.node;
  const mods = parseWithModifiers(p);
  if (mods.length > 0) node = { ...node, with: [...(node.with ?? []), ...mods], text: p.text(token) };
  if (isLogicTok(p)) return parseChain(p, operandOf(node, [node], false, token), p.next().value).node;
  return node;
}

defineSyntax('logic', 'and', parseLogic);
defineSyntax('logic', 'or', parseLogic);
defineSyntax('logic', 'not', parseLogicNot);
defineSyntax('literal', '(', parseParenLiteral);
defineSyntax('literal', '{', parseBraceLiteral);
