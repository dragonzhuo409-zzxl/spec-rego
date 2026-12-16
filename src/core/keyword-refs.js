// Keyword refs. In Rego v1 a keyword directly followed by a dot is a name: `default.x := 1`, `import.y contains 2`,
// `else.z if true`, `not.a.b`, `some.c == 1` are rules and expressions over refs, as OPA's parser reads them. The
// parser core decides what a rule or a literal is by its first token alone, a keyword token, before it can look at
// the dot. This file gives it the answer through the two places every such decision goes through: the key of a
// token's syntax (syntax.js tokenKey) and the `in` operator's parse function (registry.js syntaxOf).
//
// - The lexer hands every `.` to lexDot, which builds the token and notes where in which text it stands.
// - keywordRef(token) is asked for every token the parser asks the key of. A keyword token that ends where one
//   of the noted dots starts, on the same line and in a text that holds the keyword there, is a name: the token
//   becomes an `ident` token for good.
// - An operand followed by a keyword-ref `in` on a later line (`p := 1` and then `in.x := 2`) is not a membership
//   test: inOrRef stops the expression there. Any other `in` goes to the membership leaf's parse function.
//
// A token does not say which text it is from, and texts follow each other: every module, then the query, a
// template string's expressions inside either. The notes are therefore kept only for the texts being read now:
// they are dropped when a text is lexed after a parse began, when the parser reaches the end of the longest text,
// and when it asks about a token it has not met that starts no later than the first one it met, which only the
// first token of another text does (unless a template string's tokens are about: they start anew).

import { notImplemented } from './errors.js';

const PLAIN_TYPES = new Set(['ident', 'keyword', 'punct', 'number', 'string', 'eof']);

// The texts being read: {scanner, dots}, `dots` the line and column of each dot by its offset.
let texts = [];
// The first token the parser asked about since the notes were last dropped, the tokens it asked about, and whether
// one of them was made by a leaf's lexeme (a template string, whose expressions have tokens of their own).
let first = null;
let met = new WeakSet();
let nested = false;

function drop() {
  texts = [];
  first = null;
  met = new WeakSet();
  nested = false;
}

/** The lexeme of `.`: the token the lexer core builds for a punctuation mark, noted for keywordRef. */
export function lexDot(scanner, nl) {
  if (first !== null) drop();
  let text = texts.find((known) => known.scanner === scanner);
  if (text === undefined) {
    text = { scanner, dots: new Map() };
    texts.push(text);
  }
  const { pos: start, line, col } = scanner;
  text.dots.set(start, { line, col });
  scanner.advance();
  return { type: 'punct', value: '.', text: '.', start, end: scanner.pos, line, col, nl };
}

const lexedThrough = ({ scanner }) => scanner.pos >= scanner.source.length;

// Keeps the notes in step with the parser, which now asks about `token`.
function follow(token) {
  if (first === null) {
    texts = texts.filter(lexedThrough);
    first = token;
  } else if (!nested && !met.has(token) && token.start <= first.start) {
    drop();
    first = token;
  }
  met.add(token);
  if (!PLAIN_TYPES.has(token.type)) nested = true;
  if (token.type === 'eof' && texts.every(({ scanner }) => scanner.source.length <= token.start)) drop();
}

function dotFollows(token, { scanner, dots }) {
  const dot = dots.get(token.end);
  if (dot === undefined || dot.line !== token.line || dot.col !== token.col + token.end - token.start) return false;
  return scanner.source.startsWith(token.text, token.start);
}

/** Whether `token` is a keyword used as a name, a dot right behind it; such a token is made an `ident` token. */
export function keywordRef(token) {
  follow(token);
  if (token.type !== 'keyword' || !texts.some((text) => dotFollows(token, text))) return false;
  token.type = 'ident';
  return true;
}

/**
 * The parse function the parser gets for the infix `in` (and for the comma of `k, v in xs`): `registered` is the
 * membership leaf's, or undefined. An `in` with a dot right behind it starts a ref, so the expression before it
 * ends: the token is given back as a name. Without a leaf the parser goes its own way, as with no function at all.
 */
export function inOrRef(registered, p, left, token) {
  const after = p.peek();
  if (token.type === 'keyword' && token.value === 'in' && after.value === '.' && after.start === token.end) {
    token.type = 'ident';
    p.pos -= 1;
    return left;
  }
  if (registered !== undefined) return registered(p, left, token);
  return token.value === ',' ? null : notImplemented('G02-membership');
}
