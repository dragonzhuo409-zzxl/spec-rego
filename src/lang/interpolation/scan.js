// The `$` lexeme of L036-interpolation, after OPA v1.23.0's scanner (scanTemplateString, scanRawTemplateString) and
// parser (templateStringPartToStringLiteral). A template string is read whole into one `template` token: its text
// parts, decoded, and for each `{…}` the tokens of the expression inside, which the `template` term parses. Each
// expression is tokenized in place (the text before it blanked), so its tokens keep their places in the source.

import { CODES, regoError } from '../../core/errors.js';
import { tokenize } from '../../lexer/lexer.js';

const SHORT_ESCAPES = new Set(['\\', '"', '/', 'b', 'f', 'n', 'r', 't']);

const fail = (message) => {
  throw regoError(CODES.parse, message);
};

// The next character, a CR LF pair being one, consumed.
function take(s) {
  const pair = s.peek() === '\r' && s.peek(1) === '\n';
  const ch = s.advance();
  return pair ? '\r\n' : ch;
}

// A `$"…"` part's text: as written when it holds no backslash, else decoded as a JSON string is (Go's json).
function decoded(inner) {
  if (!inner.includes('\\')) return inner;
  try {
    return JSON.parse(`"${inner}"`).toWellFormed();
  } catch {
    return fail('illegal template-string part');
  }
}

// An escape of `$"…"`, its backslash read: `\{` is the brace itself, the JSON escapes are kept for decoded().
function escape(s) {
  const next = s.peek();
  if (next === '{') {
    s.advance();
    return '{';
  }
  if (SHORT_ESCAPES.has(next)) return `\\${take(s)}`;
  if (next !== 'u') return fail('illegal escape sequence');
  let out = '\\';
  for (let i = 0; i < 4 && !s.eof(); i += 1) out += take(s);
  return out;
}

// A part of `$"…"` up to its `{` (open) or its closing quote.
function quotedPart(s) {
  let raw = '';
  for (;;) {
    const ch = s.peek();
    if (s.eof() || ch === '\n' || (ch === '\r' && s.peek(1) === '\n')) fail('non-terminated string');
    s.advance();
    if (ch === '"' || ch === '{') return { text: decoded(raw), open: ch === '{' };
    raw += ch === '\\' ? escape(s) : ch;
  }
}

// A part of `` $`…` `` up to its `{` (open) or its closing backtick; `\{` is the brace itself.
function rawPart(s) {
  let raw = '';
  for (;;) {
    if (s.eof()) fail('non-terminated string');
    const ch = take(s);
    if (ch === '`' || ch === '{') return { text: raw, open: ch === '{' };
    if (ch === '\\' && s.peek() === '{') raw += s.advance();
    else raw += ch;
  }
}

// Past a string, a raw string or a comment that starts with `open`, already read.
function skipQuoted(s, open) {
  const close = open === '#' ? '\n' : open;
  while (!s.eof() && s.peek() !== close) {
    const ch = s.advance();
    if (open === '"' && (ch === '\n' || (ch === '\\' && s.eof()))) return;
    if (open === '"' && ch === '\\') s.advance();
  }
  if (open !== '#' && !s.eof()) s.advance();
}

// The end of an expression `{…}`, its `{` read: the place of its `}`, which is read too.
function expressionEnd(s) {
  let depth = 0;
  for (;;) {
    if (s.eof()) fail('non-terminated string');
    const ch = s.peek();
    if (ch === '$' && (s.peek(1) === '"' || s.peek(1) === '`')) {
      lexTemplate(s, false);
      continue;
    }
    s.advance();
    if (ch === '"' || ch === '`' || ch === '#') skipQuoted(s, ch);
    else if (ch === '{') depth += 1;
    else if (ch === '}' && depth === 0) return s.pos - 1;
    else if (ch === '}') depth -= 1;
  }
}

// The tokens of the expression at [from, to) of `source`, where they stand in it, and how many comments it holds.
function expression(source, from, to) {
  const blank = source.slice(0, from).replace(/[^\r\n]/g, ' ');
  const { tokens, comments } = tokenize(blank + source.slice(from, to));
  return { tokens, comments: comments.length };
}

/** The lexeme `$`: the `template` token of `$"…"` or `` $`…` ``, its value {parts, multiline}. */
export function lexTemplate(s, nl) {
  const { pos: start, line, col } = s;
  s.advance();
  const multiline = s.advance() === '`';
  const parts = [];
  for (;;) {
    const { text, open } = multiline ? rawPart(s) : quotedPart(s);
    if (text.length > 0) parts.push(text);
    if (!open) break;
    const from = s.pos;
    parts.push(expression(s.source, from, expressionEnd(s)));
  }
  const text = s.source.slice(start, s.pos);
  return { type: 'template', value: { parts, multiline }, text, start, end: s.pos, line, col, nl };
}
