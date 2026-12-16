// The vocabulary of Rego v1's syntax (DESIGN.md "Tokens" and "The parser"): the keywords, the punctuation, the
// infix operators with their binding powers, and the key a token's syntax is registered under. The lexer, the parser
// core and every leaf that registers syntax read it here, so they agree on one grammar.

import { infixBuiltin } from './catalogue.js';
import { keywordRef } from './keyword-refs.js';

/** The keywords of Rego v1. `and` and `or` are keywords only in a module that enables them (DESIGN.md "Tokens"). */
export const KEYWORDS = Object.freeze([
  'as', 'contains', 'default', 'else', 'every', 'false', 'if', 'import', 'in', 'not', 'null', 'package', 'some', 'true',
  'with',
]);

/** The keywords a module turns on by `import rego.v2`, `import future.keywords.and` or `import future.keywords.or`. */
export const LOGIC_KEYWORDS = Object.freeze(['and', 'or']);

/**
 * The punctuation tokens, longest first, so a lexer that takes the first match takes the longest. The dot is not
 * among them: it is a lexeme of its own (keyword-refs.js lexDot, registered in registry.js), the same token.
 */
export const PUNCTUATION = Object.freeze([
  ':=', '==', '!=', '<=', '>=', '=', '<', '>', '+', '-', '*', '/', '%', '&', '|', '{', '}', '[', ']', '(', ')', ',',
  ';', ':',
]);

/**
 * The infix operators of terms, loosest first, as OPA's parser nests them (parseTermIn, parseTermRelation,
 * parseTermOr, parseTermAnd, parseTermArith, parseTermFactor): each binds tighter than the ones above it, and every
 * one is left-associative. `builtin` is the catalogue's builtin the operator calls; `in` is internal.member_2, and
 * `k, v in xs` its three-argument twin internal.member_3, whose parse function is the membership leaf's.
 */
export const INFIX = Object.freeze(
  Object.fromEntries(
    [
      [10, ['in']],
      [20, ['==', '!=', '<', '<=', '>', '>=']],
      [30, ['|']],
      [40, ['&']],
      [50, ['+', '-']],
      [60, ['*', '/', '%']],
    ].flatMap(([power, ops]) => ops.map((op) => [op, Object.freeze({ power, builtin: infixBuiltin(op) })])),
  ),
);

/** The binding power of a term's operands: tighter than every infix operator. */
export const TERM_POWER = 70;

/** The builtin a literal `a := b` calls, and the one `a = b` calls. */
export const ASSIGN = infixBuiltin(':=');
export const UNIFY = infixBuiltin('=');

/** The root documents: a variable of one of these names is a ref (`data`, `input`). */
export const ROOT_DOCUMENTS = Object.freeze(['data', 'input']);

/**
 * The key `token`'s syntax is registered under (core/registry.js): its text for `punct` and `keyword` tokens, else
 * its type. The empty set `set()`, three tokens, is the parser core's to spot: its term key is `set()`. A keyword
 * with a dot right behind it is a name (keyword-refs.js): its key is `ident`.
 */
export function tokenKey(token) {
  if (keywordRef(token)) return 'ident';
  if (token.type === 'punct' || token.type === 'keyword') return token.value;
  return token.type;
}
