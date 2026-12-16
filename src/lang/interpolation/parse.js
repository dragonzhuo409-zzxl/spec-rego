// The `template` term of L036-interpolation, after OPA v1.23.0's parseTemplateStringParts. Each `{…}` of the token is
// one body literal, read by the parser itself over the expression's own tokens (so a `_` in it is numbered with the
// rest of the source). A literal that negates, unifies, assigns, declares or quantifies is a rego_parse_error; a
// plain scalar with no comment is kept as the scalar, anything else as its term; `modifiers` holds each part's `with` modifiers.

import { ASSIGN, UNIFY } from '../../core/syntax.js';

const REFUSED = { Some: "'some'", SomeIn: "'some'", Every: "'every'" };

// The name of the builtin the term calls, or null.
function calls(term) {
  if (term.kind !== 'Call' || term.fn.kind !== 'Ref' || term.fn.path.length > 0) return null;
  return term.fn.head.name;
}

// The parse error of a literal no template-string expression may be, or null.
function refusal(lit) {
  if (lit.negated) return "unexpected negation ('not') in template-string expression";
  if (REFUSED[lit.kind] !== undefined) return `unexpected ${REFUSED[lit.kind]} in template-string expression`;
  if (lit.kind !== 'Expr') return 'invalid template-string expression';
  if (calls(lit.term) === UNIFY) return "unexpected unification ('=') in template-string expression";
  if (calls(lit.term) === ASSIGN) return "unexpected assignment (':=') in template-string expression";
  return null;
}

// The literal of one expression, read from its own tokens; the parser's place is kept.
function literalOf(p, tokens) {
  const { tokens: outer, pos } = p;
  p.tokens = tokens;
  p.pos = 0;
  try {
    if (p.at('eof')) p.fail('empty template-string expression');
    const lit = p.parseLiteral();
    if (!p.at('eof')) p.fail('expected } to end template string expression');
    return lit;
  } finally {
    p.tokens = outer;
    p.pos = pos;
  }
}

function partOf(p, part) {
  if (typeof part === 'string') return part;
  const lit = literalOf(p, part.tokens);
  const refused = refusal(lit);
  if (refused !== null) p.fail(refused);
  if (lit.term.kind === 'Scalar' && part.comments === 0) return { term: lit.term, with: [] };
  return { term: lit.term, with: lit.with };
}

/** The term table's `template` entry: the Template node of the template token. */
export function parseTemplate(p, token) {
  const read = token.value.parts.map((part) => partOf(p, part));
  const parts = read.map((part) => (typeof part === 'string' ? part : part.term));
  const modifiers = read.map((part) => (typeof part === 'string' ? [] : part.with));
  return { kind: 'Template', text: token.text, parts, multiline: token.value.multiline, modifiers };
}
