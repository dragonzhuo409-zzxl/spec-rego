// L026-array-compr: Array comprehensions `[t | body]`. Its row is in DESIGN.md "Leaves".
//
// `[t | body]` is the array of `t`'s value under every env the body holds under, in the order the body yields them,
// duplicates kept. The body sees the variables bound around the comprehension and binds nothing outside it: the
// comprehension takes exactly one value, `[]` when the body never holds, and leaves the env it was asked under as it was.

import { afterStages } from '../core/compile.js';
import { checkComprehensions, headValues, parseComprehensionBody } from '../core/comprehensions.js';
import { defineNode, defineSyntax } from '../core/registry.js';
import { arrayOf } from '../core/value.js';

// The comprehension whose head `term` is read and whose `|` is consumed; the body runs to the `]`.
function parseArrayCompr(p, term, open) {
  const body = parseComprehensionBody(p, ']');
  return { kind: 'ArrayCompr', text: p.text(open), term, body };
}

function* evalArrayCompr(node, env) {
  yield [arrayOf(headValues(node.term, node.body, env)), env];
}

defineSyntax('comprehension', 'array', parseArrayCompr);
defineNode('ArrayCompr', evalArrayCompr);
afterStages(checkComprehensions);
