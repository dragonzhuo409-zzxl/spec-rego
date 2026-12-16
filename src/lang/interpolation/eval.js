// The value of a template string, after OPA v1.23.0's rewrite (each expression part becomes the set of the values
// it takes, `{x | x = <expr>}` with the expression's `with` modifiers) and its internal.template_string builtin (a
// string as itself, any other value as its Rego text, an empty set as `<undefined>`, a set of more than one value the
// eval_conflict_error `template-strings must not produce multiple outputs`).

import { CODES, regoError } from '../../core/errors.js';
import { evalLiteral, evaluate } from '../../core/eval.js';
import { operandTypeError } from '../../core/operands.js';
import { UNIFY } from '../../core/syntax.js';
import { textOf } from '../../core/text.js';
import { equal, isArray, isBoolean, isNumber, isSet, isString, typeName } from '../../core/value.js';

const CAPTURE = '$template';
const UNDEFINED = '<undefined>';
const NAME = 'internal.template_string';

const shown = (v) => (isString(v) ? v : textOf(v));
const multiple = () => regoError(CODES.evalConflict, 'template-strings must not produce multiple outputs');

// `$template = <term>` with the term's modifiers: the body literal OPA's rewrite gives a part with `with`.
function captureOf(term, modifiers) {
  const fn = { kind: 'Ref', text: UNIFY, head: { kind: 'Var', name: UNIFY, text: UNIFY }, path: [] };
  const target = { kind: 'Var', name: CAPTURE, text: CAPTURE };
  const call = { kind: 'Call', text: term.text, fn, args: [target, term], target: { kind: 'builtin', name: UNIFY }, infix: '=' };
  return { kind: 'Expr', text: term.text, term: call, negated: false, with: modifiers };
}

function* valuesOf(term, modifiers, env) {
  if (modifiers.length === 0) {
    for (const [v] of evaluate(term, env)) yield v;
    return;
  }
  for (const e of evalLiteral(captureOf(term, modifiers), env)) yield e.lookup(CAPTURE);
}

// The distinct values of an expression part, in the order found.
function partValues(term, modifiers, env) {
  const seen = [];
  for (const v of valuesOf(term, modifiers, env)) if (!seen.some((s) => equal(s, v))) seen.push(v);
  return seen;
}

// The text of each part once every part has been evaluated, as the builtin sees its operand.
function joined(parts) {
  let out = '';
  for (const part of parts) {
    if (!Array.isArray(part)) out += part;
    else if (part.length > 1) throw multiple();
    else out += part.length === 0 ? UNDEFINED : shown(part[0]);
  }
  return out;
}

/** The node Template: the one string the template gives under `env`. */
export function* evalTemplate(node, env) {
  const parts = node.parts.map((part, i) => {
    if (typeof part === 'string') return part;
    if (part.kind === 'Scalar') return shown(part.value);
    return partValues(part, node.modifiers?.[i] ?? [], env);
  });
  yield [joined(parts), env];
}

/** internal.template_string(parts): the builtin OPA's rewrite calls, on an array of scalars and sets. */
export function templateString([parts]) {
  if (!isArray(parts)) throw operandTypeError(NAME, 1, parts, 'array');
  return joined(parts.map((part) => {
    if (isString(part) || isNumber(part) || isBoolean(part) || part === null) return shown(part);
    if (isSet(part)) return part.values();
    throw regoError(CODES.evalInternal, `illegal argument type: ${typeName(part)}`);
  }));
}
