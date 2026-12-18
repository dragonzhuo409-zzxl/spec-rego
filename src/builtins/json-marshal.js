// L065-json-marshal: json.marshal, Go's encoding of a value. Its row is in DESIGN.md "Leaves".
//
// OPA's builtinJSONMarshal (topdown/encoding.go) runs ast.JSON over the operand, then Go's
// encoding/json Marshal over the result. ast.JSON (ast/term.go valueToInterface) turns a number
// into json.Number (its exact text stands), a set into an array in compare() order, and an object
// into a map whose key is the string key itself or, for any other key, that key's own JSON text
// (written by a json.Encoder, so the same encoding again); of two keys landing on one map key the
// later in compare() order stands. Go's Marshal then writes the map with its keys sorted, and
// escapes strings as encoding/json does with HTML escaping on: the quote and backslash, \n, \r
// and \t short, other controls (backspace and form feed included) and <, >, & as \u00XX, U+2028
// and U+2029 as \u2028 and \u2029, a lone surrogate as \ufffd, and everything else (DEL included)
// as itself. The operand is declared `any` in the catalogue, so no operand type is refused and
// the encoding of a Rego value never fails.

import { InternalError } from '../core/errors.js';
import { RegoNumber } from '../core/number.js';
import { defineBuiltin } from '../core/registry.js';
import { RegoObject, RegoSet, compareStrings, isString } from '../core/value.js';

const ESCAPED = new Map([
  ['"', '\\"'], ['\\', '\\\\'], ['\n', '\\n'], ['\r', '\\r'], ['\t', '\\t'],
  ['<', '\\u003c'], ['>', '\\u003e'], ['&', '\\u0026'],
  ['\u2028', '\\u2028'], ['\u2029', '\\u2029'],
]);

// Go's encoding/json string form of `s`, quoted, with HTML escaping.
function goString(s) {
  const body = [...s].map((ch) => {
    const known = ESCAPED.get(ch);
    if (known !== undefined) return known;
    const cp = ch.codePointAt(0);
    if (cp < 0x20) return `\\u${cp.toString(16).padStart(4, '0')}`;
    return cp >= 0xd800 && cp <= 0xdfff ? '\\ufffd' : ch;
  });
  return `"${body.join('')}"`;
}

function objectText(obj) {
  // ast.JSON's map: a non-string key is its own JSON text, so distinct keys can land on one
  // output key ({1: "a", "1": "b"}); entries arrive in compare() order and the later one
  // stands, as in OPA's map. Go's Marshal writes the map's keys sorted.
  const byOutKey = new Map(obj.entries().map(([k, v]) => [isString(k) ? k : marshal(k), v]));
  const members = [...byOutKey.keys()]
    .sort(compareStrings)
    .map((k) => `${goString(k)}:${marshal(byOutKey.get(k))}`);
  return `{${members.join(',')}}`;
}

/** marshal(value): the JSON text json.marshal writes for `value`. */
export function marshal(value) {
  if (value === null || value === true || value === false) return String(value);
  if (value instanceof RegoNumber) return value.text;
  if (typeof value === 'string') return goString(value);
  if (Array.isArray(value)) return `[${value.map(marshal).join(',')}]`;
  if (value instanceof RegoSet) return `[${value.values().map(marshal).join(',')}]`;
  if (value instanceof RegoObject) return objectText(value);
  throw new InternalError(`not a Rego value: ${String(value)}`);
}

defineBuiltin('json.marshal', { fn: ([value]) => marshal(value) });
