// L038-arith: Arithmetic: `+ - * / %` and unary minus, exact over arbitrary-precision numbers, set difference, the
// text of a result. Its row is in DESIGN.md "Leaves".
//
// OPA's topdown/arithmetic.go runs an operation in the narrowest representation that holds both operands exactly:
// an int in the int32 window (util.Atoi64 reads a number's text: digits, a sign, zeros after a decimal point), then
// a big.Int for any integer value (`1e3`, `2.0`), then a big.Float of 64 bits for the rest; the result keeps the
// narrowest form, and a float result prints as FloatToNumber writes it ('f' for an integer value, else the
// shortest 'g'). Division is exact only between ints of the window whose quotient is whole (a zero dividend
// excepted: its quotient is the float 0, or -0); remainder exists for integers only. `-` is also set difference.
//
// L005-eval answers these names inside the evaluator (eval/eval/builtins.js SIMPLE_BUILTINS) until this leaf lands;
// this module retires them there, so the evaluator's builtin-table path calls the functions below.

import { SIMPLE_BUILTINS } from '../eval/eval/builtins.js';
import { num, toBigInt } from '../core/number.js';
import { builtinError, operandTypeError } from '../core/operands.js';
import { defineBuiltin } from '../core/registry.js';
import { isNumber, isSet, setOf } from '../core/value.js';
import { add as fadd, mul as fmul, parseFloat, quo as fquo, sub as fsub } from './arith/bigfloat.js';
import { floatText } from './arith/format.js';

const NAMES = ['plus', 'minus', 'mul', 'div', 'rem'];
for (const name of NAMES) SIMPLE_BUILTINS.delete(name);

const MIN_SMALL = -(2n ** 31n);
const MAX_SMALL = 2n ** 31n - 1n;

// util.Atoi64: digits after an optional sign, a decimal point allowed when only zeros follow it, at most 19
// characters after the sign, accumulated in a wrapping int64.
function atoi64(text) {
  const negative = text[0] === '-';
  const s = negative ? text.slice(1) : text;
  if (s.length === 0 || s.length > 19) return null;
  let past = false;
  let n = 0n;
  for (const ch of s) {
    if (ch === '.') {
      if (past) return null;
      past = true;
    } else if (ch < '0' || ch > '9') return null;
    else if (past) {
      if (ch !== '0') return null;
    } else n = BigInt.asIntN(64, n * 10n + BigInt(ch.charCodeAt(0) - 48));
  }
  if (!negative && n < 0n) return null;
  if (negative) {
    n = BigInt.asIntN(64, -n);
    if (n > 0n) return null;
  }
  return n;
}

// The int of the int32 window the number's text is, or null.
function smallInt(n) {
  const x = atoi64(n.text);
  return x !== null && x >= MIN_SMALL && x <= MAX_SMALL ? x : null;
}

// builtins.NumberToInt: an integer literal exactly, or a fraction or exponent form of an integer value; else null.
function bigInt(n) {
  if (/^-?[0-9]+$/.test(n.text)) return BigInt(n.text);
  return toBigInt(n);
}

const fail = (message) => ({ error: message });

const OPS = {
  plus: { small: (x, y) => x + y, exact: (x, y) => x + y, float: fadd },
  minus: { small: (x, y) => x - y, exact: (x, y) => x - y, float: fsub },
  mul: { small: (x, y) => x * y, exact: (x, y) => x * y, float: fmul },
  div: {
    small: (x, y) => {
      if (y === 0n) return fail('divide by zero');
      return x !== 0n && x % y === 0n ? x / y : undefined;
    },
    float: (x, y) => (y.m === 0n ? fail('divide by zero') : fquo(x, y)),
  },
  rem: {
    small: (x, y) => (y === 0n ? fail('modulo by zero') : x % y),
    exact: (x, y) => (y === 0n ? fail('modulo by zero') : x % y),
    noFloat: 'modulo on floating-point number',
  },
};

function checked(name, result) {
  if (result !== null && typeof result === 'object' && 'error' in result) throw builtinError(name, result.error);
  return result;
}

// The number `name` makes of the numbers a and b, through the narrowest representation that holds them.
function arith(name, a, b) {
  const op = OPS[name];
  const x = smallInt(a);
  const y = smallInt(b);
  if (x !== null && y !== null) {
    const r = checked(name, op.small(x, y));
    if (r !== undefined) return num(r);
  }
  if (op.exact !== undefined) {
    const i = bigInt(a);
    const j = bigInt(b);
    if (i !== null && j !== null) return num(checked(name, op.exact(i, j)));
  }
  if (op.float === undefined) throw builtinError(name, op.noFloat);
  return num(floatText(checked(name, op.float(parseFloat(a.text), parseFloat(b.text)))));
}

function numbers(name, [a, b]) {
  if (!isNumber(a)) throw operandTypeError(name, 1, a, 'number');
  if (!isNumber(b)) throw operandTypeError(name, 2, b, 'number');
  return arith(name, a, b);
}

// `-` over two numbers, or two sets (the difference); OPA's errors name what the other operand allows.
function minus([a, b]) {
  if (isNumber(a) && isNumber(b)) return arith('minus', a, b);
  if (isSet(a) && isSet(b)) return setOf(a.values().filter((v) => !b.has(v)));
  if (!isNumber(a) && !isSet(a)) throw operandTypeError('minus', 1, a, 'number', 'set');
  if (isNumber(b)) throw operandTypeError('minus', 2, b, 'set');
  throw operandTypeError('minus', 2, b, 'number');
}

defineBuiltin('plus', { fn: (args) => numbers('plus', args) });
defineBuiltin('minus', { fn: minus });
defineBuiltin('mul', { fn: (args) => numbers('mul', args) });
defineBuiltin('div', { fn: (args) => numbers('div', args) });
defineBuiltin('rem', { fn: (args) => numbers('rem', args) });

/** add(a, b): the RegoNumber a + b. */
export const add = (a, b) => arith('plus', a, b);

/** subtract(a, b): the RegoNumber a - b. */
export const subtract = (a, b) => arith('minus', a, b);

/** multiply(a, b): the RegoNumber a * b. */
export const multiply = (a, b) => arith('mul', a, b);

/** divide(a, b): the RegoNumber a / b; throws div's errors. */
export const divide = (a, b) => arith('div', a, b);
