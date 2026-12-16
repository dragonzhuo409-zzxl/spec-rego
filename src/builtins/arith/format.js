// The text of a Go big.Float, as OPA's FloatToNumber writes it: Text('f', -1) for an integer value, else Text('g', -1),
// the shortest decimal that reads back as the same float at its precision (math/big ftoa.go: decimal.init,
// roundShortest, %e and %f). A decimal is {digits, exp}: value 0.digits x 10^exp, no trailing zero in digits.

import { bitLen, isIntFloat } from './bigfloat.js';

// The exact decimal of m x 2^e, m > 0.
function decimalOf(m, e) {
  let text;
  let point;
  if (e >= 0) {
    text = (m << BigInt(e)).toString();
    point = text.length;
  } else {
    text = (m * 5n ** BigInt(-e)).toString();
    point = text.length + e;
  }
  const digits = text.replace(/0+$/, '');
  return { digits, exp: point };
}

const digitAt = (d, i) => (i < d.digits.length ? d.digits.charCodeAt(i) - 48 : 0);

function roundUp(d, n) {
  if (n >= d.digits.length) return d;
  let i = n - 1;
  while (i >= 0 && d.digits[i] === '9') i--;
  if (i < 0) return { digits: '1', exp: d.exp + 1 };
  const digits = d.digits.slice(0, i) + String.fromCharCode(d.digits.charCodeAt(i) + 1);
  return { digits, exp: d.exp };
}

function roundDown(d, n) {
  if (n >= d.digits.length) return d;
  const digits = d.digits.slice(0, n).replace(/0+$/, '');
  return digits === '' ? { digits: '', exp: 0 } : { digits, exp: d.exp };
}

function roundNearest(d, n) {
  if (n >= d.digits.length) return d;
  const c = d.digits[n];
  const up = c === '5' && n + 1 === d.digits.length ? n > 0 && digitAt(d, n - 1) % 2 === 1 : c >= '5';
  return up ? roundUp(d, n) : roundDown(d, n);
}

// roundShortest: the fewest digits of `d` that still lie within half an ulp of the float {m, e, prec}. As Go's
// math/big does it, the bounds' digits are read position by position, not aligned on the decimal point.
function shortest(d, f) {
  const shift = bitLen(f.m) - (f.prec + 1);
  const mant = shift < 0 ? f.m << BigInt(-shift) : f.m >> BigInt(shift);
  const exp = f.e + shift;
  const lower = decimalOf(mant - 1n, exp);
  const upper = decimalOf(mant + 1n, exp);
  const inclusive = (mant & 2n) === 0n;
  for (let i = 0; i < d.digits.length; i++) {
    const m = digitAt(d, i);
    const l = digitAt(lower, i);
    const u = digitAt(upper, i);
    const okdown = l !== m || (inclusive && i + 1 === lower.digits.length);
    const okup = m !== u && (inclusive || m + 1 < u || i + 1 < upper.digits.length);
    if (okdown && okup) return roundNearest(d, i + 1);
    if (okdown) return roundDown(d, i + 1);
    if (okup) return roundUp(d, i + 1);
  }
  return d;
}

function fmtF(d, prec) {
  let out = d.exp > 0 ? d.digits.slice(0, d.exp).padEnd(d.exp, '0') : '0';
  if (prec > 0) {
    let frac = '';
    for (let i = 0; i < prec; i++) frac += d.exp + i < 0 ? '0' : String(digitAt(d, d.exp + i));
    out += `.${frac}`;
  }
  return out;
}

function fmtE(d, prec) {
  let out = d.digits.length > 0 ? d.digits[0] : '0';
  if (prec > 0) out += `.${d.digits.slice(1, prec + 1).padEnd(prec, '0')}`;
  const exp = d.digits.length > 0 ? d.exp - 1 : 0;
  const abs = Math.abs(exp);
  return `${out}e${exp < 0 ? '-' : '+'}${abs < 10 ? '0' : ''}${abs}`;
}

/** The text FloatToNumber gives the float `f`. */
export function floatText(f) {
  const sign = f.neg ? '-' : '';
  if (f.m === 0n) return `${sign}0`;
  const d = shortest(decimalOf(f.m, f.e), f);
  if (isIntFloat(f)) return sign + fmtF(d, Math.max(d.digits.length - d.exp, 0));
  const prec = d.digits.length;
  const exp = d.exp - 1;
  if (exp < -4 || exp >= 6) return sign + fmtE(d, prec - 1);
  return sign + fmtF(d, Math.max(prec - d.exp, 0));
}
