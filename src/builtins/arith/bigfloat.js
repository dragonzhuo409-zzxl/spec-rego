// Go's math/big.Float, as far as OPA's arithmetic uses it (topdown/builtins NumberToFloat, FloatToNumber): a binary
// floating-point value of a given precision in bits, rounded to nearest even. A float here is {neg, m, e, prec}:
// its value is (-1)^neg x m x 2^e, m a non-negative bigint of at most `prec` bits (0 for zero, which keeps its sign).
// parseFloat reads a number's text as Float.SetString does it (precision 64: the digits' integer, then the power of
// five multiplied or divided in, each step rounded as Go rounds it), and add, sub, mul and quo are Go's correctly
// rounded operations at the larger precision of their operands.

const ZERO = 0n;
const ONE = 1n;

/** The bit length of the non-negative bigint `x` (0 for 0). */
export function bitLen(x) {
  return x === ZERO ? 0 : x.toString(2).length;
}

const make = (neg, m, e, prec) => ({ neg, m, e, prec });

// m x 2^e rounded to `prec` bits, to nearest even; `sticky` says that a nonzero remainder below m was dropped.
function roundBits(neg, m, e, prec, sticky = false) {
  const bl = bitLen(m);
  if (bl <= prec) return make(neg, m, e, prec);
  const k = BigInt(bl - prec);
  let q = m >> k;
  const r = m & ((ONE << k) - ONE);
  const half = ONE << (k - ONE);
  if (r > half || (r === half && (sticky || (q & ONE) === ONE))) q += ONE;
  let exp = e + Number(k);
  if (bitLen(q) > prec) {
    q >>= ONE;
    exp += 1;
  }
  return make(neg, q, exp, prec);
}

/** The float m x 2^e (m a bigint, any sign) rounded to `prec` bits. */
export function fromParts(m, e, prec, neg = m < ZERO) {
  const mag = m < ZERO ? -m : m;
  if (mag === ZERO) return make(neg, ZERO, 0, prec);
  return roundBits(neg, mag, e, prec);
}

// (num / den) x 2^e, num and den positive, correctly rounded to `prec` bits.
function roundQuotient(neg, num, den, e, prec) {
  const s = prec + 2 - (bitLen(num) - bitLen(den));
  let n = num;
  let d = den;
  if (s > 0) n <<= BigInt(s);
  else d <<= BigInt(-s);
  const q = n / d;
  return roundBits(neg, q, e - s, prec, n % d !== ZERO);
}

/** x + y (y negated first when `negate`), at the larger precision of the two. */
export function add(x, y, negate = false) {
  const prec = Math.max(x.prec, y.prec);
  const yneg = negate ? !y.neg : y.neg;
  if (x.m === ZERO && y.m === ZERO) return make(x.neg && yneg, ZERO, 0, prec);
  if (x.m === ZERO) return roundBits(yneg, y.m, y.e, prec);
  if (y.m === ZERO) return roundBits(x.neg, x.m, x.e, prec);
  const e = Math.min(x.e, y.e);
  const a = (x.neg ? -x.m : x.m) << BigInt(x.e - e);
  const b = (yneg ? -y.m : y.m) << BigInt(y.e - e);
  const sum = a + b;
  if (sum === ZERO) return make(false, ZERO, 0, prec);
  return fromParts(sum, e, prec);
}

/** x - y. */
export const sub = (x, y) => add(x, y, true);

/** x * y. */
export function mul(x, y, prec = Math.max(x.prec, y.prec)) {
  const neg = x.neg !== y.neg;
  if (x.m === ZERO || y.m === ZERO) return make(neg, ZERO, 0, prec);
  return roundBits(neg, x.m * y.m, x.e + y.e, prec);
}

/** x / y, y not zero. */
export function quo(x, y, prec = Math.max(x.prec, y.prec)) {
  const neg = x.neg !== y.neg;
  if (x.m === ZERO) return make(neg, ZERO, 0, prec);
  return roundQuotient(neg, x.m, y.m, x.e - y.e, prec);
}

// Go's pow5tab holds 5^0 .. 5^27; past it Float.pow5 multiplies at its own precision (the caller's + 64).
const POW5_MAX = 27;

function pow5(n, prec) {
  if (n <= POW5_MAX) return fromParts(5n ** BigInt(n), 0, prec);
  let z = fromParts(5n ** BigInt(POW5_MAX), 0, prec);
  let f = fromParts(5n, 0, prec + 64);
  let k = n - POW5_MAX;
  while (k > 0) {
    if (k & 1) z = mul(z, f, prec);
    f = mul(f, f, f.prec);
    k = Math.floor(k / 2);
  }
  return z;
}

const TEXT = /^(-?)([0-9]+)(?:\.([0-9]+))?(?:[eE]([+-]?[0-9]+))?$/;

/** The float Go's Float.SetString reads `text` (a JSON number) as, at precision 64. */
export function parseFloat(text, prec = 64) {
  const [, sign, int, frac = '', exp = '0'] = TEXT.exec(text);
  const neg = sign === '-';
  const mant = BigInt(int + frac);
  if (mant === ZERO) return make(neg, ZERO, 0, prec);
  const exp10 = Number(exp) - frac.length;
  const z = make(neg, mant, exp10, prec);
  if (exp10 === 0) return roundBits(neg, mant, 0, prec);
  const p = pow5(Math.abs(exp10), prec + 64);
  return exp10 < 0 ? roundQuotient(neg, mant, p.m, exp10 - p.e, prec) : roundBits(neg, z.m * p.m, exp10 + p.e, prec);
}

/** Whether the float holds an integer value. */
export function isIntFloat(x) {
  if (x.m === ZERO || x.e >= 0) return true;
  return (x.m & ((ONE << BigInt(-x.e)) - ONE)) === ZERO;
}
