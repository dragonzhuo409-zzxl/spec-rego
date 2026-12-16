// Type algebra for L035-type-check, over core/types.js type objects plus 'never' (empty set
// element) and object `consts` (ground non-string keys, part of the shape). A union is 'any'
// with members; bare 'any' is every value. unifies: an argument may be valid (existential over
// unions, every static part must unify). overlaps: values may be equal. eqOverlaps: OPA's full
// type-level unifies for eq, inner kinds and static shapes included, one union member enough.
/** Every value: input, base data, a function argument. */
export const ANY = Object.freeze({ kind: 'any', of: [] });
/** A `some`-declared variable not yet bound: any, but a later binding still types it. */
export const DECLARED = Object.freeze({ kind: 'any', of: [], declared: true });
/** No value: the element type of set(). */
export const NEVER = Object.freeze({ kind: 'never' });
export const BOOLEAN = Object.freeze({ kind: 'boolean' });
export const NUMBER = Object.freeze({ kind: 'number' });
export const STRING = Object.freeze({ kind: 'string' });
/** A function used as a reference: no value type unifies with it (count(f) is invalid too). */
export const FUNCTION = Object.freeze({ kind: 'function' });

const SCALARS = new Set(['null', 'boolean', 'number', 'string']);
export const isAny = (t) => t.kind === 'any' && t.of.length === 0;
export const isUnion = (t) => t.kind === 'any' && t.of.length > 0;

/** A stable text key of a type, for fixpoint and union de-duplication. */
export function typeKey(t) {
  switch (t.kind) {
    case 'any': return t.of.length === 0 ? 'any' : `any<${t.of.map(typeKey).join(',')}>`;
    case 'array':
      return t.static !== null ? `[${t.static.map(typeKey).join(',')}]` : `array[${typeKey(t.dynamic)}]`;
    case 'set': return `set[${typeKey(t.of)}]`;
    case 'object': {
      const fields = t.static === null ? '' : `{${t.static.map((f) => `${JSON.stringify(f.key)}:${typeKey(f.value)}`).join(',')}}`;
      const consts = (t.consts ?? []).map((c) => `<${c.id}:${typeKey(c.value)}>`).join('');
      const dyn = t.dynamic === null ? '' : `[${typeKey(t.dynamic.key)}:${typeKey(t.dynamic.value)}]`;
      return `object${fields}${consts}${dyn}`;
    }
    default: return t.kind;
  }
}
/** The union of `types`: flattened, de-duplicated, never dropped, any absorbing. */
export function unionOf(types) {
  const flat = [];
  for (const t of types) {
    if (isAny(t)) return ANY;
    if (t.kind === 'never') continue;
    if (isUnion(t)) flat.push(...t.of);
    else flat.push(t);
  }
  const seen = new Map(flat.map((t) => [typeKey(t), t]));
  const members = [...seen.values()];
  if (members.length === 0) return NEVER;
  return members.length === 1 ? members[0] : { kind: 'any', of: members };
}
export const arrayOfType = (elem) => ({ kind: 'array', static: null, dynamic: elem });
/** The empty-set type: set() itself is `direct`; stored in a rule or taken from a collection it
 * unifies with anything as a builtin argument in OPA (q := set(); q + 1 compiles, set() + 1 does
 * not), and a stored type containing it does too (q := [set()]; q + 1), though refs and match errors still see the set (q.a, q == 1). `poison` marks that stored type. */
export const isEmptySet = (t) => t.kind === 'set' && t.of.kind === 'never';
const nestedEmpty = (a, b) => (isEmptySet(a) && !a.direct) || (isEmptySet(b) && !b.direct) || a.poison || b.poison;
const containsEmpty = (t) => isEmptySet(t) || (isUnion(t) && t.of.some(containsEmpty))
  || (t.kind === 'array' && (t.static !== null ? t.static.some(containsEmpty) : containsEmpty(t.dynamic)))
  || (t.kind === 'set' && containsEmpty(t.of)) || (t.kind === 'object' && [...(t.static ?? []).map((f) => f.value), ...(t.consts ?? []).map((c) => c.value), ...(t.dynamic !== null ? [t.dynamic.key, t.dynamic.value] : [])].some(containsEmpty));
function stripDirect(t) {
  if (isEmptySet(t)) return { kind: 'set', of: NEVER };
  if (isUnion(t)) return unionOf(t.of.map(stripDirect));
  if (t.kind === 'array') return t.static !== null ? { kind: 'array', static: t.static.map(stripDirect), dynamic: null } : arrayOfType(stripDirect(t.dynamic));
  if (t.kind === 'set') return setOfType(stripDirect(t.of));
  if (t.kind !== 'object') return t;
  return { ...t, static: t.static?.map((f) => ({ key: f.key, value: stripDirect(f.value) })) ?? null, consts: (t.consts ?? []).map((c) => ({ ...c, value: stripDirect(c.value) })), dynamic: t.dynamic === null ? null : { key: stripDirect(t.dynamic.key), value: stripDirect(t.dynamic.value) } };
}
/** A type as stored (rule type, collection element): direct empty sets lose `direct`, and a type
 * containing an empty set is poisoned for argument unification. */
export function storedType(t) { const stripped = stripDirect(t); return containsEmpty(stripped) ? { ...stripped, poison: true } : stripped; }
export const setOfType = (elem) => ({ kind: 'set', of: elem });
export const objectOfType = (key, value) => ({ kind: 'object', static: null, dynamic: { key, value } });
// Entries as [id, key type, value]: static fields and const entries alike.
const entriesOf = (t) => [...(t.static ?? []).map((f) => [`s${JSON.stringify(f.key)}`, STRING, f.value]),
  ...(t.consts ?? []).map((c) => [c.id, c.key, c.value])];

function unifiesObject(have, want) {
  const wanted = new Map(entriesOf(want).map(([id, , value]) => [id, value]));
  for (const [id, key, value] of entriesOf(have)) {
    if (wanted.has(id)) {
      if (!unifies(value, wanted.get(id))) return false;
    } else if (want.dynamic === null
      || !unifies(key, want.dynamic.key) || !unifies(value, want.dynamic.value)) return false;
  }
  if (have.dynamic === null) return true;
  if (want.dynamic !== null) {
    return unifies(have.dynamic.key, want.dynamic.key) && unifies(have.dynamic.value, want.dynamic.value);
  }
  // A dynamic object may hold exactly the wanted entries, if its values may fit them.
  return entriesOf(want).every(([, , value]) => unifies(have.dynamic.value, value));
}
function unifiesArray(have, want) {
  if (have.static !== null && want.static !== null) {
    return have.static.length === want.static.length
      && have.static.every((elem, i) => unifies(elem, want.static[i]));
  }
  if (have.static !== null) return have.static.every((elem) => unifies(elem, want.dynamic));
  if (want.static !== null) return want.static.every((elem) => unifies(have.dynamic, elem));
  return unifies(have.dynamic, want.dynamic);
}

/** Whether an argument of type `have` may be valid where `want` is declared. */
export function unifies(have, want) {
  if (have.kind === 'function' || want.kind === 'function') return false;
  if (have.poison || (isEmptySet(have) && !have.direct)) return true;
  if (isAny(have) || isAny(want) || have.kind === 'never' || want.kind === 'never') return true;
  if (isUnion(have)) return have.of.some((member) => unifies(member, want));
  if (isUnion(want)) return want.of.some((member) => unifies(have, member));
  if (SCALARS.has(have.kind) || SCALARS.has(want.kind)) return have.kind === want.kind;
  if (have.kind !== want.kind) return false;
  if (have.kind === 'array') return unifiesArray(have, want);
  if (have.kind === 'set') return unifies(have.of, want.of);
  return unifiesObject(have, want);
}

function overlapsObject(a, b) {
  const valuesOf = (t) => new Map(entriesOf(t).map(([id, , value]) => [id, value]));
  const fits = (x, y) => {
    const yValues = valuesOf(y);
    return entriesOf(x).every(([id, , value]) => (yValues.has(id)
      ? overlaps(value, yValues.get(id))
      : y.dynamic !== null && overlaps(value, y.dynamic.value)));
  };
  if (!fits(a, b) || !fits(b, a)) return false;
  return a.dynamic === null || b.dynamic === null
    || (overlaps(a.dynamic.key, b.dynamic.key) && overlaps(a.dynamic.value, b.dynamic.value));
}

function overlapsArray(a, b) {
  if (a.static !== null && b.static !== null) {
    return a.static.length === b.static.length && a.static.every((elem, i) => overlaps(elem, b.static[i]));
  }
  if (a.static !== null) return a.static.every((elem) => overlaps(elem, b.dynamic));
  if (b.static !== null) return b.static.every((elem) => overlaps(a.dynamic, elem));
  return overlaps(a.dynamic, b.dynamic);
}

/** Whether a value of type `a` may equal a value of type `b` (else a match error). */
export function overlaps(a, b) {
  if (a.kind === 'function' || b.kind === 'function') return false;
  if (isAny(a) || isAny(b) || a.kind === 'never' || b.kind === 'never') return true;
  if (isUnion(a)) return a.of.some((member) => overlaps(member, b));
  if (isUnion(b)) return b.of.some((member) => overlaps(a, member));
  if (SCALARS.has(a.kind) || SCALARS.has(b.kind)) return a.kind === b.kind;
  if (a.kind !== b.kind) return false;
  if (a.kind === 'array') return overlapsArray(a, b);
  if (a.kind === 'set') return overlaps(a.of, b.of);
  return overlapsObject(a, b);
}

function eqArray(a, b) {
  const select = (t, i) => (t.static !== null ? (t.static[i] ?? null) : t.dynamic);
  for (const [x, y] of [[a, b], [b, a]]) {
    if (x.static === null) continue;
    for (let i = 0; i < x.static.length; i++) {
      const other = select(y, i);
      if (other === null || !eqOverlaps(x.static[i], other, true)) return false;
    }
  }
  const dynA = a.static === null ? a.dynamic : null;
  const dynB = b.static === null ? b.dynamic : null;
  return dynA === null || dynB === null || eqOverlaps(dynA, dynB, true);
}

function eqObject(a, b) {
  const select = (t, key) => (t.static ?? []).find((f) => f.key === key)?.value
    ?? (t.dynamic !== null ? t.dynamic.value : null);
  const selectConst = (t, id) => (t.consts ?? []).find((c) => c.id === id)?.value
    ?? (t.dynamic !== null ? t.dynamic.value : null);
  for (const [x, y] of [[a, b], [b, a]]) {
    for (const field of x.static ?? []) {
      const other = select(y, field.key);
      if (other === null || !eqOverlaps(field.value, other, true)) return false;
    }
    for (const entry of x.consts ?? []) {
      const other = selectConst(y, entry.id);
      if (other === null || !eqOverlaps(entry.value, other, true)) return false;
    }
  }
  return a.dynamic === null || b.dynamic === null || eqOverlaps(a.dynamic.value, b.dynamic.value, true);
}

/** Whether unification `a = b` may hold, OPA's full type-level unifies: inner kinds and static shapes
 * included ({"a": 1} = {"a": 1, "b": 2}, [1, 2] = [1, 2, 3] and [1, "a"] = [1, 2] are match errors). */
export function eqOverlaps(a, b, nested = false) {
  if (a.kind === 'function' || b.kind === 'function') return false;
  // Nested in a composite (or an output argument) a stored empty set unifies with anything
  // ([q] = [1] for q := set()); at the top it does not (q = 1 is a match error).
  if (nested && nestedEmpty(a, b)) return true;
  if (isAny(a) || isAny(b) || a.kind === 'never' || b.kind === 'never') return true;
  if (isUnion(a)) return a.of.some((member) => eqOverlaps(member, b, nested));
  if (isUnion(b)) return b.of.some((member) => eqOverlaps(a, member, nested));
  if (SCALARS.has(a.kind) || SCALARS.has(b.kind)) return a.kind === b.kind;
  if (a.kind !== b.kind) return false;
  if (a.kind === 'array') return eqArray(a, b);
  if (a.kind === 'set') return eqOverlaps(a.of, b.of, true);
  return eqObject(a, b);
}

/** `a` narrowed by also being `b`, as far as this algebra can say; `a` when it cannot. */
export function narrow(a, b) {
  if (a.declared) return b;
  // A variable first bound at any (x := input.v, x = input.v) stays any: a later x = "a"
  // does not narrow it, as the oracle answers x + 1 after it without a type error.
  if (isAny(a)) return a;
  if (isAny(b) || typeKey(a) === typeKey(b)) return a;
  if (isUnion(a)) {
    const kept = a.of.filter((member) => overlaps(member, b));
    return kept.length === 0 ? a : unionOf(kept.map((member) => narrow(member, b)));
  }
  if (isUnion(b)) {
    const kept = b.of.filter((member) => overlaps(a, member));
    return kept.length === 0 ? a : unionOf(kept.map((member) => narrow(a, member)));
  }
  return a;
}

/** The type of a value taken from a collection of type `t` (some x in t, t[_], t[k]). */
export function elementType(t) { return storedType(elementTypeInner(t)); }
function elementTypeInner(t) {
  switch (t.kind) {
    case 'any': return isUnion(t) ? unionOf(t.of.map(elementType)) : ANY;
    case 'array': return t.static !== null ? unionOf(t.static) : t.dynamic;
    case 'set': return t.of;
    case 'object': {
      const parts = (t.static ?? []).map((f) => f.value);
      parts.push(...(t.consts ?? []).map((c) => c.value));
      if (t.dynamic !== null) parts.push(t.dynamic.value);
      return parts.length === 0 ? NEVER : unionOf(parts);
    }
    default: return NEVER;
  }
}

/** The type of a key taken from a collection of type `t` (some k, v in t, t[k]). */
export function keyType(t) { return storedType(keyTypeInner(t)); }
function keyTypeInner(t) {
  switch (t.kind) {
    case 'any': return isUnion(t) ? unionOf(t.of.map(keyType)) : ANY;
    case 'array': return t.static !== null && t.static.length === 0 ? NEVER : NUMBER;
    case 'set': return t.of;
    case 'object': {
      const parts = (t.static ?? []).map(() => STRING);
      parts.push(...(t.consts ?? []).map((c) => c.key));
      if (t.dynamic !== null) parts.push(t.dynamic.key);
      return parts.length === 0 ? NEVER : unionOf(parts);
    }
    default: return NEVER;
  }
}

function meetObject(a, b) {
  const fields = new Map((a.static ?? []).map((f) => [f.key, f.value]));
  for (const field of b.static ?? []) {
    fields.set(field.key, fields.has(field.key) ? meet(fields.get(field.key), field.value) : field.value);
  }
  const consts = new Map((a.consts ?? []).map((c) => [c.id, c]));
  for (const entry of b.consts ?? []) {
    consts.set(entry.id, consts.has(entry.id)
      ? { ...entry, value: meet(consts.get(entry.id).value, entry.value) } : entry);
  }
  const dynamic = a.dynamic !== null && b.dynamic !== null
    ? { key: meet(a.dynamic.key, b.dynamic.key), value: meet(a.dynamic.value, b.dynamic.value) }
    : null;
  return {
    kind: 'object',
    static: [...fields].map(([key, value]) => ({ key, value })),
    consts: [...consts.values()],
    dynamic,
  };
}

function meetArray(a, b) {
  if (a.static !== null && b.static !== null) {
    if (a.static.length !== b.static.length) return NEVER;
    return { kind: 'array', static: a.static.map((elem, i) => meet(elem, b.static[i])), dynamic: null };
  }
  if (a.static !== null) {
    return { kind: 'array', static: a.static.map((elem) => meet(elem, b.dynamic)), dynamic: null };
  }
  if (b.static !== null) {
    return { kind: 'array', static: b.static.map((elem) => meet(a.dynamic, elem)), dynamic: null };
  }
  return arrayOfType(meet(a.dynamic, b.dynamic));
}

/** The type of a value that is both `a` and `b` (a function argument used at both types), or never. */
export function meet(a, b) {
  if (a.kind === 'function' || b.kind === 'function') return NEVER;
  if (isAny(a)) return b;
  if (isAny(b) || a.kind === 'never' || b.kind === 'never') return a.kind === 'never' || b.kind === 'never' ? NEVER : a;
  if (isUnion(a)) return unionOf(a.of.map((member) => meet(member, b)));
  if (isUnion(b)) return unionOf(b.of.map((member) => meet(a, member)));
  if (SCALARS.has(a.kind) || SCALARS.has(b.kind)) return a.kind === b.kind ? a : NEVER;
  if (a.kind !== b.kind) return NEVER;
  if (a.kind === 'array') return meetArray(a, b);
  if (a.kind === 'set') return setOfType(meet(a.of, b.of));
  return meetObject(a, b);
}
