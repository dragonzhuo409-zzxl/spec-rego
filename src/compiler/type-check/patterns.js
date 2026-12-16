// Patterns for L035-type-check: the type of a pattern as a value, and the bindings a pattern makes when
// matched against a type. `host` is the checker.

import { keyOf, typeName } from '../../core/value.js';
import {
  ANY, BOOLEAN, NEVER, elementType, eqOverlaps, isAny, isUnion, keyType, setOfType, unionOf,
} from './types.js';

// The type of a pattern as a value: variables are what the environment knows, composites their shape.
export function patternType(host, term, env) {
  switch (term.kind) {
    case 'Var': return env.get(term.name) ?? ANY;
    case 'Scalar': return { kind: typeName(term.value) };
    case 'ArrayTerm':
      return { kind: 'array', static: term.items.map((item) => patternType(host, item, env)), dynamic: null };
    case 'SetTerm': return setOfType(unionOf(term.items.map((item) => patternType(host, item, env))));
    case 'ObjectTerm': return objectType(host, term, env, true);
    default: return host.typeOf(term, env, false);
  }
}

/** The canonical id of a ground key term: equal keys share it (2 and 2.0, {1, 2} and {2, 1}). */
export function groundKeyId(term) {
  switch (term.kind) {
    case 'Scalar': return keyOf(term.value);
    case 'ArrayTerm': {
      const ids = term.items.map(groundKeyId);
      return ids.includes(null) ? null : `a[${ids.join(',')}]`;
    }
    case 'SetTerm': {
      const ids = term.items.map(groundKeyId);
      return ids.includes(null) ? null : `S{${[...new Set(ids)].sort().join(',')}}`;
    }
    case 'ObjectTerm': {
      const pairs = term.entries.map(([key, value]) => [groundKeyId(key), groundKeyId(value)]);
      if (pairs.some(([key, value]) => key === null || value === null)) return null;
      const entries = new Map(pairs);
      return `o{${[...entries].sort().map(([key, value]) => `${key}:${value}`).join(',')}}`;
    }
    default: return null;
  }
}

/** The type of a ground term as a value: its exact shape, const object keys included. */
export function groundType(term) {
  switch (term.kind) {
    case 'Scalar': return { kind: typeName(term.value) };
    case 'ArrayTerm': return { kind: 'array', static: term.items.map(groundType), dynamic: null };
    case 'SetTerm': return setOfType(unionOf(term.items.map(groundType)));
    case 'ObjectTerm': {
      const fields = new Map();
      const consts = new Map();
      for (const [key, value] of term.entries) {
        if (key.kind === 'Scalar' && typeof key.value === 'string') fields.set(key.value, groundType(value));
        else consts.set(groundKeyId(key), { id: groundKeyId(key), key: groundType(key), value: groundType(value) });
      }
      return {
        kind: 'object',
        static: [...fields].map(([key, value]) => ({ key, value })),
        consts: [...consts.values()],
        dynamic: null,
      };
    }
    default: return ANY;
  }
}

export function objectType(host, term, env, pattern) {
  const fields = new Map();
  const consts = new Map();
  const dynamicKeys = [];
  const dynamicValues = [];
  for (const [key, value] of term.entries) {
    const valueType = pattern ? patternType(host, value, env) : host.typeOf(value, env, false);
    if (key.kind === 'Scalar' && typeof key.value === 'string') fields.set(key.value, valueType);
    else if (isGround(key)) {
      const id = groundKeyId(key);
      consts.set(id, { id, key: groundType(key), value: valueType });
    } else {
      dynamicKeys.push(host.typeOf(key, env, false));
      dynamicValues.push(valueType);
    }
  }
  return {
    kind: 'object',
    static: [...fields].map(([key, value]) => ({ key, value })),
    consts: [...consts.values()],
    dynamic: dynamicKeys.length === 0 ? null : { key: unionOf(dynamicKeys), value: unionOf(dynamicValues) },
  };
}

export function bindPattern(host, term, type, env, declare = false) {
  if (term.kind === 'Var') {
    // A declaration inside a comprehension shadows an outer variable of the same name: it
    // replaces the captured type instead of narrowing it (the RHS/domain still read the outer).
    if (declare && host.shadow?.has(term.name)) env.set(term.name, type);
    else host.bindVar(env, term.name, type);
    return;
  }
  if (term.kind === 'ArrayTerm') {
    term.items.forEach((item, i) => bindPattern(host, item, itemType(type, i), env, declare));
    return;
  }
  if (term.kind === 'ObjectTerm') {
    for (const [key, value] of term.entries) {
      if (key.kind === 'Scalar' && typeof key.value === 'string') {
        bindPattern(host, value, fieldType(type, key.value), env, declare);
      } else {
        host.typeOf(key, env, false);
        bindPattern(host, value, elementType(type), env, declare);
      }
    }
    return;
  }
  if (term.kind !== 'Scalar') host.typeOf(term, env, false);
}

function itemType(type, index) {
  if (isUnion(type)) return unionOf(type.of.map((member) => itemType(member, index)));
  if (type.kind !== 'array') return ANY;
  return type.static !== null ? (type.static[index] ?? NEVER) : type.dynamic;
}

function fieldType(type, key) {
  if (isUnion(type)) return unionOf(type.of.map((member) => fieldType(member, key)));
  if (type.kind !== 'object') return ANY;
  const field = (type.static ?? []).find((f) => f.key === key);
  if (field !== undefined) return field.value;
  return type.dynamic !== null ? type.dynamic.value : NEVER;
}

function patternVars(term, out) {
  if (term?.kind === 'Var') out.add(term.name);
  else if (term?.kind === 'ArrayTerm') term.items.forEach((item) => patternVars(item, out));
  else if (term?.kind === 'ObjectTerm') term.entries.forEach(([, v]) => patternVars(v, out));
}

/** Names a comprehension body declares (:=, some, some-in): they shadow outer variables. */
export function declaredNames(body) {
  const out = new Set();
  for (const lit of body) {
    if (lit.kind === 'Some') lit.vars.forEach((v) => out.add(v.name));
    else if (lit.kind === 'SomeIn') { patternVars(lit.key, out); patternVars(lit.value, out); }
    else if (lit.kind === 'Expr' && lit.term.kind === 'Call' && lit.term.target?.name === 'assign') {
      patternVars(lit.term.args[0], out);
    }
  }
  return out;
}

// Until the comprehension leaves land, [x | body] parses as an array holding the set union x | body. That
// shape (a sole `|` call whose operands are not both set literals) is checked as a comprehension, so this
// leaf does not refuse programs the seed already answers; a genuine union of set literals checks normally.
export function comprMisparse(host, term, env) {
  if (term.items.length !== 1) return false;
  const item = term.items[0];
  if (item.kind !== 'Call' || item.target?.name !== 'or' || item.infix !== '|') return false;
  if (item.args.every((arg) => arg.kind === 'SetTerm')) return false;
  const inner = new Map(env);
  for (const arg of item.args) host.typeOf(arg, inner, false);
  return true;
}


// A ground literal checked element by element against a wanted type, as OPA's unify1 walks a literal that
// stayed inline: a set literal's type is only the union of its elements, so sum({1, "a"}) passes the
// type-level check (one member fits set[number]) and only this walk refuses it. A literal holding a
// variable or a ref is rewritten to a local of union type first, so it is not walked: sum({1, s}) with
// s := "a" compiles in OPA and evaluates undefined. Object fields present are checked; a missing field
// is not, as the catalogue cannot mark a declaration's fields optional or required.
export function groundTermUnifies(term, want) {
  if (isAny(want) || want.kind === 'never') return true;
  if (isUnion(want)) return want.of.some((member) => groundTermUnifies(term, member));
  switch (term.kind) {
    case 'Scalar': return eqOverlaps({ kind: typeName(term.value) }, want);
    case 'SetTerm':
      if (!isGround(term)) return true;
      return want.kind === 'set' && term.items.every((item) => groundTermUnifies(item, want.of));
    case 'ArrayTerm': return groundArrayUnifies(term, want);
    case 'ObjectTerm': return groundObjectUnifies(term, want);
    default: return true;
  }
}

function groundArrayUnifies(term, want) {
  if (!isGround(term) || want.kind !== 'array') return !isGround(term);
  if (want.static !== null && term.items.length !== want.static.length) return false;
  return term.items.every((item, i) => groundTermUnifies(item, want.static !== null ? want.static[i] : want.dynamic));
}

function groundObjectUnifies(term, want) {
  if (!isGround(term) || want.kind !== 'object') return !isGround(term);
  // A repeated key keeps its last entry, as the object value does ({2: 1, 2: "a"} is {2: "a"}).
  const entries = new Map(term.entries.map(([key, value]) => [groundKeyId(key), [key, value]]));
  return [...entries.values()].every(([key, value]) => {
    const field = key.kind === 'Scalar' && typeof key.value === 'string'
      ? (want.static ?? []).find((f) => f.key === key.value)
      : (want.consts ?? []).find((c) => c.id === groundKeyId(key));
    if (field !== undefined) return groundTermUnifies(value, field.value);
    // Against a dynamic wanted type the key itself must fit too: {"a": 1} can never be an element of
    // [{k: 1 | some k in [2]}], nor {2: 1} of [{k: 1 | some k in ["a"]}], though `=` there only fails.
    return want.dynamic !== null && eqOverlaps(groundType(key), want.dynamic.key)
      && groundTermUnifies(value, want.dynamic.value);
  });
}

function isGround(term) {
  switch (term.kind) {
    case 'Scalar': return true;
    case 'ArrayTerm':
    case 'SetTerm': return term.items.every(isGround);
    case 'ObjectTerm': return term.entries.every(([key, value]) => isGround(key) && isGround(value));
    default: return false;
  }
}

// The `in` operator: each operand checked against the collection's key or value type, a match error when
// it can never occur there, then bound at that type. A scalar or empty domain enumerates nothing and is
// never an error (1 in 2, "a" in []). `host` is the checker. Answers null on an arity mismatch.
export function checkMember(host, name, term, env, top) {
  const args = term.args;
  // Arguments are visited left to right; the match verdict waits until every argument's own
  // errors stand. An operand that already errored still match-errors ([x.b] in ["a"] reports
  // both); only a call that errored itself is any, so it alone cannot mismatch.
  const operandType = (termArg) => ({ have: patternType(host, termArg, env) });
  const mismatches = (termArg, operand, wanted) => wanted.kind !== 'never'
    && (!eqOverlaps(operand.have, wanted) || !groundTermUnifies(termArg, wanted));
  // A top call's extra argument is the boolean output: a ground non-boolean is an invalid
  // argument, unless an operand match-errored (OPA reports the match alone then).
  const finish = (index, matched) => {
    if (args.length <= index) {
      if (matched) host.report('match error', term);
      return;
    }
    host.recordConstraint(args[index], BOOLEAN);
    const before = host.errors.length;
    const have = patternType(host, args[index], env);
    if (matched) host.report('match error', term);
    else if (host.errors.length === before && (!eqOverlaps(have, BOOLEAN, true)
      || !groundTermUnifies(args[index], BOOLEAN))) {
      host.report(`${name}: invalid argument(s)`, term);
    }
    bindPattern(host, args[index], BOOLEAN, env);
  };
  if (name === 'internal.member_2' && (args.length === 2 || (args.length === 3 && top))) {
    const operand = operandType(args[0]);
    host.recordConstraint(args[1], ANY);
    const domain = host.typeOf(args[1], env, false);
    host.recordConstraint(args[0], elementType(domain));
    const matched = mismatches(args[0], operand, elementType(domain));
    bindPattern(host, args[0], elementType(domain), env);
    finish(2, matched);
    return BOOLEAN;
  }
  if (name === 'internal.member_3' && (args.length === 3 || (args.length === 4 && top))) {
    const key = operandType(args[0]);
    const value = operandType(args[1]);
    host.recordConstraint(args[2], ANY);
    const domain = host.typeOf(args[2], env, false);
    host.recordConstraint(args[0], keyType(domain));
    host.recordConstraint(args[1], elementType(domain));
    const matched = mismatches(args[0], key, keyType(domain))
      || mismatches(args[1], value, elementType(domain));
    bindPattern(host, args[0], keyType(domain), env);
    bindPattern(host, args[1], elementType(domain), env);
    finish(3, matched);
    return BOOLEAN;
  }
  return null;
}

/** Declared name -> captured outer type, for one comprehension body checked against `env`. */
export function shadowMap(body, env) {
  return new Map([...declaredNames(body)].map((name) => [name, env.get(name)]));
}

/** Restore shadowed names to their captured type: pre-declaration uses read the outer variable. */
export function resetShadow(shadow, working) {
  if (shadow === null) return;
  for (const [name, type] of shadow) {
    if (type === undefined) working.delete(name); else working.set(name, type);
  }
}

/** Report `${name}: invalid argument(s)` as OPA orders it: before a function-as-reference error
 * inside the call (count(f)), except an infix call (f + 1), where the reference stands first. */
export function reportInvalid(host, name, term, mark) {
  const at = host.errors.findIndex((e, i) => i >= mark && e.message.includes('used as reference'));
  host.report(`${name}: invalid argument(s)`, term);
  if (at >= 0 && !(term.infix && name !== 'equal')) host.errors.splice(at, 0, host.errors.pop());
}
