// Function argument type inference for L035-type-check, as OPA's checker infers it (v1/ast/check.go
// unify1): an argument variable starts untyped (null here) and the first position expecting a type of
// it fixes that type -- x + 1 number, count(x) string|array|object|set, concat("", [x]) string through
// the composite, x == "a" string. A position expecting any fixes it as any and later narrower uses no
// longer constrain it: f(x) := x + 1 if { x > 0 } accepts any x, because `>` expects any, and so do an
// alias (y := x), a ref head (x.a) and a some-in domain. A variable inside a composite checked against
// a union declaration widens instead of conflicting (concat("", [x]) after x + 1: number|string).
// A genuine conflict keeps the first type; the seeded body check then reports the later use. A call
// whose argument can never be the inferred type is `data.t.f: invalid argument(s)`. `host` is the
// checker, holding argConstraints: argument variable name to its fixed type, or null while untyped.

import { refPathText } from '../../core/text.js';
import { typeName } from '../../core/value.js';
import { groundKeyId, groundTermUnifies, groundType } from './patterns.js';
import { ANY, eqOverlaps, isAny, isUnion, setOfType, unionOf, unifies } from './types.js';

function recordVar(host, name, wanted, union) {
  if (!host.argConstraints.has(name)) return;
  const have = host.argConstraints.get(name);
  if (have === null) {
    host.argConstraints.set(name, wanted);
    if (host.firstConstraints && !host.firstConstraints.has(name)) host.firstConstraints.set(name, wanted);
  }
  else if (union && !isAny(have) && !isAny(wanted) && !unifies(have, wanted)) {
    host.argConstraints.set(name, unionOf([have, wanted]));
  }
}

function recordObject(host, term, wanted, union) {
  for (const [key, value] of term.entries) {
    const field = key.kind === 'Scalar' && typeof key.value === 'string'
      ? (wanted.static ?? []).find((f) => f.key === key.value)
      : (wanted.consts ?? []).find((c) => c.id === groundKeyId(key));
    const wantedValue = field !== undefined ? field.value
      : (wanted.dynamic !== null ? wanted.dynamic.value : undefined);
    recordConstraint(host, value, wantedValue, union);
  }
}

/** Record `term` used at type `wanted` against the argument variables it mentions. */
export function recordConstraint(host, term, wanted, union = false) {
  if (host.argConstraints === null || wanted === undefined) return;
  if (term.kind === 'Var') return recordVar(host, term.name, wanted, union);
  if (isUnion(wanted)) {
    // A composite term constrains through the union members of its own kind (concat("", [x])
    // through array[string]), widening variables already fixed to another type.
    const kind = { ArrayTerm: 'array', SetTerm: 'set', ObjectTerm: 'object' }[term.kind];
    for (const member of wanted.of) {
      if (member.kind === kind) recordConstraint(host, term, member, true);
    }
    return undefined;
  }
  if (isAny(wanted)) {
    // A composite at any fixes its variables as any (json.marshal([x]), y := [x]).
    for (const name of patternVarNames(term)) recordVar(host, name, ANY, false);
  } else if (term.kind === 'ArrayTerm' && wanted.kind === 'array') {
    term.items.forEach((item, i) => recordConstraint(
      host, item, wanted.static !== null ? wanted.static[i] : wanted.dynamic, union));
  } else if (term.kind === 'SetTerm' && wanted.kind === 'set') {
    term.items.forEach((item) => recordConstraint(host, item, wanted.of, union));
  } else if (term.kind === 'ObjectTerm' && wanted.kind === 'object') {
    recordObject(host, term, wanted, union);
  }
  return undefined;
}

/** The names a pattern binds. */
export function patternVarNames(term, out = []) {
  if (term.kind === 'Var') out.push(term.name);
  else if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') {
    term.items.forEach((item) => patternVarNames(item, out));
  } else if (term.kind === 'ObjectTerm') {
    term.entries.forEach(([, value]) => patternVarNames(value, out));
  }
  return out;
}

/** The argument type one definition contributes for argument pattern `term`. */
export function argPatternType(term, constraints) {
  switch (term.kind) {
    case 'Var': return constraints.get(term.name) ?? ANY;
    case 'Scalar': return { kind: typeName(term.value) };
    case 'ArrayTerm':
      return { kind: 'array', static: term.items.map((item) => argPatternType(item, constraints)), dynamic: null };
    case 'SetTerm': return setOfType(unionOf(term.items.map((item) => argPatternType(item, constraints))));
    case 'ObjectTerm': {
      const fields = new Map();
      const consts = new Map();
      const dynamicValues = [];
      for (const [key, value] of term.entries) {
        if (key.kind === 'Scalar' && typeof key.value === 'string') {
          fields.set(key.value, { key: key.value, value: argPatternType(value, constraints) });
        } else if (groundKeyId(key) !== null) {
          const id = groundKeyId(key);
          consts.set(id, { id, key: groundType(key), value: argPatternType(value, constraints) });
        } else dynamicValues.push(argPatternType(value, constraints));
      }
      return {
        kind: 'object',
        static: [...fields.values()],
        consts: [...consts.values()],
        dynamic: dynamicValues.length === 0 ? null : { key: ANY, value: unionOf(dynamicValues) },
      };
    }
    default: return ANY;
  }
}

/** Report a function call with the wrong number of arguments; the call's result type stands. */
export function functionArityError(host, term, env, args, arity, path, result) {
  for (const arg of args.slice(arity)) host.typeOf(arg, env, false);
  const name = refPathText(path);
  const noun = args.length === 1 ? 'argument' : 'arguments';
  host.report(host.inQuery ? `${name}: arity mismatch`
    : `function ${name} has arity ${arity}, got ${args.length} ${noun}`, term);
  return result;
}

/** Whether a given argument can never be the inferred type. A bad call argument is any
 * already, so it cannot mismatch; a composite holding one keeps its shape and can. */
export function invalidFunctionArgs(host, args, argTypes, wanted) {
  return argTypes.some((have, i) => wanted[i] !== undefined
    && (!eqOverlaps(have, wanted[i]) || !groundTermUnifies(args[i], wanted[i])));
}
