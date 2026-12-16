import { walk } from '../../core/ast-walk.js';
import { catalogueEntry } from '../../core/catalogue.js';
import { nodeAt } from '../../core/rule-tree.js';
import { isString, typeName } from '../../core/value.js';

const ANY = { kind: 'any', of: [] };

function union(types) {
  if (types.length === 0 || types.includes(ANY)) return ANY;
  return types.length === 1 ? types[0] : { kind: 'any', of: types };
}

function patternType(pattern, observed) {
  const typeOf = (term) => patternType(term, observed);
  switch (pattern?.kind) {
    case 'Var': return observed.get(pattern.name) ?? ANY;
    case 'Scalar': return { kind: typeName(pattern.value) };
    case 'ArrayTerm': return { kind: 'array', static: pattern.items.map(typeOf), dynamic: null };
    case 'SetTerm': return { kind: 'set', of: union(pattern.items.map(typeOf)) };
    case 'ObjectTerm': {
      if (pattern.entries.some(([key]) => key.kind !== 'Scalar' || !isString(key.value))) return ANY;
      const fields = pattern.entries.map(([key, value]) => ({ key: key.value, value: typeOf(value) }));
      return { kind: 'object', static: fields, dynamic: null };
    }
    default: return ANY;
  }
}

// A builtin taking a parameter directly can constrain that parameter's type in the function signature.
function observedTypes(rule) {
  const observed = new Map();
  const roots = rule.body.filter((literal) => literal.kind === 'Expr').map(({ term }) => term);
  if (rule.value !== null) roots.push(rule.value);
  walk(roots, (term) => {
    if (term.kind.endsWith('Compr')) return false;
    if (term.kind !== 'Call' || term.target?.kind !== 'builtin') return true;
    const { args } = catalogueEntry(term.target.name).decl;
    args.forEach((type, i) => {
      const operand = term.args[i];
      const unrestricted = type.kind === 'any' && type.of.length === 0;
      if (operand?.kind === 'Var' && !unrestricted && !observed.has(operand.name)) observed.set(operand.name, type);
    });
    return true;
  });
  return observed;
}

function inputTypes(target, tree) {
  if (target.kind === 'builtin') return catalogueEntry(target.name).decl.args;
  const ruleSet = nodeAt(tree, target.path).rules;
  const definitions = [...ruleSet.rules];
  if (ruleSet.default !== null) definitions.push(ruleSet.default);
  const types = definitions.map((rule) => {
    const observed = observedTypes(rule);
    return (rule.args ?? []).map((arg) => patternType(arg, observed));
  });
  return (types[0] ?? []).map((_, index) => union(types.map((args) => args[index] ?? ANY)));
}

function compatibleArrays(a, b) {
  const staticFits = (x, y) => (x.static ?? []).every((type, i) => compatible(type, y.static?.[i] ?? y.dynamic));
  return staticFits(a, b) && staticFits(b, a) && (!a.dynamic || !b.dynamic || compatible(a.dynamic, b.dynamic));
}

function compatibleObjects(a, b) {
  const fieldFits = (field, x, y) => {
    const other = y.static?.find(({ key }) => key === field.key)?.value;
    if (other !== undefined) return compatible(field.value, other);
    if (y.dynamic && compatible({ kind: 'string' }, y.dynamic.key)) return compatible(field.value, y.dynamic.value);
    return x.dynamic !== null || y.dynamic !== null;
  };
  return (a.static ?? []).every((field) => fieldFits(field, a, b))
    && (b.static ?? []).every((field) => fieldFits(field, b, a))
    && (!a.dynamic || !b.dynamic || compatible(a.dynamic.value, b.dynamic.value));
}

function compatible(a, b) {
  if (a == null || b == null) return false;
  if (a.kind === 'any') return a.of.length === 0 || a.of.some((type) => compatible(type, b));
  if (b.kind === 'any') return compatible(b, a);
  if (a.kind !== b.kind) return false;
  if (a.kind === 'array') return compatibleArrays(a, b);
  if (a.kind === 'object') return compatibleObjects(a, b);
  if (a.kind === 'set') return compatible(a.of, b.of);
  return true;
}

/** OPA checks the two input signatures, leaving the type of the replacement result unrestricted. */
export function signaturesMatch(target, replacement, tree) {
  const expected = inputTypes(target, tree);
  const given = inputTypes(replacement, tree);
  return expected.length === given.length && expected.every((type, i) => compatible(type, given[i]));
}
