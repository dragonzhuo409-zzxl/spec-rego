import { catalogueEntry } from '../../core/catalogue.js';
import { CODES, regoError } from '../../core/errors.js';
import { keysOf } from '../../core/paths.js';
import { builtinOf } from '../../core/registry.js';
import { nodeAt } from '../../core/rule-tree.js';
import { quote, refPathText } from '../../core/text.js';

const RESTRICTED = new Set(['eq', 'rego.metadata.chain', 'rego.metadata.rule']);

/** The name that identifies a resolved call or its replacement throughout a policy. */
export const nameOf = (target) => target.kind === 'builtin' ? target.name : refPathText(target.path);

export const constant = (value) => ({ kind: 'Scalar', value, text: '' });

function groundName(term) {
  if (term.kind === 'Var') return { root: term.name, path: [] };
  if (term.kind !== 'Ref' || term.head.kind !== 'Var') return undefined;
  const path = keysOf(term.path);
  return path.includes(undefined) ? undefined : { root: term.head.name, path };
}

/** Resolve a modifier's reference using the same identities as a Call target. */
export function functionOf(term, tree) {
  const name = groundName(term);
  if (name === undefined) return undefined;
  const { root, path } = name;
  if (root === 'data') {
    return nodeAt(tree, path)?.rules?.kind === 'function' ? { kind: 'function', path } : undefined;
  }
  if (root === 'input') return undefined;
  const builtin = root + refPathText(path).slice('data'.length);
  return catalogueEntry(builtin) === undefined ? undefined : { kind: 'builtin', name: builtin };
}

export function arityOf(target, tree) {
  if (target.kind === 'builtin') return catalogueEntry(target.name).arity;
  const rules = nodeAt(tree, target.path)?.rules;
  return (rules?.rules[0] ?? rules?.default)?.args?.length;
}

export function validateBuiltin(target) {
  if (target.kind !== 'builtin') return;
  const { name } = target;
  const fail = (reason) => regoError(CODES.compile, `with keyword replacing built-in function: ${reason}`);
  if (RESTRICTED.has(name)) throw fail(`replacement of ${quote(name)} invalid`);
  if (name.startsWith('internal.')) throw fail(`replacement of internal function ${quote(name)} invalid`);
  if (name === 'walk' || builtinOf(name)?.relation !== undefined) throw fail('target must not be a relation');
}

/** OPA leaves direct references to virtual rules in the modifier and dereferences them when the call consumes them. */
export function isVirtualValue(term, tree) {
  const name = groundName(term);
  return name?.root === 'data' && nodeAt(tree, name.path) !== undefined;
}
