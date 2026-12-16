// Validation uses the compiled rule tree. It also runs when an older compile check rejects a masked reference.

import { mapChildren } from '../../core/ast.js';
import { walk } from '../../core/ast-walk.js';
import { catalogueEntry } from '../../core/catalogue.js';
import { afterStages, onStageError } from '../../core/compile.js';
import { CODES, regoError } from '../../core/errors.js';
import { keysOf, startsWith } from '../../core/paths.js';
import { stageOf } from '../../core/registry.js';
import { copyOf, refsAccepted, spelling } from '../../core/respell.js';
import { childOf, nodeAt } from '../../core/rule-tree.js';
import { refPathText } from '../../core/text.js';

const refRoot = (target) => target.kind === 'Var' ? target.name : target.head?.name;

export function targetOf(target, tree) {
  const root = refRoot(target);
  const path = keysOf(target.path ?? []);
  let kind = root;
  if (root === 'data') {
    if (!path.includes(undefined) && nodeAt(tree, path)?.rules?.kind === 'function') kind = 'function';
  } else if (root !== 'input') {
    const name = path.includes(undefined) ? '' : root + refPathText(path).slice('data'.length);
    if (catalogueEntry(name) === undefined) {
      throw regoError(CODES.type, 'with keyword target must reference existing input, data, or a function');
    }
    kind = 'function';
  }
  return { kind, path };
}

function validateTarget(target, tree) {
  const { path } = targetOf(target, tree);
  if (refRoot(target) !== 'data') return;
  let current = tree;
  for (let index = 0; index < path.length - 1; index += 1) {
    if (path[index] === undefined) return;
    current = childOf(current, path[index]);
    if (current === undefined) return;
    if (current.rules !== null) {
      throw regoError(CODES.compile, 'with keyword cannot partially replace virtual document(s)');
    }
  }
}

function validateTargets(program) {
  const ordered = program.modules.map((mod, index) => ({ mod, file: `module-${index}.rego` }));
  ordered.sort((a, b) => a.file < b.file ? -1 : a.file > b.file ? 1 : 0);
  const roots = [...ordered.flatMap(({ mod }) => mod.rules), ...program.query];
  walk(roots, (node) => {
    for (const { target } of node.with ?? []) validateTarget(target, program.tree);
  });
}

// On the check's copy, give reads below a replaced data path a value head. Their actual heads stay rooted in data.
function spellWithRefs(program, headNode = { kind: 'Scalar', value: null, text: '' }) {
  const visit = (node, replaced = []) => {
    const overrides = (node.with ?? []).filter(({ target }) => refRoot(target) === 'data')
      .map(({ target }) => keysOf(target.path));
    const scoped = [...replaced, ...overrides];
    const mapped = mapChildren(node, (child) => visit(child, scoped));
    if (node.kind === 'Call') mapped.fn = node.fn;
    if (node.with?.length > 0) {
      mapped.with = node.with.map(({ target, value }) => ({ target, value: visit(value, replaced) }));
    }
    if (node.kind !== 'Ref' || refRoot(node) !== 'data') return mapped;
    const path = keysOf(node.path);
    if (scoped.some((target) => startsWith(path, target))) {
      return { ...mapped, head: headNode };
    }
    return mapped;
  };
  for (const mod of program.modules) mod.rules = mod.rules.map((node) => visit(node));
  program.query = program.query.map((node) => visit(node));
}

function hasDataReplacement(program) {
  let found = false;
  walk([...program.modules.flatMap((mod) => mod.rules), ...program.query], (node) => {
    if (node.with?.some(({ target }) => refRoot(target) === 'data')) found = true;
    return !found;
  });
  return found;
}

function typesAcceptedWithDocs(program) {
  const typesStage = stageOf('types');
  if (typesStage === undefined) return false;
  const copy = { modules: copyOf(program.modules), query: copyOf(program.query), tree: program.tree };
  spellWithRefs(copy, { kind: 'Var', name: 'input', text: 'input' });
  try {
    typesStage(copy);
    return true;
  } catch {
    return false;
  }
}

spelling((program) => spellWithRefs(program));
onStageError((stage, error, program) => {
  if (program.tree === null) return false;
  if (stage === 'types') {
    validateTargets(program);
    return error.code === CODES.type && hasDataReplacement(program) && typesAcceptedWithDocs(program);
  }
  if (stage !== 'modules') return false;
  if (![CODES.unsafeVar, CODES.type, CODES.recursion].includes(error.code)) return false;
  validateTargets(program);
  return error.code === CODES.type && error.message.startsWith('undefined ref:')
    && hasDataReplacement(program) && refsAccepted(program);
});

export const iteratingReplacements = new WeakSet();

function hasIteration(terms) {
  let iterates = false;
  walk(terms, (node) => {
    if (node.kind === 'Ref' && node.path.some((key) => key.kind === 'Var')) iterates = true;
    return !iterates && !node.kind.endsWith('Compr');
  });
  return iterates;
}

afterStages((program) => {
  validateTargets(program);
  for (const literal of program.query) {
    if (literal.with.length === 0) continue;
    const values = literal.with.map(({ value }) => value);
    // Query binding collection reads AST parts before evaluation.
    literal.parts = values;
    if (hasIteration(values)) iteratingReplacements.add(literal.with);
  }
});
