import { patternNames } from '../../core/ast.js';
import { walk } from '../../core/ast-walk.js';
import { afterStages, onStageError } from '../../core/compile.js';
import { CODES, regoError } from '../../core/errors.js';
import { copyOf, refsAccepted, spelling } from '../../core/respell.js';
import { compareStrings } from '../../core/value.js';
import { rewriteLocals } from '../assign.js';
import { signaturesMatch } from './signatures.js';
import { constant, functionOf, nameOf, validateBuiltin } from './targets.js';

const captureTerms = new WeakMap();
const localValues = new WeakSet();

function rootsOf(program) {
  const modules = program.modules.map(({ rules }, index) => [`module-${index}.rego`, rules]);
  modules.sort(([a], [b]) => compareStrings(a, b));
  return [...modules.flatMap(([, rules]) => rules), ...program.query];
}

function forFunctionModifiers(program, visit) {
  for (const root of rootsOf(program)) {
    walk([root], (node) => {
      for (const modifier of node.with ?? []) {
        const target = functionOf(modifier.target, program.tree);
        if (target !== undefined) visit(modifier, target, root);
      }
    });
  }
}

function validateTargets(program) {
  forFunctionModifiers(program, (_, target) => validateBuiltin(target));
}

// A replacement function is read as a name. The module compiler's generic value checks see an ordinary term instead.
spelling((program) => {
  forFunctionModifiers(program, (modifier) => {
    if (functionOf(modifier.value, program.tree) !== undefined) modifier.value = constant(null);
  });
});

onStageError((stage, error, program) => {
  if (stage !== 'modules' || program.tree === null) return false;
  if (error.code !== CODES.type && error.code !== CODES.unsafeVar && error.code !== CODES.recursion) return false;
  validateTargets(program);
  return error.code === CODES.type && error.message.endsWith('used as reference, not called') && refsAccepted(program);
});

const nameTerm = (term) => term.kind === 'Var' ? term : term.head;

function builtinValues(program) {
  const values = [];
  forFunctionModifiers(program, ({ value }, _, root) => {
    if (functionOf(value, program.tree)?.kind === 'builtin') values.push({ value, root });
  });
  return values;
}

// The locals stage checks a renamed copy. Consult that spelling to distinguish a builtin name from a local value.
function markLocalValues(program) {
  const originals = builtinValues(program);
  if (originals.length === 0) return;
  const copy = { modules: copyOf(program.modules), query: copyOf(program.query), tree: program.tree };
  const rewritten = builtinValues(copy);
  rewriteLocals(copy);
  for (const [index, { value, root }] of originals.entries()) {
    const name = nameTerm(value).name;
    const parameter = root.args?.some((arg) => patternNames(arg).includes(name));
    if (parameter || nameTerm(rewritten[index].value).name !== name) localValues.add(value);
  }
}

export const replacementFunction = (value, tree) => localValues.has(value) ? undefined : functionOf(value, tree);

function hasIteration(terms) {
  let found = false;
  walk(terms, (term) => {
    if (term.kind === 'Ref' && term.path.some((key) => key.kind === 'Var')) found = true;
    return !found && !term.kind.endsWith('Compr');
  });
  return found;
}

afterStages((program) => {
  validateTargets(program);
  markLocalValues(program);
  forFunctionModifiers(program, ({ value }, target) => {
    const replacement = replacementFunction(value, program.tree);
    if (replacement && !signaturesMatch(target, replacement, program.tree)) {
      throw regoError(CODES.type, `${nameOf(target)}: arity mismatch`);
    }
  });
  for (const literal of program.query) {
    if (!literal.with.some(({ target }) => functionOf(target, program.tree) !== undefined)) continue;
    const values = literal.with.map(({ value }) => value);
    literal.parts = values;
    if (literal.kind === 'Expr' && hasIteration(values)) captureTerms.set(literal.with, literal.term);
  }
});

/** The generated assignment that captures a query value carries the original term as its right operand. */
export function iteratingCapture(literal) {
  const original = captureTerms.get(literal.with);
  if (original && literal.term?.target?.name === 'assign' && literal.term.args[1] === original) {
    return literal.term.args[0].name;
  }
  return undefined;
}
