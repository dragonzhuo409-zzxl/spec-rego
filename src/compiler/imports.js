// L016-imports: Imports: `import data.…` and `import input.…`, with and without `as`, the no-op imports (`rego.v1`,
// `future.keywords.*`), their compile errors. Its row is in DESIGN.md "Leaves".
//
// The `imports` stage, the first, as OPA v1.23.0 has them:
// - the imports OPA's parser refuses, a rego_parse_error: a path with a segment that is no string (`input.x[0]`), an
//   alias that is a root document's name, a path that ends with a keyword and has no alias, a `future` import other
//   than `future.keywords` and its keywords, a `rego` import other than `rego.v1` and `rego.v2`, an aliased `future`
//   or `rego` import;
// - two imports of one module with one name (its alias, else its path's last segment) are the compile error `import
//   must not shadow import <the first, as written>`, for each later one;
// - the names of `import input.…` resolved in the module's rules (imports/resolve.js); those of `import data.…` are
//   the `modules` stage's, and the `future` and `rego` imports name nothing.

import { CODES, compileErrors, regoError } from '../core/errors.js';
import { defineStage } from '../core/registry.js';
import { refText } from '../core/rule-values.js';
import { KEYWORDS } from '../core/syntax.js';
import { compareStrings } from '../core/value.js';
import { resolveInputImports } from './imports/resolve.js';

const RESERVED = new Set(['data', 'input']);
const FUTURE_KEYWORDS = ['and', 'contains', 'every', 'if', 'in', 'not', 'or'];
const REGO_VERSIONS = new Set(['v1', 'v2']);
const TOKENS = { Var: 'var', Scalar: 'number', Ref: 'ref', Call: 'call', ArrayTerm: 'array', ObjectTerm: 'object', SetTerm: 'set' };

const isString = (term) => term.kind === 'Scalar' && typeof term.value === 'string';
const refuse = (message) => {
  throw regoError(CODES.parse, message);
};

const rootOf = (imp) => imp.path.head.name;
const segmentsOf = (imp) => imp.path.path.map((term) => term.value);
const pathText = (imp) => rootOf(imp) + refText(segmentsOf(imp)).slice('data'.length);

// The name an import gives: its alias, else its path's last segment.
const nameOf = (imp) => imp.alias ?? segmentsOf(imp).at(-1) ?? rootOf(imp);

function checkFuture(imp, segments) {
  if (segments[0] !== 'keywords' || segments.length > 2) refuse('invalid import, must be `future.keywords`');
  if (segments.length === 2 && !FUTURE_KEYWORDS.includes(segments[1])) refuse(`unexpected keyword, must be one of [${FUTURE_KEYWORDS.join(' ')}]`);
  if (imp.alias !== null) refuse('`future` imports cannot be aliased');
}

function checkRego(imp, segments) {
  if (segments.length !== 1 || !REGO_VERSIONS.has(segments[0])) {
    refuse(`invalid import \`${pathText(imp)}\`, must be one of: \`rego.v1\`, \`rego.v2\``);
  }
  if (imp.alias !== null) refuse('`rego` imports cannot be aliased');
}

// Throws the rego_parse_error OPA's parser gives the import `imp`, if any.
function checkImport(imp) {
  const odd = imp.path.path.find((term) => !isString(term));
  if (odd !== undefined) refuse(`unexpected ${TOKENS[odd.kind] ?? 'term'} token: expecting string`);
  const segments = segmentsOf(imp);
  if (rootOf(imp) === 'future') checkFuture(imp, segments);
  else if (rootOf(imp) === 'rego') checkRego(imp, segments);
  else if (imp.alias !== null && RESERVED.has(imp.alias)) refuse(`unexpected import alias, must not be a reserved name, got: ${imp.alias}`);
  else if (imp.alias === null && KEYWORDS.includes(segments.at(-1))) {
    refuse(`unexpected import path, must not end with a keyword, got: ${segments.at(-1)} (hint: import a different path or use an alias)`);
  }
}

// The compile error of each import of `module` whose name an earlier one has.
function duplicatesIn(module) {
  const first = new Map();
  const errors = [];
  for (const imp of module.imports ?? []) {
    const earlier = first.get(nameOf(imp));
    if (earlier === undefined) first.set(nameOf(imp), imp);
    else errors.push({ code: CODES.compile, message: `import must not shadow import ${pathText(earlier)}${earlier.alias === null ? '' : ` as ${earlier.alias}`}` });
  }
  return errors;
}

// The names `module`'s `import input.…` give, each with the Ref it stands for.
function inputAliases(module) {
  const aliases = new Map();
  for (const imp of (module.imports ?? []).filter((i) => rootOf(i) === 'input')) {
    if (nameOf(imp) !== 'input') aliases.set(nameOf(imp), imp.path);
  }
  return aliases;
}

/** resolveImports(program): the `imports` stage: every alias resolved to its ref, the import errors. */
export function resolveImports(program) {
  const files = program.modules.map((module, index) => ({ module, file: `module-${index}.rego` }));
  files.sort((a, b) => compareStrings(a.file, b.file));
  for (const { module } of files) (module.imports ?? []).forEach(checkImport);
  const errors = files.flatMap(({ module }) => duplicatesIn(module));
  if (errors.length > 0) throw compileErrors(errors);
  for (const { module } of files) resolveInputImports(module, inputAliases(module));
}

defineStage('imports', resolveImports);
