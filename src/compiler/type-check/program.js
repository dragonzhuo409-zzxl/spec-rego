// The two stages of L035-type-check over a whole program (DESIGN.md "Compile stages"): `functions`, a call of an
// undefined function; and `types`, every rule body and the query checked with the rule and function result types
// inferred to a fixpoint (a rule's type is the union of its definitions, its else chain and its default; a set
// rule's is a set of its elements, an object rule's an object of its keys to its values). Modules are taken in
// file-name order and the query last, as OPA orders its errors; only the first error is compared, but every
// error of the stage is reported.

import { CODES, compileErrors } from '../../core/errors.js';
import { compareStrings, typeName } from '../../core/value.js';
import { walk } from '../../core/ast-walk.js';
import { collectCallErrors } from './calls.js';
import { Checker, writtenKey } from './checker.js';
import { argPatternType, patternVarNames } from './function-args.js';
import { ANY, BOOLEAN, STRING, objectOfType, setOfType, storedType, typeKey, unionOf } from './types.js';

const orderedModules = (program) => program.modules
  .map((mod, index) => ({ mod, name: `module-${index}.rego` }))
  .sort((a, b) => compareStrings(a.name, b.name))
  .map((entry) => entry.mod);

function ruleSets(tree) {
  const sets = [];
  const visit = (node) => {
    if (node.rules !== null) sets.push(node);
    for (const child of node.children.values()) visit(child);
  };
  visit(tree);
  return sets;
}

function groundPrefix(ref) {
  const prefix = [ref.head.name];
  for (const seg of ref.path) {
    if (seg.kind !== 'Scalar') break;
    prefix.push(seg.value);
  }
  return prefix;
}

function nodeOfRule(program, mod, rule) {
  let node = program.tree;
  const path = [...mod.package.path.map((seg) => seg.value), ...groundPrefix(rule.ref)];
  for (const seg of path) {
    if (node === undefined) return undefined;
    node = node.children.get(writtenKey(seg));
  }
  return node;
}

// A general ref head's type: the remaining segments wrapped around the value (or the set of
// elements). A ground-prefix segment is a static field beside a dynamic-any tail (p.q := 1
// leaves p.other any); past a non-scalar segment every segment is dynamic at its own type
// (p[x].q := 1 with x a string is object[string]object[string]number, so p.a.other is a
// number and p[1] selects nothing). `segTypes` are the segments' types in `env`.
function refHeadType(checker, rule, env, segTypes) {
  let type = rule.value !== null
    ? checker.typeOf(rule.value, env, false)
    : (rule.key !== null ? setOfType(checker.typeOf(rule.key, env, false)) : BOOLEAN);
  const path = rule.ref.path;
  for (let i = path.length - 1; i >= groundPrefix(rule.ref).length - 1; i--) {
    const seg = path[i];
    const dynamic = path.slice(0, i).some((s) => s.kind !== 'Scalar');
    if (seg.kind === 'Scalar' && typeof seg.value === 'string' && !dynamic) {
      type = { kind: 'object', static: [{ key: seg.value, value: type }], dynamic: { key: STRING, value: ANY } };
    } else if (seg.kind === 'Scalar') {
      type = objectOfType({ kind: typeName(seg.value) }, type);
    } else {
      type = objectOfType(segTypes[i] ?? ANY, type);
    }
  }
  return type;
}

// Check one definition; answer the result and argument types it contributes to its rule set. An
// else link contributes its own argument types, unioned with its rule's by the caller below.
function checkRule(checker, rule, argPatterns = null, seeds = null) {
  const env = new Map();
  const patterns = rule.args ?? argPatterns;
  const previous = checker.argConstraints;
  const previousFirst = checker.firstConstraints;
  if (patterns !== null) {
    checker.argConstraints = new Map(
      patterns.flatMap((arg) => patternVarNames(arg)).map((name) => [name, null]));
    checker.firstConstraints = new Map();
    // Inference checks with arguments at any and records what their uses fix them to; the reporting
    // check seeds each argument at its own definition's inferred type, so a conflicting later use
    // (x + 1 then count(x)) is reported against the type the first use fixed.
    patterns.forEach((arg, i) => checker.bindPattern(arg, seeds?.types[i] ?? ANY, env));
  }
  // The body is checked first (a function argument's first use there fixes its type), but the
  // head precedes it in the source, so head errors are reported before body errors.
  const errorMark = checker.errors.length;
  checker.checkBody(rule.body, env);
  const bodyErrors = checker.errors.splice(errorMark);
  const segTypes = rule.ref.path.map((seg) => checker.typeOf(seg, env, false));
  let type;
  switch (rule.kind) {
    case 'set': type = setOfType(checker.typeOf(rule.key, env, false)); break;
    case 'object':
      // The key is the head's last segment, already checked above (cloned apart by resolve).
      type = objectOfType(
        segTypes[segTypes.length - 1] ?? checker.typeOf(rule.key, env, false),
        rule.value !== null ? checker.typeOf(rule.value, env, false) : BOOLEAN,
      );
      break;
    case 'ref': type = refHeadType(checker, rule, env, segTypes); break;
    default: type = rule.value !== null ? checker.typeOf(rule.value, env, false) : BOOLEAN;
  }
  const headErrors = checker.errors.splice(errorMark);
  checker.errors.push(...headErrors, ...bodyErrors);
  const ownArgTypes = patterns === null ? []
    : patterns.map((arg) => argPatternType(arg, checker.argConstraints));
  // The seeded check seeds each argument at the type its first use fixed, not
  // the widened union later composite uses contribute to the caller type.
  const ownSeedTypes = patterns === null ? []
    : patterns.map((arg) => argPatternType(arg, checker.firstConstraints));
  let argTypes = ownArgTypes;
  checker.argConstraints = previous;
  checker.firstConstraints = previousFirst;
  let elseSeeds = null;
  if (rule.else !== null) {
    const elseResult = checkRule(checker, rule.else, patterns, seeds?.else ?? null);
    type = unionOf([type, elseResult.type]);
    argTypes = argTypes.map((argType, i) => unionOf([argType, elseResult.argTypes[i] ?? ANY]));
    elseSeeds = elseResult.seeds;
  }
  return { type, argTypes, seeds: { types: ownSeedTypes, else: elseSeeds } };
}

function inferRuleTypes(program, bad = new Set()) {
  const sets = ruleSets(program.tree);
  let ruleTypes = new Map(sets.map((node) => [node, ANY]));
  let functionArgTypes = new Map(sets.map((node) => [node, []]));
  let seedsByRule = new Map();
  for (let iteration = 0; iteration < 16; iteration++) {
    const checker = new Checker(program, ruleTypes, functionArgTypes);
    const contributions = new Map(sets.map((node) => [node, []]));
    const argContributions = new Map(sets.map((node) => [node, []]));
    seedsByRule = new Map();
    for (const mod of orderedModules(program)) {
      for (const rule of mod.rules) {
        const { type, argTypes, seeds } = checkRule(checker, rule);
        seedsByRule.set(rule, seeds);
        const node = nodeOfRule(program, mod, rule);
        if (node !== undefined && contributions.has(node)) {
          contributions.get(node).push(type);
          argContributions.get(node).push(argTypes);
        }
      }
    }
    const next = new Map(sets.map((node) => [node, bad.has(node) ? ANY
      : node.rules.kind === 'function'
        ? unionOf(contributions.get(node)) : storedType(unionOf(contributions.get(node)))]));
    const nextArgs = new Map(sets.map((node) => {
      const lists = argContributions.get(node);
      const arity = Math.max(0, ...lists.map((list) => list.length));
      return [node, Array.from({ length: arity },
        (_, i) => (bad.has(node) ? ANY : unionOf(lists.map((list) => list[i] ?? ANY))))];
    }));
    const stable = sets.every((node) => typeKey(next.get(node)) === typeKey(ruleTypes.get(node))
      && nextArgs.get(node).map(typeKey).join() === functionArgTypes.get(node).map(typeKey).join());
    ruleTypes = next;
    functionArgTypes = nextArgs;
    if (stable) break;
  }
  return { ruleTypes, functionArgTypes, seedsByRule };
}

function moduleTypeErrors(program) {
  try {
    checkTypesStage(program, false);
    return [];
  } catch (err) {
    if (err?.errors === undefined) throw err;
    return err.errors;
  }
}

// OPA compiles the modules first and never reaches the query once they fail, so a query call
// error stands only where the modules themselves are clean (call and type errors alike).
function callErrors(program) {
  const modules = orderedModules(program);
  const moduleErrors = collectCallErrors(program, modules, false);
  if (moduleErrors.length > 0) return moduleErrors;
  const errors = collectCallErrors(program, modules);
  const hasRules = modules.some((mod) => mod.rules.length > 0);
  return errors.length > 0 && hasRules && moduleTypeErrors(program).length > 0 ? [] : errors;
}

/** The `functions` stage: undefined functions and calls of a rule with the wrong arity, in OPA's order. */
export function checkFunctions(program) {
  if (program.tree === null || program.tree === undefined) return;
  const errors = callErrors(program);
  if (errors.length > 0) throw compileErrors(errors);
}

// An assign to a call, scalar or ref is the assign leaf's refusal, which OPA reports before
// undefined functions; this leaf's review must not pre-empt it.
function hasBadAssignTarget(program) {
  let bad = false;
  const visit = (node) => {
    if (node.kind === 'Call' && node.target?.name === 'assign'
      && ['Call', 'Scalar', 'Ref'].includes(node.args[0]?.kind)) bad = true;
  };
  for (const mod of program.modules) walk(mod.rules, visit);
  walk(program.query, visit);
  return bad;
}

/**
 * The modules stage checks calls and refs on face evidence before this leaf's stages run: it
 * calls every unresolved call an undefined function (including a call of a complete rule, which
 * OPA reports as an arity error), refuses a scalar argument of the wrong kind even where a
 * default or else definition makes the rule's type a union that fits, and refuses a bad builtin
 * inside an `every` body, which OPA does not type-check. Those refusals are this leaf's to
 * judge in full: when the modules stage refuses with type errors alone (rule conflicts are
 * another leaf's and stand), this leaf's own functions and types checks answer instead -- their
 * errors are thrown in place of the face-evidence ones, and where they find none the compile
 * goes on. Where they say the same, the modules refusal stands and later reviews (the assign
 * leaf's cannot-assign, which OPA reports first) still get their say.
 */
export function reviewModulesError(stage, error, program) {
  if (stage !== 'modules' || program.tree === null || program.tree === undefined) return false;
  // An unsafe variable that occurs in no module is the query's: module type errors stand first.
  if (error?.errors?.every((e) => e.code === CODES.unsafeVar)) {
    const names = new Set();
    for (const mod of program.modules) {
      walk(mod.rules, (node) => { if (node.kind === 'Var') names.add(node.name); });
    }
    const queryOnly = error.errors.every((e) => !names.has(e.message.slice(4, -10)));
    const moduleErrors = queryOnly ? moduleTypeErrors(program) : [];
    if (moduleErrors.length > 0) throw compileErrors(moduleErrors);
    return false;
  }
  const refused = error?.errors?.every((e) => e.code === CODES.type
    && !/^(conflicting rules|multiple default rules) /.test(e.message));
  if (!refused || hasBadAssignTarget(program)) return false;
  const same = (errors) => errors.length === error.errors.length
    && errors.every((e, i) => e.code === error.errors[i].code && e.message === error.errors[i].message);
  const errors = callErrors(program);
  if (errors.length > 0) {
    if (same(errors)) return false;
    throw compileErrors(errors);
  }
  try {
    checkTypes(program);
  } catch (own) {
    if (own?.errors !== undefined && same(own.errors)) return false;
    throw own;
  }
  return true;
}

/** The `types` stage: every rule body and the query type-checked. A rule whose
 * definition has a type error has type any downstream in OPA (its callers and
 * users are not refused on its inferred type), so inference and the seeded
 * check iterate until the set of such rules is stable. */
export function checkTypes(program) {
  checkTypesStage(program, true);
}

function checkTypesStage(program, includeQuery) {
  if (program.tree === null || program.tree === undefined) return;
  let bad = new Set();
  for (let round = 0; round < 8; round++) {
    const { ruleTypes, functionArgTypes, seedsByRule } = inferRuleTypes(program, bad);
    const checker = new Checker(program, ruleTypes, functionArgTypes);
    checker.collect = true;
    const nowBad = new Set();
    for (const mod of orderedModules(program)) {
      for (const rule of mod.rules) {
        const mark = checker.errors.length;
        checkRule(checker, rule, null, seedsByRule.get(rule) ?? null);
        const node = nodeOfRule(program, mod, rule);
        if (checker.errors.length > mark && node !== undefined) nowBad.add(node);
      }
    }
    const stable = nowBad.size === bad.size && [...nowBad].every((node) => bad.has(node));
    bad = nowBad;
    if (!stable && round < 7) continue;
    // The query is checked only where the modules are clean: OPA stops at the modules.
    if (includeQuery && checker.errors.length === 0) {
      checker.inQuery = true;
      checker.checkBody(program.query, new Map());
    }
    if (checker.errors.length > 0) throw compileErrors(checker.errors);
    return;
  }
}
