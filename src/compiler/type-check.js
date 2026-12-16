// L035-type-check: The type checker: arguments against builtin declarations, rule and function result types,
// undefined functions, rego_type_error (DESIGN.md "Compile stages" and "The catalogue"). It registers the
// `functions` stage (a call of an undefined function) and the `types` stage (every body checked against the
// catalogue's declarations and the rules' inferred types: invalid arguments, arity, match errors, undefined
// refs). The work lives in type-check/: types.js the algebra, patterns.js, refs.js, function-args.js
// (argument inference), checker.js, program.js.

import { onStageError } from '../core/compile.js';
import { defineStage } from '../core/registry.js';
import { checkFunctions, checkTypes, reviewModulesError } from './type-check/program.js';

defineStage('functions', checkFunctions);
defineStage('types', checkTypes);
onStageError(reviewModulesError);

export { checkFunctions, checkTypes };
