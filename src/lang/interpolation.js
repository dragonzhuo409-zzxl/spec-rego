// L036-interpolation: Template strings `$"…{expr}…"` and `` $`…` ``: values as text, escapes, undefined parts. Its
// row is in DESIGN.md "Leaves". The lexeme `$` reads the template whole (interpolation/scan.js), the `template` term
// parses its expressions (interpolation/parse.js), the compile checks are OPA's rewriteTemplateStrings stage's
// (interpolation/check.js), and the node Template evaluates as OPA's rewrite into internal.template_string does
// (interpolation/eval.js).

import { afterStages, onStageError } from '../core/compile.js';
import { CODES, compileErrors } from '../core/errors.js';
import { defineBuiltin, defineLexeme, defineNode, defineSyntax, stageOf } from '../core/registry.js';
import { templateErrors } from './interpolation/check.js';
import { evalTemplate, templateString } from './interpolation/eval.js';
import { hoistArguments, templateArguments } from './interpolation/hoist.js';
import { parseTemplate } from './interpolation/parse.js';
import { lexTemplate } from './interpolation/scan.js';

defineLexeme('$', lexTemplate);
defineSyntax('term', 'template', parseTemplate);
defineNode('Template', evalTemplate);
defineBuiltin('internal.template_string', { fn: templateString });

// OPA checks template strings right after it rewrites the locals: before conflicts, undefined functions, safety,
// recursion and types. The stages that run before `locals` here keep their own errors.
const EARLIER = new Set(['imports', 'locals']);
const LATER = new Set([CODES.unsafeVar, CODES.type, CODES.recursion]);

function check(program) {
  const errors = templateErrors(program);
  if (errors.length > 0) throw compileErrors(errors);
}

// OPA's locals see no variable of a template among a function's arguments (`f($"{x}") := 1 if { x := 1 }`), as
// that template is checked in the body: the stage is asked again with the templates moved there.
function relocated(program) {
  if (!templateArguments(program)) return false;
  hoistArguments(program);
  stageOf('locals')(program);
  return true;
}

onStageError((name, error, program) => {
  if (name === 'locals') return relocated(program);
  if (EARLIER.has(name) || program.tree === null) return false;
  if (name === 'modules' && !LATER.has(error?.code)) return false;
  check(program);
  return false;
});

afterStages((program) => {
  check(program);
  hoistArguments(program);
});
