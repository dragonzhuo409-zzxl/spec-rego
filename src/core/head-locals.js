// The locals OPA's compiler gives rule head refs (its RewriteRuleHeadRefs stage, the first to draw on the compiler's
// local variable generator): each segment of a head ref after the rule's name that is neither a variable nor a
// scalar (a ref, a call, a collection, a template) becomes a fresh local `__local<n>__`, n counted from 0 over the
// modules in the order of their file names and their rules in order, a name some module already uses as a variable
// skipped. A compile error that names such a rule (a conflict, a recursion) shows the local in that segment's place.

import { walk } from './ast-walk.js';

const LOCAL = /^__local\d+__$/;

const fileName = (i) => `module-${i}.rego`;

/** The indexes of `modules` in the order of their file names. */
function fileOrder(modules) {
  return modules.map((_, i) => i).sort((a, b) => (fileName(a) < fileName(b) ? -1 : fileName(a) > fileName(b) ? 1 : a - b));
}

/** The names of the form `__local<n>__` that `modules` use as variables. */
export function usedLocals(modules) {
  const used = new Set();
  walk(modules, (node) => {
    if (node.kind === 'Var' && LOCAL.test(node.name)) used.add(node.name);
  });
  return used;
}

/** A generator of fresh locals, from `__local<next>__` on, each name of `used` skipped. */
export function localGenerator(used, next = 0) {
  let n = next;
  return () => {
    for (;;) {
      const name = `__local${n}__`;
      n += 1;
      if (!used.has(name)) return name;
    }
  };
}

/** Whether OPA leaves the head ref segment `seg` in place (a variable or a scalar). */
export const keptSegment = (seg) => seg.kind === 'Var' || seg.kind === 'Scalar';

/**
 * The head locals of `modules`: {names, fresh}, names a Map from each replaced head ref segment to its local's
 * name, fresh the generator the compiler's later rewrites go on drawing from.
 */
export function headLocals(modules) {
  const fresh = localGenerator(usedLocals(modules));
  const names = new Map();
  for (const i of fileOrder(modules)) {
    for (const rule of modules[i].rules) {
      for (let r = rule; r !== null && r !== undefined; r = r.else) {
        for (const seg of r.ref.path) if (!keptSegment(seg) && !names.has(seg)) names.set(seg, fresh());
      }
    }
  }
  return { names, fresh };
}
