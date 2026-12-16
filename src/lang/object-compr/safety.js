// The unsafe variables of object comprehensions, as OPA's compiler finds them before it runs a program
// (v1/ast/compile.go: rewriteComprehensionTerms, then the safety check's bodySafetyTransformer). A key or a value that
// needs evaluation is first moved to the end of the body (`$key = key`, `$value = value`); a variable of what stays
// in the head must then occur in the body or be visible around the comprehension (a rule's argument, a variable of a
// literal before the one holding it, in the enclosing body or an enclosing comprehension's body), else it is
// `var x is unsafe`. The body, moved parts included, must bind each variable it reads, the visible ones bound: the
// core's check of a body (compiler/modules/safety.js checkUnsafe), which never looks inside a comprehension, decides.

import { checkUnsafe } from '../../compiler/modules/safety.js';
import { walk } from '../../core/ast-walk.js';
import { afterStages } from '../../core/compile.js';
import { CODES, compileErrors } from '../../core/errors.js';

const SCOPES = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr', 'Every']);
const DOCUMENTS = new Set(['input', 'data']);

/** Whether evaluating `term` takes more than reading its variables: a ref, a call or a closure is in it. */
export function needsEval(term) {
  let hit = false;
  walk([term], (n) => {
    hit ||= n.kind === 'Ref' || n.kind === 'Call' || SCOPES.has(n.kind);
    return !hit;
  });
  return hit;
}

// The variable names of `terms`, left to right, as OPA's safety check counts them: none inside a scope of its own,
// none naming a called function or a `with` target; a wildcard only when `wildcards`.
function varNames(terms, wildcards) {
  const out = [];
  const take = (n) => {
    if (n.kind === 'Var' && !DOCUMENTS.has(n.name) && (wildcards || !n.name.startsWith('_$'))) out.push(n.name);
    if (n.kind === 'Every') walk([n.domain], take);
    if (n.kind === 'Call') walk(n.args, take);
    const modified = Array.isArray(n.with) && n.with.length > 0;
    if (modified) walk([{ ...n, with: [] }, ...n.with.map((m) => m.value)], take);
    return !SCOPES.has(n.kind) && n.kind !== 'Call' && !modified;
  };
  walk(terms, take);
  return out;
}

const variable = (name) => ({ kind: 'Var', name, text: name });
const call = (name, infix, args) => ({
  kind: 'Call', text: '', infix, args, target: { kind: 'builtin', name },
  fn: { kind: 'Ref', text: name, head: variable(name), path: [] },
});
const literal = (term) => ({ kind: 'Expr', text: '', negated: false, with: [], term });

class ObjectSafety {
  constructor(tree) {
    this.tree = tree;
  }

  refuse(errors) {
    throw compileErrors(errors.map(({ code, message }) => ({ code, message: message.replace(/^var _\$\d+ /, 'var _ ') })));
  }

  // One object comprehension, with the names `visible` around it.
  check(node, visible) {
    const parts = [['$key', node.key], ['$value', node.value]];
    const moved = parts.filter(([, t]) => needsEval(t)).map(([name, t]) => literal(call('eq', '=', [variable(name), t])));
    const kept = parts.filter(([, t]) => !needsEval(t)).map(([, t]) => t);
    const bodyNames = new Set(varNames([...node.body, ...moved], false));
    const stray = varNames(kept, true).find((v) => !bodyNames.has(v) && !visible.has(v));
    if (stray !== undefined) this.refuse([{ code: CODES.unsafeVar, message: `var ${stray} is unsafe` }]);
    const bound = literal(call('assign', ':=', [{ kind: 'ArrayTerm', text: '', items: [...visible].map(variable) }, { kind: 'Scalar', text: 'null', value: null }]));
    const errors = [];
    checkUnsafe([], this.tree, [bound, ...node.body, ...moved], errors);
    if (errors.length > 0) this.refuse(errors);
  }

  // A body's literals in order, each seeing `visible` and the names of those before it; answers the body's names.
  body(literals, visible) {
    let names = new Set(visible);
    for (const lit of literals) {
      this.inside([lit], names);
      names = new Set([...names, ...varNames([lit], false)]);
    }
    return names;
  }

  // The scopes under `nodes`: a comprehension's head is read after its body, so it sees the body's names.
  inside(nodes, visible) {
    const scopes = [];
    walk(nodes, (n) => !(SCOPES.has(n.kind) && scopes.push(n)));
    for (const scope of scopes) {
      if (scope.kind === 'Every') {
        this.inside([scope.domain], visible);
        this.body(scope.body, new Set([...visible, ...varNames([scope.key, scope.value].filter(Boolean), false)]));
        continue;
      }
      if (scope.kind === 'ObjectCompr') this.check(scope, visible);
      const seen = this.body(scope.body, visible);
      this.inside([scope.term, scope.key, scope.value].filter((t) => t?.kind !== undefined), seen);
    }
  }
}

afterStages((program) => {
  const safety = new ObjectSafety(program.tree);
  for (const { rules } of program.modules) {
    for (const first of rules) {
      for (let rule = first; rule; rule = rule.else) {
        const seen = safety.body(rule.body, new Set(varNames(rule.args ?? [], false)));
        safety.inside([...rule.ref.path, rule.key, rule.value].filter((t) => t?.kind !== undefined), seen);
      }
    }
  }
  safety.body(program.query, new Set());
});
