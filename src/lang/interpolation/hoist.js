// A template string among a function's arguments, `f($"{x}") := 1 if { x := "a" }`, is checked once the body has
// run, as OPA moves a call out of a rule's head into its body: the argument becomes a fresh variable and the body
// ends with `<variable> = <template>`.

import { UNIFY } from '../../core/syntax.js';

let fresh = 0;

function unify(left, right) {
  const fn = { kind: 'Ref', text: UNIFY, head: { kind: 'Var', name: UNIFY, text: UNIFY }, path: [] };
  const term = { kind: 'Call', text: right.text, fn, args: [left, right], target: { kind: 'builtin', name: UNIFY }, infix: '=' };
  return { kind: 'Expr', text: right.text, term, negated: false, with: [] };
}

// `term` with each template outside a closure made a fresh variable, its equation added to `moved`.
function apart(term, moved) {
  if (term.kind === 'Template') {
    fresh += 1;
    const v = { kind: 'Var', name: `$template${fresh}`, text: term.text };
    moved.push(unify(v, term));
    return v;
  }
  if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') return { ...term, items: term.items.map((t) => apart(t, moved)) };
  if (term.kind === 'ObjectTerm') return { ...term, entries: term.entries.map(([k, v]) => [apart(k, moved), apart(v, moved)]) };
  return term;
}

function hoistRule(rule) {
  if (rule.args !== undefined && rule.args !== null) {
    const moved = [];
    const args = rule.args.map((arg) => apart(arg, moved));
    if (moved.length > 0) {
      rule.args = args;
      rule.body = [...rule.body, ...moved];
    }
  }
  if (rule.else) hoistRule(rule.else);
}

const holds = (term) => term.kind === 'Template' || (term.kind === 'ArrayTerm' && term.items.some(holds))
  || (term.kind === 'SetTerm' && term.items.some(holds)) || (term.kind === 'ObjectTerm' && term.entries.flat().some(holds));
const ruleHolds = (rule) => (rule.args ?? []).some(holds) || (rule.else ? ruleHolds(rule.else) : false);

/** Whether a function of `program` has a template among its arguments. */
export const templateArguments = (program) => program.modules.some((module) => module.rules.some(ruleHolds));

/** Moves the templates of every function's arguments into its body, in place. */
export function hoistArguments(program) {
  for (const module of program.modules) module.rules.forEach(hoistRule);
}
