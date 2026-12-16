// The core's safety check (compiler/modules/safety.js) counts the variable a unification `y = x` binds as needed too,
// and judges what an `every` body needs against the variables known before the body, so a variable the body binds by
// `=` reads as unsafe, where OPA binds it (`every x in xs { y = x }`). Over the respelled copy the checks read again
// (core/respell.js), such a unification inside an `every` body is spelled as the assignment `y := x`, which the check
// reads as binding y; a unification of two variables known to neither side still needs both.

import { walk } from '../../core/ast-walk.js';
import { spelling } from '../../core/respell.js';

const isEq = (term) => term?.kind === 'Call' && term.target?.kind === 'builtin' && term.target.name === 'eq' && term.args.length === 2;

// The literal `literal` (`a = b`) spelled as `v := other`, v its side that is a variable other than the loop's own,
// or an array or object pattern.
function asAssign(literal, loop) {
  const [a, b] = literal.term.args;
  const bindable = (t) => (t.kind === 'Var' && !loop.has(t.name)) || t.kind === 'ArrayTerm' || t.kind === 'ObjectTerm';
  let args;
  if (bindable(a)) args = [a, b];
  else if (bindable(b)) args = [b, a];
  else return;
  literal.term = { ...literal.term, args, target: { ...literal.term.target, name: 'assign' }, infix: ':=' };
}

spelling((program) => {
  walk([...program.modules, ...program.query], (node) => {
    if (node.kind !== 'Every') return true;
    const loop = new Set([node.key?.name, node.value?.name].filter(Boolean));
    for (const literal of node.body) if (literal.kind === 'Expr' && !literal.negated && isEq(literal.term)) asAssign(literal, loop);
    return true;
  });
});
