// The variables of an `every` that a rule of the package or an import is named as too (`every user in users { … }`
// beside a rule `user`). They are the loop's own (in its domain too, where they have no value yet); the core resolves
// the body around the loop with them as its locals, so that `user` after the loop no longer reads the rule. Before
// anything is resolved such a variable is named apart in its loop, the name it is written by kept as its source, which
// the messages of the compile's errors give it. So is one its own domain reads (`every x in input.o[x] { … }`) with no
// variable of that name declared around the loop: the loop binds it, and nothing after the loop reads it. And so is one
// the loop's body declares (`j := 1; every x in xs { j := x + 1; … }`) where the clause has another of that name.

import { walk } from '../../core/ast-walk.js';
import { onStageError } from '../../core/compile.js';
import { ruleOf } from '../../core/registry.js';

let count = 0;

// Names the variables `names` apart in `nodes`.
function nameApart(names, nodes) {
  const fresh = new Map();
  for (const name of names) {
    count += 1;
    fresh.set(name, `${name}$l${count}`);
  }
  if (fresh.size === 0) return;
  walk(nodes.filter(Boolean), (node) => {
    const name = node.kind === 'Var' ? fresh.get(node.name) : undefined;
    if (name !== undefined) Object.assign(node, { source: node.source ?? node.name, name });
    return true;
  });
}

// The names of the variables under `nodes`, the node `left` left out.
function namesIn(nodes, left = null) {
  const out = new Set();
  walk(nodes.filter(Boolean), (node) => {
    if (node.kind === 'Var') out.add(node.name);
    return node !== left;
  });
  return out;
}

const isAssign = (literal) => literal.kind === 'Expr' && literal.term?.kind === 'Call' && literal.term.infix === ':=';

// The patterns whose variables the literal `literal` assigns or declares.
function patternsOf(literal) {
  if (isAssign(literal)) return [literal.term.args[0]];
  return literal.kind === 'Some' ? literal.vars : literal.kind === 'SomeIn' ? [literal.key, literal.value] : [];
}

// The names the clause `clause` of a rule declares: its arguments, and what its body's literals assign or declare.
const declaredBy = (clause) => namesIn([...(clause.args ?? []), ...(clause.body ?? []).flatMap(patternsOf)]);

// The names the body of `loop` declares before it reads one of them, its key and value not among them.
function ownOf(loop) {
  const own = new Set();
  const read = namesIn([loop.key, loop.value]);
  for (const literal of loop.body) {
    const patterns = patternsOf(literal);
    const others = isAssign(literal) ? [literal.term.args[1]] : [literal.domain];
    const modifiers = (literal.with ?? []).flatMap(({ target, value }) => [target, value]);
    for (const name of namesIn([...(patterns.length > 0 ? others : [literal]), ...modifiers])) read.add(name);
    for (const name of namesIn(patterns)) if (!read.has(name)) own.add(name);
  }
  return [...own];
}

// Whether the domain of `loop`, a literal of the body of `clause`, names the variable `name` of the loop, which the
// clause does not declare.
const readsItself = (loop, name, clause) => (clause.body ?? []).includes(loop) && namesIn([loop.domain]).has(name) && !declaredBy(clause).has(name);

const samePackage = (a, b) => a.length === b.length && a.every((seg, i) => seg.value === b[i].value);

// Names the variables of the loops under `nodes` apart that `isTaken(name, loop)` says are another's too, and those a
// loop's body declares that the nodes around it name, but where `isRule(name)` says it is a rule they name: OPA takes
// that for the loop's variable.
function nameLoops(nodes, isTaken, isRule) {
  walk(nodes, (node) => {
    if (node.kind === 'Every') {
      const loopVars = [node.key, node.value].filter((v) => v !== null && isTaken(v.name, node)).map(({ name }) => name);
      nameApart(loopVars, [node.key, node.value, node.domain, ...node.body]);
      const own = ownOf(node);
      const around = own.length > 0 ? namesIn(nodes, node) : new Set();
      nameApart(own.filter((name) => around.has(name) && !isRule(name)), node.body);
    }
    return true;
  });
}

function nameLoopsApart({ modules, query }) {
  for (const module of modules) {
    const names = new Set((module.imports ?? []).map(({ alias, path }) => alias ?? path.path.at(-1)?.value));
    const siblings = modules.filter((other) => samePackage(other.package.path, module.package.path));
    for (const rule of siblings.flatMap(({ rules }) => rules)) names.add(rule.ref.head.name);
    for (const rule of module.rules) {
      for (let clause = rule; clause; clause = clause.else) {
        const owner = clause;
        const nodes = [...(clause.args ?? []), ...clause.ref.path, clause.key, clause.value, ...(clause.body ?? [])].filter(Boolean);
        const declared = declaredBy(clause);
        nameLoops(nodes, (name, loop) => names.has(name) || readsItself(loop, name, owner), (name) => names.has(name) && !declared.has(name));
      }
    }
  }
  nameLoops(query, () => false, () => false);
}

const complete = ruleOf('complete');
const { prepare } = complete;
complete.prepare = (program) => {
  nameLoopsApart(program);
  prepare?.(program);
};

/** The text `text` with each variable named apart in it called as it is written. */
export const asWritten = (text) => text.replace(/\$l\d+/g, '');

onStageError((stage, error) => {
  if (!Array.isArray(error?.errors)) return false;
  const errors = error.errors.map(({ code, message }) => ({ code, message: asWritten(message) }));
  Object.assign(error, { errors, message: errors[0].message });
  return false;
});
