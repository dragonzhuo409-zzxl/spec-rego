// The names `import input.…` gives a module's rules (leaf L016-imports), after OPA v1.23.0's ResolveRefs: in each
// rule, a variable or a ref's head that is an import's name becomes the imported ref (`x.y` under `import input.x`
// is `input.x.y`), save where a declaration in scope has the name: an argument of the rule, a variable that a `:=`,
// a `some` or a `some … in` of its body declares (wherever in the body; a comprehension's declarations are its own),
// an `every`'s key and value inside its body. An import is the name before a rule of the same name. The `modules`
// stage resolves the names of `import data.…` itself, as it does a rule's.

import { walk } from '../../core/ast-walk.js';

const COMPREHENSIONS = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr']);
const SCOPES = new Set([...COMPREHENSIONS, 'SetTerm', 'Call']);
const isAssignment = (term) => term?.kind === 'Call' && term.args.length === 2 && term.infix === ':=';
const present = (terms) => terms.filter((term) => term !== null && term !== undefined);

// The names of the variables under `terms`, an object's keys and every comprehension left out.
function variablesOf(terms, skip = COMPREHENSIONS) {
  const names = new Set();
  walk(present(terms), (node) => {
    if (node.kind === 'Var') names.add(node.name);
    if (node.kind === 'ObjectTerm') {
      for (const name of variablesOf(node.entries.map(([, value]) => value), skip)) names.add(name);
      return false;
    }
    return !skip.has(node.kind);
  });
  return names;
}

// The names the literals `body` declare: by `:=`, `some` and `some … in`, in nested bodies too, comprehensions aside.
function declaredIn(body) {
  const names = new Set();
  const add = (set) => set.forEach((name) => names.add(name));
  walk(body, (node) => {
    if (node.kind === 'Expr' && isAssignment(node.term)) add(variablesOf([node.term.args[0]], new Set()));
    else if (node.kind === 'Some') add(variablesOf(node.vars));
    else if (node.kind === 'SomeIn') add(variablesOf([node.key, node.value]));
    return !COMPREHENSIONS.has(node.kind);
  });
  return names;
}

class Resolver {
  constructor(aliases) {
    this.aliases = aliases;
    this.ignored = [];
  }

  scoped(names, run) {
    this.ignored.push(names);
    const out = run();
    this.ignored.pop();
    return out;
  }

  // The imported ref `name` stands for here, or undefined.
  importOf(name) {
    const target = this.aliases.get(name);
    return target === undefined || this.ignored.some((names) => names.has(name)) ? undefined : target;
  }

  term(node) {
    if (node === null || node === undefined || node.kind === 'Scalar') return node;
    if (node.kind === 'Var' || node.kind === 'Ref') return this.ref(node);
    if (COMPREHENSIONS.has(node.kind)) {
      return this.scoped(declaredIn(node.body), () => {
        const out = { ...node, body: this.body(node.body) };
        for (const field of ['term', 'key', 'value']) if (node[field] !== undefined) out[field] = this.term(node[field]);
        return out;
      });
    }
    if (node.kind === 'Call') return { ...node, fn: this.term(node.fn), args: node.args.map((arg) => this.term(arg)) };
    if (node.kind === 'ArrayTerm' || node.kind === 'SetTerm') return { ...node, items: node.items.map((item) => this.term(item)) };
    if (node.kind === 'ObjectTerm') return { ...node, entries: node.entries.map(([k, v]) => [this.term(k), this.term(v)]) };
    if (node.kind === 'Template') return { ...node, parts: node.parts.map((part) => (typeof part === 'string' ? part : this.term(part))) };
    return node;
  }

  ref(node) {
    const head = node.kind === 'Var' ? node : node.head;
    const path = node.kind === 'Var' ? [] : node.path.map((term) => this.term(term));
    const target = head.kind === 'Var' ? this.importOf(head.name) : undefined;
    if (target !== undefined) return { kind: 'Ref', text: node.text, head: target.head, path: [...target.path, ...path] };
    return node.kind === 'Var' ? node : { ...node, head: this.term(node.head), path };
  }

  literal(literal) {
    const out = { ...literal, with: (literal.with ?? []).map(({ target, value }) => ({ target: this.term(target), value: this.term(value) })) };
    if (literal.kind === 'Expr') out.term = this.term(literal.term);
    else if (literal.kind === 'SomeIn') Object.assign(out, { key: this.term(literal.key), value: this.term(literal.value), domain: this.term(literal.domain) });
    else if (literal.kind === 'Every') {
      out.domain = this.term(literal.domain);
      out.body = this.scoped(variablesOf([literal.key, literal.value]), () => this.body(literal.body));
    } else if (literal.kind === 'And' || literal.kind === 'Or') Object.assign(out, { left: this.body(literal.left), right: this.body(literal.right) });
    return out;
  }

  body(literals) {
    return literals.map((literal) => this.literal(literal));
  }

  // The link `link` of a rule's chain, whose arguments are `args`, its names resolved in place.
  rule(link, args) {
    this.scoped(variablesOf(args ?? [], SCOPES), () => this.scoped(declaredIn(link.body), () => {
      link.ref = { ...link.ref, path: link.ref.path.map((term) => this.term(term)) };
      for (const field of ['key', 'value']) if (link[field] !== null && link[field] !== undefined) link[field] = this.term(link[field]);
      link.body = this.body(link.body);
    }));
  }
}

/** Resolves, in place, the names the `import input.…` of `module` give its rules: `aliases` maps each to its Ref. */
export function resolveInputImports(module, aliases) {
  if (aliases.size === 0) return;
  const resolver = new Resolver(aliases);
  for (const rule of module.rules) {
    for (let link = rule; link !== null && link !== undefined; link = link.else) resolver.rule(link, rule.args);
  }
}
