// The walk of the `declarations` stage over one body and everything nested in it, in the order OPA's rewriteLocalVars
// visits it (v1/ast/compile.go): a stack of scopes holds each name met so far, how it was met (an argument, a
// variable only referenced, one assigned by `:=`, one declared by `some`), and whether a later term used it. A
// declaration of a name the innermost scope already holds is an error; a declared variable no term of its body uses is
// reported once the body ends, unless an error came before it. Names are the source's: the `locals` stage has renamed
// nested locals apart, keeping each one's source name.

export const ARG = 'arg';
export const SEEN = 'seen';
export const ASSIGNED = 'assigned';
export const DECLARED = 'declared';

const AGAIN = {
  [ARG]: (v) => `arg ${v} redeclared`,
  [SEEN]: (v) => `var ${v} referenced above`,
  [ASSIGNED]: (v) => `var ${v} assigned above`,
  [DECLARED]: (v) => `var ${v} declared above`,
};

const SKIP = new Set(['kind', 'text', 'target', 'module', 'name', 'infix', 'default', 'assign', 'negated', 'multiline', 'source', 'line', 'with']);
const CLOSURES = new Set(['ArrayCompr', 'SetCompr', 'ObjectCompr']);
// A template is a comprehension for each of its expressions.
const OWN_BODIES = new Set([...CLOSURES, 'Template']);
const ROOTS = new Set(['input', 'data']);

/** The source name of the Var `v`. */
export const nameOf = (v) => v.source ?? v.name;
const isWildcard = (name) => name.startsWith('_$');
const shown = (name) => (isWildcard(name) ? '_' : name);
const isNode = (x) => x !== null && typeof x === 'object' && typeof x.kind === 'string';

/** Whether `t` is the bare ref of a root document, `input` or `data`. */
export const isRootRef = (t) => t.kind === 'Ref' && t.path.length === 0 && t.head.kind === 'Var' && ROOTS.has(t.head.name);

const isAssign = (lit) => lit.kind === 'Expr' && lit.term?.kind === 'Call' && lit.term.infix === ':=';

/**
 * The names of the variables in `t`, in source order: `refHeads` false leaves out a ref's head variable, `objectKeys`
 * false an object's keys, `closures` false the comprehensions and the templates, `wildcards` false every `_`.
 */
export function varsOf(t, opts = {}, out = []) {
  if (Array.isArray(t)) {
    for (const x of t) varsOf(x, opts, out);
    return out;
  }
  if (t === null || typeof t !== 'object' || t.kind === 'Scalar') return out;
  if (t.kind === 'Var') {
    if (opts.wildcards !== false || !isWildcard(nameOf(t))) out.push(nameOf(t));
    return out;
  }
  if (OWN_BODIES.has(t.kind) && opts.closures === false) return out;
  if (t.kind === 'Ref' && opts.refHeads === false && t.head.kind === 'Var') return varsOf(t.path, opts, out);
  if (t.kind === 'ObjectTerm' && opts.objectKeys === false) return varsOf(t.entries.map((e) => e[1]), opts, out);
  for (const [k, v] of Object.entries(t)) if (!SKIP.has(k)) varsOf(v, opts, out);
  return out;
}

// The names a literal declares, as OPA's declaredVars reads them: `:=` targets, `some` variables, `some … in` patterns.
function declaredBy(lit) {
  if (isAssign(lit)) return varsOf(lit.term.args[0]);
  if (lit.kind === 'Some') return varsOf(lit.vars);
  if (lit.kind === 'SomeIn') return varsOf([lit.key, lit.value]);
  return [];
}

/** The names the head `outputs` of a rule reads from its body: those a comprehension in it declares are its own. */
export function namesRead(outputs) {
  if (Array.isArray(outputs)) return outputs.flatMap(namesRead);
  if (outputs === null || typeof outputs !== 'object' || outputs.kind === 'Scalar') return [];
  if (outputs.kind === 'Var') return [nameOf(outputs)];
  const names = Object.entries(outputs).filter(([field]) => !SKIP.has(field)).flatMap(([, value]) => namesRead(value));
  if (!CLOSURES.has(outputs.kind)) return names;
  const own = new Set(outputs.body.flatMap(declaredBy));
  return names.filter((name) => !own.has(name));
}

/** A stack of scopes, each a Map from a name to its entry {name, occ, used}. */
export class Scopes {
  constructor(frame = new Map()) {
    this.frames = [frame];
  }

  push() {
    this.frames.push(new Map());
  }

  pop() {
    this.frames.pop();
  }

  top() {
    return this.frames[this.frames.length - 1];
  }

  /** The innermost entry of `name`, or undefined. */
  lookup(name) {
    for (let i = this.frames.length - 1; i >= 0; i--) {
      const entry = this.frames[i].get(name);
      if (entry !== undefined) return entry;
    }
    return undefined;
  }

  insert(name, occ) {
    this.top().set(name, { name, occ, used: false });
  }
}

/** The checker of one rule's body (or the query): `errs` its errors, `unused` its unused declarations, [{node, message}]. */
export class Checker {
  constructor(scopes = new Scopes()) {
    this.scopes = scopes;
    this.errs = [];
    this.unused = [];
  }

  error(node, message) {
    this.errs.push({ node, message });
  }

  /** Declares `name` as `occ` in the innermost scope; false (an error at `node`) when the scope already holds it. */
  declare(name, occ, node) {
    const prior = this.scopes.top().get(name);
    if (prior !== undefined) {
      this.error(node, AGAIN[prior.occ](shown(name)));
      return false;
    }
    this.scopes.insert(name, occ);
    return true;
  }

  reference(name) {
    const entry = this.scopes.lookup(name);
    if (entry !== undefined) entry.used = true;
    else this.scopes.insert(name, SEEN);
  }

  /** Every term in `t`: references noted, comprehensions checked in scopes of their own. */
  term(t) {
    if (Array.isArray(t)) {
      for (const x of t) this.term(x);
      return;
    }
    if (t === null || typeof t !== 'object' || t.kind === 'Scalar') return;
    if (t.kind === 'Var') this.reference(nameOf(t));
    else if (t.kind === 'Ref') this.ref(t);
    else if (t.kind === 'Call') this.call(t);
    else if (CLOSURES.has(t.kind)) this.closure(t);
    else if (isNode(t) && 'negated' in t && 'with' in t) this.literal(t);
    else for (const [k, v] of Object.entries(t)) if (!SKIP.has(k)) this.term(v);
  }

  ref(t) {
    if (!isRootRef(t)) {
      this.term(t.head);
      this.term(t.path);
      return;
    }
    const entry = this.scopes.lookup(t.head.name);
    if (entry !== undefined && entry.occ !== SEEN) entry.used = true;
  }

  call(t) {
    const fn = t.fn;
    if (fn.kind === 'Ref' && varsOf(fn).some((v) => (this.scopes.lookup(v)?.occ ?? SEEN) !== SEEN)) {
      const path = fn.path.map((s) => (typeof s.value === 'string' ? `.${s.value}` : `[${s.text}]`)).join('');
      this.error(t, `called function ${fn.head.text ?? fn.head.name}${path} shadowed`);
    }
    this.operands(t);
  }

  operands({ fn, args }) {
    this.term(fn);
    this.term(args);
  }

  closure(t) {
    const outputs = t.kind === 'ObjectCompr' ? [t.key, t.value] : [t.term];
    this.scopes.push();
    this.body(t.body, new Set(varsOf(outputs)));
    this.term(outputs);
    this.scopes.pop();
  }

  /** The literals of a body, then the declarations of its scope no term used. */
  body(literals, used) {
    for (const lit of literals) this.literal(lit);
    this.checkUnused(literals, used);
  }

  literal(lit) {
    if (lit.kind === 'Some') this.some(lit);
    else if (lit.kind === 'SomeIn') this.someIn(lit);
    else if (lit.kind === 'Every') this.every(lit);
    else if ((lit.kind === 'And' || lit.kind === 'Or') && Array.isArray(lit.left)) this.logic(lit);
    else if (isAssign(lit)) this.assign(lit);
    else {
      // A call that is the literal itself may name a local: OPA then finds no function of that name, a later stage's.
      if (lit.kind === 'Expr' && lit.term?.kind === 'Call') this.operands(lit.term);
      else for (const [k, v] of Object.entries(lit)) if (!SKIP.has(k)) this.term(v);
      this.withs(lit, true);
    }
  }

  // `and`/`or` (L037-logic-ops): a body in braces is a scope of its own, as a comprehension's body is; an operand
  // without braces is read in place.
  logic(lit) {
    if (lit.group) {
      this.scopes.push();
      this.body(lit.left, new Set());
      this.scopes.pop();
    } else for (const inner of [...lit.left, ...lit.right]) this.literal(inner);
    this.withs(lit, true);
  }

  withs(lit, targets) {
    for (const w of lit.with ?? []) {
      if (targets) this.term(w.target);
      this.term(w.value);
    }
  }

  assign(lit) {
    if (lit.negated) {
      this.error(lit, 'cannot assign vars inside negated expression');
      return;
    }
    const [lhs, rhs] = lit.term.args;
    this.term(rhs);
    this.withs(lit, false);
    this.target(lhs);
  }

  target(t) {
    if (t.kind === 'Var') this.declare(nameOf(t), ASSIGNED, t);
    else if (isRootRef(t)) this.declare(t.head.name, ASSIGNED, t);
    else if (t.kind === 'ArrayTerm') for (const x of t.items) this.target(x);
    else if (t.kind === 'ObjectTerm') for (const [, v] of t.entries) this.target(v);
  }

  some(lit) {
    for (const v of lit.vars) if (!this.declare(nameOf(v), DECLARED, lit)) return;
  }

  // `some k, v in xs` is OPA's `v = xs[k]`: its patterns' variables are declared, unless the domain names one too.
  someIn(lit) {
    const patterns = [lit.key, lit.value];
    const domain = new Set(varsOf(lit.domain, { closures: false, wildcards: false }));
    const bound = varsOf(patterns, { refHeads: false, objectKeys: false, closures: false, wildcards: false });
    const clash = [...new Set(bound.filter((v) => domain.has(v)))].sort();
    for (const v of clash) this.error(lit, `var ${v} assigned before`);
    if (clash.length > 0) return;
    const all = new Set(varsOf(lit.domain));
    const keyVars = varsOf(lit.key, { refHeads: false, closures: false });
    const valueVars = varsOf(lit.value, { refHeads: false, objectKeys: false, closures: false });
    const outputs = [...new Set([...keyVars, ...valueVars])].filter((v) => !all.has(v)).sort();
    for (const v of outputs) if (!this.declare(v, DECLARED, lit)) return;
    this.term([lit.value, lit.domain, lit.key]);
    this.withs(lit, true);
  }

  every(lit) {
    this.term(lit.domain);
    this.scopes.push();
    const vars = [lit.key, lit.value].filter((t) => t !== null && !isWildcard(nameOf(t)) && nameOf(t) !== '_');
    if (vars.every((t) => this.declare(nameOf(t), DECLARED, lit))) {
      this.body(lit.body, new Set());
      this.withs(lit, true);
    }
    this.scopes.pop();
  }

  // OPA's checkUnusedDeclaredVars: only when nothing went wrong before it in this rule.
  checkUnused(literals, used) {
    if (this.errs.length > 0 || this.unused.length > 0) return;
    for (const entry of this.scopes.top().values()) {
      if (entry.occ !== DECLARED || entry.used || used.has(entry.name)) continue;
      const at = literals.find((lit) => declaredBy(lit).includes(entry.name)) ?? literals[0];
      this.unused.push({ node: at, message: `declared var ${shown(entry.name)} unused` });
    }
  }
}
