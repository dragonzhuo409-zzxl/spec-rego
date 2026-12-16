// The bindings an operand keeps to itself: unsafe-variable checks (see ../logic-ops.js).

import { catalogueEntry } from '../../core/catalogue.js';
import { CODES, regoError } from '../../core/errors.js';
import { keyOf } from '../../core/value.js';

// ---- the bindings an operand keeps to itself ----

export const patternVars = (term, out = []) => {
  if (!term || typeof term !== 'object') return out;
  if (term.kind === 'Var') out.push(term);
  else if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') term.items.forEach((item) => patternVars(item, out));
  else if (term.kind === 'ObjectTerm') term.entries.forEach(([, v]) => patternVars(v, out));
  return out;
};

const isWildcard = (name) => name.startsWith('_$');
const unsafe = (v) => regoError(CODES.unsafeVar, `var ${v.text ?? v.name} is unsafe`);

/**
 * The variables `term` binds, given the bound set `produced`. Inside an operand (`strict`) a read of a variable
 * neither bound around it nor bound by the term is OPA's unsafe-variable error, as is a read anywhere of a variable
 * in `forbidden`, bound only inside an operand already read. Outside an operand the core safety check decides, and
 * a read here is taken as bound by the body around it.
 */
function readRef(ctx, node) {
  const head = node.head;
  if (head.kind === 'Var') ctx.require(head);
  if (head.kind !== 'Var') ctx.read(head);
  for (const seg of node.path) {
    if (seg.kind === 'Var' && !isWildcard(seg.name)) ctx.bound.add(seg.name);
    else ctx.read(seg);
  }
}

function readCall(ctx, node) {
  const { bound, read } = ctx;
  const name = node.target?.kind === 'builtin' ? node.target.name : null;
  if (name === 'assign' && node.args.length === 2) {
    read(node.args[1]);
    for (const v of patternVars(node.args[0])) bound.add(v.name);
    return;
  }
  if (name === 'eq' && node.args.length === 2) {
    for (const v of node.args.flatMap((arg) => patternVars(arg))) bound.add(v.name);
    node.args.forEach(read);
    return;
  }
  if ((name === 'internal.member_2' || name === 'internal.member_3') && node.args.length >= 2) {
    read(node.args[node.args.length - 1]);
    for (const arg of node.args.slice(0, -1)) {
      for (const v of patternVars(arg)) bound.add(v.name);
      read(arg);
    }
    return;
  }
  const arity = name !== null
    ? catalogueEntry(name)?.arity
    : node.target?.kind === 'function' ? functionArity(ctx.program, node.target.path) : undefined;
  // A variable in a ref's path in one argument binds it for the others, as safety reordering reads it.
  const scanRefs = (arg) => {
    if (!arg || typeof arg !== 'object') return;
    if (arg.kind === 'Ref') {
      arg.path.forEach((seg) => { if (seg.kind === 'Var' && !isWildcard(seg.name)) bound.add(seg.name); });
    }
    for (const field of ['items', 'entries', 'args', 'parts']) {
      if (Array.isArray(arg[field])) arg[field].flat(2).forEach(scanRefs);
    }
  };
  node.args.forEach(scanRefs);
  node.args.forEach((arg, i) => {
    if (arity !== undefined && i === arity && node.args.length === arity + 1) {
      for (const v of patternVars(arg)) bound.add(v.name);
    } else read(arg);
  });
}

function readCompr(ctx, node) {
  const inner = checkBody(node.body, ctx.bound, ctx.program, ctx.strict, ctx.forbidden);
  if (node.kind === 'ObjectCompr') {
    checkTerm(node.key, inner.bound, ctx.program, ctx.strict, ctx.forbidden);
    checkTerm(node.value, inner.bound, ctx.program, ctx.strict, ctx.forbidden);
  } else checkTerm(node.term, inner.bound, ctx.program, ctx.strict, ctx.forbidden);
}

export function checkTerm(term, produced, program, strict = false, forbidden = new Set()) {
  const bound = new Set(produced);
  const ctx = { bound, program, strict, forbidden };
  ctx.require = (v) => {
    if (v.name === 'data' || v.name === 'input' || isWildcard(v.name) || bound.has(v.name)) return;
    if (strict || forbidden.has(v.name)) throw unsafe(v);
    bound.add(v.name);
  };
  ctx.read = (node) => {
    if (!node || typeof node !== 'object') return;
    switch (node.kind) {
      case 'Var': ctx.require(node); return;
      case 'Ref': readRef(ctx, node); return;
      case 'Call': readCall(ctx, node); return;
      case 'ArrayTerm':
      case 'SetTerm': node.items.forEach(ctx.read); return;
      case 'ObjectTerm': node.entries.forEach(([k, v]) => { ctx.read(k); ctx.read(v); }); return;
      case 'ArrayCompr':
      case 'SetCompr':
      case 'ObjectCompr': readCompr(ctx, node); return;
      case 'Template': node.parts.forEach((part) => { if (typeof part !== 'string') ctx.read(part); }); return;
      default: return;
    }
  };
  ctx.read(term);
  return bound;
}

function functionArity(program, path) {
  let node = program.tree;
  for (const seg of path ?? []) {
    node = node?.children?.get(keyOf(seg));
    if (node === undefined) return undefined;
  }
  const rules = node?.rules;
  return rules?.rules?.[0]?.args?.length ?? rules?.default?.args?.length;
}

/**
 * `body` checked with the bound set `produced`; answers the bound set after it and the variables bound only inside
 * an operand of it, which no later literal may read. Inside an operand the check is strict; elsewhere it is the
 * core safety check's, and only a read of an operand-bound variable is refused here.
 */
// A wildcard in an implicit or grouped operand is unsafe: nothing there binds it for the other operand or after.
// In an explicit body, a comprehension body or a `with` value it is bound where it stands.
function scanWildcards(body, implicit) {
  const scanTerm = (term) => {
    if (!term || typeof term !== 'object') return;
    if (term.kind === 'Var' && isWildcard(term.name)) throw unsafe(term);
    if (term.kind === 'ArrayCompr' || term.kind === 'SetCompr' || term.kind === 'ObjectCompr') return;
    for (const field of ['head', 'path', 'args', 'items', 'entries', 'parts']) {
      const value = term[field];
      if (Array.isArray(value)) value.flat(2).forEach(scanTerm);
      else if (value && typeof value === 'object') scanTerm(value);
    }
  };
  for (const lit of body) {
    if (lit.kind === 'And' || lit.kind === 'Or') {
      if (lit.grouped) scanWildcards(lit.left, true);
      else if (!lit.explicitBody) {
        scanWildcards(lit.left, lit.explicitLeft === false);
        scanWildcards(lit.right, lit.explicitRight === false);
      }
    } else if (implicit) {
      if (lit.kind === 'Expr') scanTerm(lit.term);
      else if (lit.kind === 'SomeIn' || lit.kind === 'Every') scanTerm(lit.domain);
    }
  }
}

export function checkBody(body, produced, program, strict = false, forbidden = new Set()) {
  let bound = new Set(produced);
  const operandBound = new Set();
  const laterForbidden = () => new Set([...forbidden, ...operandBound]);
  for (const lit of body) {
    for (const mod of lit.with ?? []) checkTerm(mod.value, bound, program, strict, laterForbidden());
    if (lit.kind === 'And' || lit.kind === 'Or') {
      scanWildcards(lit.left, lit.explicitLeft === false);
      const left = checkBody(lit.left, bound, program, true, laterForbidden());
      const leftBound = new Set([...left.bound].filter((name) => !bound.has(name)));
      scanWildcards(lit.right, lit.explicitRight === false);
      const right = checkBody(lit.right, bound, program, true,
        new Set([...laterForbidden(), ...leftBound, ...left.operandBound]));
      for (const name of [...leftBound, ...right.bound, ...left.operandBound, ...right.operandBound]) {
        if (!bound.has(name)) operandBound.add(name);
      }
    } else if (lit.negated) {
      // A plain negated expression is the core safety check's; nothing it binds escapes either way.
      continue;
    } else if (lit.kind === 'Every') {
      bound = checkTerm(lit.domain, bound, program, strict, laterForbidden());
      const inner = new Set(bound);
      if (lit.key) patternVars(lit.key).forEach((v) => inner.add(v.name));
      patternVars(lit.value).forEach((v) => inner.add(v.name));
      const checked = checkBody(lit.body, inner, program, strict, laterForbidden());
      checked.operandBound.forEach((name) => { if (!bound.has(name)) operandBound.add(name); });
    } else if (lit.kind === 'SomeIn') {
      bound = checkTerm(lit.domain, bound, program, strict, laterForbidden());
      if (lit.key) patternVars(lit.key).forEach((v) => bound.add(v.name));
      patternVars(lit.value).forEach((v) => bound.add(v.name));
    } else if (lit.kind === 'Some') {
      continue;
    } else if (lit.kind === 'Expr') {
      bound = checkTerm(lit.term, bound, program, strict, laterForbidden());
    }
  }
  return { bound, operandBound };
}

// A declared local in an explicit operand body shadows an outer local of its name, as in a comprehension or an
// `every` body; the locals stage checks a copy and leaves the program's names as written, so the shadowing
// declarations in those scopes are renamed apart here, with the uses that follow them. A use before the declaration
// keeps the outer name, and a variable bound by `=` is no declaration and keeps it throughout.
