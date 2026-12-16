// What OPA's compiler takes out of a negated expression before the negation runs (its RewriteExprTerms and
// RewriteDynamicTerms stages), so that it is evaluated outside the `not`: every call nested in the expression; the
// refs inside an array, a set or an object; a ref that is an argument of the expression's call; and, of a ref that
// is a side of `=` or the whole expression, the refs among its segments. What is taken out and undefined leaves the
// literal undefined (`not input.missing == 1` in a query), whereas a ref left in place is undefined inside the
// negation, which then holds (`not input.missing = 1`). In a module's rule `==` is read as `=` first (RewriteEquals),
// so there `not input.missing == 1` holds; a query keeps `==` a call.

const COMPOSITES = new Set(['ArrayTerm', 'SetTerm', 'ObjectTerm']);
const isCallOf = (term, name) => term.kind === 'Call' && term.target?.kind === 'builtin' && term.target.name === name;

/** A rewriter of one negated expression: `take(term)` names a term taken out, a variable in its place. */
function lifter() {
  const lifts = [];
  const take = (term) => {
    const name = `$not${lifts.length}`;
    lifts.push({ name, term });
    return { kind: 'Var', name, text: term.text };
  };
  return { lifts, take };
}

// The term with the calls nested in it taken out (the calls' own arguments first), and a ref's composite head after
// its own (OPA's expandExprRef: `[1, 2][i]` reads `__local = [1, 2]; __local[i]`).
function liftCalls(term, take) {
  if (term === null || typeof term !== 'object') return term;
  if (term.kind === 'Call') return take({ ...term, args: term.args.map((arg) => liftCalls(arg, take)) });
  if (term.kind === 'Ref') {
    const head = liftCalls(term.head, take);
    const path = term.path.map((seg) => liftCalls(seg, take));
    return { ...term, head: COMPOSITES.has(head.kind) ? take(head) : head, path };
  }
  if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') return { ...term, items: term.items.map((item) => liftCalls(item, take)) };
  if (term.kind === 'ObjectTerm') return { ...term, entries: term.entries.map(([k, v]) => [liftCalls(k, take), liftCalls(v, take)]) };
  return term;
}

// rewriteDynamicsOne: a ref taken out whole (its dynamic segments first), the elements of a composite taken apart.
function dynamicOne(term, take) {
  if (term.kind === 'Ref') return take(segments(term, take));
  if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') return { ...term, items: term.items.map((item) => dynamicOne(item, take)) };
  if (term.kind === 'ObjectTerm') return { ...term, entries: term.entries.map(([k, v]) => [dynamicOne(k, take), dynamicOne(v, take)]) };
  return term;
}

// A ref with the refs and composites among its segments taken out, and those of a composite it starts from.
function segments(ref, take) {
  const head = COMPOSITES.has(ref.head.kind) ? dynamicOne(ref.head, take) : ref.head;
  return { ...ref, head, path: ref.path.map((seg) => (seg.kind === 'Ref' || COMPOSITES.has(seg.kind) ? dynamicOne(seg, take) : seg)) };
}

// rewriteDynamicsInTerm: a side of `=` or a whole expression keeps a ref in place, its segments aside.
const dynamicInTerm = (term, take) => (term.kind === 'Ref' ? segments(term, take) : dynamicOne(term, take));

/**
 * The negated expression `term` as OPA evaluates it: {term, lifts}, the expression with what is taken out of it
 * replaced by variables, and the [name, term] of each, in the order they run. `inQuery` says whether it is a query's.
 */
export function lifted(term, inQuery) {
  const { lifts, take } = lifter();
  let rest;
  if (term.kind === 'Call') {
    const args = term.args.map((arg) => liftCalls(arg, take));
    const equality = isCallOf(term, 'eq') || (!inQuery && isCallOf(term, 'equal'));
    rest = { ...term, args: args.map((arg) => (equality ? dynamicInTerm(arg, take) : dynamicOne(arg, take))) };
  } else {
    rest = dynamicInTerm(liftCalls(term, take), take);
  }
  return { term: rest, lifts };
}
