# L035-type-check

The type checker (DESIGN.md "Compile stages", "The catalogue"): it registers the `functions` stage (a call of
an undefined function) and the `types` stage (every rule body and the query checked against the catalogue's
builtin declarations and the inferred rule and function result types). Every refusal is `rego_type_error` with
OPA's message: `undefined function <name>`, `<name>: arity mismatch`,
`function <name> has arity <n>, got <m> argument(s)`, `<name>: invalid argument(s)`, `match error`, and
`undefined ref: <ref>`. A complete, set or object rule has arity 0, so calling it with an argument is
that arity error, not an undefined function; calling it as a statement (`f(1)`, where the argument
could be the output) or nested with none (`x := f()`) is refused as an undefined function. A function
used as a reference has a type no declaration accepts, so `count(f)` is both an invalid argument and
that reference error, the invalid argument first as OPA reports it (infix `f + 1` reports the
reference first; a module match error stands before operand errors except a left function
reference, `f = 1`/`f == 1`, which stands first, while a query match error follows them, and
module-top `==` is never also an invalid argument).
The modules are judged first and the query only where they are clean, as OPA stops at the
modules: a module type error suppresses every query error, call and unsafe-variable alike
(`q := count(1)` with query `x := data.test.q + "s"` reports the count alone), while a clean
module leaves the query's errors standing. Identical errors at distinct sites both stand
(`x := count(1); y := count(1)` is two invalid arguments); one site reported through two
paths -- an object rule's key, which is its head's last segment -- stands once. In a module a
call error precedes its arguments, in the query it follows them (`x := foo(bar(1))` and
`data.test.p(bar(1), 2)` for a complete `p` report bar first, a module's `p := foo(bar(1))`
foo first); a call inside an undefined function's name (`data.lib[foo(1)].f`) is not
reported of its own. A top `internal.member_2`/`internal.member_3` call's extra argument is
its boolean output, checked like any output argument (`internal.member_2(1, [1], 3)` is an
invalid argument), unless an operand match-errored, when the match stands alone; arguments
are visited left to right, so an output argument's own error precedes that match error.
A rule whose definition has a type error has type `any` downstream: its callers and users are not
refused on its inferred argument or result type (`f(x) := x + 1 if { count(1) > 0 }` then `f("s")`
reports only the count error), while independent errors elsewhere still stand. A function argument
is seeded at the type its first use fixed, so a later conflicting use is reported in the body even
where a composite use widens the caller-facing type (`x + 1` then `concat("", [x])` is a concat
error; the reverse order is a plus error). A call that errored itself has type `any` downstream
(`x := count(1)` then `count(x)` or `x in ["a"]` adds no cascade, and `"s" in [count(1)]` is the
count alone), while a composite holding one keeps its shape (`[count(1)] in ["a"]` and
`[count(1)] + 1` report the count and the parent error; `count(1) + "s"` reports both).

How it reads a program:

- A rule's type is the union of its definitions, its `else` chain and its `default`; a set rule's is a set of
  its element type, an object rule's an object of its key type to its value type, a general ref head's the
  remaining segments wrapped around its value: a ground-prefix segment is a static field beside a
  dynamic-any tail (`p.q := 1` leaves `p.other` and `p[1]` any), while past a non-scalar segment every
  segment is dynamic at its own type (`p[x].q := 1` with `x` a string is
  object[string]object[string]number, so `count(data.test.p.a.other)` is invalid and
  `data.test.p[1]` an undefined ref). Rule types are inferred to a fixpoint, so rules may use each
  other in any order. A function argument type is inferred from its uses in the body (`x + 1` makes it
  number, `count(x)` string|array|object|set, a pattern `[a, b]` with `a + 1` an array whose first
  element is number), unioned over definitions and `else`; a call that can never fit is
  `data.t.f: invalid argument(s)`. The first use fixes the type, as OPA's unify1 does: `x == "a"`,
  `x in [1, 2]` and `[y, _] := x` fix it, a conflicting later use is reported against the fixed type,
  and a use expecting `any` -- a comparison (`x > 0`), an alias (`y := x`), a ref head (`x.a + 1`),
  a some-in domain -- fixes it as `any`, so later narrower uses no longer constrain it. An unused
  argument stays `any`.
- A body is checked to a fixpoint, so a variable bound later in the body types its earlier uses. Assignments,
  unification, patterns, `some`/`every` domains and ref iteration bind variable types; nested bodies (`not`,
  `every`, comprehensions, `or`) check in a copy of the environment. A name a comprehension body declares
  (`:=`, `some`, `some … in`) shadows an outer variable of that name: the declaration replaces the captured
  type for the head and later uses, while a use before the declaration and the declaring right-hand side or
  domain still read the outer variable (`y := 1; [y | y := "a"]` is an array of string, `[y | y := count(y)]`
  with that outer `y` is an invalid argument).
- An argument is refused only when it can never be valid for the declaration: a union with a fitting member,
  `input` and base data (both `any`) always pass, while every static part must fit (`sum(["a"])`,
  `concat(",", [1])`, `json.patch({}, [{"op": 1}])` are refused). A ground set literal is checked element
  by element (`sum({1, "a"})` is refused, though its union element type has a fitting member); a set
  holding a variable is a local of union type first and compiles. The output argument of a top-level call
  is checked against the result type the same way.
- `=` whose inner kinds can never unify is a match error (`{"a": 1} = {"a": 1, "b": 2}`, `[1, "a"] = [1, 2]`,
  `{1, 2} = {"a"}`); a union needs one fitting member and the empty set fits every set. A ground non-string
  object key is part of the shape like a static field (`{2: 1} = {3: 1}`, `{"c": 1, 2: 1} = {"c": 1}` and
  `not {"c": 1, 2: 1} = {}` are match errors, and `{2: 1}[3]` an undefined ref), while a variable or
  comprehension key is dynamic and may or may not occur (`{k: 1 | some k in [2]} = {}` merely fails). `==` is rewritten
  to `=` only as a module body's top expression, so only there is it a match error: in a query, nested in
  a term (`p := 1 == "a"`), or with an output argument it is the lenient equal builtin. `!=` never is.
- An `in` operand that can never occur in the collection is a match error (`"a" in [1]`, `1, v in {"a": 1}`),
  including an operand that already errored (`[x.b] in ["a"]` and `f in ["a"]` report both errors);
  a scalar or empty domain enumerates nothing and compiles (`1 in 2`, `"a" in []`).
- A constant segment into a known shape that cannot hold it is an undefined ref (`obj.bar`, `[1, 2]["a"]`,
  `[][0]`; empty literals are typed empty), while iterating an empty collection compiles (its key and element types are never, so a use of either
  is no type error: `some k, v in []` then `count(k)` compiles, and `set().a` is an undefined ref). The ref is
  written as OPA writes it, whatever form was written: identifier segments dotted (`x["b"]` is `x.b`),
  keyword segments bracketed (`x["if"]`), a ground composite head as its value (`{"a": 1}.b`).
- An `every`/`and`/`or` body is not type-checked, as in OPA; an `every` domain is, and so are the
  body's refs, comprehensions and templates, judged in the outer scope (an undefined ref inside an
  `every` stands, an invalid argument inside one does not). The `modules` stage's face-evidence
  call/ref checks run before this leaf's stages and refuse some of these programs wrongly (a scalar
  definition whose `else`/`default` makes the type a fitting union, a bad builtin inside an `every`
  body, the first error in family rather than source order); a refusal of type errors alone is
  therefore appealed to this leaf's own `functions` and `types` checks, whose verdict stands.

Files: `src/compiler/type-check.js` registers the stages; `src/compiler/type-check/` holds `types.js` (the
algebra over core's type objects), `patterns.js`, `refs.js` (segment walking and ref types),
`function-args.js` (argument inference), `calls.js` (the undefined-function and arity check),
`checker.js` (bodies and terms) and `program.js` (the two stages and rule-type inference).

A stored empty set unifies with anything as a builtin argument, as OPA's checker has it:
`q := set()` then `q + 1`, `q := [set()]` then `q + 1` and `[set()][0] + 1` all compile (and
evaluate undefined or a strict builtin error), while `set() + 1`, `y := set(); y + 1` and a
function returning `set()` are invalid arguments; refs and match errors still see the set
(`q.a` is an undefined ref, `q == 1` a match error, `[q] = [1]` merely fails).

Known limits: `minus` of a set and a number compiles, as its declaration allows;
a builtin's result type is its declared one (no refinement of `max`, `object.get` and the like); object
declaration fields are treated as optional where the catalogue's notation cannot mark them required.
