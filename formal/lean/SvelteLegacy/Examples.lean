/-
  Annex D (SvelteLegacy): `#guard` checks of the model on small programs, and the program that
  shows that OrderReactiveStatements does not keep the source order of all statements that no
  dependency orders (sec-annex-d-legacy-theorems).
-/
import SvelteLegacy.Command
import SvelteLegacy.OrderProofs

namespace SvelteLegacy.Examples

open SvelteLegacy

/-- `$: console.log(x)` (statement A, source position 0, sec-orderreactivestatements). -/
def exA : RStmt := { id := 0, deps := ["x"], assigns := [] }
/-- `$: console.log('B')` (statement B, source position 1, sec-orderreactivestatements). -/
def exB : RStmt := { id := 1, deps := [], assigns := [] }
/-- `$: x = 1` (statement C, source position 2, sec-orderreactivestatements). -/
def exC : RStmt := { id := 2, deps := [], assigns := ["x"] }

/-- B and C are not ordered by any dependency, and B comes first in source order, but C runs
    first: Visit(A) visits C before B is visited (sec-orderreactivestatements). -/
theorem order_example : orderReactiveStatements [exA, exB, exC] = .ok [exC, exA, exB] := by
  rfl

/- `$: a = b + 1; $: b = a + 1` is a cycle (legacy.reactive.cycle). -/
#guard (orderReactiveStatements
  [{ id := 0, deps := ["b"], assigns := ["a"] }, { id := 1, deps := ["a"], assigns := ["b"] }]
  |>.toOption |>.isNone)

/- `$: count = count + 1` reads a binding it assigns: not a cycle (legacy.reactive.cycle). -/
#guard (orderReactiveStatements [{ id := 0, deps := ["count"], assigns := ["count"] }]
  |>.toOption |>.map (·.map (·.id))) == some [0]

/- A three-statement cycle through a statement that assigns two bindings. -/
#guard (orderReactiveStatements
  [{ id := 0, deps := ["c"], assigns := ["a", "b"] }, { id := 1, deps := ["b"], assigns := ["c"] }]
  |>.toOption |>.isNone)

/- The test `91-legacy/reactive-topological`: `$: console.log(a, b, sum); $: sum = a + b`. -/
#guard (orderReactiveStatements
  [{ id := 0, deps := ["a", "b", "sum"], assigns := [] }, { id := 1, deps := ["a", "b"], assigns := ["sum"] }]
  |>.toOption |>.map (·.map (·.id))) == some [1, 0]

/-- A run of the executable: `$: y = x + 1; $: z = y % 2` with an event that sets `x` to 2 and
    then one that sets it to 4 (the second changes `y` but not `z`, so the second statement runs
    and the third flush leaves `z` alone, sec-annex-d-legacy-executable). -/
def exInput : Lean.Json := Lean.Json.parse
  "{\"stmts\":[{\"deps\":[\"x\"],\"assigns\":[\"y\"],\"body\":[{\"target\":\"y\",\"srcs\":[\"x\"],\"add\":1,\"modulo\":0}]},{\"deps\":[\"y\"],\"assigns\":[\"z\"],\"body\":[{\"target\":\"z\",\"srcs\":[\"y\"],\"add\":0,\"modulo\":2}]}],\"env\":[[\"x\",0],[\"y\",0],[\"z\",0]],\"steps\":[[[\"x\",2]],[[\"x\",4]]]}"
  |>.toOption |>.getD Lean.Json.null

#guard (legacyReactive exInput |>.toOption |>.map (·.compress)) ==
  some "{\"env\":[[[\"x\",0],[\"y\",1],[\"z\",1]],[[\"x\",2],[\"y\",3],[\"z\",1]],[[\"x\",4],[\"y\",5],[\"z\",1]]],\"hyp\":true,\"order\":[0,1],\"runs\":[[{\"deps\":[0],\"id\":0},{\"deps\":[1],\"id\":1}],[{\"deps\":[2],\"id\":0},{\"deps\":[3],\"id\":1}],[{\"deps\":[4],\"id\":0},{\"deps\":[5],\"id\":1}]]}"

/- A body that writes a binding that is not one of its statement's assignments, and two
    statements that assign the same binding, are outside the hypotheses of the run-time theorems
    (`hypCheck`, sec-annex-d-legacy-executable). -/
#guard !hypCheck [{ deps := [], assigns := [], body := [{ target := "x", srcs := [], add := 1, modulo := 0 }] }]
#guard !hypCheck [{ deps := [], assigns := ["x"], body := [] }, { deps := [], assigns := ["x"], body := [] }]
#guard hypCheck [{ deps := ["a"], assigns := ["x"], body := [{ target := "x", srcs := ["a"], add := 1, modulo := 0 }] },
  { deps := ["x"], assigns := ["y"], body := [] }]

/- `$: { obj[x] = 1; console.log(y, x); }`: `x` is first referenced in an excluded position, so
    the dependencies are `x` then `y` (first reference of any kind), and `obj`, referenced only in
    an excluded position, is not a dependency (sec-legacy-reactive-dependencies). -/
#guard (stmtOf 0 (fun _ => true)
  { refs := [("obj", true), ("x", true), ("y", false), ("x", false)], targets := ["obj"] }).deps
  == ["x", "y"]

/- A reference to an undeclared name (a global) is not a dependency
    (sec-legacy-reactive-dependencies). -/
#guard (stmtOf 0 (· != "console")
  { refs := [("console", false), ("a", false), ("a", false)], targets := [] }).deps == ["a"]

/- `on:click|once|self` with a first event on a child of the element: nothing is ever called
    (`once_consumed_by_rejected`). -/
#guard handlerRuns [.once, .self] [{ atSelf := false, trusted := false }, { atSelf := true, trusted := false }]
  == [[], []]

/- `on:click|self|preventDefault|stopPropagation` on the element itself. -/
#guard handlerRuns [.self, .preventDefault, .stopPropagation] [{ atSelf := true, trusted := false }]
  == [[.preventDefault, .stopPropagation, .call]]

end SvelteLegacy.Examples
