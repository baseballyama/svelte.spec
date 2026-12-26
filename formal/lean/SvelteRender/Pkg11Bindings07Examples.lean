/-
  Annex D.6 (SvelteRender), work package 11-bindings-07: the hypotheses of the theorems are satisfiable, on the values of the
  executable, and small pages that show the definitions at work.
-/
import SvelteRender.Pkg11Bindings07Command

namespace SvelteRender.Pkg11Bindings07.Examples

open SvelteRender.Pkg11Bindings05 SvelteRender.Pkg11Bindings05.Cmd

/-- `{#each items as x, i}`. -/
def outer : Frame := ⟨0, ["x", "i"], some (.id "items")⟩
/-- `{#each x.parts as y}`, in `outer`. -/
def inner : Frame := ⟨1, ["y"], some (.dot (.id "x") "parts")⟩

/-- `y.sel` references the inner block, whose collection expression references the outer one: both contribute. `x` alone is the outer
    block, and `all` none. -/
example : contrib [inner, outer] (Expr.dot (.id "y") "sel").refs = [[inner, outer], [outer]] := by decide
example : contrib [inner, outer] (Expr.dot (.id "x") "sel").refs = [[outer]] := by decide
example : contrib [inner, outer] (Expr.id "all").refs = [] := by decide

/-- A name that an inner scope declares again does not reference the each block. -/
example : contrib [⟨2, ["x"], none⟩, outer] (Expr.dot (.id "x") "sel").refs = [] := by decide

/-- `a[i]` and `a[j]`, `a.b` and `a['b']` have different key paths. -/
example : (Expr.idx (.id "a") (.id "i")).path ≠ (Expr.idx (.id "a") (.id "j")).path := by decide
example : (Expr.dot (.id "a") "b").path ≠ (Expr.idx (.id "a") (.lit (.str "b"))).path := by decide

/-- A checkbox with `bind:group={x.sel}` in the item `item` of `outer`. -/
def member (uid inst item : Nat) (gv : Val) : Occ Val := ⟨uid, inst, true, .dot (.id "x") "sel", [(outer, item)], gv, item⟩

/-- Two items with two checkboxes each, then a third checkbox at the start of the first item, and the first one of the page removed; two
    members of the first item have the same group value. -/
def steps : List (Step Val) :=
  [.render [member 0 0 0 (.str "a"), member 1 0 0 (.str "b"), member 2 0 1 (.str "a"), member 3 0 1 (.str "b")], .micro, .flush,
   .toggle 1, .flush, .toggle 3, .flush,
   .render [member 4 0 0 (.str "c"), member 0 0 0 (.str "a"), member 5 0 0 (.str "b"), member 1 0 0 (.str "b"),
     member 2 0 1 (.str "a"), member 3 0 1 (.str "b")], .micro, .flush, .toggle 4, .flush]

/-- The state after `steps`. -/
def last : St Val := run ops (start (fun _ => .arr 0 [])) steps

#guard last.groups.map (·.members) = [[4, 0, 5, 1], [2, 3]]
#guard last.vars 0 = .arr 0 [.str "c", .str "b"] ∧ last.vars 1 = .arr 0 [.str "b"]

/-- The hypotheses of `group_order` hold for this run and each member of the first item. -/
example : member 0 0 0 (.str "a") ∈ last.doc := .tail _ (.head _)
example : pend last.groups (member 0 0 0 (.str "a")).key = false := by decide +kernel
example : Calm ops (member 0 0 0 (.str "a")).key (start (fun _ => .arr 0 [])) steps :=
  ⟨.inl ⟨member 0 0 0 (.str "a"), List.mem_filter.mpr ⟨.head _, by decide +kernel⟩, rfl⟩, .inl ⟨member 4 0 0 (.str "c"), List.mem_filter.mpr ⟨.head _, by decide +kernel⟩, by decide⟩, trivial⟩

/-- A run that moves the members of a group without an addition, which leaves them in another order than the document, and then adds one: the
    hypotheses of `group_order` hold with these steps as `pre`, and the members are in document order again. -/
def moved : List (Step Val) :=
  [.render [member 0 0 0 (.str "a"), member 1 0 0 (.str "b")], .micro, .render [member 1 0 0 (.str "b"), member 0 0 0 (.str "a")], .micro]
def back : List (Occ Val) := [member 1 0 0 (.str "b"), member 0 0 0 (.str "a"), member 2 0 0 (.str "c")]

#guard (run ops (start (fun _ => .undef)) moved).groups.map (·.members) = [[0, 1]]
#guard (run ops (start (fun _ => .undef)) (moved ++ [.render back] ++ [.micro])).groups.map (·.members) = [[1, 0, 2]]
example : Uniq back ∧ ∃ p ∈ added (run ops (start (fun _ => .undef)) moved).doc back, p.key = (member 0 0 0 (.str "a")).key :=
  ⟨by decide, member 2 0 0 (.str "c"), List.mem_filter.mpr ⟨.tail _ (.tail _ (.head _)), by decide +kernel⟩, rfl⟩

/-- The hypotheses of `each_item`: the expression references `x`, which the each block declares; the items differ. -/
example : "x" ∈ (member 0 0 0 (.str "a")).expr.refs ∧ resolve (member 0 0 0 (.str "a")).chain "x" = [outer] ∧
    outer.each = some (.id "items") := by decide
example : SameStatic (member 0 0 0 (.str "a")) (member 2 0 1 (.str "a")) := ⟨rfl, rfl⟩
example : (member 0 0 0 (.str "a")).itemOf [outer] ≠ (member 2 0 1 (.str "a")).itemOf [outer] := by decide

/-- The hypotheses of `group_identity`: an expression that references names of the component only, in two items of an each block. -/
example : ∀ n ∈ (Expr.id "all").refs, resolve [outer] n = [] := by decide

/-- The laws of `no_duplicates` and `per_instance`. -/
example : SvzLaws ops := Cmd.svzLaws

/-- The hypothesis of `member_removal`: after the removal of the element 5 no element of the document is 5, and its checked property was
    true. -/
example : ∀ o ∈ (render (last.doc.filter (fun o => o.uid != 5)) last).doc, o.uid ≠ 5 := by decide +kernel
#guard last.checked 5

end SvelteRender.Pkg11Bindings07.Examples
