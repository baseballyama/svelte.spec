/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-03: the hypotheses of the theorems are
  satisfiable, on states that programs reach, and the conclusions are not trivial: a `$state` proxy
  stored in a map does run a reaction when a property is written.
-/
import SvelteStdlib.Pkg20StdlibReactivity03SetOps

namespace SvelteStdlib
namespace Pkg20StdlibReactivity03
namespace Examples

/-- Objects: 0 `new SvelteMap([['a', 2]])` with the ordinary object 2 as the value; 1 `new SvelteSet([1, 2, 3])`;
    2 `{ n: 0 }`; 3 a `$state` proxy of `{ n: 0 }`; 4 `new Set([2, 9])`. Reactions: 0 reads `map.get('a').n`;
    1 calls `set.isSubsetOf(other)`; 2 calls `set.union(other)`; 3 calls `map.getOrInsert('b', 7)`; 4 reads `map.get('p').n`, where the value of `'p'` is the proxy. -/
def prog : List Stmt :=
  [.new (.map [(.str "a", .ref 2), (.str "p", .ref 3)]), .new (.set [.num 1, .num 2, .num 3]),
   .new (.plain [("n", .num 0)]), .new (.state [("n", .num 0)]),
   .new (.alike ⟨.fin 2, fun k => decide (k ∈ [(.num 2 : Val), .num 9]), [.num 2, .num 9]⟩),
   .react [⟨.obj 0, .read (.get (.str "a"))⟩, ⟨.res 0, .getProp "n"⟩],
   .react [⟨.obj 1, .setOp .isSubsetOf (.ref 4)⟩],
   .react [⟨.obj 1, .setOp .union (.ref 4)⟩],
   .react [⟨.obj 0, .getOrInsert (.str "b") (.num 7) false⟩],
   .react [⟨.obj 0, .read (.get (.str "p"))⟩, ⟨.res 0, .getProp "n"⟩]]

def s : Sys := after prog

/-- `SInv`, `Sys.stable`: the hypotheses about the state. -/
example : SInv s := after_inv prog
example : s.stable = true := by decide +kernel

/-- `IsMap`, `IsSet`, an absent key and a present element (`map_delete_absent`, `set_delete_absent`,
    `set_add_present`, `getOrInsert_like_set`, `map_set_returns`). -/
example : ∃ d, IsMap s.w 0 d ∧ akeys d = [.str "a", .str "p", .str "b"] := ⟨_, ⟨_, _, rfl, rfl⟩, by decide +kernel⟩
example : IsSet s.w 1 [.num 1, .num 2, .num 3] := ⟨_, _, rfl, by decide +kernel⟩
example : IsSet (after [.new (.set [])]).w 0 [] := ⟨_, _, rfl, rfl⟩

/-- `Ordinary` and `Stored` (`shallow`, `shallow_through_get`): the object 2 is the value of `'a'`. -/
example : Ordinary s.w 2 := ⟨_, rfl, fun _ h => by cases h⟩
example : Stored s.w 0 (.ref 2) := Or.inl ⟨_, .str "a", ⟨_, _, rfl, rfl⟩, by decide +kernel⟩

/-- The traces that `getOrInsert_tracks` and `set_op_reruns` speak about. -/
example : ∃ R, s.rs[3]? = some R ∧ ∃ c, Inserts (.str "b") c ∧ (0, c) ∈ R.trace ∧ 0 < R.own :=
  ⟨_, rfl, _, .value (.num 7) false, .head _, by decide +kernel⟩
example : ∃ R, s.rs[2]? = some R ∧ (1, .setOp .union (.ref 4)) ∈ R.trace ∧ 1 < R.own :=
  ⟨_, rfl, .head _, by decide +kernel⟩

/-- `ValueChange` and `ElementChange`. -/
example : ValueChange s.w 0 (.str "b") (.set (.str "b") (.num 8) false) := .set ⟨_, _, rfl, rfl⟩ _ _ (by decide +kernel)
example : ElementChange s.w 1 (.add (.num 4)) := .add (l := [.num 1, .num 2, .num 3]) ⟨_, _, rfl, by decide +kernel⟩ _ (by decide)

/-- `SetRec.Coherent` (`native_facts`), and an argument with a Set Record (`set_op_result`, `set_like_result`). -/
example : (⟨.fin 2, fun k => decide (k ∈ [(.num 2 : Val), .num 9]), [.num 2, .num 9]⟩ : SetRec).Coherent :=
  ⟨rfl, fun _ => rfl, by decide⟩
example : ∃ r, recAt s.w 4 = some r ∧ native .union [.num 1, .num 2, .num 3] r = .ok (.set [.num 1, .num 2, .num 3, .num 9]) :=
  ⟨_, rfl, rfl⟩

/-- A write of a property of the ordinary object runs no reaction. The same write to the `$state` proxy
    runs reaction 4: the statement of `shallow` depends on what is stored. -/
example : (s.step (.act [⟨.obj 0, .read (.get (.str "a"))⟩, ⟨.res 0, .setProp "n" (.num 1)⟩])).2.runs = [] := by decide +kernel
example : (s.step (.act [⟨.obj 0, .read (.get (.str "p"))⟩, ⟨.res 0, .setProp "n" (.num 1)⟩])).2.runs =
    [(4, [.val (.ref 3), .val (.num 1)])] := by decide +kernel

/-- The element 9 is added: the subset test and the union run again. -/
example : (s.step (.act [⟨.obj 1, .add (.num 9)⟩])).2.runs.map (·.1) = [1, 2] := by decide +kernel

/-- `own_untracked`: a reaction that iterates the set that its call of `union` returned (the object 2) runs again
    when the receiver changes, and not when that set does; a second reaction that reads that set does. -/
def own : Sys := after
  [.new (.set [.num 1]), .new (.set [.num 2]),
   .react [⟨.obj 0, .setOp .union (.ref 1)⟩, ⟨.res 0, .read .values⟩], .react [⟨.obj 2, .read .values⟩]]

example : (own.step (.act [⟨.obj 2, .add (.num 9)⟩])).2.runs.map (·.1) = [1] := by decide +kernel
example : (own.step (.act [⟨.obj 0, .add (.num 9)⟩])).2.runs.map (·.1) = [0] := by decide +kernel

end Examples
end Pkg20StdlibReactivity03
end SvelteStdlib
