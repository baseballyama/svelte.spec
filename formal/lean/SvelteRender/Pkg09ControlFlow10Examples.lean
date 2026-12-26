/-
  Annex D.6 (SvelteRender), package 09-control-flow-10: states that satisfy the hypotheses of the theorems of
  `Pkg09ControlFlow10Reqs.lean`, one for each, computed from a mount and operations.
-/
import SvelteRender.Pkg09ControlFlow10Reqs

namespace SvelteRender.Pkg09ControlFlow10

namespace Ex

open MotionU (UDir)
open Pkg09ControlFlow05 (JV toBool sameValueZero)

/-- `transition:`, local. -/
def both : UDir := ⟨true, true, false, 0, none⟩
/-- `transition:|global`. -/
def glob : UDir := ⟨true, true, true, 0, none⟩
/-- The variable `i`. -/
def v (i : Nat) : Expr := fun sc => sc.vars i
/-- The element of the innermost item. -/
def it : Expr := fun sc => (sc.items.getLast?).elim .undef (·.1)
/-- The variables, from a list. -/
def env (xs : List JV) : Nat → JV := fun i => xs.getD i .undef
/-- The elements of an array. -/
def coll (i : Nat) : Scope → List JV := fun sc => match sc.vars i with | .arr _ xs => xs | _ => []
/-- An element with the transition `d` that shows `e`. -/
def div (id : Nat) (d : List UDir) (e : Expr) (next : T) : T := .el id d (.text e .nil) next
/-- True, false and a list. -/
def tt : JV := .bool true
def ff : JV := .bool false
def lst (xs : List Int) : JV := .arr 0 (xs.map fun i => .big i)

/-- The state after `mount` with the values `x` and the operations. -/
def W (P : T) (x : List JV) (ops : List Op) : World := run (mount P (env x) true) ops
theorem W_reach (P : T) (x : List JV) (ops : List Op) : Reach (W P x ops) := ⟨P, env x, true, ops, rfl⟩

/-- The block `i` of the content. -/
def B (W : World) (i : Nat) : Bool × Blk := (blocks true W.tree).getD i (false, ⟨0, .keyb it, fun _ => .nil, ⟨env [], []⟩, .nil⟩)
/-- The unit `i` of the block. -/
def Un (s : Blk) (i : Nat) : U := (units s.us).getD i (.fallback, .on, .nil)

theorem getD_mem {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

/-- The block `i` before and `j` after a flush. -/
theorem flushed {P : T} {x : List JV} {ops : List Op} {y : List JV} {i j : Nat}
    (hi : i < (blocks true (W P x ops).tree).length)
    (hj : j < (blocks true (flush (W P x ops) (env y)).tree).length)
    (h1 : (B (flush (W P x ops) (env y)) j).1 = true) (h2 : (B (flush (W P x ops) (env y)) j).2.b = (B (W P x ops) i).2.b) :
    Flushed (W P x ops) (env y) (B (W P x ops) i).1 (B (W P x ops) i).2 (B (flush (W P x ops) (env y)) j).2 :=
  ⟨W_reach _ _ _, getD_mem _ _ _ hi,
    Eq.subst (motive := fun z => z ∈ blocks true (flush (W P x ops) (env y)).tree)
      (show B (flush (W P x ops) (env y)) j = (true, (B (flush (W P x ops) (env y)) j).2) from Prod.ext h1 rfl)
      (getD_mem _ _ _ hj), h2⟩

/-- `{#if v0} <div transition/> {:else if v1} <div transition/> {:else} {#if v2} <div transition/> {/if} {/if}`. -/
def ifP : T := .slot (.ifs [v 0, v 1] true) (fun
  | 0 => .slot (.ifs [v 2] false) (fun _ => div 3 [both, glob] (v 3) .nil) .nil
  | n + 1 => div n [both] (v 3) .nil) .nil

/-- The hypotheses of `if_switch` and `if_local` hold, with an outro: from the first clause to the second. -/
example : ∃ W vars s s' u, Flushed W vars true s s' ∧ s.k = .ifs [v 0, v 1] true ∧ u ∈ units s.us ∧ u.2.1 = .on ∧
    outs u.2.2 ≠ [] ∧ ∀ x ∈ (Kind.ifs [v 0, v 1] true).wants s'.sc, (x.1 == u.1) = false :=
  ⟨W ifP [tt, tt, tt] [], env [ff, tt, tt], _, _, Un (B (W ifP [tt, tt, tt] []) 0).2 0,
    flushed (i := 0) (j := 0) (by decide) (by decide) rfl rfl, rfl, getD_mem _ _ _ (by decide), rfl, by decide,
    fun x hx => by rw [List.mem_singleton.1 (show x ∈ [(Key.clause 1, _)] from hx)]; rfl⟩

/-- `if_local` is not empty: the `{:else}` that this flush removes has a nested block with an element that has a local and
    a global directive; only the global one is in TransitionsOf the `{:else}`. -/
example : let s := (B (W ifP [ff, ff, tt] []) 0).2
    ∃ e, (e, [both, glob], false) ∈ elsOf true (Un s 0).2.2 ∧ (e, 1) ∈ outs (Un s 0).2.2 ∧ (e, 0) ∉ outs (Un s 0).2.2 :=
  ⟨2, List.Mem.head _, by decide, by decide⟩

/-- The hypotheses of `if_resume` hold: back to the first clause during its outro, whose unit waits for an outro. -/
example : ∃ W vars l s s' u g t x, Flushed W vars l s s' ∧ s.k = .ifs [v 0, v 1] true ∧ u ∈ units s.us ∧
    u.2.1 = .leaving g t ∧ t ≠ [] ∧ x ∈ (Kind.ifs [v 0, v 1] true).wants s'.sc ∧ (x.1 == u.1) = true :=
  ⟨W ifP [tt, tt, tt] [.flush (env [ff, tt, tt])], env [tt, tt, tt], _, _, _,
    Un (B (W ifP [tt, tt, tt] [.flush (env [ff, tt, tt])]) 0).2 0, 3, [(1, 0)], (.clause 0, _),
    flushed (i := 0) (j := 0) (by decide) (by decide) rfl rfl, rfl, getD_mem _ _ _ (by decide), rfl, by decide,
    List.mem_singleton_self _, rfl⟩

/-- `{#key v0} <div transition>{v1}</div> {/key}`. -/
def keyP : T := .slot (.keyb (v 0)) (fun _ => div 0 [both] (v 1) .nil) .nil
/-- NaN, which is SameValueZero to itself. -/
def nan : JV := .num .nan

/-- The hypotheses of `key_transition` hold. -/
example : ∃ W vars l s s' u, Flushed W vars l s s' ∧ s.k = .keyb (v 0) ∧ u ∈ units s.us ∧ u.2.1 = .on ∧ outs u.2.2 ≠ [] ∧
    (∀ a, u.1 = .key a → sameValueZero (v 0 s'.sc) a = false) ∧ ∀ w ∈ units s.us, (w.1 == .key (v 0 s'.sc)) = false :=
  ⟨W keyP [nan] [], env [tt], _, _, _, Un (B (W keyP [nan] []) 0).2 0,
    flushed (i := 0) (j := 0) (by decide) (by decide) rfl rfl, rfl, getD_mem _ _ _ (by decide), rfl, by decide,
    fun a ha => by rw [← Key.key.inj ha]; rfl,
    fun w hw => by rw [List.mem_singleton.1 (show w ∈ [_] from hw)]; rfl⟩

/-- The hypotheses of `key_resume` hold: from NaN to true and back. -/
example : ∃ W vars l s s' u c a g t, Flushed W vars l s s' ∧ s.k = .keyb (v 0) ∧ u ∈ units s.us ∧ u.1 = .key a ∧
    u.2.1 = .leaving g t ∧ sameValueZero (v 0 s'.sc) a = true ∧ c ∈ units s.us ∧ c.2.1 = .on :=
  ⟨W keyP [nan] [.flush (env [tt])], env [nan], _, _, _, Un (B (W keyP [nan] [.flush (env [tt])]) 0).2 0,
    Un (B (W keyP [nan] [.flush (env [tt])]) 0).2 1, nan, 3, [(1, 0)],
    flushed (i := 0) (j := 0) (by decide) (by decide) rfl rfl, rfl, getD_mem _ _ _ (by decide), rfl, rfl, rfl,
    getD_mem _ _ _ (by decide), rfl⟩

/-- `{#each v0 as it (it)} <div transition>{it}</div> {:else} <div transition>{v1}</div> {/each}`. -/
def eachP (key : Option Expr) : T := .slot (.each (coll 0) key true) (fun
  | 0 => div 0 [both] (v 1) .nil
  | _ => div 1 [both] it .nil) .nil

/-- The hypotheses of `each_fallback_removed` hold. -/
example : ∃ W vars l s s' u, Flushed W vars l s s' ∧ s.k = .each (coll 0) none true ∧ u ∈ units s.us ∧
    u.1 = .fallback ∧ u.2.1 = .on ∧ outs u.2.2 ≠ [] ∧ coll 0 s'.sc ≠ [] :=
  ⟨W (eachP none) [lst []] [], env [lst [1]], _, _, _, Un (B (W (eachP none) [lst []] []) 0).2 0,
    flushed (i := 0) (j := 0) (by decide) (by decide) rfl rfl, rfl, getD_mem _ _ _ (by decide), rfl, rfl, by decide,
    List.cons_ne_nil _ _⟩

/-- The hypotheses of `each_fallback_resume` hold. -/
example : ∃ W vars l s s' u g t, Flushed W vars l s s' ∧ s.k = .each (coll 0) none true ∧ u ∈ units s.us ∧
    u.1 = .fallback ∧ u.2.1 = .leaving g t ∧ t ≠ [] ∧ coll 0 s'.sc = [] :=
  ⟨W (eachP none) [lst []] [.flush (env [lst [1]])], env [lst []], _, _, _,
    Un (B (W (eachP none) [lst []] [.flush (env [lst [1]])]) 0).2 0, 3, [(1, 0)],
    flushed (i := 0) (j := 0) (by decide) (by decide) rfl rfl, rfl, getD_mem _ _ _ (by decide), rfl, rfl, by decide, rfl⟩

/-- The hypotheses of `keyed_remove` hold: the item 1 of [1, 2] is not in [2]. -/
example : ∃ W vars l s s' u kv, Flushed W vars l s s' ∧ s.k = .each (coll 0) (some it) true ∧ u ∈ units s.us ∧
    u.2.1 = .on ∧ outs u.2.2 ≠ [] ∧ u.1 = .item kv ∧
    ∀ i a, (coll 0 s'.sc)[i]? = some a → sameValueZero (it (s'.sc.push a i)) kv = false :=
  ⟨W (eachP (some it)) [lst [1, 2]] [], env [lst [2]], _, _, _, Un (B (W (eachP (some it)) [lst [1, 2]] []) 0).2 0, .big 1,
    flushed (i := 0) (j := 0) (by decide) (by decide) rfl rfl, rfl, getD_mem _ _ _ (by decide), rfl, by decide, rfl,
    fun i a h => by
      have h' : ([JV.big 2] : List JV)[i]? = some a := h
      match i, h' with
      | 0, h' => rw [← Option.some.inj h']; rfl⟩

/-- The hypotheses of `keyed_resume` hold: the item 1 comes back at the index 1. -/
example : ∃ W vars l s s' u g t kv i a, Flushed W vars l s s' ∧ s.k = .each (coll 0) (some it) true ∧ u ∈ units s.us ∧
    u.2.1 = .leaving g t ∧ t ≠ [] ∧ u.1 = .item kv ∧ KeysDiffer (some it) s'.sc (coll 0 s'.sc) ∧
    (coll 0 s'.sc)[i]? = some a ∧ sameValueZero (it (s'.sc.push a i)) kv = true :=
  ⟨W (eachP (some it)) [lst [1, 2]] [.flush (env [lst [2]])], env [lst [2, 1]], _, _, _,
    Un (B (W (eachP (some it)) [lst [1, 2]] [.flush (env [lst [2]])]) 0).2 0, 5, [(1, 0)], .big 1, 1, .big 1,
    flushed (i := 0) (j := 0) (by decide) (by decide) rfl rfl, rfl, getD_mem _ _ _ (by decide), rfl, by decide, rfl,
    fun i j a b h1' h2' h3 => by
      have h1 : ([JV.big 2, JV.big 1] : List JV)[i]? = some a := h1'
      have h2 : ([JV.big 2, JV.big 1] : List JV)[j]? = some b := h2'
      match i, j, h1, h2, h3 with
      | 0, 1, h1, h2, _ => rw [← Option.some.inj h1, ← Option.some.inj h2]; rfl
      | 1, 0, h1, h2, _ => rw [← Option.some.inj h1, ← Option.some.inj h2]; rfl
      | 0, 0, _, _, h3 => exact absurd rfl h3
      | 1, 1, _, _, h3 => exact absurd rfl h3,
    rfl, rfl⟩

/-- The hypotheses of `unkeyed_shrink` hold. -/
example : ∃ W vars l s s' u i, Flushed W vars l s s' ∧ s.k = .each (coll 0) none true ∧ u ∈ units s.us ∧
    u.2.1 = .on ∧ outs u.2.2 ≠ [] ∧ u.1 = .pos i ∧ (coll 0 s'.sc).length ≤ i :=
  ⟨W (eachP none) [lst [1, 2]] [], env [lst [7]], _, _, _, Un (B (W (eachP none) [lst [1, 2]] []) 0).2 1, 1,
    flushed (i := 0) (j := 0) (by decide) (by decide) rfl rfl, rfl, getD_mem _ _ _ (by decide), rfl, by decide, rfl,
    Nat.le_refl 1⟩

/-- The hypotheses of both parts of `unkeyed_resume` hold: from [1, 2, 3] to [7] and to [7, 8], the position 1 is back and
    the position 2 is not. -/
example : ∃ W vars l s s' u w g t t', Flushed W vars l s s' ∧ s.k = .each (coll 0) none true ∧
    (u ∈ units s.us ∧ u.2.1 = .leaving g t ∧ u.1 = .pos 1 ∧ (coll 0 s'.sc)[1]? = some (.big 8)) ∧
    w ∈ units s.us ∧ w.2.1 = .leaving g t' ∧ w.1 = .pos 2 ∧ (coll 0 s'.sc)[2]? = none ∧ t' ≠ [] :=
  ⟨W (eachP none) [lst [1, 2, 3]] [.flush (env [lst [7]])], env [lst [7, 8]], _, _, _,
    Un (B (W (eachP none) [lst [1, 2, 3]] [.flush (env [lst [7]])]) 0).2 0,
    Un (B (W (eachP none) [lst [1, 2, 3]] [.flush (env [lst [7]])]) 0).2 1, 7, [(3, 0)], [(5, 0)],
    flushed (i := 0) (j := 0) (by decide) (by decide) rfl rfl, rfl,
    ⟨getD_mem _ _ _ (by decide), rfl, rfl, rfl⟩, getD_mem _ _ _ (by decide), rfl, rfl, rfl, by decide⟩

/-- A clause that was removed and is selected again after its outro has new nodes: its element was 1 and is 5. -/
example : ids (W ifP [tt, ff, ff] []).tree = [0, 1, 2] ∧
    ids (W ifP [tt, ff, ff] [.flush (env [ff, tt]), .ends [(1, 0)], .flush (env [tt])]).tree = [0, 4, 5, 7, 8] := by decide

end Ex

end SvelteRender.Pkg09ControlFlow10
