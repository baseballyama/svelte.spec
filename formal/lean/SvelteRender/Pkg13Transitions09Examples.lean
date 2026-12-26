/-
  Annex D.6 (SvelteRender), package 13-transitions-09: states that satisfy the hypotheses of the theorems
  of `Pkg13Transitions09Reqs.lean` and `Pkg13Transitions09More.lean`, computed by the kernel.
-/
import SvelteRender.Pkg13Transitions09More

namespace SvelteRender.Pkg13Transitions09.Examples

/-- A directive: `in`, `out` or both, local or global, with its duration. -/
def dir (i o g : Bool) (dur : Nat) : Dir := { isIn := i, isOut := o, global := g, fnVar := 0, parVar := none, dur }

/-- `{#if v0}<p transition:f={{ duration: 128 }} inert {@attach …}>{#if v1}<i transition:f|global={{ duration: 64 }}></i>
    <b out:f></b>{/if}</p><s in:f></s>{/if}`, where the teardown function of the `p` element reads a derived
    of `v0` and `v1`. -/
def P : T := .slot (.ifb 1 false) 0 (fun _ => .el 1 [dir true true false 128] true (some (.der [0, 1]))
  (.slot (.ifb 1 false) 1 (fun _ => .el 2 [dir true true true 64] false none .nil
    (.el 3 [dir false true false 32] false none .nil .nil)) .nil)
  (.el 4 [dir true false false 128] false none .nil .nil)) .nil

/-- Both blocks are shown, and the intros have finished. -/
def W₁ : World := run (start P [(0, [1]), (1, [1])] true) [.frame 512]

theorem reach_W₁ : Reach P W₁ := ⟨_, _, _, rfl⟩

/-- `Removes`, with the elements of `outro_local` and `outro_global`: a local outro directly in the unit,
    and a global and a local one that are not directly in it. -/
example : ∃ enc s us x, Removes W₁ [(0, [])] enc s us x ∧
    (∃ e i m, InOn x.kids true e i m ∧ m.d.isOut = true ∧ m.d.global = false) ∧
    (∃ e i m, InOn x.kids false e i m ∧ m.d.isOut = true ∧ m.d.global = true) ∧
    (∃ e i m, InOn x.kids false e i m ∧ m.d.isOut = true ∧ m.d.global = false) :=
  ⟨_, _, _, _, ⟨.here, .head _, rfl, by decide, rfl⟩,
    ⟨_, _, _, .here (.head _), rfl, rfl⟩,
    ⟨_, _, _, .kids (.inside (.unit (.here (.head _))) rfl), rfl, rfl⟩,
    ⟨_, _, _, .kids (.inside (.unit (.elNext (.here (.head _)))) rfl), rfl, rfl⟩⟩

/-- The nested block hides its content, then the outer one, and both play their outros. -/
def W₂ : World := run W₁ [.flush [(1, [])], .frame 16, .flush [(0, [])], .frame 16]

theorem reach_W₂ : Reach P W₂ := 
  ⟨[(0, [1]), (1, [1])], true,
    [.frame 512, .flush [(1, [])], .frame 16, .flush [(0, [])], .frame 16], rfl⟩

/-- `Selects`, with a nested unit that is being removed on its own and is not selected
    (`resume_removed`). -/
example : ∃ enc s us x, Selects W₂ [(0, [1])] enc s us x ∧ ∃ enc' s' us' y, InS x.kids enc' s' us' ∧
    y ∈ units us' ∧ y.st ≠ .on ∧ y.key ∉ selected W₂ [(0, [1])] s' :=
  ⟨_, _, _, _, ⟨.here, .head _, by decide, by decide⟩,
    _, _, _, _, .kids .here, .head _, by decide, by decide⟩

/-- `Selects`, with a global intro in a nested scoping block (`nested_global_resume`). -/
example : ∃ enc s us x, Selects (run W₁ [.flush [(0, [])], .frame 16]) [(0, [1])] enc s us x ∧
    ∃ e i m, InOn x.kids false e i m ∧ m.d.isIn = true ∧ m.d.global = true :=
  ⟨_, _, _, _, ⟨.here, .head _, by decide, by decide⟩,
    _, _, _, .kids (.inside (.unit (.here (.head _))) rfl), rfl, rfl⟩

/-- `teardown_view`: a frame 112 milliseconds later destroys the outer unit, whose first element has a
    teardown function that reads a derived. -/
example : ∃ enc s us x, InS W₂.tree enc s us ∧ x ∈ units us ∧
    ready (W₂.now + 112) (settle W₂.env (W₂.now + 112) us).1 (x.settle W₂.env (W₂.now + 112)) = true ∧
    ∃ e rd, (e, rd) ∈ tds (settle W₂.env (W₂.now + 112) x.kids).1 :=
  ⟨_, _, _, _, .here, .head _, by decide, _, _, .head _⟩

/-- The value that it reads: `v0` from before the flush that hid it, `v1` from after the flush before. -/
example : (frame W₂ 112).evs.filterMap (fun | .teardown _ v => some v | _ => none) = [[1]] := by decide

/-- The unit is selected again and removed by another flush: its teardown function sees the values from
    before the last flush that removed it (`v1` is `[3]`), not those from before the first one. -/
example : (run W₁ [.flush [(0, []), (1, [2])], .frame 16, .flush [(0, [1]), (1, [3])], .frame 16,
      .flush [(0, []), (1, [4])], .frame 512]).evs.filterMap (fun | .teardown _ v => some v | _ => none) =
    [[1, 3]] := by decide

/-- `shown_stays`: the unit that was selected again is there after its outros would have finished. -/
example : (units (match (run W₂ [.flush [(0, [1])], .frame 512]).tree with | .slot _ us _ => us | t => t)).map
    (fun x => x.st) = [.on] := by decide

/-- `{#if v0}<p></p><s in:f|global></s>{/if}`: `outro_immediate` for the value false of `v1`, and
    `outro_in_only`. -/
def P₂ : T := .slot (.ifb 1 false) 0 (fun _ => .el 1 [] false none .nil
  (.slot (.ifb 1 false) 1 (fun _ => .el 2 [dir true false true 128] false none .nil .nil) .nil)) .nil

example : ∃ enc s us x, Removes (start P₂ [(0, [1])] true) [(0, [])] enc s us x ∧ tOf true x.kids = [] ∧
    ∀ els, s.k ≠ .each els :=
  ⟨_, _, _, _, ⟨.here, .head _, rfl, by decide, rfl⟩, rfl, fun _ h => by cases h⟩

example : ∃ enc s us x, Removes (start P₂ [(0, [1]), (1, [1])] true) [(0, [])] enc s us x ∧
    (∃ z, z ∈ tOf true x.kids) ∧ ∀ e i m, (e, i, m) ∈ tOf true x.kids → m.d.isOut = false :=
  ⟨_, _, _, _, ⟨.here, .head _, rfl, by decide, rfl⟩, ⟨_, .head _⟩, fun e i m h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; rfl
    · cases h⟩

/-- `{#each v0 as k (k)}<p out:f></p>{/each}`. -/
def P₃ : T := .slot (.each false) 0 (fun _ => .el 1 [dir false true false 128] false none .nil .nil) .nil

/-- `outro_group_start` and `outro_group`: a flush removes two items of three, which form a group. -/
example : ∃ enc s us x y, s.k = .each false ∧ Removes (start P₃ [(0, [1, 2, 3])] true) [(0, [2])] enc s us x ∧
    Removes (start P₃ [(0, [1, 2, 3])] true) [(0, [2])] enc s us y ∧ x.id ≠ y.id ∧ x.key ≠ [] ∧ y.key ≠ [] :=
  ⟨_, _, _, _, _, rfl, ⟨.here, .head _, rfl, by decide, rfl⟩,
    ⟨.here, .tail _ (.tail _ (.head _)), rfl, by decide, rfl⟩, by decide, by decide, by decide⟩

example : ∃ enc s us x y, InS (flush (start P₃ [(0, [1, 2, 3])] true) [(0, [2])]).tree enc s us ∧
    x ∈ units us ∧ y ∈ units us ∧ x.id ≠ y.id ∧ x.st.inGroup 0 = true ∧ y.st.inGroup 0 = true :=
  ⟨_, _, _, _, _, .here, .head _, .tail _ (.tail _ (.head _)), by decide, rfl, rfl⟩

/-- `{#each v0 as k (k)}<p out:f {@attach …}></p>{/each}`, where the first item has a longer outro and the
    teardown functions read `v0` and `v1`. -/
def P₅ : T := .slot (.each false) 0 (fun key => .el 1 [dir false true false (if key = [1] then 128 else 32)]
  false (some (.der [0, 1])) .nil .nil) .nil

/-- `teardown_flush_only` and `teardown_flush_group`: the second item leaves during the flush that selects
    the first one again. It reads `v0`, which this flush writes, with the value `[]` from before it, and
    `v1`, which only the flush that removed the item wrote, with its current value `[2]`. -/
example : (run (start P₅ [(0, [1, 2]), (1, [1])] true) [.flush [(0, []), (1, [2])], .frame 64,
      .flush [(0, [1])]]).evs.filterMap (fun | .teardown _ v => some v | _ => none) = [[2]] := by decide

/-- `<svelte:element this={v0} transition:f></svelte:element>`. -/
def P₄ : T := .slot .dyn 0 (fun _ => .el 1 [dir true true false 128] false none .nil .nil) .nil

/-- `svelte_element_reselect`: the element with the tag name `[1]` is being removed, and the flush gives the
    tag name `[1]` or `[2]`. -/
example : ∃ enc s us, Updates (run (start P₄ [(0, [1])] true) [.frame 512, .flush [(0, [])], .frame 16])
      [(0, [1])] enc s us ∧
    s.k = .dyn ∧ MotionU.truthy [1] = true ∧ ∃ x ∈ units us, x.key = [1] ∧ x.st ≠ .on := by
  refine ⟨_, _, _, .here, rfl, rfl, _, .head _, ?_, ?_⟩ <;> decide

example : ∃ enc s us, Updates (run (start P₄ [(0, [1])] true) [.frame 512, .flush [(0, [])], .frame 16])
      [(0, [2])] enc s us ∧
    ∃ x ∈ units us, x.key ≠ [2] ∧ x.st ≠ .on :=
  ⟨_, _, _, .here, _, .head _, by decide, by decide⟩

end SvelteRender.Pkg13Transitions09.Examples
