/-
  Annex D.6 (SvelteRender), the instance tree on the reactivity machine, part 5: `unmount` and the
  destruction of a branch on the machine, and the main theorems, which connect the instance tree of
  `SvelteRender/ComponentsTree.lean` to the reactivity machine of Annex D.1:

  * `machine_mount`: `mount` followed by `flushSync()` on the machine runs the callbacks that the
    instance tree runs (`flushL`), in the same order, which is post-order of the instances
    (`machine_mount_order`); the state is a reachable state of the machine;
  * `machine_unmount`: `unmount` (DestroyEffect of the root effect from outside a flush) on the
    machine runs the teardowns that `unmount_spec` lists, in the same order;
  * `machine_branch`: DestroyEffect of the branch effect of any slot of the mounted tree runs the
    teardowns that `destroyBranch` lists after the removal of the DOM (`tdL`), which is the part of
    UpdateBranchSlot step 4 that `slot_switch` orders after the creation of the new branch;
  * `step_runs_machine`: the callbacks that a step of a run of the instance tree runs are a sublist
    of those that the machine runs for a separate mount of the new tree, so they are in its tree
    order (the step is not an operation of the machine).

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-link).
-/
import SvelteRender.LinkMachineMount

namespace SvelteRender.Link

open SvelteRender.Comp
open SvelteReactivity (St Event fset fset_ne fset_same)

set_option linter.unusedSectionVars false

variable {K V : Type} {M : Type} [Inhabited M] [DecidableEq M]

/-! ## Positions of effects in the rows -/

/-- `At b p es q p' x`: in the rows of the list `es` numbered from `b`, children of `p`, the effect
    `x` of the instance tree has its first row at `q` and is a child of `p'`
    (sec-reactivity-effect-records). -/
inductive At : Nat → Nat → List (Comp.Eff K V) → Nat → Nat → Comp.Eff K V → Prop
  | head (b p : Nat) (e : Comp.Eff K V) (es : List (Comp.Eff K V)) : At b p (e :: es) b p e
  | tail (b p : Nat) (e : Comp.Eff K V) (es : List (Comp.Eff K V)) (q p' : Nat) (x : Comp.Eff K V) :
      At (b + sizeE e) p es q p' x → At b p (e :: es) q p' x
  | inSlot (b p s : Nat) (c : Path) (ch : List (Option (CMap K V))) (alts : List (Tmpl K V))
      (key : Option Nat) (br es : List (Comp.Eff K V)) (q p' : Nat) (x : Comp.Eff K V) :
      At (b + 2) (b + 1) br q p' x → At b p (.slot s c ch alts key br :: es) q p' x

theorem at_seg (rs : List Row) {b p : Nat} {es : List (Comp.Eff K V)} {q p' : Nat} {x : Comp.Eff K V}
    (h : At b p es q p' x) (hs : Seg rs b (rowsL b p es)) (ho : Out rs b (b + sizeL es)) (hp : p < b) :
    Seg rs q (rowsE q p' x) ∧ Out rs q (q + sizeE x) ∧ p' < q := by
  induction h with
  | head b p e es =>
    simp only [rowsL] at hs
    exact ⟨(seg_append hs).1, out_head rs (by simpa [rowsL] using hs) ho hp, hp⟩
  | tail b p e es q p' x _ ih =>
    have hs' := hs
    simp only [rowsL] at hs'
    have hsl := (seg_append hs').2
    rw [rowsE_length] at hsl
    have hsz : sizeL (e :: es) = sizeE e + sizeL es := rfl
    exact ih hsl (out_mono rs (by rw [hsz, ← Nat.add_assoc] at ho; exact ho) (by omega)) (by omega)
  | inSlot b p s c ch alts key br es q p' x _ ih =>
    have hs' := hs
    simp only [rowsL] at hs'
    have hse := (seg_append hs').1
    have ho' := out_head rs hs ho hp
    simp only [rowsE] at hse
    obtain ⟨_, hs1⟩ := seg_cons hse
    obtain ⟨_, hs2⟩ := seg_cons hs1
    have hsz : sizeE (Comp.Eff.slot s c ch alts key br) = sizeL br + 2 := rfl
    rw [hsz] at ho'
    exact ih hs2 (by intro c' h1 h2 q' hq
                     rcases ho' c' (by omega) h2 q' hq with h | h
                     · exact Or.inl (by omega)
                     · exact Or.inr (by omega)) (by omega)

/-! ## Unmount and the destruction of a branch -/

section destroy
variable (effs : List (Comp.Eff K V))

local notation "G" => (graphOf (rows effs) : SvelteReactivity.Graph M)

/-- The teardown events of the user effects of a list, as the instance tree writes them
    (sec-runteardown, sec-destroyeffect step 5). -/
def tdsOf (es : List (Comp.Eff K V)) : List (Comp.Ev K V) :=
  (usersL es).filterMap (fun u => if u.2.2.1.teardown then some (Comp.Ev.teardown u.1 u.2.1) else none)

theorem tdRow_rowsL (b p : Nat) (es : List (Comp.Eff K V)) :
    (rowsL b p es).filterMap (tdRow : Row → Option (Comp.Ev K V)) = tdsOf es := by
  unfold tdsOf
  exact rowsL_filterMap (K := K) (V := V) _ (fun c r k => if k.teardown then some (Comp.Ev.teardown c r) else none)
    (fun r hr => by simp [tdRow, hr])
    (fun par c r k => by simp [tdRow]) b p es

/-- **`unmount` on the machine** (sec-unmount step 5, sec-destroyeffect,
    sec-destroyeffectchildren): DestroyEffect of the root effect, from outside a flush, in the state
    after the first flush of a mount destroys every effect of the tree, and the teardowns that run
    are those of the user effects of the tree that have one, in tree order. -/
theorem unmount_machine (st : St M) (hM : Mounted effs st) :
    (∀ j, j < (rows effs).length → (SvelteReactivity.destroyTop G 0 st).dead j = true) ∧
    ∃ evs, (SvelteReactivity.destroyTop G 0 st).ev = st.ev ++ evs ∧
      evs.filterMap (tdOfEv (rows effs) : Event → Option (Comp.Ev K V)) = tdsOf effs := by
  have h0 : st.dead 0 = false := (hM.live 0 (by simp [rows])).1
  have hD : SvelteReactivity.destroyTop G 0 st = SvelteReactivity.destroy G 0 st := by
    simp [SvelteReactivity.destroyTop, h0]
  rw [hD, destroy_fold, children_root]
  have hpre : ∀ j, 1 ≤ j → j < 1 + sizeL effs → st.dead j = false ∧ st.td j = (G).teardown j [] :=
    fun j _ h2 => ⟨(hM.live j (by rw [rows_length]; omega)).1, hM.td j (by rw [rows_length]; omega)⟩
  have g1 := destroyL (K := K) (V := V) (rows effs) effs 1 0 st (seg_rows effs) (out_rows effs) (by omega) hpre
  have g2 := gone_tail (K := K) (V := V) (rows effs) 0 _
    (by rw [(g1.outside 0 (Or.inl (by omega))).2]; exact hM.td 0 (by simp [rows]))
  have g := Gone.after (rows effs) g1 g2 (tdOf_nonuser (rows effs) 0 (by rw [rowAt_rows_zero]; simp))
  refine ⟨fun j hj => (g.inside j (Nat.zero_le _) (by rw [rows_length] at hj; omega)).1, ?_⟩
  obtain ⟨evs, he, hf⟩ := g.ev
  refine ⟨evs, he, ?_⟩
  rw [hf]
  have hl : (rows effs).length = 1 + sizeL effs := by rw [rows_length]; omega
  rw [← hl, ← List.range_eq_range']
  have := range_filterMap (fun r => (tdRow r : Option (Comp.Ev K V))) (rows effs)
  simp only [← tdOf_eq] at this
  rw [this]
  simp only [rows, List.filterMap_cons, tdRow, reduceCtorEq, false_and, ite_false]
  exact tdRow_rowsL 1 0 effs

/-- **The destruction of a branch on the machine** (sec-updatebranchslot step 4, sec-destroyeffect,
    sec-destroyeffectchildren): for every branch slot of the tree, DestroyEffect of its branch
    effect, from outside a flush, in the state after the first flush of a mount destroys the branch
    effect and the effects of the branch and nothing else, and the teardowns that run are those of
    the user effects of the branch that have one, in tree order. -/
theorem branch_machine (st : St M) (hM : Mounted effs st) {q p' s : Nat} {c : Path}
    {ch : List (Option (CMap K V))} {alts : List (Tmpl K V)} {key : Option Nat} {br : List (Comp.Eff K V)}
    (hat : At 1 0 effs q p' (.slot s c ch alts key br)) :
    (∀ j, q + 1 ≤ j → j < q + 2 + sizeL br → (SvelteReactivity.destroyTop G (q + 1) st).dead j = true) ∧
    (∀ j, (j ≤ q ∨ q + 2 + sizeL br ≤ j) →
      (SvelteReactivity.destroyTop G (q + 1) st).dead j = st.dead j ∧
      (SvelteReactivity.destroyTop G (q + 1) st).td j = st.td j) ∧
    ∃ evs, (SvelteReactivity.destroyTop G (q + 1) st).ev = st.ev ++ evs ∧
      evs.filterMap (tdOfEv (rows effs) : Event → Option (Comp.Ev K V)) = tdsOf br := by
  obtain ⟨hs, ho, _⟩ := at_seg (rows effs) hat (seg_rows effs) (out_rows effs) (by omega)
  have hsz : sizeE (Comp.Eff.slot s c ch alts key br) = sizeL br + 2 := rfl
  have hlen : q + sizeL br + 2 ≤ (rows effs).length := by
    have := seg_lt hs (sizeE (Comp.Eff.slot s c ch alts key br) - 1)
      (by rw [rowsE_length]; simp [sizeE])
    rw [hsz] at this; omega
  have h1 : st.dead (q + 1) = false := (hM.live (q + 1) (by omega)).1
  have hD : SvelteReactivity.destroyTop G (q + 1) st = SvelteReactivity.destroy G (q + 1) st := by
    simp [SvelteReactivity.destroyTop, h1]
  rw [hD, destroy_fold, children_branch (rows effs) q p' s c ch alts key br hs ho]
  have hs' := hs
  simp only [rowsE] at hs'
  obtain ⟨_, hs1⟩ := seg_cons hs'
  obtain ⟨hb1, hs2⟩ := seg_cons hs1
  rw [hsz] at ho
  have g1 := destroyL (K := K) (V := V) (rows effs) br (q + 2) (q + 1) st hs2
    (by intro c' h1' h2' q' hq
        rcases ho c' (by omega) h2' q' hq with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)) (by omega)
    (fun j _ h2 => ⟨(hM.live j (by omega)).1, hM.td j (by omega)⟩)
  have g2 := gone_tail (K := K) (V := V) (rows effs) (q + 1) _
    (by rw [(g1.outside (q + 1) (Or.inl (by omega))).2]; exact hM.td (q + 1) (by omega))
  have g := Gone.after (rows effs) g1 g2
    (tdOf_nonuser (rows effs) (q + 1) (by rw [rowAt_of hb1]; simp))
  refine ⟨fun j h1 h2 => (g.inside j h1 (by omega)).1,
    fun j h => g.outside j (by omega), ?_⟩
  obtain ⟨evs, he, hf⟩ := g.ev
  refine ⟨evs, he, ?_⟩
  rw [hf, Nat.add_comm 1 (sizeL br), List.range'_succ, List.filterMap_cons,
    tdOf_nonuser (rows effs) (q + 1) (by rw [rowAt_of hb1]; simp)]
  simp only
  have := range'_filterMap (fun r => (tdRow r : Option (Comp.Ev K V))) (rows effs) _ (q + 1 + 1) hs2
  rw [rowsL_length] at this
  simp only [← tdOf_eq] at this
  rw [this]
  exact tdRow_rowsL _ _ br

end destroy

/-! ## The instance tree on the machine -/

section comp
variable [DecidableEq K] {caller : List (Option (CMap K V))} {opt : Option (CMap K V)} {t : Tmpl K V}

theorem tdsOf_flushL (es : List (Comp.Eff K V)) : tdsOf es = tdL (flushL es).2 := by
  rw [tdL_users, flushL_users, List.filterMap_map]
  unfold tdsOf
  congr 1

/-- **`mount` and `flushSync()` on the reactivity machine** (sec-mount, sec-flush,
    lifecycle.onmount.timing, component.mount.effects-deferred): for every template, every
    assignment of keys and every initial value of the sources, the machine of Annex D.1, started in
    its initial state for the graph of the effect tree of the mount and flushed with a round limit of
    at least 2, completes the flush in a reachable state in which every effect of the tree exists
    and is clean, and the callbacks that its runs log are exactly those that the instance tree runs
    in its first flush, in the same order. -/
theorem machine_mount (σ : Nat → Option Nat) (vals : Nat → M) (k : Nat) :
    ∃ st, SvelteReactivity.flush (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M)
        (k + 2) (SvelteReactivity.init (graphOf (rows (mount σ caller opt t).2)) vals) = .ok st ∧
      SvelteReactivity.Reachable (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) st ∧
      Mounted (mount σ caller opt t).2 st ∧
      st.ev.filterMap (runOf (rows (mount σ caller opt t).2) : Event → Option (Comp.Ev K V)) =
        (flushL (mount σ caller opt t).2).1 := by
  obtain ⟨st, hf, hM, hr⟩ := mount_flush (M := M) (mount σ caller opt t).2 vals k
  refine ⟨st, hf, .flushOk (k + 2) (.init vals) hf, hM, ?_⟩
  rw [hr, mount_runs]

/-- **Post-order on the machine** (lifecycle.onmount.order, component.instance.effects-order,
    reactivity.effect.order-mount): the callbacks that the machine runs after a mount are in
    post-order of the instances. The two sources of the order are separate: the machine runs the
    user effects in tree order (sec-runusereffects, `machine_mount`), and the instance tree places
    the effects of the template of an instance before its own deferred user effects (`inst`, step 3
    of sec-createusereffect and the paragraph after it), from which `mount_runs_order`
    (`ComponentsLaws.lean`) derives post-order. This theorem composes the two. -/
theorem machine_mount_order (σ : Nat → Option Nat) (vals : Nat → M) (k : Nat) :
    ∃ st, SvelteReactivity.flush (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M)
        (k + 2) (SvelteReactivity.init (graphOf (rows (mount σ caller opt t).2)) vals) = .ok st ∧
      (st.ev.filterMap (runOf (rows (mount σ caller opt t).2) : Event → Option (Comp.Ev K V))).Pairwise
        (fun a b => PostOrd a.pos b.pos) := by
  obtain ⟨st, hf, _, _, hr⟩ := machine_mount (M := M) (caller := caller) (opt := opt) (t := t) σ vals k
  exact ⟨st, hf, by rw [hr]; exact mount_runs_order σ⟩

/-- **`unmount` on the reactivity machine** (sec-unmount, sec-destroyeffect, lifecycle.ondestroy,
    lifecycle.onmount.cleanup, lifecycle.ondestroy.order): in the state of `machine_mount`,
    DestroyEffect of the root effect leaves a reachable state of the machine in which no effect of
    the tree exists, and the teardowns that it runs are exactly those that `unmount` of the
    instance tree runs after removing the DOM, in the same order (post-order, `unmount_order`). -/
theorem machine_unmount (σ : Nat → Option Nat) (st : St M)
    (hr : SvelteReactivity.Reachable (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) st)
    (hM : Mounted (mount σ caller opt t).2 st) :
    let st' := SvelteReactivity.destroyTop (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) 0 st
    SvelteReactivity.Reachable (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) st' ∧
    (∀ j, j < (rows (mount σ caller opt t).2).length → st'.dead j = true) ∧
    ∃ evs, st'.ev = st.ev ++ evs ∧
      unmount (flushL (mount σ caller opt t).2).2 =
        .removed [] :: evs.filterMap (tdOfEv (rows (mount σ caller opt t).2) : Event → Option (Comp.Ev K V)) := by
  intro st'
  obtain ⟨hd, evs, he, hf⟩ := unmount_machine (M := M) (mount σ caller opt t).2 st hM
  refine ⟨.destroy 0 hr, hd, evs, he, ?_⟩
  rw [hf, unmount_spec (Reach.mount σ)]
  rfl

/-- **The destruction of a branch on the machine** (sec-updatebranchslot step 4, sec-destroyeffect,
    component.instance.destroy, if.update.switch): for every branch slot of a mounted tree,
    DestroyEffect of its branch effect in the state of `machine_mount` destroys exactly the branch
    and its content, and the teardowns that it runs are those that the instance tree runs when it
    destroys the branch (`destroyBranch` after the removal of the DOM: `tdL` of the branch after the
    flush), in the same order. -/
theorem machine_branch (σ : Nat → Option Nat) (st : St M)
    (hr : SvelteReactivity.Reachable (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) st)
    (hM : Mounted (mount σ caller opt t).2 st) {q p' s : Nat} {c : Path}
    {ch : List (Option (CMap K V))} {alts : List (Tmpl K V)} {key : Option Nat} {br : List (Comp.Eff K V)}
    (hat : At 1 0 (mount σ caller opt t).2 q p' (.slot s c ch alts key br)) :
    let st' := SvelteReactivity.destroyTop
      (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) (q + 1) st
    SvelteReactivity.Reachable (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) st' ∧
    (∀ j, q + 1 ≤ j → j < q + 2 + sizeL br → st'.dead j = true) ∧
    (∀ j, (j ≤ q ∨ q + 2 + sizeL br ≤ j) → st'.dead j = st.dead j ∧ st'.td j = st.td j) ∧
    ∃ evs, st'.ev = st.ev ++ evs ∧
      evs.filterMap (tdOfEv (rows (mount σ caller opt t).2) : Event → Option (Comp.Ev K V)) =
        tdL (flushL br).2 := by
  intro st'
  obtain ⟨h1, h2, evs, he, hf⟩ := branch_machine (M := M) (mount σ caller opt t).2 st hM hat
  exact ⟨.destroy (q + 1) hr, h1, h2, evs, he, by rw [hf, tdsOf_flushL]⟩

theorem sublist_runEv : ∀ (l : List (Path × Nat × UKind × Bool)),
    (l.filterMap (runEv : _ → Option (Comp.Ev K V))).Sublist
      ((l.map (setRan false)).filterMap (runEv : _ → Option (Comp.Ev K V)))
  | [] => List.Sublist.slnil
  | u :: l => by
    have ih := sublist_runEv l
    obtain ⟨c, r, k, ran⟩ := u
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
    have e1 : runEv (setRan false (c, r, k, ran)) = (if k.logsRun then some (Comp.Ev.run c r) else none :
        Option (Comp.Ev K V)) := by simp [runEv, setRan]
    rw [e1]
    cases h : k.logsRun
    · have : runEv (c, r, k, ran) = (none : Option (Comp.Ev K V)) := by simp [runEv, h]
      rw [this]; exact ih
    · cases ran
      · have : runEv (c, r, k, false) = (some (Comp.Ev.run c r) : Option (Comp.Ev K V)) := by
          simp [runEv, h]
        rw [this]; exact ih.cons_cons _
      · have : runEv (c, r, k, true) = (none : Option (Comp.Ev K V)) := by simp [runEv]
        rw [this]; exact ih.cons _

/-- **The order of the runs of a step against a mount of the new tree** (sec-updatebranchslot,
    sec-runusereffects, reactivity.effect.order-mount): in every state of a run of the instance tree,
    the callbacks that a step to the keys `σ'` runs (those of the instances that it creates) are a
    sublist of the callbacks that the machine runs when it mounts and flushes the tree of `σ'` from
    its initial state, so they are in the tree order of the machine. The step itself is not run on
    the machine: the effect tree of the machine is static, and the creation of a branch is not one
    of its operations (sec-annex-d-render-link-not-proved). -/
theorem step_runs_machine {σ : Nat → Option Nat} {effs : List (Comp.Eff K V)}
    (h : Reach caller opt t σ effs) (σ' : Nat → Option Nat) (vals : Nat → M) (k : Nat) :
    ∃ st, SvelteReactivity.flush (graphOf (rows (mount σ' caller opt t).2) : SvelteReactivity.Graph M)
        (k + 2) (SvelteReactivity.init (graphOf (rows (mount σ' caller opt t).2)) vals) = .ok st ∧
      (flushL (updL σ' effs).2).1.Sublist
        (st.ev.filterMap (runOf (rows (mount σ' caller opt t).2) : Event → Option (Comp.Ev K V))) := by
  obtain ⟨st, hf, _, _, hr⟩ := machine_mount (M := M) (caller := caller) (opt := opt) (t := t) σ' vals k
  refine ⟨st, hf, ?_⟩
  rw [hr, flushL_events, flushL_events]
  have hshape : (usersL (updL σ' effs).2).map (setRan false) = usersL (mount σ' caller opt t).2 := by
    rw [← eraseL_users, updL_erase, reach_shape h]; exact congrArg usersL (inst_upd σ' σ t _ [])
  rw [← hshape]
  exact sublist_runEv _

end comp

end SvelteRender.Link
