/-
  Annex D.6 (SvelteRender), rows 10, 14, 15 and 16 of the coverage table
  (sec-annex-d-render-rows-1016-step): the destructions of an update on the reactivity machine of
  Annex D.1.

  An update to the keys `σ'` (a flush after writes, sec-flush, sec-traverseeffecttree) runs, for
  each branch slot whose key changes and whose enclosing slots keep their branches, UpdateBranchSlot
  (sec-updatebranchslot): the new branch is created (step 3) and the current branch is destroyed
  (step 4, DestroyEffect, sec-destroyeffect). The effect tree of the machine of Annex D.1 is static:
  it cannot create the new branch. It can destroy the current one: this file proves that the
  teardowns of every update of the instance tree, in any state of a run (`Reach`), are exactly those
  that the machine of Annex D.1 runs when it applies DestroyEffect to the branch effects of the
  slots that the update switches (`swL`), in tree order, from the state after the first flush of a
  mount with the keys before the update (`machine_step_teardowns`), and that the machine is quiet
  afterwards (`Quiet`, `SvelteRender/Rows1016Quiet.lean`). The callbacks of the update are compared
  with a mount of the new keys by `step_runs_machine` (sec-annex-d-render-link); the creation of a
  branch is not an operation of the machine.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-rows-1016-step).
-/
import SvelteRender.Rows1016Quiet
import SvelteRender.Rows1016Main

namespace SvelteRender.Link

open SvelteRender.Comp
open SvelteReactivity (St Event fset fset_ne fset_same)

set_option linter.unusedSectionVars false

variable {K V : Type} {M : Type} [Inhabited M] [DecidableEq M]

/-- Whether an event is a teardown (sec-runteardown). -/
def isTdEv : Comp.Ev K V → Bool
  | .teardown .. => true
  | _ => false

mutual
/-- The branch effects that an update to the keys `σ'` destroys (sec-updatebranchslot step 4), for
    an effect whose first row is `b` (sec-reactivity-effect-records): a slot whose key changes gives
    its branch effect, at `b + 1`, with the effects of its branch; a slot that keeps its branch
    gives those of its branch (step 1, then step 2.f of sec-traverseeffecttree); a user effect
    gives none. -/
def swE (σ' : Nat → Option Nat) (b : Nat) : Comp.Eff K V → List (Nat × List (Comp.Eff K V))
  | .user .. => []
  | .slot s _ _ _ key br => if σ' s = key then swL σ' (b + 2) br else [(b + 1, br)]

/-- `swE` of a list of effects numbered from `b`, in tree order (sec-traverseeffecttree). -/
def swL (σ' : Nat → Option Nat) (b : Nat) : List (Comp.Eff K V) → List (Nat × List (Comp.Eff K V))
  | [] => []
  | e :: es => swE σ' b e ++ swL σ' (b + sizeE e) es
end

/-! ## The instance tree -/

section tree
variable [DecidableEq K]

theorem tdL_all_td (es : List (Comp.Eff K V)) : ∀ x ∈ tdL es, isTdEv x = true := by
  intro x hx
  rw [tdL_users] at hx
  obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp hx
  simp only [tdEv] at hu
  split at hu
  · cases hu; rfl
  · cases hu

theorem filter_tdL (es : List (Comp.Eff K V)) : (tdL es).filter isTdEv = tdL es :=
  List.filter_eq_self.mpr (fun x hx => by simp [tdL_all_td es x hx])

mutual
/-- The teardowns of the update of the block effects are those of the switched branches, in tree
    order (sec-updatebranchslot step 4, sec-destroyeffect, sec-traverseeffecttree). -/
theorem updE_td (σ' : Nat → Option Nat) : ∀ (b : Nat) (e : Comp.Eff K V),
    (updE σ' e).1.filter isTdEv = (swE σ' b e).flatMap (fun x => tdL x.2)
  | _, .user .. => by simp [updE, swE]
  | b, .slot s c ch alts key br => by
    simp only [updE, swE]
    split
    · exact updL_td σ' (b + 2) br
    · rw [List.filter_append]
      have h1 : (instSel σ' ch c (σ' s) 0 alts).1.filter isTdEv = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := (instSel_no_run σ' alts ch c (σ' s) 0 x hx).2
        cases x <;> simp_all [isTdEv]
      have h2 : (destroyBranch c alts key br).filter isTdEv = tdL br := by
        unfold destroyBranch
        split
        · split
          · rw [List.filter_cons]; simp only [isTdEv]; exact filter_tdL br
          · exact filter_tdL br
        · exact filter_tdL br
      rw [h1, h2]; simp

theorem updL_td (σ' : Nat → Option Nat) : ∀ (b : Nat) (es : List (Comp.Eff K V)),
    (updL σ' es).1.filter isTdEv = (swL σ' b es).flatMap (fun x => tdL x.2)
  | _, [] => by simp [updL, swL]
  | b, e :: es => by
    simp only [updL, swL, List.filter_append, List.flatMap_append]
    rw [updE_td σ' b e, updL_td σ' (b + sizeE e) es]
end

/-- **The teardowns of a step of the instance tree** (sec-flush, sec-updatebranchslot step 4,
    sec-runusereffects): those of the branches of the switched slots, in tree order; the user
    effects that run after the update run no teardown. -/
theorem step_td (σ' : Nat → Option Nat) (es : List (Comp.Eff K V)) :
    (Comp.step σ' es).1.filter isTdEv = (swL σ' 1 es).flatMap (fun x => tdL x.2) := by
  simp only [Comp.step, List.filter_append]
  rw [updL_td σ' 1 es]
  have : (flushL (updL σ' es).2).1.filter isTdEv = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := Upd.flushL_all_run _ x hx
    cases x <;> simp_all [isTdEv, Upd.isRun]
  rw [this, List.append_nil]

end tree

/-! ## Shape of the switched branches -/

mutual
theorem sizeE_erase : ∀ e : Comp.Eff K V, sizeE (eraseE e) = sizeE e
  | .user .. => rfl
  | .slot _ _ _ _ _ br => by simp only [eraseE, sizeE]; rw [sizeL_erase br]
theorem sizeL_erase : ∀ es : List (Comp.Eff K V), sizeL (eraseL es) = sizeL es
  | [] => rfl
  | e :: es => by simp only [eraseL, sizeL]; rw [sizeE_erase e, sizeL_erase es]
end

mutual
theorem swE_erase (σ' : Nat → Option Nat) : ∀ (b : Nat) (e : Comp.Eff K V),
    swE σ' b (eraseE e) = (swE σ' b e).map (fun x => (x.1, eraseL x.2))
  | _, .user .. => rfl
  | b, .slot s c ch alts key br => by
    simp only [eraseE, swE]
    split
    · exact swL_erase σ' (b + 2) br
    · rfl
theorem swL_erase (σ' : Nat → Option Nat) : ∀ (b : Nat) (es : List (Comp.Eff K V)),
    swL σ' b (eraseL es) = (swL σ' b es).map (fun x => (x.1, eraseL x.2))
  | _, [] => rfl
  | b, e :: es => by
    simp only [eraseL, swL, List.map_append]
    rw [swE_erase σ' b e, sizeE_erase e, swL_erase σ' (b + sizeE e) es]
end

mutual
/-- The switched branches are branch slots of the tree (sec-createbranchslot), at their positions
    (`At`), and their users are users of the tree. -/
theorem swE_at (σ' : Nat → Option Nat) : ∀ (b p : Nat) (e : Comp.Eff K V) (es : List (Comp.Eff K V)),
    ∀ x ∈ swE σ' b e, ∃ q p' s c ch alts key, x.1 = q + 1 ∧
      At b p (e :: es) q p' (.slot s c ch alts key x.2) ∧ (∀ u ∈ usersL x.2, u ∈ usersE e)
  | _, _, .user .., _, x, hx => by simp [swE] at hx
  | b, p, .slot s c ch alts key br, es, x, hx => by
    simp only [swE] at hx
    split at hx
    · obtain ⟨q, p', s', c', ch', alts', key', h1, h2, h3⟩ := swL_at σ' (b + 2) (b + 1) br x hx
      exact ⟨q, p', s', c', ch', alts', key', h1, .inSlot b p s c ch alts key br es q p' _ h2,
        fun u hu => by simp only [usersE]; exact h3 u hu⟩
    · simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨b, p, s, c, ch, alts, key, rfl, .head b p _ es, fun u hu => by simpa [usersE] using hu⟩

theorem swL_at (σ' : Nat → Option Nat) : ∀ (b p : Nat) (es : List (Comp.Eff K V)),
    ∀ x ∈ swL σ' b es, ∃ q p' s c ch alts key, x.1 = q + 1 ∧
      At b p es q p' (.slot s c ch alts key x.2) ∧ (∀ u ∈ usersL x.2, u ∈ usersL es)
  | _, _, [], x, hx => by simp [swL] at hx
  | b, p, e :: es, x, hx => by
    simp only [swL, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨q, p', s, c, ch, alts, key, h1, h2, h3⟩ := swE_at σ' b p e es x hx
      exact ⟨q, p', s, c, ch, alts, key, h1, h2, fun u hu => by simp only [usersL]; exact List.mem_append_left _ (h3 u hu)⟩
    · obtain ⟨q, p', s, c, ch, alts, key, h1, h2, h3⟩ := swL_at σ' (b + sizeE e) p es x hx
      exact ⟨q, p', s, c, ch, alts, key, h1, .tail b p e es q p' _ h2,
        fun u hu => by simp only [usersL]; exact List.mem_append_right _ (h3 u hu)⟩
end

mutual
/-- The switched branches of an effect lie within its rows, in tree order, and do not overlap
    (sec-reactivity-effect-records: a pre-order numbering). -/
theorem swE_range (σ' : Nat → Option Nat) : ∀ (b : Nat) (e : Comp.Eff K V),
    (∀ x ∈ swE σ' b e, b ≤ x.1 ∧ x.1 + (1 + sizeL x.2) ≤ b + sizeE e) ∧
      (swE σ' b e).Pairwise (fun x y => x.1 + (1 + sizeL x.2) ≤ y.1)
  | _, .user .. => by simp [swE]
  | b, .slot s c ch alts key br => by
    simp only [swE]
    split
    · obtain ⟨h1, h2⟩ := swL_range σ' (b + 2) br
      refine ⟨fun x hx => ?_, h2⟩
      have := h1 x hx; simp only [sizeE]; omega
    · refine ⟨fun x hx => ?_, by simp⟩
      simp only [List.mem_singleton] at hx; subst hx; simp only [sizeE]; omega

theorem swL_range (σ' : Nat → Option Nat) : ∀ (b : Nat) (es : List (Comp.Eff K V)),
    (∀ x ∈ swL σ' b es, b ≤ x.1 ∧ x.1 + (1 + sizeL x.2) ≤ b + sizeL es) ∧
      (swL σ' b es).Pairwise (fun x y => x.1 + (1 + sizeL x.2) ≤ y.1)
  | _, [] => by simp [swL]
  | b, e :: es => by
    obtain ⟨h1, h2⟩ := swE_range σ' b e
    obtain ⟨h3, h4⟩ := swL_range σ' (b + sizeE e) es
    simp only [swL]
    refine ⟨fun x hx => ?_, List.pairwise_append.mpr ⟨h2, h4, fun x hx y hy => ?_⟩⟩
    · rcases List.mem_append.mp hx with hx | hx
      · have := h1 x hx; simp only [sizeL]; omega
      · have := h3 x hx; simp only [sizeL]; omega
    · have := h1 x hx; have := h3 y hy; omega
end

/-! ## On the machine -/

section machine
variable (effs : List (Comp.Eff K V))

local notation "G" => (graphOf (rows effs) : SvelteReactivity.Graph M)

/-- The teardowns that DestroyEffect of a branch effect whose effects all exist runs are those of
    the user effects of the branch, in tree order (sec-destroyeffect, sec-runteardown). -/
theorem range_live_tds {st : St M} {q p' s : Nat} {c : Path} {ch : List (Option (CMap K V))}
    {alts : List (Tmpl K V)} {key : Option Nat} {br : List (Comp.Eff K V)}
    (hat : At 1 0 effs q p' (.slot s c ch alts key br))
    (hl : ∀ j, q + 1 ≤ j → j < q + 1 + (1 + sizeL br) → st.dead j = false) :
    (List.range' (q + 1) (1 + sizeL br)).filterMap (liveTd (rows effs) st : Nat → Option (Comp.Ev K V)) =
      tdsOf br := by
  obtain ⟨hs, _, _⟩ := at_seg (rows effs) hat (seg_rows effs) (out_rows effs) (by omega)
  have hs' := hs
  simp only [rowsE] at hs'
  obtain ⟨_, hs1⟩ := seg_cons hs'
  obtain ⟨hb1, hs2⟩ := seg_cons hs1
  have hc : (List.range' (q + 1) (1 + sizeL br)).filterMap (liveTd (rows effs) st : Nat → Option (Comp.Ev K V)) =
      (List.range' (q + 1) (1 + sizeL br)).filterMap (tdOf (rows effs) : Nat → Option (Comp.Ev K V)) := by
    apply fm_congr
    intro j hj; rw [List.mem_range'_1] at hj
    simp [liveTd, hl j hj.1 hj.2]
  rw [hc, Nat.add_comm 1 (sizeL br), List.range'_succ, List.filterMap_cons,
    tdOf_nonuser (rows effs) (q + 1) (by rw [rowAt_of hb1]; simp)]
  have := range'_filterMap (fun r => (tdRow r : Option (Comp.Ev K V))) (rows effs) _ (q + 1 + 1) hs2
  rw [rowsL_length] at this
  simp only [← tdOf_eq] at this
  rw [this]
  exact tdRow_rowsL _ _ br

/-- **DestroyEffect of a sequence of branch effects** (sec-destroyeffect, sec-updatebranchslot
    step 4): from a quiet state, DestroyEffect of the branch effects of branch slots of the tree
    whose rows are in tree order, do not overlap and all exist, one after the other, leaves a quiet
    state and runs the teardowns of the user effects of each branch, branch after branch, in tree
    order. -/
theorem destroys_branches : ∀ (L : List (Nat × List (Comp.Eff K V))) {st : St M}, Quiet effs st →
    (∀ x ∈ L, ∃ q p' s c ch alts key, x.1 = q + 1 ∧ At 1 0 effs q p' (.slot s c ch alts key x.2)) →
    L.Pairwise (fun x y => x.1 + (1 + sizeL x.2) ≤ y.1) →
    (∀ x ∈ L, ∀ j, x.1 ≤ j → j < x.1 + (1 + sizeL x.2) → st.dead j = false) →
    let st' := L.foldl (fun a x => SvelteReactivity.destroyTop G x.1 a) st
    Quiet effs st' ∧ ∃ evs, st'.ev = st.ev ++ evs ∧
      evs.filterMap (tdOfEv (rows effs) : Event → Option (Comp.Ev K V)) = L.flatMap (fun x => tdsOf x.2)
  | [], st, h, _, _, _ => ⟨h, [], by simp, by simp⟩
  | x :: L, st, h, hat, hp, hl => by
    obtain ⟨q, p', s, c, ch, alts, key, hx, hatx⟩ := hat x (by simp)
    have hn : Node effs x.1 (1 + sizeL x.2) := by rw [hx]; exact .branch hatx
    obtain ⟨hr1, hS1, g⟩ := machine_destroy effs h.reach h.settled hn
    have hq1 : Quiet effs (SvelteReactivity.destroyTop G x.1 st) :=
      (quiet_op effs h (.destroy x.1) ⟨_, hn⟩).1
    have hp' := List.pairwise_cons.mp hp
    have hl1 : ∀ y ∈ L, ∀ j, y.1 ≤ j → j < y.1 + (1 + sizeL y.2) →
        (SvelteReactivity.destroyTop G x.1 st).dead j = false := by
      intro y hy j h1 h2
      have := hp'.1 y hy
      rw [(g.outside j (Or.inr (by omega))).1]
      exact hl y (by simp [hy]) j h1 h2
    obtain ⟨hq2, evs, he, hf⟩ := destroys_branches L hq1 (fun y hy => hat y (by simp [hy])) hp'.2 hl1
    obtain ⟨e₁, h1, h1'⟩ := g.ev
    refine ⟨hq2, e₁ ++ evs, ?_, ?_⟩
    · simp only [List.foldl_cons]; rw [he, h1, List.append_assoc]
    · rw [List.filterMap_append, h1', hf, List.flatMap_cons]
      congr 1
      have := range_live_tds effs (st := st) (q := q) hatx
        (fun j h1 h2 => hl x (by simp) j (by omega) (by omega))
      rw [hx]
      exact this

end machine

/-! ## Updates of the instance tree on the machine -/

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} : ∀ (l : List α), (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      flatMap_congr_mem l (fun x hx => h x (by simp [hx]))]

section comp
variable [DecidableEq K] {caller : List (Option (CMap K V))} {opt : Option (CMap K V)} {t : Tmpl K V}

/-- The teardowns that the machine lists for the effects of a branch whose user effects have all
    run are those of the instance tree (sec-runteardown). -/
theorem tdsOf_erase (br : List (Comp.Eff K V)) (hr : ∀ u ∈ usersL br, u.2.2.2 = true) :
    tdsOf (eraseL br) = tdL br := by
  unfold tdsOf
  rw [eraseL_users, tdL_users, List.filterMap_map]
  apply fm_congr
  intro u hu
  obtain ⟨c, r, k, ran⟩ := u
  have : ran = true := hr _ hu
  subst this
  simp only [Function.comp_apply, setRan, tdEv, Bool.true_and]
  by_cases hk : k.teardown = true <;> simp [hk]

/-- **The destructions of every update on the reactivity machine** (sec-flush,
    sec-traverseeffecttree, sec-updatebranchslot step 4, sec-destroyeffect,
    sec-destroyeffectchildren; if.update.switch, component.dynamic.switch, render.callee-change,
    lifecycle.ondestroy.order, reactivity.inv.teardown-once): for every state of a run of the
    instance tree with the keys `σ` and every update to the keys `σ'`, the teardowns that the update
    runs are exactly, in the same order, those that the machine of Annex D.1 runs when, from the
    state after the first flush of a mount with the keys `σ`, it applies DestroyEffect to the branch
    effects of the slots that the update switches (`swL`), one after the other in tree order; the
    machine is quiet afterwards, so every theorem of `Rows1016Quiet.lean` applies from there. The
    effect tree of the machine is static, so the creation of the new branches (step 3) is not an
    operation of it; their callbacks are those of a mount of the new keys
    (`step_runs_machine`). -/
theorem machine_step_teardowns {σ : Nat → Option Nat} {es : List (Comp.Eff K V)}
    (h : Reach caller opt t σ es) (σ' : Nat → Option Nat) (vals : Nat → M) (k : Nat) :
    ∃ st, SvelteReactivity.flush (graphOf (rows (Comp.mount σ caller opt t).2) : SvelteReactivity.Graph M)
        (k + 2) (SvelteReactivity.init (graphOf (rows (Comp.mount σ caller opt t).2)) vals) = .ok st ∧
      let st' := (swL σ' 1 (Comp.mount σ caller opt t).2).foldl (fun (a : St M) x =>
        SvelteReactivity.destroyTop (graphOf (rows (Comp.mount σ caller opt t).2) : SvelteReactivity.Graph M) x.1 a) st
      Quiet (Comp.mount σ caller opt t).2 st' ∧
      ∃ evs, st'.ev = st.ev ++ evs ∧
        evs.filterMap (tdOfEv (rows (Comp.mount σ caller opt t).2) : Event → Option (Comp.Ev K V)) =
          (Comp.step σ' es).1.filter isTdEv := by
  obtain ⟨st, hf, hM, hq⟩ := quiet_mount (M := M) (caller := caller) (opt := opt) (t := t) σ vals k
  refine ⟨st, hf, ?_⟩
  intro st'
  have hshape : (Comp.mount σ caller opt t).2 = eraseL es := (reach_shape h).symm
  have hat := swL_at (K := K) (V := V) σ' 1 0 (Comp.mount σ caller opt t).2
  have hrg := swL_range (K := K) (V := V) σ' 1 (Comp.mount σ caller opt t).2
  obtain ⟨hq2, evs, he, hev⟩ := destroys_branches (M := M) (Comp.mount σ caller opt t).2
    (swL σ' 1 (Comp.mount σ caller opt t).2) hq
    (fun x hx => by
      obtain ⟨q, p', s, c, ch, alts, key, h1, h2, _⟩ := hat x hx
      exact ⟨q, p', s, c, ch, alts, key, h1, h2⟩)
    hrg.2
    (fun x hx j h1 h2 => by
      have := hrg.1 x hx
      exact (hM.live j (by rw [rows_length]; omega)).1)
  refine ⟨hq2, evs, he, ?_⟩
  rw [hev, step_td]
  conv => lhs; rw [hshape, swL_erase]
  rw [List.flatMap_map]
  apply flatMap_congr_mem
  intro x hx
  obtain ⟨_, _, _, _, _, _, _, _, _, hu⟩ := swL_at (K := K) (V := V) σ' 1 0 es x hx
  exact tdsOf_erase x.2 (fun u hu' => reach_ran h u (hu u hu'))

end comp

end SvelteRender.Link

/-! ## On the update machine -/

namespace SvelteRender.Upd

open SvelteRender.Comp SvelteRender.Link
open SvelteReactivity (St Event)

variable {K V : Type} {M : Type} [Inhabited M] [DecidableEq M] [DecidableEq K]
variable {src : Nat → Option Nat} {caller : List (Option (CMap K V))} {opt : Option (CMap K V)}
  {t : Tmpl K V}

/-- No user effect of a mount has run yet, so destroying any branch of it runs no teardown
    (sec-createusereffect, sec-runteardown). -/
theorem mount_step_no_td (σ σ' : Nat → Option Nat) :
    (Comp.step σ' (Comp.mount σ caller opt t).2).1.filter isTdEv = [] := by
  rw [step_td]
  have hu : ∀ u ∈ usersL (Comp.mount σ caller opt t).2, u.2.2.2 = false := by
    intro u hu
    have he : eraseL (Comp.mount σ caller opt t).2 = (Comp.mount σ caller opt t).2 := by
      simp only [Comp.mount]; exact inst_erase σ t _ []
    rw [← he, eraseL_users] at hu
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    rfl
  rw [List.flatMap_eq_nil_iff]
  intro x hx
  obtain ⟨_, _, _, _, _, _, _, _, _, hsub⟩ := swL_at (K := K) (V := V) σ' 1 0 _ x hx
  rw [tdL_users, List.filterMap_eq_nil_iff]
  intro u hu'
  have := hu u (hsub u hu')
  simp [tdEv, this]

/-- **The teardowns of every flush of the update machine on the reactivity machine of Annex D.1**
    (sec-flush, sec-updatebranchslot step 4, sec-destroyeffect, if.update.switch,
    component.dynamic.switch, render.callee-change, lifecycle.ondestroy.order): in every reachable
    state of the update machine whose root effect exists, the flush is the update step of the
    instance tree `es` that the state simulates (`flush_events`): the events that `flushSync()`
    adds to the log are those of `Comp.step st.src es`. Either `es` is still the tree of `mount`
    with the keys `σ` (no user effect has run, so the flush runs no teardown), or `es` is reachable
    with the keys `σ` of its last flush (`Reach σ es`), and then the teardowns of the flush are
    exactly, in the same order, those that the machine of Annex D.1 runs when, from the state after
    the first flush of a mount with the keys `σ`, it applies DestroyEffect to the branch effects of
    the slots that the new keys `st.src` switch. -/
theorem machine_flush_teardowns_d1 {st : MS K V} (h : MReach src caller opt t st) (vals : Nat → M) (k : Nat) :
    st.root = none ∨ ∃ es, Reach caller opt t st.src (Comp.step st.src es).2 ∧
      (flushM st).log = st.log ++ (Comp.step st.src es).1 ∧
      ((∃ σ, es = (Comp.mount σ caller opt t).2 ∧ (Comp.step st.src es).1.filter isTdEv = []) ∨
        ∃ σ, Reach caller opt t σ es ∧
          ∃ d1 : St M, SvelteReactivity.flush (graphOf (rows (Comp.mount σ caller opt t).2) : SvelteReactivity.Graph M)
              (k + 2) (SvelteReactivity.init (graphOf (rows (Comp.mount σ caller opt t).2)) vals) = .ok d1 ∧
            let d1' := (swL st.src 1 (Comp.mount σ caller opt t).2).foldl (fun (a : St M) x =>
              SvelteReactivity.destroyTop (graphOf (rows (Comp.mount σ caller opt t).2) : SvelteReactivity.Graph M) x.1 a) d1
            Quiet (Comp.mount σ caller opt t).2 d1' ∧
            ∃ evs, d1'.ev = d1.ev ++ evs ∧
              evs.filterMap (tdOfEv (rows (Comp.mount σ caller opt t).2) : Event → Option (Comp.Ev K V)) =
                (Comp.step st.src es).1.filter isTdEv) := by
  rcases flush_events h with hr | ⟨es, hR', hl, hes⟩
  · exact Or.inl hr
  · right
    refine ⟨es, hR', hl, ?_⟩
    rcases hes with ⟨σ, rfl⟩ | ⟨σ, hR⟩
    · exact Or.inl ⟨σ, rfl, mount_step_no_td σ st.src⟩
    · right
      obtain ⟨d1, hf, hq, evs, he, hev⟩ := machine_step_teardowns (M := M) hR st.src vals k
      exact ⟨σ, hR, d1, hf, hq, evs, he, hev⟩

end SvelteRender.Upd
