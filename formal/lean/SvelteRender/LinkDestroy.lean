/-
  Annex D.6 (SvelteRender), the instance tree on the reactivity machine, part 6: DestroyEffect of any
  effect of the tree in any reachable state in which the live effects hold the teardown of their run
  (sec-annex-d-render-link-destroy).

  `machine_unmount` and `machine_branch` (`SvelteRender/LinkMachineMain.lean`) start from the state
  right after the first flush of a mount (`Mounted`), in which every effect of the tree exists. This
  file drops that restriction. Its theorems hold in every reachable state of the machine for the
  graph of the tree (`SvelteReactivity.Reachable`) in which every effect that exists holds the
  teardown of its run (`Settled`), which includes the states reached from the mount by any sequence
  of DestroyEffect operations on effects, branches and the root. They use two invariants of
  reachable states proved in Annex D.1: an effect that is destroyed holds no teardown
  (`destroyed_no_teardown`), and the children of a destroyed effect are destroyed
  (`destroyed_children`). So a branch destroyed before is skipped by a later DestroyEffect of an
  ancestor (step 2 of sec-destroyeffect), and its teardowns do not run again.

  * `destroyD`: DestroyEffect of the effect at `q` destroys exactly the effects of its subtree, keeps
    every other effect (its [[Destroyed]] and [[Teardown]]), and runs the teardowns of the user
    effects of the subtree that still exist, in tree order;
  * `machine_destroy`: in every such state, for the root, every effect and every branch of the tree;
    the new state is again reachable and settled;
  * `machine_destroys`, `machine_lifetime`: from the state after the first flush of a mount, any
    sequence of DestroyEffect of effects and branches of the tree followed by `unmount` runs every
    teardown of the instance tree exactly once (a permutation of `tdL (flushL _).2`), and every
    batch in tree order.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-link).
-/
import SvelteRender.LinkMachineMain
import SvelteReactivity.Theorems

namespace SvelteRender.Link

open SvelteRender.Comp
open SvelteReactivity (St Event fset fset_ne fset_same)

set_option linter.unusedSectionVars false

variable {K V : Type} {M : Type} [Inhabited M] [DecidableEq M]

/-! ## The graph satisfies the hypotheses of the invariants of Annex D.1 -/

/-- The graph of the rows is acyclic: its deriveds read nothing (sec-reactivity-effect-records). -/
theorem graphOf_acyclic (rs : List Row) : (graphOf rs : SvelteReactivity.Graph M).Acyclic := by
  intro d
  simp [graphOf, SvelteReactivity.Prog.Below]

/-- The graph of the rows runs the algorithms of the specification, and its deriveds return one
    value (`Graph.Std`, sec-setderivedvalue). -/
theorem graphOf_std (rs : List Row) : (graphOf rs : SvelteReactivity.Graph M).Std := by
  refine ⟨rfl, fun k v w _ ⟨ρ, hv⟩ ⟨ρ', hw⟩ => ?_⟩
  simp [graphOf, SvelteReactivity.Prog.eval] at hv hw
  rw [← hv, ← hw]

/-- **The invariants of Annex D.1 hold for the instance tree** (sec-reactivity-invariants): every
    reachable state of the machine for the graph of an instance tree satisfies the invariants
    `InvH` of `reachable_inv`, whose hypotheses the graph meets (`graphOf_acyclic`,
    `graphOf_std`). -/
theorem link_inv (rs : List Row) {st : St M}
    (hr : SvelteReactivity.Reachable (graphOf rs : SvelteReactivity.Graph M) st) :
    SvelteReactivity.InvH (graphOf rs : SvelteReactivity.Graph M) st :=
  SvelteReactivity.reachable_inv _ (graphOf_acyclic rs) (graphOf_std rs) hr

/-! ## Kinds -/

theorem fm_congr {α β : Type} {f g : α → Option β} : ∀ (l : List α), (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (by simp),
      fm_congr l (fun x hx => h x (by simp [hx]))]

mutual
theorem rowsE_kind (b p : Nat) : ∀ (e : Comp.Eff K V) (j : Nat) (r : Row), (rowsE b p e)[j]? = some r →
    r.kind ≠ .root
  | .user .., j, r, h => by
    cases j with
    | zero => simp [rowsE] at h; subst h; simp
    | succ j => simp [rowsE] at h
  | .slot _ _ _ _ _ br, j, r, h => by
    match j, h with
    | 0, h => simp [rowsE] at h; subst h; simp
    | 1, h => simp [rowsE] at h; subst h; simp
    | j + 2, h =>
      simp only [rowsE, List.getElem?_cons_succ] at h
      exact rowsL_kind (b + 2) (b + 1) br j r h

theorem rowsL_kind (b p : Nat) : ∀ (es : List (Comp.Eff K V)) (j : Nat) (r : Row),
    (rowsL b p es)[j]? = some r → r.kind ≠ .root
  | [], j, r, h => by simp [rowsL] at h
  | e :: es, j, r, h => by
    simp only [rowsL] at h
    by_cases hj : j < sizeE e
    · rw [List.getElem?_append_left (by rw [rowsE_length]; omega)] at h
      exact rowsE_kind b p e j r h
    · rw [List.getElem?_append_right (by rw [rowsE_length]; omega), rowsE_length] at h
      exact rowsL_kind (b + sizeE e) p es (j - sizeE e) r h
end

/-- Only effect 0 of the rows of a mount is a root effect (sec-mount, sec-createeffect). -/
theorem rows_kind (effs : List (Comp.Eff K V)) (c : Nat) (hc : 1 ≤ c) :
    (rowAt (rows effs) c).kind ≠ .root := by
  rcases Nat.lt_or_ge c (rows effs).length with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
    have h' : (rows effs)[j + 1]? = some (rows effs)[j + 1] := List.getElem?_eq_getElem h
    rw [rowAt_of h']
    have h2 : (rowsL 1 0 effs)[j]? = some (rows effs)[j + 1] := by
      have : (rows effs)[j + 1]? = (rowsL 1 0 effs)[j]? := by simp [rows]
      rw [← this]; exact h'
    exact rowsL_kind 1 0 effs j _ h2
  · simp [rowAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Row.none]

section
variable (rs : List Row)

local notation "G" => (graphOf rs : SvelteReactivity.Graph M)

/-! ## DestroyEffect of a subtree in which some effects are destroyed already -/

/-- The teardown event of the instance tree that DestroyEffect of effect `j` runs in state `st`:
    none if `j` is destroyed already (step 1 of sec-destroyeffectchildren skips it, and its
    teardown has been called, reactivity.inv.teardown-once), else that of its row (sec-runteardown,
    sec-destroyeffect step 5). -/
def liveTd (st : St M) (j : Nat) : Option (Comp.Ev K V) :=
  if st.dead j = true then none else tdOf rs j

/-- The children of a destroyed effect of the segment `[b, b + s)` that are in the segment are
    destroyed (`destroyed_children`, sec-destroyeffect, sec-destroyeffectchildren). -/
def Cl (st : St M) (b s : Nat) : Prop :=
  ∀ x c, b ≤ x → x < b + s → b ≤ c → c < b + s → c ∈ SvelteReactivity.children G x →
    st.dead x = true → st.dead c = true

/-- The teardowns of the segment `[b, b + s)`: an effect that exists holds the teardown of its run
    (step 8 of sec-runeffect), and one that is destroyed holds none (`destroyed_no_teardown`). -/
def TdOk (st : St M) (b s : Nat) : Prop :=
  ∀ j, b ≤ j → j < b + s →
    (st.dead j = false → st.td j = (G).teardown j []) ∧ (st.dead j = true → st.td j = none)

/-- What DestroyEffect of the effects of a segment `[b, b + s)` does when some of them are
    destroyed already (sec-destroyeffect, sec-destroyeffectchildren): they are all destroyed and
    hold no teardown, no other effect changes, and the teardowns that run are those of the user
    effects of the segment that existed and have one, in tree order. -/
structure GoneD (b s : Nat) (st st' : St M) : Prop where
  inside : ∀ j, b ≤ j → j < b + s → st'.dead j = true ∧ st'.td j = none
  outside : ∀ j, (j < b ∨ b + s ≤ j) → st'.dead j = st.dead j ∧ st'.td j = st.td j
  ev : ∃ evs, st'.ev = st.ev ++ evs ∧
    evs.filterMap (tdOfEv rs : Event → Option (Comp.Ev K V)) =
      (List.range' b s).filterMap (liveTd rs st : Nat → Option (Comp.Ev K V))

theorem GoneD.refl (b : Nat) (st : St M) : GoneD (K := K) (V := V) rs b 0 st st where
  inside := fun j h1 h2 => by omega
  outside := fun _ _ => ⟨rfl, rfl⟩
  ev := ⟨[], by simp, by simp⟩

/-- A segment whose effects are all destroyed already: DestroyEffect does nothing to it. -/
theorem GoneD.dead (b s : Nat) (st : St M) (h : ∀ j, b ≤ j → j < b + s → st.dead j = true ∧ st.td j = none) :
    GoneD (K := K) (V := V) rs b s st st where
  inside := h
  outside := fun _ _ => ⟨rfl, rfl⟩
  ev := ⟨[], by simp, by
    simp only [List.filterMap_nil]
    symm
    rw [List.filterMap_eq_nil_iff]
    intro j hj
    rw [List.mem_range'_1] at hj
    simp [liveTd, (h j hj.1 hj.2).1]⟩

/-- A segment whose effects all exist: `GoneD` is `Gone`. -/
theorem GoneD.of_gone {b s : Nat} {st st' : St M} (h : Gone (K := K) (V := V) rs b s st st')
    (hl : ∀ j, b ≤ j → j < b + s → st.dead j = false) : GoneD (K := K) (V := V) rs b s st st' where
  inside := h.inside
  outside := h.outside
  ev := by
    obtain ⟨evs, h1, h2⟩ := h.ev
    refine ⟨evs, h1, ?_⟩
    rw [h2]
    apply fm_congr
    intro j hj
    rw [List.mem_range'_1] at hj
    simp [liveTd, hl j hj.1 hj.2]

theorem GoneD.trans {b s₁ s₂ : Nat} {st₁ st₂ st₃ : St M} (h₁ : GoneD (K := K) (V := V) rs b s₁ st₁ st₂)
    (h₂ : GoneD (K := K) (V := V) rs (b + s₁) s₂ st₂ st₃) : GoneD (K := K) (V := V) rs b (s₁ + s₂) st₁ st₃ where
  inside := fun j h1 h2 => by
    rcases Nat.lt_or_ge j (b + s₁) with h3 | h3
    · obtain ⟨a, c⟩ := h₂.outside j (Or.inl h3)
      rw [a, c]; exact h₁.inside j h1 h3
    · exact h₂.inside j h3 (by omega)
  outside := fun j h => by
    obtain ⟨a, c⟩ := h₂.outside j (by omega)
    obtain ⟨a', c'⟩ := h₁.outside j (by omega)
    exact ⟨a.trans a', c.trans c'⟩
  ev := by
    obtain ⟨e₁, h1, h1'⟩ := h₁.ev
    obtain ⟨e₂, h2, h2'⟩ := h₂.ev
    refine ⟨e₁ ++ e₂, by rw [h2, h1, List.append_assoc], ?_⟩
    rw [List.filterMap_append, h1', h2', ← List.range'_append_1, List.filterMap_append]
    congr 1
    apply fm_congr
    intro j hj
    rw [List.mem_range'_1] at hj
    simp [liveTd, (h₁.outside j (Or.inr hj.1)).1]

theorem GoneD.after {q s : Nat} {st₁ st₂ st₃ : St M} (h₁ : GoneD (K := K) (V := V) rs (q + 1) s st₁ st₂)
    (h₂ : GoneD (K := K) (V := V) rs q 1 st₂ st₃) (hq : tdOf rs q = (none : Option (Comp.Ev K V))) :
    GoneD (K := K) (V := V) rs q (1 + s) st₁ st₃ where
  inside := fun j h1 h2 => by
    rcases Nat.lt_or_ge j (q + 1) with h3 | h3
    · exact h₂.inside j h1 h3
    · obtain ⟨a, c⟩ := h₂.outside j (Or.inr h3)
      rw [a, c]; exact h₁.inside j h3 (by omega)
  outside := fun j h => by
    obtain ⟨a, c⟩ := h₂.outside j (by omega)
    obtain ⟨a', c'⟩ := h₁.outside j (by omega)
    exact ⟨a.trans a', c.trans c'⟩
  ev := by
    obtain ⟨e₁, h1, h1'⟩ := h₁.ev
    obtain ⟨e₂, h2, h2'⟩ := h₂.ev
    refine ⟨e₁ ++ e₂, by rw [h2, h1, List.append_assoc], ?_⟩
    rw [List.filterMap_append, h1', h2', Nat.add_comm 1 s, List.range'_succ (s := q) (n := s)]
    simp [liveTd, hq]

theorem Cl.sub {st : St M} {b s b' s' : Nat} (h : Cl rs st b s) (h1 : b ≤ b') (h2 : b' + s' ≤ b + s) :
    Cl rs st b' s' :=
  fun x c a1 a2 a3 a4 hc hd => h x c (by omega) (by omega) (by omega) (by omega) hc hd

theorem TdOk.sub {st : St M} {b s b' s' : Nat} (h : TdOk rs st b s) (h1 : b ≤ b') (h2 : b' + s' ≤ b + s) :
    TdOk (M := M) rs st b' s' :=
  fun j a1 a2 => h j (by omega) (by omega)

/-- `Cl` and `TdOk` of a segment only depend on the effects of the segment. -/
theorem Cl.frame {st st' : St M} {b s : Nat} (h : Cl rs st b s)
    (he : ∀ j, b ≤ j → j < b + s → st'.dead j = st.dead j) : Cl rs st' b s :=
  fun x c a1 a2 a3 a4 hc hd => by
    rw [he c a3 a4]; exact h x c a1 a2 a3 a4 hc (by rw [← he x a1 a2]; exact hd)

theorem TdOk.frame {st st' : St M} {b s : Nat} (h : TdOk rs st b s)
    (he : ∀ j, b ≤ j → j < b + s → st'.dead j = st.dead j ∧ st'.td j = st.td j) :
    TdOk (M := M) rs st' b s :=
  fun j a1 a2 => by rw [(he j a1 a2).1, (he j a1 a2).2]; exact h j a1 a2

/-! ## Destroyed subtrees -/

mutual
/-- In a state where the children of a destroyed effect are destroyed (`Cl`), the whole subtree of
    a destroyed effect is destroyed (sec-destroyeffectchildren). -/
theorem deadE (e : Comp.Eff K V) (b p : Nat) (st : St M) (hs : Seg rs b (rowsE b p e))
    (ho : Out rs b (b + sizeE e)) (hcl : Cl rs st b (sizeE e)) (hb : st.dead b = true) :
    ∀ j, b ≤ j → j < b + sizeE e → st.dead j = true := by
  match e with
  | .user c r k ran =>
    intro j h1 h2
    have : j = b := by simp [sizeE] at h2; omega
    subst this; exact hb
  | .slot s c ch alts key br =>
    have hchb := children_block (M := M) rs b p s c ch alts key br hs ho
    have hchr := children_branch (M := M) rs b p s c ch alts key br hs ho
    have hsz : sizeE (Comp.Eff.slot s c ch alts key br) = sizeL br + 2 := rfl
    have hs' := hs
    simp only [rowsE] at hs'
    obtain ⟨_, hs1⟩ := seg_cons hs'
    obtain ⟨_, hs2⟩ := seg_cons hs1
    rw [hsz] at hcl ho
    have hb1 : st.dead (b + 1) = true :=
      hcl b (b + 1) (by omega) (by omega) (by omega) (by omega) (by rw [hchb]; simp) hb
    have hkids : ∀ x ∈ kidPos (b + 1 + 1) br, st.dead x = true := fun x hx =>
      hcl (b + 1) x (by omega) (by omega)
        (by have := kidPos_ge (K := K) (V := V) _ br x hx; omega)
        (by have := kidPos_lt (K := K) (V := V) _ br x hx; omega)
        (by rw [hchr]; exact hx) hb1
    have hd := deadL br (b + 1 + 1) (b + 1) st hs2
      (by intro c' h1 h2 q hq
          rcases ho c' (by omega) h2 q hq with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)) (by omega)
      (hcl.sub rs (by omega) (by omega)) hkids
    intro j h1 h2
    rw [hsz] at h2
    rcases Nat.lt_or_ge j (b + 2) with h3 | h3
    · rcases Nat.lt_or_ge j (b + 1) with h4 | h4
      · have : j = b := by omega
        subst this; exact hb
      · have : j = b + 1 := by omega
        subst this; exact hb1
    · exact hd j (by omega) (by omega)
  termination_by 2 * sizeE e
  decreasing_by all_goals (simp only [sizeE]; omega)

/-- `deadE` for the effects of a list of children whose first rows are destroyed. -/
theorem deadL (es : List (Comp.Eff K V)) (b p : Nat) (st : St M) (hs : Seg rs b (rowsL b p es))
    (ho : Out rs b (b + sizeL es)) (hp : p < b) (hcl : Cl rs st b (sizeL es))
    (hk : ∀ x ∈ kidPos b es, st.dead x = true) :
    ∀ j, b ≤ j → j < b + sizeL es → st.dead j = true := by
  match es with
  | [] => intro j h1 h2; simp [sizeL] at h2; omega
  | e :: es =>
    have hsz : sizeL (e :: es) = sizeE e + sizeL es := rfl
    have hs' := hs
    simp only [rowsL] at hs'
    have hse := (seg_append hs').1
    have hsl := (seg_append hs').2
    rw [rowsE_length] at hsl
    rw [hsz] at hcl ho
    have h1 := deadE e b p st hse (out_head rs hs (by rw [hsz]; exact ho) hp)
      (hcl.sub rs (by omega) (by omega)) (hk b (by simp [kidPos]))
    have h2 := deadL es (b + sizeE e) p st hsl
      (out_mono rs (by rw [← Nat.add_assoc] at ho; exact ho) (by omega)) (by omega)
      (hcl.sub rs (by omega) (by omega))
      (fun x hx => hk x (by simp [kidPos, hx]))
    intro j a1 a2
    rw [hsz] at a2
    rcases Nat.lt_or_ge j (b + sizeE e) with h3 | h3
    · exact h1 j a1 h3
    · exact h2 j h3 (by omega)
  termination_by 2 * sizeL es + 1
  decreasing_by
    all_goals (have := sizeE_pos e; simp only [sizeL]; omega)
end

/-! ## DestroyEffect of a subtree -/

theorem gone_tailD (q : Nat) (st : St M) (hd : st.dead q = false) (htd : st.td q = (G).teardown q []) :
    GoneD (K := K) (V := V) rs q 1 st (SvelteReactivity.destroyTail G q st) :=
  GoneD.of_gone rs (gone_tail rs q st htd) (fun j h1 h2 => by
    have : j = q := by omega
    subst this; exact hd)

/-- The dead part of a segment holds no teardown, so a destroyed subtree is left as it is. -/
theorem goneD_deadE (e : Comp.Eff K V) (b p : Nat) (st : St M) (hs : Seg rs b (rowsE b p e))
    (ho : Out rs b (b + sizeE e)) (hcl : Cl rs st b (sizeE e)) (htd : TdOk rs st b (sizeE e))
    (hb : st.dead b = true) : GoneD (K := K) (V := V) rs b (sizeE e) st st :=
  GoneD.dead rs b _ st (fun j h1 h2 =>
    have hd := deadE rs e b p st hs ho hcl hb j h1 h2
    ⟨hd, (htd j h1 h2).2 hd⟩)

mutual
/-- **DestroyEffect of a subtree whose root exists** (sec-destroyeffect, sec-destroyeffectchildren):
    every effect of the rows of `e` is destroyed; the children that are destroyed already are
    skipped (step 1 of sec-destroyeffectchildren), so only the teardowns of the user effects that
    still existed run, in tree order. -/
theorem destroyED (e : Comp.Eff K V) (b p : Nat) (st : St M) (hs : Seg rs b (rowsE b p e))
    (ho : Out rs b (b + sizeE e)) (hcl : Cl rs st b (sizeE e)) (htd : TdOk rs st b (sizeE e))
    (hb : st.dead b = false) :
    GoneD (K := K) (V := V) rs b (sizeE e) st (SvelteReactivity.destroy G b st) := by
  match e with
  | .user c r k ran =>
    rw [destroy_fold, children_user rs b (by simpa [sizeE] using ho)]
    exact gone_tailD rs b st hb ((htd b (Nat.le_refl _) (by simp [sizeE])).1 hb)
  | .slot s c ch alts key br =>
    have hs' := hs
    simp only [rowsE] at hs'
    obtain ⟨h0, hs1⟩ := seg_cons hs'
    obtain ⟨h1, hs2⟩ := seg_cons hs1
    have hchb := children_block (M := M) rs b p s c ch alts key br hs ho
    have hchr := children_branch (M := M) rs b p s c ch alts key br hs ho
    have hsz : sizeE (Comp.Eff.slot s c ch alts key br) = 1 + (1 + sizeL br) := by
      simp only [sizeE]; omega
    rw [hsz] at ho hcl htd ⊢
    rw [destroy_fold, hchb]
    simp only [List.foldl_cons, List.foldl_nil]
    have hk1 : (graphOf rs : SvelteReactivity.Graph M).kind (b + 1) = .branch := by
      show (rowAt rs (b + 1)).kind = _; rw [rowAt_of h1]
    have ho2 : Out rs (b + 1 + 1) (b + 1 + 1 + sizeL br) := by
      intro c' h1' h2' q hq
      rcases ho c' (by omega) h2' q hq with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have g12 : GoneD (K := K) (V := V) rs (b + 1) (1 + sizeL br) st (D rs st (b + 1)) := by
      by_cases hb1 : st.dead (b + 1) = false
      · have hD : D rs st (b + 1) = SvelteReactivity.destroy G (b + 1) st := by
          simp [D, hb1, hk1]
        rw [hD, destroy_fold, hchr]
        have g1 := destroyLD br (b + 1 + 1) (b + 1) st hs2 ho2 (by omega)
          (hcl.sub rs (by omega) (by omega)) (htd.sub rs (by omega) (by omega))
        have g2 := gone_tailD (K := K) (V := V) rs (b + 1) _
          (by rw [(g1.outside (b + 1) (Or.inl (by omega))).1]; exact hb1)
          (by rw [(g1.outside (b + 1) (Or.inl (by omega))).2]
              exact (htd (b + 1) (by omega) (by omega)).1 hb1)
        exact GoneD.after rs g1 g2 (tdOf_nonuser rs (b + 1) (by rw [rowAt_of h1]; simp))
      · have hb1' : st.dead (b + 1) = true := by simpa using hb1
        have hD : D rs st (b + 1) = st := by simp [D, hb1']
        rw [hD]
        have hkids : ∀ x ∈ kidPos (b + 1 + 1) br, st.dead x = true := fun x hx =>
          hcl (b + 1) x (by omega) (by omega)
            (by have := kidPos_ge (K := K) (V := V) _ br x hx; omega)
            (by have := kidPos_lt (K := K) (V := V) _ br x hx; omega)
            (by rw [hchr]; exact hx) hb1'
        have hd := deadL rs br (b + 1 + 1) (b + 1) st hs2 ho2 (by omega)
          (hcl.sub rs (by omega) (by omega)) hkids
        apply GoneD.dead
        intro j a1 a2
        have hj : st.dead j = true := by
          rcases Nat.lt_or_ge j (b + 1 + 1) with h3 | h3
          · have : j = b + 1 := by omega
            subst this; exact hb1'
          · exact hd j h3 (by omega)
        exact ⟨hj, (htd j (by omega) (by omega)).2 hj⟩
    have g3 := gone_tailD (K := K) (V := V) rs b _
      (by rw [(g12.outside b (Or.inl (by omega))).1]; exact hb)
      (by rw [(g12.outside b (Or.inl (by omega))).2]
          exact (htd b (Nat.le_refl _) (by omega)).1 hb)
    exact GoneD.after rs g12 g3 (tdOf_nonuser rs b (by rw [rowAt_of h0]; simp))
  termination_by 2 * sizeE e
  decreasing_by all_goals (simp only [sizeE]; omega)

/-- **DestroyEffectChildren** (step 2 of sec-destroyeffect) of a parent `p` whose children are the
    effects of `es`, some of which may be destroyed already. -/
theorem destroyLD (es : List (Comp.Eff K V)) (b p : Nat) (st : St M) (hs : Seg rs b (rowsL b p es))
    (ho : Out rs b (b + sizeL es)) (hp : p < b) (hcl : Cl rs st b (sizeL es))
    (htd : TdOk rs st b (sizeL es)) :
    GoneD (K := K) (V := V) rs b (sizeL es) st ((kidPos b es).foldl (D rs) st) := by
  match es with
  | [] => exact GoneD.refl rs b st
  | e :: es =>
    have hsz : sizeL (e :: es) = sizeE e + sizeL es := rfl
    simp only [kidPos, List.foldl_cons]
    have hs' := hs
    simp only [rowsL] at hs'
    have hse := (seg_append hs').1
    have hsl := (seg_append hs').2
    rw [rowsE_length] at hsl
    have hroot : (graphOf rs : SvelteReactivity.Graph M).kind b ≠ .root := by
      show (rowAt rs b).kind ≠ _
      cases e with
      | user =>
        simp only [rowsE] at hse; rw [rowAt_of (seg_cons hse).1]; simp
      | slot =>
        simp only [rowsE] at hse; rw [rowAt_of (seg_cons hse).1]; simp
    have hoe := out_head rs hs ho hp
    rw [hsz] at hcl htd ho
    have g1 : GoneD (K := K) (V := V) rs b (sizeE e) st (D rs st b) := by
      by_cases hb : st.dead b = false
      · have hD : D rs st b = SvelteReactivity.destroy G b st := by simp [D, hb, hroot]
        rw [hD]
        exact destroyED e b p st hse hoe (hcl.sub rs (by omega) (by omega))
          (htd.sub rs (by omega) (by omega)) hb
      · have hb' : st.dead b = true := by simpa using hb
        have hD : D rs st b = st := by simp [D, hb']
        rw [hD]
        exact goneD_deadE rs e b p st hse hoe (hcl.sub rs (by omega) (by omega))
          (htd.sub rs (by omega) (by omega)) hb'
    have hfr : ∀ j, b + sizeE e ≤ j → j < b + sizeE e + sizeL es →
        (D rs st b).dead j = st.dead j ∧ (D rs st b).td j = st.td j :=
      fun j h1 _ => g1.outside j (Or.inr h1)
    have g2 := destroyLD es (b + sizeE e) p (D rs st b) hsl
      (out_mono rs (by rw [← Nat.add_assoc] at ho; exact ho) (by omega)) (by omega)
      ((hcl.sub rs (by omega) (by omega)).frame rs (fun j a1 a2 => (hfr j a1 a2).1))
      ((htd.sub rs (by omega) (by omega)).frame rs hfr)
    rw [hsz]
    exact GoneD.trans rs g1 g2
  termination_by 2 * sizeL es + 1
  decreasing_by
    all_goals (have := sizeE_pos e; simp only [sizeL]; omega)
end

/-- The branch effect at `b + 1` of a branch slot at `b`, when it exists (sec-updatebranchslot
    step 4, sec-destroyeffect). -/
theorem destroyBrD (b p s : Nat) (c : Path) (ch : List (Option (CMap K V))) (alts : List (Tmpl K V))
    (key : Option Nat) (br : List (Comp.Eff K V)) (st : St M)
    (hs : Seg rs b (rowsE b p (.slot s c ch alts key br)))
    (ho : Out rs b (b + sizeE (.slot s c ch alts key br)))
    (hcl : Cl rs st (b + 1) (1 + sizeL br)) (htd : TdOk rs st (b + 1) (1 + sizeL br))
    (hb1 : st.dead (b + 1) = false) :
    GoneD (K := K) (V := V) rs (b + 1) (1 + sizeL br) st (SvelteReactivity.destroy G (b + 1) st) := by
  have hs' := hs
  simp only [rowsE] at hs'
  obtain ⟨_, hs1⟩ := seg_cons hs'
  obtain ⟨h1, hs2⟩ := seg_cons hs1
  have hchr := children_branch (M := M) rs b p s c ch alts key br hs ho
  have hsz : sizeE (Comp.Eff.slot s c ch alts key br) = sizeL br + 2 := rfl
  rw [hsz] at ho
  rw [destroy_fold, hchr]
  have g1 := destroyLD rs br (b + 1 + 1) (b + 1) st hs2
    (by intro c' h1' h2' q hq
        rcases ho c' (by omega) h2' q hq with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)) (by omega)
    (hcl.sub rs (by omega) (by omega)) (htd.sub rs (by omega) (by omega))
  have g2 := gone_tailD (K := K) (V := V) rs (b + 1) _
    (by rw [(g1.outside (b + 1) (Or.inl (by omega))).1]; exact hb1)
    (by rw [(g1.outside (b + 1) (Or.inl (by omega))).2]
        exact (htd (b + 1) (by omega) (by omega)).1 hb1)
  exact GoneD.after rs g1 g2 (tdOf_nonuser rs (b + 1) (by rw [rowAt_of h1]; simp))

end

/-! ## On reachable states of the graph of a mount -/

section mount
variable (effs : List (Comp.Eff K V))

local notation "R" => rows effs
local notation "G" => (graphOf (rows effs) : SvelteReactivity.Graph M)

/-- Every effect of the tree that exists holds the teardown of its run (step 8 of
    sec-runeffect): true after the first flush of a mount (`Mounted`) and kept by DestroyEffect. -/
def Settled (st : St M) : Prop :=
  ∀ j, j < (rows effs).length → st.dead j = false → st.td j = (G).teardown j []

/-- The positions of the machine that DestroyEffect is applied to, with the size of their subtree:
    the root effect (`unmount`, sec-unmount), every effect of the tree (block effects and user
    effects), and the branch effect of every branch slot (step 4 of sec-updatebranchslot). -/
inductive Node : Nat → Nat → Prop
  | root : Node 0 (rows effs).length
  | eff {q p' : Nat} {x : Comp.Eff K V} : At 1 0 effs q p' x → Node q (sizeE x)
  | branch {q p' s : Nat} {c : Path} {ch : List (Option (CMap K V))} {alts : List (Tmpl K V)}
      {key : Option Nat} {br : List (Comp.Eff K V)} :
      At 1 0 effs q p' (.slot s c ch alts key br) → Node (q + 1) (1 + sizeL br)

theorem cl_reach {st : St M} (hr : SvelteReactivity.Reachable G st) (b s : Nat) :
    Cl (M := M) (rows effs) st b s :=
  fun x c _ _ _ _ hc hd =>
    SvelteReactivity.destroyed_children hr x c hc
      (by have := (SvelteReactivity.mem_children G).mp hc
          exact rows_kind effs c (by omega)) hd

theorem tdok_reach {st : St M} (hr : SvelteReactivity.Reachable G st) (hS : Settled (M := M) effs st)
    (b s : Nat) (hl : b + s ≤ (rows effs).length) : TdOk (M := M) (rows effs) st b s :=
  fun j _ h2 => ⟨hS j (by omega), SvelteReactivity.destroyed_no_teardown hr j⟩

theorem node_le {q s : Nat} (hn : Node effs q s) : q + s ≤ (rows effs).length := by
  cases hn with
  | root => omega
  | @eff q p' x hat =>
    obtain ⟨hs, _, _⟩ := at_seg (rows effs) hat (seg_rows effs) (out_rows effs) (by omega)
    have := seg_lt hs (sizeE x - 1) (by rw [rowsE_length]; have := sizeE_pos x; omega)
    have := sizeE_pos x; omega
  | @branch q p' s c ch alts key br hat =>
    obtain ⟨hs, _, _⟩ := at_seg (rows effs) hat (seg_rows effs) (out_rows effs) (by omega)
    have hsz : sizeE (Comp.Eff.slot s c ch alts key br) = sizeL br + 2 := rfl
    have := seg_lt hs (sizeE (Comp.Eff.slot s c ch alts key br) - 1) (by rw [rowsE_length]; simp [sizeE])
    rw [hsz] at this; omega

/-- **DestroyEffect of any node of the tree** (sec-destroyeffect, sec-destroyeffectchildren,
    sec-unmount, sec-updatebranchslot step 4): in every reachable state in which the effects that
    exist hold the teardown of their run, DestroyEffect from outside a flush of the root, of any
    effect or of any branch effect of the tree destroys exactly its subtree, keeps the other
    effects, and runs the teardowns of the user effects of the subtree that still existed, in tree
    order (`liveTd`). -/
theorem destroyD {st : St M} (hr : SvelteReactivity.Reachable G st) (hS : Settled (M := M) effs st)
    {q s : Nat} (hn : Node effs q s) :
    GoneD (K := K) (V := V) (rows effs) q s st (SvelteReactivity.destroyTop G q st) := by
  have hle := node_le effs hn
  have hcl := cl_reach effs hr q s
  have htd := tdok_reach effs hr hS q s hle
  by_cases hq : st.dead q = true
  · have hD : SvelteReactivity.destroyTop G q st = st := by simp [SvelteReactivity.destroyTop, hq]
    rw [hD]
    cases hn with
    | root =>
      apply GoneD.dead
      intro j h1 h2
      have hk : ∀ x ∈ kidPos 1 effs, st.dead x = true := fun x hx =>
        hcl 0 x (by omega) (by omega) (by omega)
          (by have := kidPos_lt (K := K) (V := V) 1 effs x hx; rw [rows_length]; omega)
          (by rw [children_root]; exact hx) hq
      have hd := deadL (rows effs) effs 1 0 st (seg_rows effs) (out_rows effs) (by omega)
        (hcl.sub _ (by omega) (by rw [rows_length]; omega)) hk
      have hj : st.dead j = true := by
        rcases Nat.lt_or_ge j 1 with h3 | h3
        · have : j = 0 := by omega
          subst this; exact hq
        · exact hd j h3 (by rw [rows_length] at h2; omega)
      exact ⟨hj, (htd j h1 h2).2 hj⟩
    | @eff q p' x hat =>
      obtain ⟨hs, ho, _⟩ := at_seg (rows effs) hat (seg_rows effs) (out_rows effs) (by omega)
      exact goneD_deadE (rows effs) x q p' st hs ho hcl htd hq
    | @branch q p' s c ch alts key br hat =>
      obtain ⟨hs, ho, _⟩ := at_seg (rows effs) hat (seg_rows effs) (out_rows effs) (by omega)
      have hsz : sizeE (Comp.Eff.slot s c ch alts key br) = sizeL br + 2 := rfl
      have hs' := hs
      simp only [rowsE] at hs'
      obtain ⟨_, hs1⟩ := seg_cons hs'
      obtain ⟨_, hs2⟩ := seg_cons hs1
      have hchr := children_branch (M := M) (rows effs) q p' s c ch alts key br hs ho
      rw [hsz] at ho
      have hkids : ∀ x ∈ kidPos (q + 1 + 1) br, st.dead x = true := fun x hx =>
        hcl (q + 1) x (by omega) (by omega)
          (by have := kidPos_ge (K := K) (V := V) _ br x hx; omega)
          (by have := kidPos_lt (K := K) (V := V) _ br x hx; omega)
          (by rw [hchr]; exact hx) hq
      have hd := deadL (rows effs) br (q + 1 + 1) (q + 1) st hs2
        (by intro c' h1' h2' q' hq'
            rcases ho c' (by omega) h2' q' hq' with h | h
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)) (by omega)
        (hcl.sub _ (by omega) (by omega)) hkids
      apply GoneD.dead
      intro j a1 a2
      have hj : st.dead j = true := by
        rcases Nat.lt_or_ge j (q + 1 + 1) with h3 | h3
        · have : j = q + 1 := by omega
          subst this; exact hq
        · exact hd j h3 (by omega)
      exact ⟨hj, (htd j a1 a2).2 hj⟩
  · have hq' : st.dead q = false := by simpa using hq
    have hD : SvelteReactivity.destroyTop G q st = SvelteReactivity.destroy G q st := by
      simp [SvelteReactivity.destroyTop, hq']
    rw [hD]
    cases hn with
    | root =>
      rw [destroy_fold, children_root]
      have g1 := destroyLD (rows effs) effs 1 0 st (seg_rows effs) (out_rows effs) (by omega)
        (hcl.sub _ (by omega) (by rw [rows_length]; omega))
        (htd.sub _ (by omega) (by rw [rows_length]; omega))
      have g2 := gone_tailD (K := K) (V := V) (rows effs) 0 _
        (by rw [(g1.outside 0 (Or.inl (by omega))).1]; exact hq')
        (by rw [(g1.outside 0 (Or.inl (by omega))).2]
            exact (htd 0 (by omega) (by rw [rows_length]; omega)).1 hq')
      have g := GoneD.after (rows effs) g1 g2
        (tdOf_nonuser (rows effs) 0 (by rw [rowAt_rows_zero]; simp))
      have hl : 1 + sizeL effs = (rows effs).length := by rw [rows_length]; omega
      rw [hl] at g
      exact g
    | @eff q p' x hat =>
      obtain ⟨hs, ho, _⟩ := at_seg (rows effs) hat (seg_rows effs) (out_rows effs) (by omega)
      exact destroyED (rows effs) x q p' st hs ho hcl htd hq'
    | @branch q p' s c ch alts key br hat =>
      obtain ⟨hs, ho, _⟩ := at_seg (rows effs) hat (seg_rows effs) (out_rows effs) (by omega)
      exact destroyBrD (rows effs) q p' s c ch alts key br st hs ho hcl htd hq'

/-- **DestroyEffect keeps the state reachable and settled** (sec-destroyeffect). -/
theorem machine_destroy {st : St M} (hr : SvelteReactivity.Reachable G st)
    (hS : Settled (M := M) effs st) {q s : Nat} (hn : Node effs q s) :
    SvelteReactivity.Reachable G (SvelteReactivity.destroyTop G q st) ∧
    Settled (M := M) effs (SvelteReactivity.destroyTop G q st) ∧
    GoneD (K := K) (V := V) (rows effs) q s st (SvelteReactivity.destroyTop G q st) := by
  have g := destroyD effs hr hS hn
  refine ⟨.destroy q hr, fun j hj hd => ?_, g⟩
  rcases Nat.lt_or_ge j q with h | h
  · rw [(g.outside j (Or.inl h)).2]; exact hS j hj (by rw [← (g.outside j (Or.inl h)).1]; exact hd)
  · rcases Nat.lt_or_ge j (q + s) with h' | h'
    · rw [(g.inside j h h').1] at hd; cases hd
    · rw [(g.outside j (Or.inr h')).2]
      exact hS j hj (by rw [← (g.outside j (Or.inr h')).1]; exact hd)

/-- The teardowns that are still to run: those of the user effects of the tree that exist
    (sec-runteardown, reactivity.inv.teardown-once). -/
def pend (st : St M) : List (Comp.Ev K V) :=
  (List.range (rows effs).length).filterMap (liveTd (rows effs) st)

theorem pend_perm {q s : Nat} {st st' : St M} (g : GoneD (K := K) (V := V) (rows effs) q s st st')
    (hle : q + s ≤ (rows effs).length) :
    ((List.range' q s).filterMap (liveTd (rows effs) st : Nat → Option (Comp.Ev K V)) ++
      pend (K := K) (V := V) effs st').Perm (pend (K := K) (V := V) effs st) := by
  have hsplit : List.range (rows effs).length =
      List.range' 0 q ++ (List.range' q s ++ List.range' (q + s) ((rows effs).length - (q + s))) := by
    rw [List.range'_append_1]
    have h0 := List.range'_append_1 (s := 0) (m := q) (n := s + ((rows effs).length - (q + s)))
    simp only [Nat.zero_add] at h0
    rw [h0, List.range_eq_range']
    congr 1
    omega
  unfold pend
  rw [hsplit]
  simp only [List.filterMap_append]
  have hA : (List.range' 0 q).filterMap (liveTd (rows effs) st' : Nat → Option (Comp.Ev K V)) =
      (List.range' 0 q).filterMap (liveTd (rows effs) st) := by
    apply fm_congr
    intro j hj; rw [List.mem_range'_1] at hj
    simp [liveTd, (g.outside j (Or.inl (by omega))).1]
  have hB : (List.range' q s).filterMap (liveTd (rows effs) st' : Nat → Option (Comp.Ev K V)) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro j hj; rw [List.mem_range'_1] at hj
    simp [liveTd, (g.inside j hj.1 hj.2).1]
  have hC : (List.range' (q + s) ((rows effs).length - (q + s))).filterMap
        (liveTd (rows effs) st' : Nat → Option (Comp.Ev K V)) =
      (List.range' (q + s) ((rows effs).length - (q + s))).filterMap (liveTd (rows effs) st) := by
    apply fm_congr
    intro j hj; rw [List.mem_range'_1] at hj
    simp [liveTd, (g.outside j (Or.inr hj.1)).1]
  rw [hA, hB, hC, List.nil_append, ← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

/-- **Any sequence of DestroyEffect operations** (sec-destroyeffect, lifecycle.ondestroy,
    reactivity.inv.teardown-once): from every reachable settled state, DestroyEffect from outside a
    flush of a sequence of nodes of the tree leaves a reachable settled state, and the teardowns
    that run, followed by those still to run, are a permutation of those that were to run: no
    teardown runs twice, and none is lost. -/
theorem machine_destroys : ∀ (ns : List (Nat × Nat)) {st : St M},
    SvelteReactivity.Reachable G st → Settled (M := M) effs st → (∀ x ∈ ns, Node effs x.1 x.2) →
    let st' := ns.foldl (fun a x => SvelteReactivity.destroyTop G x.1 a) st
    SvelteReactivity.Reachable G st' ∧ Settled (M := M) effs st' ∧
    ∃ evs, st'.ev = st.ev ++ evs ∧
      (evs.filterMap (tdOfEv (rows effs) : Event → Option (Comp.Ev K V)) ++
        pend (K := K) (V := V) effs st').Perm (pend (K := K) (V := V) effs st)
  | [], st, hr, hS, _ => ⟨hr, hS, [], by simp, by simp⟩
  | (q, s) :: ns, st, hr, hS, hn => by
    have hn0 : Node effs q s := hn (q, s) (by simp)
    obtain ⟨hr1, hS1, g⟩ := machine_destroy effs hr hS hn0
    obtain ⟨hr2, hS2, evs, he, hp⟩ :=
      machine_destroys ns hr1 hS1 (fun x hx => hn x (by simp [hx]))
    obtain ⟨e₁, h1, h1'⟩ := g.ev
    refine ⟨hr2, hS2, e₁ ++ evs, ?_, ?_⟩
    · simp only [List.foldl_cons]; rw [he, h1, List.append_assoc]
    · simp only [List.foldl_cons]
      rw [List.filterMap_append, h1', List.append_assoc]
      exact ((hp.append_left _).trans (pend_perm effs g (node_le effs hn0)))

end mount

/-! ## From the mount to `unmount` -/

section comp
variable [DecidableEq K] {caller : List (Option (CMap K V))} {opt : Option (CMap K V)} {t : Tmpl K V}

theorem pend_mounted (effs : List (Comp.Eff K V)) (st : St M) (hM : Mounted effs st) :
    pend (K := K) (V := V) effs st = tdsOf effs := by
  unfold pend
  have : (List.range (rows effs).length).filterMap (liveTd (rows effs) st : Nat → Option (Comp.Ev K V)) =
      (List.range (rows effs).length).filterMap (fun j => (tdRow (rowAt (rows effs) j) : Option (Comp.Ev K V))) := by
    apply fm_congr
    intro j hj; rw [List.mem_range] at hj
    simp [liveTd, (hM.live j hj).1, tdOf_eq]
  rw [this, range_filterMap]
  simp only [rows, List.filterMap_cons, tdRow, reduceCtorEq, false_and, ite_false]
  exact tdRow_rowsL 1 0 effs

theorem pend_dead (effs : List (Comp.Eff K V)) (st : St M)
    (hd : ∀ j, j < (rows effs).length → st.dead j = true) : pend (K := K) (V := V) effs st = [] := by
  unfold pend
  rw [List.filterMap_eq_nil_iff]
  intro j hj; rw [List.mem_range] at hj
  simp [liveTd, hd j hj]

/-- **The lifetime of the instance tree on the machine** (sec-mount, sec-flush, sec-destroyeffect,
    sec-updatebranchslot step 4, sec-unmount; lifecycle.ondestroy, lifecycle.onmount.cleanup,
    reactivity.inv.teardown-once): after `mount` and `flushSync()` on the machine, any sequence of
    DestroyEffect of effects and branches of the tree followed by `unmount` (DestroyEffect of the
    root effect) leaves a reachable state in which no effect of the tree exists, and the teardowns
    that run are a permutation of those of the instance tree (`tdL (flushL _).2`): each runs exactly
    once, whatever was destroyed before. -/
theorem machine_lifetime (σ : Nat → Option Nat) (vals : Nat → M) (k : Nat) (ns : List (Nat × Nat))
    (hn : ∀ x ∈ ns, Node (mount σ caller opt t).2 x.1 x.2) :
    ∃ st, SvelteReactivity.flush (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M)
        (k + 2) (SvelteReactivity.init (graphOf (rows (mount σ caller opt t).2)) vals) = .ok st ∧
      let st' := (ns ++ [(0, (rows (mount σ caller opt t).2).length)]).foldl
        (fun (a : St M) (x : Nat × Nat) => SvelteReactivity.destroyTop
          (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) x.1 a) st
      SvelteReactivity.Reachable (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) st' ∧
      (∀ j, j < (rows (mount σ caller opt t).2).length → st'.dead j = true) ∧
      ∃ evs, st'.ev = st.ev ++ evs ∧
        (evs.filterMap (tdOfEv (rows (mount σ caller opt t).2) : Event → Option (Comp.Ev K V))).Perm
          (tdL (flushL (mount σ caller opt t).2).2) := by
  obtain ⟨st, hf, hr, hM, _⟩ := machine_mount (M := M) (caller := caller) (opt := opt) (t := t) σ vals k
  refine ⟨st, hf, ?_⟩
  intro st'
  have hS : Settled (M := M) (mount σ caller opt t).2 st := fun j hj _ => hM.td j hj
  have hall : ∀ x ∈ ns ++ [(0, (rows (mount σ caller opt t).2).length)],
      Node (mount σ caller opt t).2 x.1 x.2 := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hn x hx
    · exact .root
  obtain ⟨hr', _, evs, he, hp⟩ := machine_destroys (K := K) (V := V) (M := M)
    (mount σ caller opt t).2 _ hr hS hall
  -- the last operation is DestroyEffect of the root: every effect is destroyed after it
  have hdead : ∀ j, j < (rows (mount σ caller opt t).2).length → st'.dead j = true := by
    intro j hj
    have hst' : st' = SvelteReactivity.destroyTop
        (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) 0
        (ns.foldl (fun (a : St M) (x : Nat × Nat) => SvelteReactivity.destroyTop
          (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) x.1 a) st) := by
      simp [st', List.foldl_append]
    obtain ⟨hr1, hS1, _⟩ := machine_destroys (K := K) (V := V) (M := M)
      (mount σ caller opt t).2 ns hr hS hn
    have g := destroyD (K := K) (V := V) (mount σ caller opt t).2 hr1 hS1 .root
    rw [hst']
    exact (g.inside j (Nat.zero_le _) (by omega)).1
  refine ⟨hr', hdead, evs, he, ?_⟩
  rw [pend_dead _ st' hdead, List.append_nil, pend_mounted _ st hM, tdsOf_flushL] at hp
  exact hp

end comp

end SvelteRender.Link
