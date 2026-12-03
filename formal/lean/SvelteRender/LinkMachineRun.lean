/-
  Annex D.6 (SvelteRender), the instance tree on the reactivity machine, part 2: the runs of the
  machine of Annex D.1 on the graph `graphOf (rows effs)` of `SvelteRender/LinkMachine.lean`.

  * `runBody_spec`: RunEffect of an effect whose function and teardown read and write nothing
    (sec-runeffect, sec-updatereaction);
  * `createE`, `createL`: CreateEffect of the effects of a subtree by a run of their parent
    (sec-createeffect: a user effect is scheduled, another effect runs at once and creates its
    children), described by `Made`;
  * `destroyE`, `destroyL`: DestroyEffect of a subtree (sec-destroyeffect,
    sec-destroyeffectchildren), described by `Gone`.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-link).
-/
import SvelteRender.LinkMachine

namespace SvelteRender.Link

open SvelteRender.Comp
open SvelteReactivity (St Event fset fset_ne fset_same)

set_option linter.unusedSectionVars false

variable {K V : Type} {M : Type} [Inhabited M] [DecidableEq M]

section
variable (rs : List Row)

local notation "G" => (graphOf rs : SvelteReactivity.Graph M)

/-! ## One run -/

theorem foldl_skip_dead {L : List Nat} {st : St M} (f : St M → Nat → St M)
    (h : ∀ c ∈ L, st.dead c = true) :
    L.foldl (fun a c => if a.dead c = false ∧ True then f a c else a) st = st := by
  induction L with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hc : st.dead c = true := h c (by simp)
    simp only [hc, Bool.true_eq_false, false_and, ite_false]
    exact ih (fun c' h' => h c' (by simp [h']))

theorem destroyKids_dead (P : Nat → Bool) (e : Nat) (st : St M)
    (h : ∀ c ∈ SvelteReactivity.children G e, st.dead c = true) :
    SvelteReactivity.destroyKids G P e st = st := by
  unfold SvelteReactivity.destroyKids
  generalize SvelteReactivity.children G e = L at h
  induction L generalizing st with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hc : st.dead c = true := h c (by simp)
    simp only [hc, Bool.true_eq_false, false_and, ite_false]
    exact ih st (fun c' h' => h c' (by simp [h']))

theorem runTeardown_none (d : Bool) (e : Nat) (st : St M) (h : st.td e = none) :
    SvelteReactivity.runTeardown G d e st = st := by
  simp [SvelteReactivity.runTeardown, h]

theorem commitVers_nil (st : St M) : SvelteReactivity.commitVers G [] st = [] := by
  unfold SvelteReactivity.commitVers; split <;> rfl

/-- **RunEffect of a silent effect** (sec-runeffect steps 3 to 8, sec-updatereaction): when no
    exception propagates, no effect has a dependency, the effect holds no teardown and its children
    do not exist, the run makes the effect clean (step 5) with [[HasRun]] (step 7.a), records no
    dependency, stores the teardown that the graph gives (step 8) and logs the run; it changes no
    other effect. -/
theorem runBody_spec (e : Nat) (st : St M) (hexc : st.exc = false) (hdeps : ∀ j, st.effDeps j = [])
    (htd : st.td e = none) (hk : ∀ c ∈ SvelteReactivity.children G e, st.dead c = true) :
    let st' := SvelteReactivity.runBody G e st
    st'.exc = false ∧ (∀ j, st'.effDeps j = []) ∧ st'.dead = st.dead ∧ st'.inert = st.inert ∧
    st'.effStatus = fset st.effStatus e .clean ∧
    st'.td = fset st.td e ((G).teardown e []) ∧
    st'.ev = st.ev ++ [.run e ((G).teardown e []).isSome] ∧
    st'.again = st.again ∧ st'.mid = st.mid := by
  intro st'
  have h1 : SvelteReactivity.destroyKids G (SvelteReactivity.destroyable G e) e st = st :=
    destroyKids_dead rs _ e st hk
  have h2 : SvelteReactivity.runTeardown G false e st = st := runTeardown_none rs false e st htd
  have hd0 : st.effDeps e = [] := hdeps e
  simp only [st', SvelteReactivity.runBody]
  rw [h1, h2]
  have hE : let r := SvelteReactivity.runEff G e st
      r.exc = false ∧ r.effDeps = fset st.effDeps e [] ∧ r.dead = st.dead ∧ r.inert = st.inert ∧
      r.effStatus = fset st.effStatus e .clean ∧ r.td = st.td ∧ r.ev = st.ev ∧ r.again = st.again ∧
      r.mid = st.mid := by
    have hx : (graphOf rs : SvelteReactivity.Graph M).eff e = .done := rfl
    simp only [SvelteReactivity.runEff, hx, SvelteReactivity.execEff, SvelteReactivity.runStart]
    simp only [hexc, Bool.false_eq_true, ite_false, SvelteReactivity.recheck,
      SvelteReactivity.selfInvalIf, SvelteReactivity.commitEff, commitVers_nil, SvelteReactivity.staleDeps, List.isEmpty_nil,
      fset_same, List.any_nil, Bool.true_eq_false, and_false, ite_false, and_true]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hE
  simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, fset_same, Bool.false_eq_true, ite_false, and_true,
    true_and]
  intro j
  by_cases hj : j = e
  · subst hj; simp
  · rw [fset_ne _ _ hj]; exact hdeps j

/-! ## Creating a subtree -/

/-- What the creation of the effects of a segment `[b, b + s)` of the rows does
    (sec-createeffect, sec-runeffect): every effect of the segment exists, is not inert, holds no
    teardown, and is dirty if it is a user effect (scheduled, step 4.b of sec-createeffect) and
    clean otherwise (it ran at once, step 5); no other effect changes; no exception propagates;
    and no user effect has run. -/
structure Made (b s : Nat) (st st' : St M) : Prop where
  exc : st'.exc = false
  deps : ∀ j, st'.effDeps j = []
  again : st'.again = st.again
  mid : st'.mid = st.mid
  inside : ∀ j, b ≤ j → j < b + s → st'.dead j = false ∧ st'.inert j = false ∧ st'.td j = none ∧
    st'.effStatus j = (if (rowAt rs j).kind = .user then .dirty else .clean)
  outside : ∀ j, (j < b ∨ b + s ≤ j) → st'.dead j = st.dead j ∧ st'.inert j = st.inert j ∧
    st'.td j = st.td j ∧ st'.effStatus j = st.effStatus j
  ev : ∃ evs, st'.ev = st.ev ++ evs ∧ ∀ j t, Event.run j t ∈ evs → (rowAt rs j).kind ≠ .user

theorem Made.refl (b : Nat) (st : St M) (hexc : st.exc = false) (hdeps : ∀ j, st.effDeps j = []) :
    Made rs b 0 st st where
  exc := hexc
  deps := hdeps
  again := rfl
  mid := rfl
  inside := fun j h1 h2 => by omega
  outside := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  ev := ⟨[], by simp, by simp⟩

theorem Made.trans {b s₁ s₂ : Nat} {st₁ st₂ st₃ : St M} (h₁ : Made rs b s₁ st₁ st₂)
    (h₂ : Made rs (b + s₁) s₂ st₂ st₃) : Made rs b (s₁ + s₂) st₁ st₃ where
  exc := h₂.exc
  deps := h₂.deps
  again := h₂.again.trans h₁.again
  mid := h₂.mid.trans h₁.mid
  inside := fun j h1 h2 => by
    rcases Nat.lt_or_ge j (b + s₁) with h3 | h3
    · obtain ⟨a, b', c, d⟩ := h₂.outside j (Or.inl h3)
      rw [a, b', c, d]; exact h₁.inside j h1 h3
    · exact h₂.inside j h3 (by omega)
  outside := fun j h => by
    obtain ⟨a, b', c, d⟩ := h₂.outside j (by omega)
    obtain ⟨a', b'', c', d'⟩ := h₁.outside j (by omega)
    exact ⟨a.trans a', b'.trans b'', c.trans c', d.trans d'⟩
  ev := by
    obtain ⟨e₁, h1, h1'⟩ := h₁.ev
    obtain ⟨e₂, h2, h2'⟩ := h₂.ev
    refine ⟨e₁ ++ e₂, by rw [h2, h1, List.append_assoc], fun j t ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · exact h1' j t ht
    · exact h2' j t ht

/-- The step of the fold of RunEffect over the children of `q` (sec-createeffect). -/
def F (q : Nat) (a : St M) (c : Nat) : St M :=
  if a.exc = false ∧ a.dead q = false then
    SvelteReactivity.createStep G (SvelteReactivity.runEffect G c) c a
  else a

theorem runEffect_fold (q : Nat) (st : St M) (hd : st.dead q = false)
    (hx : (SvelteReactivity.runBody G q st).exc = false) :
    SvelteReactivity.runEffect G q st =
      (SvelteReactivity.children G q).foldl (F rs q) (SvelteReactivity.runBody G q st) := by
  rw [SvelteReactivity.runEffect_eq]
  simp only [hd, Bool.false_eq_true, ite_false, hx]
  rfl

/-- RunEffect of an effect that is not a user effect, exists and holds no teardown, whose children
    are `kids` inside `(q, q + 1 + s)`, where no effect exists yet (sec-runeffect, sec-createeffect). -/
theorem made_run (q s : Nat) (kids : List Nat) (st : St M) (hkind : (rowAt rs q).kind ≠ .user)
    (htdrow : (rowAt rs q).td = false) (hch : SvelteReactivity.children G q = kids)
    (halive : st.dead q = false) (hinert : st.inert q = false) (htd : st.td q = none)
    (hdead : ∀ j, q < j → j < q + 1 + s → st.dead j = true)
    (hkids : ∀ c ∈ kids, q < c ∧ c < q + 1 + s)
    (hexc : st.exc = false) (hdeps : ∀ j, st.effDeps j = [])
    (hfold : ∀ st' : St M, st'.exc = false → (∀ j, st'.effDeps j = []) → st'.dead q = false →
      (∀ j, q < j → j < q + 1 + s → st'.dead j = true) → Made rs (q + 1) s st' (kids.foldl (F rs q) st')) :
    Made rs q (1 + s) st (SvelteReactivity.runEffect G q st) := by
  have hk : ∀ c ∈ SvelteReactivity.children G q, st.dead c = true := by
    rw [hch]; intro c hc; have := hkids c hc; exact hdead c this.1 this.2
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := runBody_spec rs q st hexc hdeps htd hk
  rw [runEffect_fold rs q st halive b1, hch]
  have hm := hfold _ b1 b2 (by rw [b3]; exact halive) (by intro j h1 h2; rw [b3]; exact hdead j h1 h2)
  have htdq : (graphOf rs : SvelteReactivity.Graph M).teardown q [] = none := by
    simp [graphOf, htdrow]
  refine ⟨hm.exc, hm.deps, hm.again.trans b8, hm.mid.trans b9, ?_, ?_, ?_⟩
  · intro j h1 h2
    rcases Nat.lt_or_ge q j with h3 | h3
    · exact hm.inside j (by omega) (by omega)
    · have hj : j = q := by omega
      subst hj
      obtain ⟨a, b', c, d⟩ := hm.outside j (Or.inl (by omega))
      rw [a, b', c, d, b3, b4, b5, b6, fset_same, fset_same, htdq]
      simp [halive, hinert, hkind]
  · intro j h
    obtain ⟨a, b', c, d⟩ := hm.outside j (by omega)
    have hne : j ≠ q := by omega
    rw [a, b', c, d, b3, b4, b5, b6, fset_ne _ _ hne, fset_ne _ _ hne]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨evs, he, hn⟩ := hm.ev
    refine ⟨.run q (((graphOf rs : SvelteReactivity.Graph M).teardown q []).isSome) :: evs, ?_, ?_⟩
    · rw [he, b7]; simp
    · intro j t ht
      simp only [List.mem_cons] at ht
      rcases ht with ht | ht
      · cases ht; exact hkind
      · exact hn j t ht

theorem fresh_dead (c : Nat) (st : St M) : (SvelteReactivity.fresh c st).dead = fset st.dead c false := rfl

/-- CreateEffect of an effect that is not a user effect (step 5 of sec-createeffect): it is
    created and runs at once. -/
theorem made_node (q s : Nat) (kids : List Nat) (st : St M) (hkind : (rowAt rs q).kind ≠ .user)
    (htdrow : (rowAt rs q).td = false) (hch : SvelteReactivity.children G q = kids)
    (hdead : ∀ j, q ≤ j → j < q + 1 + s → st.dead j = true)
    (hkids : ∀ c ∈ kids, q < c ∧ c < q + 1 + s)
    (hexc : st.exc = false) (hdeps : ∀ j, st.effDeps j = [])
    (hfold : ∀ st' : St M, st'.exc = false → (∀ j, st'.effDeps j = []) → st'.dead q = false →
      (∀ j, q < j → j < q + 1 + s → st'.dead j = true) → Made rs (q + 1) s st' (kids.foldl (F rs q) st')) :
    Made rs q (1 + s) st (SvelteReactivity.createStep G (SvelteReactivity.runEffect G q) q st) := by
  have hq : st.dead q = true := hdead q (Nat.le_refl _) (by omega)
  have hku : (graphOf rs : SvelteReactivity.Graph M).kind q ≠ .user := hkind
  simp only [SvelteReactivity.createStep, hq, ite_true, hku, ite_false]
  have hdeps' : ∀ j, (SvelteReactivity.fresh q st).effDeps j = [] := by
    intro j; by_cases hj : j = q
    · subst hj; simp [SvelteReactivity.fresh]
    · simp [SvelteReactivity.fresh, fset_ne _ _ hj, hdeps j]
  have hm := made_run rs q s kids (SvelteReactivity.fresh q st) hkind htdrow hch
    (by simp [SvelteReactivity.fresh]) (by simp [SvelteReactivity.fresh])
    (by simp [SvelteReactivity.fresh])
    (by intro j h1 h2; have hne : j ≠ q := by omega
        simp only [fresh_dead, fset_ne _ _ hne]; exact hdead j (by omega) h2)
    hkids hexc hdeps' hfold
  refine ⟨hm.exc, hm.deps, hm.again, hm.mid, hm.inside, ?_, ?_⟩
  · intro j h
    obtain ⟨a, b', c, d⟩ := hm.outside j h
    have hne : j ≠ q := by omega
    rw [a, b', c, d]
    simp [SvelteReactivity.fresh, fset_ne _ _ hne]
  · obtain ⟨evs, he, hn⟩ := hm.ev
    refine ⟨.create q :: evs, ?_, ?_⟩
    · rw [he]; simp [SvelteReactivity.fresh]
    · intro j t ht
      simp only [List.mem_cons] at ht
      rcases ht with ht | ht
      · cases ht
      · exact hn j t ht

/-- CreateEffect of a user effect (step 4.b of sec-createeffect): it is created and scheduled. -/
theorem made_user (q : Nat) (st : St M) (hkind : (rowAt rs q).kind = .user) (hdead : st.dead q = true)
    (hexc : st.exc = false) (hdeps : ∀ j, st.effDeps j = []) :
    Made rs q 1 st (SvelteReactivity.createStep G (SvelteReactivity.runEffect G q) q st) := by
  have hku : (graphOf rs : SvelteReactivity.Graph M).kind q = .user := hkind
  simp only [SvelteReactivity.createStep, hdead, ite_true, hku]
  refine ⟨hexc, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro j; by_cases hj : j = q
    · subst hj; simp [SvelteReactivity.fresh]
    · simp [SvelteReactivity.fresh, fset_ne _ _ hj, hdeps j]
  · intro j h1 h2
    have hj : j = q := by omega
    subst hj
    simp [SvelteReactivity.fresh, hkind]
  · intro j h
    have hne : j ≠ q := by omega
    simp [SvelteReactivity.fresh, fset_ne _ _ hne]
  · refine ⟨[.create q], by simp [SvelteReactivity.fresh], ?_⟩
    intro j t ht; simp at ht

theorem out_mono {lo lo' hi : Nat} (h : Out rs lo hi) (hl : lo ≤ lo') : Out rs lo' hi := by
  intro c h1 h2 q hq
  rcases h c h1 h2 q hq with h3 | h3
  · exact Or.inl (by omega)
  · exact Or.inr h3

/-- The first effect of a list of children may only have children inside its own rows. -/
theorem out_head {b p : Nat} {e : Comp.Eff K V} {es : List (Comp.Eff K V)}
    (hs : Seg rs b (rowsL b p (e :: es))) (ho : Out rs b (b + sizeL (e :: es))) (hp : p < b) :
    Out rs b (b + sizeE e) := by
  intro c h1 h2 q hq
  have hsz : sizeL (e :: es) = sizeE e + sizeL es := rfl
  rcases Nat.lt_or_ge c (b + sizeE e + sizeL es) with h3 | h3
  · simp only [rowsL] at hs
    have hs2 := (seg_append hs).2
    rw [rowsE_length] at hs2
    have := seg_par_rowsL hs2 c h1 h3
    by_cases hk : c ∈ kidPos (b + sizeE e) es
    · rw [this.1 hk] at hq; cases hq; exact Or.inl hp
    · obtain ⟨q', hq', h4, _⟩ := this.2 hk
      rw [hq] at hq'; cases hq'; exact Or.inr h4
  · rcases ho c (by omega) h2 q hq with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

mutual
/-- **CreateEffect of the effects of a subtree** (sec-createeffect, sec-runeffect,
    sec-createbranchslot): the run of the parent creates the first effect of the rows of `e`; a user
    effect is scheduled; the block effect of a slot runs at once, creates its branch effect, which
    runs at once and creates the effects of the branch, in tree order. -/
theorem createE (e : Comp.Eff K V) (b p : Nat) (st : St M) (hs : Seg rs b (rowsE b p e))
    (ho : Out rs b (b + sizeE e)) (hexc : st.exc = false) (hdeps : ∀ j, st.effDeps j = [])
    (hdead : ∀ j, b ≤ j → j < b + sizeE e → st.dead j = true) :
    Made rs b (sizeE e) st
      (SvelteReactivity.createStep G (SvelteReactivity.runEffect G b) b st) := by
  match e with
  | .user c r k ran =>
    simp only [rowsE] at hs
    have h0 := (seg_cons hs).1
    exact made_user rs b st (by rw [rowAt_of h0]) (hdead b (Nat.le_refl _) (by simp [sizeE]))
      hexc hdeps
  | .slot s c ch alts key br =>
    have hsz : sizeE (Comp.Eff.slot s c ch alts key br) = 1 + (sizeL br + 1) := by
      simp only [sizeE]; omega
    have hs' := hs
    simp only [rowsE] at hs'
    obtain ⟨h0, hs1⟩ := seg_cons hs'
    obtain ⟨h1, hs2⟩ := seg_cons hs1
    have hchb := children_block (M := M) rs b p s c ch alts key br hs ho
    have hchr := children_branch (M := M) rs b p s c ch alts key br hs ho
    rw [hsz] at ho hdead ⊢
    apply made_node rs b (sizeL br + 1) [b + 1] st (by rw [rowAt_of h0]; simp)
      (by rw [rowAt_of h0]) hchb (fun j h1 h2 => hdead j h1 (by omega)) (by simp) hexc hdeps
    intro st' e1 e2 e3 e4
    simp only [List.foldl_cons, List.foldl_nil, F, e1, e3, and_self, ite_true]
    have hm := made_node rs (b + 1) (sizeL br) (kidPos (b + 2) br) st' (by rw [rowAt_of h1]; simp)
      (by rw [rowAt_of h1]) hchr (fun j h1 h2 => e4 j (by omega) (by omega))
      (fun x hx => ⟨by have := kidPos_ge _ _ x hx; omega, by have := kidPos_lt _ _ x hx; omega⟩)
      e1 e2 (fun st'' f1 f2 f3 f4 => by
        have := createL br (b + 2) (b + 1) st'' hs2
          (by intro c' h1' h2' q hq
              rcases ho c' (by omega) h2' q hq with h | h
              · exact Or.inl (by omega)
              · exact Or.inr (by omega))
          (by omega) f1 f2 (fun j h1 h2 => f4 j (by omega) (by omega)) f3
        exact this)
    have h2 : 1 + sizeL br = sizeL br + 1 := by omega
    rw [h2] at hm
    exact hm
  termination_by 2 * sizeE e
  decreasing_by all_goals (simp only [sizeE]; omega)

/-- **CreateEffect of the effects of a list of children** (sec-createeffect, sec-runeffect): the
    run of their parent `p` creates them in tree order, each with its subtree. -/
theorem createL (es : List (Comp.Eff K V)) (b p : Nat) (st : St M) (hs : Seg rs b (rowsL b p es))
    (ho : Out rs b (b + sizeL es)) (hp : p < b) (hexc : st.exc = false)
    (hdeps : ∀ j, st.effDeps j = []) (hdead : ∀ j, b ≤ j → j < b + sizeL es → st.dead j = true)
    (hpd : st.dead p = false) :
    Made rs b (sizeL es) st ((kidPos b es).foldl (F rs p) st) := by
  match es with
  | [] => exact Made.refl rs b st hexc hdeps
  | e :: es =>
    have hsz : sizeL (e :: es) = sizeE e + sizeL es := rfl
    simp only [kidPos, List.foldl_cons]
    have hs' := hs
    simp only [rowsL] at hs'
    have hse := (seg_append hs').1
    have hsl := (seg_append hs').2
    rw [rowsE_length] at hsl
    have h1 := createE e b p st hse (out_head rs hs ho hp) hexc hdeps
      (fun j h1 h2 => hdead j h1 (by rw [hsz]; omega))
    have hF : F rs p st b = SvelteReactivity.createStep G (SvelteReactivity.runEffect G b) b st := by
      simp [F, hexc, hpd]
    rw [hF]
    have h2 := createL es (b + sizeE e) p _ hsl
      (out_mono rs (by rw [hsz, ← Nat.add_assoc] at ho; exact ho) (by omega)) (by omega) h1.exc h1.deps
      (fun j h1' h2' => by rw [(h1.outside j (Or.inr h1')).1]; exact hdead j (by omega) (by rw [hsz]; omega))
      (by rw [(h1.outside p (Or.inl hp)).1]; exact hpd)
    rw [hsz]
    exact Made.trans rs h1 h2
  termination_by 2 * sizeL es + 1
  decreasing_by
    all_goals (have := sizeE_pos e; simp only [sizeL]; omega)
end

end

end SvelteRender.Link
