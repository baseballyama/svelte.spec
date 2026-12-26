/-
  Annex D.6 (SvelteRender), work package 15-components-10: the invariants of updates.

  The first three are those of `MotionIntReach.lean`, `MotionIntTree.lean` and `MotionLiveTree.lean`: the count of a pending removal
  is the number of its outros that have not finished, a removal is pending exactly for a unit in the tree, and a removal without
  outros is done. The others are:

  * `ElsOK`: the elements in the document are those of the tree, once each, and every other element has run its teardown
    exactly once;
  * `Via T`: what an update adds.
-/
import SvelteRender.Pkg15Components10Thread

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : UCtx F}

theorem flat_ownU : ∀ us : List IUnit, us.flatMap (fun u => ownU [u]) = ownU us
  | [] => by simp [ownU]
  | u :: us => by rw [List.flatMap_cons, flat_ownU us, ← ownU_append]; rfl

theorem flat_remsU : ∀ us : List IUnit, us.flatMap (fun u => remsU [u]) = remsU us
  | [] => by simp [remsU]
  | u :: us => by rw [List.flatMap_cons, flat_remsU us, ← remsU_append]; rfl

/-- The counts of the removals (`Live.Inv`). -/
theorem threadInv : Thread C (fun _ => True) (fun S l => Inv S l) ownL (fun u => ownU [u]) where
  perm := fun h p => h.perm p
  nil := by simp [ownL]
  el := fun _ _ _ _ => by simp [ownL]
  slot := fun _ _ _ => by simp [ownL, flat_ownU]
  onn := fun _ _ => by simp [ownU, stOwner, liftC_none]
  ong := fun _ _ => ⟨[], fun _ => by simp [ownU, stOwner, liftC_none]⟩
  pause := fun S E k g kids h => by
    rw [ownU_one, stOwner, liftC_none] at h
    obtain ⟨h1, _, e⟩ := inv_pauseUnit C none k .on g kids h
    rw [e, ownU_one]; exact h1
  resume := fun S E k p g kids h => by
    rw [ownU_one] at h ⊢
    rw [stOwner, liftC_none]
    exact (inv_resumeUnit C k p g kids h).1
  newE := fun S E id path td _ h => by
    simpa [ownL] using h.ext (newEl_ext S id path (some td)) (NO.nil S _)
  newM := fun S E id td dirs inn _ h => by
    obtain ⟨a, b, _⟩ := newMgrs_ext' S id [] (some td) dirs inn
    simpa [ownL] using h.ext a b
  intros := fun S E ns ms hm h => inv_intros C ms S h (fun m hm' => List.mem_append_right _ (hm m hm'))

/-- The removals and the units that are being removed (`Live.RI`). -/
theorem threadRI : Thread C (fun _ => True) (fun S l => RI S l) remsL (fun u => remsU [u]) where
  perm := fun h p => h.perm p
  nil := by simp [remsL]
  el := fun _ _ _ _ => by simp [remsL]
  slot := fun _ _ _ => by simp [remsL, flat_remsU]
  onn := fun _ _ => by simp [remsU, stOwner]
  ong := fun _ _ => ⟨[], fun _ => by simp [remsU, stOwner]⟩
  pause := fun S E k g kids h => by
    refine ri_pauseUnit C none k .on g kids ?_
    simpa [remsU, stOwner] using h
  resume := fun S E k p g kids h => ri_resumeUnit C k p g kids h
  newE := fun S E id path td _ h => by
    simp only [remsL, List.append_nil]; exact RI.of_pends h rfl
  newM := fun S E id td dirs inn _ h => by
    simp only [remsL, List.append_nil]; exact RI.of_pends h rfl
  intros := fun S E ns ms _ h => h.of_dec (dec_intros (C := C) ms S)

mutual
/-- The shown units with an outro group. -/
def grpL : List INode → List Unit
  | [] => []
  | .el _ _ kids :: rest => grpL kids ++ grpL rest
  | .slot _ us :: rest => grpU us ++ grpL rest
def grpU : List IUnit → List Unit
  | [] => []
  | .mk _ st g kids :: rest => (if st = .on ∧ g.isSome then [()] else []) ++ grpL kids ++ grpU rest
end

mutual
theorem gL_grp : ∀ ns : List INode, gL ns ↔ grpL ns = []
  | [] => by simp [gL, grpL]
  | .el _ _ kids :: rest => by simp only [gL, grpL, List.append_eq_nil_iff, gL_grp kids, gL_grp rest]
  | .slot _ us :: rest => by simp only [gL, grpL, List.append_eq_nil_iff, gU_grp us, gL_grp rest]
theorem gU_grp : ∀ us : List IUnit, gU us ↔ grpU us = []
  | [] => by simp [gU, grpU]
  | .mk k st g kids :: rest => by
    simp only [gU, grpU, List.append_eq_nil_iff, gL_grp kids, gU_grp rest]
    cases st <;> cases g <;> simp
end

theorem flat_grpU : ∀ us : List IUnit, us.flatMap (fun u => grpU [u]) = grpU us
  | [] => by simp [grpU]
  | .mk _ _ _ _ :: us => by rw [List.flatMap_cons, flat_grpU us]; simp [grpU]

/-- A removal that waits for nothing is done, and a shown unit is in no outro group (`Liveness.LInv`). -/
theorem threadG : Thread C (fun _ => True) (fun S l => POk S.pends ∧ l = []) grpL (fun u => grpU [u]) where
  perm := fun h p => ⟨h.1, by rw [h.2] at p; exact p.symm.eq_nil⟩
  nil := by simp [grpL]
  el := fun _ _ _ _ => by simp [grpL]
  slot := fun _ _ _ => by simp [grpL, flat_grpU]
  onn := fun _ _ => by simp [grpU]
  ong := fun _ g => ⟨if g.isSome then [()] else [], fun _ => by simp [grpU]⟩
  pause := fun S E k g kids h => by
    refine ⟨pk_pauseUnit (C := C) S none _ h.1, ?_⟩
    rw [pauseUnit_snd]
    have := h.2
    simp only [grpU, List.append_eq_nil_iff] at this ⊢
    simp [this.1, this.2.1.2]
  resume := fun S E k p g kids h => by
    refine ⟨pk_resumeUnit (C := C) S _ h.1, ?_⟩
    have := h.2
    simp only [grpU, List.append_eq_nil_iff] at this ⊢
    simp [this.1, this.2.1.2]
  newE := fun S E id path td _ h => ⟨h.1, by simp [h.2, grpL]⟩
  newM := fun S E id td dirs inn _ h => ⟨h.1, by simp [h.2, grpL]⟩
  intros := fun S E ns ms _ h => ⟨pk_intros (C := C) S ms h.1, h.2⟩

/-- The step from `S` to `S'` only adds, no transition function has failed, and the elements and instances that it creates
    have ids in `T`. -/
structure Via (T : Nat → Prop) (S S' : UState F) : Prop where
  f0 : S.failed = false
  f1 : S'.failed = false
  keeps : Keeps S S'
  ids : ∀ (i : Nat) x, S.info.length ≤ i → S'.info[i]? = some x → T x.1

theorem Via.refl {T : Nat → Prop} {S : UState F} (h : S.failed = false) : Via T S S :=
  ⟨h, h, .refl S, fun i x hi hx => by rw [List.getElem?_eq_none hi] at hx; cases hx⟩

theorem Via.trans {T : Nat → Prop} {A B D : UState F} (h1 : Via T A B) (h2 : Via T B D) : Via T A D := by
  refine ⟨h1.f0, h2.f1, h1.keeps.trans h2.keeps, fun i x hi hx => ?_⟩
  by_cases hb : i < B.info.length
  · obtain ⟨l, hl⟩ := h2.keeps.info
    rw [← hl, List.getElem?_append_left hb] at hx
    exact h1.ids i x hi hx
  · exact h2.ids i x (by omega) hx

theorem Via.same {T : Nat → Prop} {S S' : UState F} (h : S.failed = false) (k : Keeps S S') (e : S'.info = S.info) :
    Via T S S' :=
  ⟨h, k.fl h, k, fun i x hi hx => by rw [e, List.getElem?_eq_none hi] at hx; cases hx⟩

theorem Via.weak {T T' : Nat → Prop} {S S' : UState F} (h : Via T S S') (w : ∀ i, T i → T' i) : Via T' S S' :=
  ⟨h.f0, h.f1, h.keeps, fun i x hi hx => w _ (h.ids i x hi hx)⟩

theorem Via.push {T : Nat → Prop} {S S' : UState F} (h : S.failed = false) (k : Keeps S S') {id : Nat} {path : List Nat}
    {td : Option Nat} (hid : T id) (e : S'.info = S.info ++ [(id, path, td)]) : Via T S S' := by
  refine ⟨h, k.fl h, k, fun i x hi hx => ?_⟩
  rw [e, List.getElem?_append_right hi] at hx
  cases hj : i - S.info.length with
  | zero => rw [hj] at hx; simp at hx; subst hx; exact hid
  | succ j => rw [hj] at hx; simp at hx

theorem Via.pause (hC : NoThrow C) {T : Nat → Prop} (S : UState F) (h : S.failed = false) (k : Val) (g : Option Nat)
    (kids : List INode) : Via T S (pauseUnit C S none (.mk k .on g kids)).1 := by
  have a := pause_adds hC S h none k .on g kids
  exact .same h a.2.1 a.2.2.2.2

theorem Via.resume (hC : NoThrow C) {T : Nat → Prop} (S : UState F) (h : S.failed = false) (u : IUnit) :
    Via T S (resumeUnit C S u).1 := by
  have a := resume_adds hC S h u
  exact .same h a.1 a.2.2.2

/-- An update of a template whose ids are in `T` only creates elements and instances with ids in `T`. -/
theorem threadVia (hC : NoThrow C) (T : Nat → Prop) (S0 : UState F) :
    Thread C T (fun S (l : List Unit) => Via T S0 S ∧ l = []) (fun _ => []) (fun _ => []) where
  perm := fun h p => ⟨h.1, by rw [h.2] at p; exact p.symm.eq_nil⟩
  nil := rfl
  el := fun _ _ _ _ => rfl
  slot := fun _ us _ => by simp
  onn := fun _ _ => rfl
  ong := fun _ _ => ⟨[], fun _ => rfl⟩
  pause := fun S E k g kids h => ⟨h.1.trans (.pause hC S h.1.f1 k g kids), h.2⟩
  resume := fun S E k p g kids h => ⟨h.1.trans (.resume hC S h.1.f1 _), h.2⟩
  newE := fun S E id path td hid h => ⟨h.1.trans (.push h.1.f1 (.newEl _ _ _ _) hid rfl), by simpa using h.2⟩
  newM := fun S E id td dirs inn hid h =>
    ⟨h.1.trans (.push h.1.f1 ((Keeps.newEl _ _ _ _).trans (.newMgrs _ _ _ _)) hid rfl), by simpa using h.2⟩
  intros := fun S E ns ms _ h => ⟨h.1.trans (.same h.1.f1 (Keeps.intros hC S h.1.f1 ms) (Adds.intros hC ms S h.1.f1).info), h.2⟩

theorem Via.inst (hC : NoThrow C) {T : Nat → Prop} {S : UState F} (h : S.failed = false) (inn : Option Bool) (ps : List Nat)
    {t : List CNode} (ht : idsIn T t) : Via T S (instC S inn ps t).1 :=
  ((threadVia hC T S).inst t S inn ps [] ht ⟨.refl h, rfl⟩).1.1

theorem Via.instA (hC : NoThrow C) {T : Nat → Prop} {S : UState F} (h : S.failed = false) (inn : Option Bool) (ps : List Nat)
    {cs : List (List CNode)} (i : Nat) (ht : idsA T cs) : Via T S (Pkg15Components10.instA S inn ps cs i).1 :=
  ((threadVia hC T S).instA cs i S inn ps [] ht ⟨.refl h, rfl⟩).1.1

theorem Via.upd (hC : NoThrow C) {T : Nat → Prop} {S : UState F} (h : S.failed = false) (ps : List Nat)
    {t : List CNode} (ns : List INode) (ht : idsIn T t) : Via T S (updC C S ps t ns).1 :=
  ((threadVia hC T S).upd t ns S ps [] ht ⟨.refl h, rfl⟩).1

theorem Via.updA (hC : NoThrow C) {T : Nat → Prop} {S : UState F} (h : S.failed = false) (ps : List Nat)
    {cs : List (List CNode)} (i : Nat) (ns : List INode) (ht : idsA T cs) :
    Via T S (Pkg15Components10.updA C S ps cs i ns).1 :=
  ((threadVia hC T S).updA cs i ns S ps [] ht ⟨.refl h, rfl⟩).1

theorem Via.newIf (hC : NoThrow C) {T : Nat → Prop} {S : UState F} (h : S.failed = false) (ps : List Nat)
    {t : List CNode} (k : Val) (ht : idsIn T t) : Via T S (Pkg15Components10.newIf C ps t S k).1 :=
  ((threadVia hC T S).newIf ps t ht S [] k ⟨.refl h, rfl⟩).1

theorem Via.newDyn (hC : NoThrow C) {T : Nat → Prop} {S : UState F} (h : S.failed = false) (ps : List Nat) (n : Nat)
    {cs : List (List CNode)} (k : Val) (hn : T (mark n)) (ht : idsA T cs) :
    Via T S (Pkg15Components10.newDyn C ps n cs S k).1 :=
  ((threadVia hC T S).newDyn ps n cs hn ht S [] k ⟨.refl h, rfl⟩).1

/-! ## The elements of the document -/

mutual
/-- The element instances of content, each with the removal of the innermost unit around it that is being removed. -/
def itL : List INode → List (Nat × Option Nat)
  | [] => []
  | .el iid _ kids :: rest => (iid, none) :: (itL kids ++ itL rest)
  | .slot _ us :: rest => itU us ++ itL rest
def itU : List IUnit → List (Nat × Option Nat)
  | [] => []
  | .mk _ st _ kids :: rest => liftC (stOwner st) (itL kids) ++ itU rest
end

theorem flat_itU : ∀ us : List IUnit, us.flatMap (fun u => itU [u]) = itU us
  | [] => by simp [itU]
  | .mk _ _ _ _ :: us => by rw [List.flatMap_cons, flat_itU us]; simp [itU]

/-- The elements in the document are those of the content `l`, once each; every other element that was created has run
    its teardown exactly once. -/
structure ElsOK (S : UState F) (l : List (Nat × Option Nat)) : Prop where
  mem : ∀ i, i ∈ S.els ↔ i ∈ l.map (·.1)
  nd : (l.map (·.1)).Nodup
  bd : ∀ i ∈ l.map (·.1), i < S.info.length
  td : ∀ i < S.info.length, (tds S).count i = if i ∈ l.map (·.1) then 0 else 1
  tb : ∀ i ∈ tds S, i < S.info.length
  has : ∀ x ∈ S.info, x.2.2.isSome

theorem ElsOK.perm {S : UState F} {l l' : List (Nat × Option Nat)} (h : ElsOK S l) (p : l.Perm l') : ElsOK S l' := by
  have q := p.map (·.1)
  have m : ∀ i, i ∈ l.map (·.1) ↔ i ∈ l'.map (·.1) := fun i => q.mem_iff
  exact ⟨fun i => (h.mem i).trans (m i), q.nodup_iff.mp h.nd, fun i hi => h.bd i ((m i).mpr hi),
    fun i hi => by rw [h.td i hi]; simp only [m i], h.tb, h.has⟩

theorem ElsOK.same {S S' : UState F} {l l' : List (Nat × Option Nat)} (h : ElsOK S l) (e1 : S'.els = S.els)
    (e2 : S'.info = S.info) (e3 : tds S' = tds S) (e4 : l'.map (·.1) = l.map (·.1)) : ElsOK S' l' :=
  ⟨by rw [e1, e4]; exact h.mem, by rw [e4]; exact h.nd, by rw [e2, e4]; exact h.bd, by rw [e2, e3, e4]; exact h.td,
    by rw [e2, e3]; exact h.tb, by rw [e2]; exact h.has⟩

theorem ElsOK.push {S : UState F} {l : List (Nat × Option Nat)} (h : ElsOK S l) (id : Nat) (path : List Nat) (td : Nat) :
    ElsOK (newEl S id path (some td)).1 (l ++ [(S.info.length, none)]) := by
  have hl : (newEl S id path (some td)).1.info = S.info ++ [(id, path, some td)] := rfl
  have he : (newEl S id path (some td)).1.els = S.els ++ [S.info.length] := rfl
  have ht : tds (newEl S id path (some td)).1 = tds S := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [he]; simp [h.mem i]
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.nd, by simp, ?_⟩
    intro a ha b hb e
    simp at hb
    have := h.bd a ha
    omega
  · intro i hi
    rw [hl, List.length_append, List.length_singleton]
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hi
    rcases hi with hi | hi
    · have := h.bd i hi; omega
    · omega
  · intro i hi
    rw [hl, List.length_append, List.length_singleton] at hi
    rw [ht]
    by_cases e : i = S.info.length
    · subst e
      rw [List.count_eq_zero.mpr (fun hm => Nat.lt_irrefl _ (h.tb _ hm)), ite_eq_left (by simp)]
    · rw [h.td i (by omega)]
      have : i ∈ (l ++ [(S.info.length, (none : Option Nat))]).map Prod.fst ↔ i ∈ l.map Prod.fst := by
        rw [List.map_append, List.mem_append]
        exact ⟨fun h => h.elim (fun h => h) (fun h => absurd (by simpa using h) e), Or.inl⟩
      by_cases hm : i ∈ l.map Prod.fst
      · rw [ite_eq_left hm, ite_eq_left (this.mpr hm)]
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm (this.mp h))]
  · intro i hi; rw [ht] at hi; rw [hl, List.length_append]; have := h.tb i hi; omega
  · intro x hx
    rw [hl, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact h.has x hx
    · subst hx; rfl

theorem threadE (hC : NoThrow C) :
    Thread C (fun _ => True) (fun S l => ElsOK S l ∧ S.failed = false) itL (fun u => itU [u]) where
  perm := fun h p => ⟨h.1.perm p, h.2⟩
  nil := by simp [itL]
  el := fun _ _ _ _ => by simp [itL]
  slot := fun _ _ _ => by simp [itL, flat_itU]
  onn := fun _ _ => by simp [itU, stOwner, liftC_none]
  ong := fun _ _ => ⟨[], fun _ => by simp [itU, stOwner, liftC_none]⟩
  pause := fun S E k g kids h => by
    have a := pause_adds hC S h.2 none k .on g kids
    refine ⟨h.1.same a.2.2.1 a.2.2.2.2 a.2.2.2.1 ?_, a.2.1.fl h.2⟩
    rw [pauseUnit_snd]; simp [itU, liftC_fst]
  resume := fun S E k p g kids h => by
    have a := resume_adds hC S h.2 (.mk k (.leaving p) g kids)
    refine ⟨h.1.same a.2.1 a.2.2.2 a.2.2.1 ?_, a.1.fl h.2⟩
    simp [itU, liftC_fst]
  newE := fun S E id path td _ h => ⟨by simp only [itL, List.append_nil]; exact h.1.push id path td, h.2⟩
  newM := fun S E id td dirs inn _ h =>
    ⟨by simp only [itL, List.append_nil]; exact (h.1.push id [] td).same rfl rfl rfl rfl, h.2⟩
  intros := fun S E ns ms _ h => by
    have a := Adds.intros hC ms S h.2
    exact ⟨h.1.same a.els a.info a.tds rfl, a.fl.trans h.2⟩

/-! ## The end of a removal -/

mutual
/-- The destruction of content takes its elements out of the document and runs their teardowns. -/
theorem els_destroyL (v : List (Nat × Val)) : ∀ (ns : List INode) (S : UState F) (E : List (Nat × Option Nat)) (o : Option Nat),
    ElsOK S (E ++ liftC o (itL ns)) → ElsOK (destroyL S v ns) E ∧ (destroyL S v ns).info = S.info
  | [], S, E, o, h => by
    simp only [itL, liftC, List.map_nil, List.append_nil] at h
    simp only [destroyL]; exact ⟨h, by trivial⟩
  | .el iid ms kids :: rest, S, E, o, h => by
    simp only [destroyL]
    obtain ⟨-, hi, -, he, ht⟩ := destroyEl_spec S v iid ms
    have h1 : ElsOK (destroyEl S v iid ms) ((E ++ liftC o (itL rest)) ++ liftC o (itL kids)) := by
      have h0 : ElsOK S (((E ++ liftC o (itL rest)) ++ liftC o (itL kids)) ++ [(iid, o)]) := h.perm (by
        simp only [itL, liftC, List.map_cons, List.map_append, Option.none_or, List.append_assoc]
        refine List.Perm.append_left _ ?_
        refine (List.perm_append_singleton _ _).symm.trans ?_
        rw [← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm)
      generalize ((E ++ liftC o (itL rest)) ++ liftC o (itL kids)) = l at h0 ⊢
      have nd := h0.nd
      rw [List.map_append, List.nodup_append] at nd
      have hn : iid ∉ l.map (·.1) := fun hm => nd.2.2 _ hm iid (by simp) rfl
      have hb : iid < S.info.length := h0.bd iid (by simp)
      have hs : (infoOf S iid).2.2.isSome = true := by
        have := h0.has (S.info[iid]) (List.getElem_mem hb)
        simpa [infoOf, List.getD, List.getElem?_eq_getElem hb] using this
      rw [hs] at ht
      simp only [↓reduceIte] at ht
      refine ⟨fun i => ?_, nd.1, fun i hi' => ?_, fun i hi' => ?_, fun i hi' => ?_, by rw [hi]; exact h0.has⟩
      · rw [he, List.mem_filter, h0.mem i]
        simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, bne_iff_ne, ne_eq]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact h
          · exact absurd h h'
        · intro h; exact ⟨Or.inl h, fun e => hn (e ▸ h)⟩
      · rw [hi]; exact h0.bd i (by simp only [List.map_append, List.mem_append]; exact Or.inl hi')
      · rw [hi] at hi'
        rw [ht, List.count_append, h0.td i hi']
        by_cases e : i = iid
        · subst e
          rw [ite_eq_left (by simp), ite_eq_right hn]; simp
        · have : (i ∈ (l ++ [(iid, o)]).map (·.1)) ↔ i ∈ l.map (·.1) := by simp [e]
          simp only [this]
          rw [List.count_eq_zero.mpr (by simpa using e), Nat.add_zero]
      · rw [ht, List.mem_append, List.mem_singleton] at hi'
        rw [hi]
        rcases hi' with h | h
        · exact h0.tb i h
        · subst h; exact hb
    obtain ⟨h2, i2⟩ := els_destroyL v kids _ _ o h1
    obtain ⟨h3, i3⟩ := els_destroyL v rest _ _ o h2
    exact ⟨h3, i3.trans (i2.trans hi)⟩
  | .slot sc us :: rest, S, E, o, h => by
    simp only [destroyL]
    simp only [itL, liftC_append] at h
    obtain ⟨h2, i2⟩ := els_destroyU v us _ _ o (h.perm (by rw [← List.append_assoc]; exact perm3))
    obtain ⟨h3, i3⟩ := els_destroyL v rest _ _ o h2
    exact ⟨h3, i3.trans i2⟩
theorem els_destroyU (v : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F) (E : List (Nat × Option Nat)) (o : Option Nat),
    ElsOK S (E ++ liftC o (itU us)) → ElsOK (destroyU S v us) E ∧ (destroyU S v us).info = S.info
  | [], S, E, o, h => by
    simp only [itU, liftC, List.map_nil, List.append_nil] at h
    simp only [destroyU]; exact ⟨h, by trivial⟩
  | .mk k st g kids :: rest, S, E, o, h => by
    simp only [itU, liftC_append, liftC_liftC] at h
    have h' := h.perm (l' := (E ++ liftC o (itU rest)) ++ liftC ((stOwner st).or o) (itL kids)) (by
      rw [← List.append_assoc]; exact perm3)
    cases st with
    | on =>
      simp only [destroyU]
      obtain ⟨h2, i2⟩ := els_destroyL v kids _ _ _ h'
      obtain ⟨h3, i3⟩ := els_destroyU v rest _ _ o h2
      exact ⟨h3, i3.trans i2⟩
    | leaving p =>
      simp only [destroyU]
      obtain ⟨h2, i2⟩ := els_destroyL v kids (S.setPend p (fun x => { x with live := false })) _ _ (h'.same rfl rfl rfl rfl)
      obtain ⟨h3, i3⟩ := els_destroyU v rest _ _ o h2
      exact ⟨h3, i3.trans i2⟩
end

mutual
/-- The destruction of the finished units keeps the document and the tree the same. -/
theorem els_sweepL : ∀ (ns : List INode) (S : UState F) (E : List (Nat × Option Nat)) (o : Option Nat),
    ElsOK S (E ++ liftC o (itL ns)) → ElsOK (sweepL S ns).1 (E ++ liftC o (itL (sweepL S ns).2)) ∧ (sweepL S ns).1.info = S.info
  | [], S, E, o, h => by simp only [sweepL]; exact ⟨h, by trivial⟩
  | .el iid ms kids :: rest, S, E, o, h => by
    simp only [sweepL]
    simp only [itL, liftC_append, show ∀ (l : List (Nat × Option Nat)), liftC o ((iid, none) :: l) = [(iid, o)] ++ liftC o l from fun l => by simp [liftC]] at h ⊢
    rw [← List.append_assoc, ← List.append_assoc] at h ⊢
    obtain ⟨h1, i1⟩ := els_sweepL kids _ _ o (h.perm perm3)
    obtain ⟨h2, i2⟩ := els_sweepL rest _ _ o (h1.perm perm3)
    exact ⟨h2, i2.trans i1⟩
  | .slot sc us :: rest, S, E, o, h => by
    simp only [sweepL]
    simp only [itL, liftC_append] at h ⊢
    rw [← List.append_assoc] at h ⊢
    obtain ⟨h1, i1⟩ := els_sweepU us us _ _ o (h.perm perm3)
    obtain ⟨h2, i2⟩ := els_sweepL rest _ _ o (h1.perm perm3)
    exact ⟨h2, i2.trans i1⟩
theorem els_sweepU (all : List IUnit) : ∀ (us : List IUnit) (S : UState F) (E : List (Nat × Option Nat)) (o : Option Nat),
    ElsOK S (E ++ liftC o (itU us)) → ElsOK (sweepU S all us).1 (E ++ liftC o (itU (sweepU S all us).2)) ∧ (sweepU S all us).1.info = S.info
  | [], S, E, o, h => by simp only [sweepU]; exact ⟨h, by trivial⟩
  | .mk k st g kids :: rest, S, E, o, h => by
    simp only [sweepU]
    simp only [itU, liftC_append, liftC_liftC] at h
    have h' := h.perm (l' := (E ++ liftC o (itU rest)) ++ liftC ((stOwner st).or o) (itL kids)) (by
      rw [← List.append_assoc]; exact perm3)
    split
    · obtain ⟨h1, i1⟩ := els_destroyL (viewOf S (.mk k st g kids)) kids _ _ _ h'
      obtain ⟨h2, i2⟩ := els_sweepU all rest _ _ o h1
      exact ⟨h2, i2.trans i1⟩
    · simp only [itU, liftC_append, liftC_liftC]
      rw [← List.append_assoc]
      obtain ⟨h1, i1⟩ := els_sweepL kids _ _ _ h'
      obtain ⟨h2, i2⟩ := els_sweepU all rest _ _ o (h1.perm perm3)
      exact ⟨h2, i2.trans i1⟩
end

end SvelteRender.Pkg15Components10
