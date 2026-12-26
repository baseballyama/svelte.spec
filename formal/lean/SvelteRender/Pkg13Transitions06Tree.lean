/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: the content of a flush (sec-intros, sec-outros).
  `TI b u P l` says of the items `l` of content (`Pkg13Transitions03Tree.lean`) that their managers exist and are
  different, and that every manager that TransitionsOf gives for a unit that is being removed has the property `L`:
  its outro is not aborted and no intro has replaced it.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions06Trans

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions06

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase tOfL tOfU truthy)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions03 (It itsL itsU lvI mansI mansI_append mem_mansI Own Owns Sw Gn Bnd New Cl cl_itsL cl_itsU tOfL_sub
  tOfL_nodup tOfL_lv tOfL_congr itsU_cons itsU_append itsL_cons instL_new nodup_l nodup_r)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-! ## The invariant of the content -/

/-- What holds for an item. -/
def G (b : Nat) (u : UState F) (P : List Task) : It → Prop
  | .node iid ms => Gn u iid ms
  | .lv kids => u.failed = false → ∀ m ∈ tOfL u true kids, L b u P m

/-- The invariant of content (see the head of the file). -/
def TI (b : Nat) (u : UState F) (P : List Task) (l : List It) : Prop := (mansI l).Nodup ∧ ∀ it ∈ l, G b u P it

variable {b : Nat}

theorem TI.mgr {u : UState F} {P : List Task} {l : List It} (h : TI b u P l) {m : Nat} (hm : m ∈ mansI l) :
    ∃ y : UMgr, u.mgrs[m]? = some y := by
  obtain ⟨iid, ms, h1, h2⟩ := mem_mansI.mp hm
  obtain ⟨y, a, -⟩ := (h.2 _ h1).2.1 m h2
  exact ⟨y, a⟩
theorem TI.lt {u : UState F} {P : List Task} {l : List It} (h : TI b u P l) {m : Nat} (hm : m ∈ mansI l) : m < u.mgrs.length := by
  obtain ⟨y, a⟩ := h.mgr hm; exact (List.getElem?_eq_some_iff.mp a).1
theorem TI.left {u : UState F} {P : List Task} {a c : List It} (h : TI b u P (a ++ c)) : TI b u P a :=
  ⟨nodup_l h.1, fun it hi => h.2 it (List.mem_append_left _ hi)⟩
theorem TI.right {u : UState F} {P : List Task} {a c : List It} (h : TI b u P (a ++ c)) : TI b u P c :=
  ⟨nodup_r h.1, fun it hi => h.2 it (List.mem_append_right _ hi)⟩

/-- The outros of the units that are being removed were requested before the flush. -/
def Old (b : Nat) (u : UState F) (l : List It) : Prop := ∀ kids, .lv kids ∈ l → ∀ m ∈ tOfL u true kids, ∀ (y : UMgr) (o : Nat),
  u.mgrs[m]? = some y → y.outroRun = some o → o < b

theorem Fr.tOf {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) (kids : List INode) (h : ∀ m ∈ mansI (itsL kids), m < S.u.mgrs.length) :
    tOfL S'.u true kids = tOfL S.u true kids := by
  apply tOfL_congr
  intro m hm
  obtain ⟨y', a, -, e, -⟩ := f.old m _ (List.getElem?_eq_getElem (h m hm))
  rw [a, List.getElem?_eq_getElem (h m hm)]; simp [e]

theorem Gn.fr {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) {iid : Nat} {ms : List Nat} (g : Gn S.u iid ms) : Gn S'.u iid ms := by
  obtain ⟨g1, g2, g3⟩ := g
  refine ⟨Nat.lt_of_lt_of_le g1 f.ilen, fun m hm => ?_, fun m y' hy' ha he => ?_⟩
  · obtain ⟨y, hy, k1, k2⟩ := g2 m hm
    obtain ⟨y', a, b, -, d, -⟩ := f.old m y hy
    exact ⟨y', a, b.trans k1, d.trans k2⟩
  · by_cases hl : m < S.u.mgrs.length
    · obtain ⟨y1, a, b, -, d, -⟩ := f.old m _ (List.getElem?_eq_getElem hl)
      rw [hy'] at a; cases a
      exact g3 m _ (List.getElem?_eq_getElem hl) (d ▸ ha) (b ▸ he)
    · have := f.new m y' hy' (Nat.not_lt.mp hl); omega

/-- An operation that leaves the managers of the units in removal alone keeps the invariant of the content. -/
theorem TI.keep' {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) (mo : Mo S.u) (cp : Cps S'.u) {l : List It} (h : TI b S.u S.tasks l) (hc : Cl l)
    (hm : ∀ kids, .lv kids ∈ l → ∀ m ∈ mansI (itsL kids), ¬ M m) : TI b S'.u S'.tasks l := by
  refine ⟨h.1, fun it hi => ?_⟩
  cases it with
  | node iid ms => exact Gn.fr f (h.2 _ hi)
  | lv kids =>
    intro hf m hm'
    have hl : ∀ m ∈ mansI (itsL kids), m < S.u.mgrs.length := fun m hm => h.lt (hc kids hi m hm)
    rw [f.tOf kids hl] at hm'
    have hs := tOfL_sub _ kids true m hm'
    exact f.keepL mo cp (hm kids hi m hs) (hl m hs) (h.2 _ hi (f.failed hf) m hm')

theorem TI.keep {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) (mo : Mo S.u) (cp : Cps S'.u) {l : List It} (h : TI b S.u S.tasks l) (hc : Cl l)
    (hm : ∀ m ∈ mansI l, ¬ M m) : TI b S'.u S'.tasks l :=
  h.keep' f mo cp hc (fun kids hi m hk => hm m (hc kids hi m hk))

theorem Old.keep' {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) {l : List It} (hl : ∀ m ∈ mansI l, m < S.u.mgrs.length) (hc : Cl l) (h : Old b S.u l)
    (hm : ∀ kids, .lv kids ∈ l → ∀ m ∈ mansI (itsL kids), ¬ M m) : Old b S'.u l := by
  intro kids hi m hm' y o hy ho
  have hl : ∀ m ∈ mansI (itsL kids), m < S.u.mgrs.length := fun m hm => hl m (hc kids hi m hm)
  rw [f.tOf kids hl] at hm'
  have hs := tOfL_sub _ kids true m hm'
  obtain ⟨y', a, -, -, -, d⟩ := f.old m _ (List.getElem?_eq_getElem (hl m hs))
  rw [hy] at a; cases a
  exact h kids hi m hm' _ o (List.getElem?_eq_getElem (hl m hs)) ((d (hm kids hi m hs)).2 ▸ ho)

theorem Old.left {u : UState F} {a c : List It} (h : Old b u (a ++ c)) : Old b u a := fun k hk => h k (List.mem_append_left _ hk)
theorem Old.right {u : UState F} {a c : List It} (h : Old b u (a ++ c)) : Old b u c := fun k hk => h k (List.mem_append_right _ hk)

/-! ## Updates of content -/

/-- The managers whose intro is scheduled have no run (sec-maybescheduleintro step 3). -/
def Fresh (u : UState F) (E : List Nat) : Prop := ∀ m ∈ E, ∃ y : UMgr, u.mgrs[m]? = some y ∧ y.introRun = none ∧ y.outroRun = none

/-- The invariant of the machine between two operations of a flush. -/
structure Good (C : Ctx F) (b : Nat) (S : St F) : Prop where
  i : I C S S.tasks none
  v : V C S.u S.log S.tasks none none
  bnd : Bnd S.u
  len : b ≤ S.u.runs.length
  fresh : Fresh S.u S.effs

/-- Content that an operation may process: none of its intros is scheduled. -/
def Pre (b : Nat) (S : St F) (l : List It) : Prop := TI b S.u S.tasks l ∧ ∀ m ∈ S.effs, m ∉ mansI l

theorem Fr.bnd {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) (h : Bnd S.u) (hn : S'.u.mgrs.length = S.u.mgrs.length) : Bnd S'.u := by
  intro m y' hy'
  have hl : m < S.u.mgrs.length := by rw [← hn]; exact (List.getElem?_eq_some_iff.mp hy').1
  obtain ⟨y1, a, b, -⟩ := f.old m _ (List.getElem?_eq_getElem hl)
  rw [hy'] at a; cases a
  rw [b]; exact Nat.lt_of_lt_of_le (h m _ (List.getElem?_eq_getElem hl)) f.ilen

theorem Fresh.keep {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) {E : List Nat} (h : Fresh S.u E) (hm : ∀ m ∈ E, ¬ M m) : Fresh S'.u E := by
  intro m hme
  obtain ⟨y, hy, h1, h2⟩ := h m hme
  obtain ⟨y', a, -, -, -, d⟩ := f.old m y hy
  exact ⟨y', a, (d (hm m hme)).1.trans h1, (d (hm m hme)).2.trans h2⟩

/-- What an update that replaces the items `l` by `l'` does. -/
structure Up (b : Nat) (S S' : St F) (l l' : List It) : Prop where
  fr : Fr S S' (· ∈ mansI l)
  ti : TI b S'.u S'.tasks l'
  sub : ∀ m ∈ mansI l', m ∈ mansI l ∨ S.u.mgrs.length ≤ m
  effs : ∀ m ∈ S'.effs, m ∈ S.effs ∨ (m ∈ mansI l' ∧ S.u.mgrs.length ≤ m)

theorem Up.refl {S : St F} {l : List It} (h : TI b S.u S.tasks l) : Up b S S l l := ⟨.refl _ _, h, fun _ => .inl, fun _ => .inl⟩

theorem Pre.left {S : St F} {a c : List It} (h : Pre b S (a ++ c)) : Pre b S a :=
  ⟨h.1.left, fun m hm h' => h.2 m hm (by rw [mansI_append]; exact List.mem_append_left _ h')⟩

theorem disj {u : UState F} {P : List Task} {a c : List It} (h : TI b u P (a ++ c)) {m : Nat} (h1 : m ∈ mansI a) (h2 : m ∈ mansI c) : False := by
  have := h.1; rw [mansI_append] at this
  exact (List.nodup_append.mp this).2.2 m h1 m h2 rfl

/-- After the first part has been updated, the second one can be. -/
theorem Up.next {S S1 : St F} {a a1 c : List It} (g : Good C b S) (g1 : Good C b S1) (h : Pre b S (a ++ c)) (hc : Cl c) (u : Up b S S1 a a1) : Pre b S1 c := by
  refine ⟨h.1.right.keep u.fr (I.Mo g.i) (I.cps g1.i) hc (fun m hm h' => disj h.1 h' hm), fun m hm h' => ?_⟩
  rcases u.effs m hm with e | ⟨_, e⟩
  · exact h.2 m e (by rw [mansI_append]; exact List.mem_append_right _ h')
  · have := h.1.right.lt h'; omega

theorem Up.old {S S1 : St F} {a a1 c : List It} (h : Pre b S (a ++ c)) (hc : Cl c) (u : Up b S S1 a a1) (ho : Old b S.u c) : Old b S1.u c :=
  ho.keep' u.fr (fun _ hm => h.1.right.lt hm) hc (fun k hk m hm h' => disj h.1 h' (hc k hk m hm))

/-- Two parts of content are updated one after the other. -/
theorem Up.seq {S S1 S2 : St F} {a a1 c c1 : List It} (g1 : Good C b S1) (g2 : Good C b S2) (h : Pre b S (a ++ c)) (ha : Cl a1) (u : Up b S S1 a a1)
    (v : Up b S1 S2 c c1) : Up b S S2 (a ++ c) (a1 ++ c1) := by
  have hdis : ∀ m ∈ mansI a1, m ∉ mansI c := by
    intro m hm h'
    rcases u.sub m hm with e | e
    · exact disj h.1 e h'
    · have := h.1.right.lt h'; omega
  have hle := u.fr.mlen
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (u.fr.mono (fun m h => ?_)).trans (v.fr.mono (fun m h => ?_))
    · rw [mansI_append]; exact List.mem_append_left _ h
    · rw [mansI_append]; exact List.mem_append_right _ h
  · rw [mansI_append, List.nodup_append]
    refine ⟨u.ti.1, v.ti.1, fun m hm m' hm' e => ?_⟩
    subst e
    rcases v.sub m hm' with e | e
    · exact hdis m hm e
    · have := u.ti.lt hm; omega
  · intro it hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (u.ti.keep v.fr (I.Mo g1.i) (I.cps g2.i) ha hdis).2 it hi
    · exact v.ti.2 it hi
  · intro m hm
    rw [mansI_append, List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · exact (u.sub m hm).imp .inl id
    · rcases v.sub m hm with e | e
      · exact .inl (.inr e)
      · exact .inr (Nat.le_trans hle e)
  · intro m hm
    rw [mansI_append, List.mem_append]
    rcases v.effs m hm with e | ⟨e1, e2⟩
    · exact (u.effs m e).imp id (fun h => ⟨.inl h.1, h.2⟩)
    · exact .inr ⟨.inr e1, Nat.le_trans hle e2⟩

/-- Two updates of the same content. -/
theorem Up.trans {S S1 S2 : St F} {a c d : List It} (u : Up b S S1 a c) (hs : ∀ m ∈ S1.effs, m ∈ S.effs)
    (hb : ∀ m ∈ mansI c, m ∈ mansI a) (v : Up b S1 S2 c d) : Up b S S2 a d := by
  have hle := u.fr.mlen
  refine ⟨u.fr.trans (v.fr.mono hb), v.ti, fun m hm => ?_, fun m hm => ?_⟩
  · rcases v.sub m hm with e | e
    · exact .inl (hb m e)
    · exact .inr (Nat.le_trans hle e)
  · rcases v.effs m hm with e | ⟨e1, e2⟩
    · exact .inl (hs m e)
    · exact .inr ⟨e1, Nat.le_trans hle e2⟩

/-! ## The number of managers -/

theorem len_abortOpt (u : UState F) (o : Option Nat) : (MotionU.abortOpt u o).mgrs.length = u.mgrs.length := by cases o <;> rfl
theorem len_setMgr (u : UState F) (m : Nat) (f : UMgr → UMgr) : (u.setMgr m f).mgrs.length = u.mgrs.length := by simp [UState.setMgr]
theorem len_deact (u : UState F) (o : Option Nat) : (deactCp u o).mgrs.length = u.mgrs.length := by cases o <;> rfl
theorem len_config (u : UState F) (m : Nat) : (MotionU.getConfig C.u u m).1.mgrs.length = u.mgrs.length := (Rs.config C u m (fun _ => True) (fun _ => True)).mlen

theorem len_finish (u : UState F) (r : Nat) : (MotionU.finishRun C.u u r).mgrs.length = u.mgrs.length := by
  unfold MotionU.finishRun
  split
  · rfl
  · dsimp only
    have e : ∀ (b : Bool) (u : UState F) (k : Nat) (l : MotionU.ULog F), (if b = true then u.addLog k l else u).mgrs = u.mgrs := by
      intro b u k l; cases b <;> rfl
    split
    · rw [e]; rfl
    · split
      · show (MotionU.abortRun _ r).mgrs.length = _
        show (UState.mgrs (ite _ _ _)).length = _
        rw [e]; rfl
      · split
        · rw [len_setMgr]
          split
          · rw [len_abortOpt]; show (UState.mgrs (ite _ _ _)).length = _; rw [e]; rfl
          · show (UState.mgrs (ite _ _ _)).length = _; rw [e]; rfl
        · split
          · rw [MotionU.Rows091321.decr_mgrs]; show (UState.mgrs (ite _ _ _)).length = _; rw [e]; rfl
          · show (UState.mgrs (ite _ _ _)).length = _; rw [e]; rfl

theorem len_start (u : UState F) (r : Nat) : (MotionU.startRun C.u u r).mgrs.length = u.mgrs.length := by
  unfold MotionU.startRun
  split
  · rfl
  · dsimp only
    have e : ∀ (b : Bool) (u : UState F) (k : Nat) (l : MotionU.ULog F), (if b = true then u.addLog k l else u).mgrs = u.mgrs := by
      intro b u k l; cases b <;> rfl
    generalize SvelteRender.Motion.startTiming (C.u.cfg _) _ _ _ = tm
    split
    · rw [len_finish]; show (UState.mgrs (MotionU.abortOpt _ _)).length = _; rw [len_abortOpt, e]
    · show (UState.mgrs (MotionU.abortOpt _ _)).length = _; rw [len_abortOpt, e]

theorem len_run (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (d i : Bool) (cp p : Option Nat) :
    (runTransition C S el m c d i cp p).u.mgrs.length = S.u.mgrs.length := by
  have h : (pushRun C S el m c d i cp p).u.mgrs.length = S.u.mgrs.length := by
    show (UState.mgrs (ite _ _ _)).length = _
    split
    · rfl
    · rw [len_deact]
  unfold runTransition
  dsimp only
  split
  · exact h
  · unfold launch
    split
    · exact h
    · split
      · unfold startRun
        split
        · exact h
        · exact (len_start _ _).trans h
      · exact h

theorem transitionIn_len (S : St F) (m : Nat) : (transitionIn C S m).u.mgrs.length = S.u.mgrs.length := by
  unfold transitionIn
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · split
    · unfold resetRun
      split
      · split <;> rfl
      · rfl
    · rfl
  · have h : ∀ (b : Bool) (u : UState F) (o : Option Nat), (if b = true then MotionU.abortOpt u o else u).mgrs.length = u.mgrs.length := by
      intro b u o; cases b
      · rfl
      · exact len_abortOpt u o
    split
    · exact (len_config _ _).trans (h _ _ _)
    · refine (len_setMgr _ _ _).trans ((len_run _ _ _ _ _ _ _ _).trans ((len_config _ _).trans (h _ _ _)))

theorem transitionOut_len (p : Nat) (S : St F) (m : Nat) : (transitionOut C p S m).u.mgrs.length = S.u.mgrs.length := by
  unfold transitionOut
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · exact (len_setMgr _ _ _).trans (by rw [MotionU.Rows091321.decr_mgrs])
  · split
    · exact len_config _ _
    · refine (len_setMgr _ _ _).trans ((len_run _ _ _ _ _ _ _ _).trans (len_config _ _))

theorem animate_len (S : St F) (iid a f t : Nat) : (applyAnimation C S iid a f t).u.mgrs.length = S.u.mgrs.length := by
  have h : (stopAnim S.u iid).mgrs.length = S.u.mgrs.length := by unfold stopAnim; split <;> rfl
  unfold applyAnimation
  dsimp only
  split
  · exact h
  · exact (len_run _ _ _ _ _ _ _ _).trans h

/-! ## PauseTransitions and ResumeTransitions -/

/-- TransitionIn of several managers. -/
theorem inFold : ∀ (ms : List Nat) {S : St F}, I C S S.tasks none → V C S.u S.log S.tasks none none → ms.Nodup →
    (∀ m ∈ ms, m < S.u.mgrs.length) → (∀ m ∈ ms, Rdy b S m) →
    I C (ms.foldl (transitionIn C) S) (ms.foldl (transitionIn C) S).tasks none ∧
    V C (ms.foldl (transitionIn C) S).u (ms.foldl (transitionIn C) S).log (ms.foldl (transitionIn C) S).tasks none none ∧
    Fr S (ms.foldl (transitionIn C) S) (· ∈ ms) ∧ (ms.foldl (transitionIn C) S).effs = S.effs ∧
    (ms.foldl (transitionIn C) S).u.mgrs.length = S.u.mgrs.length
  | [], S, i, v, _, _, _ => ⟨i, v, .refl _ _, rfl, rfl⟩
  | m :: ms, S, i, v, hn, hl, hr => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    obtain ⟨v1, f1, e1⟩ := v.transitionIn i (hr m (List.mem_cons_self ..))
    have i1 := (transitionIn_ok S m i).1
    have n1 := transitionIn_len (C := C) S m
    rw [List.foldl_cons]
    generalize Pkg13Transitions05.transitionIn C S m = S1 at v1 f1 e1 i1 n1
    obtain ⟨i2, v2, f2, e2, n2⟩ := inFold ms i1 v1 hn2 (fun m' h => by rw [n1]; exact hl m' (List.mem_cons_of_mem _ h))
      (fun m' h => f1.keepR (I.Mo i) (I.cps i1) (fun e => hn1 (e ▸ h)) (hl m' (List.mem_cons_of_mem _ h)) (hr m' (List.mem_cons_of_mem _ h)))
    exact ⟨i2, v2, (f1.mono (fun _ e => by rw [e]; exact List.mem_cons_self ..)).trans (f2.mono (fun _ h => List.mem_cons_of_mem _ h)), e2.trans e1, n2.trans n1⟩

/-- TransitionOut of several managers. -/
theorem outFold (p : Nat) : ∀ (ms : List Nat) {S : St F}, I C S S.tasks none → V C S.u S.log S.tasks none none → ms.Nodup → b ≤ S.u.runs.length →
    (∀ m ∈ ms, m < S.u.mgrs.length) →
    I C (ms.foldl (transitionOut C p) S) (ms.foldl (transitionOut C p) S).tasks none ∧
    V C (ms.foldl (transitionOut C p) S).u (ms.foldl (transitionOut C p) S).log (ms.foldl (transitionOut C p) S).tasks none none ∧
    Fr S (ms.foldl (transitionOut C p) S) (· ∈ ms) ∧ (ms.foldl (transitionOut C p) S).effs = S.effs ∧
    (ms.foldl (transitionOut C p) S).u.mgrs.length = S.u.mgrs.length ∧
    ((ms.foldl (transitionOut C p) S).u.failed = false → ∀ m ∈ ms, L b (ms.foldl (transitionOut C p) S).u (ms.foldl (transitionOut C p) S).tasks m)
  | [], S, i, v, _, _, _ => ⟨i, v, .refl _ _, rfl, rfl, fun _ _ h => by cases h⟩
  | m :: ms, S, i, v, hn, hb, hl => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    obtain ⟨v1, f1, e1, l1⟩ := v.transitionOut i (m := m) hb p
    have i1 := (transitionOut_ok p S m i).1
    have n1 := transitionOut_len (C := C) p S m
    rw [List.foldl_cons]
    generalize Pkg13Transitions05.transitionOut C p S m = S1 at v1 f1 e1 i1 n1 l1
    obtain ⟨i2, v2, f2, e2, n2, l2⟩ := outFold p ms i1 v1 hn2 (Nat.le_trans hb f1.rlen) (fun m' h => by rw [n1]; exact hl m' (List.mem_cons_of_mem _ h))
    refine ⟨i2, v2, (f1.mono (fun _ e => by rw [e]; exact List.mem_cons_self ..)).trans (f2.mono (fun _ h => List.mem_cons_of_mem _ h)), e2.trans e1, n2.trans n1,
      fun hf m' h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact f2.keepL (I.Mo i1) (I.cps i2) hn1 (by rw [n1]; exact hl _ (List.mem_cons_self ..)) (l1 (f2.failed hf))
    · exact l2 hf m' h

theorem lvI_mans (kids : List INode) (st : USt) : mansI (lvI kids st) = [] := by cases st <;> simp [lvI, mansI, It.ms]

/-- PauseTransitions of a unit that is shown (sec-pausetransitions). -/
theorem pauseUnit_up {S : St F} (grp : Option Nat) {u : IUnit} (g : Good C b S) (h : Pre b S (itsU [u])) (hon : u.st = .on) :
    Good C b (pauseUnit C grp S u).1 ∧ Up b S (pauseUnit C grp S u).1 (itsU [u]) (itsU [(pauseUnit C grp S u).2]) ∧
      ((pauseUnit C grp S u).1.effs = S.effs ∧ ∀ m ∈ mansI (itsU [(pauseUnit C grp S u).2]), m ∈ mansI (itsU [u])) ∧
      (pauseUnit C grp S u).2.key = u.key := by
  obtain ⟨k, st, g', kids⟩ := u
  cases hon
  have hk : itsU [.mk k .on g' kids] = itsL kids := by simp [itsU, lvI]
  rw [hk] at h ⊢
  have hu2 : (pauseUnit C grp S (.mk k .on g' kids)).2 = .mk k (.leaving S.u.pends.length) grp kids := rfl
  have hk2 : itsU [(pauseUnit C grp S (.mk k .on g' kids)).2] = [.lv kids] ++ itsL kids := by rw [hu2]; simp [itsU, lvI]
  have hm2 : mansI ([It.lv kids] ++ itsL kids) = mansI (itsL kids) := by rw [mansI_append]; simp [mansI, It.ms]
  rw [hk2, hm2]
  generalize hS1 : ({ S with u := { S.u with pends := S.u.pends ++ [⟨(tOfL S.u true kids).length, true, (tOfL S.u true kids).isEmpty, S.u.view⟩] } } : St F) = S1
  have hq : Qu S.u S1.u := by rw [← hS1]; exact .of_eq rfl rfl rfl rfl
  have hs : Rs S.u S1.u (fun _ => False) (fun _ => False) := by rw [← hS1]; refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
  have hr : S1.u.runs = S.u.runs := by rw [← hS1]
  have hm : S1.u.mgrs = S.u.mgrs := by rw [← hS1]
  have hlg : S1.log = S.log := by rw [← hS1]
  have hst : S1.step = S.step := by rw [← hS1]
  have ht : S1.tasks = S.tasks := by rw [← hS1]
  have he : S1.effs = S.effs := by rw [← hS1]
  have i1 : I C S1 S1.tasks none := by rw [ht]; exact (g.i.quiet hq.q hlg hst).1
  have v1 : V C S1.u S1.log S1.tasks none none := by
    rw [ht, hlg]; exact g.v.same hq (I.cps g.i) (fun i w h => ⟨w, by rw [← hr]; exact h, rfl⟩)
  have f1 : Fr S S1 (fun _ => False) := .rs hs (fun _ _ _ h => h.elim) (by rw [ht]; exact fun _ h => h)
  have hlt : ∀ m ∈ tOfL S.u true kids, m < S.u.mgrs.length := fun m hm => h.1.lt (tOfL_sub _ _ _ _ hm)
  obtain ⟨i2, v2, f2, e2, n2, l2⟩ := outFold (C := C) (b := b) S.u.pends.length (tOfL S.u true kids) i1 v1 (tOfL_nodup _ _ _ h.1.1)
    (by rw [hr]; exact g.len) (by rw [hm]; exact hlt)
  have hS2 : (pauseUnit C grp S (.mk k .on g' kids)).1 = (tOfL S.u true kids).foldl (transitionOut C S.u.pends.length) S1 := by rw [← hS1]; rfl
  rw [hS2]
  generalize (tOfL S.u true kids).foldl (transitionOut C S.u.pends.length) S1 = S2 at i2 v2 f2 e2 n2 l2
  have f := (f1.mono (M' := (· ∈ tOfL S.u true kids)) (fun _ h => h.elim)).trans f2
  have he2 : S2.effs = S.effs := e2.trans he
  refine ⟨⟨i2, v2, f.bnd g.bnd (n2.trans (by rw [hm])), Nat.le_trans g.len f.rlen, ?_⟩, ⟨f.mono (fun m hm => tOfL_sub _ _ _ _ hm), ⟨by rw [hm2]; exact h.1.1, ?_⟩,
    fun m hm => .inl (by rw [hm2] at hm; exact hm), fun m hm => .inl (by rw [← he2]; exact hm)⟩, ⟨he2, fun _ h => h⟩, rfl⟩
  · rw [he2]
    exact g.fresh.keep f (fun m hm h' => h.2 m hm (tOfL_sub _ _ _ _ h'))
  · intro it hi
    rcases List.mem_append.mp hi with hi | hi
    · rw [List.mem_singleton.mp hi]
      intro hf m hm'
      rw [f.tOf kids (fun m hm => h.1.lt hm)] at hm'
      exact l2 hf m hm'
    · exact (h.1.keep' f (I.Mo g.i) (I.cps i2) (cl_itsL kids) (fun k hk m hm => tOfL_lv S.u kids true h.1.1 k hk m hm)).2 it hi

/-- ResumeTransitions of a unit that is being removed (sec-resumetransitions). -/
theorem resumeUnit_up {S : St F} {u : IUnit} (g : Good C b S) (h : Pre b S (itsU [u])) (ho : Old b S.u (itsU [u])) :
    Good C b (resumeUnit C S u).1 ∧ Up b S (resumeUnit C S u).1 (itsU [u]) (itsU [(resumeUnit C S u).2]) ∧
      ((resumeUnit C S u).1.effs = S.effs ∧ ∀ m ∈ mansI (itsU [(resumeUnit C S u).2]), m ∈ mansI (itsU [u])) ∧
      (resumeUnit C S u).2.key = u.key ∧ (resumeUnit C S u).2.st = .on ∧ Old b (resumeUnit C S u).1.u (itsU [(resumeUnit C S u).2]) := by
  obtain ⟨k, st, g', kids⟩ := u
  cases st with
  | on => exact ⟨g, .refl h.1, ⟨rfl, fun _ => id⟩, rfl, rfl, ho⟩
  | leaving p =>
    have hk : itsU [.mk k (.leaving p) g' kids] = [.lv kids] ++ itsL kids := by simp [itsU, lvI]
    rw [hk] at h ho ⊢
    have hm2 : mansI ([It.lv kids] ++ itsL kids) = mansI (itsL kids) := by rw [mansI_append]; simp [mansI, It.ms]
    have hk' : itsU [(resumeUnit C S (.mk k (.leaving p) g' kids)).2] = itsL kids := by simp [resumeUnit, itsU, lvI]
    rw [hk', hm2]
    have hti := h.1.right
    generalize hS1 : ({ S with u := S.u.setPend p (fun x => { x with live := false }) } : St F) = S1
    have hq : Qu S.u S1.u := by rw [← hS1]; exact .of_eq rfl rfl rfl rfl
    have hs : Rs S.u S1.u (fun _ => False) (fun _ => False) := by rw [← hS1]; refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
    have hr : S1.u.runs = S.u.runs := by rw [← hS1]; rfl
    have hm : S1.u.mgrs = S.u.mgrs := by rw [← hS1]; rfl
    have hfa : S1.u.failed = S.u.failed := by rw [← hS1]; rfl
    have hlg : S1.log = S.log := by rw [← hS1]
    have hst : S1.step = S.step := by rw [← hS1]
    have ht : S1.tasks = S.tasks := by rw [← hS1]
    have he : S1.effs = S.effs := by rw [← hS1]
    have i1 : I C S1 S1.tasks none := by rw [ht]; exact (g.i.quiet hq.q hlg hst).1
    have v1 : V C S1.u S1.log S1.tasks none none := by
      rw [ht, hlg]; exact g.v.same hq (I.cps g.i) (fun i w h => ⟨w, by rw [← hr]; exact h, rfl⟩)
    have f1 : Fr S S1 (fun _ => False) := .rs hs (fun _ _ _ h => h.elim) (by rw [ht]; exact fun _ h => h)
    have hlt : ∀ m ∈ tOfL S.u true kids, m < S.u.mgrs.length := fun m hm => hti.lt (tOfL_sub _ _ _ _ hm)
    obtain ⟨i2, v2, f2, e2, n2⟩ := inFold (C := C) (b := b) (tOfL S.u true kids) i1 v1 (tOfL_nodup _ _ _ hti.1) (by rw [hm]; exact hlt)
      (fun m hm' => f1.keepR (I.Mo g.i) (I.cps i1) (fun h => h) (hlt m hm') (fun hf y hy => .inr ⟨h.1.2 (.lv kids) (by simp) hf m hm',
        fun o => ho kids (by simp) m hm' y o hy⟩))
    have hS2 : (resumeUnit C S (.mk k (.leaving p) g' kids)).1 = (tOfL S.u true kids).foldl (transitionIn C) S1 := by rw [← hS1]; rfl
    rw [hS2]
    generalize (tOfL S.u true kids).foldl (transitionIn C) S1 = S2 at i2 v2 f2 e2 n2
    have f := (f1.mono (M' := (· ∈ tOfL S.u true kids)) (fun _ h => h.elim)).trans f2
    have he2 : S2.effs = S.effs := e2.trans he
    have lvs := fun k hk m hm => tOfL_lv S.u kids true hti.1 k hk m hm
    refine ⟨⟨i2, v2, f.bnd g.bnd (n2.trans (by rw [hm])), Nat.le_trans g.len f.rlen, ?_⟩, ⟨f.mono (fun m hm => ?_),
      hti.keep' f (I.Mo g.i) (I.cps i2) (cl_itsL kids) lvs, fun m hm => .inl (by rw [hm2]; exact hm), fun m hm => .inl (by rw [← he2]; exact hm)⟩,
      ⟨he2, fun _ h => h⟩, rfl, rfl, ho.right.keep' f (fun m hm => hti.lt hm) (cl_itsL kids) lvs⟩
    · rw [he2]
      exact g.fresh.keep f (fun m hm h' => h.2 m hm (by rw [hm2]; exact tOfL_sub _ _ _ _ h'))
    · rw [hm2]; exact tOfL_sub _ _ _ _ hm

/-! ## Updating the units of a block -/

/-- The units of a block are processed one after the other. `Ef` says that no intro gets scheduled; `pre` and `post` are
    kept by operations on other units. -/
theorem mapU_up {f : St F → IUnit → St F × IUnit} {pre post : St F → IUnit → Prop} (Ef : Prop)
    (kpre : ∀ (S S' : St F) (M : Nat → Prop) u, Fr S S' M → TI b S.u S.tasks (itsU [u]) → (∀ m ∈ mansI (itsU [u]), ¬ M m) → pre S u → pre S' u)
    (kpost : ∀ (S S' : St F) (M : Nat → Prop) u, Fr S S' M → TI b S.u S.tasks (itsU [u]) → (∀ m ∈ mansI (itsU [u]), ¬ M m) → post S u → post S' u)
    (hf : ∀ S u, pre S u → Good C b S → Pre b S (itsU [u]) → Good C b (f S u).1 ∧ Up b S (f S u).1 (itsU [u]) (itsU [(f S u).2]) ∧
      post (f S u).1 (f S u).2 ∧ (Ef → (f S u).1.effs = S.effs ∧ ∀ m ∈ mansI (itsU [(f S u).2]), m ∈ mansI (itsU [u]))) :
    ∀ (us : List IUnit) (S : St F), (∀ u ∈ us, pre S u) → Good C b S → Pre b S (itsU us) →
    Good C b (mapU f S us).1 ∧ Up b S (mapU f S us).1 (itsU us) (itsU (mapU f S us).2) ∧ (∀ u ∈ (mapU f S us).2, post (mapU f S us).1 u) ∧
      (Ef → (mapU f S us).1.effs = S.effs ∧ ∀ m ∈ mansI (itsU (mapU f S us).2), m ∈ mansI (itsU us))
  | [], S, _, g, h => ⟨g, .refl h.1, fun _ h => (by cases h), fun _ => ⟨rfl, fun _ => id⟩⟩
  | u :: us, S, hp, g, h => by
    have mem1 : ∀ v ∈ us, ∀ m ∈ mansI (itsU [v]), m ∈ mansI (itsU us) := by
      intro v hv m hm
      obtain ⟨a, c, rfl⟩ := List.append_of_mem hv
      rw [itsU_append, itsU_cons, mansI_append, mansI_append]
      exact List.mem_append_right _ (List.mem_append_left _ hm)
    have ti1 : ∀ v ∈ us, TI b S.u S.tasks (itsU us) → TI b S.u S.tasks (itsU [v]) := by
      intro v hv ht
      obtain ⟨a, c, rfl⟩ := List.append_of_mem hv
      rw [itsU_append, itsU_cons] at ht
      exact ht.right.left
    rw [itsU_cons u us] at h ⊢
    obtain ⟨g1, u1, p1, e1⟩ := hf S u (hp u (List.mem_cons_self ..)) g h.left
    obtain ⟨g2, u2, p2, e2⟩ := mapU_up Ef kpre kpost hf us (f S u).1 (fun v hv => kpre S _ _ v u1.fr (ti1 v hv h.1.right)
      (fun m hm h' => disj h.1 h' (mem1 v hv m hm)) (hp v (List.mem_cons_of_mem _ hv))) g1 (u1.next g g1 h (cl_itsU _))
    simp only [mapU]
    rw [itsU_cons (f S u).2]
    refine ⟨g2, u1.seq g1 g2 h (cl_itsU _) u2, fun v hv => ?_, fun h => ⟨(e2 h).1.trans (e1 h).1, fun m hm => ?_⟩⟩
    rotate_left
    · rw [mansI_append, List.mem_append] at hm ⊢
      exact hm.imp ((e1 h).2 m) ((e2 h).2 m)
    rcases List.mem_cons.mp hv with rfl | hv
    · refine kpost _ _ _ _ u2.fr u1.ti (fun m hm h' => ?_) p1
      rcases u1.sub m hm with e | e
      · exact disj h.1 e h'
      · have := h.1.right.lt h'; omega
    · exact p2 v hv

/-- Units are created for the new keys. -/
theorem addU_up {create : St F → Val → St F × List INode} {S0 : St F} {us0 : List IUnit}
    (hc : ∀ S k, Good C b S → Good C b (create S k).1 ∧ Up b S (create S k).1 [] (itsL (create S k).2)) (h0 : Pre b S0 (itsU us0)) :
    ∀ (ks : List Val) (S : St F) (us : List IUnit), Good C b S → Up b S0 S (itsU us0) (itsU us) →
    Good C b (addU create S us ks).1 ∧ Up b S0 (addU create S us ks).1 (itsU us0) (itsU (addU create S us ks).2)
  | [], _, _, g, u => ⟨g, u⟩
  | k :: ks, S, us, g, u => by
    unfold addU
    split
    · exact addU_up hc h0 ks S us g u
    · obtain ⟨g1, u1⟩ := hc S k g
      refine addU_up hc h0 ks _ _ g1 ?_
      have h0' : Pre b S0 (itsU us0 ++ []) := by rw [List.append_nil]; exact h0
      have := u.seq g g1 h0' (cl_itsU us) u1
      rw [List.append_nil] at this
      rw [itsU_append]
      simpa [itsU, lvI] using this

/-- The update of a block (sec-updatebranchslot, sec-createeachblock). -/
theorem blockUpd_up {S : St F} {want : List Val} {grp : Option Nat} {create : St F → Val → St F × List INode}
    {upd : St F → Val → List INode → St F × List INode} {us : List IUnit}
    (hc : ∀ S k, Good C b S → Good C b (create S k).1 ∧ Up b S (create S k).1 [] (itsL (create S k).2))
    (hu : ∀ S k ks, Good C b S → Pre b S (itsL ks) → Old b S.u (itsL ks) → Good C b (upd S k ks).1 ∧ Up b S (upd S k ks).1 (itsL ks) (itsL (upd S k ks).2))
    (g : Good C b S) (h : Pre b S (itsU us)) (ho : Old b S.u (itsU us)) :
    Good C b (blockUpd C S want grp create upd us).1 ∧
      Up b S (blockUpd C S want grp create upd us).1 (itsU us) (itsU (blockUpd C S want grp create upd us).2) := by
  have hpre : ∀ {S S1 : St F} {a c : List It}, Good C b S → Pre b S a → Up b S S1 a c → S1.effs = S.effs → Pre b S1 c := by
    intro S S1 a c g h u e
    refine ⟨u.ti, fun m hm h' => ?_⟩
    rw [e] at hm
    rcases u.sub m h' with h1 | h1
    · exact h.2 m hm h1
    · obtain ⟨y, hy, _⟩ := g.fresh m hm
      have := (List.getElem?_eq_some_iff.mp hy).1; omega
  have kold : ∀ (S S' : St F) (M : Nat → Prop) (u : IUnit), Fr S S' M → TI b S.u S.tasks (itsU [u]) → (∀ m ∈ mansI (itsU [u]), ¬ M m) →
      Old b S.u (itsU [u]) → Old b S'.u (itsU [u]) :=
    fun S S' M u f ht hm ho => ho.keep' f (fun m hm => ht.lt hm) (cl_itsU _) (fun k hk m h' => hm m (cl_itsU _ k hk m h'))
  have kw : ∀ (S S' : St F) (M : Nat → Prop) (u : IUnit), Fr S S' M → TI b S.u S.tasks (itsU [u]) → (∀ m ∈ mansI (itsU [u]), ¬ M m) →
      (want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u])) → (want.contains u.key = true → u.st = .on ∧ Old b S'.u (itsU [u])) :=
    fun S S' M u f ht hm h hw => ⟨(h hw).1, kold S S' M u f ht hm (h hw).2⟩
  unfold blockUpd
  dsimp only
  obtain ⟨g1, u1, p1, e1⟩ := mapU_up (C := C) (b := b) (f := fun S u => if want.contains u.key then resumeUnit C S u else (S, u))
    (pre := fun S u => Old b S.u (itsU [u])) (post := fun S u => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u])) True kold kw (fun S u ho g h => by
      split
      · obtain ⟨a, b, c, d, e, f⟩ := resumeUnit_up g h ho
        exact ⟨a, b, fun _ => ⟨e, f⟩, fun _ => c⟩
      · rename_i hn; exact ⟨g, .refl h.1, fun h => absurd h hn, fun _ => ⟨rfl, fun _ => id⟩⟩) us S (fun u hu => by
        obtain ⟨a, c, rfl⟩ := List.append_of_mem hu
        rw [itsU_append, itsU_cons] at ho
        exact ho.right.left) g h
  have h1 := hpre g h u1 (e1 trivial).1
  generalize mapU (fun S u => if want.contains u.key then resumeUnit C S u else (S, u)) S us = r1 at *
  obtain ⟨g2, u2, p2, e2⟩ := mapU_up (C := C) (b := b) (f := fun S u => if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u))
    (pre := fun S u => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u]))
    (post := fun S u => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u])) True kw kw (fun S u hp g h => by
      split
      · exact ⟨g, .refl h.1, hp, fun _ => ⟨rfl, fun _ => id⟩⟩
      · rename_i hn
        split
        · rename_i hon
          obtain ⟨a, b, c, d⟩ := pauseUnit_up grp g h hon
          exact ⟨a, b, fun h => absurd (by rw [← d]; exact h) hn, fun _ => c⟩
        · exact ⟨g, .refl h.1, hp, fun _ => ⟨rfl, fun _ => id⟩⟩) r1.2 r1.1 p1 g1 h1
  have h2 := hpre g1 h1 u2 (e2 trivial).1
  have u12 := u1.trans (fun m hm => by rw [← (e1 trivial).1]; exact hm) (e1 trivial).2 u2
  generalize mapU (fun S u => if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u)) r1.1 r1.2 = r2 at *
  obtain ⟨g3, u3, _, _⟩ := mapU_up (C := C) (b := b) (f := fun S u => if want.contains u.key then
      let q := upd S u.key u.kids
      (q.1, u.withKids q.2)
    else (S, u))
    (pre := fun S u => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u])) (post := fun _ _ => True) False kw (fun _ _ _ _ _ _ _ h => h) (fun S u hp g h => by
      dsimp only
      split
      · rename_i hw
        obtain ⟨hon, ho⟩ := hp hw
        obtain ⟨k, st, g', kids⟩ := u
        cases hon
        have e1 : itsU [.mk k .on g' kids] = itsL kids := by simp [itsU, lvI]
        rw [e1] at h ho ⊢
        obtain ⟨a, b⟩ := hu S k kids g h ho
        refine ⟨a, ?_, trivial, fun h => h.elim⟩
        have : itsU [(IUnit.mk k .on g' kids).withKids (upd S k kids).2] = itsL (upd S k kids).2 := by simp [itsU, lvI, MotionU.IUnit.withKids]
        exact this ▸ b
      · exact ⟨g, .refl h.1, trivial, fun h => h.elim⟩) r2.2 r2.1 p2 g2 h2
  have u123 := u12.trans (fun m hm => by rw [← (e1 trivial).1, ← (e2 trivial).1]; exact hm)
    (fun m hm => (e1 trivial).2 m ((e2 trivial).2 m hm)) u3
  exact addU_up hc h _ _ _ g3 u123

/-! ## New content -/

theorem instL_anims (C : UCtx F) : ∀ (ns : List UNode) (inn : Option Bool) (path : List Nat) (S : UState F),
    (MotionU.instL C S inn path ns).1.anims = S.anims
  | [], inn, path, S => by simp only [MotionU.instL]
  | .el id dirs an td kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_anims C rest, instL_anims C kids]; rfl
  | .ifb id v kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_anims C rest]
    split
    · exact instL_anims C kids _ _ _
    · rfl
  | .keyb id v kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_anims C rest, instL_anims C kids]
  | .each id v body :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_anims C rest]
    have key : ∀ (ks : List Nat) (P : UState F × List IUnit × List Nat),
        (ks.foldl (fun acc k =>
          ((MotionU.instL C acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (MotionU.instL C acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (MotionU.instL C acc.fst (some false) (path ++ [k]) body).2.snd)) P).1.anims = P.1.anims := by
      intro ks
      induction ks with
      | nil => intro P; rfl
      | cons k ks ih => intro P; simp only [List.foldl_cons]; rw [ih]; exact instL_anims C body _ _ _
    exact key _ _
  | .dyn id v dirs td kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_anims C rest]
    split
    · rw [instL_anims C kids]; rfl
    · rfl
  | .later kids :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_anims C rest]
  | .nested :: rest, inn, path, S => by
    simp only [MotionU.instL]
    rw [instL_anims C rest]

theorem New.qu (C : Ctx F) (u : UState F) (inn : Option Bool) (path : List Nat) (t : List UNode) (hb : Bnd u) : Qu u (MotionU.instL C.u u inn path t).1 := by
  have h := instL_new C.u t u inn path hb
  refine ⟨q_instL C u inn path t, fun m y hy => ⟨y, by rw [h.old m (List.getElem?_eq_some_iff.mp hy).1]; exact hy, rfl, rfl, rfl, id⟩, fun m y' hy => ?_,
    fun d hd => by rw [instL_anims] at hd; exact hd⟩
  by_cases hl : m < u.mgrs.length
  · rw [h.old m hl] at hy; exact .inl ⟨y', hy, rfl, rfl, rfl⟩
  · obtain ⟨-, -, -, h1, h2, -⟩ := h.new m y' hy (Nat.not_lt.mp hl); exact .inr ⟨h1, h2⟩

/-- Creating content (sec-instantiatefragment). -/
theorem create_up {S : St F} (g : Good C b S) (inn : Option Bool) (path : List Nat) (t : List UNode) :
    Good C b (create C S inn path t).1 ∧ Up b S (create C S inn path t).1 [] (itsL (create C S inn path t).2) := by
  have h := instL_new C.u t S.u inn path g.bnd
  have q := New.qu C S.u inn path t g.bnd
  have i1 := (Pkg13Transitions05.create_ok (C := C) S inn path t g.i).1
  unfold create at i1 ⊢
  dsimp only at i1 ⊢
  generalize MotionU.instL C.u S.u inn path t = r at h q i1
  obtain ⟨u', l, sch⟩ := r
  dsimp only at h q i1 ⊢
  have f : Fr S ⟨u', S.log, S.step, S.effs ++ sch, S.tasks⟩ (fun _ => False) := by
    refine ⟨h.mlen, h.ilen, Nat.le_of_eq (by rw [h.runs]), fun hf => h.failed.symm.trans hf, fun m y hy =>
      ⟨y, by show u'.mgrs[m]? = _; rw [h.old m (List.getElem?_eq_some_iff.mp hy).1]; exact hy, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩,
      fun m y hy hl => (h.new m y hy hl).1, fun i x hx => ⟨x, by show u'.runs[i]? = _; rw [h.runs]; exact hx, .refl x, fun a b => by rw [a] at b; cases b⟩,
      fun i x hx hi => ?_, fun _ h => h⟩
    have := (List.getElem?_eq_some_iff.mp hx).1
    have : i < u'.runs.length := this
    rw [h.runs] at this; omega
  have hsch : ∀ m ∈ sch, S.u.mgrs.length ≤ m ∧ m < u'.mgrs.length := by
    intro m hm
    obtain ⟨iid, ms, h1, h2⟩ := mem_mansI.mp (h.sch m hm)
    obtain ⟨_, g1, h3⟩ := h.node iid ms h1
    obtain ⟨y, hy, -⟩ := g1.2.1 m h2
    exact ⟨h3 m h2, (List.getElem?_eq_some_iff.mp hy).1⟩
  refine ⟨⟨i1, g.v.same q (I.cps g.i) (fun i w hw => ⟨w, by rw [← h.runs]; exact hw, rfl⟩), g.bnd.next h, by show b ≤ u'.runs.length; rw [h.runs]; exact g.len, fun m hm => ?_⟩,
    ⟨f.mono (fun _ h => h.elim), ⟨h.nd, fun it hi => ?_⟩, fun m hm => ?_, fun m hm => ?_⟩⟩
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨y, hy, a⟩ := g.fresh m hm
      exact ⟨y, by show u'.mgrs[m]? = _; rw [h.old m (List.getElem?_eq_some_iff.mp hy).1]; exact hy, a⟩
    · obtain ⟨a, b⟩ := hsch m hm
      obtain ⟨-, -, -, h1, h2, -⟩ := h.new m _ (List.getElem?_eq_getElem b) a
      exact ⟨_, List.getElem?_eq_getElem b, h1, h2⟩
  · cases it with
    | node iid ms => exact (h.node iid ms hi).2.1
    | lv k => exact absurd hi (h.nolv k)
  · obtain ⟨iid, ms, h1, h2⟩ := mem_mansI.mp hm
    exact .inr ((h.node iid ms h1).2.2 m h2)
  · rcases List.mem_append.mp hm with hm | hm
    · exact .inl hm
    · exact .inr ⟨h.sch m hm, (hsch m hm).1⟩

/-- The animations of an update of an each block (sec-animateeachupdate). -/
theorem animateItems_up {S : St F} (g : Good C b S) (a : Nat) (old ks : List Nat) (us : List IUnit) :
    Good C b (animateItems C S a old ks us) ∧ Fr S (animateItems C S a old ks us) (fun _ => False) ∧ (animateItems C S a old ks us).effs = S.effs := by
  unfold animateItems
  have one : ∀ (S : St F) (iid a f t : Nat), Good C b S → Good C b (applyAnimation C S iid a f t) ∧ Fr S (applyAnimation C S iid a f t) (fun _ => False) ∧
      (applyAnimation C S iid a f t).effs = S.effs := by
    intro S iid a f t g
    obtain ⟨v1, f1, e1⟩ := g.v.animate g.i iid a f t
    refine ⟨⟨(applyAnimation_ok S iid a f t g.i).1, v1, f1.bnd g.bnd (animate_len S iid a f t), Nat.le_trans g.len f1.rlen, ?_⟩, f1, e1⟩
    rw [e1]; exact g.fresh.keep f1 (fun _ _ h => h)
  have key : ∀ (l : List Nat) (S : St F), Good C b S → Good C b (l.foldl (fun S k =>
    if old.contains k then
      match us.find? (fun u => u.key == [k]) with
      | some u => match MotionU.itemEl u.kids with
        | some iid => applyAnimation C S iid a (MotionU.rowTop old k) (MotionU.rowTop ks k)
        | none => S
      | none => S
    else S) S) ∧ Fr S (l.foldl (fun S k =>
    if old.contains k then
      match us.find? (fun u => u.key == [k]) with
      | some u => match MotionU.itemEl u.kids with
        | some iid => applyAnimation C S iid a (MotionU.rowTop old k) (MotionU.rowTop ks k)
        | none => S
      | none => S
    else S) S) (fun _ => False) ∧ (l.foldl (fun S k =>
    if old.contains k then
      match us.find? (fun u => u.key == [k]) with
      | some u => match MotionU.itemEl u.kids with
        | some iid => applyAnimation C S iid a (MotionU.rowTop old k) (MotionU.rowTop ks k)
        | none => S
      | none => S
    else S) S).effs = S.effs := by
    intro l
    induction l with
    | nil => intro S g; exact ⟨g, .refl _ _, rfl⟩
    | cons k l ih =>
      intro S g
      rw [List.foldl_cons]
      have h1 : ∀ S1 : St F, Good C b S1 ∧ Fr S S1 (fun _ => False) ∧ S1.effs = S.effs → _ := fun S1 h => by
        obtain ⟨a1, a2, a3⟩ := ih S1 h.1
        exact And.intro a1 (And.intro (h.2.1.trans a2) (a3.trans h.2.2))
      apply h1
      split
      · split
        · split
          · exact one _ _ _ _ _ g
          · exact ⟨g, .refl _ _, rfl⟩
        · exact ⟨g, .refl _ _, rfl⟩
      · exact ⟨g, .refl _ _, rfl⟩
  exact key ks S g

theorem Good.groups {S : St F} {l : List It} {n : Nat} (g : Good C b S) (h : Pre b S l) (hc : Cl l) (ho : Old b S.u l) :
    Good C b { S with u := { S.u with ngroups := n } } ∧ Up b S { S with u := { S.u with ngroups := n } } l l ∧
      Old b ({ S.u with ngroups := n } : UState F) l := by
  have s : Rs S.u { S.u with ngroups := n } (fun _ => False) (fun _ => False) := by refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
  have f : Fr S { S with u := { S.u with ngroups := n } } (fun _ => False) := .rs s (fun _ _ _ h => h.elim) (fun _ h => h)
  have q : Qu S.u { S.u with ngroups := n } := .of_eq rfl rfl rfl rfl
  have i1 : I C { S with u := { S.u with ngroups := n } } S.tasks none :=
    (g.i.quiet (S' := { S with u := { S.u with ngroups := n } }) q.q rfl rfl).1
  exact ⟨⟨i1, g.v.same q (I.cps g.i) (fun i w h => ⟨w, h, rfl⟩), g.bnd, g.len, g.fresh⟩, ⟨f.mono (fun _ h => h.elim), h.1.keep f (I.Mo g.i) (I.cps i1) hc (fun _ _ h => h), fun _ => .inl, fun _ => .inl⟩,
    ho.keep' f (fun _ hm => h.1.lt hm) hc (fun _ _ _ _ h => h)⟩

/-- The update of the content of a component after a flush wrote variables. -/
theorem updL_up : ∀ (t : List UNode) (S : St F) (path : List Nat) (is : List INode), Good C b S → Pre b S (itsL is) → Old b S.u (itsL is) →
    Good C b (updL C S path t is).1 ∧ Up b S (updL C S path t is).1 (itsL is) (itsL (updL C S path t is).2)
  | [], S, path, is, g, h, _ => by rw [updL]; exact ⟨g, .refl h.1⟩
  | t :: ts, S, path, [], g, h, _ => by
    have : updL C S path (t :: ts) [] = (S, []) := by cases t <;> simp [updL]
    rw [this]; exact ⟨g, .refl h.1⟩
  | t :: ts, S, path, i :: is, g, h, ho => by
    rw [itsL_cons i is] at h ho ⊢
    have fin : ∀ (S1 : St F) (i' : INode), Good C b S1 → Up b S S1 (itsL [i]) (itsL [i']) →
        Good C b (updL C S1 path ts is).1 ∧ Up b S (updL C S1 path ts is).1 (itsL [i] ++ itsL is) (itsL (i' :: (updL C S1 path ts is).2)) := by
      intro S1 i' g1 u1
      obtain ⟨g2, u2⟩ := updL_up ts S1 path is g1 (u1.next g g1 h (cl_itsL _)) (u1.old h (cl_itsL _) ho.right)
      rw [itsL_cons i']
      exact ⟨g2, u1.seq g1 g2 h (cl_itsL _) u2⟩
    have h1 := h.left
    have o1 := ho.left
    have same := fin S i g (.refl h1.1)
    have slot : ∀ (sc : Bool) (us us' : List IUnit) (S1 : St F), i = .slot sc us → Good C b S1 ∧ Up b S S1 (itsU us) (itsU us') →
        Good C b (updL C S1 path ts is).1 ∧ Up b S (updL C S1 path ts is).1 (itsL [i] ++ itsL is) (itsL (.slot sc us' :: (updL C S1 path ts is).2)) := by
      intro sc us us' S1 e hh
      refine fin S1 (.slot sc us') hh.1 ?_
      rw [e]; simp only [itsL, List.append_nil]; exact hh.2
    have slotPre : ∀ {sc us}, i = .slot sc us → Pre b S (itsU us) ∧ Old b S.u (itsU us) := by
      intro sc us e; rw [e] at h1 o1; exact ⟨by simpa [itsL] using h1, by simpa [itsL] using o1⟩
    cases t with
    | el id dirs an td kidsT =>
      cases i with
      | slot sc us => simp only [updL]; exact same
      | el iid ms kids =>
        simp only [updL]
        have e : ∀ k, itsL [.el iid ms k] = [.node iid ms] ++ itsL k := by intro k; simp [itsL]
        have h2 := h1; rw [e] at h2
        have o2 := o1; rw [e] at o2
        have hn : Pre b S (itsL kids) := (Up.refl (S := S) h2.1.left).next g g h2 (cl_itsL _)
        obtain ⟨g2, u2⟩ := updL_up kidsT S path kids g hn o2.right
        refine fin _ (.el iid ms (updL C S path kidsT kids).2) g2 ?_
        rw [e, e]
        exact (Up.refl (S := S) h2.1.left).seq g g2 h2 (Cl.node _ _) u2
    | ifb id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact same
      | slot sc us =>
        simp only [updL]
        exact slot sc us _ _ rfl (blockUpd_up (fun S k g => create_up g (some true) path kidsT)
          (fun S k ks g h ho => updL_up kidsT S path ks g h ho) g (slotPre rfl).1 (slotPre rfl).2)
    | keyb id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact same
      | slot sc us =>
        simp only [updL]
        exact slot sc us _ _ rfl (blockUpd_up (fun S k g => create_up g (some true) (path ++ [k.headD 0]) kidsT)
          (fun S k ks g h ho => updL_up kidsT S (path ++ [k.headD 0]) ks g h ho) g (slotPre rfl).1 (slotPre rfl).2)
    | each id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact same
      | slot sc us =>
        simp only [updL]
        have h0 : Pre b S (itsU us) := (slotPre rfl).1
        obtain ⟨g0, u0, o0⟩ := g.groups (n := S.u.ngroups + 1) h0 (cl_itsU us) (slotPre rfl).2
        obtain ⟨g2, u2⟩ := blockUpd_up (want := (S.u.var v).map (fun k => [k])) (grp := some S.u.ngroups)
          (create := fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT)
          (upd := fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks)
          (fun S k g => create_up g (some true) (path ++ [k.headD 0]) kidsT)
          (fun S k ks g h ho => updL_up kidsT S (path ++ [k.headD 0]) ks g h ho) g0 ⟨u0.ti, h0.2⟩ o0
        have u02 := u0.trans (fun _ h => h) (fun _ h => h) u2
        split
        · obtain ⟨g3, f3, e3⟩ := animateItems_up g2 (_ : Nat) (((S.u.view.lookup v).getD (S.u.var v)).filter (fun k => us.any (fun u => u.st == .on && u.key == [k])))
            (S.u.var v) (blockUpd C { S with u := { S.u with ngroups := S.u.ngroups + 1 } } ((S.u.var v).map (fun k => [k])) (some S.u.ngroups)
              (fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT) (fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks) us).2
          exact slot sc us _ _ rfl ⟨g3, u02.fr.trans (f3.mono (fun _ h => h.elim)), u02.ti.keep f3 (I.Mo g2.i) (I.cps g3.i) (cl_itsU _) (fun _ _ h => h), u02.sub,
            fun m hm => u02.effs m (by rw [← e3]; exact hm)⟩
        · exact slot sc us _ _ rfl ⟨g2, u02⟩
    | dyn id v dirs td kids => cases i <;> simp only [updL] <;> exact same
    | later kids => cases i <;> simp only [updL] <;> exact same
    | nested => cases i <;> simp only [updL] <;> exact same

end SvelteRender.Pkg13Transitions06
