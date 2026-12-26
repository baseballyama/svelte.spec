/-
  Annex D.6 (SvelteRender), work package 13-transitions-07: requests alternate (sec-intros, sec-outros).
  `Kt C R b S l` says of the items `l` of content (`Pkg13Transitions03Tree.lean`) that TransitionOut has been performed
  for every manager that TransitionsOf gives for a unit that is being removed (`c`: its outro replaces [[IntroRun]]), and
  that TransitionIn has been performed for every other one when it was needed (`t`: what TransitionIn ends, `Bd`, holds
  only for the managers of units that are being removed). So the requests of a manager alternate, and every intro has one
  outro at most that replaces it. The update of content keeps this and the invariant `D`.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions07Ops

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions07

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase tOfL tOfU truthy)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions06
open SvelteRender.Pkg13Transitions03 (It itsL itsU lvI mansI mansI_append mem_mansI Own Owns Sw Gn Bnd New Cl cl_itsL cl_itsU tOfL_sub
  tOfL_nodup tOfL_lv tOfL_congr itsU_cons itsU_append itsL_cons instL_new nodup_l nodup_r)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F} {b : Nat} {R : Nat → UDir → Prop}

/-- The entries of the log stay. -/
def Lg (S S' : St F) : Prop := ∀ e ∈ S.log, e ∈ S'.log

theorem Lg.refl (S : St F) : Lg S S := fun _ h => h
theorem Lg.trans {S1 S2 S3 : St F} (h1 : Lg S1 S2) (h2 : Lg S2 S3) : Lg S1 S3 := fun e h => h2 e (h1 e h)
theorem Lg.ext {S S' : St F} (h : Ext S S') : Lg S S' := fun e he => by
  obtain ⟨L, a, -⟩ := h.lg; rw [a]; exact List.mem_append_left _ he
theorem Lg.ok {S S' : St F} (i : I C S S.tasks none) (h : Ok C S S') : Lg S S' := .ext (h i).2

theorem Reset.mono {S S' : St F} (lg : Lg S S') (hr : ∀ (i : Nat) (x : URun F), S.u.runs[i]? = some x → ∃ x', S'.u.runs[i]? = some x' ∧ Idn x x') {o : Nat}
    (h : Reset C S o) : Reset C S' o := by
  obtain ⟨w, hw, a, b⟩ := h
  obtain ⟨w', hw', hid⟩ := hr o w hw
  refine ⟨w', hw', hid.2.2.2.2.2.2 a, fun ht => ?_⟩
  obtain ⟨e, he, h⟩ := b (hid.2.2.2.1 ▸ ht)
  exact ⟨e, lg e he, h⟩

/-- An operation makes no manager bad that it leaves alone. -/
theorem Bad.fr {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) (mi : Mi S.u) (cp : Cps S'.u) {m : Nat} (hm : ¬ M m) (hl : m < S.u.mgrs.length)
    (h : Bad S'.u m) : Bad S.u m := by
  obtain ⟨y', i, r, x', h1, h2, h3, h4⟩ := h
  obtain ⟨y1, a, -, -, -, e⟩ := f.old m _ (List.getElem?_eq_getElem hl)
  rw [h1] at a; cases a
  have hi := (e hm).1 ▸ h2
  obtain ⟨w, hw, a1, a2⟩ := mi m _ i (List.getElem?_eq_getElem hl) hi
  by_cases hr : r < S.u.runs.length
  · obtain ⟨x2, b1, b2, -⟩ := f.run r _ (List.getElem?_eq_getElem hr)
    rw [h3] at b1; cases b1
    exact ⟨_, i, r, _, List.getElem?_eq_getElem hl, hi, List.getElem?_eq_getElem hr, b2.2.2.2.2.1 ▸ h4⟩
  · exfalso
    obtain ⟨-, w2, hw2, c1, c2, -⟩ := cp r x' i h3 h4
    obtain ⟨w3, hw3, hid, -⟩ := f.run i w hw
    rw [hw2] at hw3; cases hw3
    rcases f.nrun r x' h3 (Nat.not_lt.mp hr) with h | ⟨k, h5, h6⟩
    · rw [h] at c2; cases c2
    · rw [hid.2.1, a1, h5] at c1; cases c1; exact hm h6

theorem Bd.fr {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) (lg : Lg S S') (mi : Mi S.u) (cp : Cps S'.u) {m : Nat} (hm : ¬ M m) (hl : m < S.u.mgrs.length)
    (h : Bd C R b S' m) : Bd C R b S m := by
  have fw : ∀ (i : Nat) (x : URun F), S.u.runs[i]? = some x → ∃ x', S'.u.runs[i]? = some x' ∧ Idn x x' := fun i x hx => by
    obtain ⟨x', a, b, -⟩ := f.run i x hx; exact ⟨x', a, b⟩
  obtain ⟨y', hy', h⟩ := h
  obtain ⟨y1, a, -, c, -, e⟩ := f.old m _ (List.getElem?_eq_getElem hl)
  rw [hy'] at a; cases a
  refine ⟨_, List.getElem?_eq_getElem hl, ?_⟩
  rw [← c, ← (e hm).2]
  rcases h with h | ⟨h1, o, h2, h3⟩ | ⟨h1, o, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | h
  · exact .inl (h.fr f mi cp hm hl)
  · exact .inr (.inl ⟨h1, o, h2, fun h => h3 (h.mono lg fw)⟩)
  · refine .inr (.inr (.inl ⟨h1, o, h2, fun r x hx hc => ?_⟩))
    obtain ⟨x', hx', hid⟩ := fw r x hx
    exact h3 r x' hx' (hid.2.2.2.2.1.trans hc)
  · refine .inr (.inr (.inr (.inl ⟨h1, h2, h3, fun r x hx hr hm => ?_⟩)))
    obtain ⟨x', hx', hid⟩ := fw r x hx
    exact hid.2.2.1.symm.trans (h4 r x' hx' hr (hid.2.1.trans hm))
  · exact .inr (.inr (.inr (.inr h)))

/-- Steps that add no run. -/
theorem Bd.sp {S S' : St F} (s : Sp S.u S'.u) (lg : Lg S S') {m : Nat} {y0 : UMgr} (hy0 : S.u.mgrs[m]? = some y0) (h : Bd C R b S' m) : Bd C R b S m := by
  have fw : ∀ (i : Nat) (x : URun F), S.u.runs[i]? = some x → ∃ x', S'.u.runs[i]? = some x' ∧ Idn x x' := fun i x hx => by
    obtain ⟨x', a, b, -⟩ := s.rf i x hx; exact ⟨x', a, b⟩
  obtain ⟨y', hy', h⟩ := h
  rcases s.mb m y' hy' with ⟨y, hy, c, e, -⟩ | ⟨e, -⟩
  rotate_left
  · rw [hy0] at e; cases e
  refine ⟨y, hy, ?_⟩
  rw [← c, ← e]
  rcases h with h | ⟨h1, o, h2, h3⟩ | ⟨h1, o, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | h
  · exact .inl (h.back s)
  · exact .inr (.inl ⟨h1, o, h2, fun h => h3 (h.mono lg fw)⟩)
  · refine .inr (.inr (.inl ⟨h1, o, h2, fun r x hx hc => ?_⟩))
    obtain ⟨x', hx', hid⟩ := fw r x hx
    exact h3 r x' hx' (hid.2.2.2.2.1.trans hc)
  · refine .inr (.inr (.inr (.inl ⟨h1, h2, h3, fun r x hx hr hm => ?_⟩)))
    obtain ⟨x', hx', hid⟩ := fw r x hx
    exact hid.2.2.1.symm.trans (h4 r x' hx' hr (hid.2.1.trans hm))
  · exact .inr (.inr (.inr (.inr h)))

theorem Cv.fr {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) {m : Nat} (hm : ¬ M m) (hl : m < S.u.mgrs.length) (h : Cv S.u m) : Cv S'.u m := by
  intro y' i hy' ho hi
  obtain ⟨y1, a, -, c, -, e⟩ := f.old m _ (List.getElem?_eq_getElem hl)
  rw [hy'] at a; cases a
  obtain ⟨r, x, hx, hc⟩ := h _ i (List.getElem?_eq_getElem hl) (c ▸ ho) ((e hm).1 ▸ hi)
  obtain ⟨x', hx', hid, -⟩ := f.run r x hx
  exact ⟨r, x', hx', hid.2.2.2.2.1.trans hc⟩

theorem Cv.sp {u u' : UState F} (s : Sp u u') {m : Nat} (h : Cv u m) : Cv u' m := by
  intro y' i hy' ho hi
  rcases s.mb m y' hy' with ⟨y, hy, c, -, a, -⟩ | ⟨-, a, -⟩
  · rcases a with a | a
    · obtain ⟨r, x, hx, hc⟩ := h y i hy (c ▸ ho) (a ▸ hi)
      obtain ⟨x', hx', hid, -⟩ := s.rf r x hx
      exact ⟨r, x', hx', hid.2.2.2.2.1.trans hc⟩
    · rw [a] at hi; cases hi
  · rw [a] at hi; cases hi

theorem Has.fr {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) {m : Nat} {d : UDir} (h : Has S.u m d) : Has S'.u m d := by
  obtain ⟨y, a, b⟩ := h
  obtain ⟨y', a', -, b', -⟩ := f.old m y a
  exact ⟨y', a', b'.trans b⟩

/-- See the head of the file. -/
structure Kt (C : Ctx F) (R : Nat → UDir → Prop) (b : Nat) (S : St F) (l : List It) : Prop where
  t : S.u.failed = false → ∀ m ∈ mansI l, Bd C R b S m → ∃ kids, .lv kids ∈ l ∧ m ∈ tOfL S.u true kids
  c : S.u.failed = false → ∀ kids, .lv kids ∈ l → ∀ m ∈ tOfL S.u true kids, Cv S.u m
  r : ∀ m d, R m d → Has S.u m d

theorem Kt.keep {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) (lg : Lg S S') (mi : Mi S.u) (cp : Cps S'.u) {l : List It} (h : Kt C R b S l)
    (ht : ∀ m ∈ mansI l, m < S.u.mgrs.length) (hc : Cl l) (hm : ∀ m ∈ mansI l, ¬ M m) : Kt C R b S' l := by
  have e : ∀ kids, .lv kids ∈ l → tOfL S'.u true kids = tOfL S.u true kids := fun kids hk => f.tOf kids (fun m hm => ht m (hc kids hk m hm))
  refine ⟨fun hf m hml hb => ?_, fun hf kids hk m hm' => ?_, fun m d hr => (h.r m d hr).fr f⟩
  · obtain ⟨kids, hk, h1⟩ := h.t (f.failed hf) m hml (hb.fr f lg mi cp (hm m hml) (ht m hml))
    exact ⟨kids, hk, by rw [e kids hk]; exact h1⟩
  · rw [e kids hk] at hm'
    have hl := hc kids hk m (tOfL_sub _ _ _ _ hm')
    exact (h.c (f.failed hf) kids hk m hm').fr f (hm m hl) (ht m hl)

theorem Kt.left {S : St F} {P : List Task} {a c : List It} (h : Kt C R b S (a ++ c)) (ht : TI b S.u P (a ++ c)) (hc : Cl c) : Kt C R b S a := by
  refine ⟨fun hf m hm hb => ?_, fun hf kids hk => h.c hf kids (List.mem_append_left _ hk), h.r⟩
  obtain ⟨kids, hk, h1⟩ := h.t hf m (by rw [mansI_append]; exact List.mem_append_left _ hm) hb
  rcases List.mem_append.mp hk with hk | hk
  · exact ⟨kids, hk, h1⟩
  · exact (disj ht hm (hc kids hk m (tOfL_sub _ _ _ _ h1))).elim

theorem Kt.right {S : St F} {P : List Task} {a c : List It} (h : Kt C R b S (a ++ c)) (ht : TI b S.u P (a ++ c)) (ha : Cl a) : Kt C R b S c := by
  refine ⟨fun hf m hm hb => ?_, fun hf kids hk => h.c hf kids (List.mem_append_right _ hk), h.r⟩
  obtain ⟨kids, hk, h1⟩ := h.t hf m (by rw [mansI_append]; exact List.mem_append_right _ hm) hb
  rcases List.mem_append.mp hk with hk | hk
  · exact (disj ht (ha kids hk m (tOfL_sub _ _ _ _ h1)) hm).elim
  · exact ⟨kids, hk, h1⟩

theorem Kt.append {S : St F} {a c : List It} (h : Kt C R b S a) (h' : Kt C R b S c) : Kt C R b S (a ++ c) := by
  refine ⟨fun hf m hm hb => ?_, fun hf kids hk => ?_, h.r⟩
  · rw [mansI_append] at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨k, hk, h1⟩ := h.t hf m hm hb; exact ⟨k, List.mem_append_left _ hk, h1⟩
    · obtain ⟨k, hk, h1⟩ := h'.t hf m hm hb; exact ⟨k, List.mem_append_right _ hk, h1⟩
  · rcases List.mem_append.mp hk with hk | hk
    · exact h.c hf kids hk
    · exact h'.c hf kids hk

/-- Both invariants of a part of the content. -/
def J (C : Ctx F) (R : Nat → UDir → Prop) (b : Nat) (S : St F) (l : List It) : Prop := D C S.u none none ∧ Kt C R b S l

theorem ok7_of {S : St F} (g : Good C b S) (d : D C S.u none none) : Ok7 C S := ⟨g.i, g.v, d⟩

theorem alive_of {u : UState F} {P : List Task} {l : List It} (h : TI b u P l) {m : Nat} (hm : m ∈ mansI l) : ∀ y, u.mgrs[m]? = some y → y.alive = true := by
  obtain ⟨iid, ms, h1, h2⟩ := mem_mansI.mp hm
  obtain ⟨y, a, -, c⟩ := (h.2 _ h1).2.1 m h2
  intro y' hy'; rw [a] at hy'; cases hy'; exact c

/-- After the first part has been updated, the second one can be. -/
theorem J.next {S S1 : St F} {a a1 c : List It} (g : Good C b S) (g1 : Good C b S1) (h : Pre b S (a ++ c)) (ha : Cl a) (hc : Cl c) (u : Up b S S1 a a1)
    (lg : Lg S S1) (j : J C R b S (a ++ c)) (d1 : D C S1.u none none) : J C R b S1 c :=
  ⟨d1, (j.2.right h.1 ha).keep u.fr lg (I.Mi g.i) (I.cps g1.i) (fun _ hm => h.1.right.lt hm) hc (fun _ hm h' => disj h.1 h' hm)⟩

/-- Two parts of content are updated one after the other. -/
theorem J.seq {S S1 S2 : St F} {a a1 c c1 : List It} (g1 : Good C b S1) (g2 : Good C b S2) (h : Pre b S (a ++ c)) (ha : Cl a1) (u : Up b S S1 a a1)
    (v : Up b S1 S2 c c1) (lg : Lg S1 S2) (j1 : J C R b S1 a1) (j2 : J C R b S2 c1) : J C R b S2 (a1 ++ c1) := by
  refine ⟨j2.1, Kt.append (j1.2.keep v.fr lg (I.Mi g1.i) (I.cps g2.i) (fun _ hm => u.ti.lt hm) ha (fun m hm h' => ?_)) j2.2⟩
  rcases u.sub m hm with e | e
  · exact disj h.1 e h'
  · have := h.1.right.lt h'; omega

/-! ## PauseTransitions and ResumeTransitions -/

theorem inFold7 : ∀ (ms : List Nat) {S : St F}, Ok7 C S → ms.Nodup → (∀ m ∈ ms, m < S.u.mgrs.length) → (∀ m ∈ ms, Rdy b S m) →
    (∀ m ∈ ms, ∀ y, S.u.mgrs[m]? = some y → y.alive = true) → b ≤ S.u.runs.length →
    D C (ms.foldl (transitionIn C) S).u none none ∧ ((ms.foldl (transitionIn C) S).u.failed = false → ∀ m ∈ ms, ¬ Bd C R b (ms.foldl (transitionIn C) S) m)
  | [], S, k, _, _, _, _, _ => ⟨k.d, fun _ _ h => by cases h⟩
  | m :: ms, S, k, hn, hl, hr, ha, hb => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    obtain ⟨v1, f1, e1⟩ := k.v.transitionIn k.i (hr m (List.mem_cons_self ..))
    have i1 := (transitionIn_ok S m k.i).1
    have n1 := transitionIn_len (C := C) S m
    obtain ⟨d1, b1⟩ := D.transitionIn k (ha m (List.mem_cons_self ..)) R hb (hr m (List.mem_cons_self ..))
    rw [List.foldl_cons]
    generalize Pkg13Transitions05.transitionIn C S m = S1 at v1 f1 e1 i1 n1 d1 b1
    have hr1 := fun m' (h : m' ∈ ms) => f1.keepR (I.Mo k.i) (I.cps i1) (fun e => hn1 (e ▸ h)) (hl m' (List.mem_cons_of_mem _ h)) (hr m' (List.mem_cons_of_mem _ h))
    have hl1 : ∀ m ∈ ms, m < S1.u.mgrs.length := fun m' h => by rw [n1]; exact hl m' (List.mem_cons_of_mem _ h)
    have lg := Lg.ok i1 (foldl_ok _ transitionIn_ok ms S1)
    obtain ⟨i2, -, f2, -, -⟩ := inFold ms i1 v1 hn2 hl1 hr1
    obtain ⟨d2, b2⟩ := inFold7 ms ⟨i1, v1, d1⟩ hn2 hl1 hr1 (fun m' h y hy => by
      obtain ⟨y1, a, -, -, c, -⟩ := f1.old m' _ (List.getElem?_eq_getElem (hl m' (List.mem_cons_of_mem _ h)))
      rw [hy] at a; cases a; rw [c]; exact ha m' (List.mem_cons_of_mem _ h) _ (List.getElem?_eq_getElem _)) (Nat.le_trans hb f1.rlen)
    refine ⟨d2, fun hf m' h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · intro hb
      exact b1 (f2.failed hf) (hb.fr f2 lg (I.Mi i1) (I.cps i2) hn1 (by rw [n1]; exact hl _ (List.mem_cons_self ..)))
    · exact b2 hf m' h

theorem outFold7 (p : Nat) : ∀ (ms : List Nat) {S : St F}, Ok7 C S → ms.Nodup → (∀ m ∈ ms, m < S.u.mgrs.length) →
    (∀ m ∈ ms, ∀ y, S.u.mgrs[m]? = some y → y.alive = true) → (S.u.failed = false → ∀ m ∈ ms, ¬ Bad S.u m) →
    D C (ms.foldl (transitionOut C p) S).u none none ∧ ((ms.foldl (transitionOut C p) S).u.failed = false → ∀ m ∈ ms, Cv (ms.foldl (transitionOut C p) S).u m)
  | [], S, k, _, _, _, _ => ⟨k.d, fun _ _ h => by cases h⟩
  | m :: ms, S, k, hn, hl, ha, hb => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    obtain ⟨v1, f1, e1, -⟩ := k.v.transitionOut k.i (m := m) (b := 0) (Nat.zero_le _) p
    have i1 := (transitionOut_ok p S m k.i).1
    have n1 := transitionOut_len (C := C) p S m
    obtain ⟨d1, c1⟩ := D.transitionOut k p (ha m (List.mem_cons_self ..)) (fun hf => hb hf m (List.mem_cons_self ..))
    rw [List.foldl_cons]
    generalize Pkg13Transitions05.transitionOut C p S m = S1 at v1 f1 e1 i1 n1 d1 c1
    have hl1 : ∀ m ∈ ms, m < S1.u.mgrs.length := fun m' h => by rw [n1]; exact hl m' (List.mem_cons_of_mem _ h)
    obtain ⟨-, -, f2, -, -⟩ := outFold (b := 0) p ms i1 v1 hn2 (Nat.zero_le _) hl1
    obtain ⟨d2, c2⟩ := outFold7 p ms ⟨i1, v1, d1⟩ hn2 hl1 (fun m' h y hy => by
      obtain ⟨y1, a, -, -, c, -⟩ := f1.old m' _ (List.getElem?_eq_getElem (hl m' (List.mem_cons_of_mem _ h)))
      rw [hy] at a; cases a; rw [c]; exact ha m' (List.mem_cons_of_mem _ h) _ (List.getElem?_eq_getElem _))
      (fun hf m' h hb' => hb (f1.failed hf) m' (List.mem_cons_of_mem _ h) (hb'.fr f1 (I.Mi k.i) (I.cps i1) (fun e => hn1 (e ▸ h)) (hl m' (List.mem_cons_of_mem _ h))))
    refine ⟨d2, fun hf m' h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact (c1 (f2.failed hf)).fr f2 hn1 (by rw [n1]; exact hl _ (List.mem_cons_self ..))
    · exact c2 hf m' h

/-- No run replaces the intros of the managers that TransitionsOf gives for a unit that is shown. -/
theorem Kt.good {S : St F} {P : List Task} {kids : List INode} (h : Kt C R b S (itsL kids)) (ht : TI b S.u P (itsL kids)) (hf : S.u.failed = false) :
    ∀ m ∈ tOfL S.u true kids, ¬ Bad S.u m := by
  intro m hm hb
  obtain ⟨y, i, r, x, hy, -⟩ := id hb
  obtain ⟨k, hk, h1⟩ := h.t hf m (tOfL_sub _ _ _ _ hm) ⟨y, hy, .inl hb⟩
  exact tOfL_lv S.u kids true ht.1 k hk m (tOfL_sub _ _ _ _ h1) hm

theorem pauseUnit_7 {S : St F} (grp : Option Nat) {u : IUnit} (g : Good C b S) (h : Pre b S (itsU [u])) (hon : u.st = .on) (j : J C R b S (itsU [u])) :
    J C R b (pauseUnit C grp S u).1 (itsU [(pauseUnit C grp S u).2]) := by
  obtain ⟨g2, u2, -, -⟩ := pauseUnit_up grp g h hon
  have fr2 := u2.fr
  obtain ⟨k, st, g', kids⟩ := u
  cases hon
  have hk : itsU [.mk k .on g' kids] = itsL kids := by simp [itsU, lvI]
  rw [hk] at h j
  have hk2 : itsU [(pauseUnit C grp S (.mk k .on g' kids)).2] = [.lv kids] ++ itsL kids := by
    rw [show (pauseUnit C grp S (.mk k .on g' kids)).2 = .mk k (.leaving S.u.pends.length) grp kids from rfl]; simp [itsU, lvI]
  have hm2 : mansI ([It.lv kids] ++ itsL kids) = mansI (itsL kids) := by rw [mansI_append]; simp [mansI, It.ms]
  rw [hk2]
  have hlt : ∀ m ∈ tOfL S.u true kids, m < S.u.mgrs.length := fun m hm => h.1.lt (tOfL_sub _ _ _ _ hm)
  generalize hS1 : ({ S with u := { S.u with pends := S.u.pends ++ [⟨(tOfL S.u true kids).length, true, (tOfL S.u true kids).isEmpty, S.u.view⟩] } } : St F) = S1
  have hq : Qu S.u S1.u := by rw [← hS1]; exact .of_eq rfl rfl rfl rfl
  have hs : Rs S.u S1.u (fun _ => False) (fun _ => False) := by rw [← hS1]; refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
  have hr : S1.u.runs = S.u.runs := by rw [← hS1]
  have hm : S1.u.mgrs = S.u.mgrs := by rw [← hS1]
  have hfa : S1.u.failed = S.u.failed := by rw [← hS1]
  have hlg : S1.log = S.log := by rw [← hS1]
  have hst : S1.step = S.step := by rw [← hS1]
  have ht : S1.tasks = S.tasks := by rw [← hS1]
  have i1 : I C S1 S1.tasks none := by rw [ht]; exact (g.i.quiet hq.q hlg hst).1
  have v1 : V C S1.u S1.log S1.tasks none none := by
    rw [ht, hlg]; exact g.v.same hq (I.cps g.i) (fun i w h => ⟨w, by rw [← hr]; exact h, rfl⟩)
  have d1 : D C S1.u none none := j.1.of_eq hr hm (by rw [← hS1]) (fun h => by rw [← hfa]; exact h) (I.cps g.i)
  have f1 : Fr S S1 (fun _ => False) := .rs hs (fun _ _ _ h => h.elim) (by rw [ht]; exact fun _ h => h)
  have lg1 : Lg S S1 := fun e h => by rw [hlg]; exact h
  have lg2 := Lg.ok i1 (foldl_ok _ (transitionOut_ok (C := C) S.u.pends.length) (tOfL S.u true kids) S1)
  obtain ⟨d2, c2⟩ := outFold7 (C := C) S.u.pends.length (tOfL S.u true kids) ⟨i1, v1, d1⟩ (tOfL_nodup _ _ _ h.1.1) (by rw [hm]; exact hlt)
    (fun m hm' y hy => alive_of h.1 (tOfL_sub _ _ _ _ hm') y (by rw [← hm]; exact hy))
    (fun hf m hm' ⟨y, i, r, x, a1, a2, a3, a4⟩ => j.2.good h.1 (hfa ▸ hf) m hm' ⟨y, i, r, x, hm ▸ a1, a2, hr ▸ a3, a4⟩)
  obtain ⟨i2, -, f2, -, -⟩ := outFold (C := C) (b := b) S.u.pends.length (tOfL S.u true kids) i1 v1 (tOfL_nodup _ _ _ h.1.1)
    (by rw [hr]; exact g.len) (by rw [hm]; exact hlt)
  have hS2 : (pauseUnit C grp S (.mk k .on g' kids)).1 = (tOfL S.u true kids).foldl (transitionOut C S.u.pends.length) S1 := by rw [← hS1]; rfl
  rw [hS2]
  generalize (tOfL S.u true kids).foldl (transitionOut C S.u.pends.length) S1 = S2 at i2 f2 d2 c2 lg2
  have f := (f1.mono (M' := (· ∈ tOfL S.u true kids)) (fun _ h => h.elim)).trans f2
  have e : ∀ k0, .lv k0 ∈ itsL kids → tOfL S2.u true k0 = tOfL S.u true k0 := fun k0 hk0 => f.tOf k0 (fun m hm => h.1.lt (cl_itsL _ k0 hk0 m hm))
  have e0 := f.tOf kids (fun m hm => h.1.lt hm)
  refine ⟨d2, fun hf m hml hb => ?_, fun hf k0 hk0 m hm' => ?_, fun m d hr => (j.2.r m d hr).fr f⟩
  · rw [hm2] at hml
    by_cases ht : m ∈ tOfL S.u true kids
    · exact ⟨kids, by simp, by rw [e0]; exact ht⟩
    · obtain ⟨k0, hk0, h1⟩ := j.2.t (f.failed hf) m hml (hb.fr f (lg1.trans lg2) (I.Mi g.i) (I.cps i2) ht (h.1.lt hml))
      exact ⟨k0, List.mem_append_right _ hk0, by rw [e k0 hk0]; exact h1⟩
  · rcases List.mem_append.mp hk0 with a | hk0
    · cases List.mem_singleton.mp a
      rw [e0] at hm'; exact c2 hf m hm'
    · rw [e k0 hk0] at hm'
      have hl := cl_itsL _ k0 hk0 m (tOfL_sub _ _ _ _ hm')
      exact (j.2.c (f.failed hf) k0 hk0 m hm').fr f (tOfL_lv S.u kids true h.1.1 k0 hk0 m (tOfL_sub _ _ _ _ hm')) (h.1.lt hl)

theorem resumeUnit_7 {S : St F} {u : IUnit} (g : Good C b S) (h : Pre b S (itsU [u])) (ho : Old b S.u (itsU [u])) (j : J C R b S (itsU [u])) :
    J C R b (resumeUnit C S u).1 (itsU [(resumeUnit C S u).2]) := by
  obtain ⟨k, st, g', kids⟩ := u
  cases st with
  | on => exact j
  | leaving p =>
    have hk : itsU [.mk k (.leaving p) g' kids] = [.lv kids] ++ itsL kids := by simp [itsU, lvI]
    rw [hk] at h ho j
    have hk' : itsU [(resumeUnit C S (.mk k (.leaving p) g' kids)).2] = itsL kids := by simp [resumeUnit, itsU, lvI]
    rw [hk']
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
    have i1 : I C S1 S1.tasks none := by rw [ht]; exact (g.i.quiet hq.q hlg hst).1
    have v1 : V C S1.u S1.log S1.tasks none none := by
      rw [ht, hlg]; exact g.v.same hq (I.cps g.i) (fun i w h => ⟨w, by rw [← hr]; exact h, rfl⟩)
    have d1 : D C S1.u none none := j.1.of_eq hr hm (by rw [← hS1]; rfl) (fun h => by rw [← hfa]; exact h) (I.cps g.i)
    have f1 : Fr S S1 (fun _ => False) := .rs hs (fun _ _ _ h => h.elim) (by rw [ht]; exact fun _ h => h)
    have hlt : ∀ m ∈ tOfL S.u true kids, m < S.u.mgrs.length := fun m hm => hti.lt (tOfL_sub _ _ _ _ hm)
    have hrd : ∀ m ∈ tOfL S.u true kids, Rdy b S1 m :=
      (fun m hm' => f1.keepR (I.Mo g.i) (I.cps i1) (fun h => h) (hlt m hm') (fun hf y hy => .inr ⟨h.1.2 (.lv kids) (by simp) hf m hm',
        fun o => ho kids (by simp) m hm' y o hy⟩))
    obtain ⟨i2, -, f2, -, -⟩ := inFold (C := C) (b := b) (tOfL S.u true kids) i1 v1 (tOfL_nodup _ _ _ hti.1) (by rw [hm]; exact hlt) hrd
    have lg1 : Lg S S1 := fun e h => by rw [hlg]; exact h
    have lg2 := Lg.ok i1 (foldl_ok _ (transitionIn_ok (C := C)) (tOfL S.u true kids) S1)
    obtain ⟨d2, b2⟩ := inFold7 (C := C) (b := b) (R := R) (tOfL S.u true kids) ⟨i1, v1, d1⟩ (tOfL_nodup _ _ _ hti.1) (by rw [hm]; exact hlt) hrd
      (fun m hm' y hy => alive_of hti (tOfL_sub _ _ _ _ hm') y (by rw [← hm]; exact hy)) (by rw [hr]; exact g.len)
    have hS2 : (resumeUnit C S (.mk k (.leaving p) g' kids)).1 = (tOfL S.u true kids).foldl (transitionIn C) S1 := by rw [← hS1]; rfl
    rw [hS2]
    generalize (tOfL S.u true kids).foldl (transitionIn C) S1 = S2 at i2 f2 d2 b2 lg2
    have f := (f1.mono (M' := (· ∈ tOfL S.u true kids)) (fun _ h => h.elim)).trans f2
    have e : ∀ k0, .lv k0 ∈ itsL kids → tOfL S2.u true k0 = tOfL S.u true k0 := fun k0 hk0 => f.tOf k0 (fun m hm => hti.lt (cl_itsL _ k0 hk0 m hm))
    refine ⟨d2, fun hf m hml hb => ?_, fun hf k0 hk0 m hm' => ?_, fun m d hr => (j.2.r m d hr).fr f⟩
    · by_cases ht : m ∈ tOfL S.u true kids
      · exact absurd hb (b2 hf m ht)
      · obtain ⟨k0, hk0, h1⟩ := j.2.t (f.failed hf) m (by rw [mansI_append]; exact List.mem_append_right _ hml) (hb.fr f (lg1.trans lg2) (I.Mi g.i) (I.cps i2) ht (hti.lt hml))
        rcases List.mem_append.mp hk0 with a | hk0
        · cases List.mem_singleton.mp a; exact absurd h1 ht
        · exact ⟨k0, hk0, by rw [e k0 hk0]; exact h1⟩
    · rw [e k0 hk0] at hm'
      have hl := cl_itsL _ k0 hk0 m (tOfL_sub _ _ _ _ hm')
      exact (j.2.c (f.failed hf) k0 (List.mem_append_right _ hk0) m hm').fr f (tOfL_lv S.u kids true hti.1 k0 hk0 m (tOfL_sub _ _ _ _ hm')) (hti.lt hl)

/-! ## Updating the units of a block -/

theorem mapU_7 {f : St F → IUnit → St F × IUnit} {pre post : St F → IUnit → Prop} (Ef : Prop)
    (kpre : ∀ (S S' : St F) (M : Nat → Prop) u, Fr S S' M → TI b S.u S.tasks (itsU [u]) → (∀ m ∈ mansI (itsU [u]), ¬ M m) → pre S u → pre S' u)
    (kpost : ∀ (S S' : St F) (M : Nat → Prop) u, Fr S S' M → TI b S.u S.tasks (itsU [u]) → (∀ m ∈ mansI (itsU [u]), ¬ M m) → post S u → post S' u)
    (hf : ∀ S u, pre S u → Good C b S → Pre b S (itsU [u]) → Good C b (f S u).1 ∧ Up b S (f S u).1 (itsU [u]) (itsU [(f S u).2]) ∧
      post (f S u).1 (f S u).2 ∧ (Ef → (f S u).1.effs = S.effs ∧ ∀ m ∈ mansI (itsU [(f S u).2]), m ∈ mansI (itsU [u])))
    (hok : ∀ S u, Ok C S (f S u).1)
    (h7 : ∀ S u, pre S u → Good C b S → Pre b S (itsU [u]) → J C R b S (itsU [u]) → J C R b (f S u).1 (itsU [(f S u).2])) :
    ∀ (us : List IUnit) (S : St F), (∀ u ∈ us, pre S u) → Good C b S → Pre b S (itsU us) → J C R b S (itsU us) → J C R b (mapU f S us).1 (itsU (mapU f S us).2)
  | [], S, _, _, _, j => j
  | u :: us, S, hp, g, h, j => by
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
    rw [itsU_cons u us] at h j
    obtain ⟨g1, u1, p1, e1⟩ := hf S u (hp u (List.mem_cons_self ..)) g h.left
    have j1 := h7 S u (hp u (List.mem_cons_self ..)) g h.left ⟨j.1, j.2.left h.1 (cl_itsU _)⟩
    have hp1 : ∀ v ∈ us, pre (f S u).1 v := fun v hv => kpre S _ _ v u1.fr (ti1 v hv h.1.right)
      (fun m hm h' => disj h.1 h' (mem1 v hv m hm)) (hp v (List.mem_cons_of_mem _ hv))
    have h1 := u1.next g g1 h (cl_itsU _)
    obtain ⟨g2, u2, -, -⟩ := mapU_up Ef kpre kpost hf us (f S u).1 hp1 g1 h1
    have j2 := mapU_7 Ef kpre kpost hf hok h7 us (f S u).1 hp1 g1 h1 (j.next g g1 h (cl_itsU _) (cl_itsU _) u1 (.ok g.i (hok S u)) j1.1)
    simp only [mapU]
    rw [itsU_cons (f S u).2]
    exact J.seq g1 g2 h (cl_itsU _) u1 u2 (.ok g1.i (mapU_ok f hok us _)) j1 j2

theorem addU_7 {create : St F → Val → St F × List INode} {S0 : St F} {us0 : List IUnit}
    (hc : ∀ S k, Good C b S → Good C b (create S k).1 ∧ Up b S (create S k).1 [] (itsL (create S k).2)) (h0 : Pre b S0 (itsU us0))
    (hok : ∀ S k, Ok C S (create S k).1)
    (h7 : ∀ S k, Good C b S → D C S.u none none → (∀ m d, R m d → Has S.u m d) → J C R b (create S k).1 (itsL (create S k).2)) :
    ∀ (ks : List Val) (S : St F) (us : List IUnit), Good C b S → Up b S0 S (itsU us0) (itsU us) → J C R b S (itsU us) →
    J C R b (addU create S us ks).1 (itsU (addU create S us ks).2)
  | [], _, _, _, _, j => j
  | k :: ks, S, us, g, u, j => by
    unfold addU
    split
    · exact addU_7 hc h0 hok h7 ks S us g u j
    · obtain ⟨g1, u1⟩ := hc S k g
      have h0' : Pre b S0 (itsU us0 ++ []) := by rw [List.append_nil]; exact h0
      have u' := u.seq g g1 h0' (cl_itsU us) u1
      have j' := J.seq g g1 h0' (cl_itsU us) u u1 (.ok g.i (hok S k)) j (h7 S k g j.1 j.2.r)
      rw [List.append_nil] at u'
      refine addU_7 hc h0 hok h7 ks _ _ g1 ?_ ?_
      · rw [itsU_append]; simpa [itsU, lvI] using u'
      · rw [itsU_append]; simpa [itsU, lvI] using j'

/-- The update of a block (sec-updatebranchslot, sec-createeachblock). -/
theorem blockUpd_7 {S : St F} {want : List Val} {grp : Option Nat} {create : St F → Val → St F × List INode}
    {upd : St F → Val → List INode → St F × List INode} {us : List IUnit}
    (hc : ∀ S k, Good C b S → Good C b (create S k).1 ∧ Up b S (create S k).1 [] (itsL (create S k).2))
    (hu : ∀ S k ks, Good C b S → Pre b S (itsL ks) → Old b S.u (itsL ks) → Good C b (upd S k ks).1 ∧ Up b S (upd S k ks).1 (itsL ks) (itsL (upd S k ks).2))
    (okc : ∀ S k, Ok C S (create S k).1) (oku : ∀ S k ks, Ok C S (upd S k ks).1)
    (hc7 : ∀ S k, Good C b S → D C S.u none none → (∀ m d, R m d → Has S.u m d) → J C R b (create S k).1 (itsL (create S k).2))
    (hu7 : ∀ S k ks, Good C b S → Pre b S (itsL ks) → Old b S.u (itsL ks) → J C R b S (itsL ks) → J C R b (upd S k ks).1 (itsL (upd S k ks).2))
    (g : Good C b S) (h : Pre b S (itsU us)) (ho : Old b S.u (itsU us)) (j : J C R b S (itsU us)) :
    J C R b (blockUpd C S want grp create upd us).1 (itsU (blockUpd C S want grp create upd us).2) := by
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
  have F1 : ∀ S u, Old b S.u (itsU [u]) → Good C b S → Pre b S (itsU [u]) →
      Good C b (if want.contains u.key then resumeUnit C S u else (S, u)).1 ∧
      Up b S (if want.contains u.key then resumeUnit C S u else (S, u)).1 (itsU [u]) (itsU [(if want.contains u.key then resumeUnit C S u else (S, u)).2]) ∧
      (want.contains (if want.contains u.key then resumeUnit C S u else (S, u)).2.key = true → (if want.contains u.key then resumeUnit C S u else (S, u)).2.st = .on ∧
        Old b (if want.contains u.key then resumeUnit C S u else (S, u)).1.u (itsU [(if want.contains u.key then resumeUnit C S u else (S, u)).2])) ∧
      (True → (if want.contains u.key then resumeUnit C S u else (S, u)).1.effs = S.effs ∧
        ∀ m ∈ mansI (itsU [(if want.contains u.key then resumeUnit C S u else (S, u)).2]), m ∈ mansI (itsU [u])) := by
    intro S u ho g h
    split
    · obtain ⟨a, b, c, d, e, f⟩ := resumeUnit_up g h ho
      exact ⟨a, b, fun _ => ⟨e, f⟩, fun _ => c⟩
    · rename_i hn; exact ⟨g, .refl h.1, fun h => absurd h hn, fun _ => ⟨rfl, fun _ => id⟩⟩
  have ho1 : ∀ u ∈ us, Old b S.u (itsU [u]) := fun u hu => by
    obtain ⟨a, c, rfl⟩ := List.append_of_mem hu
    rw [itsU_append, itsU_cons] at ho
    exact ho.right.left
  obtain ⟨g1, u1, p1, e1⟩ := mapU_up (C := C) (b := b) (f := fun S u => if want.contains u.key then resumeUnit C S u else (S, u))
    (pre := fun S u => Old b S.u (itsU [u])) (post := fun S u => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u])) True kold kw F1 us S ho1 g h
  have j1 := mapU_7 (C := C) (b := b) (f := fun S u => if want.contains u.key then resumeUnit C S u else (S, u))
    (pre := fun S u => Old b S.u (itsU [u])) (post := fun S u => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u])) True kold kw F1
    (fun S u => by split; exact resumeUnit_ok S u; exact .refl S)
    (fun S u ho g h j => by
      split
      · exact resumeUnit_7 g h ho j
      · exact j) us S ho1 g h j
  have h1 := hpre g h u1 (e1 trivial).1
  generalize mapU (fun S u => if want.contains u.key then resumeUnit C S u else (S, u)) S us = r1 at *
  have F2 : ∀ (S : St F) (u : IUnit), (want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u])) → Good C b S → Pre b S (itsU [u]) →
      Good C b ((fun (S : St F) (u : IUnit) => if want.contains u.key then (S, u) else match u.st with | .on => pauseUnit C grp S u | .leaving _ => (S, u)) S u).1 ∧
      Up b S ((fun (S : St F) (u : IUnit) => if want.contains u.key then (S, u) else match u.st with | .on => pauseUnit C grp S u | .leaving _ => (S, u)) S u).1 (itsU [u])
        (itsU [((fun (S : St F) (u : IUnit) => if want.contains u.key then (S, u) else match u.st with | .on => pauseUnit C grp S u | .leaving _ => (S, u)) S u).2]) ∧
      (fun (S : St F) (u : IUnit) => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u]))
        ((fun (S : St F) (u : IUnit) => if want.contains u.key then (S, u) else match u.st with | .on => pauseUnit C grp S u | .leaving _ => (S, u)) S u).1
        ((fun (S : St F) (u : IUnit) => if want.contains u.key then (S, u) else match u.st with | .on => pauseUnit C grp S u | .leaving _ => (S, u)) S u).2 ∧
      (True → ((fun (S : St F) (u : IUnit) => if want.contains u.key then (S, u) else match u.st with | .on => pauseUnit C grp S u | .leaving _ => (S, u)) S u).1.effs = S.effs ∧
        ∀ m ∈ mansI (itsU [((fun (S : St F) (u : IUnit) => if want.contains u.key then (S, u) else match u.st with | .on => pauseUnit C grp S u | .leaving _ => (S, u)) S u).2]),
          m ∈ mansI (itsU [u])) := by
    intro S u hp g h
    dsimp only
    split
    · exact ⟨g, .refl h.1, hp, fun _ => ⟨rfl, fun _ => id⟩⟩
    · rename_i hn
      split
      · rename_i hon
        obtain ⟨a, b, c, d⟩ := pauseUnit_up grp g h hon
        exact ⟨a, b, fun h => absurd (by rw [← d]; exact h) hn, fun _ => c⟩
      · exact ⟨g, .refl h.1, hp, fun _ => ⟨rfl, fun _ => id⟩⟩
  obtain ⟨g2, u2, p2, e2⟩ := mapU_up (C := C) (b := b) (f := fun S u => if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u))
    (pre := fun S u => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u]))
    (post := fun S u => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u])) True kw kw F2 r1.2 r1.1 p1 g1 h1
  have j2 := mapU_7 (C := C) (b := b) (f := fun S u => if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u))
    (pre := fun S u => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u]))
    (post := fun S u => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u])) True kw kw F2 (fun S u => by
      split
      · exact .refl S
      · split
        · exact pauseUnit_ok grp S u
        · exact .refl S) (fun S u _ g h j => by
      split
      · exact j
      · split
        · rename_i hon; exact pauseUnit_7 grp g h hon j
        · exact j) r1.2 r1.1 p1 g1 h1 j1
  have h2 := hpre g1 h1 u2 (e2 trivial).1
  have u12 := u1.trans (fun m hm => by rw [← (e1 trivial).1]; exact hm) (e1 trivial).2 u2
  generalize mapU (fun S u => if want.contains u.key then (S, u) else match u.st with
      | .on => pauseUnit C grp S u
      | .leaving _ => (S, u)) r1.1 r1.2 = r2 at *
  have F3 : ∀ (S : St F) (u : IUnit), (want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u])) → Good C b S → Pre b S (itsU [u]) →
      Good C b ((fun (S : St F) (u : IUnit) => if want.contains u.key then let q := upd S u.key u.kids; (q.1, u.withKids q.2) else (S, u)) S u).1 ∧
      Up b S ((fun (S : St F) (u : IUnit) => if want.contains u.key then let q := upd S u.key u.kids; (q.1, u.withKids q.2) else (S, u)) S u).1 (itsU [u])
        (itsU [((fun (S : St F) (u : IUnit) => if want.contains u.key then let q := upd S u.key u.kids; (q.1, u.withKids q.2) else (S, u)) S u).2]) ∧
      True ∧ (False → ((fun (S : St F) (u : IUnit) => if want.contains u.key then let q := upd S u.key u.kids; (q.1, u.withKids q.2) else (S, u)) S u).1.effs = S.effs ∧
        ∀ m ∈ mansI (itsU [((fun (S : St F) (u : IUnit) => if want.contains u.key then let q := upd S u.key u.kids; (q.1, u.withKids q.2) else (S, u)) S u).2]),
          m ∈ mansI (itsU [u])) := by
    intro S u hp g h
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
    · exact ⟨g, .refl h.1, trivial, fun h => h.elim⟩
  have k3 : ∀ (S S' : St F) (M : Nat → Prop) (u : IUnit), Fr S S' M → TI b S.u S.tasks (itsU [u]) → (∀ m ∈ mansI (itsU [u]), ¬ M m) → (fun (_ : St F) (_ : IUnit) => True) S u →
      (fun (_ : St F) (_ : IUnit) => True) S' u := fun _ _ _ _ _ _ _ h => h
  obtain ⟨g3, u3, _, _⟩ := mapU_up (C := C) (b := b) (f := fun S u => if want.contains u.key then
      let q := upd S u.key u.kids
      (q.1, u.withKids q.2)
    else (S, u))
    (pre := fun S u => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u])) (post := fun _ _ => True) False kw k3 F3 r2.2 r2.1 p2 g2 h2
  have j3 := mapU_7 (C := C) (b := b) (f := fun S u => if want.contains u.key then
      let q := upd S u.key u.kids
      (q.1, u.withKids q.2)
    else (S, u))
    (pre := fun S u => want.contains u.key = true → u.st = .on ∧ Old b S.u (itsU [u])) (post := fun _ _ => True) False kw k3 F3 (fun S u => by
      split
      · exact oku S u.key u.kids
      · exact .refl S) (fun S u hp g h j => by
      dsimp only
      split
      · rename_i hw
        obtain ⟨hon, ho⟩ := hp hw
        obtain ⟨k, st, g', kids⟩ := u
        cases hon
        have e1 : itsU [.mk k .on g' kids] = itsL kids := by simp [itsU, lvI]
        rw [e1] at h ho j
        have : itsU [(IUnit.mk k .on g' kids).withKids (upd S k kids).2] = itsL (upd S k kids).2 := by simp [itsU, lvI, MotionU.IUnit.withKids]
        exact this ▸ hu7 S k kids g h ho j
      · exact j) r2.2 r2.1 p2 g2 h2 j2
  have u123 := u12.trans (fun m hm => by rw [← (e1 trivial).1, ← (e2 trivial).1]; exact hm)
    (fun m hm => (e1 trivial).2 m ((e2 trivial).2 m hm)) u3
  exact addU_7 hc h okc hc7 _ _ _ g3 u123 j3

/-! ## New content -/

theorem create_7 {S : St F} (g : Good C b S) (d : D C S.u none none) (hR : ∀ m d, R m d → Has S.u m d) (inn : Option Bool) (path : List Nat) (t : List UNode) :
    J C R b (create C S inn path t).1 (itsL (create C S inn path t).2) := by
  have h := instL_new C.u t S.u inn path g.bnd
  have an := instL_anims C.u t inn path S.u
  unfold create
  dsimp only
  generalize MotionU.instL C.u S.u inn path t = r at h an
  obtain ⟨u', l, sch⟩ := r
  dsimp only at h an ⊢
  have old : ∀ (m : Nat) (y : UMgr), S.u.mgrs[m]? = some y → u'.mgrs[m]? = some y := fun m y hy => by
    rw [h.old m (List.getElem?_eq_some_iff.mp hy).1]; exact hy
  have s : Sp S.u u' := by
    refine ⟨by rw [h.runs], fun i x hx => ⟨x, by rw [h.runs]; exact hx, .refl x, .inl rfl⟩, fun m y hy => ?_, fun m y hy => ⟨y, old m y hy, rfl⟩,
      fun d hd => by rw [an] at hd; exact hd, fun hf => h.failed.symm.trans hf⟩
    by_cases hl : m < S.u.mgrs.length
    · rw [h.old m hl] at hy; exact .inl ⟨y, hy, rfl, rfl, .inl rfl, id⟩
    · obtain ⟨-, -, -, h1, h2, -⟩ := h.new m y hy (Nat.not_lt.mp hl)
      exact .inr ⟨List.getElem?_eq_none (Nat.not_lt.mp hl), h1, h2⟩
  refine ⟨d.same s (I.cps g.i) (New.of_runs h.runs) (fun m y y' h1 h2 h3 => ?_) (fun m y y' h1 h2 => ?_), fun _ m hm hb => ?_, fun _ k hk => absurd hk (h.nolv k),
    fun m d hr => by obtain ⟨y, a, b⟩ := hR m d hr; exact ⟨y, (old m y a), b⟩⟩
  · rw [old m y h1] at h2; cases h2; exact h3
  · rw [old m y h1] at h2; cases h2; rfl
  · exfalso
    obtain ⟨iid, ms, h1, h2⟩ := mem_mansI.mp hm
    have hge := (h.node iid ms h1).2.2 m h2
    have non : ∀ y, u'.mgrs[m]? = some y → y.introRun = none ∧ y.outroRun = none := by
      intro y hy
      obtain ⟨-, -, -, h3, h4, -⟩ := h.new m y hy hge
      exact ⟨h3, h4⟩
    obtain ⟨y0, a0, ⟨y, i, r, x, a1, a2, -⟩ | ⟨-, o, a1, -⟩ | ⟨-, o, a1, -⟩ | ⟨-, -, a1, -⟩ | ⟨a1, -⟩⟩ := hb
    · rw [(non y a1).1] at a2; cases a2
    · rw [(non y0 a0).2] at a1; cases a1
    · rw [(non y0 a0).2] at a1; cases a1
    · obtain ⟨y, a, -⟩ := hR m _ a1; have := (List.getElem?_eq_some_iff.mp a).1; omega
    · obtain ⟨y, a, -⟩ := hR m _ a1; have := (List.getElem?_eq_some_iff.mp a).1; omega

theorem animateItems_7 {S : St F} (g : Good C b S) (d : D C S.u none none) (a : Nat) (old ks : List Nat) (us : List IUnit) :
    D C (animateItems C S a old ks us).u none none := by
  unfold animateItems
  have one : ∀ (S : St F) (iid a f t : Nat), Good C b S → D C S.u none none →
      Good C b (applyAnimation C S iid a f t) ∧ D C (applyAnimation C S iid a f t).u none none := by
    intro S iid a f t g d
    obtain ⟨v1, f1, e1⟩ := g.v.animate g.i iid a f t
    refine ⟨⟨(applyAnimation_ok S iid a f t g.i).1, v1, f1.bnd g.bnd (animate_len S iid a f t), Nat.le_trans g.len f1.rlen, ?_⟩, D.animate (ok7_of g d) iid a f t⟩
    rw [e1]; exact g.fresh.keep f1 (fun _ _ h => h)
  have key : ∀ (l : List Nat) (S : St F), Good C b S → D C S.u none none → D C (l.foldl (fun S k =>
    if old.contains k then
      match us.find? (fun u => u.key == [k]) with
      | some u => match MotionU.itemEl u.kids with
        | some iid => applyAnimation C S iid a (MotionU.rowTop old k) (MotionU.rowTop ks k)
        | none => S
      | none => S
    else S) S).u none none := by
    intro l
    induction l with
    | nil => intro S _ d; exact d
    | cons k l ih =>
      intro S g d
      rw [List.foldl_cons]
      have h1 : ∀ S1 : St F, Good C b S1 ∧ D C S1.u none none → _ := fun S1 h => ih S1 h.1 h.2
      apply h1
      split
      · split
        · split
          · exact one _ _ _ _ _ g d
          · exact ⟨g, d⟩
        · exact ⟨g, d⟩
      · exact ⟨g, d⟩
  exact key ks S g d

/-- The update of the content of a component after a flush wrote variables. -/
theorem updL_7 : ∀ (t : List UNode) (S : St F) (path : List Nat) (is : List INode), Good C b S → Pre b S (itsL is) → Old b S.u (itsL is) → J C R b S (itsL is) →
    J C R b (updL C S path t is).1 (itsL (updL C S path t is).2)
  | [], S, path, is, g, h, _, j => by rw [updL]; exact j
  | t :: ts, S, path, [], g, h, _, j => by
    have : updL C S path (t :: ts) [] = (S, []) := by cases t <;> simp [updL]
    rw [this]; exact j
  | t :: ts, S, path, i :: is, g, h, ho, j => by
    rw [itsL_cons i is] at h ho j
    have fin : ∀ (S1 : St F) (i' : INode), Good C b S1 → Up b S S1 (itsL [i]) (itsL [i']) → Lg S S1 → J C R b S1 (itsL [i']) →
        J C R b (updL C S1 path ts is).1 (itsL (i' :: (updL C S1 path ts is).2)) := by
      intro S1 i' g1 u1 lg1 j1
      have h1 := u1.next g g1 h (cl_itsL _)
      have o1 := u1.old h (cl_itsL _) ho.right
      obtain ⟨g2, u2⟩ := updL_up ts S1 path is g1 h1 o1
      have j2 := updL_7 ts S1 path is g1 h1 o1 (j.next g g1 h (cl_itsL _) (cl_itsL _) u1 lg1 j1.1)
      rw [itsL_cons i']
      exact J.seq g1 g2 h (cl_itsL _) u1 u2 (.ok g1.i (updL_ok ts path is S1)) j1 j2
    have h1 := h.left
    have o1 := ho.left
    have jl : J C R b S (itsL [i]) := ⟨j.1, j.2.left h.1 (cl_itsL _)⟩
    have same := fin S i g (.refl h1.1) (.refl S) jl
    have slot : ∀ (sc : Bool) (us us' : List IUnit) (S1 : St F), i = .slot sc us → Good C b S1 ∧ Up b S S1 (itsU us) (itsU us') → Lg S S1 → J C R b S1 (itsU us') →
        J C R b (updL C S1 path ts is).1 (itsL (.slot sc us' :: (updL C S1 path ts is).2)) := by
      intro sc us us' S1 e hh lg jj
      refine fin S1 (.slot sc us') hh.1 ?_ lg ?_
      · rw [e]; simp only [itsL, List.append_nil]; exact hh.2
      · simp only [itsL, List.append_nil]; exact jj
    have slotPre : ∀ {sc us}, i = .slot sc us → Pre b S (itsU us) ∧ Old b S.u (itsU us) ∧ J C R b S (itsU us) := by
      intro sc us e; rw [e] at h1 o1 jl; exact ⟨by simpa [itsL] using h1, by simpa [itsL] using o1, by simpa [itsL] using jl⟩
    cases t with
    | el id dirs an td kidsT =>
      cases i with
      | slot sc us => simp only [updL]; exact same
      | el iid ms kids =>
        simp only [updL]
        have e : ∀ k, itsL [.el iid ms k] = [.node iid ms] ++ itsL k := by intro k; simp [itsL]
        have h2 := h1; rw [e] at h2
        have o2 := o1; rw [e] at o2
        have jj := jl; rw [e] at jj
        have hn : Pre b S (itsL kids) := (Up.refl (S := S) h2.1.left).next g g h2 (cl_itsL _)
        obtain ⟨g2, u2⟩ := updL_up kidsT S path kids g hn o2.right
        have jn : J C R b S (itsL kids) := ⟨jj.1, jj.2.right h2.1 (Cl.node _ _)⟩
        have j2 := updL_7 kidsT S path kids g hn o2.right jn
        refine fin _ (.el iid ms (updL C S path kidsT kids).2) g2 ?_ (.ok g.i (updL_ok kidsT path kids S)) ?_
        · rw [e, e]
          exact (Up.refl (S := S) h2.1.left).seq g g2 h2 (Cl.node _ _) u2
        · rw [e]
          exact J.seq g g2 h2 (Cl.node _ _) (Up.refl (S := S) h2.1.left) u2 (.ok g.i (updL_ok kidsT path kids S)) ⟨jj.1, jj.2.left h2.1 (cl_itsL _)⟩ j2
    | ifb id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact same
      | slot sc us =>
        simp only [updL]
        exact slot sc us _ _ rfl (blockUpd_up (fun S k g => create_up g (some true) path kidsT)
          (fun S k ks g h ho => updL_up kidsT S path ks g h ho) g (slotPre rfl).1 (slotPre rfl).2.1)
          (.ok g.i (blockUpd_ok S _ _ _ _ us (fun S k => create_ok S _ _ _) (fun S k ks => updL_ok kidsT _ ks S)))
          (blockUpd_7 (fun S k g => create_up g (some true) path kidsT) (fun S k ks g h ho => updL_up kidsT S path ks g h ho)
            (fun S k => create_ok S _ _ _) (fun S k ks => updL_ok kidsT _ ks S) (fun S k g d hR => create_7 g d hR (some true) path kidsT) (fun S k ks g h ho j => updL_7 kidsT S path ks g h ho j) g (slotPre rfl).1 (slotPre rfl).2.1 (slotPre rfl).2.2)
    | keyb id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact same
      | slot sc us =>
        simp only [updL]
        exact slot sc us _ _ rfl (blockUpd_up (fun S k g => create_up g (some true) (path ++ [k.headD 0]) kidsT)
          (fun S k ks g h ho => updL_up kidsT S (path ++ [k.headD 0]) ks g h ho) g (slotPre rfl).1 (slotPre rfl).2.1)
          (.ok g.i (blockUpd_ok S _ _ _ _ us (fun S k => create_ok S _ _ _) (fun S k ks => updL_ok kidsT _ ks S)))
          (blockUpd_7 (fun S k g => create_up g (some true) (path ++ [k.headD 0]) kidsT) (fun S k ks g h ho => updL_up kidsT S (path ++ [k.headD 0]) ks g h ho)
            (fun S k => create_ok S _ _ _) (fun S k ks => updL_ok kidsT _ ks S) (fun S k g d hR => create_7 g d hR (some true) (path ++ [k.headD 0]) kidsT) (fun S k ks g h ho j => updL_7 kidsT S (path ++ [k.headD 0]) ks g h ho j)
            g (slotPre rfl).1 (slotPre rfl).2.1 (slotPre rfl).2.2)
    | each id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact same
      | slot sc us =>
        simp only [updL]
        have h0 : Pre b S (itsU us) := (slotPre rfl).1
        obtain ⟨g0, u0, o0⟩ := g.groups (n := S.u.ngroups + 1) h0 (cl_itsU us) (slotPre rfl).2.1
        have j0 : J C R b { S with u := { S.u with ngroups := S.u.ngroups + 1 } } (itsU us) :=
          ⟨(slotPre rfl).2.2.1.of_eq rfl rfl rfl (fun h => h) (I.cps g.i), fun hf m hm hb => by
            obtain ⟨k, hk, h1⟩ := (slotPre rfl).2.2.2.t hf m hm hb
            exact ⟨k, hk, by rw [u0.fr.tOf k (fun m hm => h0.1.lt (cl_itsU _ k hk m hm))]; exact h1⟩, fun hf k hk m hm => by
            rw [u0.fr.tOf k (fun m hm => h0.1.lt (cl_itsU _ k hk m hm))] at hm
            exact (slotPre rfl).2.2.2.c hf k hk m hm, (slotPre rfl).2.2.2.r⟩
        obtain ⟨g2, u2⟩ := blockUpd_up (want := (S.u.var v).map (fun k => [k])) (grp := some S.u.ngroups)
          (create := fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT)
          (upd := fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks)
          (fun S k g => create_up g (some true) (path ++ [k.headD 0]) kidsT)
          (fun S k ks g h ho => updL_up kidsT S (path ++ [k.headD 0]) ks g h ho) g0 ⟨u0.ti, h0.2⟩ o0
        have j2 := blockUpd_7 (want := (S.u.var v).map (fun k => [k])) (grp := some S.u.ngroups)
          (create := fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT)
          (upd := fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks)
          (fun S k g => create_up g (some true) (path ++ [k.headD 0]) kidsT)
          (fun S k ks g h ho => updL_up kidsT S (path ++ [k.headD 0]) ks g h ho)
          (fun S k => create_ok S _ _ _) (fun S k ks => updL_ok kidsT _ ks S) (fun S k g d hR => create_7 g d hR (some true) (path ++ [k.headD 0]) kidsT) (fun S k ks g h ho j => updL_7 kidsT S (path ++ [k.headD 0]) ks g h ho j) g0 ⟨u0.ti, h0.2⟩ o0 j0
        have lg2 := Lg.ok g0.i (blockUpd_ok _ ((S.u.var v).map (fun k => [k])) (some S.u.ngroups) _ _ us (fun S k => create_ok S (some true) (path ++ [k.headD 0]) kidsT) (fun S k ks => updL_ok kidsT (path ++ [k.headD 0]) ks S))
        have u02 := u0.trans (fun _ h => h) (fun _ h => h) u2
        split
        · rename_i an _
          obtain ⟨g3, f3, e3⟩ := animateItems_up g2 an (((S.u.view.lookup v).getD (S.u.var v)).filter (fun k => us.any (fun u => u.st == .on && u.key == [k])))
            (S.u.var v) (blockUpd C { S with u := { S.u with ngroups := S.u.ngroups + 1 } } ((S.u.var v).map (fun k => [k])) (some S.u.ngroups)
              (fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT) (fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks) us).2
          have d3 := animateItems_7 g2 j2.1 an (((S.u.view.lookup v).getD (S.u.var v)).filter (fun k => us.any (fun u => u.st == .on && u.key == [k])))
            (S.u.var v) (blockUpd C { S with u := { S.u with ngroups := S.u.ngroups + 1 } } ((S.u.var v).map (fun k => [k])) (some S.u.ngroups)
              (fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT) (fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks) us).2
          exact slot sc us _ _ rfl ⟨g3, u02.fr.trans (f3.mono (fun _ h => h.elim)), u02.ti.keep f3 (I.Mo g2.i) (I.cps g3.i) (cl_itsU _) (fun _ _ h => h), u02.sub,
            fun m hm => u02.effs m (by rw [← e3]; exact hm)⟩
            (fun e h => Lg.trans lg2 (.ok g2.i (animateItems_ok _ _ _ _ _)) e h)
            ⟨d3, j2.2.keep f3 (.ok g2.i (animateItems_ok _ _ _ _ _)) (I.Mi g2.i) (I.cps g3.i) (fun _ hm => u02.ti.lt hm) (cl_itsU _) (fun _ _ h => h)⟩
        · exact slot sc us _ _ rfl ⟨g2, u02⟩ (fun e h => lg2 e h) j2
    | dyn id v dirs td kids => cases i <;> simp only [updL] <;> exact same
    | later kids => cases i <;> simp only [updL] <;> exact same
    | nested => cases i <;> simp only [updL] <;> exact same

end SvelteRender.Pkg13Transitions07
