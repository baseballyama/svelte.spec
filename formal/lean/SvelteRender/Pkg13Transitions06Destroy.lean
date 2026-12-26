/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: the destruction of content (sec-destroyeffect) keeps the
  invariant of the runs, and aborts only intros and the outros of the destroyed managers.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions06Ops
import SvelteRender.Pkg13Transitions03Sweep

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions06

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase tOfL tOfU)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions03 (It itsL itsU lvI mansI mansI_append Own Owns Sw Gn Bnd New Cl cl_itsL cl_itsU)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-- The invariant of the runs with what it needs about counterparts and managers. -/
structure W (C : Ctx F) (u : UState F) (log : List (Ent F)) (P : List Task) (ex : Option Nat) : Prop where
  v : V C u log P ex none
  cp : Cps u
  mi : Mi u
  mo : Mo u

theorem Qu.cps {u u' : UState F} (q : Qu u u') (h : Cps u) : Cps u' := by
  intro r x' c hx' hc
  obtain ⟨x, hx, hi, -⟩ := q.q.rg r x' hx'
  obtain ⟨a, w, hw, b, d, e⟩ := h r x c hx (hi.2.2.2.2.1 ▸ hc)
  obtain ⟨w', hw', hi', -⟩ := q.q.fwd hw
  exact ⟨a, w', hw', by rw [hi'.2.1, b, hi.2.1], by rw [hi.2.1]; exact d, by rw [hi'.2.2.1, e, hi.2.2.1]⟩

theorem Qu.mi {u u' : UState F} (q : Qu u u') (h : Mi u) : Mi u' := by
  intro m y' i hy' hi
  rcases q.mb m y' hy' with ⟨y, hy, a, -⟩ | ⟨a, -⟩
  · obtain ⟨w, hw, b, c⟩ := h m y i hy (a ▸ hi)
    obtain ⟨w', hw', hid, -⟩ := q.q.fwd hw
    exact ⟨w', hw', hid.2.1.trans b, hid.2.2.1.trans c⟩
  · rw [a] at hi; cases hi

theorem Qu.mo {u u' : UState F} (q : Qu u u') (h : Mo u) : Mo u' := by
  intro m y' i hy' hi
  rcases q.mb m y' hy' with ⟨y, hy, -, a, -⟩ | ⟨-, a⟩
  · obtain ⟨w, hw, b, c⟩ := h m y i hy (a ▸ hi)
    obtain ⟨w', hw', hid, -⟩ := q.q.fwd hw
    exact ⟨w', hw', hid.2.1.trans b, hid.2.2.1.trans c⟩
  · rw [a] at hi; cases hi

/-- Only intros and the outros of the managers in `D` are aborted. -/
def Ab (u u' : UState F) (D : Nat → Prop) : Prop := ∀ (c : Nat) (w w' : URun F), u.runs[c]? = some w → u'.runs[c]? = some w' →
  w.aborted = false → w'.aborted = true → w.intro = true ∨ ∃ m, w.mgr = some m ∧ D m

theorem Ab.trans {u1 u2 u3 : UState F} {D : Nat → Prop} (q1 : Qu u1 u2) (h1 : Ab u1 u2 D) (h2 : Ab u2 u3 D) : Ab u1 u3 D := by
  intro c w w3 hw hw3 a b
  obtain ⟨w2, hw2, hi, -⟩ := q1.q.fwd hw
  cases h : w2.aborted with
  | true => exact h1 c w w2 hw hw2 a h
  | false => have := h2 c w2 w3 hw2 hw3 h b; rw [hi.2.2.1, hi.2.1] at this; exact this

theorem Ab.mono {u u' : UState F} {D D' : Nat → Prop} (h : Ab u u' D) (hd : ∀ m, D m → D' m) : Ab u u' D' :=
  fun c w w' a b d e => (h c w w' a b d e).imp id (fun ⟨m, x, y⟩ => ⟨m, x, hd m y⟩)

theorem Ab.of_eq {u u' : UState F} (h : u'.runs = u.runs) (D : Nat → Prop) : Ab u u' D := by
  intro c w w' a b d e; rw [h, a] at b; cases b; rw [d] at e; cases e

/-- A destruction. -/
def Dz (C : Ctx F) (u u' : UState F) (D : Nat → Prop) : Prop := ∀ (log : List (Ent F)) (P : List Task) (ex : Option Nat),
  W C u log P ex → W C u' log P ex ∧ Qu u u' ∧ Ab u u' D

theorem Dz.trans {u1 u2 u3 : UState F} {D : Nat → Prop} (h1 : Dz C u1 u2 D) (h2 : Dz C u2 u3 D) : Dz C u1 u3 D := by
  intro log P ex h
  obtain ⟨a, b, c⟩ := h1 log P ex h
  obtain ⟨a', b', c'⟩ := h2 log P ex a
  exact ⟨a', b.trans b', Ab.trans b c c'⟩

theorem Dz.mono {u u' : UState F} {D D' : Nat → Prop} (h : Dz C u u' D) (hd : ∀ m, D m → D' m) : Dz C u u' D' :=
  fun log P ex w => by obtain ⟨a, b, c⟩ := h log P ex w; exact ⟨a, b, c.mono hd⟩

theorem Dz.quiet {u u' : UState F} (q : Qu u u') (h : u'.runs = u.runs) (D : Nat → Prop) : Dz C u u' D :=
  fun _ _ _ w => ⟨⟨w.v.same q w.cp (fun i w' hw => ⟨w', by rw [← h]; exact hw, rfl⟩), q.cps w.cp, q.mi w.mi, q.mo w.mo⟩, q, .of_eq h D⟩

theorem Dz.refl (u : UState F) (D : Nat → Prop) : Dz C u u D := .quiet (.refl u) rfl D

/-- StopTransitions of a manager (sec-stoptransitions). -/
theorem dz_stop (u : UState F) (m : Nat) : Dz C u ((match u.mgr? m with
    | some x => MotionU.abortOpt (MotionU.abortOpt u x.introRun) x.outroRun
    | none => u).setMgr m (fun x => { x with alive := false })) (· = m) := by
  refine Dz.trans (u2 := match u.mgr? m with
    | some x => MotionU.abortOpt (MotionU.abortOpt u x.introRun) x.outroRun
    | none => u) ?_ (.quiet (.setMgr _ m (fun x => { x with alive := false }) (fun _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩)) rfl _)
  cases hy : u.mgr? m with
  | none => exact .refl u _
  | some y =>
    have hy0 : u.mgrs[m]? = some y := hy
    dsimp only
    intro log P ex h
    -- the intro
    have q1 : Qu u (MotionU.abortOpt u y.introRun) := .abortOpt u _
    have a1 : ∀ (c : Nat) (w w' : URun F), u.runs[c]? = some w → (MotionU.abortOpt u y.introRun).runs[c]? = some w' → w.aborted = false →
        w'.aborted = true → w.intro = true := by
      intro c w w' hw hw' h1 h2
      obtain ⟨v, hv, b1, b2⟩ := run_abortOpt u _ c hw'
      rw [hw] at hv; cases hv
      by_cases e : y.introRun = some c
      · obtain ⟨w0, h0, -, hi⟩ := h.mi m y c hy0 e
        rw [hw] at h0; cases h0; exact hi
      · rw [b1 e, h1] at h2; cases h2
    have h1 : W C (MotionU.abortOpt u y.introRun) log P ex :=
      ⟨h.v.quiet q1 h.cp (fun _ h => h) (fun _ h _ => h) (fun c w w' b1 b2 b3 b4 => .inl (a1 c w w' b1 b2 b3 b4)), q1.cps h.cp, q1.mi h.mi, q1.mo h.mo⟩
    have g1 : ∀ i, y.introRun = some i → ∀ w, (MotionU.abortOpt u y.introRun).runs[i]? = some w → w.aborted = true := by
      intro i hi w hw
      obtain ⟨v, hv, -, b2⟩ := run_abortOpt u _ i hw; exact b2 hi
    have m1 : (MotionU.abortOpt u y.introRun).mgrs = u.mgrs := by cases y.introRun <;> rfl
    generalize MotionU.abortOpt u y.introRun = u1 at h1 q1 a1 g1 m1
    -- the outro
    have q2 : Qu u1 (MotionU.abortOpt u1 y.outroRun) := .abortOpt u1 _
    have hy1 : u1.mgrs[m]? = some y := by rw [m1]; exact hy0
    have b2 : ∀ (c : Nat) (w w' : URun F), u1.runs[c]? = some w → (MotionU.abortOpt u1 y.outroRun).runs[c]? = some w' → w.aborted = false →
        w'.aborted = true → y.outroRun = some c ∧ w.mgr = some m := by
      intro c w w' hw hw' h3 h4
      obtain ⟨v, hv, b1, b2⟩ := run_abortOpt u1 _ c hw'
      rw [hw] at hv; cases hv
      by_cases e : y.outroRun = some c
      · obtain ⟨w0, h0, hm, -⟩ := h1.mo m y c hy1 e
        rw [hw] at h0; cases h0; exact ⟨e, hm⟩
      · rw [b1 e, h3] at h4; cases h4
    refine ⟨⟨h1.v.quiet q2 h1.cp (fun _ h => h) (fun _ h _ => h) (fun c w w' hw hw' h3 h4 => .inr ?_), q2.cps h1.cp, q2.mi h1.mi, q2.mo h1.mo⟩,
      q1.trans q2, Ab.trans q1 (fun c w w' b1 b2 b3 b4 => .inl (a1 c w w' b1 b2 b3 b4)) (fun c w w' h3 h4 h5 h6 => .inr ⟨m, (b2 c w w' h3 h4 h5 h6).2, rfl⟩)⟩
    intro r x x' a hx hx' hi hc hp _
    obtain ⟨e, hm⟩ := b2 c w w' hw hw' h3 h4
    obtain ⟨-, w0, h0, hm0, -⟩ := h1.cp r x c hx hc
    rw [hw] at h0; cases h0
    obtain ⟨x2, hx2, hid, -⟩ := q2.q.fwd hx
    rw [hx'] at hx2; cases hx2
    apply hid.2.2.2.2.2.2
    cases hab : x.aborted with
    | true => rfl
    | false =>
      have := h1.v.n2 r x m y a c hx hi (hm0.symm.trans hm) hab hp hc (by simp) hy1 e
      rw [g1 r this x hx] at hab; cases hab

theorem lookup_mem {l : List (Nat × Nat)} {k r : Nat} (h : l.lookup k = some r) : (k, r) ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := a
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; have e : k = a1 := by simpa using e
      subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- The run of the animation of an element is aborted: it is an intro without manager. -/
theorem dz_anim (u : UState F) (iid : Nat) (D : Nat → Prop) : Dz C u (stopAnim u iid) D := by
  unfold stopAnim
  split
  · rename_i r hr
    intro log P ex h
    have q : Qu u { MotionU.abortRun u r with anims := u.anims.filter (·.1 != iid) } :=
      (Qu.abort u r).trans ⟨.of_eq rfl rfl rfl, fun _ y h => ⟨y, h, rfl, rfl, rfl, id⟩, fun _ y h => .inl ⟨y, h, rfl, rfl, rfl⟩,
        fun d hd => (List.mem_filter.mp hd).1⟩
    have a : ∀ (c : Nat) (w w' : URun F), u.runs[c]? = some w → (MotionU.abortRun u r).runs[c]? = some w' → w.aborted = false →
        w'.aborted = true → w.intro = true := by
      intro c w w' hw hw' h1 h2
      obtain ⟨v, hv, b1, b2⟩ := run_abort u r c hw'
      rw [hw] at hv; cases hv
      by_cases e : r = c
      · subst e
        obtain ⟨w0, h0, hi⟩ := h.v.an _ (lookup_mem hr)
        have h0 : u.runs[r]? = some w0 := h0
        rw [hw] at h0; cases h0; exact hi
      · rw [b1 e, h1] at h2; cases h2
    exact ⟨⟨h.v.quiet q h.cp (fun _ h => h) (fun _ h _ => h) (fun c w w' b1 b2 b3 b4 => .inl (a c w w' b1 b2 b3 b4)), q.cps h.cp, q.mi h.mi, q.mo h.mo⟩, q,
      fun c w w' b1 b2 b3 b4 => .inl (a c w w' b1 b2 b3 b4)⟩
  · exact .refl u D

theorem dz_el (u : UState F) (view : List (Nat × Val)) (iid : Nat) (ms : List Nat) : Dz C u (MotionU.destroyEl u view iid ms) (· ∈ ms) := by
  rw [MotionU.Live.destroyEl_eq]
  have loop : ∀ (l : List Nat) (u : UState F), Dz C u (l.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) u) (· ∈ l) := by
    intro l
    induction l with
    | nil => intro u; exact .refl u _
    | cons m l ih =>
      intro u
      rw [List.foldl_cons]
      exact ((dz_stop u m).mono (fun _ e => by rw [e]; exact List.mem_cons_self ..)).trans ((ih _).mono (fun _ h => List.mem_cons_of_mem _ h))
  refine (loop ms u).trans ?_
  generalize ms.foldl _ u = u1
  refine (dz_anim u1 iid _).trans ?_
  show Dz C (MotionU.Live.dAnim u1 iid) _ _
  generalize MotionU.Live.dAnim u1 iid = u2
  refine Dz.trans (u2 := MotionU.Live.dTd u2 view iid) ?_ ?_
  rotate_left
  · refine .quiet (.of_eq ?_ ?_ ?_ ?_) ?_ _ <;> rfl
  unfold MotionU.Live.dTd; split
  · refine .quiet (.of_eq ?_ ?_ ?_ ?_) ?_ _ <;> rfl
  · exact .refl _ _

mutual
theorem dz_L (view : List (Nat × Val)) : ∀ (l : List INode) (u : UState F),
    Dz C u (MotionU.destroyL u view l) (· ∈ mansI (itsL l))
  | [], u => by rw [MotionU.destroyL]; exact .refl u _
  | .el iid ms kids :: rest, u => by
    rw [MotionU.destroyL, itsL, mansI_append, mansI_append]
    refine (((dz_el u view iid ms).mono (fun m h => ?_)).trans ((dz_L view kids _).mono (fun m h => ?_))).trans ((dz_L view rest _).mono (fun m h => ?_))
    · exact List.mem_append_left _ (by simpa [mansI, It.ms] using h)
    · exact List.mem_append_right _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ (List.mem_append_right _ h)
  | .slot sc us :: rest, u => by
    rw [MotionU.destroyL, itsL, mansI_append]
    exact ((dz_U view us u).mono (fun m h => List.mem_append_left _ h)).trans ((dz_L view rest _).mono (fun m h => List.mem_append_right _ h))
theorem dz_U (view : List (Nat × Val)) : ∀ (l : List IUnit) (u : UState F),
    Dz C u (MotionU.destroyU u view l) (· ∈ mansI (itsU l))
  | [], u => by rw [MotionU.destroyU]; exact .refl u _
  | .mk k st g kids :: rest, u => by
    have e : MotionU.destroyU u view (.mk k st g kids :: rest) =
        MotionU.destroyU (MotionU.destroyL (Pkg13Transitions03.unlive u st) view kids) view rest := by
      cases st <;> simp [MotionU.destroyU, Pkg13Transitions03.unlive]
    rw [e, itsU, mansI_append, mansI_append]
    have h0 : Dz C u (Pkg13Transitions03.unlive u st) (· ∈ mansI (lvI kids st) ++ mansI (itsL kids) ++ mansI (itsU rest)) := by
      cases st with
      | on => exact .refl u _
      | leaving p => refine .quiet (.of_eq ?_ ?_ ?_ ?_) ?_ _ <;> rfl
    refine Dz.trans h0 (Dz.trans (u2 := MotionU.destroyL (Pkg13Transitions03.unlive u st) view kids)
      (Dz.mono (dz_L view kids _) (fun m h => ?_)) (Dz.mono (dz_U view rest _) (fun m h => ?_)))
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ h
end

mutual
/-- The destruction of the finished units aborts no outro of a manager that stays. -/
theorem dz_sweepL : ∀ (l : List INode) (u : UState F), (mansI (itsL l)).Nodup → Owns u (itsL l) →
    ∃ D : Nat → Prop, Dz C u (MotionU.sweepL u l).1 D ∧ ∀ m, D m → m ∈ mansI (itsL l) ∧ m ∉ mansI (itsL (MotionU.sweepL u l).2)
  | [], u, _, _ => by rw [MotionU.sweepL]; exact ⟨fun _ => False, .refl u _, fun _ h => h.elim⟩
  | .el iid ms kids :: rest, u, hn, o => by
    rw [MotionU.sweepL]
    dsimp only
    rw [itsL] at hn o
    have n1 := Pkg13Transitions03.nodup_r hn
    obtain ⟨D1, d1, e1⟩ := dz_sweepL kids u (Pkg13Transitions03.nodup_l n1) o.right.left
    have s1 := (Pkg13Transitions03.sweepL_ok kids u (Pkg13Transitions03.nodup_l n1) o.right.left).1
    obtain ⟨_, k1, _⟩ := s1.dk
    obtain ⟨D2, d2, e2⟩ := dz_sweepL rest (MotionU.sweepL u kids).1 (Pkg13Transitions03.nodup_r n1) (o.right.right.next k1)
    have s2 := (Pkg13Transitions03.sweepL_ok rest (MotionU.sweepL u kids).1 (Pkg13Transitions03.nodup_r n1) (o.right.right.next k1)).1
    refine ⟨fun m => D1 m ∨ D2 m, (d1.mono (fun _ => .inl)).trans (d2.mono (fun _ => .inr)), fun m hm => ?_⟩
    rw [mansI_append, mansI_append] at hn
    have hd := (List.nodup_append.mp hn).2.2
    have hd2 := (List.nodup_append.mp (List.nodup_append.mp hn).2.1).2.2
    rw [itsL, itsL, mansI_append, mansI_append, mansI_append, mansI_append]
    simp only [List.mem_append, _root_.not_or]
    rcases hm with hm | hm
    · obtain ⟨a, b⟩ := e1 m hm
      exact ⟨.inr (.inl a), fun h => hd m h m (List.mem_append_left _ a) rfl, b, fun h => hd2 m a m (s2.sub.subset h) rfl⟩
    · obtain ⟨a, b⟩ := e2 m hm
      exact ⟨.inr (.inr a), fun h => hd m h m (List.mem_append_right _ a) rfl, fun h => hd2 m (s1.sub.subset h) m a rfl, b⟩
  | .slot sc us :: rest, u, hn, o => by
    rw [MotionU.sweepL]
    dsimp only
    rw [itsL] at hn o
    obtain ⟨D1, d1, e1⟩ := dz_sweepU us us u (Pkg13Transitions03.nodup_l hn) o.left
    have s1 := (Pkg13Transitions03.sweepU_ok us us u (Pkg13Transitions03.nodup_l hn) o.left).1
    obtain ⟨_, k1, _⟩ := s1.dk
    obtain ⟨D2, d2, e2⟩ := dz_sweepL rest (MotionU.sweepU u us us).1 (Pkg13Transitions03.nodup_r hn) (o.right.next k1)
    have s2 := (Pkg13Transitions03.sweepL_ok rest (MotionU.sweepU u us us).1 (Pkg13Transitions03.nodup_r hn) (o.right.next k1)).1
    refine ⟨fun m => D1 m ∨ D2 m, (d1.mono (fun _ => .inl)).trans (d2.mono (fun _ => .inr)), fun m hm => ?_⟩
    rw [mansI_append] at hn
    have hd := (List.nodup_append.mp hn).2.2
    rw [itsL, itsL, mansI_append, mansI_append]
    simp only [List.mem_append, _root_.not_or]
    rcases hm with hm | hm
    · obtain ⟨a, b⟩ := e1 m hm
      exact ⟨.inl a, b, fun h => hd m a m (s2.sub.subset h) rfl⟩
    · obtain ⟨a, b⟩ := e2 m hm
      exact ⟨.inr a, fun h => hd m (s1.sub.subset h) m a rfl, b⟩
theorem dz_sweepU : ∀ (l all : List IUnit) (u : UState F), (mansI (itsU l)).Nodup → Owns u (itsU l) →
    ∃ D : Nat → Prop, Dz C u (MotionU.sweepU u all l).1 D ∧ ∀ m, D m → m ∈ mansI (itsU l) ∧ m ∉ mansI (itsU (MotionU.sweepU u all l).2)
  | [], all, u, _, _ => by rw [MotionU.sweepU]; exact ⟨fun _ => False, .refl u _, fun _ h => h.elim⟩
  | .mk k st g kids :: rest, all, u, hn, o => by
    rw [MotionU.sweepU]
    rw [itsU] at hn o
    have hd := hn
    rw [mansI_append] at hd
    replace hd := (List.nodup_append.mp hd).2.2
    split
    · dsimp only
      have k1 := Pkg13Transitions03.dk_L (MotionU.viewOf u (.mk k st g kids)) kids u o.left.right
      have d1 := dz_L (C := C) (MotionU.viewOf u (.mk k st g kids)) kids u
      obtain ⟨D2, d2, e2⟩ := dz_sweepU rest all _ (Pkg13Transitions03.nodup_r hn) (o.right.next k1)
      have s2 := (Pkg13Transitions03.sweepU_ok rest all _ (Pkg13Transitions03.nodup_r hn) (o.right.next k1)).1
      refine ⟨fun m => m ∈ mansI (itsL kids) ∨ D2 m, (d1.mono (fun _ => .inl)).trans (d2.mono (fun _ => .inr)), fun m hm => ?_⟩
      rw [itsU, mansI_append]
      rcases hm with hm | hm
      · have ha : m ∈ mansI (lvI kids st ++ itsL kids) := by rw [mansI_append]; exact List.mem_append_right _ hm
        exact ⟨List.mem_append_left _ ha, fun h => hd m ha m (s2.sub.subset h) rfl⟩
      · obtain ⟨a, b⟩ := e2 m hm
        exact ⟨List.mem_append_right _ a, b⟩
    · dsimp only
      have n1 := Pkg13Transitions03.nodup_r (Pkg13Transitions03.nodup_l hn)
      obtain ⟨D1, d1, e1⟩ := dz_sweepL kids u n1 o.left.right
      have s1 := (Pkg13Transitions03.sweepL_ok kids u n1 o.left.right).1
      obtain ⟨_, k1, _⟩ := s1.dk
      obtain ⟨D2, d2, e2⟩ := dz_sweepU rest all (MotionU.sweepL u kids).1 (Pkg13Transitions03.nodup_r hn) (o.right.next k1)
      have s2 := (Pkg13Transitions03.sweepU_ok rest all (MotionU.sweepL u kids).1 (Pkg13Transitions03.nodup_r hn) (o.right.next k1)).1
      have lv0 : ∀ (kids : List INode), mansI (lvI kids st) = [] := by intro kids; cases st <;> simp [lvI, mansI, It.ms]
      refine ⟨fun m => D1 m ∨ D2 m, (d1.mono (fun _ => .inl)).trans (d2.mono (fun _ => .inr)), fun m hm => ?_⟩
      rw [mansI_append, lv0, List.nil_append] at hd
      rw [itsU, itsU, mansI_append, mansI_append, mansI_append, mansI_append, lv0, lv0, List.nil_append, List.nil_append]
      simp only [List.mem_append, _root_.not_or]
      rcases hm with hm | hm
      · obtain ⟨a, b⟩ := e1 m hm
        exact ⟨.inl a, b, fun h => hd m a m (s2.sub.subset h) rfl⟩
      · obtain ⟨a, b⟩ := e2 m hm
        exact ⟨.inr a, fun h => hd m (s1.sub.subset h) m a rfl, b⟩
end

end SvelteRender.Pkg13Transitions06
