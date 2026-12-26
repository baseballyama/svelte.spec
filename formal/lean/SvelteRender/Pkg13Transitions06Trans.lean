/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: TransitionIn, TransitionOut and ApplyAnimation keep the
  invariant of the runs (sec-transitionin, sec-transitionout, sec-applyanimation).

  `L b u P m` is what holds for a manager `m` with an out direction in a unit that is being removed: its
  [[OutroRun]] is not aborted, no intro has replaced it, and the intro that it replaces has been deactivated, or a
  task that waits will do it. `Fr S S' M` says that an operation gives new runs only to the managers in `M`.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions06Destroy

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions06

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase tOfL tOfU)
open SvelteRender.Pkg13Transitions05

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-- See the head of the file. `b` is the number of runs at the start of the flush: a task that waits belongs to a run
    from `b` on. -/
def L (b : Nat) (u : UState F) (P : List Task) (m : Nat) : Prop :=
  ∀ y : UMgr, u.mgrs[m]? = some y → y.dir.isOut = true → ∃ (o : Nat) (w : URun F), y.outroRun = some o ∧ u.runs[o]? = some w ∧
    w.aborted = false ∧ (∀ (i : Nat) (x : URun F), u.runs[i]? = some x → x.cp ≠ some o) ∧
    ∀ i, y.introRun = some i → (∃ x, u.runs[i]? = some x ∧ (x.active = false ∨ x.aborted = true)) ∨
      (.deferred o ∈ P ∧ b ≤ o ∧ w.cp = some i)

theorem L.keep {b : Nat} {u u' : UState F} {P P' : List Task} {m : Nat} (h : L b u P m)
    (hm : ∀ y', u'.mgrs[m]? = some y' → ∃ y, u.mgrs[m]? = some y ∧ y'.dir = y.dir ∧ y'.outroRun = y.outroRun ∧
      (y'.introRun = y.introRun ∨ y'.introRun = none))
    (hr : ∀ (i : Nat) (x : URun F), u.runs[i]? = some x → ∃ x', u'.runs[i]? = some x' ∧ Idn x x')
    (ha : ∀ (y : UMgr) (o : Nat) (w w' : URun F), u.mgrs[m]? = some y → y.outroRun = some o → u.runs[o]? = some w → u'.runs[o]? = some w' →
      (∀ (i : Nat) (x : URun F), u.runs[i]? = some x → x.cp ≠ some o) → w.aborted = false → w'.aborted = false)
    (hc : ∀ (y : UMgr) (o : Nat), u.mgrs[m]? = some y → y.outroRun = some o → ∀ (i : Nat) (x' : URun F), u'.runs[i]? = some x' → u.runs.length ≤ i → x'.cp ≠ some o)
    (hP : ∀ (o i : Nat) (w : URun F), .deferred o ∈ P → u.runs[o]? = some w → w.aborted = false → w.cp = some i →
      .deferred o ∈ P' ∨ ∃ x', u'.runs[i]? = some x' ∧ x'.active = false) : L b u' P' m := by
  intro y' hy' ho
  obtain ⟨y, hy, e1, e2, e3⟩ := hm y' hy'
  obtain ⟨o, w, h1, h2, h3, h4, h5⟩ := h y hy (e1 ▸ ho)
  obtain ⟨w', hw', hid⟩ := hr o w h2
  refine ⟨o, w', e2.trans h1, hw', ha y o w w' hy h1 h2 hw' h4 h3, fun i x' hx' => ?_, fun i hi => ?_⟩
  · by_cases hl : i < u.runs.length
    · obtain ⟨x2, hx2, hid2⟩ := hr i _ (List.getElem?_eq_getElem hl)
      rw [hx'] at hx2; cases hx2
      rw [hid2.2.2.2.2.1]; exact h4 i _ (List.getElem?_eq_getElem hl)
    · exact hc y o hy h1 i x' hx' (Nat.not_lt.mp hl)
  · have hi : y.introRun = some i := by
      rcases e3 with e | e
      · rw [← e]; exact hi
      · rw [e] at hi; cases hi
    rcases h5 i hi with ⟨x, hx, h6⟩ | ⟨h6, h7, h8⟩
    · obtain ⟨x', hx', hid'⟩ := hr i x hx
      refine .inl ⟨x', hx', h6.imp (fun h => ?_) hid'.2.2.2.2.2.2⟩
      cases ha : x'.active with
      | false => rfl
      | true => rw [hid'.2.2.2.2.2.1 ha] at h; cases h
    · rcases hP o i w h6 h2 h3 h8 with h | h
      · exact .inr ⟨h, h7, hid.2.2.2.2.1.trans h8⟩
      · obtain ⟨x', hx', h⟩ := h; exact .inl ⟨x', hx', .inl h⟩

/-- What an operation keeps (see the head of the file). -/
structure Fr (S S' : St F) (M : Nat → Prop) : Prop where
  mlen : S.u.mgrs.length ≤ S'.u.mgrs.length
  ilen : S.u.info.length ≤ S'.u.info.length
  rlen : S.u.runs.length ≤ S'.u.runs.length
  failed : S'.u.failed = false → S.u.failed = false
  old : ∀ (m : Nat) (y : UMgr), S.u.mgrs[m]? = some y → ∃ y', S'.u.mgrs[m]? = some y' ∧ y'.el = y.el ∧ y'.dir = y.dir ∧
    y'.alive = y.alive ∧ (¬ M m → y'.introRun = y.introRun ∧ y'.outroRun = y.outroRun)
  new : ∀ (m : Nat) (y' : UMgr), S'.u.mgrs[m]? = some y' → S.u.mgrs.length ≤ m → S.u.info.length ≤ y'.el
  run : ∀ (i : Nat) (x : URun F), S.u.runs[i]? = some x → ∃ x', S'.u.runs[i]? = some x' ∧ Idn x x' ∧
    (x.aborted = false → x'.aborted = true → x.intro = true ∨ ∃ m, x.mgr = some m ∧ M m)
  nrun : ∀ (i : Nat) (x' : URun F), S'.u.runs[i]? = some x' → S.u.runs.length ≤ i → x'.mgr = none ∨ ∃ m, x'.mgr = some m ∧ M m
  tasks : ∀ t ∈ S.tasks, t ∈ S'.tasks

theorem Fr.refl (S : St F) (M : Nat → Prop) : Fr S S M :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id, fun _ y h => ⟨y, h, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩,
    fun _ _ h hl => absurd (List.getElem?_eq_some_iff.mp h).1 (Nat.not_lt.mpr hl), fun _ x h => ⟨x, h, .refl x, fun a b => by rw [a] at b; cases b⟩,
    fun _ _ h hl => absurd (List.getElem?_eq_some_iff.mp h).1 (Nat.not_lt.mpr hl), fun _ h => h⟩

theorem Fr.trans {S1 S2 S3 : St F} {M : Nat → Prop} (h1 : Fr S1 S2 M) (h2 : Fr S2 S3 M) : Fr S1 S3 M := by
  refine ⟨Nat.le_trans h1.mlen h2.mlen, Nat.le_trans h1.ilen h2.ilen, Nat.le_trans h1.rlen h2.rlen, fun h => h1.failed (h2.failed h),
    fun m y h => ?_, fun m y' h hl => ?_, fun i x h => ?_, fun i x' h hl => ?_, fun t h => h2.tasks t (h1.tasks t h)⟩
  · obtain ⟨y2, e2, a, b, c, d⟩ := h1.old m y h
    obtain ⟨y3, e3, a', b', c', d'⟩ := h2.old m y2 e2
    exact ⟨y3, e3, a'.trans a, b'.trans b, c'.trans c, fun h => ⟨(d' h).1.trans (d h).1, (d' h).2.trans (d h).2⟩⟩
  · by_cases hl2 : m < S2.u.mgrs.length
    · obtain ⟨y3, e3, a, -⟩ := h2.old m _ (List.getElem?_eq_getElem hl2)
      rw [h] at e3; cases e3
      rw [a]; exact h1.new m _ (List.getElem?_eq_getElem hl2) hl
    · exact Nat.le_trans h1.ilen (h2.new m y' h (Nat.not_lt.mp hl2))
  · obtain ⟨x2, e2, a, b⟩ := h1.run i x h
    obtain ⟨x3, e3, a', b'⟩ := h2.run i x2 e2
    refine ⟨x3, e3, a.trans a', fun p q => ?_⟩
    cases h' : x2.aborted with
    | true => exact b p h'
    | false => have := b' h' q; rw [a.2.2.1, a.2.1] at this; exact this
  · by_cases hl2 : i < S2.u.runs.length
    · obtain ⟨x3, e3, a, -⟩ := h2.run i _ (List.getElem?_eq_getElem hl2)
      rw [h] at e3; cases e3
      rw [a.2.1]; exact h1.nrun i _ (List.getElem?_eq_getElem hl2) hl
    · exact h2.nrun i x' h (Nat.not_lt.mp hl2)

theorem Fr.mono {S S' : St F} {M M' : Nat → Prop} (h : Fr S S' M) (hm : ∀ m, M m → M' m) : Fr S S' M' :=
  ⟨h.mlen, h.ilen, h.rlen, h.failed, fun m y hy => by
      obtain ⟨y', a, b, c, d, e⟩ := h.old m y hy; exact ⟨y', a, b, c, d, fun h => e (fun h' => h (hm m h'))⟩, h.new,
    fun i x hx => by
      obtain ⟨x', a, b, c⟩ := h.run i x hx; exact ⟨x', a, b, fun p q => (c p q).imp id (fun ⟨m, h1, h2⟩ => ⟨m, h1, hm m h2⟩)⟩,
    fun i x' hx hl => (h.nrun i x' hx hl).imp id (fun ⟨m, h1, h2⟩ => ⟨m, h1, hm m h2⟩), h.tasks⟩

/-- Steps that make no run. -/
theorem Fr.rs {S S' : St F} {M A : Nat → Prop} (h : Rs S.u S'.u M A) (hA : ∀ (c : Nat) (w : URun F), S.u.runs[c]? = some w → A c → ∃ m, w.mgr = some m ∧ M m)
    (ht : ∀ t ∈ S.tasks, t ∈ S'.tasks) : Fr S S' M := by
  refine ⟨Nat.le_of_eq h.mlen.symm, Nat.le_of_eq (by rw [h.info]), Nat.le_of_eq h.rlen.symm, fun hf => by rw [← h.failed]; exact hf,
    fun m y hy => ?_, fun m y' hy hl => ?_, fun i x hx => ?_, fun i x' hx hl => ?_, ht⟩
  · obtain ⟨y', a, b, c, d, e, f⟩ := h.mg m y hy
    exact ⟨y', a, b, c, d, fun hn => ⟨f.elim id (fun h => absurd h.1 hn), e⟩⟩
  · have := (List.getElem?_eq_some_iff.mp hy).1; rw [h.mlen] at this; omega
  · obtain ⟨x', a, b, c⟩ := h.rg i x hx
    exact ⟨x', a, b, fun p q => (c p q).imp id (hA i x hx)⟩
  · have := (List.getElem?_eq_some_iff.mp hx).1; rw [h.rlen] at this; omega

theorem Fr.rt {S S' : St F} {el : Nat} {m : Option Nat} {intro d : Bool} {cp : Option Nat} (h : Rt S S' el m intro d cp)
    (hcp : ∀ q, cp = some q → ∃ w, S.u.runs[q]? = some w ∧ w.mgr = m ∧ m.isSome = true) {M : Nat → Prop} (hM : ∀ k, m = some k → M k) : Fr S S' M := by
  refine ⟨Nat.le_of_eq h.mlen.symm, Nat.le_of_eq (by rw [h.info]), by rw [h.rlen]; omega, fun hf => by rw [← h.failed]; exact hf,
    fun k y hy => ?_, fun k y' hy hl => ?_, fun i x hx => ?_, fun i x' hx hl => ?_, h.tasks⟩
  · obtain ⟨y', a, b, c, d, e, f⟩ := h.mg k y hy
    exact ⟨y', a, b, c, d, fun hn => ⟨f.elim id (fun h => absurd (hM k h.1) hn), e⟩⟩
  · have := (List.getElem?_eq_some_iff.mp hy).1; rw [h.mlen] at this; omega
  · obtain ⟨x', a, b, c⟩ := h.rg i x hx
    refine ⟨x', a, b, fun p q => (c p q).imp id (fun e => ?_)⟩
    obtain ⟨w, hw, h1, h2⟩ := hcp i e
    rw [hx] at hw; cases hw
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
    exact ⟨k, h1.trans hk, hM k hk⟩
  · have := (List.getElem?_eq_some_iff.mp hx).1; rw [h.rlen] at this
    have e : i = S.u.runs.length := by omega
    subst e
    obtain ⟨x, hx', a, -⟩ := h.nr
    rw [hx] at hx'; cases hx'
    cases hm : m with
    | none => exact .inl (a.trans hm)
    | some k => exact .inr ⟨k, a.trans hm, hM k hm⟩

theorem Fr.mgr {S : St F} (m : Nat) (f : UMgr → UMgr) (hf : ∀ y, (f y).el = y.el ∧ (f y).dir = y.dir ∧ (f y).alive = y.alive) :
    Fr S { S with u := S.u.setMgr m f } (· = m) := by
  have hl : (S.u.setMgr m f).mgrs.length = S.u.mgrs.length := by simp [UState.setMgr]
  refine ⟨Nat.le_of_eq hl.symm, Nat.le_refl _, Nat.le_refl _, id, fun k y hy => ?_, fun k y' hy hk => ?_,
    fun _ x h => ⟨x, h, .refl x, fun a b => by rw [a] at b; cases b⟩, fun i _ h hi => ?_, fun _ h => h⟩
  · show ∃ y', (S.u.setMgr m f).mgrs[k]? = some y' ∧ _
    rw [mgr_set, hy]
    split
    · rename_i e; exact ⟨f y, rfl, (hf y).1, (hf y).2.1, (hf y).2.2, fun h => absurd e.symm h⟩
    · exact ⟨y, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · have := (List.getElem?_eq_some_iff.mp hy).1
    have hy : k < (S.u.setMgr m f).mgrs.length := this
    omega
  · exact absurd (List.getElem?_eq_some_iff.mp h).1 (Nat.not_lt.mpr hi)

/-- An operation keeps `L` for the managers that it leaves alone. -/
theorem Fr.keepL {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) (mo : Mo S.u) (cp : Cps S'.u) {b m : Nat} (hm : ¬ M m) (hl : m < S.u.mgrs.length)
    (h : L b S.u S.tasks m) : L b S'.u S'.tasks m := by
  refine h.keep (fun y' hy' => ?_) (fun i x hx => ?_) (fun y o w w' hy ho hw hw' _ hab => ?_) (fun y o hy ho i x' hx' hi hc => ?_)
    (fun o i w hd _ _ _ => .inl (f.tasks _ hd))
  · obtain ⟨y1, a, b, c, d, e⟩ := f.old m _ (List.getElem?_eq_getElem hl)
    rw [hy'] at a; cases a
    exact ⟨_, List.getElem?_eq_getElem hl, c, (e hm).2, .inl (e hm).1⟩
  · obtain ⟨x', a, b, -⟩ := f.run i x hx; exact ⟨x', a, b⟩
  · obtain ⟨w1, a, b, c⟩ := f.run o w hw
    rw [hw'] at a; cases a
    obtain ⟨w2, hw2, h1, h2⟩ := mo m y o hy ho
    rw [hw] at hw2; cases hw2
    cases hab' : w'.aborted with
    | false => rfl
    | true =>
      rcases c hab hab' with h | ⟨k, h3, h4⟩
      · rw [h2] at h; cases h
      · rw [h1] at h3; cases h3; exact absurd h4 hm
  · obtain ⟨w2, hw2, h1, h2⟩ := mo m y o hy ho
    obtain ⟨-, w, hw, h3, h4, -⟩ := cp i x' o hx' hc
    obtain ⟨w1, a, b, -⟩ := f.run o w2 hw2
    rw [hw] at a; cases a
    rcases f.nrun i x' hx' hi with h | ⟨k, h5, h6⟩
    · rw [h] at h4; cases h4
    · rw [b.2.1, h1, h5] at h3; cases h3; exact hm h6

/-! ## TransitionIn and TransitionOut -/

theorem Rs.config (C : Ctx F) (u : UState F) (m : Nat) (M A : Nat → Prop) : Rs u (MotionU.getConfig C.u u m).1 M A := by
  unfold MotionU.getConfig
  split
  · exact .refl _ M A
  · split
    · exact .refl _ M A
    · dsimp only
      split
      · refine .of_eq ?_ ?_ ?_ ?_ M A <;> rfl
      · refine Rs.trans (u2 := u.addLog _ _) ?_ (Rs.setMgr _ _ _ _ _ ?_)
        rotate_left
        · exact fun _ => ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
        · refine .of_eq ?_ ?_ ?_ ?_ M A <;> rfl

/-- The manager `m` may be requested to run an intro: it has no run, or its unit has been in removal since before the
    flush. -/
def Rdy (b : Nat) (S : St F) (m : Nat) : Prop := S.u.failed = false → ∀ y : UMgr, S.u.mgrs[m]? = some y →
  (y.introRun = none ∧ y.outroRun = none) ∨ (L b S.u S.tasks m ∧ ∀ o, y.outroRun = some o → o < b)

theorem Fr.keepR {S S' : St F} {M : Nat → Prop} (f : Fr S S' M) (mo : Mo S.u) (cp : Cps S'.u) {b m : Nat} (hm : ¬ M m) (hl : m < S.u.mgrs.length)
    (h : Rdy b S m) : Rdy b S' m := by
  intro hf y' hy'
  obtain ⟨y1, a, b', c, d, e⟩ := f.old m _ (List.getElem?_eq_getElem hl)
  rw [hy'] at a; cases a
  rcases h (f.failed hf) _ (List.getElem?_eq_getElem hl) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨(e hm).1.trans h1, (e hm).2.trans h2⟩
  · exact .inr ⟨f.keepL mo cp hm hl h1, fun o ho => h2 o ((e hm).2 ▸ ho)⟩

/-- The new intro of TransitionIn (sec-transitionin steps 5 and 6), after steps that keep the managers. -/
theorem inRun {S S1 : St F} {m : Nat} {x : UMgr} (hx : S.u.mgrs[m]? = some x) (I1 : I C S1 S1.tasks none) (v1 : V C S1.u S1.log S1.tasks none none)
    (q : Qu S.u S1.u) (rs : Rs S.u S1.u (fun _ => False) (fun _ => False)) (he : S1.effs = S.effs) (ht : S1.tasks = S.tasks) (c : Nat) (d : Bool)
    {r : Nat} (hr : r = S1.u.runs.length) (hin : x.dir.isIn = true)
    (hA : ∀ i, x.introRun = some i → ∀ w, S1.u.runs[i]? = some w → w.active = false ∨ w.aborted = true)
    (hB : ∀ o, x.outroRun = some o → (∀ w, S1.u.runs[o]? = some w → w.aborted = false) ∧ ∀ (i : Nat) (x' : URun F), S1.u.runs[i]? = some x' → x'.cp ≠ some o) :
    V C ((runTransition C S1 x.el (some m) c d true x.outroRun none).u.setMgr m (fun y => { y with introRun := some r }))
      (runTransition C S1 x.el (some m) c d true x.outroRun none).log (runTransition C S1 x.el (some m) c d true x.outroRun none).tasks none none ∧
    Fr S { runTransition C S1 x.el (some m) c d true x.outroRun none with
      u := (runTransition C S1 x.el (some m) c d true x.outroRun none).u.setMgr m (fun y => { y with introRun := some r }) } (· = m) ∧
    (runTransition C S1 x.el (some m) c d true x.outroRun none).effs = S.effs := by
  obtain ⟨x1, hx1, a1, a2, a3, -⟩ := q.mg m x hx
  have ael : x1.el = x.el := by obtain ⟨y, h, e, -⟩ := rs.mg m x hx; rw [hx1] at h; cases h; exact e
  have hcp : ∀ q, x.outroRun = some q → ∃ w, S1.u.runs[q]? = some w ∧ w.el = x.el ∧ w.mgr = some m ∧ (some m).isSome = true ∧ w.intro = !true := by
    intro o ho
    obtain ⟨w, hw, b1, b2, b3⟩ := I1.mo m x1 o hx1 (a2.trans ho)
    exact ⟨w, hw, b1.trans ael, b2, rfl, b3⟩
  obtain ⟨v2, rt⟩ := v1.runTransition I1 x.el (some m) c d true x.outroRun none
    ⟨fun o ho _ i x' hx' _ => (hB o ho).2 i x' hx', fun o ho _ => (hB o ho).1, (fun h => by cases h), (fun _ k hk => by cases hk; exact ⟨x1, hx1, by rw [a3]; exact hin⟩)⟩ hcp
  obtain ⟨-, e2, -⟩ := runTransition_ok I1 x.el (some m) c d true x.outroRun none hcp
  generalize runTransition C S1 x.el (some m) c d true x.outroRun none = S2 at v2 rt e2 ⊢
  subst hr
  have hlt : ∀ {i : Nat} {x' : URun F}, S2.u.runs[i]? = some x' → i ≠ S1.u.runs.length → ∃ x0, S1.u.runs[i]? = some x0 ∧ Idn x0 x' ∧
      ((∀ a, x0.phase ≠ .wait a) → x'.phase = x0.phase ∨ x'.phase = .fin) := by
    intro i x' hx' hi
    have := (List.getElem?_eq_some_iff.mp hx').1
    rw [rt.rlen] at this
    have hl : i < S1.u.runs.length := by omega
    obtain ⟨x2, hx2, hid, -, hp⟩ := e2.rg i _ (List.getElem?_eq_getElem hl)
    rw [hx'] at hx2; cases hx2
    exact ⟨_, List.getElem?_eq_getElem hl, hid, hp⟩
  refine ⟨v2.setIn ?_ (fun i x' hx' hi hm hne => ?_) (fun i x' y o hx' hi hy hne hc ho => ?_), ?_, rt.effs.trans he⟩
  · obtain ⟨w, hw, hm, -⟩ := rt.nr; exact ⟨w, hw, hm⟩
  · obtain ⟨x0, h0, hid, hph⟩ := hlt hx' hne
    cases hab : x0.aborted with
    | true => exact .inl (hid.2.2.2.2.2.2 hab)
    | false =>
      have inact : x0.active = false → x'.active = false := by
        intro h
        cases ha : x'.active with
        | false => rfl
        | true => rw [hid.2.2.2.2.2.1 ha] at h; cases h
      cases hac : x0.active with
      | false => exact .inr (.inl (inact hac))
      | true =>
        by_cases hf : x0.phase = .fin
        · right; right
          rcases hph (by rw [hf]; intro a h; cases h) with h | h
          · exact h.trans hf
          · exact h
        · obtain ⟨y, hy, hh⟩ := v1.n i x0 m h0 (hid.2.2.1 ▸ hi) (hid.2.1 ▸ hm) hab hac hf (by simp)
          rw [hx1] at hy; cases hy
          rcases hA i (a1 ▸ hh) x0 h0 with h | h
          · rw [hac] at h; cases h
          · rw [hab] at h; cases h
  · obtain ⟨x0, h0, hid, -⟩ := hlt hx' hne
    obtain ⟨y', hy', -, -, -, h5, -⟩ := rt.mg m x1 hx1
    rw [hy] at hy'; cases hy'
    exact (hB o (by rw [← a2, ← h5]; exact ho)).2 i x0 h0 (hid.2.2.2.2.1 ▸ hc)
  · exact ((Fr.rs (rs.mono (M' := (· = m)) (A' := fun _ => False) (fun _ h => h.elim) (fun _ h => h)) (fun _ _ _ h => h.elim) (by rw [ht]; exact fun _ h => h)).trans
      (Fr.rt rt (fun q hq => by obtain ⟨w, a, -, b, c, -⟩ := hcp q hq; exact ⟨w, a, b, c⟩) (fun k hk => by cases hk; rfl))).trans
      (.mgr m _ (fun _ => ⟨rfl, rfl, rfl⟩))

/-- **TransitionIn keeps the invariant** (sec-transitionin). -/
theorem V.transitionIn {S : St F} (hI : I C S S.tasks none) (h : V C S.u S.log S.tasks none none) {b m : Nat} (hr : Rdy b S m) :
    V C (transitionIn C S m).u (transitionIn C S m).log (transitionIn C S m).tasks none none ∧ Fr S (transitionIn C S m) (· = m) ∧
      (transitionIn C S m).effs = S.effs := by
  unfold Pkg13Transitions05.transitionIn
  split
  · exact ⟨h, .refl _ _, rfl⟩
  rename_i hf
  have hf : S.u.failed = false := by simpa using hf
  simp only [UState.mgr?]
  cases hx : S.u.mgrs[m]? with
  | none => exact ⟨h, .refl _ _, rfl⟩
  | some x =>
    dsimp only
    -- the last outro of the manager
    have hB : ∀ o, x.outroRun = some o → (∀ w, S.u.runs[o]? = some w → w.aborted = false) ∧ ∀ (i : Nat) (x' : URun F), S.u.runs[i]? = some x' → x'.cp ≠ some o := by
      intro o ho
      rcases hr hf x hx with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [h2] at ho; cases ho
      · obtain ⟨o', w, a1, a2, a3, a4, -⟩ := h1 x hx (h.dout m x o hx ho)
        rw [ho] at a1; cases a1
        exact ⟨fun w' hw' => by rw [a2] at hw'; cases hw'; exact a3, a4⟩
    have hA : x.dir.isOut = true → ∀ i, x.introRun = some i → ∀ w, S.u.runs[i]? = some w → w.active = false ∨ w.aborted = true := by
      intro hout i hi w hw
      rcases hr hf x hx with ⟨h1, -⟩ | ⟨h1, h2⟩
      · rw [h1] at hi; cases hi
      · obtain ⟨o', w', a1, a2, a3, a4, a5⟩ := h1 x hx hout
        rcases a5 i hi with ⟨x', b1, b2⟩ | ⟨-, b2, -⟩
        · rw [hw] at b1; cases b1; exact b2
        · have := h2 o' a1; omega
    generalize hu0 : ({ S.u with inert := S.u.inert.filter (· != x.el) } : UState F) = u0
    have q0 : Qu S.u u0 := by rw [← hu0]; exact .of_eq rfl rfl rfl rfl
    have s0 : ∀ M A, Rs S.u u0 M A := by intro M A; rw [← hu0]; refine .of_eq ?_ ?_ ?_ ?_ M A <;> rfl
    have r0 : u0.runs = S.u.runs := by rw [← hu0]
    have m0 : u0.mgrs = S.u.mgrs := by rw [← hu0]
    have v0 : V C u0 S.log S.tasks none none := h.same q0 (I.cps hI) (fun i w h => ⟨w, by rw [← r0]; exact h, rfl⟩)
    have c0 := q0.cps (I.cps hI)
    have i0 := q0.mi (I.Mi hI)
    split
    · rename_i hin
      have hin : x.dir.isIn = false := by simpa using hin
      split
      · rename_i o ho
        have nocp : ∀ (i : Nat) (x' : URun F), u0.runs[i]? = some x' → x'.cp ≠ some o := by rw [r0]; exact (hB o ho).2
        have v1 : V C (MotionU.abortRun u0 o) S.log S.tasks none none := by
          refine v0.quiet (.abort u0 o) c0 (fun _ h => h) (fun _ h _ => h) (fun c w w' hw hw' h1 h2 => .inr (fun i x' x2 a hx' _ _ hc => ?_))
          obtain ⟨v, hv, b1, -⟩ := run_abort u0 o c hw'
          rw [hw] at hv; cases hv
          by_cases e : o = c
          · subst e; exact absurd hc (nocp i x' hx')
          · rw [b1 e, h1] at h2; cases h2
        have f1 : Fr S { S with u := MotionU.abortRun u0 o } (· = m) := by
          refine Fr.rs ((s0 _ _).trans (.abort u0 o _ (· = o) (fun _ _ => .inr rfl))) (fun c w hw e => ?_) (fun _ h => h)
          subst e
          obtain ⟨w', a, b, -⟩ := I.Mo hI m x c hx ho
          rw [hw] at a; cases a; exact ⟨m, b, rfl⟩
        unfold resetRun
        dsimp only
        split
        · split
          · exact ⟨v1.log (L := [⟨o, _, S.step, .tick .reset 1 0⟩]) (fun e he => by rw [List.mem_singleton.mp he]; rfl), f1.trans (.rs (.refl _ _ (fun _ => False)) (fun _ _ _ h => h.elim) (fun _ h => h)), rfl⟩
          · exact ⟨v1, f1, rfl⟩
        · exact ⟨v1, f1, rfl⟩
      · exact ⟨v0, .rs (s0 _ (fun _ => False)) (fun _ _ _ h => h.elim) (fun _ h => h), rfl⟩
    · rename_i hin
      have hin : x.dir.isIn = true := by simpa using hin
      have h1 : ∃ u1, (if (!x.dir.isOut) = true then MotionU.abortOpt u0 x.introRun else u0) = u1 ∧ Qu S.u u1 ∧ V C u1 S.log S.tasks none none ∧
          Rs S.u u1 (fun _ => False) (fun _ => False) ∧ (∀ i, x.introRun = some i → ∀ w, u1.runs[i]? = some w → w.active = false ∨ w.aborted = true) := by
        refine ⟨_, rfl, ?_⟩
        split
        · have hx0 : u0.mgrs[m]? = some x := by rw [m0]; exact hx
          refine ⟨q0.trans (.abortOpt u0 _), v0.quiet (.abortOpt u0 _) c0 (fun _ h => h) (fun _ h _ => h) (fun c w w' hw hw' h1 h2 => .inl ?_),
            (s0 _ _).trans (.abortOpt u0 _ _ _ (fun i w hi hw => .inl ?_)), fun i hi w hw => ?_⟩
          · obtain ⟨v, hv, b1, -⟩ := run_abortOpt u0 _ c hw'
            rw [hw] at hv; cases hv
            by_cases e : x.introRun = some c
            · obtain ⟨w0, a, -, b⟩ := i0 m x c hx0 e
              rw [hw] at a; cases a; exact b
            · rw [b1 e, h1] at h2; cases h2
          · obtain ⟨w0, a, -, b⟩ := i0 m x i hx0 hi
            rw [hw] at a; cases a; exact b
          · obtain ⟨v, -, -, b2⟩ := run_abortOpt u0 _ i hw; exact .inr (b2 hi)
        · rename_i ho
          exact ⟨q0, v0, s0 _ _, by rw [r0]; exact hA (by simpa using ho)⟩
      obtain ⟨u1, e1, q1, v1, s1, a1⟩ := h1
      rw [e1]
      have q2 := q1.trans (.getConfig C u1 m)
      have r2 := MotionU.Rows091321.getConfig_runs (C := C.u) u1 m
      have v2 : V C (MotionU.getConfig C.u u1 m).1 S.log S.tasks none none :=
        v1.same (.getConfig C u1 m) (q1.cps (I.cps hI)) (fun i w h => ⟨w, by rw [← r2]; exact h, rfl⟩)
      have s2 := s1.trans (.config C u1 m _ _)
      split
      · refine ⟨v2.same (.of_eq rfl rfl rfl rfl) (q2.cps (I.cps hI)) (fun i w h => ⟨w, h, rfl⟩), ?_, rfl⟩
        have f := Fr.rs (S := S) (S' := { S with u := (MotionU.getConfig C.u u1 m).1 }) (s2.mono (M' := (· = m)) (A' := fun _ => False) (fun _ h => h.elim) (fun _ h => h)) (fun _ _ _ h => h.elim) (fun _ h => h)
        exact ⟨f.mlen, f.ilen, f.rlen, (fun h => by cases h), f.old, f.new, f.run, f.nrun, f.tasks⟩
      · rename_i cd _
        have I1 := (hI.quiet (S' := { S with u := (MotionU.getConfig C.u u1 m).1 }) q2.q rfl rfl).1
        refine inRun (S1 := { S with u := (MotionU.getConfig C.u u1 m).1 }) hx I1 v2 q2 s2 rfl rfl cd.1 cd.2 (congrArg List.length r2.symm) hin
          (by rw [r2]; exact a1) (fun o ho => ⟨fun w hw => ?_, fun i x' hx' => ?_⟩)
        · obtain ⟨w0, a, b, c⟩ := s2.back hw
          have := (hB o ho).1 w0 a
          cases hwa : w.aborted with
          | false => rfl
          | true =>
            rcases c this hwa with h | h
            · obtain ⟨w', a', -, b'⟩ := I.Mo hI m x o hx ho
              rw [a] at a'; cases a'; rw [h] at b'; cases b'
            · exact h.elim
        · obtain ⟨w0, a, b, -⟩ := s2.back hx'
          rw [b.2.2.2.2.1]; exact (hB o ho).2 i w0 a

/-- The new outro of TransitionOut (sec-transitionout steps 3 and 4), after steps that keep the managers. -/
theorem outRun {S S1 : St F} {m : Nat} {x : UMgr} (hx : S.u.mgrs[m]? = some x) (I1 : I C S1 S1.tasks none) (v1 : V C S1.u S1.log S1.tasks none none)
    (q : Qu S.u S1.u) (rs : Rs S.u S1.u (fun _ => False) (fun _ => False)) (he : S1.effs = S.effs) (ht : S1.tasks = S.tasks) (c : Nat) (d : Bool) (p : Nat)
    {r : Nat} (hr : r = S1.u.runs.length) (hout : x.dir.isOut = true) {b : Nat} (hb : b ≤ S.u.runs.length) :
    V C ((runTransition C S1 x.el (some m) c d false x.introRun (some p)).u.setMgr m (fun y => { y with outroRun := some r }))
      (runTransition C S1 x.el (some m) c d false x.introRun (some p)).log (runTransition C S1 x.el (some m) c d false x.introRun (some p)).tasks none none ∧
    Fr S { runTransition C S1 x.el (some m) c d false x.introRun (some p) with
      u := (runTransition C S1 x.el (some m) c d false x.introRun (some p)).u.setMgr m (fun y => { y with outroRun := some r }) } (· = m) ∧
    (runTransition C S1 x.el (some m) c d false x.introRun (some p)).effs = S.effs ∧
    L b ((runTransition C S1 x.el (some m) c d false x.introRun (some p)).u.setMgr m (fun y => { y with outroRun := some r }))
      (runTransition C S1 x.el (some m) c d false x.introRun (some p)).tasks m := by
  obtain ⟨x1, hx1, a1, a2, a3, -⟩ := q.mg m x hx
  have ael : x1.el = x.el := by obtain ⟨y, h, e, -⟩ := rs.mg m x hx; rw [hx1] at h; cases h; exact e
  have hcp : ∀ q, x.introRun = some q → ∃ w, S1.u.runs[q]? = some w ∧ w.el = x.el ∧ w.mgr = some m ∧ (some m).isSome = true ∧ w.intro = !false := by
    intro o ho
    obtain ⟨w, hw, b1, b2, b3⟩ := I1.mi m x1 o hx1 (a1.trans ho)
    exact ⟨w, hw, b1.trans ael, b2, rfl, b3⟩
  obtain ⟨v2, rt⟩ := v1.runTransition I1 x.el (some m) c d false x.introRun (some p)
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩ hcp
  obtain ⟨I2, -, -⟩ := runTransition_ok I1 x.el (some m) c d false x.introRun (some p) hcp
  generalize runTransition C S1 x.el (some m) c d false x.introRun (some p) = S2 at v2 rt I2 ⊢
  have hr' : r = S.u.runs.length := by rw [hr, rs.rlen]
  subst hr
  have nocp : ∀ (i : Nat) (x' : URun F), S2.u.runs[i]? = some x' → x'.cp ≠ some S1.u.runs.length := by
    intro i x' hx' hc
    have h1 := (I.cps I2 i x' _ hx' hc).1
    have h2 := (List.getElem?_eq_some_iff.mp hx').1
    rw [rt.rlen] at h2; omega
  obtain ⟨w, hw, hwm, hwi, hwc, hwa⟩ := rt.nr
  obtain ⟨y2, hy2, -, b2, -, -, b3⟩ := rt.mg m x1 hx1
  refine ⟨(v2.dropX (fun x' hx' hi => ?_)).setOut nocp (fun y hy => ?_), ?_, rt.effs.trans he, ?_⟩
  · rw [hw] at hx'; cases hx'; rw [hwi] at hi; cases hi
  · rw [hy2] at hy; cases hy; rw [b2, a3]; exact hout
  · exact ((Fr.rs (rs.mono (M' := (· = m)) (A' := fun _ => False) (fun _ h => h.elim) (fun _ h => h)) (fun _ _ _ h => h.elim) (by rw [ht]; exact fun _ h => h)).trans
      (Fr.rt rt (fun q hq => by obtain ⟨w, a, -, b, c, -⟩ := hcp q hq; exact ⟨w, a, b, c⟩) (fun k hk => by cases hk; rfl))).trans
      (.mgr m _ (fun _ => ⟨rfl, rfl, rfl⟩))
  · intro y3 hy3 _
    rw [mgr_set, hy2] at hy3
    simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hy3
    subst hy3
    refine ⟨S1.u.runs.length, w, rfl, hw, hwa rfl, nocp, fun i hi => ?_⟩
    have hi : y2.introRun = some i := hi
    have hi : x.introRun = some i := by
      rcases b3 with e | ⟨-, e⟩
      · rw [← a1, ← e]; exact hi
      · rw [e] at hi; cases hi
    cases hd : d with
    | true => exact .inr ⟨rt.late hd, by omega, hwc.trans hi⟩
    | false =>
      obtain ⟨w0, hw0, -⟩ := hcp i hi
      obtain ⟨w', hw', -⟩ := rt.rg i w0 hw0
      exact .inl ⟨w', hw', .inl (rt.ina hd i hi w' hw')⟩

/-- **TransitionOut keeps the invariant** (sec-transitionout), and its outro is ready to be replaced. -/
theorem V.transitionOut {S : St F} (hI : I C S S.tasks none) (h : V C S.u S.log S.tasks none none) {b m : Nat} (hb : b ≤ S.u.runs.length) (p : Nat) :
    V C (transitionOut C p S m).u (transitionOut C p S m).log (transitionOut C p S m).tasks none none ∧ Fr S (transitionOut C p S m) (· = m) ∧
      (transitionOut C p S m).effs = S.effs ∧ ((transitionOut C p S m).u.failed = false → L b (transitionOut C p S m).u (transitionOut C p S m).tasks m) := by
  unfold Pkg13Transitions05.transitionOut
  split
  · rename_i hf
    exact ⟨h, .refl _ _, rfl, fun hf' => by rw [hf] at hf'; cases hf'⟩
  simp only [UState.mgr?]
  cases hx : S.u.mgrs[m]? with
  | none => exact ⟨h, .refl _ _, rfl, fun _ y hy => by rw [hx] at hy; cases hy⟩
  | some x =>
    dsimp only
    split
    · rename_i ho
      have ho : x.dir.isOut = false := by simpa using ho
      have q : Qu S.u ((MotionU.decr S.u p).setMgr m (fun y => { y with cfg := none })) :=
        (Qu.decr S.u p).trans (.setMgr _ m _ (fun _ => ⟨rfl, rfl, rfl, rfl, id⟩))
      have s : Rs S.u ((MotionU.decr S.u p).setMgr m (fun y => { y with cfg := none })) (· = m) (fun _ => False) :=
        (Rs.decr S.u p _ _).trans (.setMgr _ m _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, .inl rfl⟩))
      refine ⟨h.same q (I.cps hI) (fun i w h => ⟨w, by rw [← MotionU.Live.decr_runs S.u p]; exact h, rfl⟩), .rs s (fun _ _ _ h => h.elim) (fun _ h => h), rfl, fun _ y hy ho' => ?_⟩
      obtain ⟨y', a, -, b, -⟩ := s.mg m x hx
      rw [hy] at a; cases a
      rw [b, ho] at ho'; cases ho'
    · rename_i ho
      have ho : x.dir.isOut = true := by simpa using ho
      generalize hu0 : ({ S.u with inert := x.el :: S.u.inert.filter (· != x.el) } : UState F) = u0
      have q0 : Qu S.u u0 := by rw [← hu0]; exact .of_eq rfl rfl rfl rfl
      have s0 : Rs S.u u0 (fun _ => False) (fun _ => False) := by rw [← hu0]; refine .of_eq ?_ ?_ ?_ ?_ _ _ <;> rfl
      have r0 : u0.runs = S.u.runs := by rw [← hu0]
      have q2 := q0.trans (.getConfig C u0 m)
      have r2 := (MotionU.Rows091321.getConfig_runs (C := C.u) u0 m)
      have v2 : V C (MotionU.getConfig C.u u0 m).1 S.log S.tasks none none :=
        h.same q2 (I.cps hI) (fun i w h => ⟨w, by rw [← r0, ← r2]; exact h, rfl⟩)
      have s2 := s0.trans (.config C u0 m _ _)
      split
      · refine ⟨v2.same (.of_eq rfl rfl rfl rfl) (q2.cps (I.cps hI)) (fun i w h => ⟨w, h, rfl⟩), ?_, rfl, fun h => by cases h⟩
        have f := Fr.rs (S := S) (S' := { S with u := (MotionU.getConfig C.u u0 m).1 }) (s2.mono (M' := (· = m)) (A' := fun _ => False) (fun _ h => h.elim) (fun _ h => h)) (fun _ _ _ h => h.elim) (fun _ h => h)
        exact ⟨f.mlen, f.ilen, f.rlen, (fun h => by cases h), f.old, f.new, f.run, f.nrun, f.tasks⟩
      · rename_i cd _
        have I1 := (hI.quiet (S' := { S with u := (MotionU.getConfig C.u u0 m).1 }) q2.q rfl rfl).1
        obtain ⟨a, b', c, d⟩ := outRun (S1 := { S with u := (MotionU.getConfig C.u u0 m).1 }) hx I1 v2 q2 s2 rfl rfl cd.1 cd.2 p (r := S.u.runs.length) (by simp only [r2, r0]) ho hb
        exact ⟨a, b', c, fun _ => d⟩

/-- **ApplyAnimation keeps the invariant** (sec-applyanimation). -/
theorem V.animate {S : St F} (hI : I C S S.tasks none) (h : V C S.u S.log S.tasks none none) (iid a f t : Nat) :
    V C (applyAnimation C S iid a f t).u (applyAnimation C S iid a f t).log (applyAnimation C S iid a f t).tasks none none ∧
      Fr S (applyAnimation C S iid a f t) (fun _ => False) ∧ (applyAnimation C S iid a f t).effs = S.effs := by
  unfold applyAnimation
  dsimp only
  obtain ⟨w1, q1, -⟩ := dz_anim (C := C) S.u iid (fun _ => False) S.log S.tasks none ⟨h, I.cps hI, I.Mi hI, I.Mo hI⟩
  have s1 : Rs S.u (stopAnim S.u iid) (fun _ => False) (fun _ => False) := by
    unfold stopAnim
    split
    · rename_i r hr
      have e : Rs S.u (MotionU.abortRun S.u r) (fun _ => False) (fun _ => False) := .abort S.u r _ _ (fun w hw => by
        obtain ⟨w0, h0, hi⟩ := h.an _ (lookup_mem hr)
        have h0 : S.u.runs[r]? = some w0 := h0
        rw [hw] at h0; cases h0; exact .inl hi)
      exact ⟨e.info, e.failed, e.mlen, e.rlen, e.mg, e.rg⟩
    · exact .refl _ _ _
  have f1 : Fr S { S with u := stopAnim S.u iid } (fun _ => False) := .rs s1 (fun _ _ _ h => h.elim) (fun _ h => h)
  split
  · exact ⟨w1.v, f1, rfl⟩
  · have I1 := (hI.quiet (S' := { S with u := stopAnim S.u iid }) q1.q rfl rfl).1
    obtain ⟨v2, rt⟩ := V.runTransition (S := { S with u := stopAnim S.u iid }) I1 w1.v iid none a false true none none
      ⟨(fun _ h => by cases h), (fun _ h => by cases h), fun _ => rfl, (fun _ _ h => by cases h)⟩ (fun _ h => by cases h)
    have f2 : Fr S (Pkg13Transitions05.runTransition C { S with u := stopAnim S.u iid } iid none a false true none none) (fun _ => False) :=
      f1.trans (.rt rt (fun _ h => by cases h) (fun _ h => by cases h))
    have he := rt.effs
    obtain ⟨w, hw, hwm, hwi, -⟩ := rt.nr
    have v3 := v2.dropX (fun x hx _ => by rw [hw] at hx; cases hx; exact hwm)
    generalize Pkg13Transitions05.runTransition C { S with u := stopAnim S.u iid } iid none a false true none none = S2 at v3 f2 he hw ⊢
    refine ⟨⟨v3.w, v3.c, v3.one, v3.n, v3.n2, v3.f, fun d hd => ?_, v3.nn, v3.di, v3.dout⟩,
      ⟨f2.mlen, f2.ilen, f2.rlen, f2.failed, f2.old, f2.new, f2.run, f2.nrun, f2.tasks⟩, he⟩
    rcases List.mem_append.mp hd with hd | hd
    · exact v3.an d (List.mem_filter.mp hd).1
    · rw [List.mem_singleton.mp hd]; exact ⟨w, hw, hwi⟩

end SvelteRender.Pkg13Transitions06
