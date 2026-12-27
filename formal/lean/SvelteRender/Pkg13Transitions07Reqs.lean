/-
  Annex D.6 (SvelteRender), work package 13-transitions-07: the theorems for the direction and the reversal of transitions,
  on the states that `mount`, flushes and animation frames of the machine of package 05 reach (`Reach`).
  `Removing S m` says that the manager `m` is in TransitionsOf of a unit that is being removed, `Shn` that an element is in
  shown content, and `Sel` that the values of the variables select its content (`Pkg13Transitions07Kept.lean`).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions07Kept
import SvelteRender.Pkg13Transitions06Replace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions07

open Lean.Grind
open SvelteRender.Motion (Config Timing fabs)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase tOfL tOfU truthy)
open SvelteRender.MotionU.Rows091321 (tgt progR)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions03 (It itsL itsU mansI mansI_append mem_mansI cl_itsL cl_itsU tOfL_sub)
open SvelteRender.Pkg13Transitions06

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-! ## Facts of a flush -/

/-- The invariants of a state. -/
theorem reach_d {S : St F} (h : Reach C S) : D C S.u none none := (reach_7 h).1

theorem mgr_alive {S : St F} (h : Reach C S) {m : Nat} (hm : m ∈ mansI (itsL S.u.tree)) {y : UMgr} (hy : S.u.mgr? m = some y) : y.alive = true :=
  alive_of (reach_rest h).ti hm y hy

/-- The managers and runs of the state before a flush are in the state after it. -/
theorem flush_old {S : St F} (h : Reach C S) (writes : List (Nat × Val)) :
    (∀ (r : Nat) (x : URun F), S.u.run? r = some x → ∃ x', (flush C S writes).u.run? r = some x' ∧ Idn x x') ∧
    ∀ (m : Nat) (y : UMgr), S.u.mgr? m = some y → ∃ y', (flush C S writes).u.mgr? m = some y' ∧ y'.el = y.el := by
  obtain ⟨i, hn, ht⟩ := reach_ok h
  obtain ⟨-, -, -, e⟩ := flush_ok i hn ht writes
  exact ⟨fun r x hx => by obtain ⟨x', a, b, -⟩ := e.rg r x hx; exact ⟨x', a, b⟩, fun m y hy => e.mg m y hy⟩

/-- A flush does nothing after an exception of a transition function. -/
theorem flush_failed {S : St F} (writes : List (Nat × Val)) (hf : (flush C S writes).u.failed = false) : S.u.failed = false := by
  cases h : S.u.failed with
  | false => rfl
  | true =>
    unfold flush at hf
    dsimp only at hf
    split at hf
    · rename_i h1; rw [h] at hf; cases hf
    · rename_i h1; exact absurd h h1

/-- What a flush does with a manager whose unit was being removed and that is shown afterwards: nothing is left to do for
    TransitionIn, and [[OutroRun]] is that of before. -/
theorem shown_again {S : St F} (h : Reach C S) (writes : List (Nat × Val)) (hf : (flush C S writes).u.failed = false) {m : Nat}
    (hr : Removing S m) (hm : m ∈ mansI (itsL (flush C S writes).u.tree)) (hs : ¬ Removing (flush C S writes) m) :
    ¬ Bd C (Again S) S.u.runs.length (flush C S writes) m ∧ ∀ (y : UMgr) (o : Nat) (w : URun F), (flush C S writes).u.mgr? m = some y →
      S.u.run? o = some w → w.intro = false → w.mgr = some m → (∀ (j : Nat) (z : URun F), S.u.run? j = some z → z.intro = false → z.mgr = some m → j ≤ o) →
      y.outroRun = some o := by
  have h' := h.flush writes
  have dirs : ∀ y, (flush C S writes).u.mgr? m = some y → Again S m y.dir := by
    intro y hy
    obtain ⟨kids, hk, h1⟩ := hr
    obtain ⟨y0, hy0⟩ := (reach_rest h).ti.mgr (cl_itsL _ kids hk m (tOfL_sub _ _ _ _ h1))
    obtain ⟨y1, a, b⟩ := (flush_7 h (reach_7 h) writes).2.r m y0.dir ⟨⟨kids, hk, h1⟩, y0, hy0, rfl⟩
    rw [show (flush C S writes).u.mgrs[m]? = some y from hy] at a; cases a
    rw [b]; exact ⟨⟨kids, hk, h1⟩, y0, hy0, rfl⟩
  have j := flush_7 h (reach_7 h) writes
  have nb : ¬ Bd C (Again S) S.u.runs.length (flush C S writes) m := fun hb => hs (j.2.t hf m hm hb)
  refine ⟨nb, fun y o w hy hw hi hwm hlast => ?_⟩
  obtain ⟨w', hw', hid⟩ := (flush_old h writes).1 o w hw
  obtain ⟨o', h1, h2⟩ := j.1.p o w' m y hw' (hid.2.2.1.trans hi) (hid.2.1.trans hwm) hy (by simp)
  have h3 : o' < S.u.runs.length := by
    refine Nat.lt_of_not_le (fun h4 => nb ⟨y, hy, ?_⟩)
    exact .inr (.inr (.inr (.inr ⟨dirs y hy, o', h1, h4⟩)))
  obtain ⟨v, hv, c1, c2⟩ := I.Mo (reach_ok h').1 m y o' hy h1
  obtain ⟨v', hv', hid'⟩ := (flush_old h writes).1 o' _ (List.getElem?_eq_getElem h3)
  rw [show (flush C S writes).u.run? o' = some v from hv] at hv'; cases hv'
  have := hlast o' _ (List.getElem?_eq_getElem h3) (hid'.2.2.1.symm.trans c2) (hid'.2.1.symm.trans c1)
  rw [h1, Nat.le_antisymm this h2]

/-- An outro in progress of content that is being removed. -/
theorem removing_outro {S : St F} (h : Reach C S) (hf : S.u.failed = false) {m : Nat} (hm : Removing S m) {y : UMgr} (hy : S.u.mgr? m = some y)
    (ho : y.dir.isOut = true) : ∃ o w, y.outroRun = some o ∧ S.u.run? o = some w ∧ w.el = y.el ∧ w.mgr = some m ∧ w.intro = false ∧ w.aborted = false ∧
      (∀ (i : Nat) (x : URun F), S.u.run? i = some x → x.cp ≠ some o) ∧
      ∀ (j : Nat) (z : URun F), S.u.run? j = some z → z.intro = false → z.mgr = some m → j ≤ o := by
  obtain ⟨kids, hk, hm⟩ := hm
  obtain ⟨o, w, h1, h2, h3, h4, -⟩ := (reach_rest h).ti.2 _ hk hf m hm y hy ho
  obtain ⟨w', hw', a, b, c⟩ := (reach_ok h).1.mo m y o hy h1
  rw [h2] at hw'; cases hw'
  refine ⟨o, w, h1, h2, a, b, c, h3, h4, fun j z hz hi hzm => ?_⟩
  obtain ⟨o', h5, h6⟩ := (reach_d h).p j z m y hz hi hzm hy (by simp)
  rw [h1] at h5; cases h5; exact h6

/-- A manager of a unit that is being removed has the same directive after a flush. -/
theorem same_dir {S : St F} (h : Reach C S) (writes : List (Nat × Val)) {m : Nat} (hr : Removing S m) {y : UMgr} (hy : S.u.mgr? m = some y) :
    ∃ y', (flush C S writes).u.mgr? m = some y' ∧ y'.dir = y.dir ∧ y'.el = y.el := by
  obtain ⟨y1, a, b⟩ := (flush_7 h (reach_7 h) writes).2.r m y.dir ⟨hr, y, hy, rfl⟩
  obtain ⟨y2, a', b'⟩ := (flush_old h writes).2 m y hy
  rw [show (flush C S writes).u.mgr? m = some y1 from a] at a'; cases a'
  exact ⟨y1, a, b, b'⟩

/-! ## Runs that have ended -/

theorem no_final {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) (hp : x.phase ≠ .fin) :
    ∀ e ∈ S.sub r, ∀ t u, e.act ≠ .tick .final t u := by
  cases ht : (C.cfg x.cfg).tick with
  | true => exact (run_final h hx ht).1 hp
  | false =>
    intro e he t u ha
    cases reach_life h hx with
    | before hl hi _ hr _ =>
      have := (not_begun_before hl hi hr e he).2.2.2.2 _ t u ha
      rcases this with ⟨h1, -⟩ | ⟨h1, -⟩ <;> cases h1
    | after hl hi hb hK hf hf0 hE hr' _ =>
      rcases hE with ⟨hE, hp', -⟩ | ⟨T, k, b, hE, hp', -⟩
      · rw [hl, hE] at he
        simp only [List.append_nil, List.mem_append] at he
        rcases he with (((h1 | h1) | h1) | h1) | h1
        · have := (mem_ents h1).2.2.2; simp [ha] at this
        · have := (ini_acts hi h1).1; simp [ha] at this
        · rcases List.mem_cons.mp (mem_ents h1).2.2.2 with h2 | h2
          · rw [ha] at h2; cases h2
          · rcases K_acts hK h2 with ⟨-, h3, -⟩ | ⟨-, t, h3⟩ <;> (rw [ha] at h3; cases h3)
        · have := (hf.2 e h1).2.2; rw [ha] at this; cases this
        · have := hr' e h1; rw [ha] at this; cases this
      · exact hp hp'

/-- **A run that is aborted does nothing more**: in every later state it is aborted and gives no property a value, and
    after the abort its log gets no call of `tick` on an animation frame and no end event; when it had not finished, the log never has a
    call of `tick` for the end of the run, nor an end event. (ResetRun of an outro, transition.inout.restart, is the only call that remains.) -/
theorem aborted_silent (H : Host F) {S S' : St F} (h : Reach C S) (hl : Later C S S') {r : Nat} {x : URun F} (hx : S.u.run? r = some x)
    (hab : x.aborted = true) : (∃ x', S'.u.run? r = some x' ∧ x'.aborted = true ∧ x'.phase = x.phase) ∧ (∀ p, runValue H S' r p = none) ∧
    (∃ L, S'.sub r = S.sub r ++ L ∧ ∀ e ∈ L, (∀ t u, e.act ≠ .tick .frame t u) ∧ ∀ ev, e.act ≠ .finish ev) ∧
    (x.phase ≠ .fin → ∀ e ∈ S'.sub r, (∀ t u, e.act ≠ .tick .final t u) ∧ ∀ ev, e.act ≠ .finish ev) := by
  have h' := (later_run h hl).1
  have key : (∃ x', S'.u.run? r = some x' ∧ x'.aborted = true ∧ x'.phase = x.phase) ∧
      ∃ L, S'.sub r = S.sub r ++ L ∧ ∀ e ∈ L, e.act.isFrame = false ∧ e.act.isFin = false := by
    induction hl with
    | refl => exact ⟨⟨x, hx, hab, rfl⟩, [], by simp, by simp⟩
    | @flush S1 hl writes ih =>
      have h1 := (later_run h hl).1
      obtain ⟨⟨x1, hx1, a1, a2⟩, L, l1, l2⟩ := ih h1
      obtain ⟨-, -, -, e⟩ := flush_ok (reach_ok h1).1 (reach_ok h1).2.1 (reach_ok h1).2.2 writes
      obtain ⟨x2, hx2, hi2, hp2, -⟩ := e.rg r x1 hx1
      obtain ⟨L2, m1, m2, m3⟩ := e.lg
      refine ⟨⟨x2, hx2, hi2.2.2.2.2.2.2 a1, (hp2 a1).trans a2⟩, L ++ subL L2 r, ?_, fun e' he' => ?_⟩
      · change subL (flush C S1 writes).log r = _
        rw [m1, subL_append, ← List.append_assoc, ← l1]; rfl
      · rcases List.mem_append.mp he' with he' | he'
        · exact l2 e' he'
        · obtain ⟨b1, b2⟩ := List.mem_filter.mp he'
          exact ⟨(m2 e' b1).2.2, m3 r x1 hx1 (.inr a1) e' b1 (by simpa using b2)⟩
    | @frame S1 hl T hT ih =>
      have h1 := (later_run h hl).1
      obtain ⟨⟨x1, hx1, a1, a2⟩, L, l1, l2⟩ := ih h1
      obtain ⟨L2, m1, -, m3, m4⟩ := frame_run h1 hT r
      obtain ⟨x2, hx2, hi2, hp2, -, m5⟩ := m4 x1 hx1
      have ab2 := hi2.2.2.2.2.2.2 a1
      refine ⟨⟨x2, hx2, ab2, (hp2 a1).trans a2⟩, L ++ L2, by rw [m1, l1, List.append_assoc], fun e' he' => ?_⟩
      rcases List.mem_append.mp he' with he' | he'
      · exact l2 e' he'
      · refine ⟨?_, m5 (.inr a1) e' he'⟩
        have m3 : L2.filter (fun e => e.act.isFrame) = [] := by
          rw [m3]; unfold tickActs; rw [hx2]
          dsimp only
          split <;> simp [ab2, ents]
        cases hq : e'.act.isFrame with
        | false => rfl
        | true =>
          have : e' ∈ L2.filter (fun e => e.act.isFrame) := List.mem_filter.mpr ⟨he', hq⟩
          rw [m3] at this; cases this
  obtain ⟨⟨x', hx', a, b⟩, L, l1, l2⟩ := key
  refine ⟨⟨x', hx', a, b⟩, runValue_aborted H hx' a, ⟨L, l1, fun e he => ⟨fun t u ha => ?_, finish_isFin (l2 e he).2⟩⟩, fun hp e he => ⟨?_, ?_⟩⟩
  · have := (l2 e he).1; rw [ha] at this; cases this
  · exact no_final h' hx' (fun e => hp (b.symm.trans e)) e he
  · exact (deactivated_no_end h hl hx (.inr hab)).2 hp e he

/-! ## Reversal (sec-transition-reversal) -/

theorem fabs_neg (p : F) : fabs (0 - p) = fabs p := by
  unfold fabs; split <;> split <;> grind

/-- **The run that replaces another one** (transition.reverse.intro-to-outro, transition.reverse.outro-to-intro,
    transition.reverse.delay): the counterpart `c` of a run `r` is a run of the same element and transition with the other direction. When
    `r` starts, which is not before the delay of its configuration has elapsed since its request `q`, `c` is aborted, `r` starts from the
    progress `p` that `c` has reached at this time, and lasts the configured duration × |target - `p`|, for every `p`, also below 0
    or above 1. -/
theorem reversal {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {c : Nat} (hc : x.cp = some c) :
    ∃ w, S.u.run? c = some w ∧ w.el = x.el ∧ w.mgr = x.mgr ∧ w.intro = !x.intro ∧ ∀ b ∈ S.sub r, b.act.isBegin = true →
      w.aborted = true ∧ Started C S r x (progR w b.time) b.time ((C.cfg x.cfg).duration * fabs (tgt x - progR w b.time)) ∧
      ∃ q ∈ S.sub r, (∃ d, q.act = .request x.el x.intro x.cfg d) ∧ q.time + (C.cfg x.cfg).delay ≤ b.time := by
  obtain ⟨-, w, hw, a1, a2, -, a3, -⟩ := (reach_ok h).1.cp r x c hx hc
  refine ⟨w, hw, a1, a2, a3, fun b hb hbeg => ?_⟩
  obtain ⟨t1, s, d, st, -⟩ := run_easing h hx ⟨b, hb, hbeg⟩
  obtain ⟨e, he, e1, e2⟩ := st.begins
  have := begin_unique h hx he hb (by rw [e2]; rfl) hbeg
  subst this
  obtain ⟨w', hw', b1, b2⟩ := st.replaces c hc
  rw [show S.u.run? c = some w from hw] at hw'; cases hw'
  subst e1
  have hd := st.dur
  rw [b2] at hd st
  rw [hd] at st
  refine ⟨b1, st, ?_⟩
  cases reach_life h hx with
  | before hl hi hp hr ha =>
    have := (not_begun_before hl hi hr e he).1; rw [hbeg] at this; cases this
  | @after t0 k0 d ini rs tm k K fr E hl hi hbg hK hf hf0 hE hr ha =>
    have m1 : (⟨r, tm.start, k, .begin (startEv x)⟩ : Ent F) ∈ S.sub r := by rw [hl]; simp [ents]
    have := begin_unique h hx he m1 hbeg rfl
    subst this
    exact ⟨⟨r, t0, k0, .request x.el x.intro x.cfg d⟩, by rw [hl]; simp [ents], ⟨d, rfl⟩, hbg.del⟩

/-- The outro `o` replaces the intro `i` from now on: in every later state, once `o` has started, the intro is aborted and
    the outro runs from the progress `p` that the intro had reached to 0, for the configured duration × |`p`|. -/
def OutroFrom (C : Ctx F) (S : St F) (i o : Nat) : Prop :=
  ∀ S', Later C S S' → ∀ b ∈ S'.sub o, b.act.isBegin = true → ∃ xi xo, S'.u.run? i = some xi ∧ xi.aborted = true ∧ S'.u.run? o = some xo ∧
    xo.intro = false ∧ Started C S' o xo (progR xi b.time) b.time ((C.cfg xo.cfg).duration * fabs (progR xi b.time))

/-- The intro `r` replaces the outro `o` from now on: as `OutroFrom`, with the duration × |1 - `p`|. -/
def IntroFrom (C : Ctx F) (S : St F) (o r : Nat) : Prop :=
  ∀ S', Later C S S' → ∀ b ∈ S'.sub r, b.act.isBegin = true → ∃ xo xi, S'.u.run? o = some xo ∧ xo.aborted = true ∧ S'.u.run? r = some xi ∧
    xi.intro = true ∧ Started C S' r xi (progR xo b.time) b.time ((C.cfg xi.cfg).duration * fabs (1 - progR xo b.time))

/-- **Content removed while its intro runs** (transition.reverse.intro-to-outro). In every reachable state, let `m` be a transition with
    the direction out of a unit that is being removed, and `i` its last intro, which has not finished. Then an outro of `m` has been requested that
    replaces `i`: it starts from the progress `p` that the intro has reached at that time, the intro is aborted then, and the outro lasts its
    duration × |`p`| (`OutroFrom`). The intro does not dispatch `introend`, now or later. -/
theorem intro_to_outro {S : St F} (h : Reach C S) (hf : S.u.failed = false) {m : Nat} (hr : Removing S m) {y : UMgr} (hy : S.u.mgr? m = some y)
    (ho : y.dir.isOut = true) {i : Nat} {x : URun F} (hx : S.u.run? i = some x) (hi : x.intro = true) (hm : x.mgr = some m) (hp : x.phase ≠ .fin)
    (hlast : ∀ (j : Nat) (z : URun F), i < j → S.u.run? j = some z → z.mgr = some m → z.intro = false) :
    ∃ o w, y.outroRun = some o ∧ S.u.run? o = some w ∧ w.intro = false ∧ w.aborted = false ∧ w.cp = some i ∧ x.active = false ∧
      OutroFrom C S i o ∧ ∀ S', Later C S S' → ∀ e ∈ S'.sub i, ∀ ev, e.act ≠ .finish ev := by
  have d := reach_d h
  obtain ⟨o, w, h1, h2, -, h4, h5, h6, -⟩ := removing_outro h hf hr hy ho
  have hin : y.introRun = some i := by
    rcases d.l i x m y hx hi hm hy (by simp) with e | e | ⟨j, z, e1, e2, e3, e4⟩
    · exact e
    · exact absurd e hp
    · rw [hlast j z e1 e2 e4] at e3; cases e3
  obtain ⟨kids, hk, hmk⟩ := hr
  obtain ⟨r, z, hz, hc⟩ := (reach_7 h).2.c hf kids hk m hmk y i hy ho hin
  obtain ⟨-, x', hx', -, -, c1⟩ := I.cps (reach_ok h).1 r z i hz hc
  rw [show S.u.runs[i]? = some x from hx] at hx'; cases hx'
  have hzi : z.intro = false := by rw [hi] at c1; simpa using c1.symm
  have ho' := d.c m y i r z hy hin hz hzi hc (by simp)
  rw [h1] at ho'; cases ho'
  rw [show S.u.runs[o]? = some w from h2] at hz; cases hz
  have hact : x.active = false := by
    obtain ⟨v, hv, -, -, -, -, a, -⟩ := reversed_no_end h h2 hc
    rw [hx] at hv; cases hv
    rcases a with a | ⟨a, -⟩
    · exact a
    · rw [h6] at a; cases a
  refine ⟨o, w, h1, h2, h5, h6, hc, hact, fun S' hl b hb hbeg => ?_, fun S' hl => (deactivated_no_end h hl hx (.inl hact)).2 hp⟩
  obtain ⟨h', later⟩ := later_run h hl
  obtain ⟨w', hw', hid, -⟩ := later o w h2
  obtain ⟨v, hv, -, -, -, a⟩ := reversal h' hw' (hid.2.2.2.2.1.trans hc)
  obtain ⟨a1, a2, -⟩ := a b hb hbeg
  have hi' : w'.intro = false := hid.2.2.1.trans h5
  have ht : tgt w' = 0 := by unfold tgt; rw [hi']; rfl
  rw [ht, fabs_neg] at a2
  exact ⟨v, w', hv, a1, hw', hi', a2⟩

/-- **Content selected again while its outro runs** (transition.reverse.outro-to-intro). In every reachable state, let the element `iid`
    be in content that the values after a flush select, and `m` be one of its `transition:` directives, whose unit was being removed. Then
    after the flush the same element, with the same transitions, is in shown content (it is not recreated), and a new intro of `m` has been requested that replaces the outro `o` that was
    running: it starts from the progress `p` that the outro has reached at that time, the outro is aborted then, and the intro lasts its duration ×
    |1 - `p`| (`IntroFrom`). From the flush on the outro does not dispatch `outroend`. -/
theorem outro_to_intro {S : St F} (h : Reach C S) (writes : List (Nat × Val)) (hf : (flush C S writes).u.failed = false) {iid : Nat} {ms : List Nat}
    (hsel : Sel (flush C S writes).u.var C.prog S.u.tree iid ms) {m : Nat} (hms : m ∈ ms) (hr : Removing S m) {y : UMgr} (hy : S.u.mgr? m = some y)
    (hin : y.dir.isIn = true) (ho : y.dir.isOut = true) :
    Shn (flush C S writes).u.tree iid ms ∧ ∃ o w r x, y.outroRun = some o ∧ S.u.run? o = some w ∧ w.intro = false ∧ w.aborted = false ∧
      S.u.run? r = none ∧ (flush C S writes).u.run? r = some x ∧ x.intro = true ∧ x.mgr = some m ∧ x.el = y.el ∧ x.cp = some o ∧
      IntroFrom C (flush C S writes) o r ∧ (∃ w', (flush C S writes).u.run? o = some w' ∧ w'.active = false) ∧
      ∀ S', Later C (flush C S writes) S' → ∃ L, S'.sub o = (flush C S writes).sub o ++ L ∧ ∀ e ∈ L, ∀ ev, e.act ≠ .finish ev := by
  have hs := flush_kept writes hf hsel
  have hf0 := flush_failed writes hf
  have h' := h.flush writes
  have d := reach_d h'
  obtain ⟨hin', hnr⟩ := shown_not_removing h' hs hms
  obtain ⟨o, w, h1, h2, hel, h4, h5, h6, h7, h8⟩ := removing_outro h hf0 hr hy ho
  obtain ⟨nb, same⟩ := shown_again h writes hf hr hin' hnr
  obtain ⟨y', hy', e1, e2⟩ := same_dir h writes hr hy
  have ho' := same y' o w hy' h2 h5 h4 h8
  have hal := mgr_alive h' hin' hy'
  -- an intro replaces the outro
  have hex : ∃ (r : Nat) (x : URun F), (flush C S writes).u.runs[r]? = some x ∧ x.cp = some o := by
    apply Classical.byContradiction
    intro hn
    exact nb ⟨y', hy', .inr (.inr (.inl ⟨by rw [e1]; exact hin, o, ho', fun r x hx hc => hn ⟨r, x, hx, hc⟩⟩))⟩
  obtain ⟨r, x, hx, hc⟩ := hex
  obtain ⟨hlt, w', hw', c1, -, c2⟩ := I.cps (reach_ok h').1 r x o hx hc
  obtain ⟨w2, hw2, hid⟩ := (flush_old h writes).1 o w h2
  rw [show (flush C S writes).u.run? o = some w' from hw'] at hw2; cases hw2
  have hxm : x.mgr = some m := c1.symm.trans (hid.2.1.trans h4)
  have hxi : x.intro = true := by
    have : w'.intro = false := hid.2.2.1.trans h5
    rw [this] at c2; cases hh : x.intro with
    | true => rfl
    | false => rw [hh] at c2; cases c2
  have hnew : S.u.run? r = none := by
    cases hh : S.u.run? r with
    | none => rfl
    | some x0 =>
      obtain ⟨x1, hx1, hid1⟩ := (flush_old h writes).1 r x0 hh
      rw [show (flush C S writes).u.run? r = some x from hx] at hx1; cases hx1
      exact absurd (hid1.2.2.2.2.1.symm.trans hc) (h7 r x0 hh)
  -- it is the last intro, so it has not been aborted before its configuration was called
  have hlast : y'.introRun = some r ∨ x.phase = .fin := by
    rcases d.l r x m y' hx hxi hxm hy' (by simp) with e | e | ⟨j, z, f1, f2, f3, f4⟩
    · exact .inl e
    · exact .inr e
    · have := d.q j z m y' o f2 f3 f4 hy' ho' (Nat.lt_trans hlt f1) (by simp)
      have := (reach_rest h').v.one r j x z o hx f2 hxi f3 hc this
      omega
  have hact : w'.active = false := by
    obtain ⟨v, hv, -, -, -, -, a, -⟩ := reversed_no_end h' hx hc
    rw [show (flush C S writes).u.run? o = some w' from hw'] at hv; cases hv
    rcases a with a | ⟨a, t, a'⟩
    · exact a
    · exfalso
      rcases hlast with e | e
      · rcases d.k m y' r x hy' hal (by rw [e1]; exact ho) e hx with b | b | ⟨q, z, b1, b2⟩
        · rw [a] at b; cases b
        · rw [b.1] at a'; cases a'
        · obtain ⟨hlt2, v, hv, b3, -, b4⟩ := I.cps (reach_ok h').1 q z r b1 b2
          rw [show (flush C S writes).u.runs[r]? = some x from hx] at hv; cases hv
          have hzi : z.intro = false := by rw [hxi] at b4; simpa using b4.symm
          obtain ⟨o2, b5, b6⟩ := d.p q z m y' b1 hzi (b3.symm.trans hxm) hy' (by simp)
          rw [ho'] at b5; cases b5; omega
      · rw [e] at a'; cases a'
  have hxe : x.el = y.el := by
    obtain ⟨-, v, hv, a, -⟩ := (reach_ok h').1.cp r x o hx hc
    rw [show (flush C S writes).u.runs[o]? = some w' from hw'] at hv; cases hv
    exact a.symm.trans (hid.1.trans hel)
  refine ⟨hs, o, w, r, x, h1, h2, h5, h6, hnew, hx, hxi, hxm, hxe, hc, fun S' hl b hb hbeg => ?_, ⟨w', hw', hact⟩, fun S' hl =>
    (deactivated_no_end h' hl hw' (.inl hact)).1⟩
  obtain ⟨h'', later⟩ := later_run h' hl
  obtain ⟨x', hx', hid', -⟩ := later r x hx
  obtain ⟨v, hv, -, -, -, a⟩ := reversal h'' hx' (hid'.2.2.2.2.1.trans hc)
  obtain ⟨a1, a2, -⟩ := a b hb hbeg
  have hi' : x'.intro = true := hid'.2.2.1.trans hxi
  have ht : tgt x' = 1 := by unfold tgt; rw [hi']; rfl
  rw [ht] at a2
  exact ⟨v, x', hv, a1, hx', hi', a2⟩

/-- **The element stays when time passes** (transition.reverse.outro-to-intro: the outro does not remove the content): the frames after the
    flush keep an element in shown content. -/
theorem shown_stays {S : St F} {T : F} (hf : (frame C S T).u.failed = false) {iid : Nat} {ms : List Nat} (h : Shn S.u.tree iid ms) :
    Shn (frame C S T).u.tree iid ms := frame_kept hf h

/-- A run that plays has a delay or a duration. -/
theorem play_dur {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {tm : Timing F} (hp : x.phase = .play tm) :
    (C.cfg x.cfg).immediate = false := by
  cases reach_life h hx with
  | before hl hi hp' _ _ => rw [hp] at hp'; cases hp'
  | after hl hi hb hK hf hf0 hE hr' _ =>
    rcases hE with ⟨-, hp', hd⟩ | ⟨T, k, b, -, hp', -⟩
    · cases hh : (C.cfg x.cfg).immediate with
      | false => rfl
      | true =>
        exfalso; apply hd
        have he := hb.eq
        have hu : (C.cfg x.cfg).duration = 0 := by
          simp only [Config.immediate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh; first | exact hh.1 | exact hh.2
        rw [he]; simp only [SvelteRender.Motion.startTiming]; rw [hu]; grind
    · rw [hp] at hp'; cases hp'

/-- **The run being reversed continues during the delay of the reversing run** (transition.reverse.delay). In every reachable state, a run `r` that
    waits to replace `c` has not aborted `c`, and on each animation frame after which `r` still waits, `c` plays on from its own start, with
    the call of `tick` for its progress at the time of the frame, or it has reached its end at or before this time. (`Done`: a run without delay and duration that finished in the
    flush that requested it.) `reversal` says that `r` then starts from the progress that `c` has at the start of `r`, which is the end of the delay. -/
theorem reverse_delay {S : St F} (h : Reach C S) {T : F} (hT : S.u.now ≤ T) {r : Nat} {x : URun F} {a : F} (hx : (frame C S T).u.run? r = some x)
    (hp : x.phase = .wait a) (hab : x.aborted = false) {c : Nat} (hc : x.cp = some c) :
    ∃ w, (frame C S T).u.run? c = some w ∧ (w.aborted = false ∨ Done C w) ∧
      ∀ w0 tm, S.u.run? c = some w0 → w0.phase = .play tm → (w.phase = .play tm ∨ (w.phase = .fin ∧ ((C.cfg w0.cfg).tick = true → tm.endsAt ≤ T))) ∧
        (w.phase = .play tm → (C.cfg w.cfg).tick = true → ∃ L, (frame C S T).sub c = S.sub c ++ L ∧
          L.filter (fun e => e.act.isFrame) = [⟨c, T, S.step + 1, .tick .frame (tm.progress T) (1 - tm.progress T)⟩]) := by
  have h' := h.frame T hT
  obtain ⟨-, w, hw, -, -, c1⟩ := I.cps (reach_ok h').1 r x c hx hc
  have hu : w.aborted = false ∨ Done C w := by
    cases hi : x.intro with
    | true => exact .inl ((reach_rest h').v.c r x a c w hx hp hab hi hc (by simp) hw)
    | false => exact (reach_d h').a r x a c w hx hp hab hi hc hw
  refine ⟨w, hw, hu, fun w0 tm hw0 hp0 => ⟨?_, fun hpl ht => ?_⟩⟩
  · obtain ⟨L0, -, -, -, m4⟩ := frame_run h hT c
    obtain ⟨w1, hw1, hid0, -, m5, -⟩ := m4 w0 hw0
    rw [show (frame C S T).u.run? c = some w from hw] at hw1; cases hw1
    have e0 := hid0.2.2.2.1
    rcases m5 (by rw [hp0]; exact fun _ => by simp) with e | e
    · exact .inl (e.trans hp0)
    · refine .inr ⟨e, fun ht => ?_⟩
      obtain ⟨w2, hw2, a⟩ := run_tick_end h hT hw0 hp0 ht
      rw [show (frame C S T).u.run? c = some w from hw] at hw2; cases hw2
      rcases a with a | ⟨a, -⟩ | ⟨-, a, -⟩
      · rcases hu with hu | hu
        · rw [a] at hu; cases hu
        · exact absurd hu.2 (by rw [show w.cfg = w0.cfg from e0]; simp [play_dur h hw0 hp0])
      · rw [e] at a; cases a
      · exact a
  · obtain ⟨L, l1, l2⟩ := run_tick h hT hw
    refine ⟨L, l1, ?_⟩
    have hna : w.aborted = false := by
      rcases hu with hu | hu
      · exact hu
      · rw [hu.1] at hpl; cases hpl
    rw [l2, hpl]; simp [hna, ht]

/-! ## `in:` and `out:` (sec-transitionin, sec-transitionout) -/

/-- **The direction of a transition** (transition.direction): the runs of a manager are intros only for `transition:` and `in:`, outros
    only for `transition:` and `out:`, and only a run of a `transition:` replaces, and so reverses, another run. -/
theorem direction {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {m : Nat} (hm : x.mgr = some m) :
    ∃ y, S.u.mgr? m = some y ∧ (x.intro = true → y.dir.isIn = true) ∧ (x.intro = false → y.dir.isOut = true) ∧
      (x.cp ≠ none → y.dir.isIn = true ∧ y.dir.isOut = true) := by
  have di := (reach_rest h).v.di
  obtain ⟨y, hy, a⟩ := (reach_d h).o r x m hx hm
  have b : x.intro = true → y.dir.isIn = true := fun hi => by
    obtain ⟨y', hy', b⟩ := di r x m hx hi hm
    rw [hy] at hy'; cases hy'; exact b
  refine ⟨y, hy, b, a, fun hc => ?_⟩
  · cases hc' : x.cp with
    | none => exact absurd hc' hc
    | some c =>
      obtain ⟨-, w, hw, c1, -, c2⟩ := I.cps (reach_ok h).1 r x c hx hc'
      obtain ⟨y2, hy2, a2⟩ := (reach_d h).o c w m hw (c1.trans hm)
      rw [hy] at hy2; cases hy2
      cases hi : x.intro with
      | true => exact ⟨b hi, a2 (by rw [c2, hi]; rfl)⟩
      | false =>
        obtain ⟨y3, hy3, b3⟩ := di c w m hw (by rw [c2, hi]; rfl) (c1.trans hm)
        rw [hy] at hy3; cases hy3
        exact ⟨b3, a hi⟩

/-- **The removal of content does nothing to an `in:` transition** (transition.inout.continue, sec-transitionout step 1): TransitionOut of a manager without the direction
    out changes no run and calls nothing. -/
theorem out_leaves_in (S : St F) (p : Nat) {m : Nat} {y : UMgr} (hy : S.u.mgr? m = some y) (ho : y.dir.isOut = false) :
    (transitionOut C p S m).u.runs = S.u.runs ∧ (transitionOut C p S m).log = S.log ∧ (transitionOut C p S m).tasks = S.tasks := by
  unfold transitionOut
  split
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [hy, ho, Bool.not_false, ↓reduceIte]
    refine ⟨?_, trivial, trivial⟩
    show (MotionU.decr S.u p).runs = _
    unfold MotionU.decr
    repeat' split
    all_goals rfl

/-- RunTransition adds a run with the given manager, direction and counterpart. -/
theorem runTransition_new (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool) (cp pend : Option Nat)
    (hi : ∀ i, cp = some i → i < S.u.runs.length) :
    ∃ w, (runTransition C S el m c d intro cp pend).u.runs[S.u.runs.length]? = some w ∧ w.cp = cp ∧ w.intro = intro ∧ w.mgr = m ∧ w.el = el := by
  have h1 : ∃ w, (pushRun C S el m c d intro cp pend).u.runs[S.u.runs.length]? = some w ∧ w.cp = cp ∧ w.intro = intro ∧ w.mgr = m ∧ w.el = el := by
    refine ⟨⟨el, m, intro, c, cp, .wait (S.u.now + (C.cfg c).delay), true, false, false, pend⟩, ?_, rfl, rfl, rfl, rfl⟩
    unfold pushRun
    cases cp with
    | none => cases d <;> simp [deactCp]
    | some i => cases d <;> simp [UState.setRun, deactCp, Nat.ne_of_lt (hi i rfl)]
  unfold runTransition
  dsimp only
  generalize pushRun C S el m c d intro cp pend = S1 at h1
  split
  · exact h1
  · unfold launch startRun
    obtain ⟨w, hw, a, b, b1, b2⟩ := h1
    simp only [UState.run?, hw]
    split
    · obtain ⟨w', hw', hid, -⟩ := (q_startRun C S1.u S.u.runs.length hw (by rw [a]; intro h; exact Nat.lt_irrefl _ (hi _ h))).1.fwd hw
      exact ⟨w', hw', hid.2.2.2.2.1.trans a, hid.2.2.1.trans b, hid.2.1.trans b1, hid.1.trans b2⟩
    · exact ⟨w, hw, a, b, b1, b2⟩

/-- **What a directive provides** (transition.direction), in every reachable state in which no transition function has thrown. When an intro is asked for, a manager with the direction in
    requests an intro, which replaces the [[OutroRun]], if any, and a manager without it requests nothing. When an outro is asked for, a manager with the direction out requests an outro, which
    replaces the [[IntroRun]], if any, and a manager without it requests nothing. (The hypotheses on the states after the operation say that the transition function has not thrown.) -/
theorem provides {S : St F} (h : Reach C S) (hf : S.u.failed = false) {m : Nat} {y : UMgr} (hy : S.u.mgr? m = some y) (p : Nat) :
    (y.dir.isIn = true → (transitionIn C S m).u.failed = false → ∃ w, (transitionIn C S m).u.run? S.u.runs.length = some w ∧ w.intro = true ∧
      w.mgr = some m ∧ w.el = y.el ∧ w.cp = y.outroRun) ∧
    (y.dir.isIn = false → (transitionIn C S m).u.runs.length = S.u.runs.length) ∧
    (y.dir.isOut = true → (transitionOut C p S m).u.failed = false → ∃ w, (transitionOut C p S m).u.run? S.u.runs.length = some w ∧ w.intro = false ∧
      w.mgr = some m ∧ w.el = y.el ∧ w.cp = y.introRun) ∧
    (y.dir.isOut = false → (transitionOut C p S m).u.runs.length = S.u.runs.length) := by
  have mo : ∀ i, y.outroRun = some i → i < S.u.runs.length := fun i hi => by
    obtain ⟨w, hw, -⟩ := I.Mo (reach_ok h).1 m y i hy hi; exact (List.getElem?_eq_some_iff.mp hw).1
  have mi : ∀ i, y.introRun = some i → i < S.u.runs.length := fun i hi => by
    obtain ⟨w, hw, -⟩ := I.Mi (reach_ok h).1 m y i hy hi; exact (List.getElem?_eq_some_iff.mp hw).1
  refine ⟨fun hin h2 => ?_, fun hin => ?_, fun ho h2 => ?_, fun ho => by rw [(out_leaves_in S p hy ho).1]⟩
  · unfold transitionIn at h2 ⊢
    rw [ite_eq_right (by simp [hf])] at h2 ⊢
    simp only [hy, hin, Bool.false_eq_true, ite_false, Bool.not_true] at h2 ⊢
    generalize hu : (if (!y.dir.isOut) = true then MotionU.abortOpt { S.u with inert := S.u.inert.filter (· != y.el) } y.introRun
      else { S.u with inert := S.u.inert.filter (· != y.el) }) = u at h2 ⊢
    have hl : u.runs.length = S.u.runs.length := by
      rw [← hu]; split
      · exact (Sp.abortOpt _ _).len
      · rfl
    have hr : (MotionU.getConfig C.u u m).1.runs = u.runs := MotionU.Rows091321.getConfig_runs _ m
    split
    · rename_i hn; rw [hn] at h2; simp at h2
    · rename_i cd _
      have := runTransition_new (C := C) { S with u := (MotionU.getConfig C.u u m).1 } y.el (some m) cd.1 cd.2 true y.outroRun none
        (fun i hi => by rw [hr, hl]; exact mo i hi)
      simp only [hr, hl] at this
      obtain ⟨w, a, b, c, d, e⟩ := this
      exact ⟨w, a, c, d, e, b⟩
  · unfold transitionIn
    split
    · rfl
    simp only [hy, hin, Bool.not_false, ↓reduceIte]
    split
    · unfold resetRun
      split
      · split <;> exact (Sp.abort _ _).len
      · exact (Sp.abort _ _).len
    · rfl
  · unfold transitionOut at h2 ⊢
    rw [ite_eq_right (by simp [hf])] at h2 ⊢
    simp only [hy, ho, Bool.false_eq_true, ite_false, Bool.not_true] at h2 ⊢
    have hr : (MotionU.getConfig C.u { S.u with inert := y.el :: S.u.inert.filter (· != y.el) } m).1.runs = S.u.runs :=
      MotionU.Rows091321.getConfig_runs _ m
    split
    · rename_i hn; rw [hn] at h2; simp at h2
    · rename_i cd _
      have := runTransition_new (C := C) { S with u := (MotionU.getConfig C.u { S.u with inert := y.el :: S.u.inert.filter (· != y.el) } m).1 }
        y.el (some m) cd.1 cd.2 false y.introRun (some p) (fun i hi => by rw [hr]; exact mi i hi)
      simp only [hr] at this
      obtain ⟨w, a, b, c, d, e⟩ := this
      exact ⟨w, a, c, d, e, b⟩

/-- A run that finished and was not deactivated has dispatched its end event. -/
theorem end_event {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) (hp : x.phase = .fin) (ha : x.active = true) :
    ∃ e ∈ S.sub r, e.act = .finish (endEv x) := by
  cases reach_life h hx with
  | before hl hi hp' _ _ => rw [hp] at hp'; cases hp'
  | after hl hi hb hK hf hf0 hE hr' _ =>
    rcases hE with ⟨-, hp', -⟩ | ⟨T, k, b, hE, -, -, hb', -⟩
    · rw [hp] at hp'; cases hp'
    · refine ⟨⟨r, T, k, .finish (endEv x)⟩, ?_, rfl⟩
      rw [hl, hE, hb' ha]
      simp [ents, finActs]

/-- **An intro of `in:` is not stopped when its content is removed** (transition.inout.continue). In every reachable state, let `m` be a transition with only the
    direction in of an element that is still in the tree, in shown content or in a unit that is being removed, and `i` a run of `m` after which
    no other one was requested. Then `i` is an intro that has not been deactivated and is not aborted before it has finished: it plays on (`run_tick`,
    `run_tick_end`), and when it has finished, `introend` has been dispatched. -/
theorem in_continues {S : St F} (h : Reach C S) (hf : S.u.failed = false) {m : Nat} (hm : m ∈ mansI (itsL S.u.tree)) {y : UMgr}
    (hy : S.u.mgr? m = some y) (ho : y.dir.isOut = false) {i : Nat} {x : URun F} (hx : S.u.run? i = some x) (hxm : x.mgr = some m)
    (hlast : ∀ (j : Nat) (z : URun F), i < j → S.u.run? j = some z → z.mgr ≠ some m) :
    x.intro = true ∧ x.active = true ∧ (x.phase = .fin ∨ x.aborted = false) ∧ (x.phase = .fin → ∃ e ∈ S.sub i, e.act = .finish (some .introend)) := by
  have d := reach_d h
  have hi : x.intro = true := by
    obtain ⟨y', hy', a⟩ := d.o i x m hx hxm
    rw [show S.u.mgrs[m]? = some y from hy] at hy'; cases hy'
    cases hh : x.intro with
    | true => rfl
    | false => rw [a hh] at ho; cases ho
  have hact : x.active = true := by
    cases ha : x.active with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨p, hp, e⟩ := reach_rep h i x.cp (by unfold sig; rw [List.getElem?_map, show S.u.runs[i]? = some x from hx, ← ha]; rfl)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
      obtain ⟨q, hq, hz⟩ := List.getElem_of_mem hz
      have hz : S.u.runs[q]? = some z := by rw [List.getElem?_eq_getElem hq, hz]
      obtain ⟨hlt, v, hv, c1, -⟩ := I.cps (reach_ok h).1 q z i hz e
      rw [show S.u.runs[i]? = some x from hx] at hv; cases hv
      exact hlast q z hlt hz (c1.symm.trans hxm)
  refine ⟨hi, hact, ?_, fun hp => ?_⟩
  · cases ha : x.aborted with
    | false => exact .inr rfl
    | true =>
      rcases d.g i x m y hx hi hxm hy ho (mgr_alive h hm hy) hf ha (by simp) with e | ⟨j, z, e1, e2, e3⟩
      · exact .inl e
      · exact absurd e3 (hlast j z e1 e2)
  · obtain ⟨e, he, a⟩ := end_event h hx hp hact
    refine ⟨e, he, a.trans ?_⟩
    unfold endEv; simp [hxm, hi]

/-- **Content with `in:` or `out:` selected again while it is being removed** (transition.inout.restart). In every reachable state, let the element `iid` be in content that
    the values after a flush select, and `m` one of its transitions, whose unit was being removed. After the flush the element is in shown content;
    for `out:` the outro `o` that was running is aborted, which removes its styles for good and stops its calls of `tick`, and ResetRun has called `tick` with 1 and 0 in this flush;
    for `in:` a new intro has been requested that replaces no run: when it starts, it starts from progress 0 and lasts the whole duration. -/
theorem inout_restart (H : Host F) {S : St F} (h : Reach C S) (writes : List (Nat × Val)) (hf : (flush C S writes).u.failed = false) {iid : Nat} {ms : List Nat}
    (hsel : Sel (flush C S writes).u.var C.prog S.u.tree iid ms) {m : Nat} (hms : m ∈ ms) (hr : Removing S m) {y : UMgr} (hy : S.u.mgr? m = some y) :
    Shn (flush C S writes).u.tree iid ms ∧
    (y.dir.isIn = false → y.dir.isOut = true → ∃ o w w', y.outroRun = some o ∧ S.u.run? o = some w ∧ w.intro = false ∧ w.aborted = false ∧
      (flush C S writes).u.run? o = some w' ∧ w'.aborted = true ∧
      ((C.cfg w'.cfg).tick = true → ∃ e ∈ (flush C S writes).sub o, e.act = .tick .reset 1 0 ∧ e ∉ S.log) ∧
      ∀ S', Later C (flush C S writes) S' → (∀ p, runValue H S' o p = none) ∧
        ∃ L, S'.sub o = (flush C S writes).sub o ++ L ∧ ∀ e ∈ L, (∀ t u, e.act ≠ .tick .frame t u) ∧ ∀ ev, e.act ≠ .finish ev) ∧
    (y.dir.isIn = true → y.dir.isOut = false → ∃ r x, S.u.run? r = none ∧ (flush C S writes).u.run? r = some x ∧ x.intro = true ∧ x.mgr = some m ∧ x.cp = none ∧
      ∀ S', Later C (flush C S writes) S' → (∃ e ∈ S'.sub r, e.act.isBegin = true) → ∃ x' s, S'.u.run? r = some x' ∧
        Started C S' r x' 0 s (C.cfg x'.cfg).duration) := by
  have hs := flush_kept writes hf hsel
  have hf0 := flush_failed writes hf
  have h' := h.flush writes
  obtain ⟨hin', hnr⟩ := shown_not_removing h' hs hms
  obtain ⟨nb, same⟩ := shown_again h writes hf hr hin' hnr
  obtain ⟨y', hy', e1, e2⟩ := same_dir h writes hr hy
  refine ⟨hs, fun hin ho => ?_, fun hin ho => ?_⟩
  · obtain ⟨o, w, h1, h2, hel, h4, h5, h6, h7, h8⟩ := removing_outro h hf0 hr hy ho
    have ho' := same y' o w hy' h2 h5 h4 h8
    have rst : Reset C (flush C S writes) o := by
      apply Classical.byContradiction
      intro hn
      exact nb ⟨y', hy', .inr (.inl ⟨by rw [e1]; exact hin, o, ho', hn⟩)⟩
    obtain ⟨w', hw', a1, a2⟩ := rst
    refine ⟨o, w, w', h1, h2, h5, h6, hw', a1, fun ht => ?_, fun S' hl => ?_⟩
    · obtain ⟨e, he, b1, b2⟩ := a2 ht
      refine ⟨e, mem_sub.mpr ⟨he, b1⟩, b2, fun hold => ?_⟩
      have hold := mem_sub.mpr ⟨hold, b1⟩
      have key : ∀ rs : List (Ent F), (rs ≠ [] → w.aborted = true ∧ w.intro = false) → rs = [] := by
        intro rs hrs
        cases rs with
        | nil => rfl
        | cons q rs => rw [(hrs (by simp)).1] at h6; cases h6
      cases reach_life h h2 with
      | before hl hi _ hrr ha =>
        rw [hl, key _ ha] at hold
        simp only [List.append_nil, List.mem_append] at hold
        rcases hold with h1 | h1
        · have := (mem_ents h1).2.2.2; simp [b2] at this
        · have := (ini_acts hi h1).1; simp [b2] at this
      | after hl hi hb hK hf hf0 hE hrr ha =>
        rw [hl, key _ ha] at hold
        simp only [List.append_nil, List.mem_append] at hold
        rcases hold with (((h1 | h1) | h1) | h1) | h1
        · have := (mem_ents h1).2.2.2; simp [b2] at this
        · have := (ini_acts hi h1).1; simp [b2] at this
        · rcases List.mem_cons.mp (mem_ents h1).2.2.2 with h2 | h2
          · rw [b2] at h2; cases h2
          · rcases K_acts hK h2 with ⟨-, h3, -⟩ | ⟨-, t, h3⟩ <;> (rw [b2] at h3; cases h3)
        · have := (hf.2 e h1).2.2; rw [b2] at this; cases this
        · rcases (E_acts (p := _) (q := _) hE h1).1 with h2 | h2 <;> (rw [b2] at h2; cases h2)
    · obtain ⟨-, b1, b2, -⟩ := aborted_silent H h' hl hw' a1
      exact ⟨b1, b2⟩
  · have hex : ∃ (r : Nat) (x : URun F), (flush C S writes).u.runs[r]? = some x ∧ S.u.runs.length ≤ r ∧ x.mgr = some m ∧ x.intro = true := by
      apply Classical.byContradiction
      intro hn
      refine nb ⟨y', hy', .inr (.inr (.inr (.inl ⟨by rw [e1]; exact hin, by rw [e1]; exact ho, ⟨hr, y, hy, e1.symm⟩, fun r x hx hle hxm => ?_⟩)))⟩
      cases hh : x.intro with
      | false => rfl
      | true => exact absurd ⟨r, x, hx, hle, hxm, hh⟩ hn
    obtain ⟨r, x, hx, hle, hxm, hxi⟩ := hex
    have hc : x.cp = none := by
      cases hh : x.cp with
      | none => rfl
      | some c =>
        exfalso
        obtain ⟨y2, hy2, -, -, a⟩ := direction h' hx hxm
        rw [hy'] at hy2; cases hy2
        have := (a (by rw [hh]; simp)).2
        rw [e1, ho] at this; cases this
    refine ⟨r, x, List.getElem?_eq_none hle, hx, hxi, hxm, hc, fun S' hl hb => ?_⟩
    obtain ⟨h'', later⟩ := later_run h' hl
    obtain ⟨x', hx', hid, -⟩ := later r x hx
    obtain ⟨t1, s, d, st, -⟩ := run_easing h'' hx' hb
    have ht : tgt x' = 1 := by unfold tgt; rw [hid.2.2.1, hxi]; rfl
    have h0 : t1 = 0 := by rw [st.alone (hid.2.2.2.2.1.trans hc), ht]; grind
    have hd := st.dur
    have : fabs ((1 : F) - 0) = 1 := by unfold fabs; split <;> grind
    rw [ht, h0, this] at hd
    have hd : d = (C.cfg x'.cfg).duration := by rw [hd]; grind
    subst h0 hd
    exact ⟨x', s, hx', st⟩

/-! ## Content that is destroyed without waiting (sec-stoptransitions) -/

/-- **StopTransitions aborts the runs that a manager holds** (transition.stop, for these runs): in every reachable state the [[IntroRun]] and the
    [[OutroRun]] of a manager whose element has been destroyed are aborted. So they give no styles, their logs get no call of `tick` on a frame and no end event, and
    the call of `tick` for the end of the run never comes when they had not finished. (That the other runs of the manager
    are aborted too, such as a run that one of them waits to replace, is `SvelteRender.Pkg13Transitions11.stop`.) -/
theorem stop_held (H : Host F) {S S' : St F} (h : Reach C S) (hl : Later C S S') {m : Nat} {y : UMgr} (hy : S.u.mgr? m = some y) (ha : y.alive = false)
    {i : Nat} (hi : y.introRun = some i ∨ y.outroRun = some i) : ∃ x, S.u.run? i = some x ∧ x.aborted = true ∧ (∀ p, runValue H S' i p = none) ∧
    (∃ L, S'.sub i = S.sub i ++ L ∧ ∀ e ∈ L, (∀ t u, e.act ≠ .tick .frame t u) ∧ ∀ ev, e.act ≠ .finish ev) ∧
    (x.phase ≠ .fin → ∀ e ∈ S'.sub i, (∀ t u, e.act ≠ .tick .final t u) ∧ ∀ ev, e.act ≠ .finish ev) := by
  have hx : ∃ x, S.u.run? i = some x ∧ x.mgr = some m := by
    rcases hi with hi | hi
    · obtain ⟨x, hx, hm, -⟩ := I.Mi (reach_ok h).1 m y i hy hi; exact ⟨x, hx, hm⟩
    · obtain ⟨x, hx, hm, -⟩ := I.Mo (reach_ok h).1 m y i hy hi; exact ⟨x, hx, hm⟩
  obtain ⟨x, hx, hm⟩ := hx
  have hab := (reach_d h).h i x m y hx hm hy ha
  obtain ⟨-, a, b, c⟩ := aborted_silent H h hl hx hab
  exact ⟨x, hx, hab, a, b, c⟩

end SvelteRender.Pkg13Transitions07
