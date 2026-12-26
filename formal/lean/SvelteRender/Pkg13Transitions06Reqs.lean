/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: the theorems for the requirements of
  sec-transition-run-requirements about styles (transition.run.css, transition.run.css-upfront, transition.run.fill,
  transition.run.intro-initial-state); those for transition.run.css-parse are in `Pkg13Transitions06Css.lean`.

  `Reach C S` is any state after `mount` and any flushes and animation frames, for every template, all configurations,
  every easing function and every number of keyframes, and `H` is any `css` function and any interpolation of values.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions06Css
import SvelteRender.Pkg13Transitions06Reach

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions06

open Lean.Grind
open SvelteRender.Motion (Config Timing startTiming keyframeProgress natF fabs)
open SvelteRender.MotionU (UState URun UMgr Phase INode tOfL)
open SvelteRender.MotionU.Rows091321 (tgt progR)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions03 (itsL)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F} (H : Host F)

/-! ## The calls of `css` in the log of a run -/

/-- The keyframes that StartRun gives to an animation: those of TransitionKeyframes for a duration other than 0, the
    styles of `css(0, 1)` for an outro of duration 0, and none for an intro of duration 0 (sec-startrun steps 5 and 6). -/
def startKfs (C : Ctx F) (x : URun F) (tm : Timing F) : List Keyframe :=
  if (C.cfg x.cfg).css = true then
    if tm.dur = 0 then (if x.intro then [] else [parseTransitionCss (H.css x.cfg 0 1)])
    else transitionKeyframes (H.css x.cfg) tm.easing tm.t1 tm.delta (C.kf tm.dur + 1)
  else []

theorem started_before {S : St F} {r : Nat} {x : URun F} {t0 : F} {k0 : Nat} {d : Bool} {ini rs : List (Ent F)} {p : Prop}
    (hl : S.sub r = ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini ++ rs)
    (hi : ini = [] ∨ (ini = ents r t0 k0 (initActs C x) ∧ p)) (hr : ∀ e ∈ rs, e.act = .tick .reset 1 0) :
    started H S r x.cfg = [] := by
  unfold started; rw [hl]
  apply filterMap_none
  intro e he
  simp only [List.mem_append] at he
  rcases he with (h1 | h1) | h1
  · have := (mem_ents h1).2.2.2; simp only [List.mem_singleton] at this; simp [cssOf, this]
  · rcases (ini_acts hi h1).1 with h2 | h2 <;> simp [cssOf, h2, CssKind.isInit]
  · simp [cssOf, hr e h1]

theorem started_after {S : St F} {r : Nat} {x : URun F} {t0 : F} {k0 : Nat} {d : Bool} {ini rs : List (Ent F)} {p : Prop}
    {tm : Timing F} {k : Nat} {K : List (Act F)} {fr E : List (Ent F)} {p1 : Prop} {q1 : F → Nat → Bool → Prop}
    (hl : S.sub r = ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini ++ ents r tm.start k (.begin (startEv x) :: K) ++ fr ++ E ++ rs)
    (hi : ini = [] ∨ (ini = ents r t0 k0 (initActs C x) ∧ p))
    (hK : K = if tm.dur = 0 then stillActs C x else keyActs C x tm) (hf : FrOK C x tm fr)
    (hE : (E = [] ∧ p1) ∨ ∃ T k' b, E = ents r T k' (finActs C x b) ∧ x.phase = .fin ∧ q1 T k' b)
    (hr : ∀ e ∈ rs, e.act = .tick .reset 1 0) :
    started H S r x.cfg = startKfs H C x tm := by
  unfold started; rw [hl]
  simp only [List.filterMap_append]
  rw [filterMap_none (l := ents r t0 k0 _), filterMap_none (l := ini), filterMap_none (l := fr), filterMap_none (l := E),
    filterMap_none (l := rs)]
  · simp only [List.nil_append, List.append_nil]
    rw [hK]; unfold startKfs
    by_cases hd : tm.dur = 0
    · rw [ite_eq_left hd, ite_eq_left hd]
      unfold stillActs
      cases hc : (C.cfg x.cfg).css <;> cases hx : x.intro <;> rfl
    · rw [ite_eq_right hd, ite_eq_right hd]
      unfold keyActs
      cases hc : (C.cfg x.cfg).css
      · simp [ents, cssOf]
      · rw [ite_eq_left rfl, ite_eq_left rfl]
        simp only [ents, keyframeProgress, List.map_cons, List.map_map, List.filterMap_cons, cssOf, List.filterMap_map, transitionKeyframes]
        rw [← List.filterMap_eq_map]
        congr 1
  · intro e he; simp [cssOf, hr e he]
  · intro e he; rcases (E_acts hE he).1 with h1 | h1 <;> simp [cssOf, h1]
  · intro e he; simp [cssOf, (hf.2 e he).2.2]
  · intro e he; rcases (ini_acts hi he).1 with h1 | h1 <;> simp [cssOf, h1, CssKind.isInit]
  · intro e he; have := (mem_ents he).2.2.2; simp only [List.mem_singleton] at this; simp [cssOf, this]

theorem lookup_getLast {css : F → F → String} {ea : F → F} {t1 dl : F} {n : Nat} (hn : 0 < n) :
    (transitionKeyframes css ea t1 dl n).getLast? = some (parseTransitionCss (css (t1 + dl * ea 1) (1 - (t1 + dl * ea 1)))) := by
  have : (natF n / natF n : F) = 1 := by have := natF_ne (F := F) hn; grind
  unfold transitionKeyframes
  rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_append]
  simp [this]

/-! ## The styles while a run plays (transition.run.css) -/

/-- **While a run with a `css` plays, the property `p` has the value of the keyframe effect with the keyframes of
    TransitionKeyframes at the elapsed time** (transition.run.css): `s` is the time at which the run started, from the
    progress `t1`, `d` the duration of the run, and the keyframes are the parsed results of `css(t, 1 - t)` for
    t = t1 + Δ × easing(k / n), k = 0, ..., n. A run without a `css` gives no styles. -/
theorem run_css {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {tm : Timing F}
    (hp : x.phase = .play tm) (hab : x.aborted = false) :
    ((C.cfg x.cfg).css = false → ∀ p, runValue H S r p = none) ∧
    ∃ t1 s d n, Started C S r x t1 s d ∧ d ≠ 0 ∧ 0 < n ∧ s ≤ S.u.now ∧ S.u.now < s + d ∧
      ((C.cfg x.cfg).css = true → ∀ p, runValue H S r p =
        keyframeValue H p (transitionKeyframes (H.css x.cfg) (C.cfg x.cfg).easing t1 (tgt x - t1) n) ((S.u.now - s) / d)) := by
  have hn := (MotionU.Liveness.nextDue_none S.u S.u.now (reach_ok h).2.1 r x hx hab).2 tm hp
  have hs := play_start h hx hp
  cases reach_life h hx with
  | before hl' hi hp' hr ha => rw [hp] at hp'; cases hp'
  | @after t0 k0 d ini rs tm' k K fr E hl' hi hb hK hf hf0 hE hr ha =>
    have hst := started_after H hl' hi hK hf hE hr
    have hv : ∀ p, runValue H S r p = keyframeValue H p (startKfs H C x tm) ((S.u.now - tm.start) / tm.dur) ∧ tm' = tm ∧ tm.dur ≠ 0 := by
      intro p
      rcases hE with ⟨-, h1, h2⟩ | ⟨T, k', b, -, h1, -⟩ <;> rw [hp] at h1 <;> cases h1
      refine ⟨?_, rfl, h2⟩
      rw [← hst]; unfold runValue; rw [hx]; simp only [hab, hp]; rfl
    obtain ⟨-, rfl, hd⟩ := hv ""
    replace hv := fun p => (hv p).1
    have htgt : tm'.target = tgt x := by rw [hb.eq]; rfl
    have hea : tm'.easing = (C.cfg x.cfg).easing := by rw [hb.eq]; rfl
    have hdu : tm'.dur = (C.cfg x.cfg).duration * fabs (tgt x - tm'.t1) := by rw [congrArg Timing.dur hb.eq]; rfl
    constructor
    · intro hc p
      rw [hv]; unfold startKfs; rw [ite_eq_right (by simp [hc])]
      exact keyframeValue_none H (by simp) _
    · refine ⟨tm'.t1, tm'.start, tm'.dur, C.kf tm'.dur + 1, ⟨?_, hb.t1.1, hb.t1.2, hdu⟩, hd, Nat.succ_pos _, hs, hn, fun hc p => ?_⟩
      · exact ⟨⟨r, tm'.start, k, .begin (startEv x)⟩, by rw [hl']; simp [ents], rfl, rfl⟩
      · rw [hv]; unfold startKfs; rw [ite_eq_left hc, ite_eq_right hd, hea, Timing.delta, htgt]

theorem kfs_get {css : F → F → String} {ea : F → F} {t1 dl : F} {n k : Nat} (h : k ≤ n) :
    (transitionKeyframes css ea t1 dl n)[k]? =
      some (parseTransitionCss (css (t1 + dl * ea (natF k / natF n)) (1 - (t1 + dl * ea (natF k / natF n))))) := by
  unfold transitionKeyframes
  rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl

theorem kfs_len {css : F → F → String} {ea : F → F} {t1 dl : F} {n : Nat} : (transitionKeyframes css ea t1 dl n).length = n + 1 := by
  simp [transitionKeyframes]

/-- **With identity easing, the styles at elapsed time e are those of `css(t, 1 - t)` for t = t1 + Δ × e / d, interpolated
    between sampled keyframes** (transition.run.css). `g t` is the value of the property `p` in the result of
    `css(t, 1 - t)`. There is a division of the duration into `n` equal intervals such that the value at an end of an interval is
    exactly `g t` for the progress t at that time, and inside an interval it is the interpolation of the
    values `g` at its two ends, at the fraction of the interval that has elapsed. -/
theorem run_css_identity {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {tm : Timing F}
    (hp : x.phase = .play tm) (hab : x.aborted = false) (hc : (C.cfg x.cfg).css = true) (hid : (C.cfg x.cfg).easing = fun t => t)
    (p : String) :
    ∃ t1 s d n, Started C S r x t1 s d ∧ d ≠ 0 ∧ 0 < n ∧
      let e := S.u.now - s
      let g := fun t => (parseTransitionCss (H.css x.cfg t (1 - t))).lookup p
      (0 ≤ e ∧ e < d) ∧
      (∀ k v, k ≤ n → e = d * (natF k / natF n) → g (t1 + (tgt x - t1) * (e / d)) = some v → runValue H S r p = some v) ∧
      ∀ k a b, k < n → d * (natF k / natF n) ≤ e → e < d * (natF (k + 1) / natF n) →
        g (t1 + (tgt x - t1) * (natF k / natF n)) = some a → g (t1 + (tgt x - t1) * (natF (k + 1) / natF n)) = some b →
        runValue H S r p = H.mix p (some a) (some b) (e / d * natF n - natF k) := by
  obtain ⟨-, t1, s, d, n, hs, hd, hn, h1, h2, h3⟩ := run_css H h hx hp hab
  have hn0 := natF_ne (F := F) hn
  have hnp := SvelteRender.Motion.natF_pos (F := F) n hn
  have hdp : 0 < d := by grind
  refine ⟨t1, s, d, n, hs, hd, hn, ⟨by grind, by grind⟩, ?_, ?_⟩
  · intro k v hk he hg
    have hq : (S.u.now - s) / d = natF k / natF n := by rw [he]; grind
    rw [h3 hc p, hq]
    refine keyframeValue_at H kfs_len hn (kfs_get hk) ?_
    rw [hid]; dsimp only; rw [← hq]; exact hg
  · intro k a b hk hlo hhi ha hb
    have hm : ∀ z : F, d * (z / natF n) = z * (d / natF n) := by intro z; grind
    have hdn : 0 < d / natF n := by
      rcases Classical.em ((0 : F) < d / natF n) with h | h
      · exact h
      · replace h : d / natF n ≤ 0 := by grind
        have h5 := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hnp)
        have h6 : d / natF n * natF n = d := by grind
        rw [h6] at h5; grind
    have hy : (S.u.now - s) / d = ((S.u.now - s) / d * natF n) / natF n := by grind
    have hz : S.u.now - s = ((S.u.now - s) / d * natF n) * (d / natF n) := by grind
    rw [h3 hc p, hy]
    generalize (S.u.now - s) / d * natF n = y at hz ⊢
    rw [hz, hm] at hlo hhi
    have l1 : natF k ≤ y := by
      rcases Classical.em (y < natF k) with h | h
      · have := OrderedRing.mul_lt_mul_of_pos_right h hdn; grind
      · grind
    have l2 : y < natF (k + 1) := by
      rcases Classical.em (y < natF (k + 1)) with h | h
      · exact h
      · replace h : natF (k + 1) ≤ y := by grind
        have := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hdn); grind
    rw [keyframeValue_between H kfs_len (kfs_get (Nat.le_of_lt hk)) (kfs_get hk) (by rw [hid]; exact ha) (by rw [hid]; exact hb) l1 l2]
    congr 1; grind

/-! ## When `css` is called (transition.run.css-upfront) -/

/-- **`css` is called only when a run starts, or, for an intro without counterpart, when it is requested, at the
    beginning of its delay** (transition.run.css-upfront): every call has the clock time and the step (flush or
    animation frame) of the start of its run, or of the request. -/
theorem css_upfront {S : St F} (h : Reach C S) {e : Ent F} (he : e ∈ S.log) {k : CssKind} {t u : F} (hk : e.act = .css k t u) :
    (∃ q ∈ S.log, q.run = e.run ∧ q.act.isBegin = true ∧ q.time = e.time ∧ q.step = e.step) ∨
    (k = .init ∧ (∃ x, S.u.run? e.run = some x ∧ x.intro = true ∧ x.cp = none) ∧
      ∃ q ∈ S.log, q.run = e.run ∧ q.act.isReq = true ∧ q.time = e.time ∧ q.step = e.step) := by
  obtain ⟨x, hx⟩ := run_of_entry h he
  have hms : e ∈ S.sub e.run := mem_sub.mpr ⟨he, rfl⟩
  have hini : ∀ {ini : List (Ent F)} {t0 : F} {k0 : Nat} {d : Bool} {l : List (Ent F)},
      (ini = [] ∨ (ini = ents e.run t0 k0 (initActs C x) ∧ x.intro = true ∧ x.cp = none ∧ (C.cfg x.cfg).immediate = false)) →
      S.sub e.run = ents e.run t0 k0 [.request x.el x.intro x.cfg d] ++ l → e ∈ ini →
      (k = .init ∧ (∃ x, S.u.run? e.run = some x ∧ x.intro = true ∧ x.cp = none) ∧
        ∃ q ∈ S.log, q.run = e.run ∧ q.act.isReq = true ∧ q.time = e.time ∧ q.step = e.step) := by
    intro ini t0 k0 d l hi hl h1
    obtain ⟨h2, h3, h4, h5, h6, -⟩ := ini_acts hi h1
    refine ⟨?_, ⟨x, hx, h5, h6⟩, ⟨e.run, t0, k0, .request x.el x.intro x.cfg d⟩, ?_, rfl, rfl, h3.symm, h4.symm⟩
    · rcases h2 with h2 | h2 <;> rw [hk] at h2 <;> cases h2; rfl
    · exact (mem_sub.mp (show _ ∈ S.sub e.run by rw [hl]; simp [ents])).1
  cases reach_life h hx with
  | before hl' hi hp hr ha =>
    have hm := hms
    rw [hl'] at hm
    simp only [List.mem_append] at hm
    rcases hm with (h1 | h1) | h1
    · have := (mem_ents h1).2.2.2; simp [hk] at this
    · exact .inr (hini hi (by rw [hl', List.append_assoc]) h1)
    · have := hr e h1; simp [hk] at this
  | @after t0 k0 d ini rs tm k K fr E hl' hi hb hK hf hf0 hE hr ha =>
    have hm := hms
    rw [hl'] at hm
    simp only [List.mem_append] at hm
    rcases hm with ((((h1 | h1) | h1) | h1) | h1) | h1
    · have := (mem_ents h1).2.2.2; simp [hk] at this
    · exact .inr (hini hi (by rw [hl']; simp only [List.append_assoc]; rfl) h1)
    · obtain ⟨-, a1, a2, -⟩ := mem_ents h1
      refine .inl ⟨⟨e.run, tm.start, k, .begin (startEv x)⟩, ?_, rfl, rfl, a1.symm, a2.symm⟩
      exact (mem_sub.mp (show _ ∈ S.sub e.run by rw [hl']; simp [ents])).1
    · have := (hf.2 e h1).2.2; simp [hk] at this
    · have := (E_acts hE h1).1; simp [hk] at this
    · have := hr e h1; simp [hk] at this

theorem begin_unique {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {a b : Ent F}
    (ha : a ∈ S.sub r) (hb : b ∈ S.sub r) (h1 : a.act.isBegin = true) (h2 : b.act.isBegin = true) : a = b := by
  cases reach_life h hx with
  | before hl' hi hp hr _ => rw [(not_begun_before hl' hi hr a ha).1] at h1; cases h1
  | @after t0 k0 d ini rs tm k K fr E hl' hi hb' hK hf hf0 hE hr _ =>
    have key : ∀ e ∈ S.sub r, e.act.isBegin = true → e = ⟨r, tm.start, k, .begin (startEv x)⟩ := by
      intro e he hh
      rw [hl'] at he
      simp only [List.mem_append] at he
      rcases he with ((((h1 | h1) | h1) | h1) | h1) | h1
      · have := (mem_ents h1).2.2.2; simp only [List.mem_singleton] at this; simp [this, Act.isBegin] at hh
      · rcases (ini_acts hi h1).1 with h2 | h2 <;> simp [h2, Act.isBegin] at hh
      · rcases List.mem_cons.mp (show e ∈ ⟨r, tm.start, k, .begin (startEv x)⟩ :: ents r tm.start k K from h1) with h2 | h2
        · exact h2
        · rcases K_acts hK (mem_ents h2).2.2.2 with ⟨-, h3, -⟩ | ⟨-, t, h3⟩ <;> simp [h3, Act.isBegin] at hh
      · simp [(hf.2 e h1).2.2, Act.isBegin] at hh
      · rcases (E_acts hE h1).1 with h2 | h2 <;> simp [h2, Act.isBegin] at hh
      · simp [hr e h1, Act.isBegin] at hh
    rw [key a ha h1, key b hb h2]

/-- What one step adds to the log of a run. -/
theorem step_adds {S S' : St F} (h : Reach C S) (hs : (∃ ws, S' = flush C S ws) ∨ ∃ T, S.u.now ≤ T ∧ S' = frame C S T) (r : Nat) :
    ∃ L, S'.sub r = S.sub r ++ L ∧ ∀ e ∈ L, e.step = S.step + 1 := by
  rcases hs with ⟨ws, rfl⟩ | ⟨T, hT, rfl⟩
  · obtain ⟨a, b, c⟩ := reach_ok h
    obtain ⟨-, -, -, e⟩ := flush_ok a b c ws
    obtain ⟨L, l1, l2, -⟩ := e.lg
    refine ⟨subL L r, ?_, fun e he => (l2 e (List.mem_filter.mp he).1).2.1⟩
    show subL (flush C S ws).log r = subL S.log r ++ subL L r
    rw [l1, subL_append]
  · obtain ⟨L, h1, h2, -⟩ := frame_run h hT r
    exact ⟨L, h1, fun e he => (h2 e he).2⟩

/-- **No later flush or animation frame calls `css` for a run that has started** (transition.run.css-upfront): the
    calls in its log stay the same. -/
theorem css_no_later {S S' : St F} (h : Reach C S) (hl : Later C S S') {r : Nat} (hb : ∃ e ∈ S.sub r, e.act.isBegin = true) :
    (S'.sub r).filter isCss = (S.sub r).filter isCss := by
  have step : ∀ {S1 S2 : St F}, Reach C S1 → Reach C S2 → ((∃ ws, S2 = flush C S1 ws) ∨ ∃ T, S1.u.now ≤ T ∧ S2 = frame C S1 T) →
      (∃ e ∈ S1.sub r, e.act.isBegin = true) → (S2.sub r).filter isCss = (S1.sub r).filter isCss ∧ ∃ e ∈ S2.sub r, e.act.isBegin = true := by
    intro S1 S2 h1 h2 hs ⟨b, hb, hbb⟩
    obtain ⟨L, l1, l2⟩ := step_adds h1 hs r
    have hb2 : b ∈ S2.sub r := by rw [l1]; exact List.mem_append_left _ hb
    refine ⟨?_, b, hb2, hbb⟩
    rw [l1, List.filter_append]
    suffices hL : L.filter isCss = [] by rw [hL, List.append_nil]
    refine List.filter_eq_nil_iff.mpr ?_
    intro e he hc
    have he2 : e ∈ S2.sub r := by rw [l1]; exact List.mem_append_right _ he
    obtain ⟨m1, m2⟩ := mem_sub.mp he2
    obtain ⟨x2, hx2⟩ := run_of_entry h2 m1
    rw [m2] at hx2
    have hst := l2 e he
    obtain ⟨k, t, u, hk⟩ : ∃ k t u, e.act = .css k t u := by
      unfold isCss at hc; cases hh : e.act <;> rw [hh] at hc <;> first | exact ⟨_, _, _, rfl⟩ | cases hc
    have old : ∀ q ∈ S1.sub r, q.step ≤ S1.step := fun q hq => ((reach_ok h1).1.tm q (mem_sub.mp hq).1).2
    rcases css_upfront h2 m1 hk with ⟨q, q1, q2, q3, -, q5⟩ | ⟨-, -, q, q1, q2, q3, -, q5⟩
    · have := begin_unique h2 hx2 (mem_sub.mpr ⟨q1, q2.trans m2⟩) hb2 q3 hbb
      subst this
      have := old q hb; omega
    · obtain ⟨x1, hx1⟩ := run_of_entry h1 (mem_sub.mp hb).1
      rw [(mem_sub.mp hb).2] at hx1
      obtain ⟨q0, a1, a2⟩ : ∃ q0 ∈ S1.sub r, q0.act.isReq = true := by
        cases reach_life h1 hx1 with
        | before hl' => exact ⟨_, by rw [hl']; simp only [ents, List.map_cons, List.map_nil, List.cons_append]; exact List.mem_cons_self, rfl⟩
        | after hl' => exact ⟨_, by rw [hl']; simp only [ents, List.map_cons, List.map_nil, List.cons_append]; exact List.mem_cons_self, rfl⟩
      have := ((reach_ok h2).1.sh r x2 hx2).req_unique (mem_sub.mpr ⟨q1, q2.trans m2⟩) (by rw [show subL S2.log r = S2.sub r from rfl, l1]; exact List.mem_append_left _ a1) q3 a2
      subst this
      have := old q a1; omega
  have all : (S'.sub r).filter isCss = (S.sub r).filter isCss ∧ ∃ e ∈ S'.sub r, e.act.isBegin = true := by
    induction hl with
    | refl => exact ⟨rfl, hb⟩
    | flush hl ws ih =>
      have h1 := (later_run h hl).1
      obtain ⟨a, b⟩ := step h1 (.flush h1 ws) (.inl ⟨ws, rfl⟩) ih.2
      exact ⟨a.trans ih.1, b⟩
    | frame hl T hT ih =>
      have h1 := (later_run h hl).1
      obtain ⟨a, b⟩ := step h1 (.frame h1 T hT) (.inr ⟨T, hT, rfl⟩) ih.2
      exact ⟨a.trans ih.1, b⟩
  exact all.1

/-! ## The styles after a run (transition.run.fill) -/

/-- **When a run with a `css` has finished, its last keyframe stays** (transition.run.fill), whatever the time is, unless the run
    is aborted: the styles are those of `css(t, 1 - t)` for the progress t = t1 + Δ × easing(1) at the end; an outro that started
    with duration 0 keeps the styles of `css(0, 1)`, and an intro that started with duration 0 has none. -/
theorem run_fill {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) (hp : x.phase = .fin)
    (hab : x.aborted = false) (hc : (C.cfg x.cfg).css = true) :
    ∃ t1 s d, Started C S r x t1 s d ∧ ∀ p, runValue H S r p =
      if d = 0 then (if x.intro then none else (parseTransitionCss (H.css x.cfg 0 1)).lookup p)
      else
        let t := t1 + (tgt x - t1) * (C.cfg x.cfg).easing 1
        (parseTransitionCss (H.css x.cfg t (1 - t))).lookup p := by
  cases reach_life h hx with
  | before hl' hi hp' hr ha => rw [hp] at hp'; cases hp'
  | @after t0 k0 d ini rs tm k K fr E hl' hi hb hK hf hf0 hE hr ha =>
    have hst := started_after H hl' hi hK hf hE hr
    have htgt : tm.target = tgt x := by rw [hb.eq]; rfl
    have hea : tm.easing = (C.cfg x.cfg).easing := by rw [hb.eq]; rfl
    have hdu : tm.dur = (C.cfg x.cfg).duration * fabs (tgt x - tm.t1) := by rw [congrArg Timing.dur hb.eq]; rfl
    have hbm : (⟨r, tm.start, k, .begin (startEv x)⟩ : Ent F) ∈ S.sub r := by rw [hl']; simp [ents]
    refine ⟨tm.t1, tm.start, tm.dur, ⟨⟨_, hbm, rfl, rfl⟩, hb.t1.1, hb.t1.2, hdu⟩, fun p => ?_⟩
    have hv : runValue H S r p = (startKfs H C x tm).getLast?.bind (·.lookup p) := by
      rw [← hst]; unfold runValue; rw [hx]; simp only [hab, hp]; rfl
    rw [hv]; unfold startKfs; rw [ite_eq_left hc]
    by_cases hd : tm.dur = 0
    · rw [ite_eq_left hd, ite_eq_left hd]; cases x.intro <;> rfl
    · rw [ite_eq_right hd, ite_eq_right hd, lookup_getLast (Nat.succ_pos _), hea, Timing.delta, htgt]; rfl

/-- An aborted run gives no styles (sec-abortrun step 3). -/
theorem runValue_aborted {S : St F} {r : Nat} {x : URun F} (hx : S.u.run? r = some x) (hab : x.aborted = true) (p : String) :
    runValue H S r p = none := by
  unfold runValue; rw [hx]; simp [hab]

/-- **An intro removes its styles when it finishes** (transition.run.fill): once its [[OnFinish]] has been called it
    gives no property a value, in every later state. (An intro that was deactivated before does not call [[OnFinish]]; its last
    keyframe stays until the outro that replaces it starts, `intro_replaces` and `run_fill`.) -/
theorem intro_gone {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) (hi : x.intro = true)
    (hf : ∃ e ∈ S.log, e.run = r ∧ ∃ ev, e.act = .finish ev) (p : String) : runValue H S r p = none := by
  obtain ⟨e, he, hr, ev, hact⟩ := hf
  have hfin : e.act.isFin = true := by rw [hact]; rfl
  rcases (reach_rest h).v.f r x e hx hi he hr hfin with h1 | h1
  · exact runValue_aborted H hx h1 p
  · cases reach_life h hx with
    | before hl' hi' hp' hr' ha =>
      have := (not_begun_before hl' hi' hr' e (mem_sub.mpr ⟨he, hr⟩)).2.1; rw [hfin] at this; cases this
    | @after t0 k0 d ini rs tm k K fr E hl' hi' hb hK hf hf0 hE hr' ha =>
      have hst := started_after H hl' hi' hK hf hE hr'
      have hd : tm.dur = 0 := by
        have h2 : (C.cfg x.cfg).duration = 0 := by simp [Config.immediate] at h1; exact h1.1
        rw [congrArg Timing.dur hb.eq]; show (C.cfg x.cfg).duration * _ = 0; rw [h2]; grind
      rcases hE with ⟨-, -, h2⟩ | ⟨T, k', b, -, hp, -⟩
      · exact absurd hd h2
      · have hv : runValue H S r p = if x.aborted then none else (startKfs H C x tm).getLast?.bind (·.lookup p) := by
          rw [← hst]; unfold runValue; rw [hx]; simp only [hp]
        rw [hv]; unfold startKfs; rw [ite_eq_left hd, ite_eq_left hi]; simp

/-- **An outro keeps its styles until its target is removed** (transition.run.fill): for every unit of the content that is being removed
    (`.lv kids`), each transition `m` of it that takes part and has an outro has a last outro run,
    which is not aborted. So by `run_css` and `run_fill` the outro gives its styles as long as the unit is in the tree and
    is not selected again, whatever other outros the removal waits for. -/
theorem outro_stays {S : St F} (h : Reach C S) (hf : S.u.failed = false) {kids : List INode} (hk : .lv kids ∈ itsL S.u.tree)
    {m : Nat} (hm : m ∈ tOfL S.u true kids) {y : UMgr} (hy : S.u.mgr? m = some y) (ho : y.dir.isOut = true) :
    ∃ o w, y.outroRun = some o ∧ S.u.run? o = some w ∧ w.el = y.el ∧ w.intro = false ∧ w.aborted = false := by
  obtain ⟨o, w, h1, h2, h3, -⟩ := (reach_rest h).ti.2 _ hk hf m hm y hy ho
  obtain ⟨w', a1, a2, -, a4⟩ := (reach_ok h).1.mo m y o hy h1
  rw [h2] at a1; cases a1
  exact ⟨o, w, h1, h2, a2, a4, h3⟩

/-! ## The delay (transition.run.intro-initial-state) -/

/-- What a run that waits and is not aborted has done. -/
theorem wait_log {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {a : F} (hp : x.phase = .wait a)
    (hab : x.aborted = false) : ∃ t0 k0 d ini, S.sub r = ents r t0 k0 [.request x.el x.intro x.cfg d] ++ ini ∧
      (ini = [] ∨ (ini = ents r t0 k0 (initActs C x) ∧ x.intro = true ∧ x.cp = none)) := by
  cases reach_life h hx with
  | @before t0 k0 d ini rs hl' hi hp' hr ha =>
    have : rs = [] := by
      cases rs with
      | nil => rfl
      | cons _ _ => have := (ha (by simp)).1; rw [hab] at this; cases this
    subst this
    exact ⟨t0, k0, d, ini, by rw [hl', List.append_nil], hi.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1⟩)⟩
  | after hl' hi hb hK hf hf0 hE hr ha =>
    rcases hE with ⟨-, h1, -⟩ | ⟨T, k', b, -, h1, -⟩ <;> rw [hp] at h1 <;> cases h1

/-- **During the delay of an intro whose run has no counterpart, the element has the styles of `css(0, 1)`, and `tick` has been called
    with 0 and 1** (transition.run.intro-initial-state): in every state between two steps, also directly after the flush that
    requested the run, the log of the run is the request followed, at the same time and in the same step, by `tick(0, 1)` and `css(0, 1)`
    for the functions that the configuration has. -/
theorem intro_waits {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {a : F} (hp : x.phase = .wait a)
    (hab : x.aborted = false) (hi : x.intro = true) (hcp : x.cp = none) :
    (∃ t0 k0 d, S.sub r = ents r t0 k0 (.request x.el true x.cfg d ::
      ((if (C.cfg x.cfg).tick then [.tick .init 0 1] else []) ++ (if (C.cfg x.cfg).css then [.css .init 0 1] else [])))) ∧
    ∀ p, runValue H S r p = if (C.cfg x.cfg).css then (parseTransitionCss (H.css x.cfg 0 1)).lookup p else none := by
  obtain ⟨t0, k0, d, ini, hl, hini⟩ := wait_log h hx hp hab
  have hw := (reach_rest h).v.w r x a hx hp hab hi hcp (by simp)
  have hini : ini = ents r t0 k0 (initActs C x) := by
    rcases hini with h1 | h1
    · subst h1
      cases he : initActs C x with
      | nil => rfl
      | cons b l =>
        rcases hw with ⟨t, ht, -⟩ | hw
        · cases ht
        · obtain ⟨e, he1, he2, he3⟩ := hw b (by rw [he]; simp)
          have := mem_sub.mpr ⟨he1, he2⟩
          rw [hl, List.append_nil] at this
          have h4 := (mem_ents this).2.2.2
          rw [he3, List.mem_singleton] at h4
          have h5 := mem_initActs (C := C) (x := x) (a := b) (by rw [he]; simp)
          rw [h4] at h5; rcases h5 with h5 | h5 <;> cases h5
    · exact h1.1
  have hl2 : S.sub r = ents r t0 k0 (.request x.el true x.cfg d :: initActs C x) := by
    rw [hl, hini, ← ents_append, hi]; rfl
  refine ⟨⟨t0, k0, d, hl2⟩, fun p => ?_⟩
  unfold runValue; rw [hx]; simp only [hab, hp]
  rw [hl2]; unfold initActs
  cases (C.cfg x.cfg).tick <;> cases (C.cfg x.cfg).css <;> rfl

/-- **An intro that replaces an outro applies no styles and does not call `tick` during its delay, and the effect of the outro
    remains until the intro starts** (transition.run.intro-initial-state): the log of the intro has the request only, it gives no
    property a value, and the outro, running or finished, is not aborted, so that `run_css` and `run_fill` give its styles. -/
theorem intro_replaces {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {a : F} (hp : x.phase = .wait a)
    (hab : x.aborted = false) (hi : x.intro = true) {c : Nat} (hcp : x.cp = some c) :
    (∃ e d, S.sub r = [e] ∧ e.act = .request x.el true x.cfg d) ∧ (∀ p, runValue H S r p = none) ∧
    ∃ w, S.u.run? c = some w ∧ w.el = x.el ∧ w.intro = false ∧ w.aborted = false := by
  obtain ⟨t0, k0, d, ini, hl, hini⟩ := wait_log h hx hp hab
  have : ini = [] := by
    rcases hini with h1 | ⟨-, -, h1⟩
    · exact h1
    · rw [hcp] at h1; cases h1
  subst this
  rw [List.append_nil] at hl
  obtain ⟨-, w, hw, a1, -, -, a4, -⟩ := (reach_ok h).1.cp r x c hx hcp
  refine ⟨⟨_, d, hl, by rw [hi]⟩, fun p => ?_, w, hw, a1, by rw [a4, hi]; rfl, (reach_rest h).v.c r x a c w hx hp hab hi hcp (by simp) hw⟩
  unfold runValue; rw [hx]; simp only [hab, hp]; rw [hl]; rfl

/-- **An outro applies no styles during its delay** (transition.run.intro-initial-state), and calls neither `css` nor
    `tick`: its log has the request only. -/
theorem outro_waits {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {a : F} (hp : x.phase = .wait a)
    (hi : x.intro = false) : (x.aborted = false → ∃ e d, S.sub r = [e] ∧ e.act = .request x.el false x.cfg d) ∧
      ∀ p, runValue H S r p = none := by
  by_cases hab : x.aborted = true
  · exact ⟨(fun h => by rw [hab] at h; cases h), runValue_aborted H hx hab⟩
  · have hab : x.aborted = false := by simpa using hab
    obtain ⟨t0, k0, d, ini, hl, hini⟩ := wait_log h hx hp hab
    have : ini = [] := by
      rcases hini with h1 | ⟨-, h1, -⟩
      · exact h1
      · rw [hi] at h1; cases h1
    subst this
    rw [List.append_nil] at hl
    refine ⟨fun _ => ⟨_, d, hl, by rw [hi]⟩, fun p => ?_⟩
    unfold runValue; rw [hx]; simp only [hab, hp]; rw [hl]; rfl

/-! ## The styles of an element -/

theorem foldl_none {α β : Type} {f : α → Option β} : ∀ {l : List α} {acc : Option β}, (∀ a ∈ l, f a = none) →
    l.foldl (fun acc a => (f a).or acc) acc = acc
  | [], _, _ => rfl
  | a :: l, acc, h => by
    rw [List.foldl_cons, h a (by simp)]; exact foldl_none (fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **An element has the styles of the run whose animation was created last among those that set the property**: run `r` of the element
    gives the property `p` the value `v`, and every run of the element that called `css` after the last call of `r` gives it none. -/
theorem elValue_run {S : St F} {own : Option String} {el r : Nat} {p v : String} {l1 l2 : List (Ent F)} {e : Ent F} {x : URun F}
    (hl : S.log = l1 ++ e :: l2) (he : isCss e = true) (hr : e.run = r) (hx : S.u.run? r = some x) (hel : x.el = el)
    (hv : runValue H S r p = some v)
    (hn : ∀ e' ∈ l2, isCss e' = true → (∃ x', S.u.run? e'.run = some x' ∧ x'.el = el) → runValue H S e'.run p = none) :
    elValue H S own el p = some v := by
  unfold elValue
  rw [hl, List.filter_append, List.filter_cons_of_pos (by simp [he, hr, hx, hel]), List.foldl_append, List.foldl_cons, hr, hv]
  rw [foldl_none]; rfl
  intro e' h1
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h1
  simp only [Bool.and_eq_true] at h2
  refine hn e' h1 h2.1 ?_
  cases hh : S.u.run? e'.run with
  | none => rw [hh] at h2; simp at h2
  | some x' => rw [hh] at h2; exact ⟨x', rfl, by simpa using h2.2⟩

/-- **An element none of whose runs gives a property has the value that it has without transitions**, for example during
    the delay of an outro and after an intro. -/
theorem elValue_own {S : St F} {own : Option String} {el : Nat} {p : String}
    (hn : ∀ r x, S.u.run? r = some x → x.el = el → runValue H S r p = none) : elValue H S own el p = own := by
  unfold elValue
  apply foldl_none
  intro e he
  have h2 := (List.mem_filter.mp he).2
  simp only [Bool.and_eq_true] at h2
  cases hh : S.u.run? e.run with
  | none => rw [hh] at h2; simp at h2
  | some x => rw [hh] at h2; exact hn _ x hh (by simpa using h2.2)

end SvelteRender.Pkg13Transitions06
