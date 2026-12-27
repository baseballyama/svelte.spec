/-
  Annex D.6 (SvelteRender), package 13-transitions-10: the requirements on the animations of the items of a
  keyed each block and on the fixing of its removed items (sec-animate-directive-runtime), for every state
  that `mount` and any operations reach, every host and every component: animate.run,
  animate.run.unchanged, animate.run.resumed, animate.params, animate.play, animate.no-events,
  animate.abort, animate.fix, animate.fix.positioned, animate.unfix.
-/
import SvelteRender.Pkg13Transitions10Flush

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Pkg13Transitions10

open Lean.Grind
open Motion (Config Timing startTiming Rect)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {P : Prog F} {H : Host F}

/-- The calls of the animation function that an operation from `S` to `S'` makes. -/
def newCalls (S S' : St F) : List (Call F) := (calls S'.log).drop (calls S.log).length

/-- The elements for which ApplyAnimation has been performed when it measures the element `el`: those of the
    items before it in the new order, and its own (sec-animateeachupdate step 7). -/
def upTo (H : Host F) (S : St F) (ks : List Nat) (el : Nat) : List Nat :=
  ((moving H S ks).map (·.1)).takeWhile (· != el) ++ [el]

/-- The document in which the `to` rectangle of the element `el` is measured by a flush. -/
def toDoc (P : Prog F) (H : Host F) (S : St F) (ks : List Nat) (env late : Env) (el : Nat) : Dom F :=
  measured (startState P H S ks env late) (upTo H S ks el)

theorem takeWhile_split (a : List Nat) (x : Nat) (b : List Nat) (h : (a ++ x :: b).Nodup) :
    (a ++ x :: b).takeWhile (· != x) = a := by
  induction a with
  | nil => simp
  | cons y a ih =>
    rw [List.cons_append, List.nodup_cons] at h
    have : y ≠ x := fun c => h.1 (by simp [c])
    simp only [List.cons_append, List.takeWhile_cons, bne_iff_ne, ne_eq, this, not_false_eq_true, ite_true,
      ih h.2]

/-- Two rectangles are the same for ApplyAnimation when the left, right, top and bottom are
    (sec-applyanimation step 3). -/
theorem same_iff (a b : Rect F) : a.same b = false ↔
    a.left ≠ b.left ∨ a.right ≠ b.right ∨ a.top ≠ b.top ∨ a.bottom ≠ b.bottom := by
  simp only [Rect.same, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · rintro (((h | h) | h) | h) <;> simp [h]
  · rintro (h | h | h | h) <;> simp [h]

/-- **animate.run, animate.run.unchanged, animate.run.resumed, animate.params**: the calls of the animation
    function that a flush makes are exactly these: for each item that existed before the update, that is in
    the new collection, whose removal had not started (`out = none`), and whose rectangle changed, one call,
    whose `from` is the rectangle in the document before the update, whose `to` is the rectangle in the
    document after it (`toDoc`, described by `animate_document`), and whose third argument is the value of
    the parameters expression for the item in the state `late` that the component has when the animation
    starts, or undefined without an expression; the function is the value of the function reference in that
    state. The calls are in the log of the state in which the flush returns, at its clock time. -/
theorem animate_run (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) :
    calls (flush P H S ks env late).log = calls S.log ++ newCalls S (flush P H S ks env late) ∧
    ((newCalls S (flush P H S ks env late)).map (·.el)).Nodup ∧
    ∀ c, c ∈ newCalls S (flush P H S ks env late) ↔ ∃ i ∈ S.items, i.key ∈ ks ∧ i.out = none ∧
      (let a := H.rect (dom S) i.el
       let b := H.rect (toDoc P H S ks env late i.el) i.el
       (a.left ≠ b.left ∨ a.right ≠ b.right ∨ a.top ≠ b.top ∨ a.bottom ≠ b.bottom) ∧
       c = ⟨S.now, i.el, P.fn late, P.par.map (fun g => g late i.key), a, b⟩) := by
  have g := reach_good hP h
  have f := flush_spec (H := H) hP g.inv g.items nd env late
  have u := startState_spec (H := H) g.inv g.items ks env late
  have e : newCalls S (flush P H S ks env late) =
      expected P H (startState P H S ks env late) (moving H S ks) := by
    simp only [newCalls, f.calls, List.drop_left]
  have mn := moving_nodup (H := H) g.items nd
  rw [e]
  refine ⟨f.calls, (expected_sublist _ _).nodup mn, fun c => ?_⟩
  rw [mem_expected]
  have hu : ∀ a m b, moving H S ks = a ++ m :: b → a.map (·.1) ++ [m.1] = upTo H S ks m.1 := by
    intro a m b e
    rw [e] at mn
    simp only [upTo, e, List.map_append, List.map_cons] at mn ⊢
    rw [takeWhile_split _ _ _ mn]
  constructor
  · rintro ⟨a, m, b, e, h1, h2⟩
    rw [hu a m b e] at h1 h2
    obtain ⟨i, hi, hk, ho, rfl⟩ := (mem_moving g.items ks m).1 (by rw [e]; simp)
    refine ⟨i, hi, hk, ho, (same_iff _ _).1 h1, ?_⟩
    rw [h2, u.now, u.env]; rfl
  · rintro ⟨i, hi, hk, ho, h1, h2⟩
    have hm := (mem_moving (H := H) g.items ks _).2 ⟨i, hi, hk, ho, rfl⟩
    obtain ⟨a, b, e⟩ := List.append_of_mem hm
    refine ⟨a, _, b, e, ?_, ?_⟩
    · rw [hu a _ b e]; exact (same_iff _ _).2 h1
    · rw [hu a _ b e, h2, u.now, u.env]; rfl

/-- The document in which a `to` rectangle is measured is the one after the update (animate.run): the
    elements of the items are in the order of the new collection, each item that existed with the element
    that it had; the inline styles are those with which the flush returns; and the Web Animations are those
    of the update without the animations of the items up to this one (`upTo`), so that no animation of the
    `animate:` directive applies to the element itself (animate.abort). -/
theorem animate_document (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) (el : Nat) :
    (toDoc P H S ks env late el).shown = ks.map (elAfter S ks) ∧
    (∀ i ∈ S.items, elAfter S ks i.key = i.el) ∧
    (toDoc P H S ks env late el).leaving = (S.items.filter (fun i => !ks.contains i.key)).map (·.el) ∧
    (toDoc P H S ks env late el).inline = (flush P H S ks env late).inline ∧
    (toDoc P H S ks env late el).effects = (dom (startState P H S ks env late)).effects.filter
      (fun e => !(e.dir.isNone && (upTo H S ks el).contains e.el)) ∧
    ∀ e ∈ (toDoc P H S ks env late el).effects, e.el = el → e.dir ≠ none := by
  have g := reach_good hP h
  have f := flush_spec (H := H) hP g.inv g.items nd env late
  have u := startState_spec (H := H) g.inv g.items ks env late
  obtain ⟨_, s1, s2⟩ := u.shape (g.items.env env) nd
  have r := foldl_dropAnim_rest (upTo H S ks el) (startState P H S ks env late)
  have e := measured_effects u.inv (upTo H S ks el)
  refine ⟨?_, fun i hi => elAfter_old g.items ks hi, ?_, ?_, e, ?_⟩
  · refine Eq.trans ?_ s1
    simp only [toDoc, measured, dom, r.items, r.order]
  · refine Eq.trans ?_ s2
    simp only [toDoc, measured, dom, r.items, r.order]
  · rw [f.inline]; exact r.inline
  · intro x hx he hd
    simp only [toDoc] at hx
    rw [e] at hx
    have := (List.mem_filter.1 hx).2
    simp [hd, he, upTo] at this

/-- **animate.run.unchanged**: no call for an item that the update adds (its element is new), that it
    removes (its key is not in the collection), or whose rectangle has the same left, right, top and
    bottom. -/
theorem animate_unchanged (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) (el : Nat)
    (hn : (∀ i ∈ S.items, i.el ≠ el) ∨ (∃ i ∈ S.items, i.el = el ∧ i.key ∉ ks) ∨
      (H.rect (dom S) el).same (H.rect (toDoc P H S ks env late el) el) = true) :
    ∀ c ∈ newCalls S (flush P H S ks env late), c.el ≠ el := by
  intro c hc he
  have g := reach_good hP h
  obtain ⟨i, hi, hk, ho, h1, rfl⟩ := ((animate_run hP h nd env late).2.2 c).1 hc
  simp only at he
  subst he
  rcases hn with hn | ⟨j, hj, e, hn⟩ | hn
  · exact hn i hi rfl
  · rw [inj_of_nodup _ _ g.items.els j hj i hi e] at hn; exact hn hk
  · rw [(same_iff _ _).2 h1] at hn; cases hn

/-- **animate.run.resumed**: no call for an item whose removal had started, whether or not its rectangle
    changes. -/
theorem animate_resumed (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) (i : Item) (hi : i ∈ S.items) (ho : i.out ≠ none) :
    ∀ c ∈ newCalls S (flush P H S ks env late), c.el ≠ i.el := by
  intro c hc he
  have g := reach_good hP h
  obtain ⟨j, hj, _, hn, _, rfl⟩ := ((animate_run hP h nd env late).2.2 c).1 hc
  rw [inj_of_nodup _ _ g.items.els j hj i hi he] at hn
  exact ho hn

theorem calls_ticks (l : List Nat) {S : St F} (i : Inv P S) : calls (l.foldl tickRun S).log = calls S.log := by
  obtain ⟨L, hL, n⟩ := (ticks_spec l S i).1.2.1.log
  exact calls_ext hL n

/-- Only a flush calls the animation function (animate.run, animate.run.unchanged): not an animation frame,
    and not what user code does with the element. -/
theorem animate_only_flush (hP : P.Timed) {S : St F} (h : Reach P H S) (o : Op F) (v : Valid S o)
    (n : ∀ ks env late, o ≠ .flush ks env late) : calls (step P H S o).log = calls S.log := by
  have g := reach_good hP h
  cases o with
  | flush ks env late => exact absurd rfl (n ks env late)
  | frame T =>
    obtain ⟨_, gone, f, b, _⟩ := frame_spec g v
    obtain ⟨L, hL, nL⟩ := f.log
    obtain ⟨M, hM, nM⟩ := b.log
    exact (calls_ext hM nM).trans (calls_ext hL nL)
  | user k on => simp only [step]; split <;> rfl
  | style k inl => simp only [step]; split <;> rfl

/-- **animate.params**: in every call of a flush, the third argument is undefined if the directive has no
    value, and otherwise the value of the parameters expression for the item in the state of the component
    when the animation starts, which is the state after the effects of the flush. -/
theorem animate_params (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) : ∀ c ∈ newCalls S (flush P H S ks env late),
      (P.par = none → c.par = none) ∧
      ∀ g, P.par = some g → ∃ i ∈ S.items, i.el = c.el ∧ c.par = some (g late i.key) := by
  intro c hc
  obtain ⟨i, hi, _, _, _, rfl⟩ := ((animate_run hP h nd env late).2.2 c).1 hc
  exact ⟨fun e => by simp [e], fun g e => ⟨i, hi, rfl, by simp [e]⟩⟩

/-! ## animate.play -/

/-- **animate.play**, the run: every call of the animation function in the log has a run of the element that
    plays the configuration which the function returned for these arguments, requested at the time of the
    call. -/
theorem animate_play_run (hP : P.Timed) {S : St F} (h : Reach P H S) (T : F) (r el f : Nat) (p : Option Nat)
    (a b : Rect F) (hl : (T, .anim r el f p a b) ∈ S.log) :
    ∃ x : Run F, S.runs[r]? = some x ∧ x.dir = none ∧ x.el = el ∧ x.cfg = P.anim f a b p ∧ x.req = T := by
  obtain ⟨x, h1, h2, h3, h4, h5, _⟩ := (reach_good hP h).inv.log _ _ hl
  exact ⟨x, h1, h2, h3, h4, h5⟩

/-- **animate.play**, the timing: between the operations, a run of an animation is an intro run that
    replaces no other run, and it is in one of these phases: until `delay` milliseconds after the request it
    waits; then it plays, with the timing of an intro from progress 0 that lasts `duration`, for less than
    `duration` milliseconds; or it is over, and it has no styles. While it waits or plays, the styles of its
    `css` function apply. When it has finished, `delay` and `duration` have elapsed. -/
theorem animate_play (hP : P.Timed) {S : St F} (h : Reach P H S) (r : Nat) (x : Run F)
    (hx : S.runs[r]? = some x) (hd : x.dir = none) :
    x.intro = true ∧ x.cp = none ∧
    (x.aborted = false → x.styled = x.cfg.css ∧
      ((x.phase = .wait (x.req + x.cfg.delay) ∧ S.now < x.req + x.cfg.delay) ∨
       ∃ s, x.phase = .play (startTiming x.cfg 1 0 s) ∧ x.req + x.cfg.delay ≤ s ∧ s ≤ S.now ∧
         S.now < s + x.cfg.duration)) ∧
    (x.aborted = true → x.styled = false ∧ effectOf S.now x = none) ∧
    ∀ tm a, x.phase = .fin tm a → x.aborted = true ∧ ∃ s, tm = startTiming x.cfg 1 0 s ∧
      x.req + x.cfg.delay ≤ s ∧ s + x.cfg.duration ≤ a ∧ a ≤ S.now := by
  have g := reach_good hP h
  have ok := g.inv.run r x hx hd
  have t := g.tight r x hx hd
  refine ⟨ok.intro, ok.cp, fun ha => ⟨ok.st ha (t.begun ha), ?_⟩,
    fun ha => ⟨ok.ab ha, by simp [effectOf, ha]⟩, ?_⟩
  · cases hp : x.phase with
    | wait due =>
      have e := ok.wait due hp
      exact .inl ⟨by rw [e], e ▸ t.wait due ha hp⟩
    | play tm =>
      obtain ⟨s, rfl, h1, h2⟩ := ok.tm tm (by simp only [Run.tm, hp])
      have := t.play _ ha hp
      rw [endsAt_eq] at this
      exact .inr ⟨s, rfl, h1, h2, this⟩
    | fin tm a => have := t.fin tm a hp; rw [ha] at this; cases this
  · intro tm a hp
    obtain ⟨h1, h2, h3⟩ := ok.fin tm a hp
    obtain ⟨s, rfl, h4, h5⟩ := ok.tm tm (by simp only [Run.tm, hp])
    rw [endsAt_eq] at h2
    exact ⟨h1, s, rfl, h4, h2, h3⟩

/-- The progress of an animation that started at `s` (animate.play): `easing` of the elapsed part of the
    duration, so from `easing 0` on, and 1 from the end on. -/
theorem animate_progress (c : Config F) (s T : F) : (startTiming c 1 0 s).progress T =
    if T < s + c.duration then c.easing ((T - s) / c.duration) else 1 := by
  simp only [Timing.progress, endsAt_eq, dur_eq]
  split
  · change 0 + (1 - 0) * c.easing ((T - s) / c.duration) = _; grind
  · rfl

/-- **animate.play**, the calls of `tick`: each call for the run of an animation is the one with 0 when the
    animation is requested, or has the progress of the run at the time of the call. -/
theorem animate_ticks (hP : P.Timed) {S : St F} (h : Reach P H S) (T t : F) (r el : Nat) (x : Run F)
    (hl : (T, .tick r el t) ∈ S.log) (hx : S.runs[r]? = some x) (hd : x.dir = none) :
    x.el = el ∧ ((t = 0 ∧ T = x.req) ∨ ∃ s, (x.phase = .play (startTiming x.cfg 1 0 s) ∨
        ∃ a, x.phase = .fin (startTiming x.cfg 1 0 s) a) ∧
      x.req + x.cfg.delay ≤ s ∧ s ≤ T ∧ t = (startTiming x.cfg 1 0 s).progress T) := by
  have g := reach_good hP h
  obtain ⟨y, hy, k⟩ := g.inv.log _ _ hl
  rw [hx] at hy; cases hy
  obtain ⟨h1, h2⟩ := k hd
  refine ⟨h1, h2.imp id ?_⟩
  rintro ⟨tm, h3, h4, h5⟩
  obtain ⟨s, rfl, h6, _⟩ := (g.inv.run r x hx hd).tm tm h3
  refine ⟨s, ?_, h6, h5, h4⟩
  revert h3
  simp only [Run.tm]
  cases x.phase with
  | wait due => intro e; cases e
  | play tm => intro e; cases e; exact .inl rfl
  | fin tm a => intro e; cases e; exact .inr ⟨a, rfl⟩

/-- **animate.play**, the beginning: a flush that calls the animation function calls `tick(0, 1)` of the
    configuration that it returned, if there is one and the run does not finish at once. -/
theorem animate_begins (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) (T : F) (r el f : Nat) (p : Option Nat) (a b : Rect F)
    (h1 : (T, .anim r el f p a b) ∈ (flush P H S ks env late).log) (h2 : (T, .anim r el f p a b) ∉ S.log)
    (ht : (P.anim f a b p).tick = true) (hi : (P.anim f a b p).immediate = false) :
    (S.now, .tick r el 0) ∈ (flush P H S ks env late).log := by
  have g := reach_good hP h
  exact (flush_spec (H := H) hP g.inv g.items nd env late).begun T r el f p a b h1 h2 ht hi

theorem mem_ticks : ∀ (l : List Nat) {S : St F}, Inv P S → ∀ (r : Nat) (x : Run F) (tm : Timing F),
    S.runs[r]? = some x → r ∈ l → x.phase = .play tm → x.aborted = false → x.cfg.tick = true →
    tm.start < S.now → (S.now, .tick r x.el (tm.progress S.now)) ∈ (l.foldl tickRun S).log
  | [], _, _, _, _, _, _, hr, _, _, _, _ => by cases hr
  | q :: l, S, i, r, x, tm, hx, hr, hp, ha, ht, hs => by
    obtain ⟨t, e⟩ := tickRun_spec i q
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hr with rfl | hr
    · obtain ⟨L, hL, _⟩ := (ticks_spec l _ t.1).1.2.1.log
      rw [hL]
      refine List.mem_append_left _ ?_
      simp [tickRun, hx, hp, ha, ht, hs, St.add]
    · have := mem_ticks l t.1 r x tm (by rw [e]; exact hx) hr hp ha ht (by rw [t.2.1.now]; exact hs)
      rw [t.2.1.now] at this; exact this

/-- **animate.play**, an animation frame at the time `T` for a run whose element stays in the document: a run
    that waits starts at the first frame at which its delay has elapsed; a run that plays goes on, and its
    `tick` is called with its progress, until the first frame at which its duration has elapsed; then `tick`
    is called with 1, and the run is over and has no styles. -/
theorem animate_play_frame (hP : P.Timed) {S : St F} (h : Reach P H S) {T : F} (hT : S.now ≤ T) (r : Nat)
    (x : Run F) (hx : S.runs[r]? = some x) (hd : x.dir = none) (ha : x.aborted = false)
    (stay : ∃ i ∈ (frame S T).items, i.el = x.el) :
    (T < x.req + x.cfg.delay → (frame S T).runs[r]? = some x) ∧
    (∀ due, x.phase = .wait due → x.req + x.cfg.delay ≤ T → x.cfg.duration ≠ 0 →
      (frame S T).runs[r]? = some { x with phase := .play (startTiming x.cfg 1 0 T), styled := x.cfg.css }) ∧
    (∀ s, x.phase = .play (startTiming x.cfg 1 0 s) → T < s + x.cfg.duration →
      (frame S T).runs[r]? = some x ∧ (x.cfg.tick = true → s < T →
        (T, .tick r x.el (x.cfg.easing ((T - s) / x.cfg.duration))) ∈ (frame S T).log)) ∧
    (∀ s, x.phase = .play (startTiming x.cfg 1 0 s) → s + x.cfg.duration ≤ T →
      (frame S T).runs[r]? =
        some { x with phase := .fin (startTiming x.cfg 1 0 s) T, aborted := true, styled := false } ∧
      (x.cfg.tick = true → (T, .tick r x.el 1) ∈ (frame S T).log)) := by
  have g := reach_good hP h
  obtain ⟨_, gone, f, b, e⟩ := frame_spec g hT
  have ok := g.inv.run r x hx hd
  have hb := (g.tight r x hx hd).begun ha
  have ng : gone.contains x.el = false := by
    have := not_gone f (⟨g.items.els, g.items.keys, g.items.lt, g.items.on⟩ : Items { S with now := T })
      (e := x.el) (by rw [← b.items]; exact stay)
    simpa using this
  have hr : (frame S T).runs[r]? = some (advX T x) := by
    rw [e, f.runs r x hx hd]
    simp only [endX, ng, beginX, hb, Bool.true_or, ite_true, Bool.false_eq_true, ite_false]
  have keep : ∀ a, a ∈ (finish { S with now := T }).log → a ∈ (frame S T).log := by
    intro a h
    obtain ⟨L, hL, _⟩ := b.log
    rw [hL]; exact List.mem_append_left _ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1
    rw [hr]
    cases hp : x.phase with
    | wait due =>
      have := ok.wait due hp
      simp only [advX, ha, hp, Bool.false_eq_true, ite_false, this, h1, ite_true]
    | play tm =>
      obtain ⟨s, _, h2, h3⟩ := ok.tm tm (by simp only [Run.tm, hp])
      exact absurd h1 (by grind)
    | fin tm a => simp only [advX, ha, hp, Bool.false_eq_true, ite_false]
  · intro due hp h1 h2
    have := ok.wait due hp
    have h3 : ¬ T < x.req + x.cfg.delay := by grind
    rw [hr]
    simp only [advX, ha, hp, Bool.false_eq_true, ite_false, this, h3, h2]
  · intro s hp h1
    have e1 : advX T x = x := by
      simp only [advX, ha, hp, Bool.false_eq_true, ite_false, endsAt_eq, h1, ite_true]
    rw [e1] at hr
    refine ⟨hr, fun ht hs => ?_⟩
    have hr' := hr; rw [e] at hr'
    have := mem_ticks (List.range (finish { S with now := T }).runs.length) f.inv r x _ hr'
      (List.mem_range.2 (List.getElem?_eq_some_iff.1 hr').1) hp ha ht (by rw [f.now]; exact hs)
    rw [← frame_eq, f.now, animate_progress] at this
    simp only [h1, ite_true] at this
    exact this
  · intro s hp h1
    have h2 : ¬ T < s + x.cfg.duration := by grind
    have e1 : advX T x = finX (startTiming x.cfg 1 0 s) T x := by
      simp only [advX, ha, hp, Bool.false_eq_true, ite_false, endsAt_eq, h2]
    refine ⟨by rw [hr, e1]; rfl, fun ht => keep _ ?_⟩
    refine f.tick1 r x hx hd ht (by simp only [Run.done, hp]) ?_
    simp only [beginX, hb, Bool.true_or, ite_true]
    rw [e1]; rfl

/-- A flush that does not animate or remove an item leaves its animation as it is (animate.play). -/
theorem animate_play_flush (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) (r : Nat) (x : Run F) (hx : S.runs[r]? = some x) (hd : x.dir = none)
    (n : ∀ i ∈ S.items, i.el = x.el → i.key ∉ ks ∨ i.out ≠ none)
    (stay : ∃ i ∈ (flush P H S ks env late).items, i.el = x.el) :
    (flush P H S ks env late).runs[r]? = some x := by
  have g := reach_good hP h
  refine (flush_spec (H := H) hP g.inv g.items nd env late).kept r x hx hd (g.tight r x hx hd) ?_ stay
  intro hc
  obtain ⟨m, hm, he⟩ := List.mem_map.1 hc
  obtain ⟨i, hi, hk, ho, rfl⟩ := (mem_moving g.items ks m).1 hm
  rcases n i hi he with c | c
  · exact c hk
  · exact c ho

/-! ## animate.no-events -/

/-- **animate.no-events**: every transition event was dispatched by the run of a transition directive; no
    run of an animation dispatches one. -/
theorem animate_no_events (hP : P.Timed) {S : St F} (h : Reach P H S) (T : F) (r el : Nat) (name : String)
    (hl : (T, .event r el name) ∈ S.log) : ∃ x : Run F, S.runs[r]? = some x ∧ x.dir ≠ none :=
  (reach_good hP h).inv.log _ _ hl

/-- Every run is one of an animation. -/
def OnlyAnims (l : List (Run F)) : Prop := ∀ d ∈ l.map (·.dir), d = none

theorem dirs_setRun (S : St F) (r : Nat) (f : Run F → Run F) (h : ∀ x, (f x).dir = x.dir) :
    (S.setRun r f).runs.map (·.dir) = S.runs.map (·.dir) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, getElem?_setRun, Option.map_map]
  cases S.runs[i]? with
  | none => rfl
  | some x => simp only [Option.map_some, Function.comp]; split <;> simp [h]

theorem dirs_finishRun (S : St F) (r : Nat) : (finishRun S r).runs.map (·.dir) = S.runs.map (·.dir) := by
  have e : ∀ T : St F, (abortRun T r).runs.map (·.dir) = T.runs.map (·.dir) := fun T =>
    dirs_setRun T r _ (fun _ => rfl)
  simp only [finishRun]
  cases S.runs[r]? with
  | none => rfl
  | some x =>
    simp only
    cases x.phase with
    | wait due => rfl
    | fin tm a => rfl
    | play tm =>
      simp only
      have h1 := dirs_setRun S r (fun y => { y with phase := .fin tm S.now }) (fun _ => rfl)
      generalize S.setRun r (fun y => { y with phase := .fin tm S.now }) = S1 at h1 ⊢
      have h2 : (if x.cfg.tick then S1.add (.tick r x.el x.target) else S1).runs.map (·.dir) =
          S.runs.map (·.dir) := by split <;> exact h1
      generalize (if x.cfg.tick then S1.add (.tick r x.el x.target) else S1) = S2 at h2 ⊢
      split
      · exact h2
      · cases x.dir with
        | none => exact (e S2).trans h2
        | some d =>
          simp only
          split
          · exact (e _).trans h2
          · exact h2

theorem dirs_startRun (S : St F) (r : Nat) : (startRun S r).runs.map (·.dir) = S.runs.map (·.dir) := by
  simp only [startRun]
  cases S.runs[r]? with
  | none => rfl
  | some x =>
    simp only
    have h1 : (if x.dir.isSome then
        S.add (.event r x.el (if x.intro then "introstart" else "outrostart")) else S).runs = S.runs := by
      split <;> rfl
    generalize (if x.dir.isSome then
        S.add (.event r x.el (if x.intro then "introstart" else "outrostart")) else S) = S1 at h1 ⊢
    have e1 : (abortOpt S1 x.cp).runs.map (·.dir) = S.runs.map (·.dir) := by
      rw [← h1]
      cases x.cp with
      | none => rfl
      | some q => exact dirs_setRun S1 q _ (fun _ => rfl)
    split
    · refine (dirs_finishRun _ r).trans ((dirs_setRun _ r _ ?_).trans e1)
      intro _; rfl
    · refine (dirs_setRun _ r _ ?_).trans e1
      intro _; rfl

theorem dirs_beginRun (S : St F) (r : Nat) : (beginRun S r).runs.map (·.dir) = S.runs.map (·.dir) := by
  simp only [beginRun]
  split
  · rfl
  · split
    · rfl
    · split
      · exact dirs_setRun S r _ (fun _ => rfl)
      · exact dirs_setRun S r _ (fun _ => rfl)

theorem dirs_advance (S : St F) (r : Nat) : (advance S r).runs.map (·.dir) = S.runs.map (·.dir) := by
  simp only [advance]
  split
  · rfl
  · split
    · rfl
    · split
      · split
        · rfl
        · exact dirs_startRun S r
      · split
        · rfl
        · exact dirs_finishRun S r
      · rfl

theorem dirs_foldl (f : St F → Nat → St F) (h : ∀ S r, (f S r).runs.map (·.dir) = S.runs.map (·.dir)) :
    ∀ (l : List Nat) (S : St F), (l.foldl f S).runs.map (·.dir) = S.runs.map (·.dir)
  | [], _ => rfl
  | r :: l, S => by rw [List.foldl_cons, dirs_foldl f h l, h]

theorem dirs_finish (S : St F) : (finish S).runs.map (·.dir) = S.runs.map (·.dir) := by
  have h1 := dirs_foldl beginRun dirs_beginRun (List.range S.runs.length) S
  simp only [finish]
  generalize (List.range S.runs.length).foldl beginRun S = S1 at h1 ⊢
  have h2 := (dirs_foldl advance dirs_advance (List.range S1.runs.length) S1).trans h1
  generalize (List.range S1.runs.length).foldl advance S1 = S2 at h2 ⊢
  simp only [sweep, List.map_map]
  refine Eq.trans ?_ h2
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]; split <;> rfl

theorem onlyAnims_step (hP : P.Timed) (h0 : P.dirs = []) {S : St F} (h : Reach P H S) (n : OnlyAnims S.runs)
    (o : Op F) (v : Valid S o) : OnlyAnims (step P H S o).runs := by
  have g := reach_good hP h
  have e0 : ∀ (T : St F) (el : Nat), intros P T el = T := fun T el => by simp [intros, Prog.numbered, h0]
  have e1 : ∀ (T : St F) (el : Nat), outros P T el = (T, []) := fun T el => by simp [outros, Prog.numbered, h0]
  cases o with
  | flush ks env late =>
    have hr : (startState P H S ks env late).runs = S.runs := by
      have k0 : ∀ (l : List Nat) (T : St F), l.foldl (intros P) T = T := by
        intro l; induction l with
        | nil => intro T; rfl
        | cons a l ih => intro T; rw [List.foldl_cons, e0, ih]
      have k1 : ∀ (l : List Item) (T : St F),
          (l.foldl (fun S i => intros P (unfix S i.el) i.el) T).runs = T.runs := by
        intro l; induction l with
        | nil => intro T; rfl
        | cons a l ih => intro T; rw [List.foldl_cons, ih, e0]; rfl
      have k2 : ∀ (l : List Item) (acc : St F × List (Nat × List Nat)), (l.foldl (fun acc i =>
          let (S, w) := outros P acc.1 i.el
          (S, acc.2 ++ [(i.el, w)])) acc).1 = acc.1 := by
        intro l; induction l with
        | nil => intro acc; rfl
        | cons a l ih => intro acc; rw [List.foldl_cons, ih]; simp only [e1]
      simp only [startState, updated, k0, pauseAll, k2]
      exact k1 _ _
    have k3 : ∀ (mv : List (Nat × Nat × Rect F)) (T : St F), OnlyAnims T.runs →
        OnlyAnims (mv.foldl (applyAnim P H) T).runs := by
      intro mv; induction mv with
      | nil => intro T h; exact h
      | cons m mv ih =>
        intro T h
        rw [List.foldl_cons]
        refine ih _ ?_
        have hd : OnlyAnims (dropAnim T m.1).runs := by
          have : (dropAnim T m.1).runs.map (·.dir) = T.runs.map (·.dir) := by
            simp only [dropAnim]
            cases T.anims m.1 with
            | none => rfl
            | some q => exact dirs_setRun T q _ (fun _ => rfl)
          simp only [OnlyAnims, this]; exact h
        cases hs : m.2.2.same (H.rect (dom (dropAnim T m.1)) m.1) with
        | true => rw [applyAnim_same T m hs]; exact hd
        | false =>
          obtain ⟨x, L, e, _, h2, _⟩ := applyAnim_launch hP T m hs
          rw [e]
          intro d hd'
          simp only [launch, List.map_append, List.mem_append, List.map_cons, List.map_nil,
            List.mem_singleton] at hd'
          rcases hd' with hd' | rfl
          · exact hd d hd'
          · exact h2
    simp only [step, flush, OnlyAnims, dirs_finish]
    exact k3 _ _ (by change OnlyAnims (startState P H S ks env late).runs; rw [hr]; exact n)
  | frame T =>
    obtain ⟨_, _, _, _, e⟩ := frame_spec g v
    simp only [step, e, OnlyAnims, dirs_finish]; exact n
  | user k on => simp only [step]; split <;> exact n
  | style k inl => simp only [step]; split <;> exact n

/-- **animate.no-events**: when the elements have no transition directive, no transition event is ever
    dispatched, whatever is animated. -/
theorem animate_silent (hP : P.Timed) (h0 : P.dirs = []) {S : St F} (h : Reach P H S) (T : F) (r el : Nat)
    (name : String) : (T, .event r el name) ∉ S.log := by
  intro hl
  obtain ⟨x, hx, hd⟩ := animate_no_events hP h T r el name hl
  have n : OnlyAnims S.runs := by
    clear hl hx
    induction h with
    | mount ks env h => intro d hd; simp [mount] at hd
    | step S o h' v ih => exact onlyAnims_step hP h0 h' ih o v
  exact hd (n _ (List.mem_map_of_mem (List.mem_of_getElem? hx)))

/-! ## animate.abort -/

/-- **animate.abort**: for every item that an update could animate (it stays, and its removal had not
    started), each run of an animation of its element that existed before is aborted by the flush, whether or
    not the rectangle has changed; and no Web Animation of the directive applies to the element in the
    document in which its new rectangle is measured. -/
theorem animate_abort (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) (i : Item) (hi : i ∈ S.items) (hk : i.key ∈ ks) (ho : i.out = none) :
    (∀ (r : Nat) (x : Run F), S.runs[r]? = some x → x.dir = none → x.el = i.el →
      ∃ y : Run F, (flush P H S ks env late).runs[r]? = some y ∧ y.aborted = true ∧ y.styled = false) ∧
    ∀ e ∈ (toDoc P H S ks env late i.el).effects, e.el = i.el → e.dir ≠ none := by
  have g := reach_good hP h
  have f := flush_spec (H := H) hP g.inv g.items nd env late
  refine ⟨fun r x hx hd he => ?_, (animate_document hP h nd env late i.el).2.2.2.2.2⟩
  obtain ⟨y, hy, ha⟩ := f.aborted _ ((mem_moving g.items ks _).2 ⟨i, hi, hk, ho, rfl⟩) r x hx hd he
  refine ⟨y, hy, ha, ?_⟩
  have hdy : y.dir = none := by
    have u := startState_spec (H := H) g.inv g.items ks env late
    obtain ⟨_, _, g1, _, _⟩ := fold_apply (H := H) hP (moving H S ks) _ _ [] u.inv u.inv
      ⟨Rest.refl _, ⟨[], by simp, by simp⟩, fun _ _ => rfl⟩ (moving_nodup g.items nd) (by simp)
    obtain ⟨i1, _⟩ := fold_apply (H := H) hP (moving H S ks) _ _ [] u.inv u.inv
      ⟨Rest.refl _, ⟨[], by simp, by simp⟩, fun _ _ => rfl⟩ (moving_nodup g.items nd) (by simp)
    obtain ⟨z, hz, l⟩ := g1 r x ((u.same.runs r x hd).2 hx)
    obtain ⟨gone, q⟩ := finish_spec i1
    have hy' := q.runs r z hz (l.dir.trans hd)
    change (flush P H S ks env late).runs[r]? = _ at hy'
    rw [hy] at hy'; cases hy'
    have hdz := l.dir.trans hd
    simp only [endX, advX, beginX, finX]
    split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> exact hdz
  exact (f.inv.run r y hy hdy).ab ha

/-! ## animate.fix, animate.fix.positioned, animate.unfix -/

/-- The state after step 4 of AnimateEachUpdate, in which the removed items are measured. -/
def movedState (P : Prog F) (S : St F) (ks : List Nat) (env : Env) : St F := placed P { S with env := env } ks

/-- The document with the items that the update fixes taken out of the layout, before any translation. -/
def outDoc (P : Prog F) (H : Host F) (S : St F) (ks : List Nat) (env : Env) : Dom F :=
  takenOut H (movedState P S ks env) (removedEls (movedState P S ks env) ks)

/-- An element is fixed by the update: its item is removed by it, `getAnimations()` returns nothing, and its
    computed `position` is neither `absolute` nor `fixed` (animate.fix). -/
def Fixed (P : Prog F) (H : Host F) (S : St F) (ks : List Nat) (env : Env) (e : Nat) : Prop :=
  (∃ i ∈ S.items, i.el = e ∧ i.key ∉ ks ∧ i.out = none) ∧ getAnims (movedState P S ks env) e = false ∧
    (H.computed (dom (movedState P S ks env)) e).position ≠ "absolute" ∧
    (H.computed (dom (movedState P S ks env)) e).position ≠ "fixed"

theorem mem_fixIds (hP : P.Timed) {S : St F} (h : Reach P H S) (ks : List Nat) (env : Env) (e : Nat) :
    (fixIds H (movedState P S ks env) (removedEls (movedState P S ks env) ks)).contains e = true ↔
      Fixed P H S ks env e := by
  have g := reach_good hP h
  have r := resumeAll_spec (P := P) (S := { S with env := env }) (g.inv.congr rfl rfl rfl rfl rfl) ks
  have hm := mem_removed_placed (P := P) (S := S) (r.items : _ = S.items) ks e
  simp only [List.contains_eq_mem, decide_eq_true_eq, fixIds, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_true', positioned, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact and_congr hm Iff.rfl

theorem flush_inline (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) : (flush P H S ks env late).inline =
      (fix H (movedState P S ks env) (removedEls (movedState P S ks env) ks)).inline ∧
    (flush P H S ks env late).saved =
      (fix H (movedState P S ks env) (removedEls (movedState P S ks env) ks)).saved := by
  have g := reach_good hP h
  have f := flush_spec (H := H) hP g.inv g.items nd env late
  have u := startState_spec (H := H) g.inv g.items ks env late
  exact ⟨f.inline.trans u.inline, f.saved.trans u.saved⟩

/-- The document in which the removed items are measured (animate.fix, sec-animateeachupdate step 5): the new
    items have been created and all items of the collection are in their new order; the inline styles of the
    elements that existed are those from before the update, with the ones of the items that are selected
    again restored. -/
theorem animate_fix_document (hP : P.Timed) {S : St F} (h : Reach P H S) (ks : List Nat)
    (env : Env) : (dom (movedState P S ks env)).shown = ks.map (elAfter S ks) ∧
      (dom (movedState P S ks env)).leaving = (S.items.filter (fun i => !ks.contains i.key)).map (·.el) ∧
      ∀ i ∈ S.items, (dom (movedState P S ks env)).inline i.el =
        if i.key ∈ ks ∧ i.out ≠ none then (S.saved i.el).getD (S.inline i.el) else S.inline i.el := by
  have g := reach_good hP h
  obtain ⟨_, _, _, o, _, _, m, e, _⟩ := placed_spec (P := P) (S := { S with env := env })
    (g.inv.congr rfl rfl rfl rfl rfl) ks
  change (movedState P S ks env).order = _ at o
  change (movedState P S ks env).items = ks.map (itemAfter S ks) ++
    S.items.filter (fun i => !ks.contains i.key) at m
  have k1 : ∀ i ∈ ks.map (itemAfter S ks), ks.contains i.key = true := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
    simpa [itemAfter] using hk
  have k2 : ∀ i ∈ S.items.filter (fun i => !ks.contains i.key), ks.contains i.key = false := by
    intro i hi; simpa using (List.mem_filter.1 hi).2
  refine ⟨?_, ?_, ?_⟩
  · simp only [dom, o, m, List.filter_append]
    rw [List.filter_eq_self.2 k1, List.filter_eq_nil_iff.2 (fun i hi => by rw [k2 i hi]; simp)]
    simp only [List.append_nil, List.map_map]; rfl
  · simp only [dom, o, m, List.filter_append]
    rw [List.filter_eq_nil_iff.2 (fun i hi => by rw [k1 i hi]; simp),
      List.filter_eq_self.2 (fun i hi => by rw [k2 i hi]; rfl)]
    simp only [List.nil_append]
  · intro i hi
    refine (e i.el (g.items.lt i hi)).trans ?_
    simp only [unfixed]
    have hm := mem_resumedEls (g.items.env env) ks i.el
    by_cases c : i.key ∈ ks ∧ i.out ≠ none
    · rw [ite_eq_left (hm.2 ⟨i, hi, rfl, c.1, c.2⟩), ite_eq_left c]
    · rw [ite_eq_right, ite_eq_right c]
      intro hc
      obtain ⟨j, hj, he, h1, h2⟩ := hm.1 hc
      rw [inj_of_nodup _ _ g.items.els j hj i hi he] at h1 h2
      exact c ⟨h1, h2⟩

/-- The document `outDoc`: every item that the update fixes has the inline `position: absolute` and the
    `width` and `height` of its computed style in the document before any of them was changed; everything
    else is as in that document (animate.fix). -/
theorem animate_fix_out (hP : P.Timed) {S : St F} (h : Reach P H S) (ks : List Nat) (env : Env) (e : Nat) :
    (Fixed P H S ks env e → (outDoc P H S ks env).inline e =
      { (dom (movedState P S ks env)).inline e with
        position := "absolute"
        width := (H.computed (dom (movedState P S ks env)) e).width
        height := (H.computed (dom (movedState P S ks env)) e).height }) ∧
    (¬ Fixed P H S ks env e → (outDoc P H S ks env).inline e = (dom (movedState P S ks env)).inline e) ∧
    (outDoc P H S ks env).shown = (dom (movedState P S ks env)).shown ∧
    (outDoc P H S ks env).leaving = (dom (movedState P S ks env)).leaving ∧
    (outDoc P H S ks env).effects = (dom (movedState P S ks env)).effects := by
  have hm := mem_fixIds hP h ks env e
  refine ⟨fun c => ?_, fun c => ?_, rfl, rfl, rfl⟩
  · simp only [outDoc, takenOut, hm.2 c, ite_true]; rfl
  · have : (fixIds H (movedState P S ks env) (removedEls (movedState P S ks env) ks)).contains e = false := by
      cases q : (fixIds H (movedState P S ks env) (removedEls (movedState P S ks env) ks)).contains e with
      | false => rfl
      | true => exact absurd (hm.1 q) c
    simp only [outDoc, takenOut, this, Bool.false_eq_true, ite_false]; rfl

/-- **animate.fix**: when a flush removes an item whose element has no animation and is not positioned, its
    inline `position` becomes `absolute` and its inline `width` and `height` those of its computed style from
    before any removed item was changed; and if the left or the top of its rectangle, when every removed item
    has been taken out of the layout, differs from that of its from rectangle, the translation back to the
    from rectangle is appended to its inline `transform`, or becomes it when it was empty. -/
theorem animate_fix (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) (i : Item) (hi : i ∈ S.items) (hk : i.key ∉ ks) (ho : i.out = none)
    (ha : getAnims (movedState P S ks env) i.el = false)
    (hp : (H.computed (dom (movedState P S ks env)) i.el).position ≠ "absolute")
    (hq : (H.computed (dom (movedState P S ks env)) i.el).position ≠ "fixed") :
    let D := dom (movedState P S ks env)
    let a := H.rect D i.el
    let b := H.rect (outDoc P H S ks env) i.el
    let s := (flush P H S ks env late).inline i.el
    s.position = "absolute" ∧ s.width = (H.computed D i.el).width ∧ s.height = (H.computed D i.el).height ∧
    (a.left = b.left ∧ a.top = b.top → s.transform = (S.inline i.el).transform) ∧
    (a.left ≠ b.left ∨ a.top ≠ b.top →
      let t := "translate(" ++ H.num (a.left - b.left) ++ "px, " ++ H.num (a.top - b.top) ++ "px)"
      ((S.inline i.el).transform = "" → s.transform = t) ∧
      ((S.inline i.el).transform ≠ "" → s.transform = (S.inline i.el).transform ++ " " ++ t)) := by
  have hc := (mem_fixIds hP h ks env i.el).2 ⟨⟨i, hi, rfl, hk, ho⟩, ha, hp, hq⟩
  have e0 : (movedState P S ks env).inline i.el = S.inline i.el := by
    have := (animate_fix_document hP h ks env).2.2 i hi
    simp only [hk, false_and, ite_false] at this; exact this
  simp only [(flush_inline hP h nd env late).1, fix, hc, ite_true]
  change let D := dom (movedState P S ks env); _
  have e1 : (takenOut H (movedState P S ks env) (removedEls (movedState P S ks env) ks)).inline i.el =
      { S.inline i.el with
        position := "absolute"
        width := (H.computed (dom (movedState P S ks env)) i.el).width
        height := (H.computed (dom (movedState P S ks env)) i.el).height } := by
    simp only [takenOut, hc, ite_true, e0]
  simp only [e1, e0]
  change _ ∧ _ ∧ _ ∧ (_ → _) ∧ (_ → _)
  simp only [outDoc]
  split
  · rename_i c
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun n => by rcases n with n | n <;> simp [c.1, c.2] at n⟩
  · rename_i c
    refine ⟨rfl, rfl, rfl, fun d => absurd d c, fun _ => ⟨fun z => ?_, fun z => ?_⟩⟩
    · simp only [appendTransform, z, ite_true]; rfl
    · simp only [appendTransform, z, ite_false]; rfl

/-- **animate.fix.positioned**: a flush that removes an item whose element has the computed `position`
    `absolute` or `fixed` leaves its inline `position`, `width`, `height` and `transform` as they were. -/
theorem animate_fix_positioned (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) (i : Item) (hi : i ∈ S.items) (hk : i.key ∉ ks) (_ho : i.out = none)
    (hp : (H.computed (dom (movedState P S ks env)) i.el).position = "absolute" ∨
      (H.computed (dom (movedState P S ks env)) i.el).position = "fixed") :
    (flush P H S ks env late).inline i.el = S.inline i.el := by
  have e0 : (movedState P S ks env).inline i.el = S.inline i.el := by
    have := (animate_fix_document hP h ks env).2.2 i hi
    simp only [hk, false_and, ite_false] at this; exact this
  have hc : (fixIds H (movedState P S ks env) (removedEls (movedState P S ks env) ks)).contains i.el = false := by
    cases q : (fixIds H (movedState P S ks env) (removedEls (movedState P S ks env) ks)).contains i.el with
    | false => rfl
    | true =>
      obtain ⟨_, _, h1, h2⟩ := (mem_fixIds hP h ks env i.el).1 q
      rcases hp with hp | hp
      · exact absurd hp h1
      · exact absurd hp h2
  simp only [(flush_inline hP h nd env late).1, fix, hc, Bool.false_eq_true, ite_false, e0]

/-- An operation that neither selects the item with the key `k` nor sets its inline styles. -/
def Away (k : Nat) : Op F → Prop
  | .flush ks _ _ => k ∉ ks
  | .style j _ => j ≠ k
  | _ => True

/-- Any operations of which none selects the item with the key `k` or sets its inline styles. -/
inductive Meanwhile (P : Prog F) (H : Host F) (k : Nat) : St F → St F → Prop
  | refl (S : St F) : Meanwhile P H k S S
  | step (S S' : St F) (o : Op F) (h : Meanwhile P H k S S') (v : Valid S' o) (a : Away k o) :
    Meanwhile P H k S (step P H S' o)

/-- The element `el` belongs to an item with the key `k` that is being removed, or is gone. -/
def Leaving (S : St F) (el k : Nat) : Prop :=
  el < S.next ∧ ∀ i ∈ S.items, i.el = el → i.key = k ∧ i.out ≠ none

theorem leaving_step (hP : P.Timed) {S : St F} (h : Reach P H S) {el k : Nat} (l : Leaving S el k) (o : Op F)
    (v : Valid S o) (a : Away k o) : Leaving (step P H S o) el k ∧
      (step P H S o).inline el = S.inline el ∧ (step P H S o).saved el = S.saved el := by
  have g := reach_good hP h
  cases o with
  | flush ks env late =>
    have f := flush_spec (H := H) hP g.inv g.items (ks := ks) v env late
    obtain ⟨_, _, _, _, _, _, _, e1, e2⟩ := placed_spec (P := P) (S := { S with env := env })
      (g.inv.congr rfl rfl rfl rfl rfl) ks
    have n1 : el ∉ resumedEls { S with env := env } ks := by
      intro hc
      obtain ⟨i, hi, he, hk, _⟩ := (mem_resumedEls (g.items.env env) ks el).1 hc
      exact a ((l.2 i hi he).1 ▸ hk)
    have n2 : el ∉ removedEls (movedState P S ks env) ks := by
      intro hc
      have r := resumeAll_spec (P := P) (S := { S with env := env }) (g.inv.congr rfl rfl rfl rfl rfl) ks
      obtain ⟨i, hi, he, _, hn⟩ := (mem_removed_placed (P := P) (S := S) (r.items : _ = S.items) ks el).1 hc
      exact (l.2 i hi he).2 hn
    have n3 : (removedEls (movedState P S ks env) ks).contains el = false := by simpa using n2
    have n4 : (fixIds H (movedState P S ks env) (removedEls (movedState P S ks env) ks)).contains el = false := by
      have : el ∉ fixIds H (movedState P S ks env) (removedEls (movedState P S ks env) ks) :=
        fun hc => n2 (List.mem_filter.1 hc).1
      simpa using this
    have m1 : (movedState P S ks env).inline el = S.inline el :=
      (e1 el l.1).trans (by simp only [unfixed, n1, ite_false])
    have m2 : (movedState P S ks env).saved el = S.saved el := (e2 el).trans (by rw [ite_eq_right n1])
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have := f.next; simp only [step]; rw [this]; have := l.1; omega
    · intro i hi he
      rcases f.old i hi with hk | ⟨ho, j, hj, h1, h2⟩
      · -- an item of the collection has another key, so another element
        exfalso
        have hl : el < S.next := l.1
        have hs : i.el = elAfter S ks i.key := by
          have u := startState_spec (H := H) g.inv g.items ks env late
          obtain ⟨q, hq⟩ : ∃ q : Item → Bool, (flush P H S ks env late).items =
              (startState P H S ks env late).items.filter q := by
            obtain ⟨i1, r1, _⟩ := fold_apply (H := H) hP (moving H S ks) _ _ [] u.inv u.inv
              ⟨Rest.refl _, ⟨[], by simp, by simp⟩, fun _ _ => rfl⟩ (moving_nodup g.items v) (by simp)
            obtain ⟨gone, w⟩ := finish_spec i1
            obtain ⟨q, hq⟩ := finished_filter w
            exact ⟨q, by rw [← r1.items]; exact hq⟩
          change i ∈ (flush P H S ks env late).items at hi
          rw [hq] at hi
          obtain ⟨c, hc, _, _⟩ := u.items
          have hi := (List.mem_filter.1 hi).1
          rw [hc] at hi
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
          rcases List.mem_append.1 hj with hj | hj
          · obtain ⟨k', _, rfl⟩ := List.mem_map.1 hj; rfl
          · have := (List.mem_filter.1 hj).2
            simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
            exact absurd hk this
        by_cases c : ∃ j ∈ S.items, j.key = i.key
        · obtain ⟨j, hj, hjk⟩ := c
          rw [← hjk, elAfter_old g.items ks hj] at hs
          exact a ((l.2 j hj (hs ▸ he)).1 ▸ (hjk ▸ hk))
        · rw [elAfter_new S ks (fun j hj e => c ⟨j, hj, e⟩)] at hs
          omega
      · exact ⟨h2 ▸ (l.2 j hj (h1.trans he)).1, ho⟩
    · simp only [step, (flush_inline hP h v env late).1, fix, n4, Bool.false_eq_true, ite_false]
      exact m1
    · simp only [step, (flush_inline hP h v env late).2, fix, n3, n4, Bool.false_eq_true, ite_false]
      exact m2
  | frame T =>
    obtain ⟨_, gone, f, b, _⟩ := frame_spec g v
    obtain ⟨p, hp⟩ := finished_filter f
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [step, b.next, f.next]; exact l.1
    · intro i hi
      simp only [step, b.items, hp] at hi
      exact l.2 i (List.mem_filter.1 hi).1
    · simp only [step, b.inline, f.inline]
    · simp only [step, b.saved, f.saved]
  | user j on => simp only [step]; split <;> exact ⟨l, rfl, rfl⟩
  | style j inl =>
    simp only [step]
    cases hj : elOf S j with
    | none => exact ⟨l, rfl, rfl⟩
    | some e =>
      refine ⟨l, ?_, rfl⟩
      have : el ≠ e := by
        intro c; subst c
        simp only [elOf, Option.map_eq_some_iff] at hj
        obtain ⟨i, hi, he⟩ := hj
        have hk := List.find?_some hi
        simp only [beq_iff_eq] at hk
        exact a (hk.symm.trans (l.2 i (List.mem_of_find?_eq_some hi) he).1)
      simp only [this, ite_false]

/-- The element of an item that a flush does not select belongs to an item that is being removed, or is gone. -/
theorem leaving_flush (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) {i : Item} (hi : i ∈ S.items) (hk : i.key ∉ ks) :
    Leaving (flush P H S ks env late) i.el i.key := by
  have g := reach_good hP h
  have f := flush_spec (H := H) hP g.inv g.items nd env late
  refine ⟨by rw [f.next]; have := g.items.lt i hi; omega, ?_⟩
  intro j hj he
  rcases f.old j hj with hc | ⟨hn, j', hj', h2, h3⟩
  · exfalso
    have u := startState_spec (H := H) g.inv g.items ks env late
    obtain ⟨i1, r1, _⟩ := fold_apply (H := H) hP (moving H S ks) _ _ [] u.inv u.inv
      ⟨Rest.refl _, ⟨[], by simp, by simp⟩, fun _ _ => rfl⟩ (moving_nodup g.items nd) (by simp)
    obtain ⟨gone, w⟩ := finish_spec i1
    obtain ⟨q, hq⟩ := finished_filter w
    change (flush P H S ks env late).items = _ at hq
    rw [hq, r1.items] at hj
    obtain ⟨c, hc', _, _⟩ := u.items
    have hj := (List.mem_filter.1 hj).1
    rw [hc'] at hj
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hj
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hz
      have he : elAfter S ks k' = elAfter S ks i.key := by rw [elAfter_old g.items ks hi]; exact he
      exact hk (elAfter_inj g.items hk' he ▸ hk')
    · have := (List.mem_filter.1 hz).2
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
      exact this hc
  · exact ⟨by rw [← h3, inj_of_nodup _ _ g.items.els j' hj' i hi (h2.trans he)], hn⟩

/-- **animate.unfix**: take an item that a flush removes, whether or not it is fixed, then any operations
    that do not select it and do not set its inline styles (animation frames, other updates, animations of
    user code); when the item is still in the document and a flush selects it again, its inline `position`,
    `width`, `height` and `transform` are the ones that it had before it was removed. -/
theorem animate_unfix (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) (i : Item) (hi : i ∈ S.items) (hk : i.key ∉ ks) (ho : i.out = none) {S' : St F}
    (m : Meanwhile P H i.key (flush P H S ks env late) S') (stay : ∃ j ∈ S'.items, j.el = i.el)
    {ks' : List Nat} (nd' : ks'.Nodup) (hk' : i.key ∈ ks') (env' late' : Env) :
    (flush P H S' ks' env' late').inline i.el = S.inline i.el := by
  have g := reach_good hP h
  have h1 : Reach P H (flush P H S ks env late) := .step S (.flush ks env late) h nd
  have f := flush_spec (H := H) hP g.inv g.items nd env late
  have e0 : (movedState P S ks env).inline i.el = S.inline i.el := by
    have := (animate_fix_document hP h ks env).2.2 i hi
    simp only [hk, false_and, ite_false] at this; exact this
  have rm : (removedEls (movedState P S ks env) ks).contains i.el = true := by
    have r := resumeAll_spec (P := P) (S := { S with env := env }) (g.inv.congr rfl rfl rfl rfl rfl) ks
    have := (mem_removed_placed (P := P) (S := S) (r.items : _ = S.items) ks i.el).2 ⟨i, hi, rfl, hk, ho⟩
    simp only [List.contains_eq_mem, decide_eq_true_eq]; exact this
  -- after the removal the item is leaving, and the saved styles are the ones from before
  have l1 : Leaving (flush P H S ks env late) i.el i.key := leaving_flush hP h nd env late hi hk
  have s1 : ((flush P H S ks env late).saved i.el).getD ((flush P H S ks env late).inline i.el) =
      S.inline i.el := by
    obtain ⟨q1, q2⟩ := flush_inline hP h nd env late
    rw [q1, q2]
    simp only [fix, rm, ite_true, e0]
    split <;> rfl
  -- it stays like that
  have key : Reach P H S' ∧ Leaving S' i.el i.key ∧ (S'.saved i.el).getD (S'.inline i.el) = S.inline i.el := by
    clear stay
    generalize flush P H S ks env late = S0 at m h1 l1 s1
    induction m with
    | refl => exact ⟨h1, l1, s1⟩
    | step S2 o m v a ih =>
      obtain ⟨r2, l2, s2⟩ := ih
      obtain ⟨l3, e1, e2⟩ := leaving_step hP r2 l2 o v a
      exact ⟨.step S2 o r2 v, l3, by rw [e1, e2]; exact s2⟩
  obtain ⟨r', l', s'⟩ := key
  have g' := reach_good hP r'
  obtain ⟨j, hj, he⟩ := stay
  obtain ⟨hjk, hjo⟩ := l'.2 j hj he
  have e2 := (animate_fix_document hP r' ks' env').2.2 j hj
  rw [ite_eq_left ⟨by rw [hjk]; exact hk', hjo⟩, he, s'] at e2
  have nc : (fixIds H (movedState P S' ks' env') (removedEls (movedState P S' ks' env') ks')).contains i.el =
      false := by
    cases q : (fixIds H (movedState P S' ks' env') (removedEls (movedState P S' ks' env') ks')).contains i.el with
    | false => rfl
    | true =>
      obtain ⟨⟨z, hz, h2, h3, _⟩, _⟩ := (mem_fixIds hP r' ks' env' i.el).1 q
      exact absurd ((l'.2 z hz h2).1 ▸ hk') h3
  simp only [(flush_inline hP r' nd' env' late').1, fix, nc, Bool.false_eq_true, ite_false]
  exact e2

/-- **animate.unfix**, the second sentence: when the flush that removes the item does not fix its position
    (`hf`: it is positioned or animated, see `Fixed`), a flush that selects it again leaves its inline
    `position`, `width`, `height` and `transform` as they are then, whatever happened in between, also if user
    code set them (`Op.style`), and also if the item was fixed at an earlier removal. -/
theorem animate_unfix_unchanged (hP : P.Timed) {S : St F} (h : Reach P H S) {ks : List Nat} (nd : ks.Nodup)
    (env late : Env) (i : Item) (hi : i ∈ S.items) (hk : i.key ∉ ks) (ho : i.out = none)
    (hf : ¬ Fixed P H S ks env i.el) {os : List (Op F)}
    (vo : ∀ n o, os[n]? = some o → Valid ((os.take n).foldl (step P H) (flush P H S ks env late)) o)
    (ao : ∀ o ∈ os, ∀ ks' e l, o = .flush ks' e l → i.key ∉ ks')
    {ks' : List Nat} (nd' : ks'.Nodup) (hk' : i.key ∈ ks') (env' late' : Env) :
    let S' := os.foldl (step P H) (flush P H S ks env late)
    (∃ j ∈ S'.items, j.el = i.el) → (flush P H S' ks' env' late').inline i.el = S'.inline i.el := by
  intro S' stay
  have g := reach_good hP h
  have nf : (fixIds H (movedState P S ks env) (removedEls (movedState P S ks env) ks)).contains i.el = false := by
    rw [Bool.eq_false_iff]; exact fun c => hf ((mem_fixIds hP h ks env i.el).1 c)
  have rm : (removedEls (movedState P S ks env) ks).contains i.el = true := by
    have r := resumeAll_spec (P := P) (S := { S with env := env }) (g.inv.congr rfl rfl rfl rfl rfl) ks
    have := (mem_removed_placed (P := P) (S := S) (r.items : _ = S.items) ks i.el).2 ⟨i, hi, rfl, hk, ho⟩
    simp only [List.contains_eq_mem, decide_eq_true_eq]; exact this
  -- the removal forgets older saved styles, and nothing saves styles until the item is selected
  have s1 : (flush P H S ks env late).saved i.el = none := by
    simp only [(flush_inline hP h nd env late).2, fix, nf, rm, Bool.false_eq_true, ite_false, ite_true]
  have key : ∀ (os : List (Op F)) (S0 : St F), Reach P H S0 → Leaving S0 i.el i.key → S0.saved i.el = none →
      (∀ n o, os[n]? = some o → Valid ((os.take n).foldl (step P H) S0) o) →
      (∀ o ∈ os, ∀ ks' e l, o = .flush ks' e l → i.key ∉ ks') →
      Reach P H (os.foldl (step P H) S0) ∧ Leaving (os.foldl (step P H) S0) i.el i.key ∧
        (os.foldl (step P H) S0).saved i.el = none := by
    intro os
    induction os with
    | nil => intro S0 r l s _ _; exact ⟨r, l, s⟩
    | cons o os ih =>
      intro S0 r l s vo ao
      have v : Valid S0 o := vo 0 o rfl
      have next : Leaving (step P H S0 o) i.el i.key ∧ (step P H S0 o).saved i.el = none := by
        cases o with
        | style j inl => simp only [step]; split <;> exact ⟨l, s⟩
        | flush ks' e l' =>
          obtain ⟨l2, _, s2⟩ := leaving_step hP r l _ v (ao _ List.mem_cons_self ks' e l' rfl)
          exact ⟨l2, s2.trans s⟩
        | frame T => obtain ⟨l2, _, s2⟩ := leaving_step hP r l _ v trivial; exact ⟨l2, s2.trans s⟩
        | user j on => obtain ⟨l2, _, s2⟩ := leaving_step hP r l _ v trivial; exact ⟨l2, s2.trans s⟩
      exact ih _ (.step S0 o r v) next.1 next.2 (fun n o' hn => vo (n + 1) o' hn)
        (fun o' m => ao o' (List.mem_cons_of_mem _ m))
  obtain ⟨r', l', s'⟩ := key os _ (.step S (.flush ks env late) h nd) (leaving_flush hP h nd env late hi hk) s1 vo ao
  change Reach P H S' at r'
  change Leaving S' _ _ at l'
  change S'.saved _ = _ at s'
  clear_value S'
  obtain ⟨j, hj, he⟩ := stay
  obtain ⟨hjk, hjo⟩ := l'.2 j hj he
  have e2 := (animate_fix_document hP r' ks' env').2.2 j hj
  rw [ite_eq_left ⟨by rw [hjk]; exact hk', hjo⟩, he, s', Option.getD_none] at e2
  have nc : (fixIds H (movedState P S' ks' env') (removedEls (movedState P S' ks' env') ks')).contains i.el =
      false := by
    rw [Bool.eq_false_iff]
    intro q
    obtain ⟨⟨z, hz, h2, h3, _⟩, _⟩ := (mem_fixIds hP r' ks' env' i.el).1 q
    exact absurd ((l'.2 z hz h2).1 ▸ hk') h3
  simp only [(flush_inline hP r' nd' env' late').1, fix, nc, Bool.false_eq_true, ite_false]
  exact e2

end Pkg13Transitions10
end SvelteRender
