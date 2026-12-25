/-
  Annex D.1, package 07-reactivity-01: the requirements of sec-reactivity-scheduling-functions that speak of the microtask
  queue, `flushSync`, `tick` and `settled`, as theorems about the host (`Pkg07Reactivity01Host.lean`) in
  every state that a program reaches (`Inv`, `reach_inv`).
-/
import SvelteReactivity.Pkg07Reactivity01Inv

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity01

open SvelteReactivity SvelteReactivity.XM

variable {V X R J : Type} [Inhabited V] [DecidableEq V] (c : Cfg V X R J)

/-! ### What a flush leaves -/

/-- **Nothing is pending**: there is no current batch, nothing is scheduled, and every live effect that
  no exception dropped is up to date with the current values of the signals (`UpToDate`,
  req reactivity.inv.no-lost-updates). -/
def Clean (m : MS V X R) : Prop :=
  m.bopen = false ∧ m.sched = [] ∧ ∀ e, m.live e = true → e ∉ m.held → UpToDate m e

/-- In every state of the host, the only pending effects are those that the current batch scheduled
  and those that an exception dropped (req batch.inv.flush-completeness). -/
theorem dirty_pending {w : W V X R J} (h : Inv c w) {e : Nat} (hl : w.m.live e = true) (hn : ¬ UpToDate w.m e) :
    e ∈ w.m.sched ∨ e ∈ w.m.held := by
  obtain ⟨_, hstk, hfr, hx, hgi, _⟩ := h.top
  cases hd : w.m.dirtyB e with
  | false => exact absurd (upToDate_of hl hd) hn
  | true =>
    rcases hgi hx e (by simp) hl (by simp [MS.running, hstk]) hd with h | ⟨f, hf, _⟩ | h
    · exact .inl h
    · rw [hfr] at hf; cases hf
    · exact .inr h

theorem clean_of {w : W V X R J} (h : Inv c w) (hb : w.m.bopen = false) : Clean w.m := by
  have hs : w.m.sched = [] := by
    cases hs : w.m.sched with
    | nil => rfl
    | cons a l => have := h.sch (by rw [hs]; simp); rw [hb] at this; cases this
  refine ⟨hb, hs, fun e hl hh => ?_⟩
  by_cases hu : UpToDate w.m e
  · exact hu
  · rcases dirty_pending c h hl hu with h' | h'
    · rw [hs] at h'; cases h'
    · exact absurd h' hh

/-- The two results of Flush() (sec-flush): undefined, or the exception that ended it. -/
theorem flushNow_res (w : W V X R J) : (flushNow c w).2 = .ok c.undef ∨ (flushNow c w).2 = .error c.flushErr := by
  unfold flushNow; split
  · dsimp only; split
    · exact .inr rfl
    · exact .inl rfl
  · exact .inl rfl

/-- If the whole flush ends without an exception, its first round does. -/
theorem firstRound_of_ok (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {m : MS V X R} (hs : Good c.g m)
    (hx : (go c.g c.fuel .flush m).exc = false) : firstRound c m = true := by
  have hm := excF c.g (go_post c.g hg c.fuel .flush hs).1 hx
  unfold firstRound
  split
  · rename_i h0; rw [h0, go] at hx; cases hx
  · rename_i n hn
    rw [hn] at hx
    split
    · rfl
    · rename_i h0
      by_cases hl : c.g.limit < m.count
      · rw [go, ite_eq_right (by simp [hsv]), ite_eq_right (by simp [hm]), ite_eq_right h0, ite_eq_left hl] at hx
        cases hx
      · rw [flush_step c.g n hsv hm h0 hl] at hx
        have hs1 : Good c.g (roundStart c.g m) :=
          (flushStep_ok c.g hs (by omega) (gi_all c.g hs (E := List.range m.next) (fun e he => List.mem_range.mpr he))).1.good
        have p := (go_post c.g hg n .round hs1).1
        have := excF c.g (go_post c.g hg n .flush p.good).1 hx
        simp [hl, this]

/-- **A flush that returns normally applies everything** (req batch.inv.flush-completeness,
  req batch.flushsync.applies): nothing is pending after it, every effect that no exception had dropped
  before it is up to date, every batch that existed is gone, and the promise of `settled()` of the
  batch is resolved with undefined (step 10 of sec-processbatch). -/
theorem flushNow_applies (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Inv c w)
    (hr : (flushNow c w).2 = .ok c.undef) :
    Clean (flushNow c w).1.m ∧ (∀ e, (flushNow c w).1.m.live e = true → e ∉ w.m.held → UpToDate (flushNow c w).1.m e) ∧
      (∀ b, b ≤ w.m.bid → Gone b (flushNow c w).1.m) ∧
      (∀ p, w.settled = some p → (flushNow c w).1.proms[p]? = some (PS.done (.ok c.undef))) := by
  obtain ⟨⟨i, s, _⟩, hb, hsc⟩ := flushNow_ok c hg hsv h
  have hc := clean_of c i hb
  have hheld : ∀ e ∈ (flushNow c w).1.m.held, e ∈ w.m.held := by
    unfold flushNow at hr ⊢
    split at hr
    · rename_i ho
      rw [ite_eq_left ho]
      dsimp only at hr ⊢
      split at hr
      · cases hr
      · rename_i hx
        intro e he
        have : (commit c (firstRound c w.m) (settle (go c.g c.fuel .flush w.m)) w).m = settle (go c.g c.fuel .flush w.m) := rfl
        rw [this] at he
        unfold settle at he; rw [ite_eq_right hx] at he
        exact (go_post c.g hg c.fuel .flush h.top.1).1.held e he
    · rename_i ho; rw [ite_eq_right ho]; exact fun _ h => h
  refine ⟨hc, fun e hl hn => hc.2.2 e hl (fun hh => hn (hheld e hh)), fun b hb' => flushNow_gone c hg hsv h hb', fun p hp => ?_⟩
  have ho := h.set p hp
  unfold flushNow at hr ⊢
  rw [ite_eq_left ho] at hr ⊢
  dsimp only at hr ⊢
  split at hr
  · cases hr
  · rename_i hx
    exact (commit_ok c h (mop_flush c hg hsv h.top) _).2.2.2 p hp
      (.inr ⟨((mop_flush c hg hsv h.top).bid), (settle_flush c hsv c.fuel w.m).1⟩)
      (firstRound_of_ok c hg hsv h.top.1 (by simpa using hx))

/-! ### `flushSync` -/

/-- **`flushSync()` with no batch does nothing and returns undefined** (req batch.flushsync.idle): the
  whole state of the host is unchanged. -/
theorem flushSync_idle (w : W V X R J) (h : w.m.bopen = false) : flushArg c none w = (w, .ok c.undef) := by
  simp [flushArg, argTruthy, c.truthy_undef, flushNow, h]

/-- The same for a batch in which nothing is scheduled, for example the one of `settled()`
  (req batch.flushsync.idle): the batch ends, no effect runs, no signal and no effect changes, and the
  result is undefined. -/
theorem flushSync_nothing_scheduled (hsv : c.g.server = false) (hfu : c.fuel ≠ 0) {w : W V X R J} (h : Inv c w)
    (hs : w.m.sched = []) : (flushArg c none w).2 = .ok c.undef ∧ (flushArg c none w).1.m = { w.m with bopen := false } := by
  cases hb : w.m.bopen with
  | false => rw [flushSync_idle c w hb]; refine ⟨rfl, ?_⟩; show w.m = _; rw [← hb]
  | true =>
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hfu
    have e : go c.g c.fuel .flush w.m = { w.m with bopen := false } := by
      rw [hn, go, ite_eq_right (by simp [hsv]), ite_eq_right (by simp [h.top.2.2.2.1]), ite_eq_left hs]
    have hx : ({ w.m with bopen := false } : MS V X R).exc = false := h.top.2.2.2.1
    have e2 : settle ({ w.m with bopen := false } : MS V X R) = { w.m with bopen := false } := by
      unfold settle; rw [ite_eq_right (by simpa using h.top.2.2.2.1)]; rw [← h.cnt]
    have e1 : flushNow c ({ w with sync := true } : W V X R J) =
        (commit c (firstRound c w.m) { w.m with bopen := false } { w with sync := true }, .ok c.undef) := by
      unfold flushNow
      simp only [hb, ↓reduceIte, e, e2, hx, Bool.false_eq_true]
    simp only [flushArg, argTruthy, c.truthy_undef, Bool.false_eq_true, ↓reduceIte, e1]
    exact ⟨trivial, rfl⟩

/-- **`flushSync(v)` for a falsy `v` is `flushSync()`** (req batch.flushsync.falsy-callback): the same
  state and the same result, which is undefined unless the flush throws; `v` is not called. -/
theorem flushSync_falsy (v : J) (h : c.truthy v = false) (w : W V X R J) :
    flushArg c (some v) w = flushArg c none w ∧
    flushArg c none w = ({ (flushNow c { w with sync := true }).1 with sync := w.sync }, (flushNow c { w with sync := true }).2) ∧
    ((flushArg c (some v) w).2 = .ok c.undef ∨ (flushArg c (some v) w).2 = .error c.flushErr) := by
  have e : flushArg c (some v) w = flushArg c none w := by simp [flushArg, argTruthy, c.truthy_undef, h]
  have e2 : flushArg c none w = ({ (flushNow c { w with sync := true }).1 with sync := w.sync }, (flushNow c { w with sync := true }).2) := by
    simp [flushArg, argTruthy, c.truthy_undef]
  exact ⟨e, e2, by rw [e, e2]; exact flushNow_res c _⟩

/-- A truthy value that is not a function is called, and the call throws (step 3.c of sec-flush), after
  the first flush. -/
theorem flushSync_not_callable (v : J) (h : c.truthy v = true) (w : W V X R J)
    (h1 : (flushNow c { w with sync := true }).2 = .ok c.undef) : (flushArg c (some v) w).2 = .error c.typeErr := by
  simp [flushArg, argTruthy, h, flushCall, h1]

/-- **`flushSync(fn)`** (req batch.flushsync.callback, req batch.inv.flush-completeness): if it returns
  `r`, then the pending changes were flushed first (in `w1` nothing is pending, and every batch that
  existed is gone); `fn` was called in that state and returned `r`; then the changes that `fn` made were
  flushed. After the call nothing is pending, no batch that existed at the call or that `fn` made is
  current, and every effect that no exception had dropped when `fn` returned is up to date. -/
theorem flushSync_callback (hg : c.g.x.Acyclic) (hsv : c.g.server = false) (fn : HP V X J) {w : W V X R J} (h : Inv c w)
    {r : J} (hr : (flushCall c (exec c fn) w).2 = .ok r) :
    ∃ w1 w2 : W V X R J, flushNow c { w with sync := true } = (w1, .ok c.undef) ∧ Clean w1.m ∧ (∀ b, b ≤ w.m.bid → Gone b w1.m) ∧
      exec c fn w1 = (w2, .ok r) ∧
      (flushCall c (exec c fn) w).1 = { (flushNow c w2).1 with sync := w.sync } ∧
      Clean (flushCall c (exec c fn) w).1.m ∧ (∀ b, b ≤ w2.m.bid → Gone b (flushCall c (exec c fn) w).1.m) ∧
      ∀ e, (flushCall c (exec c fn) w).1.m.live e = true → e ∉ w2.m.held → UpToDate (flushCall c (exec c fn) w).1.m e := by
  have h0 : Inv c { w with sync := true } := inv_sync c h true (fun _ h => by cases h)
  obtain ⟨⟨i1, _, _⟩, b1, _⟩ := flushNow_ok c hg hsv h0
  have hr1 := flushNow_res c { w with sync := true }
  have hg1 : ∀ b, b ≤ w.m.bid → Gone b (flushNow c { w with sync := true }).1.m := fun b hb => flushNow_gone c hg hsv h0 hb
  unfold flushCall at hr ⊢
  generalize flushNow c { w with sync := true } = r1 at *
  obtain ⟨w1, x1⟩ := r1
  dsimp only at *
  rcases hr1 with hr1 | hr1
  · subst hr1
    dsimp only at *
    obtain ⟨i2, _, _⟩ := exec_ok c hg hsv fn w1 i1
    rcases he : exec c fn w1 with ⟨w2, x2⟩
    rw [he] at hr i2
    cases x2 with
    | error x => cases hr
    | ok v =>
      dsimp only at *
      have hr3 := flushNow_res c w2
      rcases hr3 with hr3 | hr3
      · rw [hr3] at hr; cases hr
        obtain ⟨a1, a2, a3, _⟩ := flushNow_applies c hg hsv i2 hr3
        exact ⟨w1, w2, rfl, clean_of c i1 b1, hg1, he, rfl, a1, a3, a2⟩
      · rw [hr3] at hr; cases hr
  · subst hr1; cases hr

/-- Conversely `flushSync(fn)` returns the result of `fn` whenever the two flushes and `fn` end
  normally (req batch.flushsync.callback). -/
theorem flushSync_returns (fn : HP V X J) (w w1 w2 : W V X R J) (r : J) (h1 : flushNow c { w with sync := true } = (w1, .ok c.undef))
    (h2 : exec c fn w1 = (w2, .ok r)) (h3 : (flushNow c w2).2 = .ok c.undef) : (flushCall c (exec c fn) w).2 = .ok r := by
  simp [flushCall, h1, h2, h3]

/-- **`flushSync(fn)` when `fn` throws** (req batch.flushsync.callback-throws): the exception propagates;
  the machine is in the state in which `fn` left it, so nothing that `fn` changed was flushed and what
  it scheduled still is; and, if `fn` left a batch and the call is not inside another `flushSync`, a
  microtask that flushes that batch is queued (`batch_flushed` says what it does). -/
theorem flushSync_callback_throws (hg : c.g.x.Acyclic) (hsv : c.g.server = false) (fn : HP V X J) {w w1 w2 : W V X R J} (h : Inv c w)
    {x : J} (h1 : flushNow c { w with sync := true } = (w1, .ok c.undef)) (h2 : exec c fn w1 = (w2, .error x)) :
    (flushCall c (exec c fn) w).2 = .error x ∧ (flushCall c (exec c fn) w).1.m = w2.m ∧
      (flushCall c (exec c fn) w).1.log = w2.log ∧
      (w2.m.bopen = true → w.sync = false → MT.batch w2.m.bid ∈ (flushCall c (exec c fn) w).1.q) := by
  have hk := flushCall_ok c hg hsv (exec_ok c hg hsv fn) h
  have e : flushCall c (exec c fn) w = (requeue { w2 with sync := w.sync }, .error x) := by simp [flushCall, h1, h2]
  have e2 : (requeue ({ w2 with sync := w.sync } : W V X R J)).m = w2.m := by unfold requeue; split <;> rfl
  have e3 : (requeue ({ w2 with sync := w.sync } : W V X R J)).log = w2.log := by unfold requeue; split <;> rfl
  have e4 : (requeue ({ w2 with sync := w.sync } : W V X R J)).sync = w.sync := by unfold requeue; split <;> rfl
  rw [e] at hk ⊢
  refine ⟨rfl, e2, e3, fun hb hs => ?_⟩
  have := hk.1.que (by show (requeue _).m.bopen = true; rw [e2]; exact hb) (by show (requeue _).sync = false; rw [e4]; exact hs)
  rwa [show (requeue ({ w2 with sync := w.sync } : W V X R J)).m = w2.m from e2] at this

/-! ### Tasks, microtasks and frames in any order -/

/-- `w'` is reached from `w` by tasks of the program, microtasks and frames, in any order and number. -/
inductive Runs : W V X R J → W V X R J → Prop
  | refl {w} : Runs w w
  | task {w w'} (h : HP V X J) : Runs w w' → Runs w (task c h w')
  | microtask {w w'} : Runs w w' → Runs w (microtask c w')
  | frame {w w'} (i : Nat) : Runs w w' → Runs w (frame c i w')

theorem Runs.reach {w w' : W V X R J} (hw : Reach c w) (h : Runs c w w') : Reach c w' := by
  induction h with
  | refl => exact hw
  | task h _ ih => exact .task h ih
  | microtask _ ih => exact .microtask ih
  | frame i _ ih => exact .frame i ih

theorem runs_inv (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w w' : W V X R J} (hw : Inv c w) (h : Runs c w w') :
    Inv c w' ∧ Fwd c w w' ∧ w'.sync = w.sync := by
  induction h with
  | refl => exact ⟨hw, .refl c hw, rfl⟩
  | task h _ ih => have := task_ok c hg hsv h ih.1; exact ⟨this.1, ih.2.1.trans c hw this.2.1.fwd, this.2.2.trans ih.2.2⟩
  | microtask _ ih => have := microtask_inv c hg hsv ih.1; exact ⟨this.1, ih.2.1.trans c hw this.2.1, this.2.2.trans ih.2.2⟩
  | frame i _ ih => have := frame_ok c ih.1 i; exact ⟨this.1, ih.2.1.trans c hw this.2.1, this.2.2.1.trans ih.2.2⟩

/-- **The queue is a queue** (req batch.microtask-order): as many microtasks as were queued before some
  position leave the rest of the queue, with only additions at its end. -/
theorem microtasks_queue (hg : c.g.x.Acyclic) (hsv : c.g.server = false) : ∀ (q1 : List (MT V X J)) {q2 : List (MT V X J)} {w : W V X R J},
    Inv c w → w.q = q1 ++ q2 → ∃ l, (microtasks c q1.length w).q = q2 ++ l := by
  intro q1
  induction q1 with
  | nil => intro q2 w _ hq; exact ⟨[], by simpa [microtasks] using hq⟩
  | cons t q1 ih =>
    intro q2 w hw hq
    obtain ⟨i1, _, _, ⟨l, e⟩, _⟩ := microtask_ok c hg hsv hw (t := t) (q := q1 ++ q2) hq
    obtain ⟨l2, e2⟩ := ih (q2 := q2 ++ l) (w := microtask c w) i1 (by rw [e, List.append_assoc])
    exact ⟨l ++ l2, by show (microtasks c q1.length (microtask c w)).q = _; rw [e2, List.append_assoc]⟩

theorem microtasks_add (a b : Nat) : ∀ w : W V X R J, microtasks c (a + b) w = microtasks c b (microtasks c a w) := by
  induction a with
  | zero => intro w; simp [microtasks]
  | succ a ih => intro w; rw [Nat.succ_add]; exact ih _

theorem microtasks_runs (n : Nat) : ∀ {w w' : W V X R J}, Runs c w w' → Runs c w (microtasks c n w') := by
  induction n with
  | zero => intro w w' h; exact h
  | succ n ih => intro w w' h; exact ih (.microtask h)

/-! ### The microtask of the batch -/

/-- **The first write of a batch queues its microtask** (req batch.microtask, req batch.microtask-order,
  req reactivity.inv.batching). A write that changes a source in a state with no batch and no flush in
  progress creates a batch and queues exactly one microtask, the flush of that batch, after those that
  were queued before; no effect runs, and nothing else can be observed; the write returns, and the
  program goes on in that state. -/
theorem write_queues (hsv : c.g.server = false) {w : W V X R J} (hb : w.m.bopen = false) (hy : w.sync = false) (i : Nat) (v : V)
    (hne : c.g.x.srcEquals i v (w.m.d.sval i) = false) :
    ∃ w1 : W V X R J, (∀ next, exec c (.set i v next) w = exec c next w1) ∧ w1.m.bopen = true ∧ w1.m.bid = w.m.bid + 1 ∧
      w1.q = w.q ++ [.batch w1.m.bid] ∧ w1.log = w.log ∧ w1.m.ev = w.m.ev ∧ w1.m.effs = w.m.effs ∧ w1.proms = w.proms := by
  have e1 : (wr c.g false w.m i v).bopen = true ∧ (wr c.g false w.m i v).bid = w.m.bid + 1 ∧ (wr c.g false w.m i v).ev = w.m.ev ∧
      (wr c.g false w.m i v).effs = w.m.effs := by
    unfold wr
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hsv]
    unfold markAll ensureBatch
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨l', hl⟩ := foldl_schedule_eq (affected ({ w.m with d := setS c.g.x i v w.m.d, bopen := true, bid := w.m.bid + 1, bws := w.m.bws ++ [(w.m.bid + 1, i, v)] } : MS V X R) (.src i))
      ({ w.m with d := setS c.g.x i v w.m.d, bopen := true, bid := w.m.bid + 1, bws := w.m.bws ++ [(w.m.bid + 1, i, v)] } : MS V X R)
    rw [hl.1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a1, a2, a3, a4⟩ := e1
  refine ⟨commit c true (wr c.g false w.m i v) w, fun _ => rfl, a1, a2, ?_, ?_, a3, a4, ?_⟩ <;>
    simp [commit, hb, a1, a2, a3, sameBatch, hy]

theorem report_m (r : W V X R J × Except J J) : (report r).m = r.1.m := by unfold report; split <;> rfl

/-- **No effect runs before the flush** (req batch.microtask, req reactivity.inv.batching): whatever the
  program, the microtasks and the frames do after some state with a current batch, as long as that batch
  is current, no effect that existed in that state has started a run. (An effect that is created runs
  when it is created.) The DOM is changed only by the runs of effects, so it is not updated either. -/
theorem no_run_before_flush (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w w' : W V X R J} (hw : Inv c w) (h : Runs c w w')
    (hb : w.m.bopen = true) (hs : Still w.m.bid w'.m) :
    ∃ l, w'.m.ev = w.m.ev ++ l ∧ ∀ e k, MEv.start e k ∈ l → w.m.next ≤ e := by
  obtain ⟨l, e, hl⟩ := (runs_inv c hg hsv hw h).2.1.ev
  exact ⟨l, e, (hl hb hs).2⟩

/-- **The batch that is current outside `flushSync` has its microtask in the queue**
  (req batch.microtask), in every reachable state. -/
theorem batch_queued (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Reach c w) (hb : w.m.bopen = true) :
    MT.batch w.m.bid ∈ w.q := by
  obtain ⟨hi, hy⟩ := reach_inv c hg hsv h
  exact hi.que hb hy

/-- **What the microtask of batch `b` does** (req batch.microtask, req batch.microtask-order,
  req batch.flushsync.callback-throws). It runs after the microtasks `q1` that were queued before it and
  before all that were queued after it (`q2`, and `l` while `q1` ran). If the batch is still current by
  then, the microtask is a flush (an exception that ends it is reported), after which nothing is
  pending; if it has been flushed, the microtask does nothing. After it the batch is gone. -/
theorem batch_flushed (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Inv c w) {b : Nat}
    {q1 q2 : List (MT V X J)} (hq : w.q = q1 ++ .batch b :: q2) :
    ∃ l l', (microtasks c q1.length w).q = .batch b :: (q2 ++ l) ∧
      (microtasks c (q1.length + 1) w).q = q2 ++ l' ∧ Gone b (microtasks c (q1.length + 1) w).m ∧
      (Still b (microtasks c q1.length w).m → Clean (microtasks c (q1.length + 1) w).m ∧
        microtasks c (q1.length + 1) w = report (flushNow c { microtasks c q1.length w with q := q2 ++ l })) ∧
      (Gone b (microtasks c q1.length w).m → microtasks c (q1.length + 1) w = { microtasks c q1.length w with q := q2 ++ l }) := by
  obtain ⟨l, e⟩ := microtasks_queue c hg hsv q1 h hq
  have hi := (microtasks_inv c hg hsv q1.length h).1
  rw [microtasks_add]
  generalize microtasks c q1.length w = w' at e hi ⊢
  have e1 : microtasks c 1 w' = microtask c w' := rfl
  rw [e1]
  obtain ⟨i1, _, _, ⟨l2, e2⟩, hb, _⟩ := microtask_ok c hg hsv hi (t := .batch b) (q := q2 ++ l) e
  have hrun : microtask c w' = runMT c (.batch b) { w' with q := q2 ++ l } := by unfold microtask; rw [e]; rfl
  refine ⟨l, l ++ l2, e, by rw [e2, List.append_assoc], hb b rfl, fun hs => ?_, fun hgn => ?_⟩
  · have e3 : microtask c w' = report (flushNow c { w' with q := q2 ++ l }) := by
      rw [hrun]; exact ite_eq_left (by simp [hs.1, hs.2])
    refine ⟨clean_of c i1 ?_, e3⟩
    rcases hb b rfl with h' | h'
    · -- the flush ended with no batch
      rw [e3, report_m]
      unfold flushNow
      split
      · exact (settle_flush c hsv c.fuel w'.m).1
      · rename_i hn; simpa using hn
    · exact h'.2
  · rw [hrun]
    exact ite_eq_right (fun hc => still_not_gone (by simpa [Still] using hc) hgn)

/-- **The microtask of the batch runs before every microtask that is queued after the write**
  (req batch.microtask-order). `w1` is the state after the write that created batch `b`
  (`write_queues`); `rest` is what the program does then, which queues the microtasks `l`. When the
  microtasks that were queued before the write and that of the batch have run, the batch has been
  flushed, and all of `l` still wait, in their order. -/
theorem flush_before_later (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w1 : W V X R J} (h : Inv c w1) {b : Nat}
    {q0 : List (MT V X J)} (hq : w1.q = q0 ++ [.batch b]) (rest : HP V X J) :
    ∃ l l', (exec c rest w1).1.q = q0 ++ .batch b :: l ∧
      (microtasks c (q0.length + 1) (exec c rest w1).1).q = l ++ l' ∧
      Gone b (microtasks c (q0.length + 1) (exec c rest w1).1).m := by
  obtain ⟨i, s, _⟩ := exec_ok c hg hsv rest w1 h
  obtain ⟨l, e⟩ := s.q
  have e' : (exec c rest w1).1.q = q0 ++ .batch b :: l := by rw [e, hq, List.append_assoc]; rfl
  obtain ⟨_, l', _, h2, h3, _⟩ := batch_flushed c hg hsv i e'
  exact ⟨l, l', e', h2, h3⟩

/-- **An `await` of an already resolved promise after the write resumes after the flush**
  (req batch.microtask-order). In a state `w2` in which the microtask of batch `b` is queued, the program
  awaits a promise that is settled with `r` (`then_ p f`), and ends or goes on with `next`: when the
  microtask of the batch has run, the batch has been flushed, and the rest `f r` has not run yet. -/
theorem await_resumes_after_flush (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w2 : W V X R J} (h : Inv c w2) {b : Nat}
    {q0 l : List (MT V X J)} (hq : w2.q = q0 ++ .batch b :: l) {p : Nat} {r : Except J J} (hp : w2.proms[p]? = some (PS.done r))
    (f : Except J J → HP V X J) (next : HP V X J) :
    ∃ l', (microtasks c (q0.length + 1) (exec c (.then_ p f next) w2).1).q = l ++ .job (f r) :: l' ∧
      Gone b (microtasks c (q0.length + 1) (exec c (.then_ p f next) w2).1).m := by
  have ht := thenW_ok c h p f
  have eq1 : (thenW p f w2).q = q0 ++ .batch b :: (l ++ [.job (f r)]) := by simp [thenW, hp, hq]
  obtain ⟨i, s, _⟩ := exec_ok c hg hsv next _ ht.1
  obtain ⟨l1, e⟩ := s.q
  have e' : (exec c next (thenW p f w2)).1.q = q0 ++ .batch b :: (l ++ .job (f r) :: l1) := by
    rw [e, eq1]; simp [List.append_assoc]
  obtain ⟨_, l', _, h2, h3, _⟩ := batch_flushed c hg hsv i e'
  exact ⟨l1 ++ l', by rw [show exec c (.then_ p f next) w2 = exec c next (thenW p f w2) from rfl, h2]; simp [List.append_assoc], h3⟩

/-! ### `tick()` -/

/-- Only `tick()` in async mode adds a promise to those that wait for a frame, and only a frame removes
  one. -/
def TimersGrow (w w' : W V X R J) : Prop := ∃ l, w'.timers = w.timers ++ l

theorem TimersGrow.of_eq {w w' : W V X R J} (h : w'.timers = w.timers) : TimersGrow w w' := ⟨[], by simp [h]⟩

theorem TimersGrow.trans {a b d : W V X R J} (h1 : TimersGrow a b) (h2 : TimersGrow b d) : TimersGrow a d := by
  obtain ⟨l1, e1⟩ := h1; obtain ⟨l2, e2⟩ := h2
  exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩

theorem settleP_timers (p : Nat) (r : Except J J) (w : W V X R J) : (settleP p r w).timers = w.timers := by
  unfold settleP; split <;> rfl

theorem commit_timers (ok : Bool) (m' : MS V X R) (w : W V X R J) : (commit c ok m' w).timers = w.timers := by
  unfold commit; dsimp only
  split
  · unfold closeSettled; split
    · rfl
    · split
      · rw [settleP_timers]
      · rfl
  · rfl

theorem flushNow_timers (w : W V X R J) : (flushNow c w).1.timers = w.timers := by
  unfold flushNow; split
  · exact commit_timers c _ _ _
  · rfl

theorem requeue_timers (w : W V X R J) : (requeue w).timers = w.timers := by unfold requeue; split <;> rfl

theorem flushCall_timers {call : W V X R J → W V X R J × Except J J} (hc : ∀ w, TimersGrow w (call w).1) (w : W V X R J) :
    TimersGrow w (flushCall c call w).1 := by
  unfold flushCall; dsimp only
  split
  · exact .of_eq (flushNow_timers c _)
  · split
    · obtain ⟨l, e⟩ := hc (flushNow c { w with sync := true }).1
      exact ⟨l, by rw [requeue_timers]; show (call _).1.timers = _; rw [e, flushNow_timers]⟩
    · obtain ⟨l, e⟩ := hc (flushNow c { w with sync := true }).1
      exact ⟨l, by show (flushNow c _).1.timers = _; rw [flushNow_timers, e, flushNow_timers]⟩

theorem exec_timers (h : HP V X J) : ∀ w : W V X R J, TimersGrow w (exec c h w).1 := by
  have mk : ∀ {w w1 : W V X R J} {h' : HP V X J}, w1.timers = w.timers → (∀ w, TimersGrow w (exec c h' w).1) →
      TimersGrow w (exec c h' w1).1 := fun he ih => (TimersGrow.of_eq he).trans (ih _)
  induction h with
  | ret v => intro w; exact .of_eq rfl
  | throw x => intro w; exact .of_eq rfl
  | log v next ih => intro w; rw [exec]; exact mk rfl ih
  | set i v next ih => intro w; rw [exec]; exact mk (commit_timers c _ _ _) ih
  | assign d v next ih => intro w; rw [exec]; exact mk (commit_timers c _ _ _) ih
  | get s k ih => intro w; rw [exec]; exact mk (commit_timers c _ _ _) (ih _)
  | mount t k ih => intro w; rw [exec]; exact mk (commit_timers c _ _ _) (ih _)
  | destroy e next ih => intro w; rw [exec]; exact mk (commit_timers c _ _ _) ih
  | flushSync a k ih =>
    intro w
    refine TimersGrow.trans ?_ (ih _ _)
    unfold flushArg; split
    · exact flushCall_timers c (fun w => .of_eq rfl) w
    · exact .of_eq (flushNow_timers c _)
  | flushSyncFn fn k ihf ih => intro w; exact (flushCall_timers c ihf w).trans (ih _ _)
  | micro job next _ ih => intro w; rw [exec]; exact mk rfl ih
  | resolved v k ih => intro w; rw [exec]; exact mk rfl (ih _)
  | tick k ih =>
    intro w
    refine TimersGrow.trans ?_ (ih _ _)
    unfold tickW; split
    · exact ⟨_, rfl⟩
    · exact .of_eq rfl
  | settled k ih =>
    intro w
    rw [exec]; refine mk ?_ (ih _)
    unfold settledW; dsimp only
    split
    · exact commit_timers c _ _ _
    · exact commit_timers c _ _ _
  | then_ p f next _ ih =>
    intro w; rw [exec]; refine mk ?_ ih
    unfold thenW; split <;> rfl

theorem task_timers (h : HP V X J) (w : W V X R J) : TimersGrow w (task c h w) := by
  have : (task c h w).timers = (exec c h w).1.timers := by unfold task report; split <;> rfl
  obtain ⟨l, e⟩ := exec_timers c h w
  exact ⟨l, by rw [this, e]⟩

theorem microtask_timers (w : W V X R J) : TimersGrow w (microtask c w) := by
  unfold microtask
  split
  · exact .of_eq rfl
  · rename_i t q _
    cases t with
    | job h => exact task_timers c h _
    | tickGo p => exact .of_eq (by show (settleP _ _ _).timers = _; rw [settleP_timers, flushNow_timers])
    | batch b =>
      refine .of_eq ?_
      show (if _ then _ else _ : W V X R J).timers = _
      split
      · unfold report; split <;> exact flushNow_timers c _
      · rfl

/-- **The promise of `tick()`** (req tick.applies-pending). `w` is the state in which `tick()` is called;
  the promise is `w.proms.length`. In every state after that, whatever the program does, either the
  promise is pending, and what will settle it still waits (the microtask of step 2 of sec-tick, or, in
  async mode, the frame or timeout of step 1), or it is settled, and every batch that existed at the
  call has been flushed: a change that was pending at the call is not pending any more. -/
theorem tick_after_flush (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w w' : W V X R J} (h : Inv c w) (hy : w.sync = false)
    (hr : Runs c (tickW c w) w') :
    ((MT.tickGo w.proms.length ∈ w'.q ∨ w.proms.length ∈ w'.timers) ∧ Pend w' w.proms.length) ∨
    ((∃ r, w'.proms[w.proms.length]? = some (PS.done r)) ∧ ∀ b, b ≤ w.m.bid → Gone b w'.m) := by
  obtain ⟨i0, s0, y0⟩ := tickW_ok c h
  have hm0 : (tickW c w).m = w.m := by unfold tickW newP; split <;> rfl
  induction hr with
  | refl =>
    refine .inl ⟨?_, ?_⟩
    · unfold tickW; split
      · exact .inr (by simp)
      · exact .inl (by simp)
    · refine i0.own _ (mem_owners.mpr ?_)
      unfold tickW; split
      · exact .inr (.inl (by simp))
      · exact .inl (by simp)
  | task h' hr ih =>
    rename_i w'
    obtain ⟨i1, f1, y1⟩ := runs_inv c hg hsv i0 hr
    obtain ⟨i2, s2, _⟩ := task_ok c hg hsv h' i1
    rcases ih with ⟨ho, _⟩ | ⟨⟨r, hd⟩, hG⟩
    · have ho' : MT.tickGo w.proms.length ∈ (task c h' w').q ∨ w.proms.length ∈ (task c h' w').timers := by
        obtain ⟨l1, e1⟩ := s2.q
        obtain ⟨l2, e2⟩ := task_timers c h' w'
        rw [e1, e2]
        rcases ho with ho | ho
        · exact .inl (List.mem_append_left _ ho)
        · exact .inr (List.mem_append_left _ ho)
      exact .inl ⟨ho', i2.own _ (mem_owners.mpr (ho'.imp_right .inl))⟩
    · exact .inr ⟨⟨r, s2.fwd.done _ _ hd⟩, fun b hb => s2.fwd.gone b (hG b hb)⟩
  | microtask hr ih =>
    rename_i w'
    obtain ⟨i1, f1, y1⟩ := runs_inv c hg hsv i0 hr
    cases hq : w'.q with
    | nil => rw [show microtask c w' = w' by unfold microtask; rw [hq]]; exact ih
    | cons t q =>
      obtain ⟨i2, f2, _, ⟨l, e⟩, _, ht⟩ := microtask_ok c hg hsv i1 hq
      rcases ih with ⟨ho, _⟩ | ⟨⟨r, hd⟩, hG⟩
      · have hbid : w.m.bid ≤ w'.m.bid := by have := f1.bid; rwa [hm0] at this
        rcases ho with ho | ho
        · rw [hq] at ho
          rcases List.mem_cons.mp ho with ho | ho
          · obtain ⟨_, _, hG, _, hd⟩ := ht _ ho.symm
            exact .inr ⟨⟨_, hd⟩, fun b hb => hG b (Nat.le_trans hb hbid)⟩
          · have ho' : MT.tickGo w.proms.length ∈ (microtask c w').q := by rw [e]; exact List.mem_append_left _ ho
            exact .inl ⟨.inl ho', i2.own _ (mem_owners.mpr (.inl ho'))⟩
        · have ho' : w.proms.length ∈ (microtask c w').timers := by
            obtain ⟨l2, e2⟩ := microtask_timers c w'; rw [e2]; exact List.mem_append_left _ ho
          exact .inl ⟨.inr ho', i2.own _ (mem_owners.mpr (.inr (.inl ho')))⟩
      · exact .inr ⟨⟨r, f2.done _ _ hd⟩, fun b hb => f2.gone b (hG b hb)⟩
  | frame i hr ih =>
    rename_i w'
    obtain ⟨i1, f1, y1⟩ := runs_inv c hg hsv i0 hr
    obtain ⟨i2, f2, _, hm2, hset⟩ := frame_ok c i1 i
    rcases ih with ⟨ho, _⟩ | ⟨⟨r, hd⟩, hG⟩
    · by_cases hf : w'.q = [] ∧ ∃ p, w'.timers[i]? = some p
      · obtain ⟨hq, p, hp⟩ := hf
        have hcl : w'.m.bopen = false := by
          cases hb : w'.m.bopen with
          | false => rfl
          | true => have := i1.que hb (by rw [y1, y0, hy]); rw [hq] at this; cases this
        have ho : w.proms.length ∈ w'.timers := by
          rcases ho with ho | ho
          · rw [hq] at ho; cases ho
          · exact ho
        by_cases hpe : p = w.proms.length
        · subst hpe
          refine .inr ⟨⟨_, hset _ hq hp⟩, fun b hb => ?_⟩
          rw [hm2]
          exact .inr ⟨Nat.le_trans hb (by have := f1.bid; rwa [hm0] at this), hcl⟩
        · have ht : (frame c i w').timers = w'.timers.eraseIdx i := by
            unfold frame; rw [hq, hp]; exact settleP_timers _ _ _
          have ho' : w.proms.length ∈ (frame c i w').timers := by
            rw [ht]
            have h1 := count_eraseIdx w.proms.length _ _ _ hp
            have h2 : 0 < List.count w.proms.length w'.timers := List.count_pos_iff.mpr ho
            have h3 : List.count w.proms.length [p] = 0 := by rw [List.count_eq_zero]; simp; exact fun h => hpe h.symm
            exact List.count_pos_iff.mp (by omega)
          exact .inl ⟨.inr ho', i2.own _ (mem_owners.mpr (.inr (.inl ho')))⟩
      · have : frame c i w' = w' := by
          unfold frame; split
          · rename_i p hq hp; exact absurd ⟨hq, p, hp⟩ hf
          · rfl
        rw [this]
        refine .inl ⟨ho, i1.own _ (mem_owners.mpr (ho.imp_right .inl))⟩
    · exact .inr ⟨⟨r, f2.done _ _ hd⟩, fun b hb => f2.gone b (hG b hb)⟩

/-- **The promise of `tick()` settles** (req tick.applies-pending, req batch.inv.flush-completeness), when
  async mode is off: its microtask runs after those that were queued before it (`q1`); at that moment
  the promise is settled, nothing is pending any more, and every batch that existed at the start of the
  microtask is gone. The promise resolves to undefined, unless the flush of that microtask ends with an
  exception, with which it is rejected. -/
theorem tick_settles (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Inv c w) {p : Nat} {q1 q2 : List (MT V X J)}
    (hq : w.q = q1 ++ .tickGo p :: q2) :
    Clean (microtasks c (q1.length + 1) w).m ∧ (∀ b, b ≤ w.m.bid → Gone b (microtasks c (q1.length + 1) w).m) ∧
    ∃ l, (microtasks c (q1.length + 1) w).proms[p]? = some (PS.done (flushNow c { microtasks c q1.length w with q := q2 ++ l }).2) ∧
      ((flushNow c { microtasks c q1.length w with q := q2 ++ l }).2 = .ok c.undef ∨
        (flushNow c { microtasks c q1.length w with q := q2 ++ l }).2 = .error c.flushErr) := by
  obtain ⟨l, e⟩ := microtasks_queue c hg hsv q1 h hq
  obtain ⟨hi, hf, _⟩ := microtasks_inv c hg hsv q1.length h
  rw [microtasks_add]
  generalize microtasks c q1.length w = w' at e hi hf ⊢
  obtain ⟨i1, _, _, _, _, ht⟩ := microtask_ok c hg hsv hi (t := .tickGo p) (q := q2 ++ l) e
  obtain ⟨h1, _, h3, _, h5⟩ := ht p rfl
  exact ⟨clean_of c i1 h1, fun b hb => h3 b (Nat.le_trans hb hf.bid), l, h5, flushNow_res c _⟩

/-- **`tick()` with nothing pending** (req tick.idle), async mode off: it returns a promise; if no batch
  is current when its microtask runs, the promise resolves to undefined, and the microtask changes no
  signal and no effect and runs nothing. In particular this holds if nothing is pending and nothing is
  queued at the call. -/
theorem tick_idle (hg : c.g.x.Acyclic) (hsv : c.g.server = false) (ha : c.async = false) {w : W V X R J} (h : Inv c w) :
    (∀ k, exec c (.tick k) w = exec c (k w.proms.length) (tickW c w)) ∧ (tickW c w).m = w.m ∧
    (∀ (w' : W V X R J) (q : List (MT V X J)), Inv c w' → w'.q = .tickGo w.proms.length :: q → w'.m.bopen = false →
      (microtask c w').proms[w.proms.length]? = some (PS.done (.ok c.undef)) ∧ (microtask c w').m = w'.m) ∧
    (w.m.bopen = false → w.q = [] →
      (microtask c (tickW c w)).proms[w.proms.length]? = some (PS.done (.ok c.undef)) ∧ (microtask c (tickW c w)).m = w.m) := by
  have hm : (tickW c w).m = w.m := by unfold tickW newP; split <;> rfl
  have key : ∀ (w' : W V X R J) (q : List (MT V X J)), Inv c w' → w'.q = .tickGo w.proms.length :: q → w'.m.bopen = false →
      (microtask c w').proms[w.proms.length]? = some (PS.done (.ok c.undef)) ∧ (microtask c w').m = w'.m := by
    intro w' q hi hq hb
    obtain ⟨_, _, _, _, _, ht⟩ := microtask_ok c hg hsv hi hq
    obtain ⟨_, _, _, h4, h5⟩ := ht _ rfl
    have e : flushNow c ({ w' with q := q } : W V X R J) = ({ w' with q := q }, .ok c.undef) := by
      simp [flushNow, hb]
    rw [e] at h4 h5
    exact ⟨h5, h4⟩
  refine ⟨fun _ => rfl, hm, key, fun hb hq => ?_⟩
  obtain ⟨i, _, _⟩ := tickW_ok c h
  have := key (tickW c w) [] i (by simp [tickW, ha, hq, newP]) (by rw [hm]; exact hb)
  rwa [hm] at this

/-- The same in async mode (req tick.idle, req tick.applies-pending, step 1 of sec-tick): the promise
  resolves to undefined when its frame or timeout runs. -/
theorem tick_idle_async {w : W V X R J} (h : Inv c w) {i p : Nat} (hq : w.q = []) (hp : w.timers[i]? = some p) :
    (frame c i w).proms[p]? = some (PS.done (.ok c.undef)) ∧ (frame c i w).m = w.m := by
  obtain ⟨_, _, _, h1, h2⟩ := frame_ok c h i
  exact ⟨h2 p hq hp, h1⟩

/-! ### `settled()` -/

/-- **The promise of `settled()`** (req batch.settled, req batch.settled-idle). `settled()` returns the
  promise of the batch `b` that is current after the call (a new one if there was none). In every state
  after that, whatever the program does, either the batch is current, and the promise is pending; or the
  batch is gone, and the promise is resolved with undefined, unless an exception ended the processing of
  the batch (`lost`: step 10 of sec-processbatch was not reached). -/
theorem settled_after_flush (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w w' : W V X R J} (h : Inv c w)
    (hr : Runs c (settledW c w).1 w') :
    Still (settledW c w).1.m.bid (settledW c w).1.m ∧
    ((Still (settledW c w).1.m.bid w'.m ∧ Pend w' (settledW c w).2) ∨
     (Gone (settledW c w).1.m.bid w'.m ∧
        (w'.proms[(settledW c w).2]? = some (PS.done (.ok c.undef)) ∨ Ev.lost (settledW c w).2 ∈ w'.log))) := by
  obtain ⟨⟨i, _, _⟩, hs, hm⟩ := settledW_ok c h
  obtain ⟨i', f, _⟩ := runs_inv c hg hsv i hr
  refine ⟨⟨by rw [hm]; exact ensureBatch_open _, rfl⟩, ?_⟩
  rcases f.fate _ hs with ⟨h1, h2⟩ | h'
  · exact .inl ⟨h2, i'.own _ (mem_owners.mpr (.inr (.inr h1)))⟩
  · exact .inr h'

/-- **The processing of a batch runs its effects** (req batch.settled, req batch.flushsync.applies): when
  the first round of a flush ends without an exception, every effect that the batch had scheduled has had
  its turn in it. -/
theorem sched_visited (hg : c.g.x.Acyclic) {w : W V X R J} (h : Inv c w) (hf : firstRound c w.m = true) :
    ∀ e ∈ w.m.sched, ∃ n, HadTurn c.g e (roundStart c.g w.m) (go c.g n .round (roundStart c.g w.m)) := by
  intro e he
  unfold firstRound at hf
  split at hf
  · cases hf
  · rename_i n hn
    split at hf
    · rename_i h0; rw [h0] at he; cases he
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hf
      refine ⟨n, ?_⟩
      have hs1 : Good c.g (roundStart c.g w.m) :=
        (flushStep_ok c.g h.top.1 (by omega) (gi_all c.g h.top.1 (E := List.range w.m.next) (fun e he => List.mem_range.mpr he))).1.good
      exact round_visits c.g hg n (roundStart c.g w.m) _ _ hs1 rfl hf.2 e (List.mem_append_left _ he)

/-- **It resolves when the flush has processed the batch and run its effects** (req batch.settled,
  sec-processbatch). Let `p` be the promise of the current batch, and let the processing of the batch by
  a flush end without an exception (`firstRound`; a flush that returns normally is such a flush,
  `firstRound_of_ok`). Then `p` is resolved with undefined after the flush, and every effect that the
  batch had scheduled has had its turn in the round that processed the batch: it ran, or IsDirty found
  it clean, or it had been destroyed. -/
theorem settled_resolves (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Inv c w) {p : Nat}
    (hp : w.settled = some p) (hf : firstRound c w.m = true) :
    (flushNow c w).1.proms[p]? = some (PS.done (.ok c.undef)) ∧
    ∀ e ∈ w.m.sched, ∃ n, HadTurn c.g e (roundStart c.g w.m) (go c.g n .round (roundStart c.g w.m)) := by
  constructor
  · unfold flushNow
    rw [ite_eq_left (h.set p hp)]
    exact (commit_ok c h (mop_flush c hg hsv h.top) _).2.2.2 p hp
      (.inr ⟨((mop_flush c hg hsv h.top).bid), (settle_flush c hsv c.fuel w.m).1⟩) hf
  · exact sched_visited c hg h hf

/-- The promise of a batch settles, or is given up, by the microtask of the batch at the latest
  (req batch.settled, req batch.settled-idle). -/
theorem settled_by_microtask (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Inv c w) {p : Nat}
    (hp : w.settled = some p) {q1 q2 : List (MT V X J)} (hq : w.q = q1 ++ .batch w.m.bid :: q2) :
    (microtasks c (q1.length + 1) w).proms[p]? = some (PS.done (.ok c.undef)) ∨ Ev.lost p ∈ (microtasks c (q1.length + 1) w).log := by
  obtain ⟨_, _, _, _, hG, _⟩ := batch_flushed c hg hsv h hq
  rcases (microtasks_inv c hg hsv (q1.length + 1) h).2.1.fate p hp with ⟨_, h2⟩ | h'
  · exact absurd hG (still_not_gone h2)
  · exact h'.2

end SvelteReactivity.Pkg07Reactivity01
