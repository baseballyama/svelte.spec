/-
  Annex D.1, package 05-derived-effects-07: the requirements effect.not-callable, effect.teardown.non-function,
  effect.teardown.this, effect.deps.sync, effect.tracking, effect.timing.microtask, effect.pending and
  effect.pending.outside, for every program, every history of host operations and every amount of host resources.
  In `l1 ++ .enter f c :: l2 ++ ev :: l3` with `Closed l2`, `ev` happens directly in the execution that `.enter f c`
  starts (`Pkg05DerivedEffects07Log.lean`).
-/
import SvelteReactivity.Pkg05DerivedEffects07Go
import SvelteReactivity.Pkg05DerivedEffects07Live
import SvelteReactivity.Pkg05DerivedEffects07Log

namespace SvelteReactivity.Pkg05DerivedEffects07

/-- What `Good` says holds for each event of the log of a reachable state. -/
theorem good_at {n : Nat} {st : St} (h : Reach n st) {l1 l2 : List Ev} {ev : Ev} (e : st.log = l1 ++ ev :: l2) :
    Good (view l1) ev := (reach_inv h).1.good l1 ev l2 e

/-! ### effect.tracking -/

/-- Whether execution `f` is the function of a reaction. `kind` gives the kinds of the effects. The functions of
  `$effect` and `$effect.pre`, template expressions and deriveds are; the function of `$effect.root` and the instance
  script (kind `branch`), teardown functions, the function passed to `untrack` and callbacks are not. -/
def Fr.isReaction (kind : Nat → EKind) : Fr → Bool
  | .effect e _ => (kind e).reactive
  | .derived _ _ => true
  | _ => false

theorem frame_tracking (v : View) (f : Fr) : ((v.frame f).ar.isSome && !(v.frame f).ut) = f.isReaction v.kind := by
  cases f with
  | effect e r => simp only [View.frame, Fr.isReaction]; cases (v.kind e).reactive <;> rfl
  | untrack => simp [View.frame, Fr.isReaction]
  | _ => rfl

/-- effect.tracking: `$effect.tracking()` evaluated directly in execution `f` returns `true` if and only if `f` is the
  function of a reaction, whatever is executing around `f` (so also for a derived read by an event handler). -/
theorem tracking_position {n : Nat} {st : St} (h : Reach n st) {l1 l2 l3 : List Ev} {f : Fr} {c : Call} {b : Bool}
    (hl : st.log = l1 ++ .enter f c :: l2 ++ .tracked b :: l3) (hc : Closed l2) :
    b = f.isReaction (view l1).kind := by
  have g : b = (view (l1 ++ .enter f c :: l2)).tracking := good_at h hl
  obtain ⟨ds, h1⟩ := closed_cur (l1 := l1) f c hc
  rw [g, ← frame_tracking]
  simp only [View.tracking, h1]

/-- Every call of `$effect.tracking()` is in some execution: `tracking_position` covers all of them. -/
theorem tracking_somewhere {n : Nat} {st : St} (h : Reach n st) {l1 l2 : List Ev} {b : Bool}
    (hl : st.log = l1 ++ .tracked b :: l2) :
    (∃ k f c l, l1 = k ++ .enter f c :: l ∧ Closed l ∧ b = f.isReaction (view k).kind) ∨
    (b = false ∧ (view l1).stack = []) := by
  have g : b = (view l1).tracking := good_at h hl
  cases hs : (view l1).stack with
  | nil => exact .inr ⟨by rw [g]; simp [View.tracking, View.cur, hs], rfl⟩
  | cons f fs =>
    obtain ⟨k, c, l, h1, h2, -⟩ := open_top hs
    exact .inl ⟨k, f.fr, c, l, h1, h2, tracking_position h (by rw [hl, h1]) h2⟩

/-- effect.tracking, effect.deps.sync: in an async function, the function returns a promise at `await`; the code after
  it is a microtask, -/
theorem await_later (n : Nat) (c : Ctx) (k : Prog) (st : St) :
    go (n + 1) (.exec c (.await k)) st =
      ({ st with np := st.np + 1, jobs := st.jobs ++ [.call (.fn fun _ => k)] }, .ok (.val (.prim (.promise st.np)))) := rfl

/-- which the host calls: its code runs in an execution of its own (`Fr.callback`), with no current effect and no
  active reaction. So do the reactions of promises, timers and event handlers. -/
theorem later_callback (n : Nat) (st : St) :
    (∀ f js, st.jobs = .call f :: js → step n .job st = hostCall n (bodyOf f .plain) { st with jobs := js }) ∧
    (∀ i f, st.cbs[i]? = some f → step n (.fire i) st = hostCall n (bodyOf f .plain) st) := by
  refine ⟨fun f js h => ?_, fun i f h => ?_⟩
  · simp only [step, h]
  · simp only [step, h]

/-! ### effect.deps.sync -/

/-- Run `r` of effect `e`, which starts after `l1` with call `c` and whose events are `l2`, reads `s` synchronously:
  directly in its execution, that is, in the effect function or in a function that it calls, and not in an execution
  inside it (`untrack`, the function of another effect or of a derived, a teardown function); `s` was not created by the
  run itself (derived.deps.created-in-reaction). `k`: the number of changes of `s` before the read (0 for a derived). -/
def Reads (l1 : List Ev) (e r : Nat) (c : Call) (l2 : List Ev) (s : Sig) (k : Nat) : Prop :=
  ∃ a b, l2 = a ++ .read s :: b ∧ Closed a ∧ (view (l1 ++ .enter (.effect e r) c :: a)).maker s ≠ some r ∧
    (s, k) = (view (l1 ++ .enter (.effect e r) c :: a)).rd s

theorem direct_iff (l1 l2 : List Ev) (e r : Nat) (c : Call) (s : Sig) (k : Nat) :
    Direct (view (l1 ++ [.enter (.effect e r) c])) l2 (s, k) ↔
      ((view l1).kind e).reactive = true ∧ Reads l1 e r c l2 s k := by
  have hv : ∀ a, (view (l1 ++ [.enter (.effect e r) c])).after a = view (l1 ++ .enter (.effect e r) c :: a) := by
    intro a; rw [← view_append]; simp
  have hcur : ∀ a, Closed a → (view (l1 ++ .enter (.effect e r) c :: a)).cur.ar =
      (if ((view l1).kind e).reactive then some r else none) ∧
      (view (l1 ++ .enter (.effect e r) c :: a)).tracking = ((view l1).kind e).reactive := by
    intro a ha
    obtain ⟨ds, h1⟩ := closed_cur (l1 := l1) (.effect e r) c ha
    refine ⟨by rw [h1]; rfl, ?_⟩
    have := frame_tracking (view l1) (.effect e r)
    simp only [View.tracking, h1]; exact this
  constructor
  · rintro ⟨a, s', b, h1, h2, h3, h4, h5⟩
    rw [hv] at h3 h4 h5
    have hs : s' = s := (congrArg Prod.fst h5).symm
    subst hs
    rw [(hcur a h2).2] at h3
    rw [(hcur a h2).1, ite_eq_left h3] at h4
    exact ⟨h3, a, b, h1, h2, h4, h5⟩
  · rintro ⟨h0, a, b, h1, h2, h3, h4⟩
    refine ⟨a, s, b, h1, h2, ?_, ?_, ?_⟩
    · rw [hv, (hcur a h2).2]; exact h0
    · rw [hv, (hcur a h2).1, ite_eq_left h0]; exact h3
    · rw [hv]; exact h4

/-- effect.deps.sync: in every reachable state, the dependencies of an effect that is not destroyed are exactly what its
  most recent run that has ended read synchronously (`Reads`), each with its version at that time. Before its first run
  ends it has none. Code after an `await`, callbacks and teardown functions are executions of their own
  (`later_callback`, `Fr.teardown`), so what they read is a dependency of no effect. -/
theorem deps_sync {n : Nat} {st : St} (h : Reach n st) {e : Nat} (hd : (st.effs e).dead = false) :
    ((st.effs e).deps = [] ∧ NoRun st.log e) ∨
    ∃ l1 r c l2 x l3, st.log = l1 ++ .enter (.effect e r) c :: l2 ++ .leave x :: l3 ∧ Closed l2 ∧
      NoEnd e (l1 ++ .enter (.effect e r) c :: l2 ++ [.leave x]) l3 ∧
      ∀ s k, (s, k) ∈ (st.effs e).deps.map Dp.rd ↔ ((view l1).kind e).reactive = true ∧ Reads l1 e r c l2 s k := by
  have hl := (reach_inv h).1.last e hd
  rcases last_run st.log e with ⟨h1, -, h2⟩ | ⟨x, ⟨l1, r, c, l2, l3, h1, h2, h3, h4⟩, -⟩
  · refine .inl ⟨?_, h2⟩
    have : (st.effs e).deps.map Dp.rd = [] := by rw [← hl]; exact h1
    simpa using this
  · refine .inr ⟨l1, r, c, l2, x, l3, h1, h2, h3, fun s k => ?_⟩
    rw [← hl, ← direct_iff]; exact h4 _

/-- While an execution inside a run is in progress (`untrack`, a teardown function, a flush, another effect or derived),
  a read is not one of the run around it: what precedes a read in `Reads` is closed, and this is not. -/
theorem inner_not_read {a b : List Ev} {f : Fr} {c : Call} (hb : Closed b) (ha : Closed a) :
    ¬ Closed (a ++ .enter f c :: b) := by
  intro h
  have h1 := closed_depth h 0
  rw [depth_append, closed_depth ha, Option.bind_some] at h1
  have h2 : depth b 1 = some 0 := h1
  rw [closed_depth hb] at h2; cases h2

/-! ### effect.teardown.this and effect.teardown.non-function -/

/-- effect.teardown.this: every call of a teardown function has `this` = `null` and no arguments, whatever causes it. -/
theorem teardown_this {n : Nat} {st : St} (h : Reach n st) {l1 l2 : List Ev} {e : Nat} {a : Option Nat} {c : Call}
    (hl : st.log = l1 ++ .enter (.teardown e a) c :: l2) : c.this = .null ∧ c.args = [] := by
  obtain ⟨h1, -⟩ := good_at h hl; rw [h1]; exact ⟨rfl, rfl⟩

/-- The function receives that call: RunTeardown executes the code that `f` has for it, and nothing else. -/
theorem teardown_receives (n : Nat) (c : Ctx) (e : Nat) (st : St) (f : Call → Prog) (h : (st.effs e).td = some f) :
    go (n + 1) (.tear c e) st = ((go n (.exec (ctxT c) (f ⟨.null, []⟩)) (beginT e c.ae st)).1.emit
      (.leave (endOf (go n (.exec (ctxT c) (f ⟨.null, []⟩)) (beginT e c.ae st)).2)),
      toOut (asUnit (go n (.exec (ctxT c) (f ⟨.null, []⟩)) (beginT e c.ae st)).2)) := by
  show body (go n) _ _ = _
  simp only [body, h]; rfl

/-- effect.teardown.non-function: a teardown function of `e` is called only if the most recent run of `e` that has ended
  returned a value that is callable. -/
theorem teardown_returned {n : Nat} {st : St} (h : Reach n st) {l1 l2 : List Ev} {e : Nat} {a : Option Nat} {c : Call}
    (hl : st.log = l1 ++ .enter (.teardown e a) c :: l2) :
    LastRun l1 e (.value true) (· ∈ (view l1).last e) := by
  obtain ⟨-, h1⟩ := good_at h hl
  rcases last_run l1 e with ⟨-, h2, -⟩ | ⟨x, h2, h3⟩
  · rw [h2] at h1; cases h1
  · rw [← h3 h1]; exact h2

/-- effect.teardown.non-function: when the effect function returns a value `p` that is not callable, the run ends
  normally and the effect has no teardown function: nothing depends on `p`. -/
theorem non_function_ignored (n : Nat) (c : Ctx) (e : Nat) (st : St) {p : Prim} {st1 : St}
    (h : go n (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (beginE e st) =
      (st1, .ok (.val (.prim p)))) :
    ∃ st2, go (n + 1) (.runF c e) st = (st2, .ok .unit) ∧ (st2.effs e).td = none ∧
      st2 = endE e st.acc (st.effs e).running (.ok (.val (.prim .undef))) st1 := by
  have h1 : endE e st.acc (st.effs e).running (.ok (.val (.prim p))) st1 =
      endE e st.acc (st.effs e).running (.ok (.val (.prim .undef))) st1 := rfl
  have h2 : ((endE e st.acc (st.effs e).running (.ok (.val (.prim .undef))) st1).effs e).td = none := by
    simp [endE, St.emit, St.setE, upd, tdOf]
  refine ⟨_, ?_, h2, rfl⟩
  show body (go n) _ _ = _
  simp only [body, h, h1]
  split
  · cases n with
    | zero => cases h
    | succ m => show body (go m) _ _ = _; simp only [body, h2]
  · rfl

/-! ### effect.not-callable -/

/-- effect.not-callable: a `$effect` call that may create an effect does not look at its argument: whatever `fn` is, the
  program goes on normally, with a new effect that waits for a flush. -/
theorem create_any (n : Nat) (c : Ctx) (fn : Val) (k : Except Err Nat → Prog) (st : St)
    (h1 : validate c .user = none) (h2 : c.der = false) :
    go (n + 2) (.exec c (.mkEff .user fn k)) st = go (n + 1) (.exec c (k (.ok st.ne))) (newEff c .user fn st) ∧
    (newEff c .user fn st).log = st.log ++ [.madeE st.ne .user] := by
  have h : go (n + 1) (.mk c .user fn) st = (newEff c .user fn st, .ok (.num st.ne)) := by
    show body (go n) _ _ = _
    simp only [body, h1, h2, ite_true]; rfl
  refine ⟨?_, ?_⟩
  · show body (go (n + 1)) _ _ = _
    simp only [body, h]; rfl
  · show (bump (addKid c.ae st.ne (addEff c .user fn st))).log = _
    unfold addKid; split <;> rfl

/-- A run whose function throws `x` ends with `x`. -/
theorem run_throws (n : Nat) (c : Ctx) (e : Nat) (st : St) {x : Err} {st1 : St}
    (h : go n (.exec (ctxE c e (st.effs e).kind st.nr) (bodyOf (st.effs e).fn .plain)) (beginE e st) = (st1, .error x)) :
    go (n + 1) (.runF c e) st = (endE e st.acc (st.effs e).running (.error x) st1, .error x) := by
  show body (go n) _ _ = _
  simp only [body, h]

/-- effect.not-callable: when the effect runs, the call throws a `TypeError`, and the run ends as that of a function
  that throws it (`run_throws`). -/
theorem not_callable_run (n : Nat) (c : Ctx) (e : Nat) (st : St) {p : Prim} (h : (st.effs e).fn = .prim p) :
    go (n + 2) (.runF c e) st = (endE e st.acc (st.effs e).running (.error .typeError) (beginE e st), .error .typeError) :=
  run_throws (n + 1) c e st (by rw [h]; rfl)

/-- An exception of a run ends the phase of the flush, -/
theorem visit_throws (n : Nat) (u : Bool) (e : Nat) (es : List Nat) (st : St) {st1 : St} {x : Err}
    (h1 : (st.effs e).dead = false) (h2 : decide ((st.effs e).kind = .user) = u) (h4 : (st.effs e).running = false)
    (h3 : (st.effs e).pending = true)
    (h : go n (.runE .top e) st = (st1, .error x)) : go (n + 1) (.visit u (e :: es)) st = (st1, .error x) := by
  show body (go n) _ _ = _
  simp only [body, h1, h2, h3, h4, h, andThen]; simp

/-- the flush, -/
theorem loop_throws (n : Nat) (st : St) {st1 st2 : St} {o : Out} {x : Err}
    (h1 : go n (.visit false (order st)) st = (st1, .ok o))
    (h2 : go n (.visit true (order st1)) st1 = (st2, .error x)) : go (n + 1) .loop st = (st2, .error x) := by
  show body (go n) _ _ = _
  simp only [body, h1, h2, andThen]

/-- and is thrown by `flushSync()`, where the program can catch it. -/
theorem flushSync_throws (n : Nat) (c : Ctx) (k : Except Err Unit → Prog) (st : St) {st1 : St} {x : Err}
    (h : go n .loop ({ st with armed := false }.emit (.enter (.flush true) .plain)) = (st1, .error x)) :
    ∃ st2, go (n + 2) (.exec c (.flushSync k)) st = go (n + 1) (.exec c (k (.error x))) st2 := by
  have h' : go (n + 1) (.flush true) st =
      (({ st1 with armed := false }.emit (.leave (.threw x))).setBad, .error x) := by
    show body (go n) _ _ = _
    simp only [body, h]; rfl
  exact ⟨({ st1 with armed := false }.emit (.leave (.threw x))).setBad, by
    show body (go (n + 1)) _ _ = _
    simp only [body, h']; rfl⟩

/-! ### effect.timing.microtask -/

/-- effect.timing.microtask: the function of an effect that has been called before, and that of a `$effect` in any case,
  is called directly by a flush, never by the code that writes or by anything else. That flush was started either by
  `flushSync()` (`sync`), or by the host in a microtask, when nothing was executing. -/
theorem run_in_flush {n : Nat} {st : St} (h : Reach n st) {l1 l2 : List Ev} {e r : Nat} {c : Call}
    (hl : st.log = l1 ++ .enter (.effect e r) c :: l2) (hr : (view l1).ran e = true ∨ (view l1).kind e = .user) :
    ∃ a sync c' b, l1 = a ++ .enter (.flush sync) c' :: b ∧ Closed b ∧ (sync = false → (view a).stack = []) := by
  obtain ⟨-, h1⟩ := good_at h hl
  obtain ⟨sync, h2⟩ := h1 hr
  cases hs : (view l1).stack with
  | nil => rw [hs] at h2; cases h2
  | cons f fs =>
    rw [hs] at h2
    have hf : f.fr = .flush sync := by simpa using h2
    obtain ⟨a, c', b, h3, h4, -⟩ := open_top hs
    rw [hf] at h3
    refine ⟨a, sync, c', b, h3, h4, fun hh => ?_⟩
    subst hh
    exact good_at h (l1 := a) (ev := .enter (.flush false) c') (l2 := b ++ .enter (.effect e r) c :: l2) (by rw [hl, h3]; simp)

/-- `ran e` in terms of the log: the function of `e` was called after `e` was created. -/
theorem ran_of_call {a b : List Ev} {e r : Nat} {c : Call} (h : ∀ k, .madeE e k ∉ b) :
    (view (a ++ .enter (.effect e r) c :: b)).ran e = true := by
  have key : ∀ (b : List Ev) (v : View), (∀ k, .madeE e k ∉ b) → v.ran e = true → (v.after b).ran e = true := by
    intro b
    induction b with
    | nil => exact fun _ _ h => h
    | cons ev b ih =>
      intro v h1 h2
      refine ih (vstep v ev) (fun k hk => h1 k (.tail _ hk)) ?_
      cases ev with
      | enter f c =>
        cases f with
        | effect e' r' =>
          show upd v.ran e' true e = true
          simp only [upd]; split
          · rfl
          · exact h2
        | _ => exact h2
      | leave x =>
        simp only [vstep]; split
        · exact h2
        · split <;> exact h2
      | made s => cases s <;> exact h2
      | madeE e' k =>
        have : e ≠ e' := fun hh => h1 k (by rw [hh]; exact .head _)
        simp only [vstep, upd, this, ite_false]; exact h2
      | work w => simp only [vstep]; split <;> exact h2
      | _ => exact h2
  rw [view_append]
  exact key b (vstep (view a) (.enter (.effect e r) c)) h (upd_same _ _ _)

/-- A write calls no function of an effect: it changes the source, and puts a flush into the queue of microtasks unless
  there is one for the current batch. The code that follows the write runs next. -/
theorem write_runs_nothing (n : Nat) (c : Ctx) (i : Nat) (v : Prim) (k : Except Err Unit → Prog) (st : St)
    (h1 : i < st.ns) (h2 : mayWrite c i st = true) (h3 : v ≠ st.sval i) :
    go (n + 1) (.exec c (.write i v k)) st = go n (.exec c (k (.ok ()))) (setSrc i v st) ∧
    (setSrc i v st).log = st.log ++ [.wrote (.src i)] ∧
    (setSrc i v st).jobs = if st.armed then st.jobs else st.jobs ++ [.flush] := by
  refine ⟨?_, rfl, rfl⟩
  show body (go n) _ _ = _
  simp only [body, h1, h2, h3, ite_true, ite_false]

theorem settled_same {st st' : St} (h : Settled st) (h1 : st'.ver = st.ver) (h2 : st'.ders = st.ders)
    (h3 : st'.evals = st.evals) (h4 : st'.nd = st.nd) (h5 : st'.effs = st.effs) (h6 : st'.ne = st.ne) : Settled st' :=
  fun e he => (h e (h6 ▸ he)).of_work (by rw [h5]) (fun _ hp =>
    fresh_mono (fun _ _ => by rw [h1]) (fun _ _ _ => by rw [h2]) (fun _ h => by rw [h3] at h; exact h)
      (Nat.le_of_eq h4.symm) hp)

/-- In every reachable state, unless a flush threw: a flush is in the queue of microtasks, or no effect has anything to
  do. -/
theorem reach_live {n : Nat} {st : St} (h : Reach n st) : Live st := by
  refine reach_ind (P := Live) live_init (fun o st h => ?_) h
  cases o with
  | run p => exact h.step (hostCall_l n p st)
  | fire i =>
    simp only [step]; split
    · exact h.step (hostCall_l n _ st)
    · exact h
  | settle w => exact h.step (l_endWork w st)
  | job =>
    simp only [step]
    split
    · exact h
    · next js hj =>
      -- the flush itself: it leaves nothing to do
      have a := go_live n (.flush false) { st with jobs := js, armed := false }
      exact ⟨a.1.arm (fun hh => (nomatch (show false = true from hh))), a.1.evals.trans h.evals,
        fun e => a.1.run e (h.run e), fun hb => .inr (settled_same (a.2.2.1 hb) rfl rfl rfl rfl rfl rfl)⟩
    · next f js hj =>
      have h' : Live { st with jobs := js } := by
        have hj' : Job.flush ∈ st.jobs → Job.flush ∈ js := fun hh => by
          rw [hj] at hh
          cases hh with
          | tail _ hh => exact hh
        refine ⟨fun hh => hj' (h.arm hh), h.evals, h.run, fun hb => ?_⟩
        rcases h.live hb with h1 | h1
        · exact .inl (hj' h1)
        · exact .inr (settled_same h1 rfl rfl rfl rfl rfl rfl)
      exact h'.step (hostCall_l n _ _)

/-- effect.timing.microtask: after every operation of the host, if there is an effect that has something to do (it has not
  started its first run, or a dependency changed since it was read), a flush is in the queue of microtasks. `st.bad`: a
  flush threw an exception, a derived read itself, or the host was out of resources (or a program read a variable that
  does not exist). -/
theorem change_schedules {n : Nat} {st : St} (h : Reach n st) (hb : st.bad = false) {e : Nat} (he : e < st.ne)
    (ho : ¬ EffOk st e) : Job.flush ∈ st.jobs := by
  rcases (reach_live h).live hb with h1 | h1
  · exact h1
  · exact absurd (h1 e he) ho

/-- The same for a direct read of a source, in terms of the log: if `s` changed after the last run of the effect read it,
  a flush is in the queue. -/
theorem write_schedules {n : Nat} {st : St} (h : Reach n st) (hb : st.bad = false) {e : Nat} (he : e < st.ne)
    (hd : (st.effs e).dead = false) {i k : Nat} (hs : (.src i, k) ∈ (view st.log).last e)
    (hw : k ≠ (view st.log).writes (.src i)) : Job.flush ∈ st.jobs := by
  refine change_schedules h hb he (fun ho => hw ?_)
  have hl := (reach_inv h).1.last e hd
  have hs : (.src i, k) ∈ (st.effs e).deps.map Dp.rd := by rw [← hl]; exact hs
  obtain ⟨p, hp, hq⟩ := List.mem_map.mp hs
  have hr : st.view.rd (.src i) = Dp.rd ⟨.src i, st.ver (.src i)⟩ := (reach_inv h).1.rd (.src i)
  rcases ho with ho | ho | ho
  · rw [ho] at hd; cases hd
  · rw [(reach_live h).run e] at ho; cases ho
  · have hv := (ho.2 p hp).ver
    cases p with
    | mk s v =>
      simp only [Dp.rd, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      have hr' : st.view.writes (.src i) = st.ver (.src i) := congrArg Prod.snd hr
      show v = st.view.writes (.src i)
      rw [hr']; exact hv.symm

/-- effect.timing.microtask: when the host has performed the queued microtasks, every effect that is not destroyed has run
  after the last change of what it depends on: it has started its first run, and its dependencies, and those of the
  deriveds among them, are what they were when they were read. -/
theorem drained_settled {n : Nat} {st : St} (h : Reach n st) (hb : st.bad = false) (hj : st.jobs = []) {e : Nat}
    (he : e < st.ne) (hd : (st.effs e).dead = false) :
    (st.effs e).pending = false ∧ ∀ p ∈ (st.effs e).deps, Fresh st p := by
  rcases (reach_live h).live hb with h1 | h1
  · rw [hj] at h1; cases h1
  · rcases h1 e he with h2 | h2 | h2
    · rw [h2] at hd; cases hd
    · rw [(reach_live h).run e] at h2; cases h2
    · exact h2

/-- The microtask that performs the flush leaves no effect with something to do, unless the flush throws. -/
theorem job_settles {n : Nat} {st : St} {js : List Job} (hj : st.jobs = .flush :: js) (hb : (step n .job st).bad = false) :
    Settled (step n .job st) := by
  have a := go_live n (.flush false) { st with jobs := js, armed := false }
  have hs : step n .job st = (go n (.flush false) { st with jobs := js, armed := false }).1.emit
      (.out (outOf (go n (.flush false) { st with jobs := js, armed := false }).2)) := by
    show (match st.jobs with | [] => _ | .flush :: js => _ | .call f :: js => _) = _
    rw [hj]
  rw [hs] at hb ⊢
  exact settled_same (a.2.2.1 hb) rfl rfl rfl rfl rfl rfl

/-- "Or earlier if `flushSync()` is called": it leaves no effect with something to do, unless it throws. (In an effect
  function, the effects that are running are not run again by it, and see the header of the machine.) -/
theorem flushSync_settles (n : Nat) (st : St) (hb : (go n (.flush true) st).1.bad = false) :
    Settled (go n (.flush true) st).1 := (go_live n (.flush true) st).2.2.1 hb

/-! ### effect.pending and effect.pending.outside -/

/-- The current effect at the start of execution `f`, after the events `l1`: the effect whose function it is, or the one
  that was current where the derived was declared (its owner); `untrack` changes nothing; a teardown function has the
  current effect of what destroys or runs the effect. In a callback (an event handler, a timer, the code after an
  `await`) there is none. -/
def effectOf (l1 : List Ev) : Fr → Option Nat
  | .effect e _ => some e
  | .derived d _ => (view l1).owner d
  | .teardown _ a => a
  | .untrack => (view l1).cur.ae
  | .callback | .flush _ => none

theorem frame_ae (l1 : List Ev) (f : Fr) : ((view l1).frame f).ae = effectOf l1 f := by cases f <;> rfl

/-- The active reaction at the start of execution `f`, after the events `l1`: the run of the effect of a reactive kind or
  of the derived whose function it is; `untrack` changes nothing; there is none in the function of a root, a branch or a
  boundary, in a teardown function and in a callback. -/
def reactionOf (l1 : List Ev) : Fr → Option Nat
  | .effect e r => if ((view l1).kind e).reactive then some r else none
  | .derived _ r => some r
  | .untrack => (view l1).cur.ar
  | .teardown _ _ | .callback | .flush _ => none

theorem frame_ar (l1 : List Ev) (f : Fr) : ((view l1).frame f).ar = reactionOf l1 f := by cases f <;> rfl

/-- The pending work of the nearest boundary around effect `e`, after the events `l`: what `Prog.start` started inside it,
  and not in a boundary inside it, and is not done. 0 if there is no boundary. -/
def workOf (l : List Ev) (e : Nat) : Nat :=
  match (view l).bnd e with
  | none => 0
  | some b => (view l).opened.countP (fun p => decide (p.2 = b))

/-- effect.pending, effect.pending.outside: `$effect.pending()` directly in execution `f` returns the number of pending
  works of the current boundary if there is a current effect; if there is none, it returns 0 when there is an active
  reaction, and throws when there is none either. -/
theorem pending_position {n : Nat} {st : St} (h : Reach n st) {l1 l2 l3 : List Ev} {f : Fr} {c : Call} {r : Option Nat}
    (hl : st.log = l1 ++ .enter f c :: l2 ++ .pend r :: l3) (hc : Closed l2) :
    r = match effectOf l1 f with
      | some e => some (workOf (l1 ++ .enter f c :: l2) e)
      | none => if (reactionOf l1 f).isSome then some 0 else none := by
  have g : r = (view (l1 ++ .enter f c :: l2)).pending := good_at h hl
  obtain ⟨ds, h1⟩ := closed_cur (l1 := l1) f c hc
  rw [g]
  simp only [View.pending, h1, frame_ae, frame_ar]
  cases effectOf l1 f <;> rfl

/-- effect.pending: in the function of an effect of any kind (`$effect`, `$effect.pre`, a template expression, the
  instance script of a component) and of a derived with an owner, `$effect.pending()` returns a number, and this number
  is 0 when no work of the current boundary is pending, and when there is no boundary. -/
theorem pending_zero {n : Nat} {st : St} (h : Reach n st) {l1 l2 l3 : List Ev} {f : Fr} {c : Call} {r : Option Nat}
    (hl : st.log = l1 ++ .enter f c :: l2 ++ .pend r :: l3) (hc : Closed l2) {e : Nat} (he : effectOf l1 f = some e)
    (h0 : ∀ b, (view (l1 ++ .enter f c :: l2)).bnd e = some b → ∀ w, (w, b) ∉ (view (l1 ++ .enter f c :: l2)).opened) :
    r = some 0 := by
  rw [pending_position h hl hc, he]
  simp only [workOf]
  split
  · rfl
  · next b hb =>
    congr 1
    rw [List.countP_eq_zero]
    rintro ⟨w, b'⟩ hp hh
    have hh : b' = b := of_decide_eq_true hh
    exact h0 b hb w (hh ▸ hp)

/-- effect.pending: in a derived that was declared where there was no current effect the value is 0, whatever reads the
  derived. -/
theorem pending_unowned {n : Nat} {st : St} (h : Reach n st) {l1 l2 l3 : List Ev} {d q : Nat} {c : Call} {r : Option Nat}
    (hl : st.log = l1 ++ .enter (.derived d q) c :: l2 ++ .pend r :: l3) (hc : Closed l2)
    (ho : (view l1).owner d = none) : r = some 0 := by
  rw [pending_position h hl hc, show effectOf l1 (.derived d q) = none from ho]; rfl

/-- effect.pending.outside: it throws if and only if there is neither a current effect nor an active reaction. -/
theorem pending_throws_iff {n : Nat} {st : St} (h : Reach n st) {l1 l2 l3 : List Ev} {f : Fr} {c : Call} {r : Option Nat}
    (hl : st.log = l1 ++ .enter f c :: l2 ++ .pend r :: l3) (hc : Closed l2) :
    r = none ↔ effectOf l1 f = none ∧ reactionOf l1 f = none := by
  rw [pending_position h hl hc]
  cases effectOf l1 f <;> cases reactionOf l1 f <;> simp

/-- What the program gets: the error `effect_pending_outside_reaction` without a current effect and an active reaction, and
  otherwise the number that the log shows. -/
theorem pending_result (n : Nat) (c : Ctx) (k : Except Err Nat → Prog) (st : St) :
    (c.ae = none ∧ c.ar = none ∧ go (n + 1) (.exec c (.pending k)) st =
      go n (.exec c (k (.error .pendingOutside))) (st.emit (.pend none))) ∨
    (∃ m st1, (c.ae.isSome ∨ c.ar.isSome) ∧ go (n + 1) (.exec c (.pending k)) st = go n (.exec c (k (.ok m))) st1 ∧
      (st1.log = st.log ++ [.pend (some m)] ∨ ∃ b, st1.log = st.log ++ [.read (.cnt b), .pend (some m)])) := by
  cases ha : c.ae with
  | none =>
    cases hr : c.ar with
    | none => exact .inl ⟨rfl, rfl, by show body (go n) _ _ = _; simp [body, ha, hr]⟩
    | some q =>
      exact .inr ⟨0, _, .inr rfl, by show body (go n) _ _ = _; simp only [body, ha, hr]; rfl, .inl rfl⟩
  | some e =>
    cases hb : (st.effs e).bnd with
    | none => exact .inr ⟨0, _, .inl rfl, by show body (go n) _ _ = _; simp only [body, ha, hb]; rfl, .inl rfl⟩
    | some b =>
      exact .inr ⟨st.cval b, _, .inl rfl, by show body (go n) _ _ = _; simp only [body, ha, hb]; rfl,
        .inr ⟨b, by simp [St.emit, note]⟩⟩

end SvelteReactivity.Pkg05DerivedEffects07
