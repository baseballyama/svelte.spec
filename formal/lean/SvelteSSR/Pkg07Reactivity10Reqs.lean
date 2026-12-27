/-
  Annex D.7 (SvelteSSR), package 07-reactivity-10: the requirements of sec-reactivity-server, for every server (`run`): any
  programs, any number of renderings, in any order of what happens. `is` leads to the state in which a call is made and `js`
  is anything that happens after it.
-/
import SvelteSSR.Pkg07Reactivity10Inv

namespace SvelteSSR.Pkg07Reactivity10

/-! ## Programs without `flushSync()` and `untrack` -/

/-- The program with every `flushSync()` replaced by undefined and every `untrack(() => fn)` by `fn` itself. -/
def Exp.plain : Exp → Exp
  | .lit v => .lit v
  | .var x => .var x
  | .set x e => .set x e.plain
  | .seq a b => .seq a.plain b.plain
  | .add a b => .add a.plain b.plain
  | .say e => .say e.plain
  | .aborted e => .aborted e.plain
  | .throw e => .throw e.plain
  | .tryCatch a x b => .tryCatch a.plain x b.plain
  | .flushSync => .lit .undef
  | .flushSyncWith fn => .flushSyncWith fn.plain
  | .untrack fn => fn.plain
  | .tick => .tick
  | .settled => .settled
  | .getAbortSignal => .getAbortSignal
  | .comp b => .comp b.plain
  | .boundary b x f => .boundary b.plain x f.plain
  | .render b d => .render b.plain d.plain
  | .start b d => .start b.plain d.plain
  | .react i e x b => .react i e.plain x b.plain

/-- The entries of the log other than the records of the calls of `flushSync` and `untrack`. -/
def Ev.kept : Ev → Bool
  | .call .flushSync _ _ _ | .call .untrack _ _ _ => false
  | _ => true

def Handler.plain (h : Handler) : Handler := { h with failed := h.failed.plain }

def Job.plain (j : Job) : Job := { j with body := j.body.plain, handlers := j.handlers.map Handler.plain }

def Rend.plain (rd : Rend) : Rend := { rd with destroy := rd.destroy.plain }

def St.plain (s : St) : St :=
  { s with jobs := s.jobs.map Job.plain, log := s.log.filter Ev.kept, rends := s.rends.map Rend.plain }

def In.plain : In → In
  | .code e => .code e.plain
  | i => i

/-- An outcome in the plain form. -/
def out (q : Res × St) : Res × St := (q.1, q.2.plain)

theorem andThen_out {q : Res × St} {k k' : Val → St → Res × St} (h : ∀ v s, k' v s.plain = out (k v s)) :
    andThen (out q) k' = out (andThen q k) := by
  unfold andThen out
  cases q.1 with
  | ok v => exact h v q.2
  | error e => rfl

theorem rends_plain (s : St) (r : Nat) : s.plain.rends[r]? = (s.rends[r]?).map Rend.plain := by simp [St.plain]

theorem set_plain (l : List Rend) (r : Nat) (rd : Rend) : (l.map Rend.plain).set r rd.plain = (l.set r rd).map Rend.plain := by
  rw [List.map_set]

theorem rendSignal_plain (s : St) (r : Nat) : s.plain.rendSignal r = out (s.rendSignal r) := by
  unfold St.rendSignal
  rw [rends_plain]
  cases s.rends[r]? with
  | none => rfl
  | some rd =>
    simp only [Option.map_some]
    rw [show rd.plain.controller = rd.controller from rfl, show rd.plain.aborted = rd.aborted from rfl]
    cases rd.controller with
    | none =>
      simp only [out, St.plain]
      rw [← set_plain]; rfl
    | some n => simp only; split <;> rfl

theorem abortSignal_plain (s : St) : s.plain.abortSignal = out s.abortSignal := by
  unfold St.abortSignal
  show (match walk s.ctx with | some r => _ | none => _) = _
  cases walk s.ctx with
  | none => rfl
  | some r => exact rendSignal_plain s r

theorem abort_plain (s : St) (r : Nat) : s.plain.abort r = (s.abort r).plain := by
  unfold St.abort
  rw [rends_plain]
  cases s.rends[r]? with
  | none => rfl
  | some rd =>
    simp only [Option.map_some]
    rw [show rd.plain.controller = rd.controller from rfl, show rd.plain.aborted = rd.aborted from rfl]
    split
    · rfl
    · simp only [St.plain, List.filter_append]; rw [← set_plain]; rfl

theorem toPromise_plain (s : St) (v : Val) : s.plain.toPromise v = ((s.toPromise v).1, (s.toPromise v).2.plain) := by
  cases v <;> rfl

theorem fail_plain (s : St) (o : Option Nat) (e : Val) : s.plain.fail o e = (s.fail o e).plain := by
  cases o with
  | none => rfl
  | some r =>
    simp only [St.fail]
    rw [rends_plain]
    cases s.rends[r]? with
    | none => rfl
    | some rd => simp only [Option.map_some, St.plain]; rw [← set_plain]; rfl

theorem guard_plain (s : St) (k : Nat) (o : Option Nat) (hs : List Handler) :
    s.plain.guard k o (hs.map Handler.plain) = (s.guard k o hs).plain := by
  simp only [St.guard, St.plain, List.map_append, List.map_take, List.map_drop, List.map_map]
  congr 4
  funext j
  by_cases h : j.owner = o
  · have h' : j.plain.owner = o := h
    simp only [Function.comp, h, h', ite_true]
    simp [Job.plain]
  · have h' : ¬ j.plain.owner = o := h
    simp only [Function.comp, h, h', ite_false]

theorem live_plain (s : St) (hs : List Handler) : s.plain.live (hs.map Handler.plain) = s.live hs := by
  simp only [St.live, List.any_map]; rfl

theorem failJob_plain (s : St) (o : Option Nat) (hs : List Handler) (e : Val) :
    s.plain.failJob o (hs.map Handler.plain) e = (s.failJob o hs e).plain := by
  unfold St.failJob
  rw [live_plain]
  split
  · cases hs with
    | nil => exact fail_plain s o e
    | cons h hs => simp [St.plain, Job.plain, Handler.plain]
  · rfl

theorem settle_plain (s : St) (p : Nat) (r : Res) : s.plain.settle p r = (s.settle p r).plain := by
  unfold St.settle
  show (match s.promises[p]? with | some none => _ | _ => _) = _
  rcases s.promises[p]? with _ | _ | _ <;> rfl

theorem log_out (s : St) (r : Res) {e : Ev} (h : e.kept = true) :
    ((r, { s.plain with log := s.plain.log ++ [e] }) : Res × St) = out (r, { s with log := s.log ++ [e] }) := by
  simp [out, St.plain, h]

theorem eval_plain (I : Impl) : ∀ (e : Exp) (o : Option Nat) (s : St), e.plain.eval I o s.plain = out (e.eval I o s) := by
  intro e
  induction e with
  | lit v => intro o s; rfl
  | var x => intro o s; rfl
  | set x e ih => intro o s; simp only [Exp.plain, Exp.eval, ih]; exact andThen_out fun _ _ => rfl
  | seq a b iha ihb => intro o s; simp only [Exp.plain, Exp.eval, iha]; exact andThen_out fun _ s => ihb o s
  | add a b iha ihb =>
    intro o s
    simp only [Exp.plain, Exp.eval, iha]
    exact andThen_out fun _ s => by rw [ihb]; exact andThen_out fun _ _ => rfl
  | say e ih => intro o s; simp only [Exp.plain, Exp.eval, ih]; exact andThen_out fun _ s => log_out s _ rfl
  | aborted e ih => intro o s; simp only [Exp.plain, Exp.eval, ih]; exact andThen_out fun _ _ => rfl
  | throw e ih => intro o s; simp only [Exp.plain, Exp.eval, ih]; exact andThen_out fun _ _ => rfl
  | tryCatch a x b iha ihb =>
    intro o s
    simp only [Exp.plain, Exp.eval, iha, out]
    split
    · rfl
    · rename_i e _
      exact ihb o ((a.eval I o s).2.assign x e)
  | flushSync =>
    intro o s
    simp [Exp.plain, Exp.eval, callExport, exports, Fn.invoke, Body.run, out, St.plain, Ev.kept]
  | flushSyncWith fn ih =>
    intro o s
    simp only [Exp.plain, Exp.eval]
    split
    · exact ih o s
    · rfl
  | untrack fn ih =>
    intro o s
    simp only [Exp.plain, ih]
    simp [Exp.eval, callExport, exports, Fn.invoke, Body.run, out, St.plain, Ev.kept]
  | tick => intro o s; exact log_out { s with promises := s.promises ++ [some (.ok .undef)] } _ rfl
  | settled => intro o s; exact log_out { s with promises := s.promises ++ [some (.ok .undef)] } _ rfl
  | getAbortSignal =>
    intro o s
    simp only [Exp.plain, Exp.eval, callExport, exports, Fn.invoke, Body.run, abortSignal_plain, Bool.false_eq_true, ite_false]
    exact log_out s.abortSignal.2 _ rfl
  | comp body ih =>
    intro o s
    cases o with
    | none => rfl
    | some r =>
      simp only [Exp.plain, Exp.eval]
      have := ih (some r) { s with ctx := some r :: none :: s.ctx }
      rw [show ({ s.plain with ctx := some r :: none :: s.plain.ctx } : St) = St.plain { s with ctx := some r :: none :: s.ctx } from rfl,
        this]
      exact andThen_out fun _ _ => rfl
  | boundary body x failed ihb ihf =>
    intro o s
    cases o with
    | none => rfl
    | some r =>
      simp only [Exp.plain, Exp.eval]
      have := ihb (some r) { s with ctx := some r :: s.ctx, boundaries := s.boundaries + 1 }
      rw [show ({ s.plain with ctx := some r :: s.plain.ctx, boundaries := s.plain.boundaries + 1 } : St) =
        St.plain { s with ctx := some r :: s.ctx, boundaries := s.boundaries + 1 } from rfl, this]
      simp only [out]
      generalize body.eval I (some r) { s with ctx := some r :: s.ctx, boundaries := s.boundaries + 1 } = q
      have hg := guard_plain { q.2 with ctx := s.ctx } s.jobs.length (some r) [⟨s.boundaries, s.ctx, x, failed⟩]
      rw [show s.plain.jobs.length = s.jobs.length by simp [St.plain],
        show St.guard { q.2.plain with ctx := s.plain.ctx } s.jobs.length (some r) [⟨s.plain.boundaries, s.plain.ctx, x, failed.plain⟩] =
          (St.guard { q.2 with ctx := s.ctx } s.jobs.length (some r) [⟨s.boundaries, s.ctx, x, failed⟩]).plain from hg]
      split
      · rfl
      · rename_i e _
        exact ihf (some r) (St.assign { St.guard { q.2 with ctx := s.ctx } s.jobs.length (some r) [⟨s.boundaries, s.ctx, x, failed⟩] with
          replaced := s.boundaries :: q.2.replaced } x e)
  | render body destroy ih ihd =>
    intro o s
    simp only [Exp.plain, Exp.eval]
    have := ih (some s.rends.length) { s with rends := s.rends ++ [{}], ctx := [some s.rends.length] }
    rw [show s.plain.rends.length = s.rends.length by simp [St.plain],
      show ({ s.plain with rends := s.plain.rends ++ [{}], ctx := [some s.rends.length] } : St) =
        St.plain { s with rends := s.rends ++ [{}], ctx := [some s.rends.length] } by simp [St.plain, Rend.plain, Exp.plain], this]
    simp only [out]
    generalize body.eval I (some s.rends.length) { s with rends := s.rends ++ [{}], ctx := [some s.rends.length] } = q
    rw [show ({ q.2.plain with ctx := s.plain.ctx } : St) = St.plain { q.2 with ctx := s.ctx } from rfl, ihd]
    simp only [out, abort_plain]
  | start body destroy _ _ =>
    intro o s
    simp [Exp.plain, Exp.eval, out, St.plain, Job.plain, Rend.plain]
  | react inside e x body ihe _ =>
    intro o s
    simp only [Exp.plain, Exp.eval, ihe]
    refine andThen_out fun v s => ?_
    simp only [toPromise_plain]
    simp [out, St.plain, Job.plain]

theorem assign?_plain (s : St) (x : Option Nat) (v : Val) : s.plain.assign? x v = (s.assign? x v).plain := by
  cases x <;> rfl

theorem eraseIdx_plain : ∀ (l : List Job) (k : Nat), (l.map Job.plain).eraseIdx k = (l.eraseIdx k).map Job.plain
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | j :: l, k + 1 => congrArg (j.plain :: ·) (eraseIdx_plain l k)

theorem step_plain (I : Impl) (s : St) (i : In) : step I s.plain i.plain = (step I s i).plain := by
  cases i with
  | code e => exact congrArg (·.2) (eval_plain I e none s)
  | settle p r => exact settle_plain s p r
  | finish r =>
    simp only [In.plain, step, St.finish]
    rw [rends_plain,
      show (s.plain.jobs.any fun j => j.owner == some r && s.plain.live j.handlers) = s.jobs.any fun j => j.owner == some r && s.live j.handlers by
        rw [show s.plain.jobs = s.jobs.map Job.plain from rfl, List.any_map]
        congr 1; funext j
        simp only [Function.comp, Job.plain, live_plain]]
    cases s.rends[r]? with
    | none => rfl
    | some rd =>
      simp only [Option.map_some]
      rw [show rd.plain.aborted = rd.aborted from rfl, show rd.plain.result = rd.result from rfl, show rd.plain.failed = rd.failed from rfl,
        show rd.plain.destroy = rd.destroy.plain from rfl]
      split
      · rfl
      · split
        · rfl
        · rw [abort_plain, eval_plain]; exact settle_plain _ _ _
        · split
          · rfl
          · rw [eval_plain]; simp only [out]; rw [abort_plain, settle_plain]
  | job k =>
    simp only [In.plain, step, St.runJob]
    rw [show s.plain.jobs[k]? = (s.jobs[k]?).map Job.plain by simp [St.plain]]
    cases s.jobs[k]? with
    | none => rfl
    | some j =>
      simp only [Option.map_some]
      rw [show s.plain.promises[j.plain.on]? = s.promises[j.on]? from rfl]
      have hj : (s.jobs.map Job.plain).eraseIdx k = (s.jobs.eraseIdx k).map Job.plain := by
        exact eraseIdx_plain _ _
      split
      · rename_i v _
        unfold St.goOn
        rw [show ({ s.plain with jobs := s.plain.jobs.eraseIdx k, ctx := j.plain.ctx } : St) =
          St.plain { s with jobs := s.jobs.eraseIdx k, ctx := j.ctx } by simp only [St.plain, hj]; rfl]
        rw [show j.plain.x = j.x from rfl, assign?_plain, show j.plain.body = j.body.plain from rfl, show j.plain.owner = j.owner from rfl,
          eval_plain]
        simp only [out]
        generalize j.body.eval I j.owner ({ s with jobs := s.jobs.eraseIdx k, ctx := j.ctx }.assign? j.x v) = q
        rw [show (s.plain.jobs.eraseIdx k).length = (s.jobs.eraseIdx k).length by rw [show s.plain.jobs = s.jobs.map Job.plain from rfl, hj]; simp,
          show ({ q.2.plain with ctx := s.plain.ctx } : St) = St.plain { q.2 with ctx := s.ctx } from rfl,
          show j.plain.handlers = j.handlers.map Handler.plain from rfl, guard_plain]
        split
        · rfl
        · exact failJob_plain _ _ _ _
      · rw [show ({ s.plain with jobs := s.plain.jobs.eraseIdx k } : St) = St.plain { s with jobs := s.jobs.eraseIdx k } by
          simp only [St.plain, hj]]
        exact failJob_plain _ _ _ _
      · rfl

/-! ## Calls -/

/-- The calls without arguments. -/
def Export.code : Export → Option Exp
  | .flushSync => some .flushSync
  | .tick => some .tick
  | .settled => some .settled
  | .getAbortSignal => some .getAbortSignal
  | .untrack => none

/-- **No call is missing in the log**: a call, by any code and in any state, adds one entry, with the result that its code gets. So the
    theorems below about the entries of the log are about the results of all calls. -/
theorem call_recorded (I : Impl) {f : Export} {e : Exp} (hf : f.code = some e) (o : Option Nat) (s : St) (hs : Good s)
    (hw : walk s.ctx = o) (ho : ∀ i, o = some i → s.ctl i ≠ none) :
    (e.eval I o s).2.log = s.log ++ [.call f o (e.eval I o s).1 ((e.eval I o s).2.abortedOf (e.eval I o s).1)] := by
  cases f <;> cases hf
  · rfl
  · rfl
  · rfl
  · show s.abortSignal.2.log ++ _ = _
    rw [(call_signal hs o hw ho rfl).2.2.2]; rfl

section
variable (I : Impl) (n : Nat) (is js : List In)

/-- **`flushSync()` and `untrack` add nothing** (reactivity.server.flushsync, reactivity.server.untrack): replace, in every program and
    every waiting piece of work, each `flushSync()` by undefined and each `untrack(() => fn)` by `fn`. Then the server goes
    through the same states, with the same log apart from the records of these calls. -/
theorem run_plain : run I n (is.map In.plain) = (run I n is).plain := by
  have : ∀ (is : List In) (s : St), (is.map In.plain).foldl (step I) s.plain = (is.foldl (step I) s).plain := by
    intro is
    induction is with
    | nil => intro s; rfl
    | cons i is ih => intro s; rw [List.map_cons, List.foldl_cons, List.foldl_cons, step_plain, ih]
  exact this is { promises := List.replicate n none }

/-! ## `flushSync()` -/

/-- **`flushSync()`** (reactivity.server.flushsync): a call, wherever it is made and whatever is waiting, returns undefined and leaves the
    state as it is; the log records the call. In particular no waiting work goes on. -/
theorem flushSync_nothing (o : Option Nat) (s : St) :
    Exp.flushSync.eval I o s = (.ok .undef, { s with log := s.log ++ [.call .flushSync o (.ok .undef) false] }) := rfl

/-- **`flushSync()` returns undefined** (reactivity.server.flushsync): every call that was ever made. -/
theorem flushSync_undefined {o : Option Nat} {r : Res} {b : Bool} (h : .call .flushSync o r b ∈ (run I n is).log) : r = .ok .undef :=
  (run_good I n is).now _ h

/-! ## `untrack(fn)` -/

/-- **`untrack(fn)`** (reactivity.server.untrack), for every function, by code of every rendering and outside: the state after the call is
    that after one call of `fn` in the state before it, with the record of the call; the result is that of `fn`, and an
    exception of `fn` is thrown. -/
theorem untrack_calls (fn : Exp) (o : Option Nat) (s : St) :
    (Exp.untrack fn).eval I o s = ((fn.eval I o s).1,
      { (fn.eval I o s).2 with
        log := (fn.eval I o s).2.log ++ [.call .untrack o (fn.eval I o s).1 ((fn.eval I o s).2.abortedOf (fn.eval I o s).1)] }) := rfl

/-! ## `tick()` and `settled()` -/

/-- **The promises of `tick()` and `settled()`** (reactivity.server.tick, reactivity.server.settled): every call, by any code and at any time,
    returned a promise and did not throw; the promise is fulfilled with undefined, and stays so whatever happens (`js`). -/
theorem tick_settled_promise {f : Export} (hf : f = .tick ∨ f = .settled) {o : Option Nat} {r : Res} {b : Bool}
    (h : .call f o r b ∈ (run I n is).log) :
    ∃ p, r = .ok (.promise p) ∧ (run I n (is ++ js)).promises[p]? = some (some (.ok .undef)) := by
  obtain ⟨l, hl⟩ := log_grows I n is js
  have h' := (run_good I n (is ++ js)).now _ (hl ▸ List.mem_append_left l h)
  rcases hf with rfl | rfl <;> exact h'

/-- **What waits for them goes on with undefined** (reactivity.server.tick, reactivity.server.settled): a callback of `then`, or the rest of a
    component after an `await`, that waits for the promise of a call of `tick()` or `settled()` can go on in every state, without
    any other happening before; it is then evaluated with undefined as the value of the promise, and not with an exception. -/
theorem tick_settled_then {f : Export} (hf : f = .tick ∨ f = .settled) {o : Option Nat} {p : Nat} {b : Bool}
    (h : .call f o (.ok (.promise p)) b ∈ (run I n is).log) {k : Nat} {j : Job} (hj : (run I n is).jobs[k]? = some j) (hp : j.on = p) :
    run I n (is ++ [.job k]) = (run I n is).goOn I k j .undef := by
  obtain ⟨p', h1, h2⟩ := tick_settled_promise I n is [] hf h
  cases h1
  rw [List.append_nil] at h2
  simp only [run_append, List.foldl_cons, List.foldl_nil, step, St.runJob, hj, hp, h2]

/-! ## `getAbortSignal()` -/

/-- **`getAbortSignal()` does not throw** (reactivity.server.abort-signal): every call that was ever made, by code of renderings that run,
    wait, have failed or have ended, or outside every rendering, returned a signal. -/
theorem abort_signal_returns {o : Option Nat} {r : Res} {b : Bool} (h : .call .getAbortSignal o r b ∈ (run I n is).log) :
    ∃ m, r = .ok (.signal m) := by
  obtain ⟨m, h1, _⟩ := (run_good I n is).now _ h
  exact ⟨m, h1⟩

/-- **Inside a rendering** (reactivity.server.abort-signal): a call by code of the rendering `i` returned the signal of the controller of
    `i`, whatever other renderings were running around it, inside it or beside it. This stays the controller of `i` whatever
    happens (`js`), and its signal is aborted if and only if `i` has ended. -/
theorem abort_signal_inside {i m : Nat} {b : Bool} (h : .call .getAbortSignal (some i) (.ok (.signal m)) b ∈ (run I n is).log) :
    ∃ rd, (run I n (is ++ js)).rends[i]? = some rd ∧ rd.controller = some m ∧
      ∃ a, (run I n (is ++ js)).signals[m]? = some a ∧ (a = true ↔ .ended i ∈ (run I n (is ++ js)).log) := by
  obtain ⟨l, hl⟩ := log_grows I n is js
  have g := run_good I n (is ++ js)
  obtain ⟨m', h1, a, h2⟩ := g.now _ (hl ▸ List.mem_append_left l h)
  cases h1
  have h3 := g.ctrl _ _ _ h2
  have h4 := g.over _ _ _ h2
  unfold St.ctl at h2
  cases hr : (run I n (is ++ js)).rends[i]? with
  | none => rw [hr] at h2; cases h2
  | some rd =>
    rw [hr] at h2
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
    exact ⟨rd, rfl, h2.1, a, h3, h4⟩

/-- **Outside every rendering** (reactivity.server.abort-signal): a call returned a signal that was not aborted then; it is the signal of no
    rendering, and it is not aborted whatever happens (`js`), also when renderings end. -/
theorem abort_signal_outside {m : Nat} {b : Bool} (h : .call .getAbortSignal none (.ok (.signal m)) b ∈ (run I n is).log) :
    b = false ∧ (run I n (is ++ js)).signals[m]? = some false ∧ ∀ rd ∈ (run I n (is ++ js)).rends, rd.controller ≠ some m := by
  obtain ⟨l, hl⟩ := log_grows I n is js
  have g := run_good I n (is ++ js)
  refine ⟨?_, ?_⟩
  · obtain ⟨l1, l2, hs⟩ := List.append_of_mem h
    exact ((run_good I n is).past _ _ _ hs).2
  · obtain ⟨m', h1, h2, h3⟩ := g.now _ (hl ▸ List.mem_append_left l h)
    cases h1
    refine ⟨h2, fun rd hrd hc => ?_⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hrd
    exact h3 i rd.aborted (by simp [St.ctl, hi, hc])

/-- **The same signal, or a new one** (reactivity.server.abort-signal): of two calls, the later one returned the signal of the earlier one if
    and only if both belong to the same rendering. So all calls of a rendering share a signal, no two renderings do, and a call
    outside every rendering returns a new one. -/
theorem abort_signal_same {l1 l2 l3 : List Ev} {o o' : Option Nat} {m m' : Nat} {b b' : Bool}
    (h : (run I n is).log = l1 ++ .call .getAbortSignal o (.ok (.signal m)) b :: l2 ++ .call .getAbortSignal o' (.ok (.signal m')) b' :: l3) :
    m = m' ↔ ∃ i, o = some i ∧ o' = some i := by
  have g := run_good I n is
  constructor
  · rintro rfl
    obtain ⟨i, h1, h2⟩ := (g.past _ _ _ h).1 o b (by simp)
    exact ⟨i, h2, h1⟩
  · rintro ⟨i, rfl, rfl⟩
    obtain ⟨_, h1, a, h2⟩ := g.now (.call .getAbortSignal (some i) (.ok (.signal m)) b) (by rw [h]; simp)
    obtain ⟨_, h1', a', h2'⟩ := g.now (.call .getAbortSignal (some i) (.ok (.signal m')) b') (by rw [h]; simp)
    cases h1; cases h1'
    rw [h2] at h2'
    cases h2'
    rfl

/-- **Aborted only after the end** (reactivity.server.abort-signal): the signal that a call by code of the rendering `i` returned was aborted
    at that time if and only if `i` had ended before the call (work of `i` that goes on after its end). -/
theorem abort_signal_then {l1 l2 : List Ev} {i : Nat} {m : Nat} {b : Bool}
    (h : (run I n is).log = l1 ++ .call .getAbortSignal (some i) (.ok (.signal m)) b :: l2) : b = true ↔ .ended i ∈ l1 :=
  ((run_good I n is).past _ _ _ h).2

end

end SvelteSSR.Pkg07Reactivity10
