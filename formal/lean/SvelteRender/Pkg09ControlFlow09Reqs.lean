/-
  Annex D.6 (SvelteRender), work package 09-control-flow-09: the requirements of the await block
  (sec-await-block-runtime) on the machine of `Pkg09ControlFlow09.lean`, for every component, every
  position of the block, every thenable and every schedule: await.thenable, await.non-thenable,
  await.pending, await.fulfilled, await.rejected, await.rejected-without-catch, await.sync-settle,
  await.destroyed, await.latest, await.missing-clauses.
-/
import SvelteRender.Pkg09ControlFlow09Steps
import SvelteRender.UnifyLower

namespace SvelteRender.Pkg09ControlFlow09

open SvelteCore SvelteRender

set_option autoImplicit false

variable {V : Type} {S : Sys V}

/-! ## await.thenable -/

/-- **await.thenable**: IsThenable is true for a value exactly if it is neither undefined nor null
    and its property `then`, read with GetV, is callable. -/
theorem thenable_iff (C : RCtx V) (T : Thens V) (v : V) :
    isThenable C T v = .ok true ↔
      C.nullish v = false ∧ ∃ t, T.getThen v = .ok t ∧ T.callable t = true := by
  unfold isThenable
  cases C.nullish v with
  | true => simp
  | false =>
    cases h : T.getThen v with
    | ok t => simp
    | error e => simp

/-- **await.thenable**: in every reachable state the calls of `then` are one for each evaluation of
    the expression whose value is a thenable, in order, and none for the others; a call passes the
    callbacks of its run. -/
theorem then_called_once {s : St V} (h : Reachable S s) :
    calls s.log = (rans s.log).filter (fun x => thenable S x.2) :=
  (reachable_good h).j.calls

theorem hasCallbacks_iff (s : St V) (r : Nat) :
    s.hasCallbacks r = true ↔ r ∈ (calls s.log).map Prod.fst := by
  simp only [St.hasCallbacks, List.any_eq_true, calls, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp at h
    subst h
    exact ⟨_, ⟨_, hx, rfl⟩, rfl⟩
  · rintro ⟨⟨r', v⟩, ⟨x, hx, h⟩, rfl⟩
    cases x <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, hx, by simp⟩

/-! ## await.destroyed and await.latest -/

theorem settle_not_current {r : Nat} {o : Outcome V} {s : St V} (h : s.current r = false) :
    settle S r o s = s := by
  unfold settle; rw [h]; rfl

theorem step_settle_not_current {r : Nat} {o : Outcome V} {s : St V} (h : s.current r = false) :
    step S s (.settle r o) = s := by
  unfold step
  dsimp only
  split
  · exact settle_not_current h
  · rfl

/-- A run that is not current is not current after any schedule. -/
theorem not_current_forever {s : St V} {r : Nat} (hr : r < s.next) (h : s.current r = false)
    (ops : List (Op V)) : (exec S s ops).current r = false := by
  cases hc : (exec S s ops).current r with
  | false => rfl
  | true => rw [(exec_m ops s).cur r hr hc] at h; cases h

/-- **await.destroyed**: when the block has been destroyed (`live` is false: `destroyed_by_unmount`,
    `destroyed_by_if`, `rejected_without_catch`), a settlement of any thenable that it ever
    evaluated is ignored, then and after any later schedule, also when the block is created again:
    the whole state is the same after it, the DOM, the content, the events and the errors. -/
theorem destroyed_ignored {s : St V} (h : Reachable S s) (hd : s.live = false) {r : Nat} {v : V}
    (hr : (r, v) ∈ rans s.log) (ops : List (Op V)) (o : Outcome V) :
    step S (exec S s ops) (.settle r o) = exec S s ops :=
  step_settle_not_current (not_current_forever ((reachable_good h).j.ran r v hr)
    (by simp [St.current, hd]) ops)

/-- **await.latest**: when the expression has been evaluated again (run `r'` after run `r`), the
    settlement of the earlier thenable is ignored, then and after any later schedule. -/
theorem earlier_ignored {s : St V} (h : Reachable S s) {r r' : Nat} {v v' : V}
    (hr : (r, v) ∈ rans s.log) (hr' : (r', v') ∈ rans s.log) (hlt : r < r')
    (ops : List (Op V)) (o : Outcome V) :
    step S (exec S s ops) (.settle r o) = exec S s ops := by
  have g := reachable_good h
  refine step_settle_not_current (not_current_forever (g.j.ran r v hr) ?_ ops)
  cases hc : s.current r with
  | false => rfl
  | true => exact absurd ((g.j.latest r hc).2 r' v' hr') (by omega)

/-- **await.destroyed** and **await.latest** for a promise: the microtask of its reaction does
    nothing but leave the queue when the block was destroyed or evaluated its expression again. -/
theorem reaction_ignored {s : St V} {r : Nat} {o : Outcome V} {js : List (Job V)}
    (hj : s.jobs = .react r o :: js) (hc : s.current r = false) :
    step S s .job = { s with jobs := js } := by
  unfold step
  dsimp only
  rw [hj]
  exact settle_not_current (S := S) (s := { s with jobs := js }) hc

/-- `unmount` destroys the block. -/
theorem destroyed_by_unmount (s : St V) : (step S s .unmount).live = false := rfl

/-! ## Flushes without waiting tasks -/

/-- No waiting task concerns the current run. -/
def NoTask (s : St V) : Prop := ∀ r, .check r ∈ s.jobs → s.current r = true → r ∈ s.settled

theorem doCheck_id {r : Nat} {s : St V} (h : s.current r = true → r ∈ s.settled) :
    doCheck S r s = s := by
  unfold doCheck
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
    exact absurd (h hc.1) hc.2
  · rfl

theorem fold_id : ∀ (js : List (Job V)) (s : St V),
    (∀ r, .check r ∈ js → s.current r = true → r ∈ s.settled) → js.foldl (checkJob S) s = s
  | [], _, _ => rfl
  | .check r :: js, s, h => by
    rw [List.foldl_cons, show checkJob S s (.check r) = s from
      doCheck_id (h r (List.mem_cons_self ..))]
    exact fold_id js s (fun r' h' => h r' (List.mem_cons_of_mem _ h'))
  | .react _ _ :: js, s, h => fold_id js s (fun r' h' => h r' (List.mem_cons_of_mem _ h'))
  | .flush :: js, s, h => fold_id js s (fun r' h' => h r' (List.mem_cons_of_mem _ h'))

/-- The state without its waiting tasks. -/
def quietJobs (s : St V) : St V := { s with jobs := s.jobs.filter (fun j => !j.isCheck) }

theorem runChecks_id {s : St V} (h : NoTask s) : runChecks S s = quietJobs s := by
  rw [runChecks_eq]
  exact fold_id s.jobs _ h

theorem quietJobs_quietJobs (s : St V) : quietJobs (quietJobs s) = quietJobs s := by
  simp [quietJobs]

theorem runEffects_stale {s : St V} (h : s.stale = false) : runEffects S s = s := by
  unfold runEffects; rw [h]; rfl

/-- A flush of a state with nothing to do. -/
theorem flush_id {s : St V} (h : NoTask s) (he : s.exn = none) (hs : s.stale = false) :
    flush S s = quietJobs s := by
  have h2 : NoTask (quietJobs s) := by
    intro r hr; simp [quietJobs, Job.isCheck] at hr
  unfold flush
  dsimp only
  rw [runChecks_id h, show (quietJobs s).exn = none from he, runEffects_stale (S := S) (s := quietJobs s) hs]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [show (quietJobs s).exn = none from he, runChecks_id h2, quietJobs_quietJobs]
  rfl

/-- What a step leaves when the block shows the state `st` for run `r`: the block lives, its
    content has the DOM `d`, and the DOM of the component is that content in its place. -/
structure Shows (S : Sys V) (s : St V) (r : Nat) (st : AwaitState V) (d : List (Tree V)) : Prop where
  live : s.live = true
  latest : s.latest = some r
  slot : ∃ c, s.slot = some ⟨r, st, c⟩ ∧ Inst.viewL c = d
  dom : dom S s = wrap S s.sc S.frames (pure d)
  exn : s.exn = none

theorem dom_live {s : St V} {sl : Slot V} (hl : s.live = true) (hs : s.slot = some sl)
    (hsc : s.seen = s.sc) :
    dom S s = wrap S s.sc S.frames (pure (Inst.viewL sl.content)) := by
  unfold dom
  rw [live_iff.mp hl, hs, hsc]

/-- A flush keeps what the slot shows, with the content of the new state of the component, if
    nothing waits and no value that the expression read has changed. -/
theorem flush_shows (hC : Calm S) {s : St V} (j : J S s) {r : Nat} {sl : Slot V} {d : List (Tree V)}
    (hl : s.live = true) (hr : s.latest = some r) (hslr : sl.run = r) (hs : s.slot = some sl) (hn : NoTask s)
    (he : s.exn = none) (hi : s.inval = false) (ho : isOn S.C s.sc S.frames = true)
    (hd : clauseDoc S s.sc sl.st = .ok d) (hv : s.stale = false → Inst.viewL sl.content = d) :
    Shows S (flush S s) r sl.st d ∧ (flush S s).log = s.log ∧ (flush S s).sc = s.sc ∧
      (flush S s).stale = false := by
  subst hslr
  cases hst : s.stale with
  | false =>
    rw [flush_id hn he hst]
    refine ⟨⟨hl, hr, ⟨sl.content, hs, hv hst⟩, ?_, he⟩, rfl, rfl, hst⟩
    rw [← hv hst]
    exact dom_live (s := quietJobs s) hl hs (j.seen hst)
  | true =>
    have h2 : ∀ s' : St V, NoTask (quietJobs s') := by
      intro s' r hr; simp [quietJobs, Job.isCheck] at hr
    have hj : J S (flushing (quietJobs s)) := flushing_j (quietJobs s)
      (by exact ⟨j.ran, j.latest, j.settled, j.calls, j.content, j.dead, j.seen, j.inval, j.on⟩)
      (fun _ => ho)
    obtain ⟨c, hc⟩ := build_isOk hC (s := flushing (quietJobs s)) hj (st := sl.st) hd
    have hvc : Inst.viewL c = d := by
      have := ((build_ok hj hc).2 hC).2
      rw [show (flushing (quietJobs s)).sc = s.sc from rfl, hd] at this
      cases this; rfl
    have href : refresh S (flushing (quietJobs s)) =
        { flushing (quietJobs s) with slot := some { sl with content := c }, gen := s.gen + 1 } := by
      rcases refresh_cases (S := S) (flushing (quietJobs s)) with ⟨h0, _⟩ | ⟨sl', hsl', h⟩
      · rw [show (flushing (quietJobs s)).slot = s.slot from rfl, hs] at h0; cases h0
      · rw [show (flushing (quietJobs s)).slot = s.slot from rfl, hs] at hsl'
        cases hsl'
        rcases h with ⟨c', hc', h⟩ | ⟨e, he', _⟩
        · rw [hc] at hc'; cases hc'; exact h
        · rw [hc] at he'; cases he'
    have heff : runEffects S (quietJobs s) =
        { flushing (quietJobs s) with slot := some { sl with content := c }, gen := s.gen + 1 } := by
      rw [runEffects_eq (quietJobs s) hst, show (quietJobs s).status = .live from live_iff.mp hl]
      dsimp only
      rw [ite_eq_left (show isOn S.C (quietJobs s).sc S.frames = true from ho)]
      unfold liveEffects
      rw [show (quietJobs s).inval = false from hi]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (by simp [flushing, quietJobs, he, St.live, live_iff.mp hl]), href]
    have hfl : flush S s = quietJobs { flushing (quietJobs s) with
        slot := some { sl with content := c }, gen := s.gen + 1 } := by
      unfold flush
      dsimp only
      rw [runChecks_id hn, show (quietJobs s).exn = none from he, heff]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [show (flushing (quietJobs s)).exn = none from he]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      refine runChecks_id ?_
      intro r hr; simp [flushing, quietJobs, Job.isCheck] at hr
    rw [hfl]
    refine ⟨⟨hl, hr, ⟨c, rfl, hvc⟩, ?_, he⟩, rfl, rfl, rfl⟩
    rw [← hvc]
    exact dom_live (sl := { sl with content := c }) hl rfl rfl

theorem finish_id {s : St V} (h : s.exn = none) : finish s = s := by
  unfold finish; rw [h]

/-! ## await.fulfilled and await.rejected -/

/-- The state that a settlement selects, if the block has a clause for it or needs none. -/
def Outcome.state (o : Outcome V) : AwaitState V :=
  match o with
  | .fulfilled v => .value v
  | .rejected e => .rejected e

theorem settleCore_select {r : Nat} {o : Outcome V} {s : St V} (h : s.current r = true)
    (hc : ∀ e, o = .rejected e → S.B.hasCatch = true) :
    settleCore S r o s = select S r o.state { s with settled := r :: s.settled } := by
  unfold settleCore
  rw [ite_eq_left h]
  cases o with
  | fulfilled v => rfl
  | rejected e => dsimp only; rw [ite_eq_left (hc e rfl)]; rfl

/-- The callback up to its Flush shows the clause (await.fulfilled, await.rejected). -/
theorem settleCore_shows (hC : Calm S) {s : St V} (j : J S s) {r : Nat} {o : Outcome V}
    {d : List (Tree V)} (h : s.current r = true)
    (hc : ∀ e, o = .rejected e → S.B.hasCatch = true) (hd : clauseDoc S s.sc o.state = .ok d) :
    ∃ c, settleCore S r o s = selected { s with settled := r :: s.settled } r o.state c ∧
      Inst.viewL c = d := by
  have j1 := (mark_t (S := S) s r h).j j
  obtain ⟨c, hb⟩ := build_isOk hC j1 (st := o.state) hd
  refine ⟨c, by rw [settleCore_select h hc, select_ok hb], ?_⟩
  have := ((build_ok j1 hb).2 hC).2
  rw [show ({ s with settled := r :: s.settled } : St V).sc = s.sc from rfl, hd] at this
  cases this; rfl

/-- A call of a callback of the current run, in any state in which the invariants hold
    (`settled_shows`, `reaction_shows`). -/
theorem settle_shows (hC : Calm S) {s : St V} (g : Good S s) {r : Nat} {o : Outcome V}
    {d : List (Tree V)} (hr : s.current r = true)
    (hc : ∀ e, o = .rejected e → S.B.hasCatch = true) (hi : s.inval = false)
    (ho : isOn S.C s.sc S.frames = true) (hd : clauseDoc S s.sc o.state = .ok d) :
    Shows S (settle S r o s) r o.state d ∧
      (settle S r o s).sc = s.sc ∧ (settle S r o s).stale = false ∧
      (settle S r o s).log =
        s.log ++ (if showsBranch s o.state.branch then [] else [.enter r o.state.branch]) := by
  obtain ⟨hl, hlt⟩ := current_iff.mp hr
  obtain ⟨c, hsel, hv⟩ := settleCore_shows hC g.j hr hc hd
  have j1 : J S (settleCore S r o s) := (settleCore_t r o s).j g.j
  rw [hsel] at j1
  have he1 : ({ selected { s with settled := r :: s.settled } r o.state c with exn := none } : St V) =
      selected { s with settled := r :: s.settled } r o.state c := by
    have : s.exn = none := g.exn
    cases s; simp_all [selected, showsBranch]
  obtain ⟨f1, f2, f3, f4⟩ := flush_shows hC (sl := ⟨r, o.state, c⟩) (d := d) j1 hl hlt rfl rfl
    (by intro r' _ hc'
        have := (current_iff.mp hc').2
        rw [show (selected { s with settled := r :: s.settled } r o.state c).latest = some r from hlt] at this
        cases this
        exact List.mem_cons_self ..) g.exn hi ho hd (fun _ => hv)
  have hfin : settle S r o s = flush S (selected { s with settled := r :: s.settled } r o.state c) := by
    rw [settle_eq r o s hr, hsel, he1]
    generalize hf : flush S (selected { s with settled := r :: s.settled } r o.state c) = f at f1
    have hx : ({ f with exn := f.exn <|> (selected { s with settled := r :: s.settled } r o.state c).exn } : St V) = f := by
      have h1 := f1.exn
      have h2 : (selected { s with settled := r :: s.settled } r o.state c).exn = none := g.exn
      rw [h2]
      cases f; simp_all
    rw [hx, finish_id f1.exn]
  rw [hfin]
  exact ⟨f1, f3, f4, f2⟩

/-- **await.fulfilled**, **await.rejected**: a callback of the thenable of the latest evaluation is
    called while the block lives. When the call returns, the block shows the clause: its content is
    what the fragment of the clause denotes for the state of the component at that moment, with the
    pattern bound to the fulfilment value or to the rejection reason (`clauseDoc`), and the DOM of
    the component has it in the place of the block; no other step is needed. The clause is created
    once (or updated in place, if the block showed it already), and nothing is thrown.

    The hypotheses: a rejection needs a catch clause (`rejected_without_catch` otherwise); the
    clause renders without an exception (`settled_throws` otherwise); no write waits for a flush that
    changes a value of the expression (the flush of the callback would evaluate it again) or the
    test of an if block around the block. Writes to other state may wait: the content and the DOM
    have them. -/
theorem settled_shows (hC : Calm S) {s : St V} (h : Reachable S s) {r : Nat} {o : Outcome V}
    {d : List (Tree V)} (hr : s.current r = true) (hcb : s.hasCallbacks r = true)
    (hc : ∀ e, o = .rejected e → S.B.hasCatch = true) (hi : s.inval = false)
    (ho : isOn S.C s.sc S.frames = true) (hd : clauseDoc S s.sc o.state = .ok d) :
    Shows S (step S s (.settle r o)) r o.state d ∧
      (step S s (.settle r o)).sc = s.sc ∧ (step S s (.settle r o)).stale = false ∧
      (step S s (.settle r o)).log =
        s.log ++ (if showsBranch s o.state.branch then [] else [.enter r o.state.branch]) := by
  have hstep : step S s (.settle r o) = settle S r o s := by
    unfold step; dsimp only; rw [ite_eq_left hcb]
  rw [hstep]
  exact settle_shows hC (reachable_good h) hr hc hi ho hd

/-- **await.fulfilled** (see `settled_shows`). -/
theorem fulfilled (hC : Calm S) {s : St V} (h : Reachable S s) {r : Nat} {v : V} {d : List (Tree V)}
    (hr : s.current r = true) (hcb : s.hasCallbacks r = true) (hi : s.inval = false)
    (ho : isOn S.C s.sc S.frames = true) (hd : clauseDoc S s.sc (.value v) = .ok d) :
    Shows S (step S s (.settle r (.fulfilled v))) r (.value v) d :=
  (settled_shows hC h (o := .fulfilled v) hr hcb (fun _ h => (by cases h)) hi ho hd).1

/-- **await.rejected** (see `settled_shows`). -/
theorem rejected (hC : Calm S) {s : St V} (h : Reachable S s) {r : Nat} {e : V} {d : List (Tree V)}
    (hr : s.current r = true) (hcb : s.hasCallbacks r = true) (hcatch : S.B.hasCatch = true)
    (hi : s.inval = false) (ho : isOn S.C s.sc S.frames = true)
    (hd : clauseDoc S s.sc (.rejected e) = .ok d) :
    Shows S (step S s (.settle r (.rejected e))) r (.rejected e) d :=
  (settled_shows hC h (o := .rejected e) hr hcb (fun _ _ => hcatch) hi ho hd).1

/-- A clause that throws while it is created: the exception is an error of the block, reported like
    a rejection without a catch clause. -/
theorem settled_throws (hC : Calm S) {s : St V} (h : Reachable S s) {r : Nat} {o : Outcome V} {e : V}
    (hr : s.current r = true) (hc : ∀ e, o = .rejected e → S.B.hasCatch = true)
    (hd : clauseDoc S s.sc o.state = .error (.js e)) :
    settleCore S r o s = reportAt S S.frames e { s with settled := r :: s.settled } := by
  have g := reachable_good h
  have j1 := (mark_t (S := S) s r hr).j g.j
  rw [settleCore_select hr hc, select_error (build_error hC j1 (st := o.state) hd)]
  have hl : St.live { s with settled := r :: s.settled } = true := (current_iff.mp hr).1
  show report S e _ = _
  unfold report
  rw [ite_eq_left hl]

/-! ## await.rejected-without-catch -/

/-- The snippet content that a boundary shows for an error: the body of its `failed` snippet, with
    the error and the reset function as arguments. -/
def failedDoc (S : Sys V) (sc : Scope V) (rest : List Frame) (d : SnipDef) (e : V) :
    R V (List (Tree V)) := do
  let site ← siteScope S.C sc rest
  let s ← snippetScope S.C site d [e, S.C.reset]
  render S.P S.C S.fuel s d.body

theorem reportAt_skip : ∀ (inner rest : List Frame) (e : V) (s : St V),
    (∀ f ∈ inner, f.able = false) → reportAt S (inner ++ rest) e s = reportAt S rest e s
  | [], _, _, _, _ => rfl
  | f :: inner, rest, e, s, h => by
    have hf := h f (List.mem_cons_self ..)
    have ih := reportAt_skip inner rest e s (fun f hf => h f (List.mem_cons_of_mem _ hf))
    cases f with
    | bound x b a =>
      cases x with
      | some sid => simp [Frame.able] at hf
      | none => exact (show reportAt S (_ :: (inner ++ rest)) e s = _ from rfl).trans ih
    | _ => exact (show reportAt S (_ :: (inner ++ rest)) e s = _ from rfl).trans ih

/-- The nearest boundary that is able to handle errors takes an error of the block: it destroys its
    content, with the block, and shows its `failed` snippet with the error. -/
theorem reportAt_handled {inner rest : List Frame} {sid : Nat} {b a : List RNode} {d : SnipDef} {e : V}
    {t : List (Tree V)} (s : St V) (hin : ∀ f ∈ inner, f.able = false)
    (hsn : S.P.snip sid = some d) (hd : failedDoc S s.sc rest d e = .ok t) :
    ∃ c, reportAt S (inner ++ .bound (some sid) b a :: rest) e s =
        { s with
          slot := none, gen := s.gen + 1, log := s.log ++ [.handled e]
          status := .failed e sid (some c) rest } ∧ Inst.viewL c = t := by
  rw [reportAt_skip inner _ e s hin]
  unfold failedDoc at hd
  obtain ⟨site, h1, hd⟩ := E.bind_ok hd
  obtain ⟨sc, h2, hd⟩ := E.bind_ok hd
  rw [← mount_view S.P S.C s.gen S.fuel [1]] at hd
  cases hm : mount S.P S.C s.gen S.fuel [1] sc d.body with
  | error x => rw [hm] at hd; cases hd
  | ok c =>
    rw [hm] at hd
    refine ⟨c, ?_, by simpa [Except.map] using hd⟩
    have hf : failedContent S s rest sid e = .ok c := by
      unfold failedContent
      simp only [h1, hsn, h2, hm, bind, Except.bind]
    unfold reportAt
    rw [hf]

theorem settleCore_reject {r : Nat} {e : V} {s : St V} (h : s.current r = true)
    (hc : S.B.hasCatch = false) : settleCore S r (.rejected e) s =
      reportAt S S.frames e { s with settled := r :: s.settled, slot := none } := by
  unfold settleCore
  rw [ite_eq_left h]
  dsimp only
  rw [ite_eq_right (by simp [hc])]
  unfold report
  rw [ite_eq_left (show St.live { s with settled := r :: s.settled, slot := none } = true from
    (current_iff.mp h).1)]

theorem not_live_noTask {s : St V} (h : s.live = false) : NoTask s := by
  intro r _ hc
  rw [(current_iff.mp hc).1] at h; cases h

/-- A settlement whose Flush has nothing to do. -/
theorem settle_quiet {r : Nat} {o : Outcome V} {s s1 : St V} (hr : s.current r = true)
    (hcore : settleCore S r o s = s1) (hn : NoTask s1) (hst : s1.stale = false) :
    settle S r o s = finish (quietJobs s1) := by
  rw [settle_eq r o s hr, hcore, flush_id (s := { s1 with exn := none }) hn rfl hst]
  cases h : s1.exn <;> simp [quietJobs, h]

/-- `rejected_without_catch` for a call of the callback in any state in which the invariants hold. -/
theorem settle_rejects {s : St V} (g : Good S s) {r : Nat} {e : V}
    (hr : s.current r = true) (hc : S.B.hasCatch = false)
    {inner rest : List Frame} {sid : Nat} {b a : List RNode} {d : SnipDef} {t : List (Tree V)}
    (hfr : S.frames = inner ++ .bound (some sid) b a :: rest) (hin : ∀ f ∈ inner, f.able = false)
    (hsn : S.P.snip sid = some d) (hd : failedDoc S s.sc rest d e = .ok t) (hst : s.stale = false) :
    let s' := settle S r (.rejected e) s
    s'.live = false ∧ s'.slot = none ∧ s'.exn = none ∧ s'.log = s.log ++ [.handled e] ∧
      (∃ c, s'.status = .failed e sid (some c) rest) ∧ dom S s' = wrap S s.sc rest (pure t) := by
  obtain ⟨c, hrep, hv⟩ := reportAt_handled (S := S) (b := b) (a := a)
    { s with settled := r :: s.settled, slot := none } hin hsn hd
  have hcore : settleCore S r (.rejected e) s = _ := (settleCore_reject hr hc).trans (hfr ▸ hrep)
  have hseen : s.seen = s.sc := g.j.seen hst
  rw [settle_quiet hr hcore (not_live_noTask rfl) hst, finish_id]
  · refine ⟨rfl, rfl, g.exn, rfl, ⟨c, rfl⟩, ?_⟩
    simp only [dom, quietJobs, Option.getD_some, hv, hseen]
  · exact g.exn

/-- **await.rejected-without-catch**: the thenable of the latest evaluation rejects with `e` while
    the block lives, and the block has no catch clause. The reason is handled by the nearest
    enclosing boundary that is able to handle errors (`inner`: the constructs between it and the
    block, none of which is one): the event is recorded, the block is destroyed, and when the call
    returns the component shows the `failed` snippet of that boundary with `e`, in the place of the
    boundary's content. The hypotheses: the snippet renders without an exception, and no write waits
    for a flush (`rejected_reported` has no such condition). -/
theorem rejected_without_catch {s : St V} (h : Reachable S s) {r : Nat} {e : V}
    (hr : s.current r = true) (hcb : s.hasCallbacks r = true) (hc : S.B.hasCatch = false)
    {inner rest : List Frame} {sid : Nat} {b a : List RNode} {d : SnipDef} {t : List (Tree V)}
    (hfr : S.frames = inner ++ .bound (some sid) b a :: rest) (hin : ∀ f ∈ inner, f.able = false)
    (hsn : S.P.snip sid = some d) (hd : failedDoc S s.sc rest d e = .ok t) (hst : s.stale = false) :
    let s' := step S s (.settle r (.rejected e))
    s'.live = false ∧ s'.slot = none ∧ s'.exn = none ∧ s'.log = s.log ++ [.handled e] ∧
      (∃ c, s'.status = .failed e sid (some c) rest) ∧ dom S s' = wrap S s.sc rest (pure t) := by
  have hstep : step S s (.settle r (.rejected e)) = settle S r (.rejected e) s := by
    unfold step; dsimp only; rw [ite_eq_left hcb]
  rw [hstep]
  exact settle_rejects (reachable_good h) hr hc hfr hin hsn hd hst

/-- **await.rejected-without-catch**, for every state: the reason is reported in the callback, before
    its Flush, whatever writes wait. The nearest boundary takes it, and the event stays. -/
theorem rejected_reported {s : St V} {r : Nat} {e : V}
    (hr : s.current r = true) (hcb : s.hasCallbacks r = true) (hc : S.B.hasCatch = false)
    {inner rest : List Frame} {sid : Nat} {b a : List RNode}
    (hfr : S.frames = inner ++ .bound (some sid) b a :: rest) (hin : ∀ f ∈ inner, f.able = false) :
    (settleCore S r (.rejected e) s).live = false ∧
      .handled e ∈ (step S s (.settle r (.rejected e))).log := by
  have hl := (current_iff.mp hr).1
  have hcore : settleCore S r (.rejected e) s =
      reportAt S (.bound (some sid) b a :: rest) e { s with settled := r :: s.settled, slot := none } := by
    rw [settleCore_reject hr hc, hfr, reportAt_skip inner _ e _ hin]
  have hlog : (settleCore S r (.rejected e) s).live = false ∧
      .handled e ∈ (settleCore S r (.rejected e) s).log := by
    rw [hcore]
    unfold reportAt
    dsimp only
    split
    · exact ⟨rfl, by simp⟩
    · rename_i e2 _
      have q := reportAt_quiet (S := S) rest e2 { s with
        settled := r :: s.settled, slot := none, gen := s.gen + 1, log := s.log ++ [.handled e],
        status := .failed e sid none rest }
      obtain ⟨l, hl', _⟩ := q.log
      refine ⟨?_, by rw [hl']; simp⟩
      cases hx : (reportAt S rest e2 { s with
        settled := r :: s.settled, slot := none, gen := s.gen + 1, log := s.log ++ [.handled e],
        status := .failed e sid none rest }).live with
      | false => rfl
      | true => exact absurd (q.live hx).1 (by simp [St.live])
    · exact ⟨rfl, by simp⟩
  refine ⟨hlog.1, ?_⟩
  have hstep : step S s (.settle r (.rejected e)) = settle S r (.rejected e) s := by
    unfold step; dsimp only; rw [ite_eq_left hcb]
  rw [hstep, settle_eq r _ s hr]
  obtain ⟨l, hl', _⟩ := (((exn_m (settleCore S r (.rejected e) s) none).trans
    (flush_g (S := S) _).m).trans ((exn_m _ _).trans (finish_m _))).log
  rw [hl']
  exact List.mem_append_left _ hlog.2

theorem reportAt_uncaught (e : V) (s : St V) : ∀ (fs : List Frame), (∀ f ∈ fs, f.able = false) →
    reportAt S fs e s = { s with exn := some e } := by
  intro fs h
  have := reportAt_skip (S := S) fs [] e s h
  rw [List.append_nil] at this
  rw [this]; rfl

/-- **await.rejected-without-catch** and **await.missing-clauses** without a boundary that is able to
    handle errors: the callback throws the reason (an unhandled rejection for a promise), after the
    content of the previous branch has been removed; the block lives and shows nothing. -/
theorem rejected_uncaught {s : St V} (h : Reachable S s) {r : Nat} {e : V}
    (hr : s.current r = true) (hcb : s.hasCallbacks r = true) (hc : S.B.hasCatch = false)
    (hin : ∀ f ∈ S.frames, f.able = false) (hst : s.stale = false) :
    let s' := step S s (.settle r (.rejected e))
    s'.live = true ∧ s'.slot = none ∧ s'.log = s.log ++ [.thrown e] ∧
      dom S s' = wrap S s.sc S.frames (pure []) := by
  have g := reachable_good h
  obtain ⟨hl, hlt⟩ := current_iff.mp hr
  have hcore : settleCore S r (.rejected e) s = _ :=
    (settleCore_reject hr hc).trans (reportAt_uncaught e _ _ hin)
  have hstep : step S s (.settle r (.rejected e)) = settle S r (.rejected e) s := by
    unfold step; dsimp only; rw [ite_eq_left hcb]
  have hseen : s.seen = s.sc := g.j.seen hst
  have hn : NoTask { s with settled := r :: s.settled, slot := none, exn := some e } := by
    intro r' _ hc'
    have := (current_iff.mp hc').2
    rw [show St.latest { s with settled := r :: s.settled, slot := none, exn := some e } = some r
      from hlt] at this
    cases this
    exact List.mem_cons_self ..
  rw [hstep, settle_quiet hr hcore hn hst]
  refine ⟨hl, rfl, rfl, ?_⟩
  simp only [finish, quietJobs, dom, live_iff.mp hl, hseen]

/-! ## await.pending -/

/-- **await.pending**: in every reachable state in which no task of the block waits (after every
    flush, `pending_after_flush`, and when the microtasks are done), a block that lives and whose
    latest evaluation gave a thenable that has not called a callback shows the pending fragment, and
    only it. If no write waits for a flush, its content is what the fragment denotes, and it is in
    the DOM of the component. `Clean`: no exception has left the runtime since the latest
    evaluation of the expression (the pending fragment may throw while it is created); exceptions
    before it, such as an earlier rejection that nothing handled, are allowed. -/
theorem pending (hC : Calm S) {s : St V} (h : Reachable S s) (hcl : Clean s) {r : Nat}
    (hr : s.current r = true) (hcb : s.hasCallbacks r = true) (hns : r ∉ s.settled)
    (hj : ∀ r, .check r ∉ s.jobs) :
    ∃ sl, s.slot = some sl ∧ sl.st = .pending ∧ (s.stale = false →
      clauseDoc S s.sc .pending = .ok (Inst.viewL sl.content) ∧
      dom S s = wrap S s.sc S.frames (clauseDoc S s.sc .pending)) := by
  have g := reachable_good h
  rcases g.w hcl r hr ((hasCallbacks_iff s r).mp hcb) hns with ⟨sl, h1, h2⟩ | h1
  · refine ⟨sl, h1, h2, fun hst => ?_⟩
    have hd := g.d hC sl h1 hcl hst
    rw [h2] at hd
    refine ⟨hd, ?_⟩
    rw [hd]
    exact dom_live (current_iff.mp hr).1 h1 (g.j.seen hst)
  · exact absurd h1 (hj r)

theorem runChecks_stale (s : St V) : (runChecks S s).stale = s.stale := by
  rw [runChecks_eq]
  have : ∀ (js : List (Job V)) (s : St V), (js.foldl (checkJob S) s).stale = s.stale := by
    intro js
    induction js with
    | nil => intro s; rfl
    | cons j js ih =>
      intro s
      refine (ih _).trans ?_
      cases j with
      | check r => exact doCheck_stale r s
      | react r o => rfl
      | flush => rfl
  exact this _ _
where
  select_stale (r : Nat) (st : AwaitState V) (s : St V) : (select S r st s).stale = s.stale := by
    rcases select_cases (S := S) s r st with ⟨c, _, he⟩ | ⟨_, q⟩
    · rw [he]; rfl
    · exact q.stale
  doCheck_stale (r : Nat) (s : St V) : (doCheck S r s).stale = s.stale := by
    unfold doCheck
    split
    · exact select_stale _ _ _
    · rfl

theorem settleCore_stale (r : Nat) (o : Outcome V) (s : St V) :
    (settleCore S r o s).stale = s.stale := by
  unfold settleCore
  split
  · cases o with
    | fulfilled v => exact runChecks_stale.select_stale _ _ _
    | rejected e =>
      dsimp only
      split
      · exact runChecks_stale.select_stale _ _ _
      · exact (report_quiet e _).stale
  · rfl

theorem runActs_stale (r : Nat) : ∀ (as : List (Act V)) (s : St V), (runActs S r as s).stale = s.stale
  | [], _ => rfl
  | .settle o :: as, s => by
    unfold runActs
    dsimp only
    split
    · exact settleCore_stale r o s
    · exact (runActs_stale r as _).trans (settleCore_stale r o s)
  | .throws e :: _, s => (report_quiet e s).stale

theorem runBlock_stale (hyd : Bool) (s : St V) : (runBlock S hyd s).stale = s.stale := by
  rw [runBlock_eq]
  split
  · exact (failWith_quiet _ s).stale
  · rename_i v _
    split
    · exact (failWith_quiet _ (ran s v)).stale
    · exact runChecks_stale.select_stale _ _ (ran s v)
    · rw [runThenable_eq]
      have ha : (acted S s v).stale = s.stale := runActs_stale _ _ _
      obtain ⟨js, rs, hreg⟩ := register_eq (S := S) s.next v (acted S s v)
      split
      · exact ha
      · split
        · refine (runChecks_stale.doCheck_stale _ _).trans ?_
          rw [hreg]; exact ha
        · rw [hreg]; exact ha

theorem refresh_stale (s : St V) : (refresh S s).stale = s.stale := by
  rcases refresh_cases (S := S) s with ⟨_, h⟩ | ⟨sl, hsl, ⟨c, hb, h⟩ | ⟨e, _, h⟩⟩ <;> rw [h]
  exact (failWith_quiet e s).stale

theorem runEffects_not_stale (s : St V) : (runEffects S s).stale = false := by
  cases hst : s.stale with
  | false => rw [runEffects_stale hst]; exact hst
  | true =>
    rw [runEffects_eq s hst]
    split
    · split
      · unfold liveEffects
        have h1 : (if s.inval then runBlock S false (flushing s) else flushing s).stale = false := by
          split
          · exact runBlock_stale _ _
          · rfl
        generalize (if s.inval then runBlock S false (flushing s) else flushing s) = s1 at h1 ⊢
        dsimp only
        split
        · exact h1
        · rw [refresh_stale]; exact h1
      · rfl
    · split
      · unfold refreshFailed
        split
        · split
          · rfl
          · exact (reportAt_quiet _ _ _).stale
          · rfl
        · rfl
      · rfl
    · split
      · unfold create
        dsimp only
        split <;> exact runBlock_stale _ _
      · rfl
    · rfl

/-- After a flush that did not throw no write waits. -/
theorem flush_not_stale (s : St V) (h : (flush S s).exn = none) : (flush S s).stale = false := by
  unfold flush at h ⊢
  dsimp only at h ⊢
  split
  · rename_i h1
    rw [ite_eq_left h1] at h
    rw [h] at h1; cases h1
  · split
    · exact runEffects_not_stale _
    · rw [runChecks_stale]; exact runEffects_not_stale _

/-- **await.pending** at the end of a flush: whatever state the flush started from, and also when
    the block ran in it, a block that lives after it and whose thenable has not called a callback
    shows the pending fragment in the DOM of the component. -/
theorem pending_after_flush (hC : Calm S) {s : St V} (h : Reachable S s)
    (hcl : Clean (step S s .flush)) {r : Nat} (hr : (step S s .flush).current r = true)
    (hcb : (step S s .flush).hasCallbacks r = true) (hns : r ∉ (step S s .flush).settled) :
    ∃ sl, (step S s .flush).slot = some sl ∧ sl.st = .pending ∧
      clauseDoc S (step S s .flush).sc .pending = .ok (Inst.viewL sl.content) ∧
      dom S (step S s .flush) =
        wrap S (step S s .flush).sc S.frames (clauseDoc S (step S s .flush).sc .pending) := by
  have hf : step S s .flush = flush S s ∧ Clean (flush S s) := finish_clean hcl
  have h' : Reachable S (step S s .flush) := h.exec [.flush]
  obtain ⟨sl, h1, h2, h3⟩ := pending hC h' hcl hr hcb hns
    (by rw [hf.1]; exact flush_no_check s hf.2.1)
  exact ⟨sl, h1, h2, h3 (by rw [hf.1]; exact flush_not_stale s hf.2.1)⟩

/-! ## await.non-thenable and await.sync-settle -/

/-- The states that a run selects at once: `v`, the value of the expression, is not a thenable
    (await.non-thenable), or its method `then` calls a callback (await.sync-settle). -/
inductive Immediate (S : Sys V) (v : V) : AwaitState V → Prop
  | value : isThenable S.C S.T v = .ok false → Immediate S v (.value v)
  | settled {o : Outcome V} : isThenable S.C S.T v = .ok true → S.T.acts v = [.settle o] →
      (∀ e, o = .rejected e → S.B.hasCatch = true) → Immediate S v o.state

/-- The value of the expression of the block for the state `sc` of the component. -/
def input (S : Sys V) (sc : Scope V) : R V V := do S.C.eval (← siteScope S.C sc S.frames) S.B.e

/-- The events of a run whose value selects a branch at once: the evaluation, the call of `then` for
    a thenable, and the creation of the clause, unless the slot shows it already. -/
def runLog (S : Sys V) (s : St V) (v : V) (b : Nat) : List (Ev V) :=
  [.ran s.next v] ++ (if thenable S v then [.callThen s.next v] else []) ++
    (if showsBranch s b then [] else [.enter s.next b])

/-- A run whose value selects a branch at once shows it when the block effect returns, also during
    hydration (await.non-thenable, await.sync-settle). -/
theorem runBlock_shows (hC : Calm S) (hyd : Bool) {s : St V} (j : J S s) (hl : s.live = true)
    (he : s.exn = none) {v : V} {st : AwaitState V} {d : List (Tree V)} (hv : input S s.sc = .ok v)
    (him : Immediate S v st) (hd : clauseDoc S s.sc st = .ok d) :
    ∃ s' c, runBlock S hyd s = s' ∧ s'.live = true ∧ s'.latest = some s.next ∧
      s'.slot = some ⟨s.next, st, c⟩ ∧ Inst.viewL c = d ∧ s'.exn = none ∧ s'.sc = s.sc ∧
      s'.seen = s.seen ∧ s'.stale = s.stale ∧ s'.inval = s.inval ∧
      s'.log = s.log ++ runLog S s v st.branch ∧
      (∀ r, .check r ∈ s'.jobs → .check r ∈ s.jobs ∨ (r = s.next ∧ r ∈ s'.settled)) := by
  have hrun : runBlock S hyd s = match isThenable S.C S.T v with
        | .error e => failWith S e (ran s v)
        | .ok false => select S s.next (.value v) (ran s v)
        | .ok true => runThenable S hyd s.next v (ran s v) := by
    rw [runBlock_eq, show (do S.C.eval (← siteScope S.C s.sc S.frames) S.B.e : R V V) = _ from hv]
    rfl
  cases him with
  | value ht =>
    have htf : thenable S v = false := by simp [thenable, ht]
    have j1 := (ran_t s v htf).j j
    obtain ⟨c, hb⟩ := build_isOk hC j1 (st := .value v) hd
    have hvc := ((build_ok j1 hb).2 hC).2
    rw [show (ran s v).sc = s.sc from rfl, hd] at hvc
    refine ⟨_, c, rfl, ?_⟩
    rw [hrun, ht]
    dsimp only
    rw [select_ok hb]
    refine ⟨hl, rfl, rfl, by cases hvc; rfl, he, rfl, rfl, rfl, rfl, ?_, fun r h => .inl h⟩
    simp [selected, runLog, htf, ran, showsBranch]
    rfl
  | @settled o ht hacts hcatch =>
    have htt : thenable S v = true := by simp [thenable, ht]
    have j1 : J S (called s v) := (called_t s v htt).j j
    have hcur : (called s v).current s.next = true := current_iff.mpr ⟨hl, rfl⟩
    obtain ⟨c, hcore, hvc⟩ := settleCore_shows hC j1 hcur hcatch hd
    have hact : acted S s v = selected { called s v with settled := s.next :: s.settled } s.next o.state c := by
      unfold acted
      rw [hacts]
      unfold runActs
      dsimp only
      rw [hcore]
      rw [ite_eq_right (by simp [selected, called, ran, he])]
      rfl
    obtain ⟨js, rs, hreg⟩ := register_eq (S := S) s.next v (acted S s v)
    have hnc : ∀ r, .check r ∉ js := by
      intro r hr
      have h2 : ∀ j ∈ js, ∃ r o, j = Job.react r o := by
        have := hreg
        unfold register at this
        split at this
        · have := congrArg St.jobs this
          simp at this
          simp [this]
        · split at this
          · have := congrArg St.jobs this
            simp at this
            intro j hj; rw [← this] at hj
            simp at hj
            exact ⟨_, _, hj⟩
          · have := congrArg St.jobs this
            simp at this
            simp [this]
      obtain ⟨_, _, h⟩ := h2 _ hr
      cases h
    refine ⟨_, c, rfl, ?_⟩
    rw [hrun, ht]
    dsimp only
    rw [runThenable_eq, ite_eq_right (by rw [hact]; simp [selected, called, ran, he, St.live, live_iff.mp hl])]
    have hset : s.next ∈ (register S s.next v (acted S s v)).settled := by
      rw [hreg, hact]; exact List.mem_cons_self ..
    rw [doCheck_id (fun _ => hset), hreg, hact]
    have hlog : (selected { called s v with settled := s.next :: s.settled } s.next o.state c).log =
        s.log ++ runLog S s v o.state.branch := by
      simp [selected, runLog, htt, called, ran, showsBranch]
      rfl
    cases hyd with
    | true =>
      simp only [↓reduceIte]
      refine ⟨hl, rfl, rfl, hvc, he, rfl, rfl, rfl, rfl, hlog, fun r h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact .inl h
      · exact absurd h (hnc r)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hl, rfl, rfl, hvc, he, rfl, rfl, rfl, rfl, hlog, fun r h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact absurd h (hnc r)
      · simp only [List.mem_singleton, Job.check.injEq] at h
        subst h
        exact .inr ⟨rfl, List.mem_cons_self ..⟩

/-- **await.non-thenable**, **await.sync-settle** when the component is created: when `mount` (or
    `hydrate`) returns, the block shows the clause (`Immediate`), in the DOM of the component; the
    pending fragment and the other clause were not created. -/
theorem start_shows (hC : Calm S) (hyd : Bool) (ps : List (Nat × Outcome V)) (sc : Scope V) {v : V}
    {st : AwaitState V} {d : List (Tree V)} (ho : isOn S.C sc S.frames = true)
    (hv : input S sc = .ok v) (him : Immediate S v st) (hd : clauseDoc S sc st = .ok d) :
    Shows S (start S hyd ps sc) 0 st d ∧ (start S hyd ps sc).sc = sc ∧
      (start S hyd ps sc).log = [.ran 0 v] ++ (if thenable S v then [.callThen 0 v] else []) ++
        [.enter 0 st.branch] := by
  have g := init_good (S := S) sc ps
  have j1 := (open_t (S := S) { init sc with proms := ps } ho).j g.j
  obtain ⟨s', c, h1, h2, h3, h4, h5, h6, h7, h8, _, _, h11, _⟩ :=
    runBlock_shows hC hyd j1 rfl rfl hv him hd
  have hs : start S hyd ps sc = s' := by
    unfold start
    rw [ite_eq_left ho]
    unfold create
    rw [h1]
    dsimp only
    rw [h6]
    exact finish_id h6
  rw [hs]
  refine ⟨⟨h2, h3, ⟨c, h4, h5⟩, ?_, h6⟩, h7, by rw [h11]; rfl⟩
  rw [← h5]
  exact dom_live h2 h4 (by rw [h8, h7]; rfl)

/-- `flush_reruns_shows` for any state in which the invariants hold. -/
theorem flush_reruns_good (hC : Calm S) {s : St V} (g : Good S s) {v : V} {st : AwaitState V}
    {d : List (Tree V)} (hl : s.live = true) (hi : s.inval = true) (hj : ∀ r, .check r ∉ s.jobs)
    (ho : isOn S.C s.sc S.frames = true) (hv : input S s.sc = .ok v) (him : Immediate S v st)
    (hd : clauseDoc S s.sc st = .ok d) :
    Shows S (step S s .flush) s.next st d ∧ (step S s .flush).sc = s.sc ∧
      (step S s .flush).log = s.log ++ runLog S s v st.branch := by
  have hst := g.j.inval hi
  have hno : NoTask s := fun r hr => absurd hr (hj r)
  have hjobs : quietJobs s = s := by
    unfold quietJobs
    rw [List.filter_eq_self.mpr]
    intro j hj'
    cases j with
    | check r => exact absurd hj' (hj r)
    | _ => rfl
  have j0 : J S (flushing s) := flushing_j s g.j (fun _ => ho)
  obtain ⟨s', c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    runBlock_shows hC false (s := flushing s) j0 hl g.exn hv him hd
  have j' : J S s' := h1 ▸ (runBlock_t false (flushing s) hl).j j0
  -- the effects of the content
  obtain ⟨c', hc'⟩ := build_isOk hC j' (st := st) (by rw [h7]; exact hd)
  have hvc : Inst.viewL c' = d := by
    have := ((build_ok j' hc').2 hC).2
    rw [h7, show (flushing s).sc = s.sc from rfl, hd] at this
    cases this; rfl
  have href : refresh S s' = { s' with slot := some ⟨s.next, st, c'⟩, gen := s'.gen + 1 } := by
    rcases refresh_cases (S := S) s' with ⟨h0, _⟩ | ⟨sl', hsl', h⟩
    · rw [h4] at h0; cases h0
    · rw [h4] at hsl'
      cases hsl'
      rcases h with ⟨c'', hc'', h⟩ | ⟨e, he', _⟩
      · rw [hc'] at hc''; cases hc''; exact h
      · rw [hc'] at he'; cases he'
  have heff : runEffects S s = { s' with slot := some ⟨s.next, st, c'⟩, gen := s'.gen + 1 } := by
    rw [runEffects_eq s hst, live_iff.mp hl]
    dsimp only
    rw [ite_eq_left ho]
    unfold liveEffects
    rw [hi]
    simp only [↓reduceIte]
    rw [h1, ite_eq_right (by simp [h6, h2]), href]
  have hno' : NoTask ({ s' with slot := some ⟨s.next, st, c'⟩, gen := s'.gen + 1 } : St V) := by
    intro r hr _
    rcases h12 r hr with h | ⟨_, h⟩
    · exact absurd h (hj r)
    · exact h
  have hfl : step S s .flush =
      quietJobs { s' with slot := some ⟨s.next, st, c'⟩, gen := s'.gen + 1 } := by
    show finish (flush S s) = _
    have : flush S s = quietJobs { s' with slot := some ⟨s.next, st, c'⟩, gen := s'.gen + 1 } := by
      unfold flush
      dsimp only
      rw [runChecks_id hno, hjobs, g.exn, heff]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [h6]
      exact runChecks_id hno'
    rw [this]
    exact finish_id h6
  rw [hfl]
  refine ⟨⟨h2, h3, ⟨c', rfl, hvc⟩, ?_, h6⟩, h7, h11⟩
  rw [← hvc]
  refine dom_live (sl := ⟨s.next, st, c'⟩) h2 rfl ?_
  show s'.seen = s'.sc
  rw [h8, h7]; rfl

/-- **await.non-thenable**, **await.sync-settle** when the block runs again: in the flush after a
    write to a value of the expression, the block shows the clause (`Immediate`), and the DOM of the
    component has it together with every other change of the flush (`wrap` of the same state `s.sc`);
    the pending fragment and the other clause are not created in the flush. The hypothesis on
    `s.jobs` holds after every flush (`flush_no_check`). -/
theorem flush_reruns_shows (hC : Calm S) {s : St V} (h : Reachable S s) {v : V} {st : AwaitState V}
    {d : List (Tree V)} (hl : s.live = true) (hi : s.inval = true) (hj : ∀ r, .check r ∉ s.jobs)
    (ho : isOn S.C s.sc S.frames = true) (hv : input S s.sc = .ok v) (him : Immediate S v st)
    (hd : clauseDoc S s.sc st = .ok d) :
    Shows S (step S s .flush) s.next st d ∧ (step S s .flush).sc = s.sc ∧
      (step S s .flush).log = s.log ++ runLog S s v st.branch :=
  flush_reruns_good hC (reachable_good h) hl hi hj ho hv him hd

/-! ## await.missing-clauses -/

/-- A state whose clause is absent, that is, an empty fragment without a pattern. -/
def Absent (B : Block) : AwaitState V → Prop
  | .pending => B.pend = []
  | .value _ => B.thenBody = [] ∧ B.thenPat = none
  | .rejected _ => B.catchBody = [] ∧ B.catchPat = none

/-- **await.missing-clauses**: the clause of a state that the block does not have denotes nothing. -/
theorem absent_doc {sc : Scope V} {st : AwaitState V} (h : Absent S.B st) (hf : S.fuel ≠ 0)
    {site : Scope V} (hs : siteScope S.C sc S.frames = .ok site) :
    clauseDoc S sc st = .ok [] := by
  have h1 : clauseScope S site st = .ok site := by
    cases st with
    | pending => rfl
    | value w => simp only [clauseScope, h.2]; rfl
    | rejected w => simp only [clauseScope, h.2]; rfl
  have h2 : S.B.body st = [] := by
    cases st with
    | pending => exact h
    | value w => exact h.1
    | rejected w => exact h.1
  unfold clauseDoc
  simp only [hs, h1, h2, bind, Except.bind]
  cases hn : S.fuel with
  | zero => exact absurd hn hf
  | succ n => rfl

/-- **await.missing-clauses**: when the block shows a state whose clause is absent (`fulfilled`,
    `start_shows`, `flush_reruns_shows` with `absent_doc`), its slot has no content and the DOM of the
    component has nothing in the place of the block: the content of the previous branch is gone. A
    rejection without a catch clause is `rejected_uncaught` and `rejected_without_catch`. -/
theorem missing_shows {s : St V} {r : Nat} {st : AwaitState V} {d : List (Tree V)}
    (h : Shows S s r st d) (hd : clauseDoc S s.sc st = .ok d) (ha : Absent S.B st)
    (hf : S.fuel ≠ 0) {site : Scope V} (hs : siteScope S.C s.sc S.frames = .ok site) :
    dom S s = wrap S s.sc S.frames (pure []) := by
  rw [absent_doc ha hf hs] at hd
  cases hd
  exact h.dom

/-- **await.missing-clauses** for the pending state, after a flush. -/
theorem missing_pending (hC : Calm S) {s : St V} (h : Reachable S s)
    (hcl : Clean (step S s .flush)) {r : Nat} (hr : (step S s .flush).current r = true)
    (hcb : (step S s .flush).hasCallbacks r = true) (hns : r ∉ (step S s .flush).settled)
    (ha : S.B.pend = []) (hf : S.fuel ≠ 0) {site : Scope V}
    (hs : siteScope S.C (step S s .flush).sc S.frames = .ok site) :
    dom S (step S s .flush) = wrap S (step S s .flush).sc S.frames (pure []) := by
  obtain ⟨_, _, _, _, h4⟩ := pending_after_flush hC h hcl hr hcb hns
  rw [h4, absent_doc (st := .pending) ha hf hs]
  rfl

/-- **await.missing-clauses** for a settlement: the then clause that the block does not have. -/
theorem missing_then (hC : Calm S) {s : St V} (h : Reachable S s) {r : Nat} {v : V}
    (hr : s.current r = true) (hcb : s.hasCallbacks r = true) (hi : s.inval = false)
    (ho : isOn S.C s.sc S.frames = true) (ha : S.B.thenBody = []) (hp : S.B.thenPat = none)
    (hf : S.fuel ≠ 0) {site : Scope V} (hs : siteScope S.C s.sc S.frames = .ok site) :
    dom S (step S s (.settle r (.fulfilled v))) = wrap S s.sc S.frames (pure []) := by
  have hd := absent_doc (S := S) (st := .value v) ⟨ha, hp⟩ hf hs
  obtain ⟨h1, h2, _⟩ := settled_shows hC h (o := .fulfilled v) hr hcb (fun _ h => (by cases h)) hi ho hd
  rw [h1.dom, h2]

end SvelteRender.Pkg09ControlFlow09
