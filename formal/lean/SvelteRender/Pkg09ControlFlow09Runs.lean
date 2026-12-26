/-
  Annex D.6 (SvelteRender), work package 09-control-flow-09: the requirements of the await block
  where `Pkg09ControlFlow09Reqs.lean` has other premises: the reaction of a promise, a block that a
  flush creates, a flush in which a task still waits, and a thenable that rejects within `then` when
  the block has no catch clause.
-/
import SvelteRender.Pkg09ControlFlow09Sync

namespace SvelteRender.Pkg09ControlFlow09

open SvelteCore SvelteRender

set_option autoImplicit false

variable {V : Type} {S : Sys V}

/-! ## Promises -/

/-- Taking a reaction or a flush from the queue keeps the invariants. -/
theorem good_tail {s : St V} (g : Good S s) {r : Nat} {o : Outcome V} {js : List (Job V)}
    (hj : s.jobs = .react r o :: js) : Good S { s with jobs := js } := by
  have h := jobs_t (S := S) s js s.proms s.regs
  refine ⟨h.j g.j, h.keep rfl g.j g.d, ?_, g.exn⟩
  have w := g.w
  rw [hj] at w
  exact fun a b c d e => (w a b c d e).imp id (by simp)

theorem step_react {s : St V} {r : Nat} {o : Outcome V} {js : List (Job V)}
    (hj : s.jobs = .react r o :: js) : step S s .job = settle S r o { s with jobs := js } := by
  unfold step
  dsimp only
  rw [hj]

/-- **await.fulfilled**, **await.rejected** for a promise: when the microtask of its reaction has
    run, the block shows the clause, in the DOM of the component. The hypotheses are those of
    `settled_shows`. -/
theorem reaction_shows (hC : Calm S) {s : St V} (h : Reachable S s) {r : Nat} {o : Outcome V}
    {js : List (Job V)} {d : List (Tree V)} (hj : s.jobs = .react r o :: js)
    (hr : s.current r = true) (hc : ∀ e, o = .rejected e → S.B.hasCatch = true)
    (hi : s.inval = false) (ho : isOn S.C s.sc S.frames = true)
    (hd : clauseDoc S s.sc o.state = .ok d) :
    Shows S (step S s .job) r o.state d ∧ (step S s .job).sc = s.sc ∧
      (step S s .job).log =
        s.log ++ (if showsBranch s o.state.branch then [] else [.enter r o.state.branch]) := by
  rw [step_react hj]
  obtain ⟨h1, h2, _, h4⟩ :=
    settle_shows hC (good_tail (reachable_good h) hj) (r := r) (o := o) hr hc hi ho hd
  exact ⟨h1, h2, h4⟩

/-- **await.rejected-without-catch** for a promise: when the microtask of its reaction has run, the
    nearest boundary that is able to handle errors shows its `failed` snippet with the reason. -/
theorem reaction_rejects {s : St V} (h : Reachable S s) {r : Nat} {e : V} {js : List (Job V)}
    (hj : s.jobs = .react r (.rejected e) :: js) (hr : s.current r = true)
    (hc : S.B.hasCatch = false) {inner rest : List Frame} {sid : Nat} {b a : List RNode}
    {d : SnipDef} {t : List (Tree V)} (hfr : S.frames = inner ++ .bound (some sid) b a :: rest)
    (hin : ∀ f ∈ inner, f.able = false) (hsn : S.P.snip sid = some d)
    (hd : failedDoc S s.sc rest d e = .ok t) (hst : s.stale = false) :
    (step S s .job).live = false ∧ (step S s .job).log = s.log ++ [.handled e] ∧
      dom S (step S s .job) = wrap S s.sc rest (pure t) := by
  rw [step_react hj]
  obtain ⟨h1, _, _, h4, _, h6⟩ :=
    settle_rejects (good_tail (reachable_good h) hj) (r := r) hr hc hfr hin hsn hd hst
  exact ⟨h1, h4, h6⟩

/-! ## Flushes -/

theorem runChecks_none (s : St V) (r : Nat) : .check r ∉ (runChecks S s).jobs := by
  rw [runChecks_jobs]; simp [Job.isCheck]

/-- A flush is the flush of the state after the waiting tasks. -/
theorem flush_after_checks (s : St V) :
    flush S s = flush S (runChecks S s) := by
  have hj : quietJobs (runChecks S s) = runChecks S s := by
    unfold quietJobs
    rw [filter_check (runChecks_none s)]
  have h2 : runChecks S (runChecks S s) = runChecks S s := by
    rw [runChecks_id (fun r hr => absurd hr (runChecks_none s r)), hj]
  conv => rhs; unfold flush
  dsimp only
  rw [h2]
  rfl

theorem runChecks_sc (s : St V) : (runChecks S s).sc = s.sc ∧ (runChecks S s).inval = s.inval := by
  have hd : ∀ (r : Nat) (s : St V), (doCheck S r s).sc = s.sc ∧ (doCheck S r s).inval = s.inval := by
    intro r s
    unfold doCheck
    split
    · rcases select_cases (S := S) s r .pending with ⟨c, _, he⟩ | ⟨_, q⟩
      · rw [he]; exact ⟨rfl, rfl⟩
      · exact ⟨q.sc, q.inval⟩
    · exact ⟨rfl, rfl⟩
  have hf : ∀ (js : List (Job V)) (s : St V), (js.foldl (checkJob S) s).sc = s.sc ∧
      (js.foldl (checkJob S) s).inval = s.inval := by
    intro js
    induction js with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons j js ih =>
      intro s
      have h1 := ih (checkJob S s j)
      have h2 : (checkJob S s j).sc = s.sc ∧ (checkJob S s j).inval = s.inval := by
        cases j <;> first | exact hd _ s | exact ⟨rfl, rfl⟩
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  rw [runChecks_eq]
  exact hf _ _

/-- **await.non-thenable**, **await.sync-settle** when the block runs again, for every reachable
    state, also when the task of an earlier run still waits (a write directly after `mount`): the
    waiting tasks run first (`runChecks`), and for the new run nothing but the clause is created. The
    hypotheses `hx` and `hl` say that these tasks did not throw. -/
theorem flush_tasks_shows (hC : Calm S) {s : St V} (h : Reachable S s) {v : V} {st : AwaitState V}
    {d : List (Tree V)} (hx : (runChecks S s).exn = none) (hl : (runChecks S s).live = true)
    (hi : s.inval = true) (ho : isOn S.C s.sc S.frames = true) (hv : input S s.sc = .ok v)
    (him : Immediate S v st) (hd : clauseDoc S s.sc st = .ok d) :
    Shows S (step S s .flush) (runChecks S s).next st d ∧ (step S s .flush).sc = s.sc ∧
      (step S s .flush).log =
        (runChecks S s).log ++ runLog S (runChecks S s) v st.branch := by
  have g := reachable_good h
  obtain ⟨j, dd, w⟩ := (runChecks_g (S := S) s).good g.j g.w (.inl g.d)
  obtain ⟨e1, e2⟩ := runChecks_sc (S := S) s
  have hs : step S s .flush = step S (runChecks S s) .flush := by
    show finish (flush S s) = finish (flush S (runChecks S s))
    rw [flush_after_checks s]
  rw [hs]
  have := flush_reruns_good hC (s := runChecks S s) ⟨j, dd, w, hx⟩ hl (e2.trans hi)
    (runChecks_none s) (by rw [e1]; exact ho) (by rw [e1]; exact hv) him (by rw [e1]; exact hd)
  rw [e1] at this
  exact this

/-- A creation whose first run does not throw. -/
theorem create_ok {hyd : Bool} {s s' : St V}
    (h : runBlock S hyd { s with status := .live, slot := none, latest := none } = s')
    (he : s'.exn = none) : create S hyd s = s' := by
  subst h
  unfold create
  exact ite_eq_right (by rw [he]; simp)

/-- The state in which a flush creates the block. -/
def opening (s : St V) : St V :=
  { flushing (quietJobs s) with status := .live, slot := none, latest := none }

theorem opening_j {s : St V} (j : J S s) (hoff : s.live = false)
    (ho : isOn S.C s.sc S.frames = true) : J S (opening s) := by
  have j0 : J S (quietJobs s) :=
    ⟨j.ran, j.latest, j.settled, j.calls, j.content, j.dead, j.seen, j.inval, j.on⟩
  exact (open_t (S := S) (flushing (quietJobs s)) ho).j
    (flushing_j _ j0 (fun h => by rw [show (quietJobs s).live = false from hoff] at h; cases h))

/-- The flush in which the if blocks around the block show it again. -/
theorem flush_opens {s : St V} (g : Good S s) (hoff : s.status = .off) (hst : s.stale = true)
    (ho : isOn S.C s.sc S.frames = true) :
    flush S s = if (create S false (flushing (quietJobs s))).exn.isSome then
        create S false (flushing (quietJobs s))
      else runChecks S (create S false (flushing (quietJobs s))) := by
  have hl : s.live = false := by simp [St.live, hoff]
  have heff : runEffects S (quietJobs s) = create S false (flushing (quietJobs s)) := by
    rw [runEffects_eq (quietJobs s) hst, show (quietJobs s).status = .off from hoff]
    dsimp only
    rw [ite_eq_left (show isOn S.C (quietJobs s).sc S.frames = true from ho)]
  unfold flush
  dsimp only
  rw [runChecks_id (not_live_noTask hl), show (quietJobs s).exn = none from g.exn, heff]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

/-- **await.non-thenable**, **await.sync-settle** when a flush creates the block, because the if
    blocks around it show it again: at the end of the flush the block shows the clause
    (`Immediate`), in the DOM of the component; the pending fragment and the other clause were not
    created. -/
theorem flush_creates_shows (hC : Calm S) {s : St V} (h : Reachable S s) {v : V} {st : AwaitState V}
    {d : List (Tree V)} (hoff : s.status = .off) (hst : s.stale = true)
    (ho : isOn S.C s.sc S.frames = true) (hv : input S s.sc = .ok v) (him : Immediate S v st)
    (hd : clauseDoc S s.sc st = .ok d) :
    Shows S (step S s .flush) s.next st d ∧ (step S s .flush).sc = s.sc ∧
      (step S s .flush).log = s.log ++ ([.ran s.next v] ++
        (if thenable S v then [.callThen s.next v] else []) ++ [.enter s.next st.branch]) := by
  have g := reachable_good h
  have hl : s.live = false := by simp [St.live, hoff]
  obtain ⟨s', c, h1, h2, h3, h4, h5, h6, h7, h8, _, _, h11, h12⟩ :=
    runBlock_shows hC false (s := opening s) (opening_j g.j hl ho) rfl g.exn hv him hd
  have hcr : create S false (flushing (quietJobs s)) = s' := create_ok h1 h6
  have hno : NoTask s' := by
    intro r hr _
    rcases h12 r hr with h | ⟨_, h⟩
    · simp [opening, flushing, quietJobs, Job.isCheck] at h
    · exact h
  have hfl : step S s .flush = quietJobs s' := by
    show finish (flush S s) = _
    rw [flush_opens g hoff hst ho, hcr, h6]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [runChecks_id hno]
    exact finish_id h6
  rw [hfl]
  refine ⟨⟨h2, h3, ⟨c, h4, h5⟩, ?_, h6⟩, h7, h11⟩
  rw [← h5]
  refine dom_live (s := quietJobs s') h2 h4 ?_
  show s'.seen = s'.sc
  rw [h8, h7]; rfl

/-! ## A rejection within `then` without a catch clause -/

/-- The run of a block without a catch clause whose thenable calls `onRejected` within `then`, up
    to the report of the reason. -/
theorem runBlock_reject (hyd : Bool) {s : St V} (hl : s.live = true) {v e : V}
    (hv : input S s.sc = .ok v) (ht : isThenable S.C S.T v = .ok true)
    (ha : S.T.acts v = [.settle (.rejected e)]) (hc : S.B.hasCatch = false) :
    runBlock S hyd s = reportAt S S.frames e
      { called s v with settled := s.next :: s.settled, slot := none } := by
  have hcur : (called s v).current s.next = true := current_iff.mpr ⟨hl, rfl⟩
  have hact : acted S s v = reportAt S S.frames e
      { called s v with settled := s.next :: s.settled, slot := none } := by
    unfold acted
    rw [ha]
    unfold runActs
    dsimp only
    rw [settleCore_reject hcur hc]
    split <;> rfl
  rw [runBlock_eq, show (do S.C.eval (← siteScope S.C s.sc S.frames) S.B.e : R V V) = _ from hv]
  dsimp only
  rw [ht]
  dsimp only
  rw [runThenable_eq, hact]
  refine ite_eq_left ?_
  rcases reportAt_ne (S := S) S.frames e
    { called s v with settled := s.next :: s.settled, slot := none } hl with h | h
  · rw [h]; simp
  · rw [h]; rfl

/-- The same with a boundary that is able to handle errors. -/
theorem runBlock_reject_handled (hyd : Bool) {s : St V} (hl : s.live = true) {v e : V}
    (hv : input S s.sc = .ok v) (ht : isThenable S.C S.T v = .ok true)
    (ha : S.T.acts v = [.settle (.rejected e)]) (hc : S.B.hasCatch = false)
    {inner rest : List Frame} {sid : Nat} {b a : List RNode} {d : SnipDef} {t : List (Tree V)}
    (hfr : S.frames = inner ++ .bound (some sid) b a :: rest) (hin : ∀ f ∈ inner, f.able = false)
    (hsn : S.P.snip sid = some d) (hd : failedDoc S s.sc rest d e = .ok t) :
    ∃ c, runBlock S hyd s = { called s v with
        settled := s.next :: s.settled, slot := none, gen := s.gen + 1
        log := s.log ++ [.ran s.next v, .callThen s.next v, .handled e]
        status := .failed e sid (some c) rest } ∧ Inst.viewL c = t := by
  obtain ⟨c, h1, h2⟩ := reportAt_handled (S := S) (b := b) (a := a)
    { called s v with settled := s.next :: s.settled, slot := none } hin hsn hd
  refine ⟨c, ?_, h2⟩
  rw [runBlock_reject hyd hl hv ht ha hc, hfr, h1]
  simp [called, ran]

/-- **await.rejected-without-catch**, for a thenable that rejects within `then` while the component
    is created: when `mount` (or `hydrate`) returns, the nearest boundary that is able to handle
    errors shows its `failed` snippet with the reason; no clause was created. -/
theorem start_rejects (hyd : Bool) (ps : List (Nat × Outcome V)) (sc : Scope V) {v e : V}
    (ho : isOn S.C sc S.frames = true) (hv : input S sc = .ok v)
    (ht : isThenable S.C S.T v = .ok true) (ha : S.T.acts v = [.settle (.rejected e)])
    (hc : S.B.hasCatch = false) {inner rest : List Frame} {sid : Nat} {b a : List RNode}
    {d : SnipDef} {t : List (Tree V)} (hfr : S.frames = inner ++ .bound (some sid) b a :: rest)
    (hin : ∀ f ∈ inner, f.able = false) (hsn : S.P.snip sid = some d)
    (hd : failedDoc S sc rest d e = .ok t) :
    (start S hyd ps sc).live = false ∧
      (start S hyd ps sc).log = [.ran 0 v, .callThen 0 v, .handled e] ∧
      dom S (start S hyd ps sc) = wrap S sc rest (pure t) := by
  obtain ⟨c, h1, h2⟩ := runBlock_reject_handled (S := S) hyd (b := b) (a := a)
    (s := { init sc with proms := ps, status := .live, slot := none, latest := none })
    rfl hv ht ha hc hfr hin hsn hd
  unfold start
  rw [ite_eq_left ho]
  unfold create
  dsimp only
  rw [show runBlock S hyd _ = _ from h1]
  refine ⟨rfl, rfl, ?_⟩
  show wrap S sc rest (pure (Inst.viewL c)) = _
  rw [h2]

/-- **await.rejected-without-catch**, for a thenable that rejects within `then` when the block runs
    again: at the end of the flush the boundary shows its snippet with the reason. -/
theorem flush_rejects {s : St V} (h : Reachable S s) {v e : V} (hl : s.live = true)
    (hi : s.inval = true) (hj : ∀ r, .check r ∉ s.jobs) (ho : isOn S.C s.sc S.frames = true)
    (hv : input S s.sc = .ok v) (ht : isThenable S.C S.T v = .ok true)
    (ha : S.T.acts v = [.settle (.rejected e)]) (hc : S.B.hasCatch = false)
    {inner rest : List Frame} {sid : Nat} {b a : List RNode} {d : SnipDef} {t : List (Tree V)}
    (hfr : S.frames = inner ++ .bound (some sid) b a :: rest) (hin : ∀ f ∈ inner, f.able = false)
    (hsn : S.P.snip sid = some d) (hd : failedDoc S s.sc rest d e = .ok t) :
    (step S s .flush).live = false ∧
      (step S s .flush).log = s.log ++ [.ran s.next v, .callThen s.next v, .handled e] ∧
      dom S (step S s .flush) = wrap S s.sc rest (pure t) := by
  have g := reachable_good h
  obtain ⟨c, h1, h2⟩ := runBlock_reject_handled (S := S) false (b := b) (a := a)
    (s := flushing (quietJobs s)) hl hv ht ha hc hfr hin hsn hd
  have heff : runEffects S (quietJobs s) = runBlock S false (flushing (quietJobs s)) := by
    rw [runEffects_eq (quietJobs s) (g.j.inval hi),
      show (quietJobs s).status = .live from live_iff.mp hl]
    dsimp only
    rw [ite_eq_left (show isOn S.C (quietJobs s).sc S.frames = true from ho)]
    unfold liveEffects
    rw [show (quietJobs s).inval = true from hi]
    simp only [↓reduceIte]
    exact ite_eq_left (by rw [h1]; simp [St.live])
  have hfl : step S s .flush = quietJobs (runBlock S false (flushing (quietJobs s))) := by
    show finish (flush S s) = _
    have hx : (runBlock S false (flushing (quietJobs s))).exn = none := by rw [h1]; exact g.exn
    have : flush S s = quietJobs (runBlock S false (flushing (quietJobs s))) := by
      unfold flush
      dsimp only
      rw [runChecks_id (fun r hr => absurd hr (hj r)), show (quietJobs s).exn = none from g.exn, heff]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [hx]
      exact runChecks_id (not_live_noTask (by rw [h1]; rfl))
    rw [this]
    exact finish_id hx
  rw [hfl, h1]
  refine ⟨rfl, rfl, ?_⟩
  show wrap S s.sc rest (pure (Inst.viewL c)) = _
  rw [h2]

/-- The same when a flush creates the block. -/
theorem flush_creates_rejects {s : St V} (h : Reachable S s) {v e : V} (hoff : s.status = .off)
    (hst : s.stale = true) (ho : isOn S.C s.sc S.frames = true) (hv : input S s.sc = .ok v)
    (ht : isThenable S.C S.T v = .ok true) (ha : S.T.acts v = [.settle (.rejected e)])
    (hc : S.B.hasCatch = false) {inner rest : List Frame} {sid : Nat} {b a : List RNode}
    {d : SnipDef} {t : List (Tree V)} (hfr : S.frames = inner ++ .bound (some sid) b a :: rest)
    (hin : ∀ f ∈ inner, f.able = false) (hsn : S.P.snip sid = some d)
    (hd : failedDoc S s.sc rest d e = .ok t) :
    (step S s .flush).live = false ∧
      (step S s .flush).log = s.log ++ [.ran s.next v, .callThen s.next v, .handled e] ∧
      dom S (step S s .flush) = wrap S s.sc rest (pure t) := by
  have g := reachable_good h
  obtain ⟨c, h1, h2⟩ := runBlock_reject_handled (S := S) false (b := b) (a := a)
    (s := opening s) rfl hv ht ha hc hfr hin hsn hd
  have hx : (runBlock S false (opening s)).exn = none := by rw [h1]; exact g.exn
  have hcr : create S false (flushing (quietJobs s)) = runBlock S false (opening s) :=
    create_ok rfl hx
  have hfl : step S s .flush = quietJobs (runBlock S false (opening s)) := by
    show finish (flush S s) = _
    rw [flush_opens g hoff hst ho, hcr, hx]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [runChecks_id (not_live_noTask (by rw [h1]; rfl))]
    exact finish_id hx
  rw [hfl, h1]
  refine ⟨rfl, rfl, ?_⟩
  show wrap S s.sc rest (pure (Inst.viewL c)) = _
  rw [h2]

/-- **await.rejected-without-catch**, within `then` and without a boundary that is able to handle
    errors: `mount` (or `hydrate`) throws the reason, and nothing is rendered; no clause was
    created. -/
theorem start_rejects_uncaught (hyd : Bool) (ps : List (Nat × Outcome V)) (sc : Scope V) {v e : V}
    (ho : isOn S.C sc S.frames = true) (hv : input S sc = .ok v)
    (ht : isThenable S.C S.T v = .ok true) (ha : S.T.acts v = [.settle (.rejected e)])
    (hc : S.B.hasCatch = false) (hin : ∀ f ∈ S.frames, f.able = false) :
    (start S hyd ps sc).log = [.ran 0 v, .callThen 0 v, .thrown e] ∧
      dom S (start S hyd ps sc) = .ok [] := by
  have h1 := runBlock_reject (S := S) hyd
    (s := { init sc with proms := ps, status := .live, slot := none, latest := none })
    rfl hv ht ha hc
  rw [reportAt_uncaught e _ _ hin] at h1
  unfold start
  rw [ite_eq_left ho]
  unfold create
  dsimp only
  rw [show runBlock S hyd _ = _ from h1]
  exact ⟨rfl, rfl⟩

/-- The same when the block runs again: the flush throws the reason, and the content of the previous
    branch is gone. -/
theorem flush_rejects_uncaught {s : St V} (h : Reachable S s) {v e : V} (hl : s.live = true)
    (hi : s.inval = true) (hj : ∀ r, .check r ∉ s.jobs) (ho : isOn S.C s.sc S.frames = true)
    (hv : input S s.sc = .ok v) (ht : isThenable S.C S.T v = .ok true)
    (ha : S.T.acts v = [.settle (.rejected e)]) (hc : S.B.hasCatch = false)
    (hin : ∀ f ∈ S.frames, f.able = false) :
    (step S s .flush).live = true ∧ (step S s .flush).slot = none ∧
      (step S s .flush).log = s.log ++ [.ran s.next v, .callThen s.next v, .thrown e] ∧
      dom S (step S s .flush) = wrap S s.sc S.frames (pure []) := by
  have g := reachable_good h
  have h1 := runBlock_reject (S := S) false (s := flushing (quietJobs s)) hl hv ht ha hc
  rw [reportAt_uncaught e _ _ hin] at h1
  have heff : runEffects S (quietJobs s) = runBlock S false (flushing (quietJobs s)) := by
    rw [runEffects_eq (quietJobs s) (g.j.inval hi),
      show (quietJobs s).status = .live from live_iff.mp hl]
    dsimp only
    rw [ite_eq_left (show isOn S.C (quietJobs s).sc S.frames = true from ho)]
    unfold liveEffects
    rw [show (quietJobs s).inval = true from hi]
    simp only [↓reduceIte]
    exact ite_eq_left (by rw [h1]; simp)
  have hfl : step S s .flush = finish (runBlock S false (flushing (quietJobs s))) := by
    show finish (flush S s) = _
    congr 1
    unfold flush
    dsimp only
    rw [runChecks_id (fun r hr => absurd hr (hj r)), show (quietJobs s).exn = none from g.exn, heff]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact ite_eq_left (by rw [h1]; rfl)
  rw [hfl, h1]
  refine ⟨hl, rfl, by simp [finish, called, ran, flushing, quietJobs], ?_⟩
  simp only [finish, dom, called, ran, flushing, quietJobs, live_iff.mp hl]

end SvelteRender.Pkg09ControlFlow09
