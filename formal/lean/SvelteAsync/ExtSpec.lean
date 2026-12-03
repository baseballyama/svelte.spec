/-
  Annex D.9 (SvelteAsync), extensions of the extended model (sec-annex-d-async-ext): the
  evaluations that the specification starts, over the extended machine
  (sec-annex-d-async-ext-spec).

  The extended machine (`Full*.lean`) represents an evaluation that reads an async value with no
  value yet in its view by a *blocked* run, and logs the abort event of the evaluation that such a
  run replaces when the blocked run is created. The specification evaluates the expression only
  when it starts a run: at once, with the current value of the pending async values, when the
  expression also depends on another change of the batch (`extraEval`, sec-createasyncexpression),
  and otherwise once the values it waits for have settled; the abort signal of the replaced
  evaluation is aborted *when the new run starts* (async.abort.rerun).

  This file runs the machine unchanged and adds, alongside it, what the specification observes:

  * `stepSg` validates and settles exactly as `step` (`stepSg_fst`) and computes the signals that
    the specification aborts (`Sg`): an abort event of the machine whose replacement has started
    in the specification is an abort of the signal at once; otherwise it is *deferred* with the
    batch and expression of the replacement, and becomes an abort when the run of that expression
    in that batch starts in the specification (`relJ`), or is dropped when the batch no longer has
    a run of the expression (no new evaluation replaced the evaluation);
  * `OSt` and `ostep` add the evaluations with the current value (`curNow`, `curReq`): one per
    blocked run that the specification starts, identified by the blocked run and its request,
    which settle by their own input (`settleCur`) and whose signal is aborted when they stop being
    current;
  * `pendingSpecS`: `$effect.pending()` per boundary as async.effect-pending.count states it, the
    started pending runs of the machine and the evaluations with the current value that have not
    settled.
-/
import SvelteAsync.ExtPending
import SvelteAsync.ExtAbort

namespace SvelteAsync.Full

open SvelteAsync (W Rid)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## The evaluations that the specification starts -/

/-- The identities of the evaluations named by the abort events of a list of events
  (sec-getabortsignal, sec-annex-d-async-ext-spec). -/
def abortsOf (es : List Ev) : List Rid :=
  es.filterMap (fun e => match e with
    | .abort x => some x
    | _ => none)

theorem mem_abortsOf {es : List Ev} {x : Rid} : x ∈ abortsOf es ↔ Ev.abort x ∈ es := by
  unfold abortsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hx⟩
    cases e <;> simp at hx
    subst hx
    exact he
  · intro h
    exact ⟨_, h, rfl⟩

/-- The partial oracle of the evaluation with the current value in batch `b`
  (sec-createasyncexpression, sec-async-batch-view): the signals have their values in the view of
  `b`; an async signal has the outcome of its run in `b` when it has settled, and otherwise its
  current (committed) value. (sec-annex-d-async-ext-spec) -/
def curO (A : App V) (st : St V) (b : Batch V) : Key → Option V
  | .sig x => some (ov A (view A st b) x)
  | .asy k =>
    match ownRun b.runs k with
    | some r =>
      match r.out with
      | some v => some v
      | none => (st.shown k).map (·.val)
    | none => (st.shown k).map (·.val)

/-- The request of the evaluation with the current value of run `r` of batch `b`
  (sec-createasyncexpression, steps 2.b and 2.c; sec-annex-d-async-ext-spec). -/
def curReq (A : App V) (st : St V) (b : Batch V) (r : Run V) : Option V :=
  ((A.req r.rid.expr).run (curO A st b)).map (·.2)

/-- The specification has started an evaluation for the run `r` of batch `b`: `r` is started, or
  it is blocked and the expression also depends on another change of the batch, so that it is
  evaluated with the current value of the async values it waits for (sec-createasyncexpression,
  async.effect-pending.count, sec-annex-d-async-ext-spec). -/
def specStarted (A : App V) (st : St V) (b : Batch V) (r : Run V) : Bool :=
  !r.blk || (extraEval A st b r && (curReq A st b r).isSome)

/-- The signals of the specification (sec-getabortsignal, sec-annex-d-async-ext-spec): the
  aborted signals of the evaluations of the machine, and the deferred abort events, each with the
  batch id (`0` for content that does not show yet) and the expression of the replacement that has
  not started yet. -/
abbrev Sg := List Rid × List (Nat × Nat × Rid)

/-- The deferred entries of batch `bid` and expression `j` (sec-annex-d-async-ext-spec). -/
def isKey (bid j : Nat) (d : Nat × Nat × Rid) : Bool := decide (d.1 = bid ∧ d.2.1 = j)

/-- After the validation of expression `j` of batch `bid` (async.abort.rerun): the abort events
  `new` of the validation, and the deferred ones of the same batch and expression, are aborts of
  the signals if the run of `j` is now started in the specification (`start`); they stay deferred
  while it is not; they are dropped if the batch no longer has a run of `j`, since no new
  evaluation replaced the evaluations. (sec-annex-d-async-ext-spec) -/
def relJ (start : Run V → Bool) (bid j : Nat) (rs : List (Run V)) (new : List Rid) (g : Sg) : Sg :=
  let mine := (g.2.filter (isKey bid j)).map (·.2.2) ++ new
  let rest := g.2.filter (fun d => !isKey bid j d)
  match ownRun rs j with
  | some r => if start r then (g.1 ++ mine, rest) else (g.1, rest ++ mine.map (fun x => (bid, j, x)))
  | none => (g.1, rest)

/-- `revalB` with the signals of the specification (sec-async-batch-view,
  sec-annex-d-async-ext-spec). -/
def revalBS (A : App V) (st : St V) (b : Batch V) (g : Sg) : (Batch V × List Ev) × Sg :=
  (List.range A.nA).foldl (fun acc j =>
    let p := revalJ A st (view A st b) (ownView A st b) acc.1.1 j
    ((p.1, acc.1.2 ++ p.2), relJ (specStarted A st p.1) b.id j p.1.runs (abortsOf p.2) acc.2)) ((b, []), g)

/-- In content that does not show yet (held runs `hl`), the specification evaluates expression `j`
  at once with the current values (sec-createasyncexpression): its run read a value that has
  changed, other than an async value that is pending, and every async value it read that is pending
  has a current value, the outcome of its run before validation (`st.held`). The dependencies of
  the replaced run stand for those of the new evaluation. (sec-annex-d-async-ext-spec) -/
def heldStart (A : App V) (st : St V) (hl : List (Run V)) (j : Nat) : Bool :=
  match ownRun hl j with
  | some r =>
    !r.blk &&
      r.deps.any (fun p => match hO A st hl p.1 with
        | some y => decide (y ≠ p.2)
        | none => false) &&
      r.deps.all (fun p => match hO A st hl p.1, p.1 with
        | some _, _ => true
        | none, .asy k => ((ownRun st.held k).bind (·.out)).isSome
        | none, .sig _ => false)
  | none => false

/-- `revalH` with the signals of the specification: a held run is started in the specification when
  it is started, or, when it is blocked, if the specification evaluates the expression with the
  current values (`heldStart`) (sec-createboundarycontent step 5, sec-annex-d-async-ext-spec). -/
def revalHS (A : App V) (st : St V) (g : Sg) : (List (Run V) × Nat × List Ev) × Sg :=
  (List.range A.nA).foldl (fun acc j =>
    let p := revalHJ A st acc.1 j
    (p, relJ (fun r => !r.blk || heldStart A st acc.1.1 j) 0 j p.1 (abortsOf (p.2.2.drop acc.1.2.2.length)) acc.2)) ((st.held, st.hseq, []), g)

/-- The signals after `revalAll` (sec-annex-d-async-ext-spec). -/
def sigAll (A : App V) (st : St V) (g : Sg) : Sg :=
  (revalHS A st (st.bs.foldl (fun g b => (revalBS A st b g).2) g)).2

/-- `revalAll` with the signals of the specification (sec-annex-d-async-ext-spec). -/
def revalAllS (A : App V) (s : St V × Sg) : St V × Sg := (revalAll A s.1, sigAll A s.1 s.2)

/-- MergeBatch(c, a) (sec-mergebatch, step 2) for the signals: the runs of `a` that the runs of `c`
  replace are aborted when the run of `c` is started in the specification, and deferred to it
  otherwise; the deferred entries of `c` become those of `a`. (sec-annex-d-async-ext-spec) -/
def mergeG (A : App V) (st : St V) (a c : Batch V) (g : Sg) : Sg :=
  let ds := dropped A a c
  let st0 := fun (d : Run V) => match ownRun c.runs d.rid.expr with
    | some r => specStarted A st c r
    | none => true
  (g.1 ++ (ds.filter st0).map (·.rid),
   g.2.map (fun d => if d.1 = c.id then (a.id, d.2) else d) ++
     (ds.filter (fun d => !st0 d)).map (fun d => (a.id, d.rid.expr, d.rid)))

/-- CommitBatch (sec-commitbatch) for the signals: the deferred entries of the committed batch are
  dropped. (sec-annex-d-async-ext-spec) -/
def commitG (c : Batch V) (g : Sg) : Sg := (g.1, g.2.filter (fun d => decide (d.1 ≠ c.id)))

/-- `advance` with the signals of the specification (sec-commitbatch, sec-annex-d-async-ext-spec). -/
def advanceS (A : App V) (s : St V × Sg) : Option (St V × Sg) :=
  match findConflict A s.1 with
  | some (b, a) => some (revalAllS A (mergeSt A s.1 a b, mergeG A s.1 a b s.2))
  | none =>
    match s.1.bs.find? ready with
    | some c =>
      some (match nearest s.1.bs c with
        | some a => revalAllS A (mergeSt A s.1 a c, mergeG A s.1 a c s.2)
        | none => revalAllS A (commitB s.1 c, commitG c s.2))
    | none =>
      match (List.range A.nB).find? (readyB A s.1) with
      | some B => some (revalAllS A (revealB A s.1 B, s.2))
      | none => none

/-- `stab` with the signals of the specification (sec-settlerun step 5, sec-annex-d-async-ext-spec). -/
def stabS (A : App V) : Nat → St V × Sg → St V × Sg
  | 0, s => s
  | n + 1, s =>
    match advanceS A s with
    | none => s
    | some s' => stabS A n s'

/-- `step` with the signals of the specification (sec-annex-d-async-ext-spec). -/
def stepSg (A : App V) (s : St V × Sg) (e : Event V) : St V × Sg :=
  let s1 := revalAllS A (pre s.1 e, s.2)
  stabS A (measure A s1.1) s1

/-- Mounting with the signals of the specification (sec-async-initial, sec-annex-d-async-ext-spec). -/
def initSg (A : App V) : St V × Sg :=
  let s1 := revalAllS A ((St.empty : St V), (([] : List Rid), ([] : List (Nat × Nat × Rid))))
  stabS A (measure A s1.1) s1

/-! ## The machine is unchanged -/

theorem foldl_fst {α β γ : Type} (f : α → γ → α) (F : α × β → γ → α × β) (hF : ∀ acc x, (F acc x).1 = f acc.1 x) :
    ∀ (l : List γ) (acc : α × β), (l.foldl F acc).1 = l.foldl f acc.1
  | [], _ => rfl
  | x :: l, acc => by simp only [List.foldl]; rw [foldl_fst f F hF l, hF]

theorem revalBS_fst (A : App V) (st : St V) (b : Batch V) (g : Sg) : (revalBS A st b g).1 = revalB A st b := by
  unfold revalBS revalB
  exact foldl_fst _ _ (fun _ _ => rfl) _ _

theorem revalHS_fst (A : App V) (st : St V) (g : Sg) : (revalHS A st g).1 = revalH A st := by
  unfold revalHS revalH
  exact foldl_fst _ _ (fun _ _ => rfl) _ _

theorem advanceS_fst (A : App V) (s : St V × Sg) : (advanceS A s).map Prod.fst = advance A s.1 := by
  unfold advanceS advance
  cases findConflict A s.1 with
  | some p => rfl
  | none =>
    simp only
    cases s.1.bs.find? ready with
    | some c =>
      simp only
      cases nearest s.1.bs c <;> rfl
    | none =>
      simp only
      cases (List.range A.nB).find? (readyB A s.1) <;> rfl

theorem stabS_fst (A : App V) : ∀ (n : Nat) (s : St V × Sg), (stabS A n s).1 = stab A n s.1
  | 0, _ => rfl
  | n + 1, s => by
    have h := advanceS_fst A s
    simp only [stabS, stab]
    cases hs : advanceS A s with
    | none =>
      rw [hs] at h
      simp only [Option.map_none] at h
      rw [← h]
    | some s' =>
      rw [hs] at h
      simp only [Option.map_some] at h
      rw [← h]
      exact stabS_fst A n s'

/-- **The machine is unchanged** (sec-annex-d-async-ext-spec): with the signals of the
  specification, the state of the machine after an input is the state that `step` computes. -/
theorem stepSg_fst (A : App V) (s : St V × Sg) (e : Event V) : (stepSg A s e).1 = step A s.1 e := by
  unfold stepSg step settle
  rw [stabS_fst]
  rfl

theorem initSg_fst (A : App V) : (initSg A).1 = init A := by
  unfold initSg init settle
  rw [stabS_fst]
  rfl

/-! ## Soundness: the specification aborts only signals that the machine aborted -/

/-- Every signal of `g`, aborted or deferred, names an evaluation that the machine aborted in the
  log `L` (sec-annex-d-async-ext-spec). -/
def Good (L : List Ev) (g : Sg) : Prop := (∀ x ∈ g.1, Ev.abort x ∈ L) ∧ ∀ d ∈ g.2, Ev.abort d.2.2 ∈ L

theorem good_mono {L L' : List Ev} {g : Sg} (h : Good L g) (hL : ∀ e ∈ L, e ∈ L') : Good L' g :=
  ⟨fun x hx => hL _ (h.1 x hx), fun d hd => hL _ (h.2 d hd)⟩

theorem good_app {L : List Ev} {g : Sg} (h : Good L g) (E : List Ev) : Good (L ++ E) g :=
  good_mono h (fun _ he => List.mem_append_left _ he)

theorem relJ_good {L : List Ev} {g : Sg} (h : Good L g) (start : Run V → Bool) (bid j : Nat) (rs : List (Run V))
    {new : List Rid} (hn : ∀ x ∈ new, Ev.abort x ∈ L) : Good L (relJ start bid j rs new g) := by
  have hmine : ∀ x ∈ (g.2.filter (isKey bid j)).map (·.2.2) ++ new, Ev.abort x ∈ L := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      exact h.2 d (List.mem_filter.1 hd).1
    · exact hn x hx
  have hrest : ∀ d ∈ g.2.filter (fun d => !isKey bid j d), Ev.abort d.2.2 ∈ L :=
    fun d hd => h.2 d (List.mem_filter.1 hd).1
  unfold relJ
  simp only
  split
  · split
    · refine ⟨fun x hx => ?_, hrest⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact h.1 x hx
      · exact hmine x hx
    · refine ⟨h.1, fun d hd => ?_⟩
      rcases List.mem_append.1 hd with hd | hd
      · exact hrest d hd
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
        exact hmine x hx
  · exact ⟨h.1, hrest⟩

theorem revalBS_good_fold (A : App V) (st : St V) (b : Batch V) (L : List Ev) :
    ∀ (l : List Nat) (acc : (Batch V × List Ev) × Sg), Good (L ++ acc.1.2) acc.2 →
      let r := l.foldl (fun acc j =>
        let p := revalJ A st (view A st b) (ownView A st b) acc.1.1 j
        ((p.1, acc.1.2 ++ p.2), relJ (specStarted A st p.1) b.id j p.1.runs (abortsOf p.2) acc.2)) acc
      Good (L ++ r.1.2) r.2
  | [], _, h => h
  | j :: l, acc, h => by
    simp only [List.foldl]
    apply revalBS_good_fold A st b L l
    simp only
    apply relJ_good
    · exact good_mono h (fun e he => by
        rw [← List.append_assoc]; exact List.mem_append_left _ he)
    · intro x hx
      rw [← List.append_assoc]
      exact List.mem_append_right _ (mem_abortsOf.1 hx)

theorem revalBS_good (A : App V) (st : St V) (b : Batch V) {L : List Ev} {g : Sg} (h : Good L g) :
    Good (L ++ (revalB A st b).2) (revalBS A st b g).2 := by
  rw [← revalBS_fst A st b g]
  exact revalBS_good_fold A st b L _ ((b, []), g) (by simpa using h)

theorem revalBS_all_good (A : App V) (st : St V) : ∀ (bs : List (Batch V)) (L : List Ev) (g : Sg), Good L g →
    Good (L ++ ((bs.map (revalB A st)).map Prod.snd).flatten) (bs.foldl (fun g b => (revalBS A st b g).2) g)
  | [], L, g, h => by simpa using h
  | b :: bs, L, g, h => by
    simp only [List.foldl, List.map_cons, List.flatten_cons]
    have := revalBS_all_good A st bs _ _ (revalBS_good A st b h)
    simpa [List.append_assoc] using this

theorem revalHS_good_fold (A : App V) (st : St V) (L : List Ev) :
    ∀ (l : List Nat) (acc : (List (Run V) × Nat × List Ev) × Sg), Good (L ++ acc.1.2.2) acc.2 →
      let r := l.foldl (fun acc j =>
        let p := revalHJ A st acc.1 j
        (p, relJ (fun r => !r.blk || heldStart A st acc.1.1 j) 0 j p.1 (abortsOf (p.2.2.drop acc.1.2.2.length)) acc.2)) acc
      Good (L ++ r.1.2.2) r.2
  | [], _, h => h
  | j :: l, acc, h => by
    simp only [List.foldl]
    apply revalHS_good_fold A st L l
    simp only
    have hpre : ∃ E, (revalHJ A st acc.1 j).2.2 = acc.1.2.2 ++ E := by
      unfold revalHJ
      split
      · exact ⟨[], by simp⟩
      · split
        · split
          · exact ⟨[], by simp⟩
          · exact ⟨_, List.append_assoc _ _ _⟩
        · exact ⟨_, rfl⟩
    obtain ⟨E, hE⟩ := hpre
    apply relJ_good
    · rw [hE]
      exact good_mono h (fun e he => by
        rw [← List.append_assoc]; exact List.mem_append_left _ he)
    · intro x hx
      exact List.mem_append_right _ (List.mem_of_mem_drop (mem_abortsOf.1 hx))

theorem sigAll_good (A : App V) (st : St V) {g : Sg} (h : Good st.log g) :
    Good (revalAll A st).log (sigAll A st g) := by
  have h1 := revalBS_all_good A st st.bs st.log g h
  have h2 := revalHS_good_fold A st _ (List.range A.nA) ((st.held, st.hseq, []), _) (by simpa using h1)
  unfold sigAll revalHS
  rw [revalAll_log]
  have h3 : ((List.range A.nA).foldl (fun acc j =>
        let p := revalHJ A st acc.1 j
        (p, relJ (fun r => !r.blk || heldStart A st acc.1.1 j) 0 j p.1 (abortsOf (p.2.2.drop acc.1.2.2.length)) acc.2))
        ((st.held, st.hseq, []), st.bs.foldl (fun g b => (revalBS A st b g).2) g)).1 = revalH A st :=
    revalHS_fst A st _
  simp only at h2
  rw [h3] at h2
  rw [List.map_map]
  exact h2

theorem revalAllS_good (A : App V) {s : St V × Sg} (h : Good s.1.log s.2) :
    Good (revalAllS A s).1.log (revalAllS A s).2 := sigAll_good A s.1 h

theorem log_follows {st st' : St V} (hf : Follows st st') : ∀ e ∈ st.log, e ∈ st'.log :=
  fun _ he => log_sub hf he

theorem mergeG_good (A : App V) (st : St V) (a c : Batch V) {g : Sg} (h : Good st.log g) :
    Good (mergeSt A st a c).log (mergeG A st a c g) := by
  have hd : ∀ d ∈ dropped A a c, Ev.abort d.rid ∈ (mergeSt A st a c).log := by
    intro d hd
    simp only [mergeSt]
    exact List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have hl : ∀ e ∈ st.log, e ∈ (mergeSt A st a c).log := fun e he => by
    simp only [mergeSt]; exact List.mem_append_left _ he
  refine ⟨fun x hx => ?_, fun d hdd => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact hl _ (h.1 x hx)
    · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hx
      exact hd d (List.mem_filter.1 hd').1
  · rcases List.mem_append.1 hdd with hdd | hdd
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hdd
      split
      · exact hl _ (h.2 d' hd')
      · exact hl _ (h.2 d' hd')
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hdd
      exact hd d' (List.mem_filter.1 hd').1

theorem commitG_good (st : St V) (c : Batch V) {g : Sg} (h : Good st.log g) :
    Good (commitB st c).log (commitG c g) :=
  ⟨fun x hx => log_sub (follows_commitB st c) (h.1 x hx),
   fun d hd => log_sub (follows_commitB st c) (h.2 d (List.mem_filter.1 hd).1)⟩

theorem advanceS_good (A : App V) {s s' : St V × Sg} (h : Good s.1.log s.2) (he : advanceS A s = some s') :
    Good s'.1.log s'.2 := by
  unfold advanceS at he
  split at he
  · cases he
    exact revalAllS_good A (mergeG_good A _ _ _ h)
  · split at he
    · cases he
      split
      · exact revalAllS_good A (mergeG_good A _ _ _ h)
      · exact revalAllS_good A (commitG_good _ _ h)
    · split at he
      · cases he
        exact revalAllS_good A (good_mono h (fun _ he => log_sub (follows_revealB A _ _) he))
      · cases he

theorem stabS_good (A : App V) : ∀ (n : Nat) (s : St V × Sg), Good s.1.log s.2 → Good (stabS A n s).1.log (stabS A n s).2
  | 0, _, h => h
  | n + 1, s, h => by
    simp only [stabS]
    cases he : advanceS A s with
    | none => exact h
    | some s' => exact stabS_good A n s' (advanceS_good A h he)

theorem stepSg_good (A : App V) {s : St V × Sg} (h : Good s.1.log s.2) (e : Event V) :
    Good (stepSg A s e).1.log (stepSg A s e).2 :=
  stabS_good A _ _ (revalAllS_good A (good_mono h (fun _ he => log_sub (follows_pre _ e) he)))

theorem initSg_good (A : App V) : Good (initSg A).1.log (initSg A).2 :=
  stabS_good A _ _ (revalAllS_good A (by simp [Good]))

/-! ## Evaluations with the current value -/

/-- Expression `j` calls `getAbortSignal()` and a later batch that includes `b` in its view has
  started an evaluation of `j` in the specification: that evaluation replaces the evaluation of `b`,
  which becomes obsolete (async.abort.rerun, sec-createasyncexpression step 2.d; without a signal
  the replaced run stays the run of `b`, async.batch.overlap). (sec-annex-d-async-ext-spec) -/
def supersededIn (A : App V) (st : St V) (b : Batch V) (j : Nat) : Bool :=
  A.sig j && st.bs.any (fun b2 => earlier b2 b && match ownRun b2.runs j with
    | some r2 => specStarted A st b2 r2
    | none => false)

/-- The blocked run `r` of batch `b` has an evaluation with the current value that is current
  (sec-createasyncexpression, async.abort.rerun): the expression also depends on another change of
  `b` (`extraEval`), and no later batch that includes `b` in its view has started an evaluation of
  the expression, which would replace it (`supersededIn`). (sec-annex-d-async-ext-spec) -/
def curLive (A : App V) (st : St V) (b : Batch V) (r : Run V) : Bool :=
  r.blk && extraEval A st b r && !supersededIn A st b r.rid.expr

/-- The evaluations with the current value that are current in state `st`
  (sec-createasyncexpression, async.effect-pending.count): one for each blocked run of an open batch
  for which `curLive` holds, identified by the blocked run and its request with the current values
  (`curReq`). (sec-annex-d-async-ext-spec) -/
def curNow (A : App V) (st : St V) : List (Rid × V) :=
  (st.bs.map (fun b => b.runs.filterMap (fun r =>
    if curLive A st b r then (curReq A st b r).map (fun q => (r.rid, q)) else none))).flatten

theorem mem_curNow {A : App V} {st : St V} {x : Rid} {q : V} :
    (x, q) ∈ curNow A st ↔ ∃ b ∈ st.bs, ∃ r ∈ b.runs, r.rid = x ∧ curLive A st b r = true ∧
      curReq A st b r = some q := by
  unfold curNow
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hxl⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
    obtain ⟨r, hr, hq⟩ := List.mem_filterMap.1 hxl
    refine ⟨b, hb, r, hr, ?_⟩
    by_cases hc : curLive A st b r = true
    · simp only [hc, ↓reduceIte] at hq
      cases hcr : curReq A st b r with
      | none => rw [hcr] at hq; cases hq
      | some q' =>
        rw [hcr] at hq
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
        exact ⟨hq.1, hc, by rw [← hq.2]⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hq; cases hq
  · rintro ⟨b, hb, r, hr, rfl, hl, hq⟩
    exact ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩, List.mem_filterMap.2 ⟨r, hr, by simp [hl, hq]⟩⟩

/-- The state of the machine with what the specification observes (sec-annex-d-async-ext-spec):
  the machine's state, the signals (`Sg`), the evaluations with the current value with whether
  each has settled, the aborted signals of evaluations with the current value, and the aborted
  signals of committed evaluations that the machine does not log (`cmtNew`). -/
structure OSt (V : Type) where
  st : St V
  g : Sg
  cur : List (Rid × V × Bool)
  cab : List (Rid × V)
  cmt : List Rid

/-- The evaluations with the current value after an input (sec-createasyncexpression,
  async.abort.rerun; sec-annex-d-async-ext-spec): those still current are kept with whether they
  have settled; new ones are pending; those no longer current have been replaced, and their
  signals, for expressions that call `getAbortSignal()`, are aborted. -/
def curUpd (A : App V) (st : St V) (cur : List (Rid × V × Bool)) : List (Rid × V × Bool) × List (Rid × V) :=
  let now := curNow A st
  (cur.filter (fun c => decide ((c.1, c.2.1) ∈ now)) ++
    (now.filter (fun n => !cur.any (fun c => decide ((c.1, c.2.1) = n)))).map (fun n => (n.1, n.2, false)),
   ((cur.filter (fun c => decide ((c.1, c.2.1) ∉ now))).map (fun c => (c.1, c.2.1))).filter (fun x => A.sig x.1.expr))

/-- The committed evaluations that a run starting in the specification replaces after an input
  (async.abort.rerun: the new evaluation replaces the committed one when it starts): for every
  expression that calls `getAbortSignal()` and has, after the input, a run of an open batch started
  in the specification (`specStarted`) that was not started in the specification before, the
  committed evaluation of the expression. The machine logs the abort of the committed evaluation
  only when it creates the replacing run, so it misses a committed value that changes between the
  creation and the start (sec-annex-d-async-ext-spec). -/
def cmtNew (A : App V) (st st' : St V) : List Rid :=
  (List.range A.nA).filterMap (fun j =>
    if A.sig j && st'.bs.any (fun b => b.runs.any (fun r => decide (r.rid.expr = j) && specStarted A st' b r &&
        !st.bs.any (fun b0 => b0.runs.any (fun r0 => decide (r0.rid = r.rid) && specStarted A st b0 r0))))
    then (st'.shown j).map (·.rid) else none)

/-- An input of the machine, or the settlement of the promise of the evaluation with the current
  value of blocked run `x` with request `q` (sec-settlerun; sec-annex-d-async-ext-spec). -/
inductive OEvent (V : Type) where
  | input (e : Event V)
  | settleCur (x : Rid) (q : V)

/-- The settlement of an evaluation with the current value (sec-settlerun step 1: it is no longer
  pending work; sec-annex-d-async-ext-spec). -/
def settleC (x : Rid) (q : V) (c : Rid × V × Bool) : Rid × V × Bool :=
  if c.1 = x ∧ c.2.1 = q then (c.1, c.2.1, true) else c

/-- One input (sec-annex-d-async-ext-spec): an input of the machine, validated and settled with the
  signals of the specification, then the evaluations with the current value; or the settlement of
  an evaluation with the current value, which changes nothing else: the batch waits for the run
  that replaces it (sec-createasyncexpression). -/
def ostep (A : App V) (s : OSt V) : OEvent V → OSt V
  | .input e =>
    let p := stepSg A (s.st, s.g) e
    let u := curUpd A p.1 s.cur
    { st := p.1, g := p.2, cur := u.1, cab := s.cab ++ u.2, cmt := s.cmt ++ cmtNew A s.st p.1 }
  | .settleCur x q => { s with cur := s.cur.map (settleC x q) }

/-- Mounting (sec-async-initial, sec-annex-d-async-ext-spec). -/
def oinit (A : App V) : OSt V :=
  let p := initSg A
  let u := curUpd A p.1 []
  { st := p.1, g := p.2, cur := u.1, cab := u.2, cmt := [] }

/-- The reachable states (sec-annex-d-async-ext-spec). -/
inductive OReach (A : App V) : OSt V → Prop where
  | init : OReach A (oinit A)
  | step {s : OSt V} (e : OEvent V) : OReach A s → OReach A (ostep A s e)

/-- The evaluations with the current value that `$effect.pending()` counts in boundary `B`
  (sec-annex-d-async-ext-spec). -/
def unsettledIn (A : App V) (B : Nat) (c : Rid × V × Bool) : Bool := !c.2.2 && decide (A.nb c.1.expr = B)

/-- `$effect.pending()` in boundary `B` as async.effect-pending.count states it: the started pending
  runs of the machine (`pendingIn`) and the evaluations with the current value that have not
  settled, whose nearest boundary is `B`. (sec-annex-d-async-ext-spec) -/
def pendingSpecS (A : App V) (s : OSt V) (B : Nat) : Nat :=
  pendingIn A s.st B + (s.cur.filter (unsettledIn A B)).length

/-! ## Invariants -/

/-- The invariant of the observations (sec-annex-d-async-ext-spec): the signals name evaluations
  that the machine aborted, and the evaluations with the current value are exactly those of
  `curNow`. -/
structure OInv (A : App V) (s : OSt V) : Prop where
  good : Good s.st.log s.g
  cur : ∀ c ∈ s.cur, (c.1, c.2.1) ∈ curNow A s.st
  all : ∀ n ∈ curNow A s.st, ∃ f, (n.1, n.2, f) ∈ s.cur

theorem curUpd_inv (A : App V) (st : St V) (cur : List (Rid × V × Bool)) :
    (∀ c ∈ (curUpd A st cur).1, (c.1, c.2.1) ∈ curNow A st) ∧
    ∀ n ∈ curNow A st, ∃ f, (n.1, n.2, f) ∈ (curUpd A st cur).1 := by
  unfold curUpd
  simp only
  constructor
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · simpa using (List.mem_filter.1 hc).2
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
      exact (List.mem_filter.1 hn).1
  · rintro ⟨n1, n2⟩ hn
    by_cases ha : cur.any (fun c => decide ((c.1, c.2.1) = (n1, n2))) = true
    · obtain ⟨⟨c1, c2, c3⟩, hc, hcn⟩ := List.any_eq_true.1 ha
      simp only [decide_eq_true_eq, Prod.mk.injEq] at hcn
      obtain ⟨rfl, rfl⟩ := hcn
      exact ⟨c3, List.mem_append_left _ (List.mem_filter.2 ⟨hc, by simpa using hn⟩)⟩
    · refine ⟨false, List.mem_append_right _ (List.mem_map.2 ⟨(n1, n2), List.mem_filter.2 ⟨hn, ?_⟩, rfl⟩)⟩
      rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.2 ha

theorem oreach_inv {A : App V} {s : OSt V} (h : OReach A s) : OInv A s := by
  induction h with
  | init =>
    have hu := curUpd_inv A (initSg A).1 []
    exact ⟨initSg_good A, hu.1, hu.2⟩
  | @step s e _ ih =>
    cases e with
    | input e =>
      have hu := curUpd_inv A (stepSg A (s.st, s.g) e).1 s.cur
      exact ⟨stepSg_good A ih.good e, hu.1, hu.2⟩
    | settleCur x q =>
      refine ⟨ih.good, fun c hc => ?_, fun n hn => ?_⟩
      · simp only [ostep, List.mem_map] at hc
        obtain ⟨c', hc', rfl⟩ := hc
        unfold settleC
        split <;> exact ih.cur c' hc'
      · obtain ⟨f, hf⟩ := ih.all n hn
        simp only [ostep, List.mem_map]
        refine ⟨(settleC x q (n.1, n.2, f)).2.2, (n.1, n.2, f), hf, ?_⟩
        unfold settleC
        split <;> rfl

/-- **The machine is unchanged** (sec-annex-d-async-ext-spec): the machine's state of every reachable
  state of the observations is reachable by the machine. -/
theorem oreach_reach {A : App V} {s : OSt V} (h : OReach A s) : Reach A s.st := by
  induction h with
  | init =>
    show Reach A (initSg A).1
    rw [initSg_fst]
    exact .init
  | @step s e _ ih =>
    cases e with
    | input e =>
      show Reach A (stepSg A (s.st, s.g) e).1
      rw [stepSg_fst]
      exact .step e ih
    | settleCur x q => exact ih

/-! ## The theorems -/

/-- **An aborted signal belongs to a replaced evaluation, whose outcome is ignored**
  (async.abort.rerun, async.abort.discard-outcome): in every reachable state, an evaluation whose
  signal the specification has aborted is neither a run of an open batch nor a held run, its
  promise is not awaited, and its settlement, with any outcome, changes nothing. -/
theorem ext_spec_abort_dead {A : App V} (hA : A.WF) {s : OSt V} (h : OReach A s) {x : Rid} (hx : x ∈ s.g.1) :
    NotLive s.st x ∧ pendingRid s.st x = false ∧ ∀ v, step A s.st (.resolve x v) = s.st := by
  have hR := oreach_reach h
  have hl := (oreach_inv h).good.1 x hx
  obtain ⟨h1, h2⟩ := ext_abort_dead hA hR hl
  exact ⟨h1, h2, fun v => ext_abort_ignored hA hR hl v⟩

/-- **The signal of a current evaluation is not aborted** (async.abort.rerun): in every reachable
  state, the signal of a run of an open batch or of a held run is not aborted, neither by the
  specification nor deferred. -/
theorem ext_spec_not_current {A : App V} (hA : A.WF) {s : OSt V} (h : OReach A s) {r : Run V} (hc : Cur s.st r) :
    r.rid ∉ s.g.1 ∧ ∀ d ∈ s.g.2, d.2.2 ≠ r.rid := by
  have hR := oreach_reach h
  have I := oreach_inv h
  refine ⟨fun hx => ext_abort_not_current hA hR hc (I.good.1 _ hx), fun d hd he => ?_⟩
  exact ext_abort_not_current hA hR hc (he ▸ I.good.2 d hd)

/-- **Every evaluation with the current value is counted until it settles**
  (async.effect-pending.count, sec-createasyncexpression): in every reachable state, for every
  blocked run of an open batch whose expression also depends on another change of the batch, and
  that no later batch including the batch in its view has replaced (`curLive`), the specification
  has started an evaluation with the current value; while it has not settled, it counts for
  `$effect.pending()` in the nearest boundary of its expression. -/
theorem ext_cur_counted {A : App V} {s : OSt V} (h : OReach A s) {b : Batch V} (hb : b ∈ s.st.bs)
    {r : Run V} (hr : r ∈ b.runs) (hl : curLive A s.st b r = true) {q : V}
    (hq : curReq A s.st b r = some q) (hns : (r.rid, q, true) ∉ s.cur) :
    (r.rid, q, false) ∈ s.cur ∧ 0 < pendingSpecS A s (A.nb r.rid.expr) := by
  obtain ⟨f, hf⟩ := (oreach_inv h).all (r.rid, q) (mem_curNow.2 ⟨b, hb, r, hr, rfl, hl, hq⟩)
  cases f with
  | true => exact absurd hf hns
  | false =>
    refine ⟨hf, ?_⟩
    have : 0 < (s.cur.filter (unsettledIn A (A.nb r.rid.expr))).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨hf, by simp [unsettledIn]⟩)
    unfold pendingSpecS
    omega

theorem settleC_pos {x : Rid} {q : V} {c : Rid × V × Bool} (h : c.1 = x ∧ c.2.1 = q) :
    settleC x q c = (c.1, c.2.1, true) := by
  simp [settleC, h]

theorem settleC_neg {x : Rid} {q : V} {c : Rid × V × Bool} (h : ¬ (c.1 = x ∧ c.2.1 = q)) :
    settleC x q c = c := by
  simp [settleC, h]

theorem settle_len_le (A : App V) (x : Rid) (q : V) (B : Nat) : ∀ l : List (Rid × V × Bool),
    ((l.map (settleC x q)).filter (unsettledIn A B)).length ≤ (l.filter (unsettledIn A B)).length
  | [] => by simp
  | c :: l => by
    have ih := settle_len_le A x q B l
    simp only [List.map_cons, List.filter_cons]
    by_cases hc : c.1 = x ∧ c.2.1 = q
    · rw [settleC_pos hc]
      have : unsettledIn A B (c.1, c.2.1, true) = false := by simp [unsettledIn]
      rw [this]
      by_cases hu : unsettledIn A B c = true <;> simp [hu] <;> omega
    · rw [settleC_neg hc]
      by_cases hu : unsettledIn A B c = true <;> simp [hu] <;> omega

theorem settle_len_lt (A : App V) (x : Rid) (q : V) : ∀ l : List (Rid × V × Bool), (x, q, false) ∈ l →
    ((l.map (settleC x q)).filter (unsettledIn A (A.nb x.expr))).length < (l.filter (unsettledIn A (A.nb x.expr))).length
  | [], h => absurd h (List.not_mem_nil)
  | c :: l, h => by
    have hle := settle_len_le A x q (A.nb x.expr) l
    simp only [List.map_cons, List.filter_cons]
    rcases List.mem_cons.1 h with rfl | h
    · have h0 : settleC x q (x, q, false) = (x, q, true) := by simp [settleC]
      rw [h0]
      have h1 : unsettledIn A (A.nb x.expr) (x, q, true) = false := by simp [unsettledIn]
      have h2 : unsettledIn A (A.nb x.expr) (x, q, false) = true := by simp [unsettledIn]
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have ih := settle_len_lt A x q l h
      by_cases hc : c.1 = x ∧ c.2.1 = q
      · rw [settleC_pos hc]
        have : unsettledIn A (A.nb x.expr) (c.1, c.2.1, true) = false := by simp [unsettledIn]
        rw [this]
        by_cases hu : unsettledIn A (A.nb x.expr) c = true <;> simp [hu] <;> omega
      · rw [settleC_neg hc]
        by_cases hu : unsettledIn A (A.nb x.expr) c = true <;> simp [hu] <;> omega

theorem settle_len_eq (A : App V) (x : Rid) (q : V) (B : Nat) (hB : B ≠ A.nb x.expr) : ∀ l : List (Rid × V × Bool),
    ((l.map (settleC x q)).filter (unsettledIn A B)).length = (l.filter (unsettledIn A B)).length
  | [] => by simp
  | c :: l => by
    have ih := settle_len_eq A x q B hB l
    simp only [List.map_cons, List.filter_cons]
    by_cases hc : c.1 = x ∧ c.2.1 = q
    · rw [settleC_pos hc]
      have h1 : unsettledIn A B (c.1, c.2.1, true) = false := by simp [unsettledIn]
      have h2 : unsettledIn A B c = false := by
        simp only [unsettledIn, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact .inr (by rw [hc.1]; exact Ne.symm hB)
      simp [h1, h2, ih]
    · rw [settleC_neg hc]
      by_cases hu : unsettledIn A B c = true <;> simp [hu, ih]

/-- **An evaluation with the current value stops counting when it settles**
  (async.effect-pending.count, sec-settlerun step 1): the settlement of the evaluation with the
  current value `(x, q)` changes nothing in the machine, leaves no unsettled evaluation `(x, q)`,
  and decreases `$effect.pending()` in the nearest boundary of its expression, the other counts
  staying the same. -/
theorem ext_cur_settled (A : App V) (s : OSt V) (x : Rid) (q : V) (hp : (x, q, false) ∈ s.cur) :
    (ostep A s (.settleCur x q)).st = s.st ∧ (x, q, false) ∉ (ostep A s (.settleCur x q)).cur ∧
    pendingSpecS A (ostep A s (.settleCur x q)) (A.nb x.expr) < pendingSpecS A s (A.nb x.expr) ∧
    ∀ B, B ≠ A.nb x.expr → pendingSpecS A (ostep A s (.settleCur x q)) B = pendingSpecS A s B := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [ostep, List.mem_map, not_exists, not_and]
    intro c _ hc
    unfold settleC at hc
    split at hc
    · simp at hc
    · rename_i hne
      apply hne
      rw [hc]
      exact ⟨rfl, rfl⟩
  · have := settle_len_lt A x q s.cur hp
    simp only [pendingSpecS, ostep]
    exact Nat.add_lt_add_left this _
  · intro B hB
    have := settle_len_eq A x q B hB s.cur
    simp only [pendingSpecS, ostep]
    exact congrArg (pendingIn A s.st B + ·) this

/-- **`$effect.pending()` is zero exactly when nothing is pending** (async.effect-pending.count):
  in every reachable state, the count of the specification is `0` in every boundary exactly when
  the machine has no started pending run; an evaluation with the current value exists only for a
  blocked run of an open batch, which waits for a started pending run (`full_effect_pending_zero`). -/
theorem ext_spec_pending_zero {A : App V} (hA : A.WF) {s : OSt V} (h : OReach A s) :
    (∀ B, pendingSpecS A s B = 0) ↔ (∀ B, pendingIn A s.st B = 0) := by
  constructor
  · intro hz B
    have := hz B
    unfold pendingSpecS at this
    omega
  · intro hz B
    obtain ⟨hbs, _, _, _⟩ := full_effect_pending_zero hA (oreach_reach h) hz
    have hc : s.cur = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro c hc
      obtain ⟨b, hb, _⟩ := mem_curNow.1 ((oreach_inv h).cur c hc)
      rw [hbs] at hb
      cases hb
    simp [pendingSpecS, hz B, hc]

/-! ## Which runs an abort can name -/

/-- **The validation of a batch aborts only its own runs and the committed evaluation**
  (async.abort.rerun: "the signal of a run of an earlier open batch that is not included in the
  view MUST NOT be aborted then"): every abort event that the validation of batch `b` produces
  names a run of `b` that the validation replaced, or the committed evaluation of an expression;
  never a run of another batch. -/
theorem ext_abort_validation_own {A : App V} {st : St V} (h : Base A st) (I : AInv st) {b : Batch V}
    (hb : b ∈ st.bs) {x : Rid} (hx : Ev.abort x ∈ (revalB A st b).2) :
    (∃ r ∈ b.runs, r.rid = x ∧ r ∉ (revalB A st b).1.runs) ∨ ∃ j c, st.shown j = some c ∧ c.rid = x := by
  obtain ⟨x', he, hx'⟩ := (rb_of h I hb).evs _ hx
  cases he
  exact hx'

theorem mergeSt_aborts (A : App V) (st : St V) (a c : Batch V) (x : Rid)
    (hx : Ev.abort x ∈ (mergeSt A st a c).log) : Ev.abort x ∈ st.log ∨
      ∃ r ∈ a.runs, r.rid = x ∧ ∃ r' ∈ c.runs, r'.rid.expr = r.rid.expr := by
  simp only [mergeSt, List.mem_append, List.mem_map] at hx
  rcases hx with hx | ⟨r, hr, he⟩
  · exact .inl hx
  · cases he
    simp only [dropped, List.mem_filter, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨r', hr', he'⟩, _⟩, _⟩ := hr.2
    exact .inr ⟨r, hr.1, rfl, r', hr', he'⟩

/-- **A merge aborts only runs of a batch in the view of the merged batch** (async.abort.rerun,
  sec-commitbatch steps 3 and 5, sec-mergebatch step 2): each operation of settlement is the merge
  of a batch `c` into a batch `a` that is included in the view of `c` (earlier, and overlapping
  it), whose abort events name runs of `a` that a run of `c` of the same expression replaces; or a
  commit or a reveal, which abort nothing. With `ext_abort_validation_own` (the validation that
  follows each operation), no operation aborts the run of an open batch that is not included in the
  view of the batch whose evaluation replaced it. -/
theorem ext_abort_merge_view (A : App V) {st st' : St V} (he : advance A st = some st') :
    (∃ a c, a ∈ st.bs ∧ c ∈ st.bs ∧ earlier c a = true ∧ st' = revalAll A (mergeSt A st a c) ∧
      ∀ x, Ev.abort x ∈ (mergeSt A st a c).log → Ev.abort x ∈ st.log ∨
        ∃ r ∈ a.runs, r.rid = x ∧ ∃ r' ∈ c.runs, r'.rid.expr = r.rid.expr) ∨
    (∃ c, st' = revalAll A (commitB st c) ∧ (commitB st c).log = st.log ++ [.commit c.ids]) ∨
    (∃ B, st' = revalAll A (revealB A st B) ∧ (revealB A st B).log = st.log ++ [.reveal B]) := by
  unfold advance at he
  cases hfc : findConflict A st with
  | some p =>
    obtain ⟨b, a⟩ := p
    simp only [hfc, Option.some.injEq] at he
    obtain ⟨hb, ha, hcf⟩ := findConflict_spec hfc
    have hea : earlier b a = true := by
      simp only [conflict, Bool.and_eq_true] at hcf
      exact hcf.1
    exact .inl ⟨a, b, ha, hb, hea, he.symm, mergeSt_aborts A st a b⟩
  | none =>
    simp only [hfc] at he
    cases hrd : st.bs.find? ready with
    | some c =>
      simp only [hrd, Option.some.injEq] at he
      have hc := List.mem_of_find?_eq_some hrd
      cases hn : nearest st.bs c with
      | some a =>
        simp only [hn] at he
        have hm := List.mem_filter.1 (List.mem_of_getLast? hn)
        exact .inl ⟨a, c, hm.1, hc, hm.2, he.symm, mergeSt_aborts A st a c⟩
      | none =>
        simp only [hn] at he
        exact .inr (.inl ⟨c, he.symm, rfl⟩)
    | none =>
      simp only [hrd] at he
      cases hrv : (List.range A.nB).find? (readyB A st) with
      | none => simp [hrv] at he
      | some B =>
        simp only [hrv, Option.some.injEq] at he
        exact .inr (.inr ⟨B, he.symm, rfl⟩)

/-- **A committed evaluation is aborted when a run that replaces it starts** (async.abort.rerun): the
  signals that an input aborts in `cmtNew` belong to the committed evaluation, after the input, of an
  expression that calls `getAbortSignal()` and whose run in an open batch has just started in the
  specification; in a reachable state, that evaluation is not current (neither a run of an open batch
  nor a held run). -/
theorem ext_spec_abort_committed {A : App V} (hA : A.WF) {st st' : St V} (h' : Reach A st') {x : Rid}
    (hx : x ∈ cmtNew A st st') :
    ∃ j c, A.sig j = true ∧ st'.shown j = some c ∧ c.rid = x ∧ NotLive st' x ∧
      ∃ b ∈ st'.bs, ∃ r ∈ b.runs, r.rid.expr = j ∧ specStarted A st' b r = true := by
  unfold cmtNew at hx
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.1 hx
  split at hj
  · rename_i hc
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hs, b, hb, r, hr, ⟨hre, hsp⟩, _⟩ := hc
    cases hsh : st'.shown j with
    | none => rw [hsh] at hj; cases hj
    | some c =>
      rw [hsh] at hj
      simp only [Option.map_some, Option.some.injEq] at hj
      subst hj
      exact ⟨j, c, hs, hsh, rfl, ((reach_ainv hA h').shown j c hsh).1, b, hb, r, hr, hre, hsp⟩
  · cases hj

end SvelteAsync.Full
