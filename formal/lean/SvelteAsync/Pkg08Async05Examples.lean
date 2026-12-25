/-
  Annex D.9 (SvelteAsync), work package 08-async-05: examples. The hypotheses of the theorems hold in
  reachable states and worlds of the component `compS` of `Pkg08Async03Examples.lean`,
  `<p>{s0} {s1} {await q(0, (getAbortSignal(), s0))} {await q(1, s1)}</p>`.
-/
import SvelteAsync.Pkg08Async05Exe
import SvelteAsync.Pkg08Async05Signals
import SvelteAsync.Pkg08Async03Examples

namespace SvelteAsync.Full.Pkg08Async05.Examples

open SvelteAsync (Rid)
open SvelteAsync.Full.Pkg08Async03 hiding Current
open SvelteAsync.Full.Pkg08Async03.Examples (compS compS_wf done)
open SvelteAsync.Full.Conn (openId)

/-- The hypothesis `SigSync` is satisfiable, by a component with an expression that calls
  `getAbortSignal()`. -/
theorem sigSync_example : SigSync compS ∧ compS.A.sig 0 = true :=
  ⟨fun _ _ => ⟨⟨_, rfl⟩, fun _ => trivial⟩, rfl⟩

/-- `Evl` for a run of an open batch, in a form that can be decided. -/
theorem evl_batch {s : Pkg08Async03.FSt Int} {x : Rid} (h : ∃ b ∈ s.st.bs, ∃ r ∈ b.runs, r.rid = x ∧ r.blk = false) : Evl s x := by
  obtain ⟨b, hb, r, hr, h1, h2⟩ := h
  exact ⟨r, h1, h2, .inl ⟨b, hb, hr⟩⟩

/-- The mounted component. -/
def mounted : TSt Int := texec compS (tinit compS) [done 0 0 0 100, done 0 1 1 200]

theorem mounted_reach : TReach compS mounted := texec_reach _ .init

/-- `s0 = 1` (batch 1): the run of batch 1 replaces the committed evaluation. -/
def one : TSt Int := texec compS mounted [.input (.update 1 [(0, 1)])]

theorem one_reach : TReach compS one := texec_reach _ mounted_reach

/-- The hypotheses of `aborted_iff` and `rerun_aborts` hold for the committed evaluation, which is replaced,
  and for the run of batch 1, which is current (async.abort.rerun). -/
theorem rerun_example : Evl one.s ⟨1, 0, 0⟩ ∧ ¬ Ab one ⟨1, 0, 0⟩ ∧ Cmt one.s.st ⟨0, 0, 0⟩ ∧ Ab one ⟨0, 0, 0⟩ :=
  ⟨evl_batch (by decide), by rw [← mem_aborts]; decide, ⟨_, rfl, rfl⟩, by rw [← mem_aborts]; decide⟩

/-- The hypothesis of `included_aborts`: batch 2 (`s0 = 2`) has the run of batch 1 in its view. -/
theorem included_example : Conf (fstart compS one.s (.input (.update 2 [(0, 2)]))).st ⟨1, 0, 0⟩ := by
  unfold Conf Overlap; decide

/-- The hypotheses of `commit_aborts`: a fork that overlaps the open batch 1 has evaluated expression 0; the
  committed evaluation and the run of batch 1 are in its view, and none of them is aborted by the fork
  (async.abort.fork-speculative, async.abort.fork-commit). -/
def withFork : TSt Int := texec compS one [.fork 2 [(0, 5)]]

theorem commitAborts_example : (∃ f, Pkg08Async03.findFork withFork.s 2 = some f ∧ (∃ y ∈ f.runs, y.rid.expr = 0) ∧
    ∃ a ∈ withFork.s.st.bs, a.id < f.id ∧ Overlap a f ∧ ∃ r ∈ a.runs, r.rid = ⟨1, 0, 0⟩ ∧ r.blk = false) ∧
    ¬ Ab withFork ⟨1, 0, 0⟩ ∧ Ab (tstep compS withFork (.commitFork 2)) ⟨1, 0, 0⟩ := by
  refine ⟨⟨_, rfl, by decide, by unfold Overlap; decide⟩, by rw [← mem_aborts]; decide, by rw [← mem_aborts]; decide⟩

/-- The hypotheses of `speculative`: a fork evaluates expression 0 twice, and its first run is aborted
  while the committed evaluation keeps its signal (async.abort.fork-speculative). -/
def specInputs : List (FEvent Int) := [.fork 1 [(0, 5), (1, 5)], .input (.update 2 [(0, 6)]), done 2 0 0 106]

theorem speculative_example : (∀ e ∈ specInputs, ∀ n, e ≠ .commitFork n) ∧
    Old (texec compS mounted specInputs).s.st ⟨0, 0, 0⟩ ∧ (∃ x ∈ aborts (texec compS mounted specInputs), x.bid = 1) := by
  refine ⟨?_, .inl rfl, by decide⟩
  intro e he n h
  simp only [specInputs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> cases h

-- two updates that write no common source: the later batch does not abort the run of the earlier one
#guard (aborts (texec compS one [.input (.update 2 [(1, 1)])])).eraseDups = [⟨0, 0, 0⟩]
-- the call of `fork()` aborts nothing, and `commit()` aborts the committed evaluation
#guard aborts (texec compS mounted [.fork 1 [(0, 5)]]) = []
#guard (aborts (texec compS mounted [.fork 1 [(0, 5)], .commitFork 1])).eraseDups = [⟨0, 0, 0⟩]

/-! ## Worlds -/

/-- The settlement of the run `q` of expression `j` in batch `b`. -/
def settle (w : World Int String) (b j q : Nat) (v : Int) : World Int String := settleW compS exJ w ⟨b, j, q⟩ v

def w0 : World Int String := settle (settle (initW compS exJ) 0 0 0 100) 0 1 1 200

theorem w0_reach : WReach compS exJ w0 := .settle _ _ (.settle _ _ .init)

/-- `fork(() => { s0 = 7 })`. -/
def fork7 (w : World Int String) : World Int String := (forkW compS exJ false w (.write 0 7 .done)).1

/-- A fork, whose run waits. -/
def w1 : World Int String := fork7 w0

theorem w1_reach : WReach compS exJ w1 := .fork _ _ w0_reach

/-- The hypotheses of `commit_unsettled` (async.fork.commit). -/
theorem unsettled_example : ∃ o f, w1.obj 1 = some o ∧ o.live = true ∧ Pkg08Async03.findFork w1.t.s 1 = some f ∧ ready f = false :=
  ⟨_, _, rfl, rfl, rfl, by decide⟩

/-- The work of the fork has settled. -/
def w2 : World Int String := settle w1 1 0 0 107

theorem w2_reach : WReach compS exJ w2 := .settle _ _ w1_reach

/-- The hypotheses of `commit_settled` and `commit_reads` (async.fork.commit). -/
theorem settled_example : ∃ o f, w2.obj 1 = some o ∧ o.live = true ∧ Pkg08Async03.findFork w2.t.s 1 = some f ∧ ready f = true ∧
    ∀ a ∈ w2.t.s.st.bs, a.id < 1 → ¬ Overlap a f :=
  ⟨_, _, rfl, rfl, rfl, by decide, by unfold Overlap; decide⟩

/-- An update of `s0` and `s1` waits, and a fork that overlaps it has settled: the hypotheses of
  `commit_overlap`, and after `commit()` those of `commit_hidden` (async.fork.commit). -/
def w3 : World Int String := settle (fork7 (flushW compS exJ (writeW compS (writeW compS w0 0 1) 1 1))) 2 0 0 107

theorem w3_reach : WReach compS exJ w3 := .settle _ _ (.fork _ _ (.flush (.write _ _ (.write _ _ w0_reach))))

theorem overlap_example : ∃ f, Pkg08Async03.findFork w3.t.s 2 = some f ∧ ready f = true ∧ ∃ a ∈ w3.t.s.st.bs, a.id < 2 ∧ Overlap a f :=
  ⟨_, rfl, by decide, by unfold Overlap; decide⟩

theorem hidden_example : ∃ o, (commitW compS exJ w3 2).obj 2 = some o ∧ o.sta = .committed ∧ ∃ b ∈ (commitW compS exJ w3 2).t.s.st.bs, 2 ∈ b.ids :=
  ⟨_, rfl, rfl, by decide⟩

/-- The hypotheses of `commit_later`, `promise_resolves` and `commit_again` hold after `commit()` of the fork
  of `w1`; that of `discard_after_commit` too. -/
def w4 : World Int String := commitW compS exJ w1 1

theorem w4_reach : WReach compS exJ w4 := .commit _ w1_reach

theorem later_example : w4.proms[0]? = some (1, .pending) ∧ (∃ o, w4.obj 1 = some o ∧ o.sta = .committed) ∧
    ∃ b ∈ w4.t.s.st.bs, 1 ∈ b.ids ∧ (∃ r ∈ b.runs, r.blk = false ∧ r.out = none ∧ ∀ x ∈ b.runs, x.rid ≠ r.rid → x.out.isSome = true) ∧
      ∀ a ∈ w4.t.s.st.bs, a.id < b.id → ¬ Overlap a b :=
  ⟨rfl, ⟨_, rfl, rfl⟩, by unfold Overlap; decide⟩

#guard (settle w4 1 0 0 107).proms = [(1, .resolved)]
#guard (commitW compS exJ w4 1).proms = [(1, .pending), (1, .pending)]

/-- The hypothesis of `commit_discarded`. -/
theorem discarded_example : ∃ o, (discardW compS exJ w1 1).obj 1 = some o ∧ o.sta = .discarded := ⟨_, rfl, rfl⟩

#guard (commitW compS exJ (discardW compS exJ w1 1) 1).proms = [(1, .rejected .discarded)]

/-- A later update of `s0` is committed: the hypotheses of `commit_superseded`. -/
def w5 : World Int String := settle (flushW compS exJ (writeW compS w1 0 3)) 2 0 0 103

theorem w5_reach : WReach compS exJ w5 := .settle _ _ (.flush (.write _ _ w1_reach))

theorem superseded_example : ∃ o, w5.obj 1 = some o ∧ o.gone = true ∧ o.sta ≠ .discarded :=
  ⟨_, rfl, by decide, by decide⟩

/-- The hypotheses of `covered_gone` and `commit_superseded_once`, stated without the mark of the fork object:
  the committed batch 2 has written the only source of the active fork 1, whose own run was still pending. -/
theorem covered_example : ∃ o, w5.obj 1 = some o ∧ o.sta = .active ∧ o.ws ≠ [] ∧ CoveredBy w5.t.s.st 1 o.ws [2] :=
  ⟨_, rfl, by decide, by decide, by decide, by decide, fun x hx => by
    have h : ∀ x ∈ ((w5.obj 1).map (·.ws)).getD [], ∃ d ∈ w5.t.s.st.done, d.src = x.src ∧ d.bid ∈ [2] ∧ 1 < d.bid := by decide
    exact h x hx⟩

#guard (commitW compS exJ w5 1).proms = [(1, .resolved)]
#guard (commitW compS exJ w5 1).val compS 0 = 3

/-- A fork that writes both sources, each of which a later batch of its own has written: no batch is
  discarded, and the hypothesis `NoEffect` of `commit_no_effect` holds for an active fork
  (async.fork.commit-superseded). -/
def w6 : World Int String :=
  let a := (forkW compS exJ false w0 (.write 0 7 (.write 1 7 .done))).1
  let b := settle (flushW compS exJ (writeW compS a 0 3)) 2 0 0 103
  settle (flushW compS exJ (writeW compS b 1 4)) 3 1 0 204

theorem w6_reach : WReach compS exJ w6 :=
  .settle _ _ (.flush (.write _ _ (.settle _ _ (.flush (.write _ _ (.fork _ _ w0_reach))))))

theorem noEffect_example : ∃ o, w6.obj 1 = some o ∧ o.live = true ∧ o.ws ≠ [] ∧ NoEffect compS w6 o :=
  ⟨_, rfl, by decide, by decide, fun x hx => .inl (by
    have h : ∀ x ∈ ((w6.obj 1).map (·.ws)).getD [], ∃ d ∈ w6.t.s.st.done, d.src = x.src ∧ 1 < d.bid := by decide
    exact h x hx)⟩

#guard (commitW compS exJ w6 1).val compS 0 = 3 ∧ (commitW compS exJ w6 1).val compS 1 = 4

/-- The hypotheses of `fork_flushes` and `fork_throws`: a change is pending, and the function returns, or
  writes and then throws (async.fork.timing, async.fork.throws). -/
def w7 : World Int String := writeW compS w0 1 5

theorem w7_reach : WReach compS exJ w7 := .write _ _ w0_reach

theorem flushes_example : w7.cur ≠ [] ∧
    (Fn.write 0 7 .done).run compS.A (flushW compS exJ w7).t.s.st.hist (flushW compS exJ w7).t.s.st.clock [] = ([(0, (7 : Int))], .ok ()) ∧
    (Fn.write 0 7 (.throw (.user 1))).run compS.A (flushW compS exJ w7).t.s.st.hist (flushW compS exJ w7).t.s.st.clock [] =
      ([(0, (7 : Int))], .error (.user 1)) :=
  ⟨by decide, rfl, rfl⟩

-- `fork(() => fork(() => {}))` throws `fork_timing`; when the inner error is caught, the outer fork is created
example : (forkW compS exJ false w0 (.fork .done (fun r => match r with | .ok _ => .done | .error e => .throw e))).2 = .error .timing := rfl
example : (forkW compS exJ false w0 (.fork .done (fun _ => .write 0 7 .done))).2 = .ok 1 := rfl

/-- The hypothesis of `abort_reason`: a lawful ECMAScript, and a world with an aborted signal
  (async.abort.reason). -/
theorem reason_example : exJ.Lawful ∧ (w4.sigs ⟨0, 0, 0⟩).aborted = true := ⟨exJ_lawful, by decide⟩

/-- The hypotheses of `rerun_signal`, `kept_signal` and `commit_signal`: `commit()` of the pending fork of `w1`
  aborts the signal of the committed evaluation, and not that of the run of the fork (async.abort.fork-commit). -/
theorem signal_example : Evl w4.t.s ⟨1, 0, 0⟩ ∧ (w4.sigs ⟨1, 0, 0⟩).aborted = false ∧ Cmt w1.t.s.st ⟨0, 0, 0⟩ ∧
    (w1.sigs ⟨0, 0, 0⟩).aborted = false ∧ (w4.sigs ⟨0, 0, 0⟩).aborted = true :=
  ⟨evl_batch (by decide), by decide, ⟨_, rfl, rfl⟩, by decide, by decide⟩

end SvelteAsync.Full.Pkg08Async05.Examples
