/-
  Annex D.9 (SvelteAsync), work package 08-async-03: examples. The component satisfies `Comp.WF`, and the
  hypotheses of the theorems hold in reachable states of it: a batch in the view of another one, a commit
  next to an earlier pending batch, a validation after a commit that starts a new run, a merge, batches
  committed in turn, and a superseded run.
-/
import SvelteAsync.Pkg08Async03Refine

namespace SvelteAsync.Full.Pkg08Async03.Examples

open SvelteReactivity (Graph)
open SvelteAsync (Rid)
open SvelteAsync.Full.Conn

/-- No synchronous derived. -/
def g0 : Graph Int := { fn := fun _ => .pure 0, eff := fun _ => .done, nEff := 0 }

/-- The requests: `s0`, and `s0 + s1`. -/
def req : Nat → KProg Int
  | 0 => .read (.sig (.src 0)) .pure
  | _ => .read (.sig (.src 0)) (fun x => .read (.sig (.src 1)) (fun y => .pure (x + y)))

/-- `<p>{s0} {s1} {await q(0, s0)} {await q(1, s0 + s1)}</p>`. -/
def app : App Int :=
  { g := g0, init := fun _ => 0, nA := 2, req := req,
    tmpl := [.openE "p", .tag (.read (.sig (.src 0)) .pure), .tag (.read (.sig (.src 1)) .pure), .aexp 0, .aexp 1, .closeE] }

/-- `app` with an effect that reads `s1`. -/
def comp : Comp Int := { A := app, nE := 1, ep := fun _ => .read (.sig (.src 1)) .pure }

/-- The hypothesis `Comp.WF` of the theorems is satisfiable. -/
theorem comp_wf : comp.WF where
  app :=
    { rpar_lt := fun B hB => Nat.pos_of_ne_zero hB
      rpar_unit := fun _ => rfl
      root := Nat.one_pos
      pb_unit := fun _ _ => ⟨Nat.one_pos, rfl⟩
      reads := by
        intro j
        match j with
        | 0 => exact ⟨(fun _ h => by cases h), fun _ => trivial⟩
        | j + 1 => exact ⟨(fun _ h => by cases h), fun _ => ⟨(fun _ h => by cases h), fun _ => trivial⟩⟩
      gate := fun _ _ hg => by cases hg
      tmpl := ⟨⟨(fun _ h => by cases h), fun _ => trivial⟩, ⟨(fun _ h => by cases h), fun _ => trivial⟩,
        by decide, rfl, rfl, by decide, rfl, rfl, trivial⟩ }
  eff := fun _ => ⟨(fun _ h => by cases h), fun _ => trivial⟩

/-- The settlement of the run `q` of expression `j` in batch `b`. -/
def done (b j q : Nat) (v : Int) : FEvent Int := .input (.resolve ⟨b, j, q⟩ v)

/-- The mounted component: both expressions have settled. -/
def mounted : FSt Int := fexec comp (finit comp) [done 0 0 0 100, done 0 1 1 200]

theorem mounted_reach : FReach comp mounted := fexec_reach _ .init

/-- `s1 = 5` (batch 1), then `s0 = 1` (batch 2): they do not overlap, and both evaluate expression 1. -/
def two : FSt Int := fexec comp mounted [.input (.update 1 [(1, 5)]), .input (.update 2 [(0, 1)])]

theorem two_reach : FReach comp two := fexec_reach _ mounted_reach

/-- `s0 = 1` (batch 1), then `s0 = 2` (batch 2): the second batch overlaps the first. -/
def same : FSt Int := fexec comp mounted [.input (.update 1 [(0, 1)]), .input (.update 2 [(0, 2)])]

theorem same_reach : FReach comp same := fexec_reach _ mounted_reach

/-- No expression of the component calls `getAbortSignal()`. -/
theorem comp_noSig (es : List (FEvent Int)) (s : FSt Int) : UnreplacedAll comp s es :=
  unreplaced_of_noSig (fun _ _ => rfl) es s

/-- `last_run`, its first case: the later batch commits while the earlier one waits, although both have
  evaluated expression 1 (async.batch.commit, async.batch.independent). -/
theorem independent_example : ∃ b ∈ (fexec comp two [done 2 0 0 101]).st.bs, ∃ r ∈ b.runs,
    r.rid = ⟨2, 1, 1⟩ ∧ r.blk = false ∧ r.out = none ∧ (∀ x ∈ b.runs, x.rid ≠ r.rid → x.out.isSome = true) ∧
      (∀ a ∈ (fexec comp two [done 2 0 0 101]).st.bs, a.id < b.id → ¬ Overlap a b) ∧
      ∃ a ∈ (fexec comp two [done 2 0 0 101]).st.bs, a.id < b.id ∧ ∃ r' ∈ a.runs, r'.rid.expr = r.rid.expr := by
  unfold Overlap
  decide

/-- `last_run`, its second case, and `supersede`: the later batch is done first (async.batch.merge,
  async.batch.supersede). -/
theorem supersede_example : ∃ b ∈ (fstart comp (fexec comp same [done 2 0 0 102]) (done 2 1 1 202)).st.bs, ready b = true ∧
    ∃ a ∈ (fstart comp (fexec comp same [done 2 0 0 102]) (done 2 1 1 202)).st.bs, a.id < b.id ∧ Overlap a b ∧
      ∃ r ∈ a.runs, r.out = none ∧ ∃ r' ∈ b.runs, r'.rid.expr = r.rid.expr := by
  unfold Overlap
  decide

/-- The hypotheses of `merge_order`. -/
theorem order_example : ∃ a ∈ same.st.bs, ∃ b ∈ same.st.bs, a.id < b.id ∧ Overlap a b := by
  unfold Overlap
  decide

/-- The inputs that settle the work of the two overlapping batches in their order. -/
def inOrder : List (FEvent Int) := [done 1 0 0 101, done 1 1 1 201, done 2 0 0 102, done 2 1 1 202]

/-- The hypotheses of `overlap_in_turn` (async.batch.overlap). -/
theorem overlap_example : InOrderAll comp same inOrder := by
  refine ⟨⟨⟨_, _, rfl⟩, ?_⟩, ⟨⟨_, _, rfl⟩, ?_⟩, ⟨⟨_, _, rfl⟩, ?_⟩, ⟨⟨_, _, rfl⟩, ?_⟩, trivial⟩ <;> decide

/-- The last run of batch 2 of `two` settles. -/
def last2 : FEvent Int := done 2 1 1 201

/-- The state before it. -/
def before2 : FSt Int := fexec comp two [done 2 0 0 101]

theorem before2_reach : FReach comp before2 := fexec_reach _ two_reach

/-- The hypotheses of `commit_now` and `batch_rebase`: an operation commits batch 2 while another batch is
  open, and in the state after the input expression 1 depends on a change of that batch
  (async.batch.rebase). -/
theorem rebase_example : ∃ s2 c b, OpStep comp (fstart comp before2 last2) s2 ∧ CommitStep comp (fstart comp before2 last2) s2 c ∧
    b ∈ (fstart comp before2 last2).st.bs ∧ b.id ≠ c.id ∧
    ∃ b' ∈ (fstep comp before2 last2).st.bs, b'.id = b.id ∧ Depends comp.A (fstep comp before2 last2).st b' 1 := by
  have h : ∃ c ∈ (fstart comp before2 last2).st.bs, ready c = true ∧
      (∀ a ∈ (fstart comp before2 last2).st.bs, a.id < c.id → ¬ ∃ w ∈ a.ws, ∃ w' ∈ c.ws, w.src = w'.src) ∧
      ∃ b ∈ (fstart comp before2 last2).st.bs, b.id ≠ c.id ∧ ∃ b' ∈ (fstep comp before2 last2).st.bs, b'.id = b.id ∧
        ∃ q ∈ (((fstep comp before2 last2).st.shown 1).map (·.deps)).getD [],
          bO comp.A (fstep comp before2 last2).st (ownView comp.A (fstep comp before2 last2).st b') b' q.1 ≠ some q.2 := by
    decide
  obtain ⟨c, hc, hr, hn, b, hb, hne, b', hb', hid, hq⟩ := h
  obtain ⟨s2, h1, h2⟩ := (commit_now comp_wf before2_reach hc hr hn).step
  refine ⟨s2, c, b, h1, h2, hb, hne, b', hb', hid, ?_⟩
  cases hs : (fstep comp before2 last2).st.shown 1 with
  | none => rw [hs] at hq; obtain ⟨q, hq, _⟩ := hq; cases hq
  | some x => rw [hs] at hq; exact ⟨x, hs, hq⟩

/-- The DOM as values. -/
def shown (s : FSt Int) : Option (List Int) :=
  (dom comp.A s.st).map (fun l => l.filterMap (fun t => match t with
    | .val v => v
    | _ => none))

/-- The started pending runs of the open batches. -/
def pend (s : FSt Int) : List (Nat × Int) :=
  ((s.st.bs.flatMap (·.runs)).filter (fun r => !r.blk && r.out.isNone)).map (fun r => (r.rid.expr, r.req))

#guard shown mounted = some [0, 0, 100, 200]
#guard mounted.elog = [(0, 0)]
-- nothing of an open batch shows, and its effects do not run (async.batch.wait)
#guard shown two = some [0, 0, 100, 200] ∧ two.elog = [(0, 0)] ∧ pend two = [(1, 5), (0, 1), (1, 1)]
-- the independent batch commits, and the earlier one is validated: its run read `s0 = 0`
-- (async.batch.independent, async.batch.rebase)
#guard shown (fexec comp two [done 2 0 0 101, done 2 1 1 201]) = some [1, 0, 101, 201]
#guard pend (fexec comp two [done 2 0 0 101, done 2 1 1 201]) = [(1, 6)]
#guard shown (fexec comp two [done 1 1 0 205]) = some [0, 5, 100, 205]
#guard (fexec comp two [done 1 1 0 205]).elog = [(0, 0), (0, 5)]
-- each batch in turn (async.batch.overlap)
#guard (List.range 5).map (fun k => shown (fexec comp same (inOrder.take k))) =
  [some [0, 0, 100, 200], some [0, 0, 100, 200], some [1, 0, 101, 201], some [1, 0, 101, 201], some [2, 0, 102, 202]]
-- the later batch first: it is merged, and its runs replace those of the earlier one
-- (async.batch.merge, async.batch.supersede)
#guard shown (fexec comp same [done 2 0 0 102, done 2 1 1 202]) = some [2, 0, 102, 202]
#guard shown (fexec comp same [done 2 0 0 102, done 2 1 1 202, done 1 0 0 101]) = some [2, 0, 102, 202]

/-- `s0 = 1, s1 = 5` (batch 1), then `s1 = 7` in a fork, committed after its work. -/
def forked : FSt Int := fexec comp mounted [.fork 1 [(1, 7)], .input (.update 2 [(1, 3)]), .input (.update 3 [(0, 1)])]

-- the writes of a fork are in no view (async.batch.view)
#guard pend forked = [(1, 3), (0, 1), (1, 1)]
-- a committed fork without pending work commits in the same input (async.batch.commit)
#guard shown (fexec comp forked [done 1 1 0 207, .commitFork 1]) = some [0, 7, 100, 207]

/-- `<p>{s0} {s1} {await q(0, (getAbortSignal(), s0))} {await q(1, s1)}</p>`. -/
def compS : Comp Int :=
  { A := { app with req := fun j => .read (.sig (.src j)) .pure, sig := fun j => decide (j = 0) }, nE := 0, ep := fun _ => .pure 0 }

/-- Batches 1 (`s0 = 1`), 2 (`s1 = 1`) and 3 (`s0 = 2, s1 = 2`). Batch 3 aborts the signal of the run of
  batch 1, so step 3 of CommitBatch merges it into batch 1 at once. -/
def jump : FSt Int := fexec compS (finit compS) [done 0 0 0 100, done 0 1 1 200, .input (.update 1 [(0, 1)]),
  .input (.update 2 [(1, 1)]), .input (.update 3 [(0, 2), (1, 2)])]

#guard jump.st.bs.map (·.ids) = [[1, 3], [2]]
-- batch 3 overlaps the earlier batch 2 and is committed before it: the hypothesis of `merge_order` about
-- step 3 is necessary (sec-commitbatch step 3, against the words of async.batch.merge)
#guard commitsOf (fexec compS jump [done 3 0 0 102, done 3 1 1 202]).st.log = [[1, 3]]
#guard (fexec compS jump [done 3 0 0 102, done 3 1 1 202]).st.bs.map (·.ids) = [[2]]

/-- The component with `getAbortSignal()` satisfies `Comp.WF`. -/
theorem compS_wf : compS.WF where
  app :=
    { rpar_lt := fun B hB => Nat.pos_of_ne_zero hB
      rpar_unit := fun _ => rfl
      root := Nat.one_pos
      pb_unit := fun _ _ => ⟨Nat.one_pos, rfl⟩
      reads := fun _ => ⟨(fun _ h => by cases h), fun _ => trivial⟩
      gate := fun _ _ hg => by cases hg
      tmpl := ⟨⟨(fun _ h => by cases h), fun _ => trivial⟩, ⟨(fun _ h => by cases h), fun _ => trivial⟩,
        by decide, rfl, rfl, by decide, rfl, rfl, trivial⟩ }
  eff := fun _ => trivial

/-- The state before batch 3 of `jump`. -/
def beforeJump : FSt Int := fexec compS (finit compS) [done 0 0 0 100, done 0 1 1 200, .input (.update 1 [(0, 1)]),
  .input (.update 2 [(1, 1)])]

/-- In `jump`, step 3 merges batch 3 past batch 2: the hypothesis `NotPastAll` of `merge_order_past` fails
  exactly there (async.batch.merge, sec-commitbatch step 3). -/
theorem jump_past : ¬ NotPast compS beforeJump (.input (.update 3 [(0, 2), (1, 2)])) (newBatch 2 [(1, 1)]) (newBatch 3 [(0, 2), (1, 2)]) :=
  fun h => h _ .refl (pastB_iff.1 (by decide))

/-- Two batches that write `s0`, of which the later one aborts the signal of the earlier one. -/
def beforeS : FSt Int := fexec compS (finit compS) [done 0 0 0 100, done 0 1 1 200, .input (.update 1 [(0, 1), (1, 1)])]

/-- The hypotheses of `merge_order_past` hold although step 3 does merge the later batch: the premise that
  step 3 finds nothing (`Unreplaced`) is not needed. The merge is that of `step3_merge`. -/
theorem past_example :
    NotPastAll compS (newBatch 1 [(0, 1), (1, 1)]) (newBatch 2 [(0, 2)]) beforeS
      [.input (.update 2 [(0, 2)]), done 2 0 0 102, done 1 1 1 201] ∧
    (findConflict compS.A (ffirst compS beforeS (.input (.update 2 [(0, 2)]))).st).isSome = true :=
  ⟨⟨not_past_of_free 3 (by decide), not_past_of_free 3 (by decide), not_past_of_free 3 (by decide), trivial⟩, by decide⟩

#guard shown (fexec compS beforeS [.input (.update 2 [(0, 2)]), done 2 0 0 102]) = some [0, 0, 100, 200]
#guard shown (fexec compS beforeS [.input (.update 2 [(0, 2)]), done 2 0 0 102, done 1 1 1 201]) = some [2, 1, 102, 201]

/-- The hypothesis of `wait_inputs`, with inputs that create two batches and a fork and settle a run
  (async.batch.wait). -/
theorem wait_example :
    dom comp.A (fexec comp mounted [.input (.update 1 [(0, 1)]), .input (.update 2 [(0, 2)]), done 1 0 0 101, .fork 3 [(1, 9)]]).st =
      dom comp.A mounted.st :=
  (wait_inputs comp_wf mounted_reach _ (by decide)).2.2 (by decide)

/-- The hypothesis of `view_evaluated`: expression 1 depends on a change of batch 2 of `two`. -/
theorem view_example : ∃ b ∈ two.st.bs, Depends comp.A two.st b 1 := by
  have h : ∃ b ∈ two.st.bs, ∃ q ∈ ((two.st.shown 1).map (·.deps)).getD [], bO comp.A two.st (ownView comp.A two.st b) b q.1 ≠ some q.2 := by
    decide
  obtain ⟨b, hb, hq⟩ := h
  refine ⟨b, hb, ?_⟩
  cases hs : two.st.shown 1 with
  | none => rw [hs] at hq; obtain ⟨q, hq, _⟩ := hq; cases hq
  | some x => rw [hs] at hq; exact ⟨x, hs, hq⟩

end SvelteAsync.Full.Pkg08Async03.Examples
