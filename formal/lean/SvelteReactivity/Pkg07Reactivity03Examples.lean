/-
  Annex D.1, package 07-reactivity-03: programs that satisfy the hypotheses of the theorems of the package,
  and a counterexample for a CreateEffect that stores every returned value, checked by evaluation
  (`#guard`).

  Clause references: sec-runeffect, sec-destroyeffect, sec-effect-root, sec-pauseeffect,
  sec-resumeeffect.
-/
import SvelteReactivity.Pkg07Reactivity03Command
import SvelteReactivity.Pkg07Reactivity03Abort
import SvelteReactivity.Pkg07Reactivity03Keep

namespace SvelteReactivity.Pkg07Reactivity03.Examples

open SvelteReactivity SvelteReactivity.XM

/-! ### The machine `goO` -/

/-- Templates: 0, a root effect that creates 1; 1, a user effect that reads `s0`, creates 2, 3 and 4 and returns a
  function; 2, a user effect that requests a signal, creates 5 and returns a function; 3, the same without
  signal and child; 4, a root effect that creates 6; 5, an effect that reads nothing; 6, an effect that reads
  `s1`; both return a function; 7, an effect that reads `s0` and returns an object
  (sec-reactivity-effect-records). -/
def prog : Nat → OP Int Nat
  | 0 => .spawn 1 (.spawn 7 (.ret .undef))
  | 1 => .read (.src 0) (fun _ => .spawn 2 (.spawn 3 (.spawn 4 (.ret (.fn [])))))
  | 2 => .signal (.spawn 5 (.ret (.fn [])))
  | 3 => .ret (.fn [])
  | 4 => .spawn 6 (.ret (.fn []))
  | 5 => .ret (.fn [])
  | 6 => .read (.src 1) (fun _ => .ret (.fn []))
  | _ => .read (.src 0) (fun _ => .ret .obj)

/-- The program with a given step 8.a (`OG.keep`, sec-runeffect). -/
def gk (keep : Rv Int → Bool) : OG Int Nat Unit where
  x := { fn := fun _ => .ret 0, strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }
  kind := fun t => if t = 0 ∨ t = 4 then .root else .user
  prog := prog
  limit := 100
  keep := keep

def g : OG Int Nat Unit := gk Rv.callable

/-- `OG.Std` holds for the specification (sec-runeffect). -/
theorem g_std : g.Std := fun _ => rfl

/-- The states after mounting 0 and flushing until nothing is scheduled (sec-flush). -/
def s1 (g : OG Int Nat Unit) : OS Int Nat Unit := runOp g 200 (.flush 200) (runOp g 200 (.mount 0 200) (OS.init (fun _ => 0)))
def st : OS Int Nat Unit := s1 g

theorem st_reach : OReach g st := by
  unfold st s1
  exact .step _ _ (.step _ _ (.init _))
theorem st_ok : Ok st := st_reach.ok g_std

/-- The number of the effect of template `t` (each runs once). -/
def num (t : Nat) : Nat := ((List.range st.m.next).find? (fun e => (st.m.effs e).any (fun r => r.t == t))).getD 99

-- effects: 0 root, 1 = template 1, 2 = 7, 3 = 2, 4 = 3, 5 = 4 (root), 6 = 6, 7 = 5
#guard (List.range 8).map num == [0, 1, 3, 4, 5, 7, 6, 2]
#guard (st.m.effs 1).map (·.kids) == some [3, 4, 5]

/-- An event as a pair, for the comparisons (sec-reactivity-effect-records). -/
def show' : MEv Unit → String × Nat
  | .create e _ _ => ("create", e)
  | .start e _ => ("run", e)
  | .stop e _ _ => ("end", e)
  | .teardown e => ("td", e)
  | .destroy e => ("destroy", e)
  | .abort ⟨.eff e, _, _, _⟩ => ("abort", e)
  | .abort ⟨.der e, _, _, _⟩ => ("dabort", e)

-- `teardown_on_destroy`, `teardown_order`, `abort_before_teardowns`: the destruction of effect 1
#guard (destroyEv g.mg st.m 1).map show' ==
  [("abort", 3), ("td", 7), ("destroy", 7), ("td", 3), ("destroy", 3), ("td", 4), ("destroy", 4), ("td", 1), ("destroy", 1)]
#guard ((runOp g 200 (.destroy 1 200) st).m.ev.drop st.m.ev.length).map show' == (destroyEv g.mg st.m 1).map show'

-- `rerun_order`: the re-run of effect 1, in a state in which no exception propagates
#guard !st.m.exc && (st.m.effs 1).any (fun r => !r.dead && r.td.isSome)
#guard ((goO g 200 (.runE 1) st).m.ev.drop st.m.ev.length).map show' ==
  [("abort", 3), ("td", 7), ("destroy", 7), ("td", 3), ("destroy", 3), ("td", 4), ("destroy", 4), ("td", 1), ("run", 1),
   ("create", 8), ("create", 9), ("create", 10), ("run", 10), ("create", 11), ("end", 10), ("end", 1)]

-- the hypotheses of `abort_before_teardowns`
#guard (st.m.effs 3).any (fun r => r.req) && st.m.stk.all (fun f => f.e != 3)

/-- `signal_requested` (sec-getabortsignal): a second run of effect 3 (template 2) has begun, which has no controller
  yet; the statement that requests a signal leads to `Asked` for that run. -/
def asking : OS Int Nat Unit := st.up (startRun g.mg 3)
#guard (asking.m.stk.head?).any (fun f => f.e == 3) && (asking.m.effs 3).any (fun r => r.runs == 2 && !r.req)
#guard ((goO g 1 (.exec (.signal (.ret .undef))) asking).m.effs 3).any (fun r => r.runs == 2 && r.req)
-- `signal_kept`, `signal_kept_ops`: `Asked 3 0` holds in `st`
#guard (st.m.effs 3).any (fun r => r.req && r.runs == 1)

/-- `teardown_once`, `teardown_has_run`, `destroyed_never_starts`: no effect of the program is re-entered
  (`not_reentered`, sec-updatereaction). -/
def after : OS Int Nat Unit := runOp g 200 (.destroy 1 200) (runOp g 200 (.flush 200) (runOp g 200 (.set 0 5) st))
#guard (List.range after.m.next).all (fun e => match Ph.go e .none after.m.ev with | some .re => false | some _ => true | _ => false)
#guard (after.m.ev.countP (fun a => show' a == ("td", 1)), after.m.ev.countP (fun a => show' a == ("run", 1))) == (2, 2)

-- `signal_kept_ops`: the re-run of effect 1 aborted the controller of effect 3
#guard (after.m.ev.drop st.m.ev.length).any (fun a => show' a == ("abort", 3))

-- `root_not_destroyed`, `root_subtree_untouched`: root effect 5, created by effect 1, and its effect 6
#guard isRootB g.mg st.m 5 && (st.m.effs 5).any (fun r => !r.dead && r.kids == [6])
#guard (after.m.effs 5).any (fun r => !r.dead) && (after.m.effs 6).any (fun r => !r.dead) && (after.m.effs 1).any (·.dead)

/-- The numbers grow downwards in the effect tree (sec-createeffect), so the creator of a root effect is not in
  its subtree: the hypothesis of `root_subtree_untouched`. -/
theorem desc_le {s : MS Int Nat Unit} (hw : WF s) {r x : Nat} (h : Desc s r x) : r ≤ x := by
  induction h with
  | self => exact Nat.le_refl _
  | kid h1 h2 _ ih => exact Nat.le_trans (Nat.le_of_lt (hw.kids _ _ _ h1 h2)) ih

example : ¬ Desc st.m 5 1 := fun h => absurd (desc_le st_ok.wf h) (by decide)

-- `write_schedules`: effect 6 after the destruction of effect 1
#guard (after.m.effs 6).any (fun r => r.deps.any (fun d => decide (d.sig = .src 1) && d.ver ≤ after.m.d.wv)) &&
  !(g.x.srcEquals 1 9 (after.m.d.sval 1))
#guard (((runOp g 200 (.flush 200) (runOp g 200 (.set 1 9) after)).m.ev.drop after.m.ev.length).map show').take 2 == [("td", 6), ("run", 6)]

/-- `keeps_running`, `write_runs`, `root_teardown_kept`, `flush_settles_o`: the deriveds of the program read nothing
  (sec-executederived). -/
theorem g_acyclic : g.x.Acyclic := fun _ => trivial
theorem after_reach : OReach g after := .step _ _ (.step _ _ (.step _ _ st_reach))
-- effect 6 below the surviving root effect 5, whose creator was destroyed: the write of `s1`, no exception, `held` empty
#guard !(g.x.srcEquals 1 9 (after.m.d.sval 1)) && (runOp g 200 (.set 1 9) after).m.held.isEmpty &&
  !(goO g 200 .flush (runOp g 200 (.set 1 9) after)).m.exc
#guard (runOp g 200 (.flush 200) (runOp g 200 (.set 1 9) after)).m.effs 6 |>.any (fun r => !r.dead)
-- the root effect 5 holds its teardown until it is destroyed itself
#guard (st.m.effs 5).any (fun r => r.ran && r.td.isSome) && (after.m.effs 5).any (fun r => r.td.isSome)
#guard after.m.ev.all (fun a => show' a != ("td", 5)) &&
  (runOp g 200 (.destroy 5 200) after).m.ev.any (fun a => show' a == ("td", 5))

-- `rerun_teardowns`: the teardowns of the children of effect 1; not those below the root effect 5
#guard (kidsEv g.mg st.m [3, 4, 5]).map show' ==
  [("abort", 3), ("td", 7), ("destroy", 7), ("td", 3), ("destroy", 3), ("td", 4), ("destroy", 4)]

-- `no_dependencies`: effect 7 (template 5) reads nothing
#guard (st.m.effs 7).any (fun r => !r.dead && r.ran && !r.forced && r.deps.length == 0) && runsOf st.m 7 == 0
-- `reads_nothing`: its run in progress
def running : OS Int Nat Unit := st.up (startRun g.mg 7)
#guard running.m.stk.length == 1 && (running.m.stk.head?).any (fun f => f.e == 7 && f.acc.length == 0)

-- `non_function_return`: effect 2 (template 7) returns an object; its re-run and destruction raise nothing
#guard (st.m.effs 2).any (fun r => r.td.isNone)
#guard !(goO g 200 .flush (runOp g 200 (.set 0 5) st)).m.exc && !(goO g 200 (.destroyE 2) st).m.exc

/-- Step 8.a that stores every value but `undefined` (against sec-runeffect). -/
def gBad : OG Int Nat Unit := gk (fun v => match v with | .undef => false | _ => true)

/-- `OG.Std` is needed (req reactivity.effect.non-function-return): `gBad` is not standard, and the re-run and the
  destruction of the effect that returned an object throw. -/
example : ¬ gBad.Std := fun h => absurd (h .obj) (by decide)
#guard (goO gBad 200 .flush (runOp gBad 200 (.set 0 5) (s1 gBad))).m.exc && (goO gBad 200 (.destroyE 2) (s1 gBad)).m.exc

/-! ### Paused effects -/

/-- Effect 1 (a branch) with the effects 2 (reads `s0`), 3 (a branch) with 4 (reads `s0`), and 5 (a root effect)
  with 6 (reads `s0`) (sec-pauseeffect). -/
def tree : Graph Int where
  fn := fun _ => .pure 0
  nEff := 7
  parent := fun e => if e = 0 then none else if e = 1 then some 0 else if e = 4 then some 3 else if e = 6 then some 5 else some 1
  kind := fun e => if e = 0 ∨ e = 5 then .root else if e = 1 ∨ e = 3 then .branch else .user
  eff := fun e => if e = 2 ∨ e = 4 ∨ e = 6 then .read (.src 0) (fun _ => .done) else .done

theorem tree_acyclic : tree.Acyclic := fun _ => trivial
theorem tree_std : tree.Std := by
  refine ⟨rfl, fun k v w _ h1 h2 => ?_⟩
  obtain ⟨_, h1⟩ := h1
  obtain ⟨_, h2⟩ := h2
  exact h1.symm.trans h2

def fl (s : SvelteReactivity.St Int) : SvelteReactivity.St Int := (Pkg05DerivedEffects06.flush tree (fun _ => []) 100 10 s).state
def mounted : SvelteReactivity.St Int := fl (SvelteReactivity.init tree (fun _ => 0))
/-- Branch 1 paused, `s0` written, flushed (sec-pauseeffect). -/
def paused : SvelteReactivity.St Int := pause tree 1 mounted
def written : SvelteReactivity.St Int := fl (SvelteReactivity.set tree paused 0 5)

theorem written_reach : Pkg05DerivedEffects06.Reach tree written := .flush _ _ _ (.set _ _ (.pause _ (.flush _ _ _ (.init _))))

/-- `inert_not_run`: `written` is later than `paused` (sec-traverseeffecttree). -/
theorem written_later : Later tree 2 paused written := .flush _ _ _ (.set _ _ .refl)

-- effects 1 to 4 are inert, the root effect 5 and its effect 6 are not; only 6 runs
#guard (List.range 7).map paused.inert == [false, true, true, true, true, false, false]
#guard written.ev.drop paused.ev.length == [.run 6 false]

/-- `pause_covers` for effect 4, `resume_covers` for effects 2 and 4 (sec-pauseeffect, sec-resumeeffect). -/
example : Paused tree 1 4 :=
  .kid (.kid .top (p := 1) (c := 3) (by decide) (by decide)) (by decide) (by decide)
theorem two_resumed : Resumed tree written 1 2 := .kid .top (by decide) (by decide +kernel)

-- `resume_schedules`, `resume_flush`: the hypotheses for effect 2, and what follows
#guard written.inert 2 && !written.dead 2 && !written.failed.contains 2 && written.held == [] && !written.paused 2
#guard (written.effDeps 2).any (fun d => decide (d.sig = .src 0) && decide (d.ver < written.src.ver 0))
#guard (resume tree 1 written).live 2 && (resume tree 1 written).sched.contains 2
#guard (fl (resume tree 1 written)).ev.drop written.ev.length == [.run 2 false, .run 4 false]
-- an effect whose dependency did not change does not run when it is resumed
#guard (fl (resume tree 1 (fl paused))).ev.drop paused.ev.length == []

end SvelteReactivity.Pkg07Reactivity03.Examples
