/-
  Annex D.1, package 07-reactivity-06: programs that satisfy the hypotheses of the theorems of the
  package, checked by evaluation (`#guard`), with both answers of the equivalences, so that the
  theorems are not about the trivial case.

  Clause references: sec-isdirty, sec-reactivity-equality, sec-scheduleselfinvalidation,
  sec-updatereaction, sec-reactivity-reading.
-/
import SvelteReactivity.Pkg07Reactivity06Command
import SvelteReactivity.Pkg07Reactivity06Ext

namespace SvelteReactivity.Pkg07Reactivity06.Examples

open SvelteReactivity

/-- Sources `s0`, `s1`; `d0` is half of `s0`, `d1` is `s1`, `d2` is `d0 + 1`. Effect 0 (pre) reads `d0`,
  then `d1`; effect 1 reads `s0` twice, and `s1` inside `untrack`; effect 2 reads `d1` and, if it is 5,
  writes `s1 = 6`; effect 3 reads `d2`. -/
def g : Graph Int where
  fn := fun k => match k with
    | 0 => .read (.src 0) (fun a => .pure (a / 2))
    | 1 => .read (.src 1) .pure
    | 2 => .read (.der 0) (fun a => .pure (a + 1))
    | _ => .pure 0
  nEff := 4
  parent := fun _ => none
  kind := fun e => if e = 0 then .pre else .user
  eff := fun e => match e with
    | 0 => .read (.der 0) (fun _ => .read (.der 1) (fun _ => .done))
    | 1 => .read (.src 0) (fun _ => .read (.src 0) (fun _ => .readU (.src 1) (fun _ => .done)))
    | 2 => .read (.der 1) (fun v => if v = 5 then .write 1 6 .done else .done)
    | 3 => .read (.der 2) (fun _ => .done)
    | _ => .done

/-- The hypotheses `Graph.Acyclic` and `Graph.Std` of the theorems hold (sec-createderived). -/
theorem g_acyclic : g.Acyclic := by
  intro d
  match d with
  | 0 => exact ⟨(fun j h => by cases h), fun _ => trivial⟩
  | 1 => exact ⟨(fun j h => by cases h), fun _ => trivial⟩
  | 2 => exact ⟨(fun j h => by cases h; decide), fun _ => trivial⟩
  | _ + 3 => exact trivial

theorem g_std : g.Std := ⟨rfl, fun _ v w h _ _ => by simpa [Graph.derEquals, g] using h⟩

/-- The state after a flush, however it ends. -/
def fl (st : St Int) : St Int := outState (flush g 1000 st)

theorem fl_reachable {st : St Int} (h : Reachable g st) : Reachable g (fl st) := by
  unfold fl
  cases hf : flush g 1000 st with
  | ok s => exact .flushOk 1000 h hf
  | depthExceeded s => exact .flushDepth 1000 h hf
  | error s => exact .flushError 1000 h hf

/-- After the first flush, with `s0 = 0` and `s1 = 0`. -/
def a : St Int := fl (init g (fun _ => 0))

/-- `s0 = 1`: `d0` stays 0. -/
def b : St Int := set g a 0 1

/-- `s0 = 2`: `d0` becomes 1. -/
def c : St Int := set g a 0 2

/-- `s1 = 5`: effect 2 writes `s1 = 6` after it read `d1`. -/
def d : St Int := set g a 1 5

/-- The states are met by the machine (hypotheses `Reachable` and `Met`). -/
theorem reachable : Reachable g a ∧ Reachable g b ∧ Reachable g c ∧ Reachable g d :=
  have h := fl_reachable (.init (fun _ => 0))
  ⟨h, .set 0 1 h, .set 0 2 h, .set 1 5 h⟩

theorem met : (∃ H, Met g H a) ∧ (∃ H, Met g H b) ∧ (∃ H, Met g H c) ∧ ∃ H, Met g H d :=
  ⟨Met.of_reachable g_std reachable.1, Met.of_reachable g_std reachable.2.1, Met.of_reachable g_std reachable.2.2.1,
    Met.of_reachable g_std reachable.2.2.2⟩

/-- Whether derived `k` is stale by a source (`SrcStale`). -/
def staleB (st : St Int) (k : Nat) : Bool :=
  (st.ds.val k).isNone || (st.ds.deps k).any (fun x => match x.sig with
    | .src i => decide (st.src.ver i ≠ x.ver)
    | .der _ => false)

/-- Whether a dependency of effect `e`, brought up to date, has another version (`maybe_dirty_check`). -/
def differs (st : St Int) (e : Nat) : Bool :=
  (st.effDeps e).any (fun x => decide (curVer st.src (bring g st.src [] (st.effDeps e) st.ds) x.sig ≠ x.ver))

-- the dependencies: each signal once, in the order of the first reads, without the untracked one
-- (get_dynamic, get_dedupe, run_reads)
#guard (List.range 4).map (fun e => sigs (a.effDeps e)) == [[.der 0, .der 1], [.src 0], [.der 1], [.der 2]]
#guard firsts (runReads g 1 a) == [.src 0] && runReads g 1 a == [.src 0, .src 0]

-- get_tracks: the write reaches effects 0, 1 and 3, not effect 2; the recursion over the lists agrees
#guard (List.range 4).map (fun e => decide ((setR g none 9 a 0 2).effStatus e ≠ .clean)) == [true, true, false, true]
#guard (List.range 4).map (fun e => decide (e ∈ (setR g none 9 a 0 2).sched)) == [true, true, false, true]
#guard !(g.srcEquals 0 2 (a.src.val 0)) && a.held == [] && (List.range 4).all a.live

-- maybe_dirty_check, check_order, evaluated_by_dependents: effect 0 is `maybe-dirty`; in `b` no version
-- differs and in `c` that of `d0`; the check of `c` stops there; it evaluates `d0` once
#guard b.effStatus 0 == .maybeDirty && c.effStatus 0 == .maybeDirty && b.effStatus 1 == .dirty
#guard !(isDirtyEff g b 0).1 && !(differs b 0) && (visit g b 0).log == b.log
#guard (isDirtyEff g c 0).1 && differs c 0 && (visit g c 0).log == c.log ++ [0]
#guard staleB b 0 && staleB c 0 && b.ds.runs 0 == 1 && (isDirtyEff g b 0).2.ds.runs 0 == 2
-- both dependencies of effect 0 changed: the check evaluates `d0` and not `d1`, which comes after it
#guard (isDirtyEff g (set g c 1 4) 0).2.ds.runs 0 == 2 && (isDirtyEff g (set g c 1 4) 0).2.ds.runs 1 == 1

-- the same for the derived `d2` (maybe_dirty_check_derived, check_order_derived)
#guard b.ds.status 2 == .maybeDirty && c.ds.status 2 == .maybeDirty && (a.ds.val 2).isSome
#guard (upd g b.src [] 2 b.ds).runs 2 == 1 && (upd g c.src [] 2 c.ds).runs 2 == 2

-- evaluated_in_order: in the flush of `c`, the traversal checks effect 0, and the user effects follow
#guard travList g == [0] && userRun g (pass g c) == [1, 3] && (pass g c).ds.runs 0 == 2 && (fl c).ds.runs 0 == 2

-- derived_keeps_version, equality_cutoff, write_cutoff: `d0` is evaluated again to 0
#guard staleB b 0 && b.ds.val 0 == some 0 && g.derEquals 0 (trueDer g b.src 0) 0
#guard (upd g b.src [] 0 b.ds).ver 0 == b.ds.ver 0 && (upd g c.src [] 0 c.ds).ver 0 != c.ds.ver 0
#guard a.effStatus 0 == .clean && !(a.dead 0) && a.failed == [] && (fl b).log == b.log ++ [1]

-- no_spurious_reruns: effects run again
#guard (fl c).log == [0, 1, 2, 3, 0, 1, 3]

-- unread_not_evaluated: over the writes and the flush of `s0`, `d1` is not evaluated
#guard (fl c).ds.runs 1 == 1 && (fl d).ds.runs 1 == 3

/-- No derived reads `d1` (hypothesis `NoReader`), in any state. -/
theorem noReader {H : Hist} {st : St Int} (h : Met g H st) : NoReader 1 st.ds := by
  intro x
  rcases (h.core g_acyclic g_std).tidy.order x with h0 | h0
  · rw [h0]; simp [sigs]
  · rw [h0, mem_firsts]
    match x with
    | 0 => simp [g, Prog.reads]
    | 1 => simp [g, Prog.reads]
    | 2 => simp [g, Prog.reads]
    | _ + 3 => simp [g, Prog.reads]

/-- Steps in which nothing reads `d1` (hypothesis `Unread`): a write of its dependency and a read of a
  source. -/
theorem unread {H : Hist} (h : Met g H a) : ∃ L b', Path g L (H, a) (H, b') ∧ L.length = 2 ∧ ∀ t ∈ L, Unread g 1 t := by
  have p1 : Micro g (.set 1) (H, a) (H, d) := .set H a 1 5
  have p2 := Micro.get (g := g) H d (.src 0)
  have h1 := h.path (.one p1)
  have h2 := h1.path (.one p2)
  refine ⟨_, _, .cons p1 (.cons p2 (.nil _)), rfl, fun t ht => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ht | ht <;> subst ht
  · exact ⟨noReader h1, trivial⟩
  · exact ⟨noReader h2, fun h => by cases h⟩

/-- The invariant of the state in which effect 2 runs (hypothesis of `self_invalidation_derived`). -/
theorem self_inv {st : St Int} (h : Reachable g st) : InvR g st (2 :: [0, 1, 3]) := by
  obtain ⟨h1, h2, h3, h4⟩ := InvR.all g (reachable_inv g g_acyclic g_std h)
  refine ⟨h1, h2, fun x hx hl => ?_, h4⟩
  obtain ⟨h5, h6⟩ := h3 x hx hl
  refine ⟨h5, Or.inr ?_⟩
  have h5 : x < 4 := h5
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

-- in `d` effect 2 reads `d1` as 5 and then writes `s1`: `d1`, brought up to date, has another version;
-- in `c` it writes nothing. It does not depend on `s1` directly
#guard !((runEff g 2 d).exc) && (runEff g 2 d).src.ver 1 != d.src.ver 1 && sigs ((runEff g 2 d).effDeps 2) == [.der 1]
#guard (isDirtyEff g (runEff g 2 d) 2).1 && differs (runEff g 2 d) 2 && (runEff g 2 d).sched.contains 2
#guard !(isDirtyEff g (runEff g 2 c) 2).1 && !(differs (runEff g 2 c) 2)
#guard readVers g 2 (g.eff 2) [] (runStart 2 d) == ((runEff g 2 d).effDeps 2).map (fun x => (x.sig, x.ver))
#guard (fl d).src.val 1 == 6 && (fl d).log == d.log ++ [0, 2, 0, 2]

/-! ### Writes from outside a reaction, writes in a flush and the reruns -/

/-- `s0 = 2` and `s1 = 4` written by the program, with step 4 of ScheduleEffect (sec-scheduleeffect). -/
def o : St Int := setOut g (setOut g a 0 2) 1 4

theorem reachOut : ReachOut g o := .set 1 4 (.set 0 2 (.flush 1000 (.init (fun _ => 0))))

-- check_order_direct: effect 1 reads `s0` directly; it is `maybe-dirty` after the write and found dirty
#guard (setOut g a 0 2).effStatus 1 == .maybeDirty && (set g a 0 2).effStatus 1 == .dirty
#guard (isDirtyEff g (setOut g a 0 2) 1).1 && a.effStatus 1 == .clean && (sigs (a.effDeps 1)).contains (.src 0)
#guard (fl o).log == (fl (set g (set g a 0 2) 1 4)).log

-- write_reaches: effect 2, which runs in the flush of `d`, writes `s1`; of the other effects only effect 0
-- reads `d1`; effect 2 itself is passed over by MarkReactions
#guard (List.range 4).map (fun e => decide (e ∈ (setR g (some 2) 9 a 1 9).sched)) == [true, false, false, false]

-- rerun_needs_change: in `b` no dependency of effect 0 has another version, and the visit does not run it
#guard (sigs (b.effDeps 0)).all (fun s =>
  decide (curVer (isDirtyEff g b 0).2.src (isDirtyEff g b 0).2.ds s ≤ curVer a.src a.ds s))
#guard (visit g b 0).log == b.log

-- flush_no_spurious: the flush of `c` adds the runs of the effects that read `s0`, and creates none
#guard (fl c).log.drop c.log.length == [0, 1, 3] && creates (fl c).ev == creates c.ev

end SvelteReactivity.Pkg07Reactivity06.Examples

/-! ### The extended machine: deriveds that catch and throw, `flushSync()` in an effect -/

namespace SvelteReactivity.Pkg07Reactivity06.ExtExamples

open SvelteReactivity
open SvelteReactivity.XM

/-- `d0` reads `s0`, `s1` inside `untrack` and `s0` again, and throws if `s0` is 7. Effect 0 reads `s2`, creates
  an effect that reads `s1`, reads `d0` and `s2` again. -/
def g : MG Int Nat Unit where
  x := { fn := fun k => if k = 0 then .read (.src 0) (fun x => .readU (.src 1) (fun _ => .read (.src 0) (fun _ =>
          match x with
          | .ok v => if v = 7 then .throw 1 else .ret v
          | .error e => .throw e))) else .ret 0,
         strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }
  kind := fun _ => .sync
  prog := fun t => if t = 0 then .read (.src 2) (fun _ => .spawn 1 (.read (.der 0) (fun _ =>
      .read (.src 2) (fun _ => .done none)))) else .read (.src 1) (fun _ => .done none)
  limit := 1000

theorem g_acyclic : g.x.Acyclic := by
  intro k
  unfold g
  dsimp only
  split
  · refine ⟨fun j h => (by cases h), fun x => ⟨fun j h => (by cases h), fun _ => ⟨fun j h => (by cases h), fun _ => ?_⟩⟩⟩
    cases x with
    | error e => trivial
    | ok v => dsimp only; split <;> trivial
  · trivial

/-- The function of effect 0 starts, and its state when it ended. -/
def u (s0 : Int) : MS Int Nat Unit := create 0 (MS.init (fun i => if i = 0 then s0 else 0))
def st (s0 : Int) : MS Int Nat Unit := startRun g 0 (u s0)
def r (s0 : Int) : MS Int Nat Unit := go g 9 (.exec (g.prog 0)) (st s0)

theorem st_good (s0 : Int) : XM.Good g (st s0) := by
  have h0 : XM.Good g (MS.init (fun i => if i = 0 then s0 else 0) : MS Int Nat Unit) :=
    ⟨.init _, fun e h => by simp [MS.init] at h, fun b hb => by simp [MS.init] at hb, fun h => by cases h⟩
  obtain ⟨p1, g1, hl, _⟩ := create_ok g h0 rfl (gi_all g h0 (E := []) (fun e he => absurd he (Nat.not_lt_zero e))) 0
  exact (startRun_ok g g_acyclic p1.good hl g1).1.good

-- ext_run_reads: the run ends normally; effect 0 depends on `s2` and `d0`, each once, and not on `s1`,
-- which the nested run read
#guard !(r 3).exc && ((r 3).effs 0).any (fun x => !x.dead && sigs x.deps == [.src 2, .der 0])
#guard trailE g 9 (g.prog 0) (st 3) == [.src 2, .der 0, .src 2]
#guard ((r 3).effs 1).any (fun x => sigs x.deps == [.src 1])

-- derived_records, derived_deps_ext: `d0` depends on `s0`, once, and not on `s1`; also if it threw
#guard sigs ((r 3).d.deps 0) == [.src 0] && ((r 3).d.dval 0).isSome && !(r 3).d.asg 0
#guard sigs ((r 7).d.deps 0) == [.src 0] && ((r 7).d.dval 0).any (fun x => match x with | .error e => e == 1 | .ok _ => false)

-- ext_write_tracks: a write of `s0` reaches effect 0 and not effect 1; one of `s1` effect 1 and not effect 0
#guard (r 3).live 0 && !(r 3).running 0 && !(r 3).dirtyB 0 && !(r 3).dirtyB 1
#guard [0, 1].map (wr g false (r 3) 0 5).dirtyB == [true, false] && [0, 1].map (wr g false (r 3) 1 5).dirtyB == [false, true]

end SvelteReactivity.Pkg07Reactivity06.ExtExamples

/-! ### Nested runs -/

namespace SvelteReactivity.Pkg07Reactivity06.Nested

open SvelteReactivity
open SvelteReactivity.XM

/-- Effect template 0 (pre) creates an effect of template 1, which runs at once and writes `s0 = 3`, and
  then reads `s0`. -/
def g : MG Int Nat Unit where
  x := { fn := fun _ => .ret 0, strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }
  kind := fun _ => .sync
  prog := fun t => if t = 0 then .spawn 1 (.read (.src 0) (fun _ => .done none)) else .write 0 3 (.done none)
  limit := 1000

theorem g_acyclic : g.x.Acyclic := fun _ => trivial

/-- The function of effect 0 starts. -/
def st : MS Int Nat Unit := startRun g 0 (create 0 (MS.init (fun _ => 0)))

/-- `st` is well formed (hypothesis `Good`). -/
theorem st_good : XM.Good g st := by
  have h0 : XM.Good g (MS.init (fun _ => (0 : Int)) : MS Int Nat Unit) :=
    ⟨.init _, fun e h => by simp [MS.init] at h, fun b hb => by simp [MS.init] at hb, fun h => by cases h⟩
  obtain ⟨p1, g1, hl, _⟩ := create_ok g h0 rfl (gi_all g h0 (E := []) (fun e he => absurd he (Nat.not_lt_zero e))) 0
  exact (startRun_ok g g_acyclic p1.good hl g1).1.good

/-- The child writes `s0` in the run of effect 0 (hypothesis `Wrote`). -/
theorem wrote : Wrote g 0 9 (.exec (g.prog 0)) st := by
  refine .child (by decide) (.spawn (by decide) (.write (by decide) rfl (by decide)))

/-- The other hypotheses of `nested_write_reruns` hold too, and so its conclusion. -/
theorem reruns : ((go g 9 (.exec (g.prog 0)) st).exc = false) ∧
    (go g 9 (.exec (g.prog 0)) st).dirtyB 0 = true ∧ 0 ∈ (go g 9 (.exec (g.prog 0)) st).sched := by
  have hx : (go g 9 (.exec (g.prog 0)) st).exc = false := by decide +kernel
  have hr : ∃ r, (go g 9 (.exec (g.prog 0)) st).effs 0 = some r ∧ r.dead = false ∧ Sig.src 0 ∈ r.deps.map (·.sig) := by
    have : ((go g 9 (.exec (g.prog 0)) st).effs 0).any
        (fun r => !r.dead && decide (Sig.src 0 ∈ r.deps.map (·.sig))) = true := by decide +kernel
    cases h1 : (go g 9 (.exec (g.prog 0)) st).effs 0 with
    | none => rw [h1] at this; cases this
    | some r =>
      rw [h1] at this
      simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
      exact ⟨r, rfl, this.1, this.2⟩
  obtain ⟨r, h1, h2, h3⟩ := hr
  exact ⟨hx, (nested_write_reruns g g_acyclic 9 (g.prog 0) st_good (f := ⟨0, [], [], false⟩) (fs := [])
    rfl hx wrote h1 h2 h3).2⟩

end SvelteReactivity.Pkg07Reactivity06.Nested
