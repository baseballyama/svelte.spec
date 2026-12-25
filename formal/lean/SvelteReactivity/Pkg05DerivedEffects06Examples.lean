/-
  Annex D.1, package 05-derived-effects-06: examples that satisfy the hypotheses of the theorems of
  the package (sec-effect-ordering, sec-effect-root, sec-derived-equality), and the programs of its
  counterexamples, checked by evaluation (`#guard`).

  Clause references: sec-effect-ordering, sec-processbatch, sec-traverseeffecttree,
  sec-runusereffects, sec-invokeerrorboundary, sec-runteardown, sec-createeffect.
-/
import SvelteReactivity.Pkg05DerivedEffects06Command
import SvelteReactivity.Pkg05DerivedEffects06Elsewhere
import SvelteReactivity.Pkg05DerivedEffects06Spawn
import SvelteReactivity.Pkg05DerivedEffects06Nested

namespace SvelteReactivity.Pkg05DerivedEffects06.Examples

open SvelteReactivity

/-- No clean effect is collected (`userRunQ`): the choice of the algorithm for these programs. -/
def none' : St Int → List Nat := fun _ => []

/-- An `$effect.root` (0) with a `$effect.pre` (1) that reads `s0`, an `$effect` (2) that writes `s1`
  from `s0`, and an `$effect` (3) that reads both, whose teardown writes `s2`
  (sec-effect-ordering). -/
def tree : Graph Int where
  fn := fun _ => .pure 0
  nEff := 4
  parent := fun e => if e = 0 then none else some 0
  kind := fun e => if e = 0 then .root else if e = 1 then .pre else .user
  eff := fun e => match e with
    | 1 => .read (.src 0) (fun _ => .done)
    | 2 => .read (.src 0) (fun v => .write 1 v .done)
    | 3 => .read (.src 0) (fun _ => .read (.src 1) (fun _ => .done))
    | _ => .done
  teardown := fun e _ => if e = 3 then some (.write 2 7 (.read (.src 2) (fun _ => .done))) else none

/-- The hypotheses `Graph.Acyclic` and `Graph.Std` hold (sec-createderived). -/
theorem tree_acyclic : tree.Acyclic := fun _ => trivial

theorem tree_std : tree.Std := by
  refine ⟨rfl, fun k v w _ h1 h2 => ?_⟩
  obtain ⟨_, h1⟩ := h1
  obtain ⟨_, h2⟩ := h2
  exact h1.symm.trans h2

/-- The numbers of `tree` are its pre-order (hypothesis of `order_siblings`,
  `order_pre_before_user` and `nested_pre_first`, sec-reactivity-effect-records). -/
theorem tree_preorder : Preorder tree := by
  have hp : ∀ c p, tree.parent c = some p → p = 0 ∧ c ≠ 0 := by
    intro c p h
    simp only [tree] at h
    split at h
    · cases h
    · rename_i hc; cases h; exact ⟨rfl, hc⟩
  refine ⟨fun c p h => by have := hp c p h; omega, fun p c x hb h1 _ => ?_⟩
  have : p = 0 := by
    cases hb with
    | refl => omega
    | @child q _ hq hc =>
      have := (hp _ _ hc).1; subst this
      cases hq with
      | refl => rfl
      | child _ h0 => exact absurd rfl (hp _ _ h0).2
  subst this
  exact .child .refl (by simp only [tree]; rw [ite_eq_right (by omega)])

/-- The state after a flush of `st`. -/
def fl (g : Graph Int) (st : St Int) : St Int := (flush g none' 1000 10 st).state

/-- `tree` mounted, then a write of `s0`. -/
def mounted : St Int := fl tree (init tree (fun _ => 0))
def changed : St Int := set tree mounted 0 5

/-- `changed` is reachable, so the hypotheses `InvF`, `InvH` and `Anchor` of the theorems hold for it
  (`reach_inv`, `InvF.start`, `reach_anchor`; sec-flush). -/
theorem changed_reach : Reach tree changed := .set 0 5 (.flush none' 1000 10 (.init _))

example : InvF tree (flushStart changed) := InvF.start tree (reach_inv tree tree_acyclic tree_std changed_reach)
example : ∃ a, Anchor tree changed a := reach_anchor tree changed_reach

-- `stale_runs_in_phase1`, `nested_pre_first`: the pre effect 1 is live and its dependency newer
#guard changed.live 1 && (changed.effDeps 1).any (fun d => d.sig = .src 0 && d.ver < changed.src.ver 0) &&
  !(pass tree (flushStart changed)).exc && !changed.failed.contains 1
#guard phase1 tree (flushStart changed) == [.run 1 false]

-- `observed_write`: the user effect 3 runs in phase 2 after effect 2 wrote `s1`, and does not run
-- again; `order_rounds`: the flush settles
#guard phase2 tree none' (flushStart changed) == [.run 2 false, .teardown 3 false, .run 3 true]
#guard (fl tree changed).ev.drop changed.ev.length ==
  [.run 1 false, .run 2 false, .teardown 3 false, .run 3 true]
#guard ((fl tree changed).effDeps 3).map (·.val) == [5, 5]

-- `teardown_write`: a teardown writes `s2`, reads the value back, and the write is kept
#guard (hist (flushW tree none' 1000 10 changed)).any (fun x => match x with | .tw 2 7 => true | _ => false)
#guard (hist (flushW tree none' 1000 10 changed)).any (fun x => match x with | .rd _ 7 => true | _ => false)
#guard (fl tree changed).src.val 2 == 7

-- `flushStarts`: the flush has one round, so no later round visits the effect 3, and `observed_write`
-- says that it is not touched again; the flush of `selfInc` below has four rounds, the last three
-- of which are the possible visits of `Ended` after the first
#guard (flushStarts tree none' 10 1000 (flushStart changed)).length == 1
#guard (flushStarts tree none' 10 1000 (step tree none' (flushStart changed))).isEmpty

/-- One `$effect` that increments `s0` up to 3 (`self_write_dirty`, `self_invalidation`), or that
  writes `s1` without reading it (`pure_writer`) (sec-effect-ordering). -/
def selfInc : Graph Int where
  fn := fun _ => .pure 0
  nEff := 1
  eff := fun _ => .read (.src 0) (fun v => .write 0 (min (v + 1) 3) .done)

def pureWrite : Graph Int where
  fn := fun _ => .pure 0
  nEff := 1
  eff := fun _ => .read (.src 0) (fun v => .write 1 (v + 1) .done)

/-- The state at the first visit of the effect 0 of `g` in the first flush, and after its run. -/
def visit0 (g : Graph Int) : St Int := { pass g (flushStart (init g (fun _ => 0))) with prev := fun _ => none }
def ran0 (g : Graph Int) : St Int := runBody g 0 (isDirtyEff g (visit0 g) 0).2

#guard (visit0 selfInc).live 0 && (isDirtyEff selfInc (visit0 selfInc) 0).1 && !(ran0 selfInc).exc
#guard decide ((ran0 selfInc).src.ver 0 ≠ (visit0 selfInc).src.ver 0) && (sigs ((ran0 selfInc).effDeps 0)).contains (.src 0)
#guard (ran0 selfInc).effStatus 0 = .dirty
#guard (runs (fl selfInc (init selfInc (fun _ => 0))).ev).length == 4
#guard (flushStarts selfInc none' 10 1000 (flushStart (init selfInc (fun _ => 0)))).length == 4
#guard decide ((ran0 pureWrite).src.ver 1 ≠ (visit0 pureWrite).src.ver 1) && (ran0 pureWrite).effStatus 0 = .clean
#guard (runs (fl pureWrite (init pureWrite (fun _ => 0))).ev).length == 1

/-- An effect that never settles (hypothesis `Busy` of `depth_thrown`, effect.update-depth). -/
def forever : Graph Int where
  fn := fun _ => .pure 0
  nEff := 1
  eff := fun _ => .read (.src 0) (fun v => .write 0 (v + 1) .done)

def at' (g : Graph Int) (n : Nat) : St Int := rounds g none' n (flushStart (init g (fun _ => 0)))

#guard (List.range 20).all (fun j => !decide (settled (at' forever j)) && !(at' forever (j + 1)).exc)
#guard !decide (settled (at' forever 20)) && (at' forever 20).sched.getLast? == some 0 && !(at' forever 20).dead 0
#guard (match flush forever none' 20 10 (init forever (fun _ => 0)) with | .depthExceeded _ => true | _ => false)

/-- There is no error boundary in `forever` (hypothesis of `depth_thrown` and `raise_unhandled`). -/
theorem forever_unhandled (st : St Int) (e : Nat) : ∀ b, ¬ Handler forever st e b := by
  intro b h
  cases h with
  | here h _ => cases h
  | up _ h => cases h

/-- An `$effect` (0) that never settles, with an error boundary (1) created by each of its runs, whose
  content (2) does not settle either (sec-invokeerrorboundary, sec-reactivity-update-depth). -/
def boundaries : Graph Int where
  fn := fun _ => .pure 0
  nEff := 3
  parent := fun e => if e = 0 then none else some (e - 1)
  kind := fun e => if e = 1 then .branch else .user
  boundary := fun e => e == 1
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun v => .write 0 (v + 1) .done)
    | 2 => .read (.src 1) (fun v => .write 1 (v + 1) .done)
    | _ => .done

/-- The hypotheses of `raise_handled` and `depth_handled`: the boundary 1 handles an exception of 2. -/
theorem boundaries_handler (st : St Int) (h : st.dead 1 = false) : Handler boundaries st 2 1 :=
  .up (by simp [boundaries]) (by simp [boundaries]) (by omega) (by simp [boundaries]) (.here (by simp [boundaries]) h)

#guard (at' boundaries 20).sched.getLast? == some 2 && !(at' boundaries 20).dead 2 && !(at' boundaries 20).dead 1 &&
  (at' boundaries 20).effRan 1 && !decide (settled (at' boundaries 20))

-- **The hard limit stops this flush**: in every round after the round limit the boundary handles the
-- error and the run of effect 0 creates it again, until the flush throws the error itself after the
-- 50 rounds of the hard limit (step 5.a.ii of sec-processbatch). The hypotheses of `hard_limit`.
instance (k : Nat) (st : St Int) : Decidable (Over boundaries none' k st) := by
  induction k generalizing st with
  | zero => exact isTrue trivial
  | succ k ih => unfold Over; exact @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (ih _)))

#guard decide (Over boundaries none' 50 (at' boundaries 20)) &&
  !decide (settled (overs boundaries none' 50 (at' boundaries 20)))
#guard (match flush boundaries none' 20 50 (init boundaries (fun _ => 0)) with | .depthExceeded _ => true | _ => false)

/-- The counterexample to effect.order.rounds in the algorithms: effect 0 increments `s0` up to 3
  and effect 1 reads it. After a write from outside, the second round of the flush has already
  collected effect 1 (`Cmd.queued`), which is clean, and the write of effect 0 in that round runs
  it in the same round. -/
def collected : Graph Int where
  fn := fun _ => .pure 0
  nEff := 2
  eff := fun e => .read (.src 0) (fun v => if e = 0 then .write 0 (min (v + 1) 2) .done else .done)

def collectedSt : St Int := set collected (fl collected (init collected (fun _ => 0))) 0 0

#guard ((Cmd.queued collected 2 100 (flushStart collectedSt) [] []).map (·.2)) == [[], [1], [1]]
#guard runs ((flush collected (Cmd.queueOf (Cmd.queued collected 2 100 (flushStart collectedSt) [] [])) 100 0
    collectedSt).state.ev.drop collectedSt.ev.length) == [0, 1, 0, 1, 0]
#guard runs ((flush collected none' 100 0 collectedSt).state.ev.drop collectedSt.ev.length) == [0, 1, 0, 0, 1]

/-! ### The extended machine -/

/-- A `$effect.root` (0) whose function creates an `$effect.pre` (1) and an `$effect` (2)
  (sec-effect-root). -/
def mg : XM.MG Int Nat Unit where
  x := { fn := fun _ => .ret 0, strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }
  kind := fun t => if t = 0 then .root else if t = 1 then .sync else .user
  prog := fun t => if t = 0 then .spawn 1 (.spawn 2 (.done none)) else .read (.src 0) (fun _ => .done none)
  limit := 100

/-- The hypothesis of `root_creates`: the functions that run outside a flush call no `flushSync()`. -/
example : ∀ t, True → NoFlush mg (fun _ => True) (mg.prog t) := by
  intro t _
  by_cases h : t = 0
  · subst h; exact .spawn (fun _ => trivial) (.spawn (fun _ => trivial) (.done _))
  · simp only [mg, ite_eq_right h]; exact .read (fun _ => .done _)

/-- `mg` mounted from an event handler, before the flush. -/
def mst : XM.MS Int Nat Unit := (XM.TopOp.mount 0 100).run mg (XM.MS.init (fun _ => 0))

example : XM.MReach mg mst := .step _ (.init _)

-- `LiveRoot` (hypothesis of `root_survives`), `flush_starts`: the user effect 2 has not started
#guard mst.live 0 && ((mst.effs 0).map (fun r => decide (mg.kind r.t = .root)) == some true)
#guard !(XM.go mg 100 (.spawn 0) (XM.MS.init (fun _ => 0))).exc && !(XM.go mg 100 .flush mst).exc
#guard mst.ev.all (fun x => match x with | .start 2 _ => false | _ => true) && !mst.held.contains 2 &&
  ((XM.TopOp.flush 100).run mg mst).live 2
#guard ((XM.TopOp.flush 100).run mg mst).ev.any (fun x => match x with | .start 2 _ => true | _ => false)

/-! ### State proxies -/

section
open StateExt StateExt.Cmd Cmd

/-- `let x = $state({ a: 1, b: 2 })` with an effect that reads `x` (0) and one that reads `x.a` (1)
  (sec-state-proxy). -/
def lit : Lean.Json := Lean.Json.mkObj [("a", Lean.toJson (1 : Nat)), ("b", Lean.toJson (2 : Nat))]

def σ0 : Nat → SV XP := fun i => if i = cell then .mem h0 else .unset
def eqs : Nat → SV XP → SV XP → Bool := fun _ => svEq O
def xSrc : Nat := match ((decl lit h0).exec eqs σ0).1 with | .ok (x, _) _ => x | .err _ _ => 0

def px : Graph (SV XP) where
  fn := fun _ => .pure (.js (.ho 0))
  nEff := 2
  srcEq := some eqs
  eff := fun e => if e = 0 then react .effect (readsVar xSrc) else react .effect (readsProp E xSrc (.str "a"))

def pst : St (SV XP) :=
  (flush px (fun _ => []) 100 10 (topRun px (top (M.bind (decl lit) (fun _ => M.pure ()))) (init px σ0))).state

/-- The memory of a state, and the proxy that the variable holds. -/
def memOf (st : St (SV XP)) : H XP := match st.src.val cell with | .mem h => h | _ => h0
def prxOf (st : St (SV XP)) : Option (PR XP) :=
  (proxyOf E (readSrc (memOf st) st.src.val xSrc)).bind (prxAt (memOf st))
def srcKey (st : St (SV XP)) (k : String) : Option Nat := (prxOf st).bind (fun r => srcOf r.sources (.str k))

-- `variable_deps`, `property_deps`, `IsVar`: the dependencies are the variable, and the variable and
-- the source of the property; the source of `b` is not created before a read or a write
#guard sigs (pst.effDeps 0) == [.src xSrc]
#guard (srcKey pst "a").map (fun s => [Sig.src xSrc, .src s]) == some (sigs (pst.effDeps 1))
#guard decide (xSrc ≠ cell) && decide (xSrc < (memOf pst).nsrc) && !(allSrcs (memOf pst).prx).contains xSrc
#guard pst.held == [] && pst.live 1

/-- `x[k] = v`, from an event handler. -/
def assign (k : String) (v : Int) : St (SV XP) :=
  topRun px (top (M.bind (getVar xSrc) (fun p => vSet E p (.str k) (.prim (.int v))))) pst

/-- The hypothesis of `variable_any_write`: this environment has no user function. -/
example : EnvAway E xSrc := by
  refine ⟨fun f t args => AwayR.pure trivial, fun v => ?_⟩
  cases v with
  | ext a =>
    simp only [E, envN]
    split
    · exact AwayR.bind (AwayR.pure (R := fun _ => True) trivial) (fun r _ => by split <;> first | exact AwayR.pure trivial | exact AwayR.throw _)
    · exact AwayR.pure trivial
  | _ => exact AwayR.pure trivial

-- `variable_any_write`: an object assigned to `a`, and a new key, do not reach the effect 0
#guard (topRun px (top (M.bind (allocLit 8 (Lean.Json.mkObj [("c", Lean.toJson (1 : Nat))]))
  (fun w => M.bind (getVar xSrc) (fun p => vSet E p (.str "a") w)))) pst).sched == [1]
#guard (assign "z" 1).sched == []

-- `variable_not_scheduled`, `property_scheduled`: a write of `a` schedules only the effect 1, and one
-- of `b` none
#guard (assign "a" 5).sched == [1]
#guard (assign "b" 5).sched == []

end

end SvelteReactivity.Pkg05DerivedEffects06.Examples
