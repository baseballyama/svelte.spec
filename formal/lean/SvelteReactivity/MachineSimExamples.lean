/-
  Annex D.1, executable checks of the agreement of sec-annex-d-lean-machine-sim (`MachineSim.lean`)
  on a small program, checked at build time with `#guard`. They show that the hypotheses of
  `sim_flush` hold on a run with conditional reads, a derived chain and a destruction, and that both
  machines then agree on what each live effect last read, as the theorem says.

  Clause references: sec-flush, sec-runeffect, sec-updatereaction, sec-createeffect,
  sec-destroyeffect, sec-reactivity-invariant-no-lost-updates.
-/
import SvelteReactivity.MachineSim

namespace SvelteReactivity.XSim.Examples

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.XSim

/-- Sources `x` (`src 0`) and `c` (`src 1`); deriveds `d = x * 2` (`der 0`) and
  `e = c ? d : 0` (`der 1`). Effect 0 reads `c`, then `d` when `c` is false and `e` otherwise;
  effect 1 reads `e`, then `x` (sec-reactivity-dynamic-dependencies). -/
def prog : Graph Nat where
  fn := fun d => match d with
    | 0 => .read (.src 0) (fun x => .pure (x * 2))
    | 1 => .read (.src 1) (fun c => if c == 0 then .pure 0 else .read (.der 0) .pure)
    | _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 1) (fun c => if c == 0 then .read (.der 0) (fun _ => .done) else .read (.der 1) (fun _ => .done))
    | 1 => .read (.der 1) (fun _ => .read (.src 0) (fun _ => .done))
    | _ => .done
  nEff := 2

/-- The program in the extended machine (sec-annex-d-lean-machine-sim). -/
abbrev xprog : MG Nat Unit Unit := ofBaseM prog (fun a b => a == b) () (fun _ => false) 1000

/-- The state after a flush that completes (sec-flush). -/
def okB : Outcome Nat → St Nat
  | .ok st => st
  | _ => init prog (fun _ => 0)

/-- The base machine: `x = 1`, `c = 1`; flush; `c = 0`; flush; `x = 5`; flush; destroy effect 1;
  `c = 1`; flush (sec-set, sec-flush, sec-destroyeffect). The states after each step are `b0` to `b4`. -/
def b0 : St Nat := init prog (fun _ => 1)
/-- The first flush of the base machine (sec-flush). -/
def b1 : St Nat := okB (flush prog 1000 b0)
/-- `c = 0`, then a flush, in the base machine (sec-set, sec-flush). -/
def b2 : St Nat := okB (flush prog 1000 (set prog b1 1 0))
/-- `x = 5`, then a flush, in the base machine (sec-set, sec-flush). -/
def b3 : St Nat := okB (flush prog 1000 (set prog b2 0 5))
/-- Effect 1 destroyed, `c = 1`, then a flush, in the base machine (sec-destroyeffect, sec-set,
  sec-flush). -/
def b4 : St Nat := okB (flush prog 1000 (set prog (destroyTop prog 1 b3) 1 1))

/-- The same operations in the extended machine, with the creation of effects 0 and 1 first
  (sec-createeffect). The states after each step are `x0` to `x4`. -/
def x0 : MS Nat Unit Unit :=
  (TopOp.mount 1 1000).run xprog ((TopOp.mount 0 1000).run xprog (MS.init (fun _ => 1)))
/-- The first `flushSync()` of the extended machine (sec-flush). -/
def x1 : MS Nat Unit Unit := (TopOp.flush 1000).run xprog x0
/-- The states of the extended machine before the flushes of `x2` to `x4` (sec-set, sec-destroyeffect). -/
def p2 : MS Nat Unit Unit := (TopOp.set 1 0).run xprog x1
/-- `c = 0`, then `flushSync()`, in the extended machine (sec-set, sec-flush). -/
def x2 : MS Nat Unit Unit := (TopOp.flush 1000).run xprog p2
/-- The state before the third flush (sec-set). -/
def p3 : MS Nat Unit Unit := (TopOp.set 0 5).run xprog x2
/-- `x = 5`, then `flushSync()`, in the extended machine (sec-set, sec-flush). -/
def x3 : MS Nat Unit Unit := (TopOp.flush 1000).run xprog p3
/-- The state before the fourth flush (sec-destroyeffect, sec-set). -/
def p4 : MS Nat Unit Unit := (TopOp.set 1 1).run xprog ((TopOp.destroy 1 1000).run xprog x3)
/-- Effect 1 destroyed, `c = 1`, then `flushSync()`, in the extended machine (sec-destroyeffect,
  sec-set, sec-flush). -/
def x4 : MS Nat Unit Unit := (TopOp.flush 1000).run xprog p4

/-- What the last run of an effect read, as (signal, value) pairs (sec-commitdependencies). -/
def bDeps (b : St Nat) (e : Nat) : List (Sig × Nat) := (b.effDeps e).map fun d => (d.sig, d.val)
/-- The same in the extended machine (sec-commitdependencies). -/
def xDeps (x : MS Nat Unit Unit) (e : Nat) : Option (List (Sig × Nat)) :=
  (x.effs e).map fun r => r.deps.filterMap fun d => match d.val with
    | .ok v => some (d.sig, v)
    | .error _ => none

/-- Whether a flush of the base machine completes (sec-flush). -/
def isOk : Outcome Nat → Bool
  | .ok _ => true
  | _ => false

/-- The effects whose runs the extended machine started, in order (sec-runeffect). -/
def starts' (l : List (MEv Unit)) : List Nat := l.filterMap fun ev => match ev with
  | .start e _ => some e
  | _ => none

-- The side conditions of `JReach`: every operation of the extended machine returns normally (its
-- task leaves no exception) and every flush of the base machine completes.
#guard (go xprog 1000 (.spawn 0) (MS.init (fun _ => 1))).exc == false
#guard (go xprog 1000 (.spawn 1) ((TopOp.mount 0 1000).run xprog (MS.init (fun _ => 1)))).exc == false
#guard x0.next == 2
#guard [(go xprog 1000 .flush x0).exc, (go xprog 1000 .flush p2).exc, (go xprog 1000 .flush p3).exc,
  (go xprog 1000 .flush p4).exc, (go xprog 1000 (.destroyE 1) x3).exc] == [false, false, false, false, false]
#guard [isOk (flush prog 1000 b0), isOk (flush prog 1000 (set prog b1 1 0)), isOk (flush prog 1000 (set prog b2 0 5)),
  isOk (flush prog 1000 (set prog (destroyTop prog 1 b3) 1 1))] == [true, true, true, true]

-- The runs of each flush (`sim_flush_runs`): each effect at most once, in both machines; after the
-- destruction of effect 1, only effect 0 runs.
#guard [b1.log.drop b0.log.length, b2.log.drop b1.log.length, b3.log.drop b2.log.length] == [[0, 1], [0, 1], [0, 1]]
#guard b4.log.drop b3.log.length == [0]
#guard starts' (x4.ev.drop p4.ev.length) == [0]
#guard (starts' (x3.ev.drop p3.ev.length)).mergeSort == [0, 1]

-- After each flush, both machines agree on what each live effect last read (`sim_flush`).
#guard xDeps x1 0 == some (bDeps b1 0) && xDeps x1 1 == some (bDeps b1 1)
#guard xDeps x2 0 == some (bDeps b2 0) && xDeps x2 1 == some (bDeps b2 1)
#guard xDeps x3 0 == some (bDeps b3 0) && xDeps x3 1 == some (bDeps b3 1)
#guard xDeps x4 0 == some (bDeps b4 0)
#guard [x4.live 0, x4.live 1, b4.live 0, b4.live 1] == [true, false, true, false]

-- The values themselves: with `c = 1` effect 0 read `e = d = 2`; after `c = 0` it read `d`; after
-- `x = 5` it read `d = 10`, and effect 1 read `e = 0` and `x = 5`.
#guard bDeps b1 0 == [(.src 1, 1), (.der 1, 2)]
#guard bDeps b2 0 == [(.src 1, 0), (.der 0, 2)]
#guard bDeps b3 0 == [(.src 1, 0), (.der 0, 10)] && bDeps b3 1 == [(.der 1, 0), (.src 0, 5)]
#guard bDeps b4 0 == [(.src 1, 1), (.der 1, 10)]

end SvelteReactivity.XSim.Examples
