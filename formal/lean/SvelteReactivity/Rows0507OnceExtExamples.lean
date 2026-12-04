/-
  Annex D.1, rows 05 and 07 of sec-annex-d-coverage (sec-annex-d-lean-rows-05-07-once): `#guard`
  checks of `flush_once_nested` (`Rows0507OnceExt.lean`) and of the order of runs of the two
  machines.

  * `nest`: in the extended machine (sec-annex-d-lean-machine-ext), a `sync` effect (template 0,
    as `$effect.pre`) reads source 0 and creates a `sync` child (template 1) and a `user` child
    (template 2), which creates a `sync` child (template 1) in its turn. After a write of source 0,
    the flush runs the parent, which destroys its children (step 3 of sec-runeffect) and creates
    new ones with new numbers; the new `sync` child runs at once (step 5 of sec-createeffect), the
    new `user` child runs in the next round (step 4), and creates a new `sync` child that runs at
    once. Each number starts at most one run, as `flush_once_nested` proves, while the function of
    template 1 runs twice in the flush, as two effects (effect.nested.rerun). The hypothesis
    `NoWritesC` holds for this graph (`nestG_nw`), so the theorem is not vacuous.
  * `order`: two top-level effects, effect 0 reading source 0 and effect 1 reading source 1, and
    the writes `s1 = 1; s0 = 1; flushSync()`. The base machine (sec-annex-d-lean-model) runs them
    in tree order (0, then 1); the extended machine in the order of scheduling (1, then 0). Both
    orders are allowed (the relative order of independent effect trees is implementation-defined,
    sec-resolveroots), the two machines end the flush in states related by `sim_flush`
    (sec-annex-d-lean-machine-sim), and the order of the runs differs. So no simulation that
    matches the runs of the two machines one by one, in order, exists between them: a
    step-by-step connection has to be stated up to the order of independent effect trees.
  * `treeX`: the program of `treeEv` (a `user` effect with a `$effect.pre` child, both reading the
    written source) in the extended machine. The base machine, like `svelte@5.59.2`, runs the old
    child in the traversal, then the `user` effect, which destroys it and creates a new child that
    runs (three runs); the extended machine, which has no tree order and no separation of `user`
    effects, runs the `user` effect first and destroys the old child before it runs (two runs).
    With nested effects the two machines run different sets of functions in a flush, so no
    step-by-step simulation relates them without first giving the extended machine the order of
    sec-traverseeffecttree and sec-runusereffects.

  Clause references: reactivity.inv.termination, sec-createeffect, sec-runeffect,
  effect.nested.rerun, sec-resolveroots, sec-traverseeffecttree.
-/
import SvelteReactivity.Rows0507OnceExt
import SvelteReactivity.MachineSimExamples
import SvelteReactivity.Rows0507OnceExamples

namespace SvelteReactivity.Once.ExtExamples

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.XSim

/-- The effects whose runs the extended machine started, in order (sec-runeffect, `MEv.start`). -/
def startsOf (l : List (MEv Unit)) : List Nat := l.filterMap fun ev => match ev with
  | .start e _ => some e
  | _ => none

/-- The templates of the effects created, in order (sec-createeffect, `MEv.create`). -/
def createsOf (l : List (MEv Unit)) : List (Nat × Nat) := l.filterMap fun ev => match ev with
  | .create e t _ => some (e, t)
  | _ => none

/-- A graph with no deriveds (sec-reactivity-derived-records): every derived returns 0. -/
def noDer : XGraph Nat Unit Unit :=
  { fn := fun _ => .ret 0, strictEq := fun a b => a == b, stale := (), isError := fun _ => false }

/-- Template 0, a `sync` effect (sec-reactivity-effect-kinds) that reads source 0 and creates
  templates 1 and 2 (sec-createeffect); template 1, a `sync` effect that reads source 0; template
  2, a `user` effect that reads source 0 and creates template 1. -/
def nestG : MG Nat Unit Unit :=
  { x := noDer,
    kind := fun t => if t = 2 then .user else .sync,
    prog := fun t => match t with
      | 0 => .read (.src 0) (fun _ => .spawn 1 (.spawn 2 (.done none)))
      | 1 => .read (.src 0) (fun _ => .done none)
      | _ => .read (.src 0) (fun _ => .spawn 1 (.done none)),
    limit := 1000 }

/-- The hypothesis of `flush_once_nested` holds for `nestG` (reactivity.inv.termination): no
  function writes, assigns or calls `flushSync()`, and no listener writes. -/
theorem nestG_nw : NoWritesC nestG := by
  refine ⟨fun t => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  match t with
  | 0 => intro _; intro ws h; cases h
  | 1 => intro _; intro ws h; cases h
  | _ + 2 => intro _; intro ws h; cases h

/-- The graph of `nestG` has no cycle (sec-reactivity-derived-records). -/
theorem nestG_acyclic : nestG.x.Acyclic := fun _ => trivial

/-- The state after mounting template 0 and a first `flushSync()` (sec-createeffect, sec-flush). -/
def nest1 : MS Nat Unit Unit :=
  (TopOp.flush 1000).run nestG ((TopOp.mount 0 1000).run nestG (MS.init (fun _ => 0)))

/-- The state after `s0 = 1` (sec-set). -/
def nest2 : MS Nat Unit Unit := (TopOp.set 0 1).run nestG nest1

/-- The state after the second `flushSync()` (sec-flush). -/
def nest3 : MS Nat Unit Unit := (TopOp.flush 1000).run nestG nest2

-- The mount and the first flush: effect 0 runs and creates 1 (runs at once) and 2 (a user effect,
-- scheduled); the flush runs 2, which creates 3 (runs at once).
#guard startsOf nest1.ev == [0, 1, 2, 3]
-- The second flush: 0 runs again, destroys 1, 2 and 3, and creates 4 (runs at once) and 5; the
-- next round runs 5, which creates 6 (runs at once). Templates 1 runs twice, as effects 4 and 6.
#guard startsOf (nest3.ev.drop nest2.ev.length) == [0, 4, 5, 6]
#guard createsOf (nest3.ev.drop nest2.ev.length) == [(4, 1), (5, 2), (6, 1)]
#guard [nest3.live 1, nest3.live 2, nest3.live 3, nest3.live 4, nest3.live 5, nest3.live 6] ==
  [false, false, false, true, true, true]
#guard nest3.exc == false

/-- Two top-level effects of the base machine (sec-annex-d-lean-model): effect 0 reads source 0,
  effect 1 reads source 1 (sec-get). -/
def orderB : Graph Nat where
  fn := fun _ => .pure 0
  eff := fun e => match e with
    | 0 => .read (.src 0) (fun _ => .done)
    | _ => .read (.src 1) (fun _ => .done)
  nEff := 2

/-- The same program in the extended machine (sec-annex-d-lean-machine-sim). -/
abbrev orderX : MG Nat Unit Unit := ofBaseM orderB (fun a b => a == b) () (fun _ => false) 1000

/-- The base machine: a first flush, then `s1 = 1; s0 = 1; flushSync()` (sec-set, sec-flush). -/
def ob1 : St Nat := Examples.okB (flush orderB 1000 (init orderB (fun _ => 0)))
/-- The second flush of the base machine (sec-flush). -/
def ob2 : St Nat := Examples.okB (flush orderB 1000 (set orderB (set orderB ob1 1 1) 0 1))

/-- The extended machine: the creation of effects 0 and 1, a first flush (sec-createeffect,
  sec-flush). -/
def ox1 : MS Nat Unit Unit :=
  (TopOp.flush 1000).run orderX ((TopOp.mount 1 1000).run orderX ((TopOp.mount 0 1000).run orderX (MS.init (fun _ => 0))))
/-- `s1 = 1; s0 = 1` in the extended machine (sec-set). -/
def ox2 : MS Nat Unit Unit := (TopOp.set 0 1).run orderX ((TopOp.set 1 1).run orderX ox1)
/-- The second `flushSync()` of the extended machine (sec-flush). -/
def ox3 : MS Nat Unit Unit := (TopOp.flush 1000).run orderX ox2

-- The base machine runs the effects in tree order, the extended machine in the order of
-- scheduling; both end with the same effects live and the same reads (`sim_flush`).
#guard ob2.log.drop ob1.log.length == [0, 1]
#guard startsOf (ox3.ev.drop ox2.ev.length) == [1, 0]
#guard Examples.xDeps ox3 0 == some (Examples.bDeps ob2 0) && Examples.xDeps ox3 1 == some (Examples.bDeps ob2 1)

/-- The program of `treeEv` (`Rows0507OnceExamples.lean`) in the extended machine: a `user`
  effect (template 0) that reads source 0 and creates a `sync` child (template 1, as
  `$effect.pre`) that reads source 0 (sec-createeffect, effect.nested.rerun). -/
def treeX : MG Nat Unit Unit :=
  { x := noDer,
    kind := fun t => if t = 0 then .user else .sync,
    prog := fun t => match t with
      | 0 => .read (.src 0) (fun _ => .spawn 1 (.done none))
      | _ => .read (.src 0) (fun _ => .done none),
    limit := 1000 }

/-- The creation of the `user` effect and a first `flushSync()`, then `s0 = 1` (sec-createeffect,
  sec-flush, sec-set). -/
def tx2 : MS Nat Unit Unit :=
  (TopOp.set 0 1).run treeX ((TopOp.flush 1000).run treeX ((TopOp.mount 0 1000).run treeX (MS.init (fun _ => 0))))
/-- The second `flushSync()` (sec-flush). -/
def tx3 : MS Nat Unit Unit := (TopOp.flush 1000).run treeX tx2

-- The base machine (and `svelte@5.59.2`, the `recreate` tests) runs three functions in this flush:
-- the old child in the traversal (effect.order.pre-before-user), the user effect, which destroys
-- it, and the new child. The extended machine has no tree order and no separation of `user`
-- effects: it runs the user effect first, which destroys the old child before it runs, then the
-- new child (number 2). Each machine runs each effect at most once, but they run different sets
-- of functions, so the two machines are not related run by run once effects create effects.
#guard Once.Examples.treeEv == some [.run 1 false, .destroy 1, .run 0 false, .create 1, .run 1 false]
#guard startsOf (tx3.ev.drop tx2.ev.length) == [0, 2]

end SvelteReactivity.Once.ExtExamples
