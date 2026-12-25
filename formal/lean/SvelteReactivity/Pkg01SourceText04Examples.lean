/-
  Annex D.3 (SvelteReactivity), package 01-source-text-04: the hypotheses of the theorems of
  `Pkg01SourceText04Labels.lean` and `Pkg01SourceText04Await.lean` can be satisfied, and the theorems
  say something: a labelled statement of a component in legacy mode is evaluated again.
-/
import SvelteReactivity.Pkg01SourceText04Command

namespace SvelteReactivity.Pkg01SourceText04.Examples

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg01SourceText02
open SvelteReactivity.Pkg07Reactivity01 SvelteReactivity.Pkg01SourceText04.Cmd

/-- `$: { x1 = x0 + 1; console.log(x1); break $; console.log(9) }; console.log(x1);`
  (req source.module.labeled-dollar). -/
def items : List Item :=
  [⟨some "$", .seq (.set 1 (.add (.var 0) (.num 1))) (.seq (.log (.var 1)) (.seq (.brk "$") (.log (.num 9))))⟩,
   ⟨none, .log (.var 1)⟩]

/-- The component that imports the module writes `x1` (req source.module.labeled-dollar). -/
def importer : Script := ⟨true, [⟨none, .log (.var 1)⟩]⟩

/-- The values of the sources: `x0` is 4. -/
def vals : Nat → Nat := fun i => if i = 1 then 4 else 0

/-- After the module and the mount, `x0` changes twice (req source.module.labeled-dollar). -/
def ops : List Later := [.set 0 7, .flush 5, .set 0 8, .flush 5]

/-- The state after the module, the mount and the operations. -/
def final : MS Nat Unit Unit :=
  ops.foldl (fun s o => o.op.run (component importer) s)
    ((TopOp.mount 0 (5 + importer.fuel)).run (component importer)
      (evalModule importer items (5 + moduleFuel items) (MS.init vals)))

-- `Script.Ordinary`, the hypothesis of `module_once`, and `Idle`, that of `module_evaluates`
example : importer.Ordinary := .inl rfl
example : Idle (MS.init vals : MS Nat Unit Unit) := idle_init vals
-- `module_once` on the example: the module writes 5 and 5, the component 5, and the changes nothing
example : console final = [5, 5, 5] :=
  (module_once (S := importer) (.inl rfl) items vals 5 5 ops).1
#guard console final == [5, 5, 5]
#guard (List.range 2).map (envOf final) == [8, 5]
-- `label_in_order`: the first hypothesis with no statement before, the second with `break $`
example : (ecma [] fun _ => 0).c = none ∧ (ev (.brk "$") fun _ => 0).c = some "$" := ⟨rfl, rfl⟩

/-- The same statements as the instance script of a component in legacy mode: `$:` is reactive there
  (req mode.runes.reactive-statement), so the changes do evaluate it again. -/
def legacy : Script := ⟨false, items⟩
#guard (console ([Later.set 0 7, .flush 100, .set 0 8, .flush 100].foldl (fun s o => o.op.run (component legacy) s)
  ((TopOp.mount 0 100).run (component legacy) (MS.init vals)))).length > 2

/-- `console.log(1); for await (const v of [2, 3]) { x = v; console.log(x); }
  try { x = await p0; } catch (e) { x = e; } console.log(x); await p1; console.log(9);`
  (req source.module.top-level-await). -/
def stmts : TS Nat 2 :=
  .seq (.log fun _ => 1) (.seq (.forAwait 0 (fun _ => [2, 3]) (.log fun e => e 0))
    (.seq (.tryCatch (.awaitP 0 0) 0 .skip) (.seq (.log fun e => e 0) (.seq (.awaitP 0 1) (.log fun _ => 9)))))

/-- `p0` is rejected with 7; `p1` is rejected with 8 (`true`) or fulfilled with 5. -/
def promises (rejected : Bool) : List (Except Nat Nat) := [.error 7, if rejected then .error 8 else .ok 5]

/-- The importer writes 100. -/
def after : Vars Nat → HP Nat Unit Nat := fun _ => .log 100 (.ret 0)

/-- The state after `m` turns. -/
def turns (b : Bool) (m : Nat) : W Nat Unit Unit Nat :=
  microtasks cfg m (task cfg (moduleTask cfg.undef stmts after fun _ => 0) (start (promises b)))

-- the hypotheses of `await_order`: the queue is empty and the promises are settled
example (b : Bool) : (start (promises b)).q = [] ∧
    Settled (fun p : Fin 2 => (promises b)[p.val]'(p.isLt)) (start (promises b)) :=
  ⟨rfl, start_settled (promises b)⟩
-- `await_order` on the example: two turns for each value and for the end, one for each `await`
#guard (ecmaAwait (fun p : Fin 2 => (promises false)[p.val]'(p.isLt)) stmts fun _ => 0).turns == 8
#guard (List.range 9).map (fun m => logged (turns false m)) ==
  [[1], [1], [1, 2], [1, 2], [1, 2, 3], [1, 2, 3], [1, 2, 3], [1, 2, 3, 7], [1, 2, 3, 7, 9, 100]]
-- a rejection: the rest of the module and the importer are not evaluated
#guard logged (turns true 8) == [1, 2, 3, 7] && uncaught (turns true 8) == [8]
#guard (turns true 8).q.isEmpty
-- the hypothesis of `await_pending`
example : ({ (W.init (fun _ => 0) : W Nat Unit Unit Nat) with proms := [.pending []] }).proms[0]? =
    some (.pending []) := rfl

end SvelteReactivity.Pkg01SourceText04.Examples
