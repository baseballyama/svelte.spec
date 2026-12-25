/-
  Annex D.9 (SvelteAsync), the connected models of the extended machine (sec-annex-d-async-int):
  the command `async-int` of `svelte-model` (sec-annex-d-async-int-executable).

  `async-int` reads the programs of `async-full` (sec-annex-d-async-full-executable) with one more
  input, `{"settled": [[i, v], ...]}`: an update whose task also calls `settled()` (with `[]`, a
  call of `settled()` without a current batch). It runs the observations of the specification
  (`ostep`) with the promises of `settled()` (`resolveP`, IntSettled.lean) and the `AbortSignal`
  objects (`abortAll`, IntSignal.lean), and writes after mounting and after each input the DOM, the
  pending keys, every promise of `settled()` with whether it has resolved, every evaluation that
  requested a signal with the state of its signal object, and the flags of `async-ext` for the
  cases that the model leaves to the implementation. It also writes the server output and the
  documents of a hydration (`hdocH`, IntHydrate.lean) in which the started pending held runs settle
  in the order given by `hydrate` (indices modulo their number), with the outcome
  `1000 * (j + 1) + request` of the server. Values are integers; the theorems do not use this
  instance.
-/
import SvelteAsync.IntSettled
import SvelteAsync.IntSignal
import SvelteAsync.IntHydrate
import SvelteAsync.ExtExe

namespace SvelteAsync.Full.Conn

open SvelteAsync.Full

open SvelteCore
open SvelteAsync (Rid)
open Lean (Json)

/-- The state of `async-int`: the observations of the specification, the promises of `settled()`
  and the signal objects (sec-async-settled, sec-getabortsignal, sec-annex-d-async-int-executable). -/
structure ISt where
  o : OSt Int
  proms : List (Nat × Bool)
  sigs : Rid → DSig Unit
  ovl : Bool := false
  brep : Bool := false
  sup : Bool := false
  reb : Bool := false

/-- A case that the model of the evaluations with the current value does not decide as the
  specification does (sec-annex-d-async-int-not-proved): an abort of the specification that waits
  for a blocked replacement (`Sg`, deferred), or a blocked run of an expression that requested a
  signal and that `extraEval` evaluates with the current value; `extraEval` compares the
  dependencies of the committed value, not those of the run it replaces
  (sec-annex-d-async-int-executable). -/
def blockedRep (A : App Int) (o : OSt Int) : Bool :=
  !o.g.2.isEmpty || o.st.bs.any (fun b => b.runs.any (fun r => A.sig r.rid.expr && extraEval A o.st b r))

/-- Batch `c`, earlier than batch `b`, carries a write that comes after a write of `b` to the same
  source: a later batch that overlaps `b` was merged into `c` past `b` (step 3 of sec-commitbatch,
  MergeBatch step 1, sec-mergebatch). -/
def skipW (c b : Batch Int) : Bool :=
  decide (c.id < b.id) && c.ws.any (fun w => b.ws.any (fun v => v.src == w.src && decide (v.bid < w.bid)))

/-- An open batch has a write that a committed write coming after it in the order of
  sec-async-batch-view supersedes. The view of such a batch gives the committed value
  (sec-async-batch-view, sec-commitbatch step 6); whether the expressions that read only that
  source are validated again is implementation-defined (sec-annex-e-async-list;
  sec-annex-d-async-int-findings). -/
def superseded (st : St Int) : Bool :=
  st.bs.any (fun b => b.ws.any (fun v => st.done.any (fun d => d.src == v.src && decide (v.bid < d.bid))))

/-- A step reaches or passes a state of `superseded`: after it, or when it commits a batch `c` with
  `skipW c b` for an open batch `b` (sec-annex-d-async-int-executable). -/
def supStep (pre post : St Int) : Bool :=
  superseded post || pre.bs.any (fun c => !post.bs.any (fun c' => c'.id == c.id) &&
    pre.bs.any (fun b => b.id != c.id && skipW c b))

/-- A step replaces the committed evaluation of expression `j` while an open batch `b` that has no
  run of `j` keeps a run of an expression gated by `j` (a script step, sec-runscriptsteps): the
  dependencies of `j` have different values in the new view of `b`. Since `j` does not depend on a
  change of `b`, whether it is evaluated again in that view, so that `b` waits for it, is
  implementation-defined (sec-async-batch-view, async.batch.rebase): the model, which follows the
  validation of that clause, does not; the reference implementation does in some cases
  (sec-annex-d-async-int-findings). -/
def rebaseLit (A : App Int) (pre post : St Int) : Bool :=
  post.bs.any (fun b => pre.bs.any (fun b0 => b0.id == b.id) &&
    (List.range A.nA).any (fun j => decide (A.pb j ∈ post.rev) && (ownRun b.runs j).isNone &&
      b.runs.any (fun r => decide (j ∈ A.gate r.rid.expr)) &&
      match pre.shown j, post.shown j with
      | some c, some c' => decide (c.rid ≠ c'.rid)
      | none, some _ => true
      | _, _ => false))

/-- One observed input: the signal objects are aborted (with the reason `()`, the runtime's `Error`)
  as `astep` does, and the promises resolved as `tstep` does (sec-annex-d-async-int-executable). -/
def istep (A : App Int) (x : ISt) (e : OEvent Int) : ISt :=
  let o := ostep A x.o e
  let ovl := match e with
    | .input e => asyncOverlap A (pre x.o.st e)
    | .settleCur _ _ => false
  { o := o, proms := x.proms.map (resolveP o.st), sigs := abortAll o () x.sigs, ovl := x.ovl || ovl,
    brep := x.brep || blockedRep A o, sup := x.sup || supStep x.o.st o.st,
    reb := x.reb || rebaseLit A x.o.st o.st }

/-- Settle every pending evaluation with key `(j, req)`, as `settleKeyS` (sec-settlerun,
  sec-annex-d-async-int-executable). -/
def isettleKey (A : App Int) (x : ISt) (j : Nat) (req v : Int) : ISt :=
  let cs := x.o.cur.filter (fun c => c.1.expr == j && c.2.1 == req && !c.2.2)
  let x1 := cs.foldl (fun x c => istep A x (.settleCur c.1 c.2.1)) x
  let rids := ((livePending x1.o.st).filter (fun r => r.rid.expr == j && r.req == req)).map (·.rid)
  rids.foldl (fun x r => istep A x (.input (.resolve r v))) x1

/-- An input of `async-int` (sec-annex-d-async-int-executable). -/
inductive IInput where
  | f (i : FInput)
  | settled (ws : List (Nat × Int))

/-- The `n`-th input from its JSON form (sec-annex-d-async-int-executable). -/
def iinputOfJson (n : Nat) (j : Json) : Except String IInput :=
  match j.getObjVal? "settled" with
  | .ok w => do return .settled (← fwritesOfJson w)
  | _ => do return .f (← finputOfJson n j)

/-- Apply an input; updates use the clock as batch id, as `tstep` (sec-annex-d-async-int-executable). -/
def iapply (A : App Int) (x : ISt) : IInput → ISt × Option (Nat × Int × Int)
  | .f (.update _ ws) => (istep A x (.input (.update x.o.st.clock ws)), none)
  | .settled ws =>
    let t := x.o.st.clock
    let x' := { x with proms := x.proms ++ [(t, false)] }
    (istep A x' (.input (.update t ws)), none)
  | .f (.resolveAll j req v) => (isettleKey A x j req v, none)
  | .f (.pick k) =>
    let ps := specPending x.o
    match ps[k % (max ps.length 1)]? with
    | some (j, req) => (isettleKey A x j req (answerF j req), some (j, req, answerF j req))
    | none => (x, none)

/-- The observation of `async-int` (sec-annex-d-async-int-executable): the DOM, the pending keys,
  the promises of `settled()` as `[id, resolved]`, every evaluation that requested a signal as
  `[expression, request, aborted, fired]` (the `aborted` attribute and the number of times the abort
  steps ran), and the flags of `async-ext`; `asyncOverlap` is also set when the case it flags arises
  when an outcome is recorded, before validation and settlement of the input; `blockedRep` flags
  `blockedRep` after any step of the input; `superseded` flags `supStep` at any step of the
  input; `rebaseLit` flags `rebaseLit` at any step of the input. -/
def intObsJson (A : App Int) (x : ISt) (seen : List (Rid × Int)) : Json :=
  let st := x.o.st
  let d : Json := match dom A st with
    | none => .null
    | some l => domJson l
  Json.mkObj [("dom", d),
    ("pending", .arr ((specPending x.o).map (fun k => Json.arr #[nat k.1, int k.2])).toArray),
    ("proms", .arr (x.proms.map (fun p => Json.arr #[nat p.1, .bool p.2])).toArray),
    ("sigs", .arr (seen.map (fun e => Json.arr #[nat e.1.expr, int e.2, .bool (x.sigs e.1).aborted,
      nat (x.sigs e.1).fired])).toArray),
    ("unmerged", .bool (specConflict A st)),
    ("held", .bool (!st.held.isEmpty)),
    ("heldBatch", .bool (!st.held.isEmpty && !st.bs.isEmpty)),
    ("asyncOverlap", .bool (asyncOverlap A st || x.ovl)),
    ("blockedRep", .bool (blockedRep A x.o || x.brep)),
    ("superseded", .bool (superseded st || x.sup)),
    ("rebaseLit", .bool x.reb),
    ("depsDiffer", .bool (st.bs.any (fun b => b.runs.any (fun r => !r.blk &&
      match st.shown r.rid.expr with
      | some c => decide (r.deps.map (·.1) ≠ c.deps.map (·.1))
      | none => false))))]

/-- A hydration (`HReach`, sec-async-hydration): from mounting, the started pending held run chosen
  by each index settles with the outcome of the server, until none is left; the documents `hdocH`
  after mounting and after each settlement, with the key of each settled run
  (sec-annex-d-async-int-executable). -/
def ihydrate (A : App Int) : Nat → List Nat → St Int → List Json → List Json
  | 0, _, _, acc => acc
  | n + 1, ks, st, acc =>
    let ps := st.held.filter (fun r => !r.blk && r.out.isNone)
    let k := ks.headD 0
    match ps[k % (max ps.length 1)]? with
    | none => acc
    | some r =>
      let st' := step A st (.resolve r.rid (answerF r.rid.expr r.req))
      ihydrate A n ks.tail st' (acc ++ [Json.mkObj [("resolved", Json.arr #[nat r.rid.expr, int r.req]),
        ("doc", domJson (hdocH A answerF st')), ("rev", .arr ((hR A st').map nat).toArray)]])

/-- `svelte-model async-int` (sec-annex-d-async-int-executable). -/
def runInt (j : Json) : Except String Json := do
  let A ← extAppOfJson j
  let inputsJ ← match j.getObjValD "inputs" with
    | .null => pure #[]
    | v => v.getArr?
  let inputs ← (List.range inputsJ.size).mapM (fun n => iinputOfJson n inputsJ[n]!)
  let hyd ← match j.getObjValD "hydrate" with
    | .null => pure []
    | v => do (← v.getArr?).toList.mapM (fun k => k.getNat?)
  let x0 : ISt := { o := oinit A, proms := [], sigs := abortAll (oinit A) () (fun _ => DSig.fresh) }
  let seen0 := addSeen [] (sigEvals A x0.o.st)
  let (_, _, obs) := inputs.foldl (fun (acc : ISt × List (Rid × Int) × List Json) i =>
      let (x, picked) := iapply A { acc.1 with ovl := false, brep := false, sup := false } i
      let seen := addSeen acc.2.1 (sigEvals A x.o.st)
      let o := match intObsJson A x seen, picked with
        | .obj kvs, some (j, req, v) => Json.obj (kvs.insert "resolved" (Json.arr #[nat j, int req, int v]))
        | o, _ => o
      (x, seen, acc.2.2 ++ [o])) (x0, seen0, [])
  let st0 := (init A : St Int)
  return Json.mkObj [("mount", intObsJson A x0 seen0), ("steps", .arr obs.toArray),
    ("server", domJson (ssrAwait A answerF)),
    ("hydration", .arr (ihydrate A 200 hyd st0
      [Json.mkObj [("doc", domJson (hdocH A answerF st0)), ("rev", .arr ((hR A st0).map nat).toArray)]]).toArray)]

/-- `runInt` on an object or on each object of an array (sec-annex-d-async-int-executable). -/
def runIntMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runInt)
  | _ => runInt j

/-- The commands of the connected models (sec-annex-d-core-executable,
  sec-annex-d-async-int-executable). -/
def intCommands : List Command :=
  [{ name := "async-int",
     summary := "settled(), AbortSignal objects and the document during hydration with root async work, on the programs of async-full (sec-annex-d-async-int-executable)",
     run := runIntMany }]

end SvelteAsync.Full.Conn
