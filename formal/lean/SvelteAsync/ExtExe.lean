/-
  Annex D.9 (SvelteAsync), extensions (sec-annex-d-async-ext): the commands `async-ext` and
  `async-eager` of `svelte-model` (sec-annex-d-async-ext-executable).

  `async-ext` reads the programs of `async-full` and runs them with the observations of the
  specification (`OSt`, `ostep`, sec-annex-d-async-ext-spec), with an extra input `reject` and the
  failed boundaries (`fstep`, sec-annex-d-async-ext-error); it writes, after mounting and after each
  input, the DOM, the pending work of the specification, `$effect.pending()` per boundary as
  `pendingIn` and as `pendingSpecS` counts it, every evaluation that requested a signal with whether
  the specification has aborted it, and the failed boundaries; and the DOMs of a hydration in which
  the held runs settle one after the other with the outcomes of the server. `async-eager` reads the
  programs of `async` and writes, after mounting and after each input, the values that
  `$state.eager` reads (`eagerSrc`) and the committed values of the sources. Values are integers;
  the theorems do not use this instance.
-/
import SvelteAsync.ExtPending
import SvelteAsync.ExtSpec
import SvelteAsync.ExtHydrate
import SvelteAsync.ExtSignal
import SvelteAsync.ExtError
import SvelteAsync.ExtEager
import SvelteAsync.FullExe
import SvelteAsync.Exe

namespace SvelteAsync.Full

open SvelteCore
open SvelteReactivity (Graph)
open Lean (Json)

/-- The program of `async-full` from its JSON form, without its inputs
  (sec-annex-d-async-full-executable, sec-annex-d-async-ext-executable). -/
def extAppOfJson (j : Json) : Except String (App Int) := do
  let arrOf (k : String) : Except String (List Json) := do
    match j.getObjValD k with
    | .null => return []
    | v => return (← v.getArr?).toList
  let init ← (← arrOf "sources").mapM (fun x => x.getInt?)
  let ders ← (← arrOf "deriveds").mapM (FExpr.ofJson 64)
  let asJ ← arrOf "asyncs"
  let asyncs ← asJ.mapM (fun a => do
    let e ← FExpr.ofJson 64 (a.getObjValD "expr")
    let sig := match a.getObjVal? "sig" with | .ok (.bool b) => b | _ => false
    let gate ← match a.getObjValD "gate" with
      | .null => pure []
      | v => do (← v.getArr?).toList.mapM (fun g => g.getNat?)
    let b ← match a.getObjValD "boundary" with
      | .null => pure 0
      | v => v.getNat?
    return (e, sig, gate, b))
  let bsJ ← arrOf "boundaries"
  let bnds ← bsJ.mapM (fun b => do
    let p ← match b.getObjValD "parent" with
      | .null => pure 0
      | v => v.getNat?
    let pend := match b.getObjVal? "pending" with | .ok (.bool x) => x | _ => false
    return (p, pend))
  let nB := max bnds.length 1
  let parent : Nat → Nat := fun B => (bnds[B]?.map Prod.fst).getD 0
  let snip : Nat → Bool := fun B => B != 0 && (bnds[B]?.map Prod.snd).getD false
  let tmpl ← tmplOfJson 64 (j.getObjValD "template")
  let g : Graph Int :=
    { fn := fun k => match ders[k]? with
        | some e => e.sprog .pure
        | none => .pure 0,
      eff := fun _ => .done, nEff := 0 }
  let A : App Int :=
    { g := g, init := fun i => init.getD i 0, nA := asyncs.length,
      req := fun k => match asyncs[k]? with
        | some (e, _, _, _) => e.prog .pure
        | none => .pure 0,
      sig := fun k => (asyncs[k]?.map (·.2.1)).getD false,
      gate := fun k => (asyncs[k]?.map (·.2.2.1)).getD [],
      nB := nB, snip := snip,
      nb := fun k => (asyncs[k]?.map (·.2.2.2)).getD 0,
      pb := fun k => unitOf parent snip (nB + 1) ((asyncs[k]?.map (·.2.2.2)).getD 0),
      rpar := fun B => if B == 0 then 0 else unitOf parent snip (nB + 1) (parent B),
      tmpl := tmpl }
  return A

/-- The pending work of the specification: the started pending runs of the machine and the
  evaluations with the current value that have not settled, as keys `(expression, request)`
  (sec-annex-d-async-ext-spec, sec-annex-d-async-ext-executable). -/
def specPending (s : OSt Int) : List (Nat × Int) :=
  (livePending s.st).map (fun r => (r.rid.expr, r.req)) ++
    (s.cur.filter (fun c => !c.2.2)).map (fun c => (c.1.expr, c.2.1))

/-- A rejection in the executable: a negative outcome (sec-annex-d-async-ext-error,
  sec-annex-d-async-ext-executable). -/
def isRejI (v : Int) : Bool := decide (v < 0)

/-- The state of the executable: the observations of the specification and the failed boundaries,
  the boundary that handles the errors of an expression being its nearest boundary
  (sec-annex-d-async-ext-error, sec-annex-d-async-ext-executable). -/
abbrev XSt := OSt Int × List Nat

/-- One step of the observations, then the failed boundaries as `fstep` computes them
  (sec-annex-d-async-ext-executable). -/
def xstep (A : App Int) (x : XSt) (e : OEvent Int) : XSt :=
  let s := ostep A x.1 e
  (s, x.2 ++ (failNow A isRejI A.nb s.st).eraseDups.filter (fun B => decide (B ∉ x.2)))

/-- Settle every pending evaluation with key `(j, req)` with `v`: the evaluations with the current
  value first (they change nothing in the machine), then the runs of the machine
  (sec-settlerun, sec-annex-d-async-ext-executable). -/
def settleKeyS (A : App Int) (x : XSt) (j : Nat) (req v : Int) : XSt :=
  let cs := x.1.cur.filter (fun c => c.1.expr == j && c.2.1 == req && !c.2.2)
  let x1 := cs.foldl (fun x c => xstep A x (.settleCur c.1 c.2.1)) x
  let rids := ((livePending x1.1.st).filter (fun r => r.rid.expr == j && r.req == req)).map (·.rid)
  rids.foldl (fun x r => xstep A x (.input (.resolve r v))) x1

/-- An input of `async-ext`: an input of `async-full`, or `reject k`, which settles the pending key
  that `pick k` would settle with a rejection (sec-annex-d-async-ext-executable). -/
inductive XInput where
  | f (i : FInput)
  | reject (k : Nat)

/-- The `n`-th input from its JSON form (sec-annex-d-async-ext-executable). -/
def xinputOfJson (n : Nat) (j : Json) : Except String XInput :=
  match j.getObjVal? "reject" with
  | .ok k => do return .reject (← k.getNat?)
  | _ => do return .f (← finputOfJson n j)

/-- Apply an input with the observations of the specification, and report the key settled by a
  `pick` or a `reject` with its outcome (sec-annex-d-async-ext-executable). -/
def applyS (A : App Int) (x : XSt) : XInput → XSt × Option (Nat × Int × Int)
  | .f (.update t ws) => (xstep A x (.input (.update t ws)), none)
  | .f (.resolveAll j req v) => (settleKeyS A x j req v, none)
  | .f (.pick k) =>
    let ps := specPending x.1
    match ps[k % (max ps.length 1)]? with
    | some (j, req) => (settleKeyS A x j req (answerF j req), some (j, req, answerF j req))
    | none => (x, none)
  | .reject k =>
    let ps := specPending x.1
    match ps[k % (max ps.length 1)]? with
    | some (j, req) => (settleKeyS A x j req (-answerF j req), some (j, req, -answerF j req))
    | none => (x, none)

/-- The started evaluations of the machine that requested a signal, with their requests: the
  started runs of the open batches, the held runs and the committed evaluations
  (sec-getabortsignal, sec-annex-d-async-ext-executable). -/
def sigEvals (A : App Int) (st : St Int) : List (Rid × Int) :=
  (((st.bs.map (·.runs)).flatten ++ st.held).filter (fun r => !r.blk && A.sig r.rid.expr)).map (fun r => (r.rid, r.req)) ++
    ((List.range A.nA).filterMap (fun j => (st.shown j).bind (fun c => if A.sig j then some (c.rid, c.req) else none)))

/-- Step 3 of CommitBatch applies in the specification but not in the machine
  (sec-annex-d-async-ext-simplifications): an evaluation of an expression that calls
  `getAbortSignal()` in a batch replaces one of an earlier batch included in its view, and one of the
  two is an evaluation with the current value (the machine merges only when both runs are started,
  `conflict`). From then on the batches of the machine and of the specification differ
  (sec-annex-d-async-ext-executable). -/
def specConflict (A : App Int) (st : St Int) : Bool :=
  st.bs.any (fun b2 => st.bs.any (fun b => earlier b2 b && (List.range A.nA).any (fun j => A.sig j &&
    match ownRun b.runs j, ownRun b2.runs j with
    | some r, some r2 => specStarted A st b r && specStarted A st b2 r2 && (r.blk || r2.blk)
    | _, _ => false)))

/-- Two open batches that write no common source have both recorded the outcome of a run of the same
  async expression: whether they then overlap, the batch writing the async signal when it records
  the outcome, is implementation-defined (sec-async-batches, sec-annex-e-async); the machine takes
  that they do not (sec-annex-d-async-ext-executable). -/
def asyncOverlap (A : App Int) (st : St Int) : Bool :=
  st.bs.any (fun b => st.bs.any (fun b2 => decide (b.id < b2.id) && !inter b b2 &&
    (List.range A.nA).any (fun j =>
      (b.runs.any (fun r => decide (r.rid.expr = j) && r.out.isSome)) &&
      (b2.runs.any (fun r => decide (r.rid.expr = j) && r.out.isSome)))))

/-- Add the evaluations not seen yet (sec-annex-d-async-ext-executable). -/
def addSeen (seen new : List (Rid × Int)) : List (Rid × Int) :=
  new.foldl (fun acc x => if acc.any (fun y => y.1 == x.1) then acc else acc ++ [x]) seen

/-- The observation of `async-ext` (sec-annex-d-async-ext-executable): the DOM, the pending work of
  the specification, `$effect.pending()` per boundary as `pendingIn` (`counts`) and as
  `pendingSpecS` (`countsSpec`), the number of abort events of the machine, every evaluation that
  requested a signal, as `[expression, request, aborted, shown]` where `shown` tells whether the
  unit of the expression shows its content (`sigs`), the failed boundaries (`failed`), and whether
  the specification merges batches that the machine does not (`unmerged`, `specConflict`), and
  whether content that does not show yet is evaluated while a batch is open (`heldBatch`: the
  machine evaluates it only in the real world, sec-annex-d-async-full-simplifications), and whether
  any content does not show yet (`held`), whether two batches that write no common source have
  recorded outcomes of the same async expression (`asyncOverlap`, the implementation-defined case of
  sec-annex-e-async), and whether a run of an open batch read other signals than
  the committed evaluation of its expression (`depsDiffer`: the model takes the dependencies of the
  committed evaluation, the reference those of the latest evaluation; dependencies per view are not
  modelled, sec-annex-d-async-ext-not-proved). -/
def extObsJson (A : App Int) (x : XSt) (seen : List (Rid × Int)) : Json :=
  let s := x.1
  let st := s.st
  let d : Json := match dom A st with
    | none => .null
    | some l => domJson l
  let act := fun (j : Nat) => Json.bool (decide (A.pb j ∈ st.rev))
  let sigM := seen.map (fun x => Json.arr #[nat x.1.expr, int x.2, .bool (s.g.1.contains x.1 || s.cmt.contains x.1), act x.1.expr])
  let sigC := ((s.cur.filter (fun c => A.sig c.1.expr)).map (fun c => Json.arr #[nat c.1.expr, int c.2.1, .bool false, act c.1.expr])) ++
    (s.cab.map (fun c => Json.arr #[nat c.1.expr, int c.2, .bool true, act c.1.expr]))
  Json.mkObj [("dom", d),
    ("pending", .arr ((specPending s).map (fun k => Json.arr #[nat k.1, int k.2])).toArray),
    ("counts", .arr ((List.range A.nB).map (fun B => nat (pendingIn A st B))).toArray),
    ("countsSpec", .arr ((List.range A.nB).map (fun B => nat (pendingSpecS A s B))).toArray),
    ("aborts", nat (st.log.filter (fun e => match e with | .abort _ => true | _ => false)).length),
    ("sigs", .arr (sigM ++ sigC).toArray),
    ("failed", .arr (x.2.map nat).toArray),
    ("unmerged", .bool (specConflict A st)),
    ("heldBatch", .bool (!st.held.isEmpty && !st.bs.isEmpty)),
    ("held", .bool (!st.held.isEmpty)),
    ("asyncOverlap", .bool (asyncOverlap A st)),
    ("depsDiffer", .bool (st.bs.any (fun b => b.runs.any (fun r => !r.blk &&
      match st.shown r.rid.expr with
      | some c => decide (r.deps.map (·.1) ≠ c.deps.map (·.1))
      | none => false))))]

/-- A hydration (`HReach`, sec-annex-d-async-ext-hydrate): from mounting, the first started pending
  held run settles with the outcome of the server, until none is left; the DOMs of the client
  after mounting and after each settlement, with the key of each settled run. -/
def hydrateRun (A : App Int) : Nat → St Int → List Json → List Json
  | 0, _, acc => acc
  | n + 1, st, acc =>
    match st.held.find? (fun r => !r.blk && r.out.isNone) with
    | none => acc
    | some r =>
      let st' := step A st (.resolve r.rid (answerF r.rid.expr r.req))
      let d : Json := match dom A st' with
        | none => .null
        | some l => domJson l
      hydrateRun A n st' (acc ++ [Json.mkObj [("resolved", Json.arr #[nat r.rid.expr, int r.req]), ("dom", d)]])

/-- `svelte-model async-ext` (sec-annex-d-async-ext-executable). -/
def runExt (j : Json) : Except String Json := do
  let A ← extAppOfJson j
  let inputsJ ← match j.getObjValD "inputs" with
    | .null => pure #[]
    | v => v.getArr?
  let inputs ← (List.range inputsJ.size).mapM (fun n => xinputOfJson n inputsJ[n]!)
  let s0 := oinit A
  let x0 : XSt := (s0, (failNow A isRejI A.nb s0.st).eraseDups)
  let seen0 := addSeen [] (sigEvals A s0.st)
  let (_, _, obs) := inputs.foldl (fun (acc : XSt × List (Rid × Int) × List Json) i =>
      let (x, picked) := applyS A acc.1 i
      let seen := addSeen acc.2.1 (sigEvals A x.1.st)
      let o := match extObsJson A x seen, picked with
        | .obj kvs, some (j, req, v) => Json.obj (kvs.insert "resolved" (Json.arr #[nat j, int req, int v]))
        | o, _ => o
      (x, seen, acc.2.2 ++ [o])) (x0, seen0, [])
  let st0 := s0.st
  let h0 : Json := match dom A st0 with
    | none => .null
    | some l => domJson l
  return Json.mkObj [("mount", extObsJson A x0 seen0), ("steps", .arr obs.toArray),
    ("server", domJson (ssrAwait A answerF)),
    ("hydration", .arr (hydrateRun A 200 st0 [Json.mkObj [("dom", h0)]]).toArray)]

/-- An evaluation from its JSON form, with depth `n`: `{"ret": v}`, `{"sig": p}`, `{"await": p}` or
  `{"call": [f, p]}`; continuations ignore their argument (sec-annex-d-async-ext-executable). -/
def eprogOfJson : Nat → Json → Except String (EProg Int)
  | 0, _ => .error "program too deep"
  | n + 1, j =>
    match j.getObjVal? "ret", j.getObjVal? "sig", j.getObjVal? "await", j.getObjVal? "call" with
    | .ok v, _, _, _ => do return .ret (← v.getInt?)
    | _, .ok p, _, _ => do let q ← eprogOfJson n p; return .getSig (fun _ => q)
    | _, _, .ok p, _ => do let q ← eprogOfJson n p; return .await (fun _ => q)
    | _, _, _, .ok (.arr #[f, p]) => do
      let g ← eprogOfJson n f
      let q ← eprogOfJson n p
      return .call g (fun _ => q)
    | _, _, _, _ => .error s!"invalid program {j.compress}"

/-- `svelte-model async-signal` (sec-annex-d-async-ext-executable): the result of evaluating each
  program as the expression of an evaluation (`EProg.eval`, awaited values `0`): its value and the
  number of signals obtained, or the error code of `getAbortSignal()`. -/
def runSignal (j : Json) : Except String Json := do
  let ps ← j.getArr?
  let res ← ps.mapM (fun p => do
    let q ← eprogOfJson 64 p
    return match q.eval 0 ⟨1, 0, 0⟩ with
      | .ok (l, v) => Json.mkObj [("value", int v), ("signals", nat l.length)]
      | .error e => Json.mkObj [("error", Json.str e)])
  return .arr res

/-- `runExt` on an object or on each object of an array (sec-annex-d-async-ext-executable). -/
def runExtMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runExt)
  | _ => runExt j

end SvelteAsync.Full

namespace SvelteAsync

open SvelteCore
open SvelteReactivity (Graph)
open Lean (Json)

/-- The observation of `async-eager` (sec-annex-d-async-ext-executable): the values that
  `$state.eager` reads and the committed values of the sources `0 .. n - 1`, and the DOM. -/
def eagerObsJson (A : App Int) (n : Nat) (st : St Int) : Json :=
  let vals := fun (f : Nat → Int) => Json.arr ((List.range n).map (fun i => Json.num (Lean.JsonNumber.fromInt (f i)))).toArray
  match obsJson st with
  | .obj kvs => Json.obj ((kvs.insert "eager" (vals (eagerSrc A st))).insert "committed" (vals (sigma A st)))
  | o => o

/-- `svelte-model async-eager` (sec-annex-d-async-ext-executable): the programs of `async`. -/
def runEager (j : Json) : Except String Json := do
  let init : List Int ← (do
    let xs ← (j.getObjValD "sources").getArr?
    xs.toList.mapM (fun x => x.getInt?))
  let arrOf (k : String) : Except String (List Json) := do
    match j.getObjValD k with
    | .null => return []
    | v => return (← v.getArr?).toList
  let ders ← (← arrOf "deriveds").mapM (Expr.ofJson 64)
  let asyncs ← (← arrOf "asyncs").mapM (Expr.ofJson 64)
  let nodes ← (← arrOf "nodes").mapM nodeOfJson
  let inputsJ := (← arrOf "inputs").toArray
  let inputs ← (List.range inputsJ.size).mapM (fun n => inputOfJson n inputsJ[n]!)
  let g : Graph Int :=
    { fn := fun k => match ders[k]? with
        | some e => e.prog .pure
        | none => .pure 0,
      eff := fun _ => .done, nEff := 0 }
  let A : App Int :=
    { g := g, init := fun i => init.getD i 0, nA := asyncs.length,
      areq := fun k => match asyncs[k]? with
        | some e => e.prog .pure
        | none => .pure 0,
      nodes := nodes, variant := .model }
  let st0 := SvelteAsync.init A
  let (_, obs) := inputs.foldl (fun (acc : St Int × List Json) i =>
      let (s, _) := applyInput A acc.1 i
      (s, acc.2 ++ [eagerObsJson A init.length s])) (st0, [])
  return Json.mkObj [("mount", eagerObsJson A init.length st0), ("steps", .arr obs.toArray)]

/-- `runEager` on one program, or on each program of an array (sec-annex-d-async-ext-executable). -/
def runEagerMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runEager)
  | _ => runEager j

/-- The commands of the extensions (sec-annex-d-core-executable, sec-annex-d-async-ext-executable). -/
def extCommands : List Command :=
  [{ name := "async-ext",
     summary := "$effect.pending() with blocked evaluations, abort events and the documents of hydration on the programs of async-full (sec-annex-d-async-ext-executable)",
     run := Full.runExtMany },
   { name := "async-signal",
     summary := "getAbortSignal() in evaluations with awaits and calls of async functions (sec-annex-d-async-ext-executable)",
     run := Full.runSignal },
   { name := "async-eager",
     summary := "the values that $state.eager reads on the programs of async (sec-annex-d-async-ext-executable)",
     run := runEagerMany }]

end SvelteAsync
