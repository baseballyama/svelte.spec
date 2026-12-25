/-
  Annex D.9 (SvelteAsync), work package 08-async-03: the command `pkg-08-async-03` of `svelte-model`.

  It reads the programs of `async-ext` (sec-annex-d-async-ext-executable) with one more field, `effects`,
  a list of expressions of the root content that `$effect`s read. The `n`-th input is an update
  (`{"update": [[source, value], ...]}`), the settlement of a pending run (`{"pick": k}`, the `k`-th one,
  or `{"resolve": [j, request, value]}`), the settlement of a run that is obsolete (`{"stale": k}`),
  `{"fork": [[source, value], ...]}`, or `{"commit": m}` or `{"discard": m}` of the fork of the `m`-th
  input. It runs the machine of `Pkg08Async03.lean` (`finit`, `fstep`) and writes, after mounting and
  after each input, the DOM, the pending runs of the open batches, the forks and the content that does
  not show yet, the runs of the effects that the input caused, the ids of the batches committed so far
  and of the open batches, and flags for the cases in which the result is implementation-defined or a
  known defect of the reference decides (sec-annex-e-async-list, sec-annex-f-async-settled-one-task).
-/
import SvelteAsync.Pkg08Async03Super
import SvelteAsync.IntExe

namespace SvelteAsync.Full.Pkg08Async03

open SvelteCore
open SvelteAsync (Rid)
open Lean (Json)

/-- An input of the executable. -/
inductive PInput where
  | f (i : FInput)
  | stale (k : Nat)
  | fork (t : Nat) (ws : List (Nat × Int))
  | commit (t : Nat)
  | discard (t : Nat)

/-- The `n`-th input from its JSON form; the fork of the `m`-th input has the time `m + 1`. -/
def pinputOfJson (n : Nat) (j : Json) : Except String PInput :=
  match j.getObjVal? "stale", j.getObjVal? "fork", j.getObjVal? "commit", j.getObjVal? "discard" with
  | .ok k, _, _, _ => do return .stale (← k.getNat?)
  | _, .ok w, _, _ => do return .fork (n + 1) (← fwritesOfJson w)
  | _, _, .ok m, _ => do return .commit ((← m.getNat?) + 1)
  | _, _, _, .ok m => do return .discard ((← m.getNat?) + 1)
  | _, _, _, _ => do return .f (← finputOfJson n j)

/-- The started pending runs: of the open batches, of the content that does not show yet, of the forks. -/
def fpending (s : FSt Int) : List (Run Int) :=
  livePending s.st ++ (s.forks.flatMap (·.runs)).filter (fun r => !r.blk && r.out.isNone)

/-- An open batch or a fork has in its view the write of an included batch to a source that an earlier open batch,
  which is not included, writes too: the value of the source is implementation-defined. -/
def viewGap (st : St Int) (forks : List (Batch Int)) : Bool :=
  (st.bs ++ forks).any (fun b => st.bs.any (fun a => earlier b a && st.bs.any (fun c => earlier a c && !inter b c)))

/-- The flags of an input, collected over its steps. -/
structure PFlags where
  /-- runs of several batches with the same key settle in one task, which the reference combines
    (sec-annex-f-async-settled-one-task) -/
  multi : Bool := false
  /-- two batches that write no common source have recorded an outcome of the same expression
    (`asyncOverlap`, `recOverlap`; implementation-defined) -/
  overlap : Bool := false
  /-- a committed write supersedes a write of an open batch or a fork (`supStep`; implementation-defined) -/
  sup : Bool := false
  /-- a merge changes the view of an open batch that is not one of the two merged ones
    (sec-mergebatch, sec-annex-d-async-row08b-findings) -/
  view : Bool := false
  /-- `viewGap`, before the settlement or after it -/
  gap : Bool := false
  /-- a fork is committed while an earlier open batch holds a write, to a source that the fork writes too,
    of a batch created after the fork that was merged into it: the reference lets the write of the fork
    replace the later one (async.fork.commit-order) -/
  late : Bool := false

/-- The state of the executable: the machine, the flags of the input, the forks that write a source that
  another batch has written and committed since their creation (`old`: in the views of the other batches,
  the reference then gives the source its value from before the fork), `outs`: the batch and the expression
  of every recorded outcome, and the runs that have been pending
  and have not settled (`{"stale": k}` settles one that is not pending any more). -/
structure PX where
  s : FSt Int
  fl : PFlags := {}
  old : List Nat := []
  outs : List (Nat × Nat) := []
  seen : List (Rid × Int) := []

/-- Two batches that write no common source have recorded an outcome of the same expression, also when a
  later run has replaced the one that settled: whether they overlap is implementation-defined
  (sec-annex-e-async-list). -/
def recOverlap (rec : List (Nat × Nat)) (bs : List (Batch Int)) : Bool :=
  let has (b : Batch Int) (j : Nat) : Bool := rec.any (fun p => p.2 == j && b.ids.contains p.1)
  bs.any (fun b => bs.any (fun b2 => decide (b.id < b2.id) && !inter b b2 && rec.any (fun p => has b p.2 && has b2 p.2)))

/-- One input of the machine, with its flags. -/
def pxstep (P : Comp Int) (x : PX) (e : FEvent Int) : PX :=
  let s' := fstep P x.s e
  let mid := fpre P x.s e
  let all := { mid.st with bs := mid.st.bs ++ mid.forks }
  let mv := decide (x.s.st.done.length = s'.st.done.length) && x.s.st.bs.any (fun b => s'.st.bs.any (fun b' =>
    decide (b'.id = b.id) && decide (b'.ids = b.ids) && b.runs.any (fun r => !r.blk && r.deps.any (fun d => match d.1 with
      | .sig y => decide (ov P.A (view P.A s'.st b') y ≠ d.2)
      | .asy _ => false))))
  let new := s'.st.done.take (s'.st.done.length - x.s.st.done.length)
  let old := (x.s.forks.filter (fun f => f.ws.any (fun w => new.any (fun d => d.src == w.src && d.bid != f.id)))).map (·.id)
  { x with s := s', old := x.old ++ old, fl := { x.fl with
      overlap := x.fl.overlap || asyncOverlap P.A all || recOverlap x.outs all.bs,
      sup := x.fl.sup || Conn.supStep x.s.st s'.st || Conn.superseded { s'.st with bs := s'.forks },
      view := x.fl.view || mv,
      gap := x.fl.gap || viewGap (fstart P x.s e).st (fstart P x.s e).forks || viewGap s'.st s'.forks,
      late := x.fl.late || match e with
        | .commitFork t => (findFork x.s t).toList.any (fun f => x.s.st.bs.any (fun b => decide (b.id < f.id) &&
            b.ws.any (fun w => decide (f.id < w.bid) && f.ws.any (fun w' => w'.src == w.src))))
        | _ => false } }

/-- Settle every pending run of expression `j` with request `q` with `v`. -/
def pxsettle (P : Comp Int) (x : PX) (j : Nat) (q v : Int) : PX :=
  let rids := ((fpending x.s).filter (fun r => r.rid.expr == j && r.req == q)).map (·.rid)
  let x := { x with outs := x.outs ++ rids.map (fun r => (r.bid, r.expr)), fl := { x.fl with multi := x.fl.multi || decide (1 < rids.length) },
                    seen := x.seen.filter (fun y => !rids.contains y.1) }
  rids.foldl (fun x r => pxstep P x (.input (.resolve r v))) x

/-- The runs that were pending, have not settled and are obsolete, and whose key is not that of a pending
  run. -/
def staleOf (x : PX) : List (Rid × Int) :=
  x.seen.filter (fun y => !((fpending x.s).any (fun r => r.rid == y.1 || (r.rid.expr == y.1.expr && r.req == y.2))))

/-- Apply an input; the result says which call the test settles. -/
def pxapply (P : Comp Int) (x : PX) : PInput → PX × Option (Nat × Int × Int)
  | .f (.update t ws) => (pxstep P x (.input (.update t ws)), none)
  | .f (.resolveAll j q v) => (pxsettle P x j q v, some (j, q, v))
  | .f (.pick k) =>
    let ps := fpending x.s
    match ps[k % (max ps.length 1)]? with
    | some r => (pxsettle P x r.rid.expr r.req (answerF r.rid.expr r.req), some (r.rid.expr, r.req, answerF r.rid.expr r.req))
    | none => (x, none)
  | .stale k =>
    let ps := staleOf x
    match ps[k % (max ps.length 1)]? with
    | some (r, q) =>
      -- the outcome is one that no evaluation computes, so that a value computed by the run would show
      (pxstep P { x with seen := x.seen.filter (fun y => !(y.1.expr == r.expr && y.2 == q)) } (.input (.resolve r (-1 - q))),
        some (r.expr, q, -1 - q))
    | none => (x, none)
  | .fork t ws => (pxstep P x (.fork t ws), none)
  | .commit t => (pxstep P x (.commitFork t), none)
  | .discard t => (pxstep P x (.discard t), none)

/-- The pending runs that have not been seen yet are added to `seen`. -/
def pxsee (x : PX) : PX :=
  { x with seen := (fpending x.s).foldl (fun acc r => if acc.any (fun y => y.1 == r.rid) then acc else acc ++ [(r.rid, r.req)]) x.seen }

/-- The observation after an input, `n0` being the length of the log of the effects before it, and `seen`
  the runs that were pending before it. -/
def pxobs (P : Comp Int) (n0 : Nat) (seen : List (Rid × Int)) (x : PX) : Json :=
  let st := x.s.st
  let d : Json := match dom P.A st with
    | none => .null
    | some l => domJson l
  Json.mkObj [("dom", d),
    ("pending", .arr ((fpending x.s).map (fun r => Json.arr #[nat r.rid.expr, int r.req])).toArray),
    ("started", .arr (((fpending x.s).filter (fun r => !seen.any (fun y => y.1 == r.rid))).map
      (fun r => Json.arr #[nat r.rid.expr, int r.req])).toArray),
    ("stale", nat (staleOf x).length),
    ("effects", .arr ((x.s.elog.drop n0).map (fun e => Json.arr #[nat e.1, int e.2])).toArray),
    ("commits", .arr ((commitsOf st.log).map (fun ids => Json.arr (ids.map nat).toArray)).toArray),
    ("open", .arr (st.bs.map (fun b => Json.arr (b.ids.map nat).toArray)).toArray),
    ("written", .arr (st.bs.map (fun b => Json.arr (b.ws.map (fun w => nat w.src)).toArray)).toArray),
    ("forks", .arr (x.s.forks.map (fun f => nat (f.id - 1))).toArray),
    ("multi", .bool x.fl.multi), ("overlap", .bool x.fl.overlap), ("sup", .bool x.fl.sup),
    ("view", .bool x.fl.view), ("forkLate", .bool x.fl.late), ("viewGap", .bool x.fl.gap),
    ("forkPrevious", .bool (st.bs.any (fun b => b.ids.any (fun i => x.old.contains i)))),
    ("heldBatch", .bool (!st.held.isEmpty && !st.bs.isEmpty)),
    ("depsDiffer", .bool ((st.bs ++ x.s.forks).any (fun b => b.runs.any (fun r => !r.blk &&
      match st.shown r.rid.expr with
      | some c => decide (r.deps.map (·.1) ≠ c.deps.map (·.1))
      | none => false))))]

/-- Run a program. -/
def runP (j : Json) : Except String Json := do
  let A ← extAppOfJson j
  let arrOf (k : String) : Except String (Array Json) := do
    match j.getObjValD k with
    | .null => return #[]
    | v => v.getArr?
  let effs ← (← arrOf "effects").mapM (FExpr.ofJson 64)
  let P : Comp Int := { A := A, nE := effs.size, ep := fun i => match effs[i]? with
    | some e => e.prog .pure
    | none => .pure 0 }
  let inputsJ ← arrOf "inputs"
  let inputs ← (List.range inputsJ.size).mapM (fun n => pinputOfJson n inputsJ[n]!)
  let x0 := pxsee { s := finit P }
  let (_, obs) := inputs.foldl (fun (acc : PX × List Json) i =>
      let (x, picked) := pxapply P { acc.1 with fl := {} } i
      let x := pxsee x
      let o := match pxobs P acc.1.s.elog.length acc.1.seen x, picked with
        | .obj kvs, some (j, q, v) => Json.obj (kvs.insert "resolved" (Json.arr #[nat j, int q, int v]))
        | o, _ => o
      (x, acc.2 ++ [o])) (x0, [])
  return Json.mkObj [("mount", pxobs P 0 [] x0), ("steps", .arr obs.toArray)]

/-- `runP` on an object or on each object of an array. -/
def runPMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runP)
  | _ => runP j

/-- The commands of the package. -/
def pkg08Async03Commands : List Command :=
  [{ name := "pkg-08-async-03",
     summary := "views, commits, merges and forks of batches with effects on the programs of async-ext (sec-annex-d-async)",
     run := runPMany }]

end SvelteAsync.Full.Pkg08Async03
