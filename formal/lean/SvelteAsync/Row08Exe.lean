/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08): the command
  `async-row08` of `svelte-model`.

  `async-row08` reads the programs of `async-full` (sec-annex-d-async-full-executable) with a field
  `mode`:
  * `"merge"`: the machine with step 3 of CommitBatch for evaluations with the current value
    (`stepM`, Row08Merge.lean). It writes after mounting and after each input the DOM, the started
    pending runs as `[expression, request]`, whether the input merged batches for an evaluation
    with the current value (`curMerge`), and the flags of `async-int` that the tests cut at.
  * `"fail"`: the failed boundaries with the destruction of their content (`zstep`, Row08Fail.lean),
    where the outcome reported for a rejection of content that does not show yet (whose timing the
    model does not decide as the reference implementation does) is marked by subtracting 10^9,
    where a negative outcome is a rejection (inputs `reject k` as in `async-ext`), the boundary that
    handles the errors of an expression is its nearest boundary, and a failed boundary destroys the
    expressions of the boundaries it encloses. It writes the DOM with the `failed` snippets
    (`domZ`, a failed boundary `B` as the token `fail:B`), the failed boundaries, the started
    pending runs of expressions that are not destroyed (the work that the tests settle), the
    withdrawn runs, and `ok`, whether no destroyed work is left (true by `row08_fail_withdrawn`;
    written as a check of the executable).
  * `"dom"`: the observed machine of `async-int` in step with the machine with a world of signals
    (`dstep`, Row08Dom.lean) over the lawful world `Dc` (reasons are strings, the runtime's reason
    `"Error"`). After each input, for every new evaluation that requested a signal, user code makes
    `AbortSignal.any([signal])` (`dep`), a controller (`user`) and `AbortSignal.any([signal,
    user.signal])` (`mix`); before input `userAt`, and after every later input for the new
    controllers, user code aborts its controllers with the reason `"user"`. It writes the
    observation of `async-int`, with `sigs` as `[expression, request, signal aborted, dep aborted,
    dep reason, mix aborted, mix reason, user aborted]`, the reasons as strings (`""` when not
    aborted).
  Values are integers; the theorems do not use this instance.
-/
import SvelteAsync.Row08Merge
import SvelteAsync.Row08Fail
import SvelteAsync.IntExe
import SvelteAsync.Row08Dom

namespace SvelteAsync.Full.Row08

open SvelteAsync.Full SvelteAsync.Full.Conn

open SvelteCore
open SvelteAsync (Rid)
open Lean (Json)

/-! ## `merge` -/

/-- Settlement as `stabM`, counting the merges of step 3 for evaluations with the current value
  (sec-annex-d-async-row08). -/
def stabMI (A : App Int) : Nat → St Int → St Int × Nat
  | 0, st => (st, 0)
  | n + 1, st =>
    match findCur A st with
    | some (b, a) => let r := stabMI A n (revalAll A (mergeSt A st a b)); (r.1, r.2 + 1)
    | none =>
      match advance A st with
      | none => (st, 0)
      | some st' => stabMI A n st'

/-- One input with the count of merges (sec-annex-d-async-row08). -/
def stepMI (A : App Int) (st : St Int) (e : Event Int) : St Int × Nat :=
  let s := revalAll A (pre st e)
  stabMI A (measure A s) s

/-- The state of `merge`: the machine and the flags (sec-annex-d-async-row08). -/
structure MX where
  st : St Int
  cur : Bool := false
  sup : Bool := false
  reb : Bool := false
  ovl : Bool := false

/-- Apply one event (sec-annex-d-async-row08). -/
def mev (A : App Int) (x : MX) (e : Event Int) : MX :=
  let ovl := asyncOverlap A (pre x.st e)
  let r := stepMI A x.st e
  { st := r.1, cur := x.cur || decide (r.2 > 0), sup := x.sup || supStep x.st r.1,
    reb := x.reb || rebaseLit A x.st r.1, ovl := x.ovl || ovl }

/-- Settle every started pending run with key `(j, req)` (sec-annex-d-async-row08). -/
def msettleKey (A : App Int) (x : MX) (j : Nat) (req v : Int) : MX :=
  let rids := ((livePending x.st).filter (fun r => r.rid.expr == j && r.req == req)).map (·.rid)
  rids.foldl (fun x r => mev A x (.resolve r v)) x

/-- Apply an input of `async-full` (sec-annex-d-async-row08). -/
def mapply (A : App Int) (x : MX) : FInput → MX × Option (Nat × Int × Int)
  | .update _ ws => (mev A x (.update x.st.clock ws), none)
  | .resolveAll j req v => (msettleKey A x j req v, none)
  | .pick k =>
    let ps := (livePending x.st).map (fun r => (r.rid.expr, r.req))
    match ps[k % (max ps.length 1)]? with
    | some (j, req) => (msettleKey A x j req (answerF j req), some (j, req, answerF j req))
    | none => (x, none)

/-- The observation of `merge` (sec-annex-d-async-row08). -/
def mObs (A : App Int) (x : MX) : Json :=
  let st := x.st
  Json.mkObj [("dom", match dom A st with | none => .null | some l => domJson l),
    ("pending", .arr ((livePending st).map (fun r => Json.arr #[nat r.rid.expr, int r.req])).toArray),
    ("curMerge", .bool x.cur),
    ("held", .bool (!st.held.isEmpty)),
    ("heldBatch", .bool (!st.held.isEmpty && !st.bs.isEmpty)),
    ("asyncOverlap", .bool (asyncOverlap A st || x.ovl)),
    ("superseded", .bool (superseded st || x.sup)),
    ("rebaseLit", .bool x.reb),
    ("depsDiffer", .bool (st.bs.any (fun b => b.runs.any (fun r => !r.blk &&
      match st.shown r.rid.expr with
      | some c => decide (r.deps.map (·.1) ≠ c.deps.map (·.1))
      | none => false))))]

/-- `merge` on one program (sec-annex-d-async-row08). -/
def runMerge (A : App Int) (inputs : List FInput) : Json :=
  let x0 : MX := { st := initM A }
  let (_, obs) := inputs.foldl (fun (acc : MX × List Json) i =>
      let (x, picked) := mapply A { acc.1 with cur := false, sup := false, reb := false, ovl := false } i
      let o := match mObs A x, picked with
        | .obj kvs, some (j, req, v) => Json.obj (kvs.insert "resolved" (Json.arr #[nat j, int req, int v]))
        | o, _ => o
      (x, acc.2 ++ [o])) (x0, [])
  Json.mkObj [("mount", mObs A x0), ("steps", .arr obs.toArray)]

/-! ## `fail` -/

/-- `B` is the boundary `b` or encloses it, through the parents `par` (sec-annex-d-async-row08). -/
def encl (par : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, B, b => b == B
  | n + 1, B, b => b == B || (b != 0 && encl par n B (par b))

/-- The parameters of the executable (sec-annex-d-async-row08): negative outcomes are rejections,
  the nearest boundary handles the errors, and a failed boundary other than the root destroys the
  expressions whose nearest boundary it encloses. -/
def fparams (A : App Int) (par : Nat → Nat) : FP Int :=
  { isRej := fun v => decide (v < 0), eb := A.nb,
    inB := fun B j => B != 0 && encl par A.nB B (A.nb j) }

/-- The pending keys of work that is not destroyed (sec-annex-d-async-row08). -/
def zPending (P : FP Int) (f : ZSt Int) : List (Nat × Int) :=
  ((livePending f.st).filter (fun r => !dz P.inB f.failed r.rid.expr)).map (fun r => (r.rid.expr, r.req))

/-- Settle every started pending run with key `(j, req)`, as `settleKey` (sec-settlerun;
  sec-annex-d-async-row08-tests). -/
def zsettleKey (A : App Int) (P : FP Int) (f : ZSt Int) (j : Nat) (req v : Int) : ZSt Int :=
  let rids := ((livePending f.st).filter (fun r => r.rid.expr == j && r.req == req)).map (·.rid)
  rids.foldl (fun f r => zstep A P f (.resolve r v)) f

/-- Apply an input of `async-ext` (sec-annex-d-async-row08). -/
def zapply (A : App Int) (P : FP Int) (f : ZSt Int) : XInput → ZSt Int × Option (Nat × Int × Int)
  | .f (.update _ ws) => (zstep A P f (.update f.st.clock ws), none)
  | .f (.resolveAll j req v) => (zsettleKey A P f j req v, none)
  | .f (.pick k) =>
    let ps := zPending P f
    match ps[k % (max ps.length 1)]? with
    | some (j, req) => (zsettleKey A P f j req (answerF j req), some (j, req, answerF j req))
    | none => (f, none)
  | .reject k =>
    let ps := zPending P f
    match ps[k % (max ps.length 1)]? with
    | some (j, req) =>
      let held := f.st.held.any (fun r => r.rid.expr == j && r.req == req && r.out.isNone)
      (zsettleKey A P f j req (-answerF j req), some (j, req, if held then -answerF j req - 1000000000 else -answerF j req))
    | none => (f, none)

/-- The DOM tokens with the `failed` snippets as JSON (sec-annex-d-async-row08-tests). -/
def zdomJson (l : List (ZTok Int)) : Json :=
  .arr (l.map (fun t => match t with
    | .d (.val (some v)) => Json.str s!"v:{v}"
    | .d (.val none) => Json.str "v:"
    | .d (.openE n) => Json.str s!"<{n}"
    | .d .closeE => Json.str ">"
    | .d (.pend b) => Json.str s!"pend:{b}"
    | .failed b => Json.str s!"fail:{b}")).toArray

/-- The observation of `fail` (sec-annex-d-async-row08). -/
def zObs (A : App Int) (P : FP Int) (f : ZSt Int) : Json :=
  Json.mkObj [("dom", match domZ A f with | none => .null | some l => zdomJson l),
    ("failed", .arr ((f.failed.filter (· != 0)).map nat).toArray),
    ("pending", .arr ((zPending P f).map (fun k => Json.arr #[nat k.1, int k.2])).toArray),
    ("withdrawn", .arr (f.wd.map (fun x => nat x.expr)).toArray),
    ("ok", .bool (dzPending P.inB f.failed f.st).isEmpty),
    ("heldBatch", .bool (!f.st.held.isEmpty && !f.st.bs.isEmpty)),
    ("asyncOverlap", .bool (asyncOverlap A f.st)),
    ("superseded", .bool (superseded f.st)),
    ("depsDiffer", .bool (f.st.bs.any (fun b => b.runs.any (fun r => !r.blk &&
      match f.st.shown r.rid.expr with
      | some c => decide (r.deps.map (·.1) ≠ c.deps.map (·.1))
      | none => false))))]

/-- `fail` on one program (sec-annex-d-async-row08). -/
def runFail (A : App Int) (par : Nat → Nat) (inputs : List XInput) : Json :=
  let P := fparams A par
  let f0 := zinit A P
  let (_, obs) := inputs.foldl (fun (acc : ZSt Int × List Json) i =>
      let (f, picked) := zapply A P acc.1 i
      let o := match zObs A P f, picked with
        | .obj kvs, some (j, req, v) => Json.obj (kvs.insert "resolved" (Json.arr #[nat j, int req, int v]))
        | o, _ => o
      (f, acc.2 ++ [o])) (f0, [])
  Json.mkObj [("mount", zObs A P f0), ("steps", .arr obs.toArray)]

/-! ## `dom` -/

/-- The world of signals of the executable: `Dc` with string reasons (sec-annex-d-async-row08-dom). -/
abbrev DWd := Wd (EvalId Int) String

/-- The state of `dom` (sec-annex-d-async-row08-tests): the observations of `async-int`, the machine
  with a world of signals, the evaluations seen, and for each the handles of `dep`, `user` and
  `mix`. -/
structure DX where
  x : ISt
  d : DSt Int DWd
  seen : List (Rid × Int) := []
  hs : List (Rid × Nat × Nat × Nat) := []
  userAborted : Bool := false

/-- One observed input, in both machines (sec-annex-d-async-row08-dom). -/
def dxstep (A : App Int) (z : DX) (e : OEvent Int) : DX :=
  { z with x := istep A z.x e, d := dstep A (Dc (EvalId Int) String) "Error" z.d (.mach e) }

/-- An operation of user code (sec-annex-d-async-row08-dom). -/
def dxuser (A : App Int) (z : DX) (i : DIn Int String) : DX :=
  { z with d := dstep A (Dc (EvalId Int) String) "Error" z.d i }

/-- Settle every pending evaluation with key `(j, req)`, as `isettleKey` (sec-annex-d-async-row08-tests). -/
def dxsettleKey (A : App Int) (z : DX) (j : Nat) (req v : Int) : DX :=
  let cs := z.x.o.cur.filter (fun c => c.1.expr == j && c.2.1 == req && !c.2.2)
  let z1 := cs.foldl (fun z c => dxstep A z (.settleCur c.1 c.2.1)) z
  let rids := ((livePending z1.x.o.st).filter (fun r => r.rid.expr == j && r.req == req)).map (·.rid)
  rids.foldl (fun z r => dxstep A z (.input (.resolve r v))) z1

/-- Apply an input, as `iapply` (sec-annex-d-async-row08-tests). -/
def dxapply (A : App Int) (z : DX) : IInput → DX × Option (Nat × Int × Int)
  | .f (.update _ ws) => (dxstep A z (.input (.update z.x.o.st.clock ws)), none)
  | .settled ws =>
    let t := z.x.o.st.clock
    let z' := { z with x := { z.x with proms := z.x.proms ++ [(t, false)] } }
    (dxstep A z' (.input (.update t ws)), none)
  | .f (.resolveAll j req v) => (dxsettleKey A z j req v, none)
  | .f (.pick k) =>
    let ps := specPending z.x.o
    match ps[k % (max ps.length 1)]? with
    | some (j, req) => (dxsettleKey A z j req (answerF j req), some (j, req, answerF j req))
    | none => (z, none)

/-- Abort every controller of user code with the reason `"user"` (sec-annex-d-async-row08-tests). -/
def dxabortUsers (A : App Int) (z : DX) : DX :=
  z.hs.foldl (fun z h => dxuser A z (.userAbort h.2.2.1 "user")) z

/-- User code on the new evaluations: `dep`, a controller and `mix` (sec-annex-d-async-row08-tests). -/
def dxnew (A : App Int) (z : DX) : DX :=
  let new := (addSeen z.seen (sigEvals A z.x.o.st)).drop z.seen.length
  let z1 := new.foldl (fun z e =>
      let n0 := z.d.nxt
      let z := dxuser A z (.userAny [.spec (.run e.1)])
      let z := dxuser A z .ctl
      let z := dxuser A z (.userAny [.spec (.run e.1), .user (n0 + 1)])
      let z := { z with hs := z.hs ++ [(e.1, n0, n0 + 1, n0 + 2)] }
      if z.userAborted then dxuser A z (.userAbort (n0 + 1) "user") else z) z
  { z1 with seen := z.seen ++ new }

/-- The observation of `dom` (sec-annex-d-async-row08-tests). -/
def dxObs (A : App Int) (z : DX) : Json :=
  let D := Dc (EvalId Int) String
  let rs (h : H (EvalId Int)) : Json := Json.str ((D.reason z.d.w h).getD "")
  let sigs := z.seen.map (fun e =>
    match z.hs.find? (fun h => h.1 == e.1) with
    | some (_, nd, nu, nm) =>
      Json.arr #[nat e.1.expr, int e.2, .bool (D.aborted z.d.w (.spec (.run e.1))),
        .bool (D.aborted z.d.w (.user nd)), rs (.user nd), .bool (D.aborted z.d.w (.user nm)), rs (.user nm),
        .bool (D.aborted z.d.w (.user nu))]
    | none => Json.arr #[nat e.1.expr, int e.2])
  match intObsJson A z.x z.seen with
  | .obj kvs => Json.obj (kvs.insert "sigs" (.arr sigs.toArray))
  | o => o

/-- `dom` on one program (sec-annex-d-async-row08-tests). -/
def runDom (A : App Int) (inputs : List IInput) (userAt : Nat) : Json :=
  let x0 : ISt := { o := oinit A, proms := [], sigs := abortAll (oinit A) () (fun _ => DSig.fresh) }
  let z0 := dxnew A { x := x0, d := dinit A (Dc (EvalId Int) String) "Error" (wd0 (EvalId Int) String) }
  let (_, obs) := (List.range inputs.length).foldl (fun (acc : DX × List Json) n =>
      let z := { acc.1 with x := { acc.1.x with ovl := false, brep := false, sup := false } }
      let z := if n = userAt then { dxabortUsers A z with userAborted := true } else z
      let (z, picked) := dxapply A z (inputs.getD n (.f (.pick 0)))
      let z := dxnew A z
      let o := match dxObs A z, picked with
        | .obj kvs, some (j, req, v) => Json.obj (kvs.insert "resolved" (Json.arr #[nat j, int req, int v]))
        | o, _ => o
      (z, acc.2 ++ [o])) (z0, [])
  Json.mkObj [("mount", dxObs A z0), ("steps", .arr obs.toArray)]

/-! ## The command -/

/-- `svelte-model async-row08` on one program (sec-annex-d-async-row08). -/
def runRow08 (j : Json) : Except String Json := do
  let A ← extAppOfJson j
  let inputsJ ← match j.getObjValD "inputs" with
    | .null => pure #[]
    | v => v.getArr?
  match j.getObjValD "mode" with
  | .str "merge" =>
    let inputs ← (List.range inputsJ.size).mapM (fun n => finputOfJson n inputsJ[n]!)
    return runMerge A inputs
  | .str "fail" =>
    let inputs ← (List.range inputsJ.size).mapM (fun n => xinputOfJson n inputsJ[n]!)
    let bsJ ← match j.getObjValD "boundaries" with
      | .null => pure #[]
      | v => v.getArr?
    let pars ← bsJ.toList.mapM (fun b => match b.getObjValD "parent" with
      | .null => pure 0
      | v => v.getNat?)
    return runFail A (fun B => pars.getD B 0) inputs
  | .str "dom" =>
    let inputs ← (List.range inputsJ.size).mapM (fun n => iinputOfJson n inputsJ[n]!)
    let userAt ← match j.getObjValD "userAt" with
      | .null => pure inputsJ.size
      | v => v.getNat?
    return runDom A inputs userAt
  | m => .error s!"unknown mode {m.compress}"

/-- `runRow08` on an object or on each object of an array (sec-annex-d-async-row08). -/
def runRow08Many (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runRow08)
  | _ => runRow08 j

/-- The command of row 08 (sec-annex-d-core-executable, sec-annex-d-async-row08). -/
def row08Commands : List Command :=
  [{ name := "async-row08",
     summary := "step 3 of CommitBatch for evaluations with the current value, failed boundaries with the destruction of their content, and the AbortSignal world, on the programs of async-full (sec-annex-d-async-row08)",
     run := runRow08Many }]

end SvelteAsync.Full.Row08
