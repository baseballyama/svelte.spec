/-
  Annex D.9 (SvelteAsync), work package 08-async-05: the command `pkg-08-async-05` of `svelte-model`.

  It reads the programs of `async-ext` (sec-annex-d-async-ext-executable) with the fields `effects` (as
  `pkg-08-async-03`) and `steps`, a list of steps. A step is a list of calls that a program makes without
  returning to the event loop, and then the changes that are pending are flushed:

  * `{"write": [[source, value], ...]}`, `{"flush": true}`;
  * `{"fork": fn}`, the `k`-th successful call of which gives the fork `k`; `{"effectFork": fn}`, the same
    call in the body of an effect; `{"commit": k}`, `{"discard": k}`;
  * `{"pick": k}` or `{"resolve": [j, request, value]}`: a run settles.

  The function of a fork is a list of `{"write": [i, v]}`, `{"add": [i, k, d]}` (`s_i = s_k + d`),
  `{"throw": v}` and `{"fork": fn, "catch": bool}` (after a caught error the function goes on).

  It runs the definitions of `Pkg08Async05.lean` (`writeW`, `flushW`, `forkW`, `commitW`, `discardW`,
  `settleW`), and writes, at the end of the calls of a step and after the flush, the DOM, the values of the
  sources outside batches, the results of the calls of `fork()`, the calls of `q` so far with the state of
  the signal of their evaluation, and the states of the promises of `commit()`; and the flags of
  `pkg-08-async-03` for the cases in which the result is implementation-defined or a known defect of the
  reference decides.
-/
import SvelteAsync.Pkg08Async05Main
import SvelteAsync.Pkg08Async03Exe

namespace SvelteAsync.Full.Pkg08Async05

open SvelteCore
open SvelteAsync (Rid)
open SvelteAsync.Full.Pkg08Async03 hiding Current
open SvelteAsync.Full.Row08 (ErrO)
open Lean (Json)

/-- The function of a fork from its JSON form. -/
def fnOfJson : Nat → List Json → Except String (Fn Int)
  | 0, _ => .error "function too deep"
  | _ + 1, [] => .ok .done
  | n + 1, j :: rest =>
    match j.getObjVal? "write", j.getObjVal? "add", j.getObjVal? "throw", j.getObjVal? "fork" with
    | .ok w, _, _, _ => do
      match w with
      | .arr #[i, v] => return .write (← i.getNat?) (← v.getInt?) (← fnOfJson n rest)
      | _ => throw "invalid write"
    | _, .ok w, _, _ => do
      match w with
      | .arr #[i, k, d] =>
        let i ← i.getNat?
        let d ← d.getInt?
        let more ← fnOfJson n rest
        return .read (.src (← k.getNat?)) (fun x => .write i (x + d) more)
      | _ => throw "invalid add"
    | _, _, .ok v, _ => do return .throw (.user (← v.getInt?))
    | _, _, _, .ok f => do
      let fn ← fnOfJson n (← f.getArr?).toList
      let caught ← (← j.getObjVal? "catch").getBool?
      let more ← fnOfJson n rest
      return .fork fn (fun r => match r with
        | .ok _ => .write 0 (-999) more
        | .error e => if caught then more else .throw e)
    | _, _, _, _ => throw s!"invalid function {j.compress}"

/-- A call of a step. -/
inductive COp where
  | write (ws : List (Nat × Int))
  | flush
  | fork (eff : Bool) (fn : Fn Int)
  | commit (k : Nat)
  | discard (k : Nat)
  | pick (k : Nat)
  | resolve (j : Nat) (q v : Int)

def copOfJson (j : Json) : Except String COp := do
  match j.getObjVal? "write", j.getObjVal? "flush", j.getObjVal? "fork", j.getObjVal? "effectFork" with
  | .ok w, _, _, _ => return .write (← fwritesOfJson w)
  | _, .ok _, _, _ => return .flush
  | _, _, .ok f, _ => return .fork false (← fnOfJson 64 (← f.getArr?).toList)
  | _, _, _, .ok f => return .fork true (← fnOfJson 64 (← f.getArr?).toList)
  | _, _, _, _ =>
    match j.getObjVal? "commit", j.getObjVal? "discard", j.getObjVal? "pick", j.getObjVal? "resolve" with
    | .ok k, _, _, _ => return .commit (← k.getNat?)
    | _, .ok k, _, _ => return .discard (← k.getNat?)
    | _, _, .ok k, _ => return .pick (← k.getNat?)
    | _, _, _, .ok (.arr #[a, q, v]) => return .resolve (← a.getNat?) (← q.getInt?) (← v.getInt?)
    | _, _, _, _ => throw s!"invalid call {j.compress}"

/-- An ECMAScript for the executable: the `Error` with a message is a text. -/
def exJ : ErrO String := { newError := fun m => "Error: " ++ m, isError := fun r => ∃ m, r = "Error: " ++ m }

theorem exJ_lawful : exJ.Lawful := fun m => ⟨m, rfl⟩

/-- The state of the executable: the world, the flags of `pkg-08-async-03`, the forks by the order of their
  calls, the runs that have started, with their requests, and the results of the calls of `fork()` in the
  step. -/
structure XW where
  w : World Int String
  px : PX
  forks : List Nat := []
  calls : List (Rid × Int) := []
  res : List String := []

/-- The started runs of a state. -/
def runsOf (s : Pkg08Async03.FSt Int) : List (Rid × Int) :=
  ((s.st.bs.flatMap (·.runs) ++ s.forks.flatMap (·.runs) ++ s.st.held).filter (fun r => !r.blk)).map (fun r => (r.rid, r.req))

/-- An input starts a run of a fork that existed before it, although it commits nothing: a merge has changed
  the view of the fork, and when it is evaluated again then is implementation-defined (sec-mergebatch,
  sec-annex-e-async-list). -/
def forkViewMoved (s s' : Pkg08Async03.FSt Int) : Bool :=
  decide (s.st.done.length = s'.st.done.length) && s'.forks.any (fun f => s.forks.any (fun g => g.id == f.id &&
    f.runs.any (fun r => !r.blk && !g.runs.any (fun q => q.rid == r.rid))))

/-- The runs of the states through which an input goes, in the order in which they appear, and the flags. -/
def track (P : Comp Int) (x : XW) (e : FEvent Int) : XW :=
  let t := x.w.t
  let a := mark P (fstart P t.s e) t.cm
  let b := mark P (ffirst P t.s e) a.cm
  let sts := [a, b] ++ (List.range (measure P.A b.s.st + 1)).map (fun k => tstab P k b)
  let calls := sts.foldl (fun acc s => (runsOf s.s).foldl (fun acc r => if acc.any (fun y => y.1 == r.1) then acc else acc ++ [r]) acc) x.calls
  let px := pxstep P { x.px with s := t.s } e
  { x with calls := calls, px := { px with fl := { px.fl with view := px.fl.view || forkViewMoved t.s px.s } } }

/-- `x` is the state before a call, and `y` the one after it. The machine validates the forks after a commit
  before `mstep` discards those that the commit has made obsolete (step 9.a of CommitBatch): a run that such
  a fork starts in between is not a call of the program. -/
def dropGone (x y : XW) : XW :=
  let gone := (y.w.objs.filter (fun o => o.gone && !x.w.objs.any (fun p => p.id == o.id && p.gone))).map (·.id)
  { y with calls := y.calls.filter (fun r => !(gone.contains r.1.bid && !x.calls.any (fun c => c.1 == r.1))) }

def flushX (P : Comp Int) (x0 : XW) : XW :=
  let x := if x0.w.cur.isEmpty then x0 else track P x0 (.input (.update x0.w.t.s.st.clock x0.w.cur))
  dropGone x0 { x with w := flushW P exJ x.w }

def errText : Err Int → String
  | .timing => "fork_timing"
  | .discarded => "fork_discarded"
  | .user v => s!"user:{v}"

/-- Settle every pending run of `j` with the request `q`. -/
def settleX (P : Comp Int) (x : XW) (j : Nat) (q v : Int) : XW :=
  let rids := ((fpending x.w.t.s).filter (fun r => r.rid.expr == j && r.req == q)).map (·.rid)
  let fl := { x.px.fl with multi := x.px.fl.multi || decide (1 < rids.length) }
  let x := { x with px := { x.px with outs := x.px.outs ++ rids.map (fun r => (r.bid, r.expr)), fl := fl } }
  rids.foldl (fun x r => dropGone x { track P x (.input (.resolve r v)) with w := settleW P exJ x.w r v }) x

def applyX (P : Comp Int) (x : XW) : COp → XW × Option (Nat × Int × Int)
  | .write ws => ({ x with w := ws.foldl (fun w p => writeW P w p.1 p.2) x.w }, none)
  | .flush => (flushX P x, none)
  | .fork eff fn =>
    -- an effect runs in a flush, after which no change is pending
    let x := flushX P x
    let r := forkW P exJ eff x.w fn
    let x := match r.2 with
      | .ok n => track P x (.fork n (fn.run P.A x.w.t.s.st.hist x.w.t.s.st.clock []).1)
      | .error _ => x
    let made := match r.2 with
      | .ok n => [n]
      | .error _ => []
    let text := match r.2 with
      | .ok _ => "ok"
      | .error e => errText e
    ({ x with w := r.1, forks := x.forks ++ made, res := x.res ++ [text] }, none)
  | .commit k =>
    match x.forks[k]? with
    | some n => (dropGone x { track P x (.commitFork n) with w := commitW P exJ x.w n }, none)
    | none => (x, none)
  | .discard k =>
    match x.forks[k]? with
    | some n => ({ track P x (.discard n) with w := discardW P exJ x.w n }, none)
    | none => (x, none)
  | .pick k =>
    let ps := fpending x.w.t.s
    match ps[k % (max ps.length 1)]? with
    | some r =>
      let v := answerF r.rid.expr r.req
      (settleX P x r.rid.expr r.req v, some (r.rid.expr, r.req, v))
    | none => (x, none)
  | .resolve j q v => (settleX P x j q v, some (j, q, v))

def promText : PSta Int → String
  | .pending => "pending"
  | .resolved => "resolved"
  | .rejected e => errText e

/-- The observation of a world. -/
def obsX (P : Comp Int) (nS : Nat) (n0 : Nat) (x : XW) : Json :=
  let base := pxobs P n0 [] { x.px with s := x.w.t.s }
  let extra : List (String × Json) := [
    ("values", .arr ((List.range nS).map (fun i => int (x.w.val P i))).toArray),
    ("results", .arr (x.res.map Json.str).toArray),
    ("calls", .arr (x.calls.map (fun r => Json.arr #[nat r.1.expr, int r.2, nat r.1.bid, .bool (x.w.sigs r.1).aborted,
      match (x.w.sigs r.1).reason with
        | some m => .str m
        | none => .null,
      .bool (match x.w.t.s.st.shown r.1.expr with
        | some c => c.rid == r.1
        | none => false)])).toArray),
    ("promises", .arr (x.w.proms.map (fun p => Json.str (promText p.2))).toArray),
    ("gone", .arr (x.w.objs.map (fun o => Json.bool o.gone)).toArray)]
  match base with
  | .obj kvs => .obj (extra.foldl (fun m p => m.insert p.1 p.2) kvs)
  | b => b

/-- Run a program. -/
def runX (j : Json) : Except String Json := do
  let A ← extAppOfJson j
  let arrOf (j : Json) (k : String) : Except String (Array Json) := do
    match j.getObjValD k with
    | .null => return #[]
    | v => v.getArr?
  let effs ← (← arrOf j "effects").mapM (FExpr.ofJson 64)
  let nS := (← arrOf j "sources").size
  let P : Comp Int := { A := A, nE := effs.size, ep := fun i => match effs[i]? with
    | some e => e.prog .pure
    | none => .pure 0 }
  let steps ← (← arrOf j "steps").toList.mapM (fun s => do (← s.getArr?).toList.mapM copOfJson)
  let w0 := initW P exJ
  let x0 : XW := { w := w0, px := { s := w0.t.s }, calls := runsOf w0.t.s }
  let (_, obs) := steps.foldl (fun (acc : XW × List Json) ops =>
      let n0 := acc.1.w.t.s.elog.length
      let x := { acc.1 with res := [], px := { acc.1.px with fl := {} } }
      let (x, picked) := ops.foldl (fun (p : XW × List Json) op =>
        let (x, r) := applyX P p.1 op
        (x, p.2 ++ match r with
          | some (j, q, v) => [Json.arr #[nat j, int q, int v]]
          | none => [])) (x, [])
      let sync := obsX P nS n0 x
      let x := flushX P x
      (x, acc.2 ++ [Json.mkObj [("sync", sync), ("after", obsX P nS n0 x), ("resolved", .arr picked.toArray)]])) (x0, [])
  return Json.mkObj [("mount", obsX P nS 0 x0), ("steps", .arr obs.toArray)]

/-- `runX` on an object or on each object of an array. -/
def runXMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runX)
  | _ => runX j

/-- The commands of the package. -/
def pkg08Async05Commands : List Command :=
  [{ name := "pkg-08-async-05",
     summary := "fork objects, promises of commit() and abort signals across batches on the programs of async-ext (sec-annex-d-async)",
     run := runXMany }]

end SvelteAsync.Full.Pkg08Async05
