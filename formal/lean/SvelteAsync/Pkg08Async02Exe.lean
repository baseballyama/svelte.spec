/-
  Annex D.9 (SvelteAsync), work package 08-async-02: the command `pkg-08-async-02` of `svelte-model`.

  It reads the programs of `async-ext` (sec-annex-d-async-ext-executable), whose async expressions
  can have two more fields: `plain` (`"all"` or `"even"`: the operand of the `await` is not a thenable,
  always or for even requests, `Operand`) and `mod` (the outcome for request `q` is
  `1000 * (j + 1) + q mod m`, so that different requests can have equal outcomes). It runs the machine
  of `Pkg08Async02.lean` (`pinit`, `pstep`) and writes, after mounting and after each input, the DOM,
  the pending evaluations, `$effect.pending()` per boundary (`effectPending`) and at the position of
  each reader in the template (`readPending`), and the evaluations that the input started, in order
  (the `start` events that it added to the ledger). An evaluation whose operand is not a thenable is
  settled at once, as the job that ECMA-262 queues for it does.
-/
import SvelteAsync.Pkg08Async02Pending
import SvelteAsync.ExtExe

namespace SvelteAsync.Full.Pkg08Async02

open SvelteCore
open SvelteAsync (Rid)
open Lean (Json)

/-- How the operands and outcomes of an async expression are given (async.expr.value). -/
structure Spec where
  plain : String
  mod : Nat

/-- The outcome of the operation of expression `j` with request `q`. -/
def answerP (sp : Nat → Spec) (j : Nat) (q : Int) : Int :=
  1000 * (j + 1 : Nat) + (if (sp j).mod = 0 then q else q % (sp j).mod)

/-- The operand of the `await` of expression `j` with request `q` (async.expr.value). -/
def operandP (sp : Nat → Spec) (j : Nat) (q : Int) : Operand Int :=
  if (sp j).plain = "all" ∨ ((sp j).plain = "even" ∧ q % 2 = 0) then .value (answerP sp j q) else .thenable

/-- The pending evaluations of the state: the runs, then the evaluations with the current value. -/
def pendAll (s : PSt Int) : List (Rid × Int × Bool) :=
  ((runsOf s.st).filter (fun r => !r.blk && r.out.isNone)).map (fun r => (r.rid, r.req, false)) ++
    (s.cur.filter (fun c => !c.2.2)).map (fun c => (c.1, c.2.1, true))

/-- Settle every pending evaluation of expression `j` with request `q` with `w`: the evaluations with
  the current value first (they change nothing else), then the runs (sec-settlerun). -/
def settleKeyP (A : App Int) (op : Nat → Int → Operand Int) (s : PSt Int) (j : Nat) (q w : Int) : PSt Int :=
  let ps := (pendAll s).filter (fun e => e.1.expr == j && e.2.1 == q)
  let s1 := (ps.filter (·.2.2)).foldl (fun s e => pstep A op s (.settleCur e.1 e.2.1)) s
  (ps.filter (fun e => !e.2.2)).foldl (fun s e => pstep A op s (.input (.resolve e.1 w))) s1

/-- A settlement of expression `j` with request `q` records an outcome in a batch while another open
  batch that writes no common source has recorded one of the same expression, or records one at the same
  time: whether the two batches
  then overlap is implementation-defined (sec-annex-e-async; `asyncOverlap` before the first of them
  is committed). -/
def overlapAt (s : PSt Int) (j : Nat) (q : Int) : Bool :=
  s.st.bs.any (fun b => b.runs.any (fun r => r.rid.expr == j && r.req == q && !r.blk && r.out.isNone) &&
    s.st.bs.any (fun b2 => decide (b.id ≠ b2.id) && !inter b b2 && !inter b2 b &&
      b2.runs.any (fun r => r.rid.expr == j && (r.out.isSome || (!r.blk && r.req == q)))))

/-- Settle the evaluations whose operand is not a thenable, until there is none: their promises are
  already fulfilled (async.expr.value). The input says `-1`, which the machine ignores. The flag
  collects `overlapAt`. -/
def drain (A : App Int) (op : Nat → Int → Operand Int) : Nat → PSt Int × Bool → PSt Int × Bool
  | 0, s => s
  | n + 1, (s, f) =>
    match (pendAll s).find? (fun e => decide (op e.1.expr e.2.1 ≠ .thenable)) with
    | none => (s, f)
    | some e => drain A op n (settleKeyP A op s e.1.expr e.2.1 (-1), f || overlapAt s e.1.expr e.2.1)

/-- The boundaries whose content reads `$effect.pending()` in the generated tests: the position after
  the first token (the root paragraph), and the position after each `openB`. With the value read
  there (`readPending`). -/
def readers (A : App Int) (s : PSt Int) : List (List (Tok Int) × Bool) → List Int
  | [] => []
  | (pre, true) :: ps => readPending A s pre :: readers A s ps
  | (_, false) :: ps => readers A s ps

/-- The prefixes of a template, with whether a reader is placed after them. -/
def positions : List (Tok Int) → List (Tok Int) → List (List (Tok Int) × Bool)
  | _, [] => []
  | pre, t :: ts =>
    let here := match pre.getLast? with
      | some (.openB _) => true
      | some (.openE _) => pre.length == 1
      | _ => false
    (pre, here) :: positions (pre ++ [t]) ts

/-- The observation of a state, `n0` being the length of the ledger before the input. -/
def obsP (A : App Int) (op : Nat → Int → Operand Int) (n0 : Nat) (s : PSt Int) (overlap : Bool) : Json :=
  let st := s.st
  let d : Json := match dom A st with
    | none => .null
    | some l => domJson l
  let starts := (s.led.drop n0).filterMap (fun e => match e with
    | .start r q cu => some (Json.arr #[nat r.expr, int q, .bool cu])
    | _ => none)
  Json.mkObj [("dom", d),
    ("pending", .arr ((pendAll s).map (fun e => Json.arr #[nat e.1.expr, int e.2.1])).toArray),
    ("counts", .arr ((List.range A.nB).map (fun B => int (effectPending A s B))).toArray),
    ("reads", .arr ((readers A s (positions [] A.tmpl)).map int).toArray),
    ("starts", .arr starts.toArray),
    ("batches", nat st.bs.length),
    ("written", .arr ((st.bs.map (fun b => b.ws.map (fun w => nat w.src))).flatten).toArray),
    ("curAgain", .bool ((List.range (s.led.length - n0)).any (fun k => match s.led[n0 + k]? with
      | some (.start r q false) => (s.led.take (n0 + k)).any (fun e => match e with
        | .start r' q' true => r'.expr == r.expr && q' == q
        | _ => false)
      | _ => false))),
    ("curValue", .bool ((s.led.drop n0).any (fun e => match e with
      | .settle r _ _ true => (List.range A.nA).any (fun j => (A.gate j).contains r.expr)
      | .start r q true => decide (op r.expr q ≠ .thenable) && (List.range A.nA).any (fun j => (A.gate j).contains r.expr)
      | _ => false))),
    ("unmerged", .bool (specConflict A st)),
    ("heldBatch", .bool (!st.held.isEmpty && !st.bs.isEmpty)),
    ("held", .bool (!st.held.isEmpty)),
    ("sharedSource", .bool (st.bs.any (fun b => st.bs.any (fun b2 => decide (b.id ≠ b2.id) &&
      b.ws.any (fun w => b2.ws.any (fun w2 => w.src == w2.src)))))),
    ("asyncOverlap", .bool (overlap || asyncOverlap A st)),
    ("depsDiffer", .bool (st.bs.any (fun b => b.runs.any (fun r => !r.blk &&
      match st.shown r.rid.expr with
      | some c => decide (r.deps.map (·.1) ≠ c.deps.map (·.1))
      | none => false))))]

/-- The fuel of `drain`: every settlement of a chain of async values can start the next ones. -/
def drainFuel (A : App Int) : Nat := 8 * (A.nA + 1) * (A.nA + 1)

/-- Run a program (sec-annex-d-async-ext-executable, with the machine of this package). -/
def runP (j : Json) : Except String Json := do
  let A ← extAppOfJson j
  let asJ ← match j.getObjValD "asyncs" with
    | .null => pure #[]
    | v => v.getArr?
  let specs := asJ.map (fun a =>
    ({ plain := match a.getObjValD "plain" with | .str x => x | _ => "",
       mod := match (a.getObjValD "mod").getNat? with | .ok n => n | .error _ => 0 } : Spec))
  let sp : Nat → Spec := fun k => (specs[k]?).getD ⟨"", 0⟩
  let op := operandP sp
  let inputsJ ← match j.getObjValD "inputs" with
    | .null => pure #[]
    | v => v.getArr?
  let inputs ← (List.range inputsJ.size).mapM (fun n => finputOfJson n inputsJ[n]!)
  let (s0, f0) := drain A op (drainFuel A) (pinit A, false)
  let (_, obs) := inputs.foldl (fun (acc : PSt Int × List Json) i =>
      let s := acc.1
      let (s', f, picked) : PSt Int × Bool × Option (Nat × Int × Int) := match i with
        | .update t ws => (pstep A op s (.input (.update t ws)), false, none)
        | .resolveAll j q w => (settleKeyP A op s j q w, overlapAt s j q, some (j, q, w))
        | .pick k =>
          let ps := pendAll s
          match ps[k % (max ps.length 1)]? with
          | some (r, q, _) => (settleKeyP A op s r.expr q (answerP sp r.expr q), overlapAt s r.expr q, some (r.expr, q, answerP sp r.expr q))
          | none => (s, false, none)
      let (s'', f) := drain A op (drainFuel A) (s', f)
      let o := match obsP A op s.led.length s'' f, picked with
        | .obj kvs, some (j, q, v) => Json.obj (kvs.insert "resolved" (Json.arr #[nat j, int q, int v]))
        | o, _ => o
      (s'', acc.2 ++ [o])) (s0, [])
  return Json.mkObj [("mount", obsP A op 0 s0 f0), ("steps", .arr obs.toArray)]

/-- `runP` on an object or on each object of an array. -/
def runPMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runP)
  | _ => runP j

/-- The commands of the package. -/
def pkg08Async02Commands : List Command :=
  [{ name := "pkg-08-async-02",
     summary := "values of non-thenable operands, script steps, independent async deriveds and $effect.pending() on the programs of async-ext (sec-annex-d-async)",
     run := runPMany }]

end SvelteAsync.Full.Pkg08Async02
