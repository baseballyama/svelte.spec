/-
  Annex D.9 (SvelteAsync), package 04-state-12: the command `pkg-04-state-12` of `svelte-model`: programs over integers with
  reactions that read state plainly and with `$state.eager`, run by `einit`, `estep` and `hstep`. The theorems do not use this
  instance.
-/
import SvelteAsync.Pkg04State12
import SvelteAsync.Exe

namespace SvelteAsync.Pkg04State12

open SvelteCore
open SvelteReactivity (Sig Graph)
open Lean (Json)

/-- The expressions of the tests: a source, a derived, an integer, a sum, a conditional (`c ? a : b`), `need(e)` (a function that
  throws `e` when it is negative, and returns it otherwise), and `$state.eager(e)`. -/
inductive Ex where
  | src (i : Nat)
  | der (k : Nat)
  | lit (n : Int)
  | add (a b : Ex)
  | ite (c a b : Ex)
  | need (e : Ex)
  | eager (e : Ex)

/-- The argument of `$state.eager`. A rune call inside of it is not modelled: `ofJson` rejects it. -/
def Ex.arg : Ex → (Int → Arg Int) → Arg Int
  | .src i, k => .read (.src i) k
  | .der d, k => .read (.der d) k
  | .lit n, k => k n
  | .add a b, k => a.arg (fun x => b.arg (fun y => k (x + y)))
  | .ite c a b, k => c.arg (fun x => if x ≠ 0 then a.arg k else b.arg k)
  | .need e, k => e.arg (fun x => if x < 0 then .throw x else k x)
  | .eager e, k => e.arg k

def Ex.code : Ex → (Int → Code Int) → Code Int
  | .src i, k => .read (.src i) k
  | .der d, k => .read (.der d) k
  | .lit n, k => k n
  | .add a b, k => a.code (fun x => b.code (fun y => k (x + y)))
  | .ite c a b, k => c.code (fun x => if x ≠ 0 then a.code k else b.code k)
  | .need e, k => e.code (fun x => if x < 0 then .throw x else k x)
  | .eager e, k => .eager (e.arg .ret) k

def Ex.ofJson (inEager : Bool) : Nat → Json → Except String Ex
  | 0, _ => .error "expression too deep"
  | n + 1, j => do
    match j with
    | .obj kvs =>
      match kvs.toList with
      | [("src", v)] => return .src (← v.getNat?)
      | [("der", v)] => return .der (← v.getNat?)
      | [("lit", v)] => return .lit (← v.getInt?)
      | [("add", .arr #[a, b])] => return .add (← ofJson inEager n a) (← ofJson inEager n b)
      | [("ite", .arr #[c, a, b])] => return .ite (← ofJson inEager n c) (← ofJson inEager n a) (← ofJson inEager n b)
      | [("need", e)] => return .need (← ofJson inEager n e)
      | [("eager", e)] => if inEager then throw "$state.eager in $state.eager" else return .eager (← ofJson true n e)
      | _ => throw s!"invalid expression {j.compress}"
    | _ => throw s!"invalid expression {j.compress}"

def stmOfJson (j : Json) : Except String (Stm Int) := do
  match j.getObjVal? "set", j.getObjVal? "log" with
  | .ok (.arr #[i, e]), _ => return .set (← i.getNat?) ((← Ex.ofJson false 64 e).code .ret)
  | _, .ok e => return .log ((← Ex.ofJson false 64 e).code .ret)
  | _, _ => throw s!"invalid statement {j.compress}"

private def int (n : Int) : Json := .num (Lean.JsonNumber.fromInt n)
private def nat (n : Nat) : Json := .num (Lean.JsonNumber.fromNat n)

/-- What a reaction shows, and how often it has run. -/
def rxJson : Option (RSt Int) → Json
  | none => .null
  | some r => Json.mkObj [match r.last.out with | .ok v => ("out", int v) | .error x => ("error", int x), ("runs", nat r.runs)]

def obs (n : Nat) (es : ESt Int) : Json :=
  let dom : Json := match es.st.dom with
    | none => .null
    | some xs => .arr (xs.map (fun x => match x with | some v => int v | none => .null)).toArray
  Json.mkObj [("dom", dom), ("rx", .arr ((List.range n).map (fun i => rxJson (es.rs i))).toArray)]

def runOne (j : Json) : Except String Json := do
  let arrOf (k : String) : Except String (List Json) := do
    match j.getObjValD k with
    | .null => return []
    | v => return (← v.getArr?).toList
  let init ← (← arrOf "sources").mapM (fun x => x.getInt?)
  let ders ← (← arrOf "deriveds").mapM (Expr.ofJson 64)
  let asyncs ← (← arrOf "asyncs").mapM (Expr.ofJson 64)
  let rxs ← (← arrOf "rx").mapM (fun r => do
    let shown ← match r.getObjValD "shown" with
      | .null => pure (Expr.lit 1)
      | s => Expr.ofJson 64 s
    return (⟨fun o => (shown.prog .pure).eval o ≠ 0, (← Ex.ofJson false 64 (r.getObjValD "code")).code .ret⟩ : Rx Int))
  let g : Graph Int :=
    { fn := fun k => match ders[k]? with
        | some e => e.prog .pure
        | none => .pure 0,
      eff := fun _ => .done, nEff := 0 }
  let script ← (← arrOf "script").mapM stmOfJson
  let A0 : App Int := { g := g, init := fun i => init.getD i 0, nA := 0, areq := fun _ => .pure 0, nodes := [] }
  -- the statements at the top level of the script run before the template is there
  let h0 := runH A0 script (hstart A0.init)
  let A : App Int :=
    { g := g, init := h0.src, nA := asyncs.length,
      areq := fun k => match asyncs[k]? with
        | some e => e.prog .pure
        | none => .pure 0,
      nodes := (List.range asyncs.length).map .aexp, variant := .model }
  let T : Nat → Rx Int := fun i => rxs[i]?.getD ⟨fun _ => false, .ret 0⟩
  let es0 := einit A T
  let (_, _, steps) ← (← arrOf "inputs").foldlM (fun (acc : ESt Int × Nat × List Json) i => do
      let (es, t, out) := acc
      match i.getObjVal? "handler", i.getObjVal? "resolve" with
      | .ok (.arr ss), _ =>
        let ss ← ss.toList.mapM stmOfJson
        let (es', h) := hstep A T es t ss
        let log := ("log", Json.arr (h.log.map int).toArray)
        let exn := ("throws", match h.exn with | some x => int x | none => .null)
        return (es', t + 1, out ++ [Json.mkObj [("shows", obs rxs.length es'), log, exn]])
      | _, .ok (.arr #[a, q, v]) =>
        let rids := pendingRuns es.st (← a.getNat?) (← q.getInt?)
        let v ← v.getInt?
        let es' := rids.foldl (fun s r => estep A T s (.resolve r v)) es
        return (es', t, out ++ [Json.mkObj [("shows", obs rxs.length es')]])
      | _, _ => throw s!"invalid input {i.compress}") (es0, 1, [])
  return Json.mkObj [("script", .arr (h0.log.map int).toArray), ("mount", obs rxs.length es0), ("steps", .arr steps.toArray)]

/-- The command: one program, or an array of them. -/
def pkg04State12Commands : List Command :=
  [{ name := "pkg-04-state-12",
     summary := "$state.eager in reactions and handlers, with batches that wait (sec-evaluateeager)",
     run := fun j => match j with
       | .arr xs => do return .arr (← xs.mapM runOne)
       | _ => runOne j }]

end SvelteAsync.Pkg04State12
