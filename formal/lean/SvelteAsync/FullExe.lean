/-
  Annex D.9 (SvelteAsync), the extended model: the command `async-full` of `svelte-model`
  (sec-annex-d-async-full-executable).

  Values are integers, and the expressions of deriveds, async deriveds, async expressions and tags
  are terms of a small language that the test generator also prints as JavaScript. The theorems
  never use this instance.
-/
import SvelteAsync.FullSSR
import Lean.Data.Json

namespace SvelteAsync.Full

open SvelteCore
open SvelteReactivity (Sig Graph)
open SvelteAsync (Rid)
open Lean (Json)

/-- The expressions of the executable: a source, a synchronous derived, the value of an async
  derived (`asy`), an integer, a sum and a conditional (`c ? a : b`, `0` is false).
  (sec-annex-d-async-full-executable) -/
inductive FExpr where
  | src (i : Nat)
  | der (k : Nat)
  | asy (k : Nat)
  | lit (n : Int)
  | add (a b : FExpr)
  | ite (c a b : FExpr)

/-- The program of an expression, reading in JavaScript evaluation order and only the branch taken
  (sec-annex-d-async-full-executable). -/
def FExpr.prog : FExpr → (Int → KProg Int) → KProg Int
  | .src i, k => .read (.sig (.src i)) k
  | .der d, k => .read (.sig (.der d)) k
  | .asy a, k => .read (.asy a) k
  | .lit n, k => k n
  | .add a b, k => a.prog (fun x => b.prog (fun y => k (x + y)))
  | .ite c a b, k => c.prog (fun x => if x ≠ 0 then a.prog k else b.prog k)

/-- The synchronous program of a derived (it reads no async signal; `asy` reads `0`).
  (sec-annex-d-async-full-executable) -/
def FExpr.sprog : FExpr → (Int → SvelteReactivity.Prog Int) → SvelteReactivity.Prog Int
  | .src i, k => .read (.src i) k
  | .der d, k => .read (.der d) k
  | .asy _, k => k 0
  | .lit n, k => k n
  | .add a b, k => a.sprog (fun x => b.sprog (fun y => k (x + y)))
  | .ite c a b, k => c.sprog (fun x => if x ≠ 0 then a.sprog k else b.sprog k)

/-- An expression from its JSON form, at most `n` levels deep (sec-annex-d-async-full-executable). -/
def FExpr.ofJson : Nat → Json → Except String FExpr
  | 0, _ => .error "expression too deep"
  | n + 1, j =>
    match j.getObjVal? "src", j.getObjVal? "der", j.getObjVal? "asy", j.getObjVal? "lit",
        j.getObjVal? "add", j.getObjVal? "ite" with
    | .ok v, _, _, _, _, _ => do return .src (← v.getNat?)
    | _, .ok v, _, _, _, _ => do return .der (← v.getNat?)
    | _, _, .ok v, _, _, _ => do return .asy (← v.getNat?)
    | _, _, _, .ok v, _, _ => do return .lit (← v.getInt?)
    | _, _, _, _, .ok (.arr #[a, b]), _ => do return .add (← FExpr.ofJson n a) (← FExpr.ofJson n b)
    | _, _, _, _, _, .ok (.arr #[c, a, b]) =>
      do return .ite (← FExpr.ofJson n c) (← FExpr.ofJson n a) (← FExpr.ofJson n b)
    | _, _, _, _, _, _ => .error s!"invalid expression {j.compress}"

/-- The template from its JSON tree: `{"tag": e}`, `{"await": j}`, `{"el": name, "children": [...]}`,
  `{"boundary": B, "children": [...]}`. (sec-annex-d-async-full-executable) -/
def tmplOfJson : Nat → Json → Except String (List (Tok Int))
  | 0, _ => .error "template too deep"
  | n + 1, j =>
    match j with
    | .arr xs => do
      let parts ← xs.toList.mapM (tmplOfJson n)
      return parts.flatten
    | _ =>
      match j.getObjVal? "tag", j.getObjVal? "await", j.getObjVal? "el", j.getObjVal? "boundary" with
      | .ok e, _, _, _ => do return [.tag ((← FExpr.ofJson 64 e).prog .pure)]
      | _, .ok a, _, _ => do return [.aexp (← a.getNat?)]
      | _, _, .ok (.str name), _ => do
        let cs ← tmplOfJson n (j.getObjValD "children")
        return [.openE name] ++ cs ++ [.closeE]
      | _, _, _, .ok b => do
        let cs ← tmplOfJson n (j.getObjValD "children")
        return [.openB (← b.getNat?)] ++ cs ++ [.closeB]
      | _, _, _, _ => .error s!"invalid template node {j.compress}"

/-- The nearest unit (the root, or a boundary with a `pending` snippet) of boundary `B`, following
  `parent` at most `n` times. (async.pending.nearest, sec-annex-d-async-full-executable) -/
def unitOf (parent : Nat → Nat) (snip : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, B => if B == 0 || snip B then B else unitOf parent snip n (parent B)

/-- The JSON form of DOM tokens: `"v:5"` (a value), `"v:"` (no value), `"<p"`, `">"`, `"pend:1"`.
  (sec-annex-d-async-full-executable) -/
def domJson (l : List (DTok Int)) : Json :=
  .arr (l.map (fun t => match t with
    | .val (some v) => Json.str s!"v:{v}"
    | .val none => Json.str "v:"
    | .openE n => Json.str s!"<{n}"
    | .closeE => Json.str ">"
    | .pend b => Json.str s!"pend:{b}")).toArray

/-- A list of writes `[[source, value], ...]`. (sec-annex-d-async-full-executable) -/
def fwritesOfJson (j : Json) : Except String (List (Nat × Int)) := do
  let xs ← j.getArr?
  xs.toList.mapM (fun p => do
    match p with
    | .arr #[i, v] => return (← i.getNat?, ← v.getInt?)
    | _ => throw s!"invalid write {p.compress}")

/-- An input: an update (a batch created at its position plus one), the settlement of every
  started pending run of `j` with request `req`, or the `k`-th started pending run (modulo their
  number) with every other one with the same expression and request.
  (sec-annex-d-async-full-executable) -/
inductive FInput where
  | update (t : Nat) (ws : List (Nat × Int))
  | resolveAll (j : Nat) (req v : Int)
  | pick (k : Nat)

/-- The `n`-th input from its JSON form (sec-annex-d-async-full-executable). -/
def finputOfJson (n : Nat) (j : Json) : Except String FInput :=
  match j.getObjVal? "pick", j.getObjVal? "update", j.getObjVal? "resolve" with
  | .ok k, _, _ => do return .pick (← k.getNat?)
  | _, .ok w, _ => do return .update (n + 1) (← fwritesOfJson w)
  | _, _, .ok (.arr #[a, r, v]) => do return .resolveAll (← a.getNat?) (← r.getInt?) (← v.getInt?)
  | _, _, _ => .error s!"invalid input {j.compress}"

/-- The started pending runs of the state, batches first, then held runs.
  (sec-annex-d-async-full-executable) -/
def livePending (st : St Int) : List (Run Int) :=
  ((st.bs.map (·.runs)).flatten ++ st.held).filter (fun r => !r.blk && r.out.isNone)

/-- The outcome of every operation in the executable and the tests: `1000 * (j + 1) + request`
  (sec-annex-d-async-full-executable). -/
def answerF (j : Nat) (req : Int) : Int := 1000 * (j + 1 : Nat) + req

/-- Settle every started pending run of `j` with request `req` with `v` (sec-settlerun,
  sec-annex-d-async-full-executable). -/
def settleKey (A : App Int) (st : St Int) (j : Nat) (req v : Int) : St Int :=
  let rids := ((livePending st).filter (fun r => r.rid.expr == j && r.req == req)).map (·.rid)
  rids.foldl (fun s r => step A s (.resolve r v)) st

/-- Apply an input, and report the run settled by a `pick` (sec-annex-d-async-full-executable). -/
def applyF (A : App Int) (st : St Int) : FInput → St Int × Option (Nat × Int × Int)
  | .update t ws => (step A st (.update t ws), none)
  | .resolveAll j req v => (settleKey A st j req v, none)
  | .pick k =>
    let ps := livePending st
    match ps[k % (max ps.length 1)]? with
    | some r => (settleKey A st r.rid.expr r.req (answerF r.rid.expr r.req), some (r.rid.expr, r.req, answerF r.rid.expr r.req))
    | none => (st, none)

/-- A natural number as JSON (sec-annex-d-async-full-executable). -/
def nat (n : Nat) : Json := Json.num (Lean.JsonNumber.fromNat n)
/-- An integer as JSON (sec-annex-d-async-full-executable). -/
def int (n : Int) : Json := Json.num (Lean.JsonNumber.fromInt n)

/-- The observation of a state: the DOM, the started pending runs, `$effect.pending()` per
  boundary, the units that show their content, and the numbers of abort and commit events
  (sec-annex-d-async-full-executable). -/
def fobsJson (A : App Int) (st : St Int) : Json :=
  let d : Json := match dom A st with
    | none => .null
    | some l => domJson l
  Json.mkObj [("dom", d),
    ("pending", .arr ((livePending st).map (fun r => Json.arr #[nat r.rid.expr, int r.req])).toArray),
    ("counts", .arr ((List.range A.nB).map (fun B => nat (pendingIn A st B))).toArray),
    ("rev", .arr (st.rev.map nat).toArray),
    ("aborts", nat (st.log.filter (fun e => match e with | .abort _ => true | _ => false)).length),
    ("commits", nat (st.log.filter (fun e => match e with | .commit _ => true | _ => false)).length)]

/-- `svelte-model async-full` (sec-annex-d-async-full-executable): reads `sources`, `deriveds`,
  `asyncs` (`{"expr": e, "sig": bool, "gate": [k, ...], "boundary": B}`), `boundaries`
  (`{"parent": P, "pending": bool}`, boundary 0 being the root), `template` and `inputs`, and writes
  the observation after mounting and after each input, the output of server rendering (`server`)
  and the DOM after hydration once everything has settled (`hydrated`), with `answer` as the
  outcome of every operation. -/
def runFull (j : Json) : Except String Json := do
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
  let inputsJ := (← arrOf "inputs").toArray
  let inputs ← (List.range inputsJ.size).mapM (fun n => finputOfJson n inputsJ[n]!)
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
  let st0 := SvelteAsync.Full.init A
  let (_, obs) := inputs.foldl (fun (acc : St Int × List Json) i =>
      let (s, picked) := applyF A acc.1 i
      let o := match fobsJson A s, picked with
        | .obj kvs, some (j, req, v) => Json.obj (kvs.insert "resolved" (Json.arr #[nat j, int req, int v]))
        | o, _ => o
      (s, acc.2 ++ [o])) (st0, [])
  let hyd := renderT A.snip (KS A answerF) (fun j => if j < A.nA then some (sval A answerF j) else none)
    (fun B => decide (B < A.nB)) A.tmpl 0
  return Json.mkObj [("mount", fobsJson A st0), ("steps", .arr obs.toArray),
    ("server", domJson (ssrAwait A answerF)), ("hydrated", domJson hyd)]

/-- `runFull` on an object or on each object of an array (sec-annex-d-async-full-executable). -/
def runFullMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runFull)
  | _ => runFull j

/-- The commands of the extended model (sec-annex-d-core-executable). -/
def fullCommands : List Command :=
  [{ name := "async-full",
     summary := "async deriveds, script steps, boundaries, abort signals, server rendering and hydration on integer programs (sec-annex-d-async-full-executable)",
     run := runFullMany }]

end SvelteAsync.Full
