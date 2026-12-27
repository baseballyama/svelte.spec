/-
  Annex D.9 (SvelteAsync), work package 08-async-12: the command `pkg-08-async-12`. It runs `init` and `step` of
  `Pkg08Async12.lean` for a program over integers. The call `q(id, request)` of a test is the integer
  `1000000 + 1000 * id + request`, and an integer from 1000000 on is a thenable; the collection of an `{#each}` block is
  the list of the digits of a number, and `0` is falsy (sec-annex-d-core-executable).
-/
import SvelteAsync.Pkg08Async12

namespace SvelteAsync.Pkg08Async12

open Lean (Json)
open SvelteReactivity (Sig Graph)
open SvelteCore (Command)

namespace Cmd

/-- An expression of a program of the executable; `call id e` is `await q(id, e)`, `awt e` is `await e`. -/
inductive E where
  | rd (k : Rd)
  | lit (n : Int)
  | add (a b : E)
  | call (id : Nat) (e : E)
  | awt (e : E)

/-- The integer that stands for the promise of `q(id, request)`. -/
def thenable (id : Nat) (req : Int) : Int := 1000000 + 1000 * id + req

def E.prg : E → (Int → Prg Int) → Prg Int
  | .rd k, c => .read k c
  | .lit n, c => c n
  | .add a b, c => a.prg (fun x => b.prg (fun y => c (x + y)))
  | .call id e, c => e.prg (fun x => .awt (thenable id x) c)
  | .awt e, c => e.prg (fun x => .awt x c)

def E.sprg : E → (Int → SPrg Int) → SPrg Int
  | .rd k, c => .read k c
  | .lit n, c => c n
  | .add a b, c => a.sprg (fun x => b.sprg (fun y => c (x + y)))
  | .call _ e, c => e.sprg c
  | .awt e, c => e.sprg c

def E.prog : E → (Int → SvelteReactivity.Prog Int) → SvelteReactivity.Prog Int
  | .rd (.sig s), c => .read s c
  | .rd (.loc _), c => c 0
  | .lit n, c => c n
  | .add a b, c => a.prog (fun x => b.prog (fun y => c (x + y)))
  | .call _ e, c => e.prog c
  | .awt e, c => e.prog c

/-- Whether the expression has an `await` (sec-issuspendingawait). -/
def E.isAsync : E → Bool
  | .rd _ | .lit _ => false
  | .add a b => a.isAsync || b.isAsync
  | .call .. | .awt _ => true

/-- The locals that the expression reads. -/
def E.locs : E → List Nat
  | .rd (.loc n) => [n]
  | .rd _ | .lit _ => []
  | .add a b => a.locs ++ b.locs
  | .call _ e | .awt e => e.locs

/-- The expression of a template: async if it has an `await`. -/
def E.ex (e : E) : Ex Int := if e.isAsync then .asy e.locs (e.prg .pure) else .sync (e.sprg .pure)

def arrOf (j : Json) (k : String) : Except String (List Json) :=
  match j.getObjValD k with
  | .null => return []
  | v => return (← v.getArr?).toList

def exOf : Nat → Json → Except String E
  | 0, _ => .error "expression too deep"
  | n + 1, j => do
    if let .ok v := j.getObjVal? "src" then return .rd (.sig (.src (← v.getNat?)))
    if let .ok v := j.getObjVal? "der" then return .rd (.sig (.der (← v.getNat?)))
    if let .ok v := j.getObjVal? "loc" then return .rd (.loc (← v.getNat?))
    if let .ok v := j.getObjVal? "lit" then return .lit (← v.getInt?)
    if let .ok v := j.getObjVal? "q" then return .call (← v.getNat?) (← exOf n (j.getObjValD "req"))
    if let .ok v := j.getObjVal? "await" then return .awt (← exOf n v)
    match ← arrOf j "add" with
    | [a, b] => return .add (← exOf n a) (← exOf n b)
    | _ => throw s!"invalid expression {j.compress}"

def boolOf (j : Json) (k : String) : Bool := j.getObjValD k == .bool true

/-- An item of a start tag: `{pos, name, part, value}`. -/
def attOf (j : Json) : Except String (Pos × Ex Int) := do
  let name := (j.getObjValD "name").getStr?.toOption.getD ""
  let part := (j.getObjValD "part").getNat?.toOption.getD 0
  let e := (← exOf 32 (j.getObjValD "value")).ex
  match j.getObjValD "pos" with
  | .str "attr" => return (.attr name part, e)
  | .str "spread" => return (.spread, e)
  | .str "class" => return (.cls name, e)
  | .str "style" => return (.sty name part, e)
  | .str "arg" => return (.arg part, e)
  | p => throw s!"invalid position {p.compress}"

mutual

/-- A list of nodes as a template; what follows a `{@const}` is its content. -/
def tmplOf : Nat → List Json → Except String (T Int)
  | 0, _ => .error "template too deep"
  | _ + 1, [] => return .nil
  | n + 1, j :: js => do
    if let .ok e := j.getObjVal? "const" then return .konst (← exOf 32 e).ex (← tmplOf n js)
    return .seq (← nodeOf n j) (← tmplOf n js)

def nodeOf : Nat → Json → Except String (T Int)
  | 0, _ => .error "template too deep"
  | n + 1, j => do
    let ex (v : Json) : Except String (Ex Int) := return (← exOf 32 v).ex
    let sub (k : String) : Except String (T Int) := do tmplOf n (← arrOf j k)
    let ats (k : String) : Except String (List (Pos × Ex Int)) := do (← arrOf j k).mapM attOf
    if let .ok e := j.getObjVal? "text" then return .text (← ex e)
    if let .ok e := j.getObjVal? "html" then return .html (← ex e)
    if let .ok (.str k) := j.getObjVal? "el" then return .el k (← ats "attrs") (← sub "children")
    if let .ok e := j.getObjVal? "dyn" then return .dyn (← ex e) (← ats "attrs") (← sub "children")
    if let .ok e := j.getObjVal? "if" then return .ifb (← ex e) (← sub "then") (← sub "else")
    if let .ok e := j.getObjVal? "each" then return .each (← ex e) (boolOf j "keyed") (← sub "body") (← sub "else")
    if let .ok e := j.getObjVal? "key" then return .keyb (← ex e) (← sub "body")
    if let .ok e := j.getObjVal? "awb" then
      let e ← exOf 32 e
      return .awb e.locs (e.prg .pure) (← sub "pending") (← sub "then") (← sub "catch")
    if let .ok _ := j.getObjVal? "gate" then return .gate (← ats "gate") (← sub "body")
    if boolOf j "boundary" then return .bnd (boolOf j "pending") (← ats "attrs") (← sub "children")
    throw s!"invalid node {j.compress}"

end

/-- The digits of a number, the collection that it stands for. -/
def digits (v : Int) : List Int :=
  if v ≤ 0 then [] else (toString v).toList.map (fun c => Int.ofNat (c.toNat - '0'.toNat))

/-- The component with the sources and the deriveds of the input, and the template `t`. -/
def appOf (j : Json) (t : T Int) : Except String (App Int) := do
  let init ← (← arrOf j "sources").mapM (·.getInt?)
  let ds ← (← arrOf j "deriveds").mapM (exOf 32)
  return { g := { fn := fun k => match ds[k]? with | some e => e.prog .pure | none => .pure 0
                  eff := fun _ => .done, nEff := 0 }
           init := fun i => init.getD i 0, truthy := fun v => v != 0, items := digits
           imm := fun v => decide (v < 1000000), tmpl := t }

def nat (n : Nat) : Json := Lean.toJson n
def int (n : Int) : Json := Lean.toJson n

def posJson : Pos → List (String × Json)
  | .text => [("pos", "text")]
  | .html => [("pos", "html")]
  | .attr n p => [("pos", "attr"), ("name", .str n), ("part", nat p)]
  | .spread => [("pos", "spread")]
  | .cls n => [("pos", "class"), ("name", .str n)]
  | .sty n p => [("pos", "style"), ("name", .str n), ("part", nat p)]
  | .this => [("pos", "this")]
  | .ifTest => [("pos", "if")]
  | .each => [("pos", "each")]
  | .key => [("pos", "key")]
  | .await => [("pos", "await")]
  | .arg n => [("pos", "arg"), ("part", nat n)]
  | .const => [("pos", "const")]
  | .unit => [("pos", "unit")]

def pstJson : PSt Int → Json
  | .done (.ok v) => Json.mkObj [("then", int v)]
  | .done (.err e) => Json.mkObj [("catch", int e)]
  | _ => .str "pending"

def tokJson : DTok Int → Json
  | .open_ k => Json.mkObj [("open", .str k)]
  | .close => .str "close"
  | .use p _ v => Json.mkObj (posJson p ++ [("value", int v)])
  | .thrown p _ e => Json.mkObj (posJson p ++ [("thrown", int e)])
  | .hole p _ => Json.mkObj (posJson p ++ [("hole", .bool true)])
  | .promise _ s => Json.mkObj [("promise", pstJson s)]
  | .other _ s => Json.mkObj [("other", pstJson s)]
  | .snippet _ => .str "snippet"

def domJson : Option (List (DTok Int)) → Json
  | none => .null
  | some l => .arr (l.map tokJson).toArray

/-- The operands that were awaited, in order. -/
def callsOf (log : List (Ev Int)) : List ((RId Int × Nat) × Int) :=
  log.filterMap (fun e => match e with | .call r v => some (r.cid, v) | _ => none)

/-- What a test observes after an input: the DOM and the calls of `q` that were made. -/
def obs (A : App Int) (old st : St Int) : Json :=
  Json.mkObj [
    ("dom", domJson (dom A st)),
    ("calls", .arr ((callsOf (st.log.drop old.log.length)).map (fun c =>
      Json.arr #[int ((c.2 - 1000000) / 1000), int ((c.2 - 1000000) % 1000)])).toArray)]

def eventOf (st : St Int) (j : Json) : Except String (Event Int) := do
  match j.getObjVal? "update" with
  | .ok ws =>
    let l ← (← ws.getArr?).toList.mapM (fun w => do
      match w with
      | .arr #[i, v] => return ((← i.getNat?), (← v.getInt?))
      | _ => throw "invalid write")
    return .update st.clock l
  | .error _ =>
    match j.getObjValD "settle" with
    | .arr #[i, q, n, v] =>
      let i ← i.getNat?
      let q ← q.getInt?
      let v ← v.getInt?
      match ((callsOf st.log).filter (fun c => c.2 == thenable i q))[(← n.getNat?)]? with
      | some c => return .settle c.1 (if v < 0 then .err v else .ok v)
      | none => throw s!"no evaluation for {j.compress}"
    | _ => throw s!"invalid input {j.compress}"

/-- The inputs of `j`, for the component `A`. -/
def runApp (j : Json) (A : App Int) : Except String Json := do
  let s0 := init A
  let mut st := s0
  let mut out : List Json := []
  for e in ← arrOf j "inputs" do
    let st' := step A st (← eventOf st e)
    out := obs A st st' :: out
    st := st'
  return Json.mkObj [("mount", obs A st0 s0), ("steps", .arr out.reverse.toArray)]

def runOne (j : Json) : Except String Json := do
  runApp j (← appOf j (← tmplOf 64 (← arrOf j "template")))

def runMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runOne)
  | _ => runOne j

/-- The commands of the package. -/
def commands : List Command :=
  [{ name := "pkg-08-async-12",
     summary := "async expressions at every position of a template: their evaluations, the content that they decide, and the DOM (async.suspending.positions)",
     run := runMany }]

end Cmd

end SvelteAsync.Pkg08Async12
