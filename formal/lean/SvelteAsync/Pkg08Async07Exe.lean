/-
  Annex D.9 (SvelteAsync), work package 08-async-07: the command `pkg-08-async-07`. It runs `init` and `step` of
  `Pkg08Async07.lean` for a program over integers, and `srvInit`, `SReach.settle` and `srvBody` for a server render.
  A program is `{mode, sources, deriveds, template, inputs}`; the collection of an `{#each}` block is the list of the
  digits of a number, and `0` is falsy (sec-annex-d-core-executable).
-/
import SvelteAsync.Pkg08Async07

namespace SvelteAsync.Full.Pkg08Async07

open Lean (Json)
open SvelteReactivity (Sig Graph)
open SvelteCore (Command)

/-- An expression of a program of the executable. -/
inductive Ex where
  | rd (k : Rd)
  | lit (n : Int)
  | add (a b : Ex)

def Ex.prg : Ex → (Int → Prg Int) → Prg Int
  | .rd k, c => .read k c
  | .lit n, c => c n
  | .add a b, c => a.prg (fun x => b.prg (fun y => c (x + y)))

def Ex.prog : Ex → (Int → SvelteReactivity.Prog Int) → SvelteReactivity.Prog Int
  | .rd (.sig s), c => .read s c
  | .rd (.loc _), c => c 0
  | .lit n, c => c n
  | .add a b, c => a.prog (fun x => b.prog (fun y => c (x + y)))

def arrOf (j : Json) (k : String) : Except String (List Json) :=
  match j.getObjValD k with
  | .null => return []
  | v => return (← v.getArr?).toList

def exOf : Nat → Json → Except String Ex
  | 0, _ => .error "expression too deep"
  | n + 1, j => do
    if let .ok v := j.getObjVal? "src" then return .rd (.sig (.src (← v.getNat?)))
    if let .ok v := j.getObjVal? "der" then return .rd (.sig (.der (← v.getNat?)))
    if let .ok v := j.getObjVal? "loc" then return .rd (.loc (← v.getNat?))
    if let .ok v := j.getObjVal? "lit" then return .lit (← v.getInt?)
    match ← arrOf j "add" with
    | [a, b] => return .add (← exOf n a) (← exOf n b)
    | _ => throw s!"invalid expression {j.compress}"

def prgOf (j : Json) : Except String (Prg Int) := return (← exOf 32 j).prg .pure

def boolOf (j : Json) (k : String) : Bool := j.getObjValD k == .bool true

mutual

/-- A list of nodes as a template. -/
def tmplOf : Nat → List Json → Except String (T Int)
  | 0, _ => .error "template too deep"
  | _ + 1, [] => return .nil
  | n + 1, j :: js => return .seq (← nodeOf n j) (← tmplOf n js)

def nodeOf : Nat → Json → Except String (T Int)
  | 0, _ => .error "template too deep"
  | n + 1, j => do
    let q (k : String) : Except String (Option (Nat × Prg Int × Bool)) := do
      match j.getObjVal? k with
      | .ok v => return some (← (v.getObjValD "id").getNat?, ← prgOf (v.getObjValD "req"), boolOf v "sig")
      | .error _ => return none
    if let .ok e := j.getObjVal? "tag" then return .tag (← prgOf e)
    if let some (i, p, s) ← q "aexp" then return .aexp i p s
    if let some (i, p, s) ← q "awb" then return .awb i p s
    if let .ok e := j.getObjVal? "if" then
      return .ifb (← prgOf e) (← tmplOf n (← arrOf j "then")) (← tmplOf n (← arrOf j "else"))
    if let .ok e := j.getObjVal? "each" then
      return .each (← prgOf e) (boolOf j "keyed") (← tmplOf n (← arrOf j "body")) (← tmplOf n (← arrOf j "else"))
    if boolOf j "boundary" then return .bnd (boolOf j "pending") (.el (← tmplOf n (← arrOf j "children")))
    if let .ok i := j.getObjVal? "effect" then return .eff (← i.getNat?) (← prgOf (j.getObjValD "value"))
    if boolOf j "count" then return .cnt
    throw s!"invalid node {j.compress}"

end

/-- The digits of a number, the collection that it stands for. -/
def digits (v : Int) : List Int :=
  if v ≤ 0 then [] else (toString v).toList.map (fun c => Int.ofNat (c.toNat - '0'.toNat))

def appOf (j : Json) : Except String (App Int) := do
  let init ← (← arrOf j "sources").mapM (·.getInt?)
  let ds ← (← arrOf j "deriveds").mapM (exOf 32)
  return { g := { fn := fun k => match ds[k]? with | some e => e.prog .pure | none => .pure 0
                  eff := fun _ => .done, nEff := 0 }
           init := fun i => init.getD i 0, truthy := fun v => v != 0, items := digits
           tmpl := ← tmplOf 64 (← arrOf j "template") }

def nat (n : Nat) : Json := Lean.toJson n
def int (n : Int) : Json := Lean.toJson n
def obj1 (k : String) (v : Json) : Json := Json.mkObj [(k, v)]

def tokJson : DTok Int → Json
  | .openE => .str "open"
  | .closeE => .str "close"
  | .tag v => obj1 "tag" (int v)
  | .val _ v => obj1 "val" (int v)
  | .thrown _ e => obj1 "thrown" (int e)
  | .hole _ => .str "hole"
  | .aw _ .pending => obj1 "await" (.str "pending")
  | .aw _ (.thn v) => obj1 "await" (.str s!"then {v}")
  | .aw _ (.cat e) => obj1 "await" (.str s!"catch {e}")
  | .snippet _ => .str "snippet"
  | .count n => obj1 "count" (nat n)

def domJson : Option (List (DTok Int)) → Json
  | none => .null
  | some l => .arr (l.map tokJson).toArray

/-- The evaluations that have started, in order, without repetitions. -/
def starts (st : St Int) : List (Run Int) :=
  st.log.filterMap (fun e => match e with | .start r => some r | _ => none)

/-- A run as `[expression, request, n]`: the `n`-th evaluation with this request. -/
def callJson (st : St Int) (x : RId Int) : Json :=
  let l := starts st
  match l.findIdx? (fun r => r.rid == x) with
  | none => .null
  | some k =>
    match l[k]? with
    | none => .null
    | some r => .arr #[nat r.inst.id, int r.req, nat ((l.take k).filter (fun s => s.inst.id == r.inst.id && s.req == r.req)).length]

/-- What a test observes after an input: the DOM, the evaluations that started, the signals that were aborted, and the
  runs of the effects. -/
def obs (A : App Int) (old st : St Int) : Json :=
  let new := st.log.drop old.log.length
  Json.mkObj [
    ("dom", domJson (dom A st)),
    ("calls", .arr (new.filterMap (fun e => match e with
      | .start r => some (Json.arr #[nat r.inst.id, int r.req]) | _ => none)).toArray),
    ("aborted", .arr ((st.aborted.eraseDups.filter (fun x => !decide (x ∈ old.aborted))).map (callJson st)).toArray),
    ("effects", .arr (new.filterMap (fun e => match e with
      | .eff i v => some (Json.str s!"{i}:{v}") | _ => none)).toArray)]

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
      match ((starts st).filter (fun r => r.inst.id == i && r.req == q))[(← n.getNat?)]? with
      | some r => return .settle r.rid (if v < 0 then .err v else .ok v)
      | none => throw s!"no evaluation for {j.compress}"
    | _ => throw s!"invalid input {j.compress}"

def runClient (j : Json) : Except String Json := do
  let A ← appOf j
  let s0 := init A
  let mut st := s0
  let mut out : List Json := []
  for e in ← arrOf j "inputs" do
    let st' := step A st (← eventOf st e)
    out := obs A st st' :: out
    st := st'
  return Json.mkObj [("mount", obs A { s0 with log := [] } s0), ("steps", .arr out.reverse.toArray), ("unmount", obs A st (unmount st))]

/-- A server render in which every promise fulfills with 1000 more than its request, except those of the expressions
  `stuck`. -/
def runServer (j : Json) : Except String Json := do
  let A ← appOf j
  let stuck ← (← arrOf j "stuck").mapM (·.getNat?)
  let rs := srvInit A
  let end_ := rs.foldl (fun s r => if stuck.contains r.inst.id then s else s.map (setOut r.rid (.ok (1000 + r.req)))) rs
  return Json.mkObj [("calls", .arr (rs.map (fun r => Json.arr #[nat r.inst.id, int r.req])).toArray), ("dom", domJson (srvBody A end_))]

def runOne (j : Json) : Except String Json :=
  match j.getObjValD "mode" with
  | .str "client" => runClient j
  | .str "server" => runServer j
  | m => .error s!"invalid mode {m.compress}"

def runMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runOne)
  | _ => runOne j

/-- The commands of the package. -/
def pkg08Async07Commands : List Command :=
  [{ name := "pkg-08-async-07",
     summary := "blocks that create and destroy async content: which async expressions exist, their runs, signals and boundaries, on the client and on the server (sec-async-expressions, sec-async-pending)",
     run := runMany }]

end SvelteAsync.Full.Pkg08Async07
