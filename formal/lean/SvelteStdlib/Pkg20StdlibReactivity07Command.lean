/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-07: the commands `media-query`, which runs `runP` of
  Pkg20StdlibReactivity07.lean on a program given as JSON, and `media-query-normalize`, which runs `normalize`.

  Functions are lists of instructions (`Instr`), translated to `UCode`. A function returns the text of what it
  observed. The generator tools/lean-packages/20-stdlib-reactivity-07.js runs the same lists against an implementation.
-/
import SvelteStdlib.Pkg20StdlibReactivity06Command
import SvelteStdlib.Pkg20StdlibReactivity07

namespace SvelteStdlib
namespace Pkg20StdlibReactivity07

open Lean (Json)
open Pkg20StdlibReactivity06 (Val Err Res Variant Ev St Core Stmt step flush init showRes showErr)

/-- An instruction of a function: a read of a state variable, a derived or a variable that is not reactive; a write of a state
    variable or of such a variable; `when x n b` performs `b` if the variable `x` is `n`; `untrack(b)`; `new MediaQuery`; a read of
    `current`; and, for the browser, a new value of a property of `window` or of `matches` of a list, and the dispatch of an
    event. -/
inductive Instr where
  | state (x : Nat)
  | derived (d : Nat)
  | ext (x : Nat)
  | set (x n : Nat)
  | assign (x n : Nat)
  | when (x n : Nat) (b : List Instr)
  | untrack (b : List Instr)
  | construct (query : List Nat) (fallback : Val)
  | current (r : Ref)
  | prop (e : Export) (v : Val)
  | «matches» (l : Nat) (b : Bool)
  | fire (t : Target)

mutual
/-- The code of an instruction, with the text so far and what follows. -/
def Instr.code (acc : String) (k : String → UCode) : Instr → UCode
  | .state x => .state x fun v => k (acc ++ v.show ++ ";")
  | .derived d => .derived d fun r => k (acc ++ showRes r ++ ";")
  | .ext x => .ext x fun v => k (acc ++ v.show ++ ";")
  | .set x n => .write x (.num n) fun r => k (acc ++ showErr r)
  | .assign x n => .assign x (.num n) (k acc)
  | .when x n b => .ext x fun v => if v = .num n then codeOf acc k b else k acc
  | .untrack b => .untrack (codeOf acc (fun s => .ret (.str s)) b) fun r => match r with
      | .ok (.str s) => k s
      | .ok _ => k acc
      | .error e => k (acc ++ e.show)
  | .construct q fb => .construct q fb fun _ => k acc
  | .current r => .current r fun r => k (acc ++ showRes r ++ ";")
  | .prop e v => .setProp e v (k acc)
  | .matches l b => .setMatches l b (k acc)
  | .fire t => .fire t (k acc)
/-- The code of a list of instructions. -/
def codeOf (acc : String) (k : String → UCode) : List Instr → UCode
  | [] => k acc
  | i :: l => i.code acc (fun s => codeOf s k l)
end

/-- A function that returns what it observed. -/
def body (b : List Instr) : UCode := codeOf "" (fun s => .ret (.str s)) b

def exportNames : List (String × Export) :=
  [("scrollX", .scrollX), ("scrollY", .scrollY), ("innerWidth", .innerWidth), ("innerHeight", .innerHeight), ("outerWidth", .outerWidth),
   ("outerHeight", .outerHeight), ("screenLeft", .screenLeft), ("screenTop", .screenTop), ("online", .online), ("devicePixelRatio", .devicePixelRatio)]

def targetNames : List (String × Target) :=
  [("scroll", .window .scroll), ("resize", .window .resize), ("online", .window .online), ("offline", .window .offline), ("frame", .frame)]

def lookupName {α : Type} (l : List (String × α)) (s : String) : Except String α :=
  match l.lookup s with
  | some a => pure a
  | none => throw s!"unknown name {s}"

def parseVal : Json → Except String Val
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | j => .num <$> j.getNat?

def parseUnits (j : Json) : Except String (List Nat) :=
  match j with
  | .str s => pure (units s)
  | j => do (← j.getArr?).toList.mapM Json.getNat?

partial def parseInstr (j : Json) : Except String Instr := do
  let op ← (← j.getArrVal? 0).getStr?
  let nat : Nat → Except String Nat := fun i => do (← j.getArrVal? i).getNat?
  let str : Nat → Except String String := fun i => do (← j.getArrVal? i).getStr?
  let list : Nat → Except String (List Instr) := fun i => do (← (← j.getArrVal? i).getArr?).toList.mapM parseInstr
  match op with
  | "state" => return .state (← nat 1)
  | "derived" => return .derived (← nat 1)
  | "ext" => return .ext (← nat 1)
  | "set" => return .set (← nat 1) (← nat 2)
  | "assign" => return .assign (← nat 1) (← nat 2)
  | "when" => return .when (← nat 1) (← nat 2) (← list 3)
  | "untrack" => return .untrack (← list 1)
  | "new" => return .construct (← parseUnits (← j.getArrVal? 1)) (← match j.getArrVal? 2 with | .ok v => parseVal v | .error _ => pure .undef)
  | "current" => match (← j.getArrVal? 1).getNat? with
    | .ok i => return .current (.mq i)
    | .error _ => return .current (.win (← lookupName exportNames (← str 1)))
  | "prop" => return .prop (← lookupName exportNames (← str 1)) (← parseVal (← j.getArrVal? 2))
  | "matches" => return .matches (← nat 1) (← (← j.getArrVal? 2).getBool?)
  | "change" => return .fire (.list (← nat 1))
  | "fire" => return .fire (← lookupName targetNames (← str 1))
  | o => throw s!"unknown instruction {o}"

def parseBody (j : Json) : Except String (List Instr) := do (← j.getArr?).toList.mapM parseInstr

def text (q : List Nat) : String := String.ofList (q.map Char.ofNat)

def Target.show : Target → String
  | .list l => s!"change of list {l}"
  | t => match targetNames.find? (·.2 = t) with
    | some (s, _) => s
    | none => ""

/-- What a program shows of an event: the ends of the runs of effects, of the evaluations of deriveds and of the code outside, the
    calls of `matchMedia`, and the listeners and animation frame requests that are added and removed. -/
def showEv : Ev → List String
  | .ended (.eff e) r => [s!"e{e} {showRes r}"]
  | .ended (.der d) r => [s!"d{d} {showRes r}"]
  | .acted r => [s!"act {showRes r}"]
  | .overflow => ["overflow"]
  | .hosted _ (.matchMedia m) => [s!"matchMedia {text m}"]
  | .hosted _ (.listen t _) => [s!"add {t.show}"]
  | .hosted pre (.remove ids) => (pre.host.regs.filter (ids.contains ·.id)).map fun r => s!"remove {r.target.show}"
  | _ => []

def parseStmt (o : Json) : Except String UStmt := do
  match ← (← o.getArrVal? 0).getStr? with
  | "act" => return .act (body (← parseBody (← o.getArrVal? 1)))
  | "effect" => return .effect (body (← parseBody (← o.getArrVal? 1)))
  | "destroy" => return .destroy (← (← o.getArrVal? 1).getNat?)
  | s => throw s!"unknown statement {s}"

/-- The subcommand `media-query` (sec-annex-d-stdlib-executable): the events of the evaluation of the module `svelte/reactivity/window`, and
    then of each statement and the flush after it, and whether each flush ended. -/
def mediaCmd (j : Json) : Except String Json := do
  let variant ← match ← j.getObjValAs? String "variant" with
    | "client" => pure Variant.client
    | "server" => pure Variant.server
    | v => throw s!"unknown variant {v}"
  let ds ← (← j.getObjValAs? (List Json) "deriveds").mapM parseBody
  let props ← (← j.getObjValAs? (List Json) "props").mapM parseVal
  let matching ← (← j.getObjValAs? (List Json) "matching").mapM parseUnits
  let p ← (← j.getObjValAs? (List Json) "program").mapM parseStmt
  let P : Prog := {
    variant, nd := ds.length, depth := 12, limit := 40, matching,
    der := fun d => (true, body (ds.getD d [])),
    props := fun i => props.getD i .undef }
  -- the statements of `P.stmts p`, each with a flush after it: the result is the state `runP P` of that program
  let r := (P.stmts p).foldl (init := ((init, []) : St × List Json)) fun (w, out) o =>
    let w1 := step P.env w o
    let w2 := step P.env w1 .flush
    let ends := match variant with
      | .client => (flush P.env P.limit w1).1
      | .server => true
    (w2, out ++ [Json.mkObj [("events", .arr ((w2.tr.drop w.tr.length).flatMap fun e => (showEv e).map Json.str).toArray), ("ends", .bool ends)]])
  return .arr r.2.toArray

/-- The subcommand `media-query-normalize`: `normalize` of each query, given as code units. -/
def normalizeCmd (j : Json) : Except String Json := do
  let qs ← (← j.getArr?).toList.mapM parseUnits
  return .arr (qs.map fun q => Json.arr ((normalize q).map fun (n : Nat) => Lean.toJson n).toArray).toArray

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "media-query",
     summary := "run a program over MediaQuery and svelte/reactivity/window: effects, deriveds, outside code, browser events, with a flush after each statement",
     run := mediaCmd },
   { name := "media-query-normalize",
     summary := "the string that MediaQuery passes to matchMedia, for each query (arrays of UTF-16 code units)",
     run := normalizeCmd }]

end Pkg20StdlibReactivity07
end SvelteStdlib
