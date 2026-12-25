/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-04: the command `reactive-context`, which runs
  `Sys.step` of Pkg20StdlibReactivity04.lean on the statements of a program.

    { "async": boolean, "bump": boolean, "rule": "written" | "fixed", "program": [STMT],
      "dates": { "get": [[string, [VAL], TIME, VAL]], "set": [[string, [VAL], TIME, TIME, VAL]] },
      "urls": { "recs": [{ "get": [string x 8], "host", "origin", "href", "params": PAIRS }],
                "set": [[number, string, string, number]] } }
    STMT  { "act": [INS] } | { "effect": [[INS], ...], "kind": KIND, "runes": boolean }: the code of the first
          run, of the second run, ...; the last one also stands for the later runs
    INS   { "new": INIT, "as"?: name } | { "call": [ON, METHOD, ARG...], "as"?: name }
          | { "computed": [ON, VAL], "body": [INS], "value": VAL, "throws"?: true }
          | { "untrack": [INS] } | { "run": KIND, "body": [INS] }
    ON    the number of an instance, or a name bound by "as"
    KIND  "derived" | "block" | "async" | "eager" | "render" | "pre" | "user"
    INIT  { "map": [[VAL, VAL]] } | { "set": [VAL] } | { "date": TIME } | { "url": number of a record } | { "params": PAIRS }
    TIME  integer | null (NaN)

  Every call is in a `try` statement. The output has, for each statement, what happened (`Ev`): the runs that
  began, the calls of callbacks, the results of the calls; `ended` tells whether the flush ended.
-/
import SvelteStdlib.Pkg20StdlibReactivity04
import SvelteStdlib.Pkg20StdlibReactivity03Command
import SvelteStdlib.R20Command
import SvelteCore.Command

namespace SvelteStdlib
namespace Pkg20StdlibReactivity04
namespace Cmd

open Lean (Json)
open FullURL (Comp Setter POp PList)
open Pkg20StdlibReactivity03 (SetOp)
open Pkg20StdlibReactivity03.Cmd (valOf valJson listOf pairOf setOpOf)

def timeOf : Json → Except String T
  | .null => pure none
  | j => some <$> j.getInt?

def strOf (j : Json) : Except String String := j.getStr?
def pairsOf : Json → Except String PList := listOf (pairOf strOf strOf)

/-! ### The host, from tables -/

/-- A URL record, given by the built-in `URL` of the host; a URL of the model is the number of a record. -/
structure Rec where
  get : List String
  host : String
  origin : String
  href : String
  params : PList
deriving Inhabited

def recOf (j : Json) : Except String Rec := do
  return { get := ← j.getObjValAs? (List String) "get", host := ← j.getObjValAs? String "host"
           origin := ← j.getObjValAs? String "origin", href := ← j.getObjValAs? String "href"
           params := ← pairsOf (← j.getObjVal? "params") }

def setterName : Setter → String
  | .host => "host"
  | .href => "href"
  | .comp c => ["protocol", "username", "password", "hostname", "port", "pathname", "hash", "search"][Comp.all.idxOf c]?.getD ""

/-- What the output shows if a table lacks an entry; the generator rejects such an output. -/
def missing : String := "MISSING"

def urlOracle (recs : Array Rec) (sets : List (Nat × String × String × Nat)) : FullURL.Oracle Nat where
  get u c := ((recs[u]?).bind (·.get[Comp.all.idxOf c]?)).getD missing
  set u s v := ((sets.find? fun x => x.1 = u ∧ x.2.1 = setterName s ∧ x.2.2.1 = v).map (·.2.2.2)).getD recs.size
  host u := ((recs[u]?).map Rec.host).getD missing
  origin u := ((recs[u]?).map Rec.origin).getD missing
  href u := ((recs[u]?).map Rec.href).getD missing
  parseQ q := ((recs.find? fun r => r.get[7]? = some q).map Rec.params).getD [(missing, "")]
  ser := R20Cmd.ser
  sortL L := L.mergeSort fun a b => decide (a.1 ≤ b.1)

def envOf (j : Json) : Except String (Env Nat) := do
  let d ← j.getObjVal? "dates"
  let gets ← listOf (fun e => do
    return (← strOf (← e.getArrVal? 0), ← listOf valOf (← e.getArrVal? 1), ← timeOf (← e.getArrVal? 2), ← valOf (← e.getArrVal? 3))) (← d.getObjVal? "get")
  let sets ← listOf (fun e => do
    return (← strOf (← e.getArrVal? 0), ← listOf valOf (← e.getArrVal? 1), ← timeOf (← e.getArrVal? 2), ← timeOf (← e.getArrVal? 3), ← valOf (← e.getArrVal? 4))) (← d.getObjVal? "set")
  let u ← j.getObjVal? "urls"
  let recs ← listOf recOf (← u.getObjVal? "recs")
  let usets ← listOf (fun e => do
    return (← (← e.getArrVal? 0).getNat?, ← strOf (← e.getArrVal? 1), ← strOf (← e.getArrVal? 2), ← (← e.getArrVal? 3).getNat?)) (← u.getObjVal? "set")
  return { url := urlOracle recs.toArray usets
           dres := fun m as t => ((gets.find? fun x => x.1 = m ∧ x.2.1 = as ∧ x.2.2.1 = t).map (·.2.2.2)).getD (.str missing)
           dset := fun m as t => ((sets.find? fun x => x.1 = m ∧ x.2.1 = as ∧ x.2.2.1 = t).map (·.2.2.2)).getD (none, .str missing)
           async := ← j.getObjValAs? Bool "async"
           bump := ← j.getObjValAs? Bool "bump"
           rule := if (← j.getObjValAs? String "rule") = "written" then .written else .fixed }

/-! ### Programs -/

def kindOf (j : Json) : Except String Kind := do
  match ← strOf j with
  | "derived" => pure .derived | "block" => pure .block | "async" => pure .async | "eager" => pure .eager
  | "render" => pure .render | "pre" => pure .pre | "user" => pure .user
  | s => throw s!"bad kind {s}"

def initOf (j : Json) : Except String (Init Nat) := do
  if let .ok l := j.getObjVal? "map" then return .map (← listOf (pairOf valOf valOf) l)
  if let .ok l := j.getObjVal? "set" then return .set (← listOf valOf l)
  if let .ok t := j.getObjVal? "date" then return .date (← timeOf t)
  if let .ok u := j.getObjVal? "url" then return .url (← u.getNat?)
  return .params (← pairsOf (← j.getObjVal? "params"))

def setterOf (s : String) : Option Setter :=
  (Setter.host :: .href :: Comp.all.map .comp).find? fun x => setterName x = s

/-- A method by its name: `get name` for a getter, `set name` for a setter; `date name` for a method of a date. -/
def callOf (m : String) (args : List Json) : Except String Call := do
  let bad : Except String Call := throw s!"bad call {m}"
  let arg : Json → Except String Arg := fun j => match j.getObjVal? "native" with
    | .ok l => Arg.native <$> listOf valOf l
    | .error _ => Arg.obj <$> j.getObjValAs? Nat "ref"
  match m, args with
  | "get", [k] => return .read (.get (← valOf k))
  | "has", [k] => return .read (.has (← valOf k))
  | "keys", [] => return .read .keys
  | "values", [] => return .read .values
  | "size", [] => return .read .size
  | "set", [k, v] => return .set (← valOf k) (← valOf v)
  | "add", [k] => return .add (← valOf k)
  | "delete", [k] => return .delete (← valOf k)
  | "clear", [] => return .clear
  | "getOrInsert", [k, v] => return .getOrInsert (← valOf k) (← valOf v)
  | "p.append", [n, v] => return .parWrite (.append (← strOf n) (← strOf v))
  | "p.delete", [n] => return .parWrite (.delete (← strOf n) none)
  | "p.delete", [n, v] => return .parWrite (.delete (← strOf n) (some (← strOf v)))
  | "p.set", [n, v] => return .parWrite (.set (← strOf n) (← strOf v))
  | "p.sort", [] => return .parWrite .sort
  | "p.get", [n] => return .parRead (.get (← strOf n))
  | "p.getAll", [n] => return .parRead (.getAll (← strOf n))
  | "p.has", [n] => return .parRead (.has (← strOf n) none)
  | "p.has", [n, v] => return .parRead (.has (← strOf n) (some (← strOf v)))
  | "p.keys", [] => return .parRead .keys
  | "p.values", [] => return .parRead .values
  | "p.entries", [] => return .parRead .entries
  | "p.toString", [] => return .parRead .toString
  | "p.size", [] => return .parRead .size
  | m, args =>
    match m.splitOn " " with
    | ["date", n] => do
      let args ← args.mapM valOf
      return if n.startsWith "set" then .dateSet n args else .dateGet n args
    | ["set", n] => match setterOf n, args with
      | some s, [v] => return .urlSet s (← strOf v)
      | _, _ => bad
    | ["get", "host"] => return .urlGet .host
    | ["get", "origin"] => return .urlGet .origin
    | ["get", "href"] => return .urlGet .href
    | ["get", "searchParams"] => return .urlGet .searchParams
    | ["get", n] => match setterOf n with
      | some (.comp c) => return .urlGet (.comp c)
      | _ => bad
    | _ => match setOpOf m, args with
      | some op, [a] => return .setMethod op (← arg a)
      | _, _ => bad

instance : Nonempty (Code Nat) := ⟨.ret .undef⟩

abbrev Names := List (String × Nat)

/-- The code of a list of instructions, and then of `k`; `ρ` gives the instances that the names denote. An
    unknown name or a malformed instruction gives `throw`, which the output shows. -/
partial def codeOf (l : List Json) (ρ : Names) (k : Names → Code Nat) : Code Nat :=
  match l with
  | [] => k ρ
  | j :: l =>
    let bad (e : String) : Code Nat := .throw (.thrown (.str e))
    let bind (r : Except Err Out) : Names := match j.getObjValAs? String "as", r with
      | .ok n, .ok (.val (.ref i)) => (n, i) :: ρ
      | _, _ => ρ
    let on (j : Json) : Except String Nat := match j with
      | .str n => match ρ.lookup n with
        | some i => pure i
        | none => throw s!"unknown name {n}"
      | j => j.getNat?
    let seq (b : Json) (k : Names → Code Nat) : Code Nat := match b.getArr? with
      | .ok a => codeOf a.toList ρ k
      | .error e => bad e
    let done : Names → Code Nat := fun _ => .ret .undef
    let r : Except String (Code Nat) := do
      if let .ok i := j.getObjVal? "new" then return .new (← initOf i) fun r => codeOf l (bind r) k
      if let .ok c := j.getObjVal? "call" then
        match (← c.getArr?).toList with
        | o :: m :: args => return .call (← on o) (← callOf (← strOf m) args) fun r => codeOf l (bind r) k
        | _ => throw "bad call"
      if let .ok c := j.getObjVal? "computed" then
        let v ← valOf (← j.getObjVal? "value")
        let body ← j.getObjVal? "body"
        let fin : Code Nat := if (j.getObjVal? "throws").isOk then .throw (.thrown v) else .ret v
        return .computed (← on (← c.getArrVal? 0)) (← valOf (← c.getArrVal? 1)) (fun _ => seq body fun _ => fin) fun _ => codeOf l ρ k
      if let .ok b := j.getObjVal? "untrack" then return .untrack (seq b done) fun _ => codeOf l ρ k
      return .run (← kindOf (← j.getObjVal? "run")) true (seq (← j.getObjVal? "body") done) fun _ => codeOf l ρ k
    match r with
    | .ok c => c
    | .error e => bad e

def stmtOf (j : Json) : Except String (Stmt Nat) := do
  let done : Names → Code Nat := fun _ => .ret .undef
  if let .ok b := j.getObjVal? "act" then return .act (codeOf (← b.getArr?).toList [] done)
  let bodies ← listOf (fun b => Array.toList <$> b.getArr?) (← j.getObjVal? "effect")
  return .effect (← kindOf (← j.getObjVal? "kind")) (← j.getObjValAs? Bool "runes")
    fun n => codeOf ((bodies[n]?).getD (bodies.getLast?.getD [])) [] done

def kindJson : Kind → Json
  | .derived => "derived" | .block => "block" | .async => "async" | .eager => "eager" | .render => "render"
  | .pre => "pre" | .user => "user"

def outJson : Out → Json
  | .val v => Json.mkObj [("val", valJson v)]
  | .list l => Json.mkObj [("list", .arr (l.map valJson).toArray)]
  | .pairs l => Json.mkObj [("pairs", .arr (l.map fun p => Json.arr #[valJson p.1, valJson p.2]).toArray)]

def resJson : Except Err Out → Json
  | .ok o => outJson o
  | .error .typeError => Json.mkObj [("throws", "TypeError")]
  | .error .unsafeMutation => Json.mkObj [("throws", "state_unsafe_mutation")]
  | .error (.thrown v) => Json.mkObj [("throws", valJson v)]

def evJson {U : Type} : Ev U → Option Json
  | .began _ κ => some (Json.mkObj [("began", kindJson κ)])
  | .call _ _ _ r _ => some (resJson r)
  | .computed _ _ _ r _ => some (resJson r)
  | .called _ k => some (Json.mkObj [("called", valJson k)])
  | .ended _ => none

def runAll (E : Env Nat) : Sys Nat → List (Stmt Nat) → List Json
  | _, [] => []
  | σ, x :: xs =>
    let r := σ.step E x
    let evs := (r.2.s.tr.drop σ.s.tr.length).filterMap evJson
    Json.mkObj [("ended", .bool r.1), ("events", .arr evs.toArray)] :: runAll E r.2 xs

/-- The subcommand `reactive-context` (sec-annex-d-stdlib-executable). -/
def contextCmd (j : Json) : Except String Json := do
  let E ← envOf j
  return .arr (runAll E Sys.init (← listOf stmtOf (← j.getObjVal? "program"))).toArray

end Cmd

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "reactive-context",
     summary := "run a program that creates, reads and writes instances of svelte/reactivity inside effects, deriveds, block effects and untrack, and log the results of its calls and the runs",
     run := Cmd.contextCmd }]

end Pkg20StdlibReactivity04
end SvelteStdlib
