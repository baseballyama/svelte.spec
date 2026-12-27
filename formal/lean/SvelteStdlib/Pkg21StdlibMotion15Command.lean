/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-15: the command `reduced-motion`, which runs `runN` of
  Pkg21StdlibMotion15.lean on a program given as JSON.

  Functions are lists of instructions: those of the command `media-query` (Pkg20StdlibReactivity07Command.lean), `["reduced"]`, a read of
  `prefersReducedMotion.current`, and `["effect", name, body]` and `["pre", name, body]`, which create an effect. A function returns the text of what it
  observed; that of an effect begins with its name. The generator tools/lean-packages/21-stdlib-motion-15.js runs the same lists against an
  implementation.
-/
import SvelteStdlib.Pkg20StdlibReactivity07Command
import SvelteStdlib.Pkg21StdlibMotion15

namespace SvelteStdlib
namespace Pkg21StdlibMotion15

open Lean (Json)
open Pkg20StdlibReactivity06 (Val Variant Ev St showRes)
open Pkg20StdlibReactivity07 (UCode Prog Instr)

/-- An instruction of an effect: one of those of `media-query`; `when x n b` and `untrack(b)` with such instructions; the creation of an effect. -/
inductive NInstr where
  | plain (i : Instr)
  | when (x n : Nat) (b : List NInstr)
  | untrack (b : List NInstr)
  | effect (sync : Bool) (name : String) (b : List NInstr)

/-- The text that a piece of user code returned. -/
def text : Pkg20StdlibReactivity06.Res → String
  | .ok (.str s) => s
  | r => showRes r

mutual
/-- The code of an instruction, with the text so far and what follows. -/
def NInstr.code (acc : String) (k : String → NCode) : NInstr → NCode
  | .plain i => .seq (i.code acc fun s => .ret (.str s)) fun r => k (text r)
  | .when x n b => .seq (.ext x fun v => .ret (.bool (v = .num n))) fun r => match r with
      | .ok (.bool true) => codeOfN acc k b
      | _ => k acc
  | .untrack b => .untrack (codeOfN acc (fun s => .ret (.ok (.str s))) b) fun r => k (text r)
  | .effect sync name b => .effect sync (codeOfN (name ++ ":") (fun s => .ret (.ok (.str s))) b) (k acc)
/-- The code of a list of instructions. -/
def codeOfN (acc : String) (k : String → NCode) : List NInstr → NCode
  | [] => k acc
  | i :: l => i.code acc (fun s => codeOfN s k l)
end

/-- The function of an effect: it returns its name and what it observed. -/
def bodyN (name : String) (b : List NInstr) : NCode := codeOfN (name ++ ":") (fun s => .ret (.ok (.str s))) b

/-- `["reduced"]` is a read of `current` of the object that the export `prefersReducedMotion` denotes. -/
partial def resolveReduced (v : Variant) : Json → Except String Json
  | .arr a =>
    if a.size = 1 && (a[0]?.getD Json.null).getStr?.toOption = some "reduced" then
      match reducedMotion v with
      | some i => pure (.arr #[.str "current", Lean.toJson i])
      | none => throw "svelte/motion does not export prefersReducedMotion"
    else .arr <$> a.mapM (resolveReduced v)
  | j => pure j

partial def parseN (j : Json) : Except String NInstr := do
  let nat : Nat → Except String Nat := fun i => do (← j.getArrVal? i).getNat?
  let list : Nat → Except String (List NInstr) := fun i => do (← (← j.getArrVal? i).getArr?).toList.mapM parseN
  match ← (← j.getArrVal? 0).getStr? with
  | "when" => return .when (← nat 1) (← nat 2) (← list 3)
  | "untrack" => return .untrack (← list 1)
  | "effect" => return .effect false (← (← j.getArrVal? 1).getStr?) (← list 2)
  | "pre" => return .effect true (← (← j.getArrVal? 1).getStr?) (← list 2)
  | _ => .plain <$> Pkg20StdlibReactivity07.parseInstr j

/-- What a program shows of an event; the text of an effect has its name. -/
def showEvN : Ev → List String
  | .ended (.eff _) r => [text r]
  | ev => Pkg20StdlibReactivity07.showEv ev

/-- A statement; an effect is destroyed by the name that its creation gave it (`names`). -/
def parseStmtN (names : List (String × Nat)) (o : Json) : Except String NStmt := do
  let name := do (← o.getArrVal? 1).getStr?
  match ← (← o.getArrVal? 0).getStr? with
  | "act" => return .act (Pkg20StdlibReactivity07.body (← Pkg20StdlibReactivity07.parseBody (← o.getArrVal? 1)))
  | "destroy" => match names.lookup (← name) with
    | some e => return .destroy e
    | none => throw "unknown effect"
  | _ => match ← parseN o with
    | .effect sync n b => return .effect sync (bodyN n b)
    | _ => throw "unknown statement"

/-- The subcommand `reduced-motion` (sec-annex-d-stdlib-executable): the events of the evaluation of `svelte/reactivity/window` and `svelte/motion`, and
    then of each statement and the flush after it, and whether each flush ended. -/
def reducedCmd (j : Json) : Except String Json := do
  let variant ← match ← j.getObjValAs? String "variant" with
    | "client" => pure Variant.client
    | "server" => pure Variant.server
    | v => throw s!"unknown variant {v}"
  let j ← (do
    let ds ← resolveReduced variant (← j.getObjVal? "deriveds")
    let p ← resolveReduced variant (← j.getObjVal? "program")
    pure ((j.setObjVal! "deriveds" ds).setObjVal! "program" p))
  let ds ← (← j.getObjValAs? (List Json) "deriveds").mapM Pkg20StdlibReactivity07.parseBody
  let matching ← (← j.getObjValAs? (List Json) "matching").mapM Pkg20StdlibReactivity07.parseUnits
  let P : Prog := {
    variant, nd := ds.length, depth := 12, limit := 40, matching,
    der := fun d => (true, Pkg20StdlibReactivity07.body (ds.getD d [])),
    props := fun _ => .num 1 }
  let events (w w' : St) : Json := .arr ((w'.tr.drop w.tr.length).flatMap fun e => (showEvN e).map Json.str).toArray
  -- the statements of the program, each with a flush after it: the result is the state `runN P` of that program
  let mut w := start P
  let mut names : List (String × Nat) := []
  let mut out := #[Json.mkObj [("events", events Pkg20StdlibReactivity06.init w.st), ("ends", .bool true)]]
  for o in ← j.getObjValAs? (List Json) "program" do
    let s ← parseStmtN names o
    if let .effect _ _ := s then names := (← (← o.getArrVal? 1).getStr?, w.st.c.effs.length) :: names
    let w1 := stepN P w s
    let w2 := stepN P w1 .flush
    let ends := match variant with
      | .client => (flushSyncN P.env w1).1
      | .server => true
    out := out.push (Json.mkObj [("events", events w.st w2.st), ("ends", .bool ends)])
    w := w2
  return .arr out

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "reduced-motion",
     summary := "run a program over prefersReducedMotion with effects that create effects and dispatch the change event, deriveds and outside code, with a flush after each statement",
     run := reducedCmd }]

end Pkg21StdlibMotion15
end SvelteStdlib
