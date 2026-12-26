/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-06: the command `create-subscriber` of
  `svelte-model`, which runs `step` of Pkg20StdlibReactivity06.lean on a program given as JSON.

  Functions are lists of instructions (`Instr`), translated to `Code`. A function returns the text of
  what it observed. The generator tools/lean-packages/20-stdlib-reactivity-06.js runs the same lists
  against an implementation.
-/
import SvelteCore.Command
import SvelteStdlib.Pkg20StdlibReactivity06

namespace SvelteStdlib
namespace Pkg20StdlibReactivity06

open Lean (Json)

/-- An instruction of a function: `subscribe_s()`; a read of a state variable, a derived or a variable that is
    not reactive; a write of a state variable or of such a variable (`inc` adds 1); `save x` stores the first
    argument of the function in the variable `x`; `call x` calls the value of the variable `x`; `when x n b` performs `b`
    if the variable `x` is `n`; `untrack(b)`; `throw`. Each instruction catches the exceptions of the operation that it performs, except
    `throw`. -/
inductive Instr where
  | sub (s : Nat)
  | state (x : Nat)
  | derived (d : Nat)
  | ext (x : Nat)
  | set (x n : Nat)
  | assign (x n : Nat)
  | inc (x : Nat)
  | save (x : Nat)
  | call (x : Nat)
  | when (x n : Nat) (b : List Instr)
  | untrack (b : List Instr)
  | throw (n : Nat)

/-- The text of a value. -/
def Val.show : Val → String
  | .undef => "u"
  | .null => "null"
  | .num n => toString n
  | .str s => "(" ++ s ++ ")"
  | .bool b => toString b
  | .update _ | .fn _ | .off _ => "function"

/-- The text of an exception (the codes of sec-checkmutation and sec-executederived). -/
def Err.show : Err → String
  | .unsafeMutation => "!unsafe"
  | .selfReference => "!self"
  | .typeError => "!type"
  | .overflow => "!overflow"
  | .thrown n => "!" ++ toString n

def showRes : Res → String
  | .ok v => v.show
  | .error e => e.show

/-- The text of a result without a value of interest: only exceptions show. -/
def showErr : Res → String
  | .ok _ => ""
  | .error e => e.show

def Val.succ : Val → Val
  | .num n => .num (n + 1)
  | _ => .num 1

mutual
/-- The code of an instruction, with the arguments of the function, the text so far and what follows. -/
def Instr.code (args : List Val) (acc : String) (k : String → Code) : Instr → Code
  | .sub s => .subscribe s fun r => k (acc ++ showErr r)
  | .state x => .state x fun v => k (acc ++ v.show ++ ";")
  | .derived d => .derived d fun r => k (acc ++ showRes r ++ ";")
  | .ext x => .ext x fun v => k (acc ++ v.show ++ ";")
  | .set x n => .write x (.num n) fun r => k (acc ++ showErr r)
  | .assign x n => .assign x (.num n) (k acc)
  | .inc x => .ext x fun v => .assign x v.succ (k acc)
  | .save x => .assign x (args.headD .undef) (k acc)
  | .call x => .ext x fun f => .call f fun r => k (acc ++ showErr r)
  | .when x n b => .ext x fun v => if v = .num n then codeOf args acc k b else k acc
  | .untrack b => .untrack (codeOf args acc (fun s => .ret (.str s)) b) fun r => match r with
      | .ok (.str s) => k s
      | .ok _ => k acc
      | .error e => k (acc ++ e.show)
  | .throw n => .throw (.thrown n)
/-- The code of a list of instructions. -/
def codeOf (args : List Val) (acc : String) (k : String → Code) : List Instr → Code
  | [] => k acc
  | i :: l => i.code args acc (fun s => codeOf args s k l)
end

/-- A function that returns what it observed. -/
def body (b : List Instr) : Code := codeOf [] "" (fun s => .ret (.str s)) b

/-- A start function: it returns the function `fn n`, or nothing. -/
def startBody (b : List Instr) (stop : Option Nat) (args : List Val) : Code :=
  codeOf args "" (fun _ => .ret (match stop with | some n => .fn n | none => .undef)) b

partial def parseInstr (j : Json) : Except String Instr := do
  let op ← (← j.getArrVal? 0).getStr?
  let nat : Nat → Except String Nat := fun i => do (← j.getArrVal? i).getNat?
  let list : Nat → Except String (List Instr) := fun i => do (← (← j.getArrVal? i).getArr?).toList.mapM parseInstr
  match op with
  | "sub" => return .sub (← nat 1)
  | "state" => return .state (← nat 1)
  | "derived" => return .derived (← nat 1)
  | "ext" => return .ext (← nat 1)
  | "set" => return .set (← nat 1) (← nat 2)
  | "assign" => return .assign (← nat 1) (← nat 2)
  | "inc" => return .inc (← nat 1)
  | "save" => return .save (← nat 1)
  | "call" => return .call (← nat 1)
  | "when" => return .when (← nat 1) (← nat 2) (← list 3)
  | "untrack" => return .untrack (← list 1)
  | "throw" => return .throw (← nat 1)
  | o => throw s!"unknown instruction {o}"

def parseBody (j : Json) : Except String (List Instr) := do (← j.getArr?).toList.mapM parseInstr

/-- What a program shows of an event. -/
def Ev.show : Ev → Option String
  | .ended (.eff e) r => some s!"e{e} {showRes r}"
  | .ended (.der d) r => some s!"d{d} {showRes r}"
  | .started s args _ _ => some s!"start{s} {String.intercalate "," (args.map Val.show)}"
  | .called n => some s!"stop{n}"
  | .acted r => some s!"act {showRes r}"
  | .overflow => some "overflow"
  | _ => none

/-- The subcommand `create-subscriber` (sec-annex-d-stdlib-executable): the events of each statement and the flush after it,
    and whether each flush ended. -/
def subscriberCmd (j : Json) : Except String Json := do
  let variant ← match ← j.getObjValAs? String "variant" with
    | "client" => pure Variant.client
    | "server" => pure Variant.server
    | v => throw s!"unknown variant {v}"
  let starts ← (← j.getObjValAs? (List Json) "starts").mapM fun s => do
    let stop ← match ← s.getObjVal? "stop" with
      | .null => pure none
      | n => some <$> n.getNat?
    pure (← parseBody (← s.getObjVal? "body"), stop)
  let ds ← (← j.getObjValAs? (List Json) "deriveds").mapM parseBody
  let ops ← (← j.getObjValAs? (List Json) "program").mapM fun o => do
    match ← (← o.getArrVal? 0).getStr? with
    | "act" => return Stmt.act (body (← parseBody (← o.getArrVal? 1)))
    | "effect" => return .effect (body (← parseBody (← o.getArrVal? 1)))
    | "destroy" => return .destroy (← (← o.getArrVal? 1).getNat?)
    | s => throw s!"unknown statement {s}"
  let E : Env := {
    variant, nd := ds.length, depth := 12, limit := 40,
    start := fun s args => match starts[s]? with
      | some (b, stop) => startBody b stop args
      | none => .ret .undef,
    der := fun d => (true, body (ds.getD d [])) }
  let r := ops.foldl (init := ((init, []) : St × List Json)) fun (w, out) o =>
    let w1 := step E w o
    let w2 := step E w1 .flush
    let ends := match variant with
      | .client => (flush E E.limit w1).1
      | .server => true
    (w2, out ++ [Json.mkObj [("events", .arr ((w2.tr.drop w.tr.length).filterMap fun e => e.show.map Json.str).toArray), ("ends", .bool ends)]])
  return .arr r.2.toArray

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "create-subscriber",
     summary := "run a program over createSubscriber: start functions, deriveds, effects, outside code, destructions, with a flush after each statement",
     run := subscriberCmd }]

end Pkg20StdlibReactivity06
end SvelteStdlib
