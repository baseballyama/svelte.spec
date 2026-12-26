/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: the command `derived-stores`, which runs a program over `writable`
  and `derived` stores, given as JSON, with `run` of Pkg20StdlibReactivity10.lean, the function that the theorems are about.

  The generator tools/lean-packages/20-stdlib-reactivity-10.js runs the same programs against an implementation.
-/
import SvelteCore.Command
import SvelteStdlib.Pkg20StdlibReactivity10

namespace SvelteStdlib
namespace Pkg20StdlibReactivity10

open Lean (Json)

/-- An expression: a constant; the argument `i`; the element `i` of an array; the number `e + n`; the sum of a number or of the numbers of an array. -/
inductive Expr where
  | const (v : Value)
  | arg (i : Nat)
  | elem (e : Expr) (i : Nat)
  | plus (e : Expr) (n : Int)
  | sum (e : Expr)
deriving Inhabited

/-- A statement of a function: `writable(v, start)`, which gives the next store; `derived(stores, fn, init)` with one store or an array, which gives the next store; `f(...args)`;
    `s.subscribe(run)`, which gives the next unsubscriber; a call of the unsubscriber `h`; the statements `b`, with a report of an exception; `return v`; `throw`. -/
inductive Stmt where
  | make (v start : Expr)
  | derived (single : Bool) (stores : List Expr) (fn init : Expr)
  | call (f : Expr) (args : List Expr)
  | sub (s run : Expr)
  | unsub (h : Nat)
  | attempt (b : List Stmt)
  | ret (v : Expr)
  | throw
deriving Inhabited

/-- The function of user code to which the exceptions are reported. -/
def report : Value := .fn (.user 0)

def nth (l : List Value) (i : Nat) : Value := (l[i]?).getD .undef

/-- The unsubscribers that user code got. -/
def gaveList (log : List Ev) : List Value := log.filterMap fun | .gave sid => some (.fn (.unsub sid)) | _ => none

def num : Value → Int
  | .data (.num n) => n
  | _ => 0

def Expr.code (args : List Value) : Expr → (Value → Code) → Code
  | .const v, k => k v
  | .arg i, k => k (nth args i)
  | .elem e i, k => e.code args fun v => .read v fun l => k (((l[i]?).getD none).getD .undef)
  | .plus e n, k => e.code args fun v => k (.data (.num (num v + n)))
  | .sum e, k => e.code args fun v => match v with
    | .values _ => .read v fun l => k (.data (.num (l.foldl (fun a x => a + num (x.getD .undef)) 0)))
    | _ => k (.data (.num (num v)))

def exprs (args : List Value) : List Expr → (List Value → Code) → Code
  | [], k => k []
  | e :: l, k => e.code args fun v => exprs args l fun vs => k (v :: vs)

def showExn : Exn → String
  | .typeError => "TypeError"
  | .error => "Error"
  | .user _ => "thrown"

/-- The code of statements; `next` follows them, `done` is what `return` does, `fail` handles an exception. (`fuel` bounds their nesting.) -/
def stmts (args : List Value) : Nat → List Stmt → List Ev → (done : Value → Code) → (fail : Exn → List Ev → Code) → (next : List Ev → Code) → Code
  | 0, _, log, _, fail, _ => fail .error log
  | _, [], log, _, _, next => next log
  | n + 1, s :: rest, log, done, fail, next =>
    let more : List Ev → Code := fun log => stmts args n rest log done fail next
    let andThen : Res → List Ev → Code := fun r log => match r with
      | .ok _ => more log
      | .err e => fail e log
    match s with
    | .make v start => v.code args fun v => start.code args fun st => .writable v st fun _ => more log
    | .derived single stores fn init => exprs args stores fun l => fn.code args fun f => init.code args fun v =>
        .derived (if single then .one (nth l 0) else .array l) f v fun r => andThen r log
    | .call f as => f.code args fun f => exprs args as fun vs => .call f vs andThen
    | .sub s run => s.code args fun s => run.code args fun f => .subscribe s f andThen
    | .unsub h => .call (nth (gaveList log) h) [] andThen
    | .attempt b => stmts args n b log done (fun e _ => .call report [.data (.str ("threw " ++ showExn e))] fun _ log => more log) more
    | .ret v => v.code args done
    | .throw => fail (.user .undef) log

/-- The body of a function. -/
def bodyCode (b : List Stmt) (args : List Value) (log : List Ev) : Code :=
  stmts args 200 b log .ret (fun e _ => .throw e) fun _ => .ret .undef

/-- The functions of the program: the function `n + 1` is the entry `n` of the list, with its parameters and one body for each call; the last one is for all further calls. -/
def program (fns : List (List Param × List (List Stmt))) : User where
  params := fun n => match n with
    | 0 => []
    | n + 1 => ((fns[n]?).map (·.1)).getD []
  code := fun n args log => match n with
    | 0 => .ret .undef
    | n + 1 =>
      let bodies := ((fns[n]?).map (·.2)).getD []
      let calls := (log.filter fun | .call _ f _ => f = .fn (.user (n + 1)) | _ => false).length
      bodyCode ((bodies[min (calls - 1) (bodies.length - 1)]?).getD []) args log

/-! ### JSON -/

partial def parseExpr (names : List String) (j : Json) : Except String Expr := do
  match j with
  | .null => return .const (.data .null)
  | .bool b => return .const (.data (.bool b))
  | .str s => return .const (.data (.str s))
  | .num _ => return .const (.data (.num (← j.getInt?)))
  | .arr a =>
    let nat := fun (i : Nat) => (do (← j.getArrVal? i).getNat? : Except String Nat)
    match ← (a[0]?.getD Json.null).getStr? with
    | "undefined" => return .const .undef
    | "NaN" => return .const (.data .nan)
    | "-0" => return .const (.data .negz)
    | "object" => return .const (.data (.obj (← nat 1)))
    | "store" => return .const (.store (← nat 1))
    | "set" => return .const (.fn (.set (← nat 1)))
    | "arg" => return .arg (← nat 1)
    | "elem" => return .elem (← parseExpr names (← j.getArrVal? 1)) (← nat 2)
    | "plus" => return .plus (← parseExpr names (← j.getArrVal? 1)) (← (← j.getArrVal? 2).getInt?)
    | "sum" => return .sum (← parseExpr names (← j.getArrVal? 1))
    | "fn" =>
      let name ← (← j.getArrVal? 1).getStr?
      match names.idxOf? name with
      | some i => return .const (.fn (.user (i + 1)))
      | none => throw s!"unknown function {name}"
    | s => throw s!"unknown expression {s}"
  | _ => throw "bad expression"

partial def parseStmt (names : List String) (j : Json) : Except String Stmt := do
  let a := (← j.getArr?).toList
  let nat := fun (i : Nat) => (do (← j.getArrVal? i).getNat? : Except String Nat)
  let expr := fun (i : Nat) => match a[i]? with
    | none => pure (Expr.const .undef)
    | some e => parseExpr names e
  match ← (← j.getArrVal? 0).getStr? with
  | "writable" => return .make (← expr 1) (← expr 2)
  | "derived" => return .derived true [← expr 1] (← expr 2) (← expr 3)
  | "derived[]" => return .derived false (← (← (← j.getArrVal? 1).getArr?).toList.mapM (parseExpr names)) (← expr 2) (← expr 3)
  | "call" => return .call (← expr 1) (← (a.drop 2).mapM (parseExpr names))
  | "set" => return .call (.const (.fn (.set (← nat 1)))) [← expr 2]
  | "update" => return .call (.const (.fn (.update (← nat 1)))) [← expr 2]
  | "subscribe" => return .sub (.const (.store (← nat 1))) (← expr 2)
  | "unsubscribe" => return .unsub (← nat 1)
  | "try" => return .attempt (← (a.drop 1).mapM (parseStmt names))
  | "return" => return .ret (← expr 1)
  | "throw" => return .throw
  | s => throw s!"unknown statement {s}"

/-- The elements that the array `values` of the period `p` has after `log`. -/
def contents (log : List Ev) (p : Nat) : List Value :=
  let l := log.filterMap fun | .recv q i v => if q = p then some (i, v) else none | _ => none
  let n := (log.findSome? fun | .opened _ q n => if q = p then some n else none | _ => none).getD 0
  (List.range n).map fun i => ((l.reverse.lookup i).getD .undef)

def showVal (names : List String) (log : List Ev) : Nat → Value → String
  | 0, _ => "..."
  | d + 1, v => match v with
    | .data .undef => "undefined"
    | .data .null => "null"
    | .data (.bool b) => toString b
    | .data (.num n) => toString n
    | .data .negz => "-0"
    | .data .nan => "NaN"
    | .data (.str s) => s!"'{s}'"
    | .data (.obj o) => s!"object {o}"
    | .fn (.user (n + 1)) => (names[n]?).getD ""
    | .fn _ => "function"
    | .store s => s!"store {s}"
    | .values p => "[" ++ String.intercalate ", " ((contents log p).map (showVal names log d)) ++ "]"

/-- What a program shows: the calls of its functions, with their arguments at the time of the call, and its reports. -/
def showLog (names : List String) (log : List Ev) : List Ev → List String
  | [] => []
  | e :: rest =>
    let more := showLog names (log ++ [e]) rest
    match e with
    | .call _ (.fn (.user 0)) [.data (.str s)] => s :: more
    | .call _ (.fn (.user (n + 1))) args => s!"{(names[n]?).getD ""}({String.intercalate ", " (args.map (showVal names log 3))})" :: more
    | _ => more

def parseParam : String → Except String Param
  | "plain" => return .plain
  | "default" => return .default
  | "rest" => return .rest
  | s => throw s!"unknown parameter {s}"

/-- The subcommand `derived-stores` (sec-annex-d-stdlib-executable). -/
def derivedCmd (j : Json) : Except String Json := do
  let fns ← (← j.getObjVal? "fns").getArr?
  let names ← fns.toList.mapM fun f => f.getObjValAs? String "name"
  let bodies ← fns.toList.mapM fun f => do
    return (← (← f.getObjValAs? (List String) "params").mapM parseParam, ← (← f.getObjValAs? (List (List Json)) "calls").mapM (·.mapM (parseStmt names)))
  let main ← (← j.getObjValAs? (List Json) "main").mapM (parseStmt names)
  match runMain (program bodies) 5000 (bodyCode main [] []) with
  | none => throw "the program does not end"
  | some (r, w) =>
    return .mkObj [("log", .arr ((showLog names [] w.log).map Json.str).toArray), ("queue", .num w.queue.length),
      ("result", .str (match r with | .ok _ => "ok" | .err e => showExn e))]

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "derived-stores",
     summary := "run a program over writable and derived stores of svelte/store whose callbacks are functions of the program, and log their calls",
     run := derivedCmd }]

end Pkg20StdlibReactivity10
end SvelteStdlib
