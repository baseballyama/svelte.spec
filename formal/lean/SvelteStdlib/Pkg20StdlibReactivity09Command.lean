/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-09: the command `writable`, which runs a program of `writable` and `readable`
  stores, given as JSON, with `run` of Pkg20StdlibReactivity09.lean, the function that the theorems are about.

  The generator tools/lean-packages/20-stdlib-reactivity-09.js runs the same programs against an implementation.
-/
import SvelteCore.Command
import SvelteStdlib.Pkg20StdlibReactivity09

namespace SvelteStdlib
namespace Pkg20StdlibReactivity09

open Lean (Json)
open Pkg03Scoping05 (Val Exn Res)

/-- An expression: a constant; a function of the program; a property of a store; the argument `i`. -/
inductive Expr where
  | const (v : Val)
  | prop (s : Nat) (key : String)
  | arg (i : Nat)
deriving Inhabited

/-- A statement of a function: `writable(v, start)` or `readable(v, start)`, which gives the next store; `f(...args)`; `s.subscribe(run, invalidate)`, which gives the next unsubscriber; a call of the unsubscriber `h`;
    the statements `b`, with a report of an exception; a report of the own properties of a store; `return v`; `throw`. -/
inductive Stmt where
  | make (readable : Bool) (v start : Expr)
  | call (f : Expr) (args : List Expr)
  | sub (s : Nat) (args : List Expr)
  | unsub (h : Nat)
  | attempt (b : List Stmt)
  | shape (s : Nat)
  | ret (v : Expr)
  | throw
deriving Inhabited

/-- The functions of the program that are not in it: they receive the stores, the unsubscribers and the reports. -/
def keepStore : Val := .obj 1
def keepUnsub : Val := .obj 2
def report : Val := .obj 3

/-- What `f` was called with. -/
def received (f : Val) (log : List Ev) : List Val := log.filterMap fun
  | .call _ g (v :: _) => if g = f then some v else none
  | _ => none

def nth (l : List Val) (i : Nat) : Val := (l[i]?).getD .undef

def Expr.code (args : List Val) (log : List Ev) (k : Val → Code) : Expr → Code
  | .const v => k v
  | .arg i => k (nth args i)
  | .prop s key => .get (nth (received keepStore log) s) key k

def exprs (args : List Val) (log : List Ev) : List Expr → (List Val → Code) → Code
  | [], k => k []
  | e :: l, k => e.code args log fun v => exprs args log l fun vs => k (v :: vs)

def showExn : Exn → String
  | .typeError => "TypeError"
  | _ => "error"

/-- The text of a list of own properties. -/
def descText : List (String × Desc) → String → (String → Code) → Code
  | [], acc, k => k acc
  | (key, d) :: l, acc, k => .isFn d.value fun f =>
      descText l (acc ++ s!"{key}:{if f then "function" else "other"}:{if d.writable then "w" else ""}{if d.enumerable then "e" else ""}{if d.configurable then "c" else ""} ") k

/-- The code of statements; `next` follows them, `done` is what `return` does, `fail` handles an exception. (`fuel` bounds their nesting.) -/
def stmts (args : List Val) : Nat → List Stmt → List Ev → (done : Val → List Ev → Code) → (fail : Exn → List Ev → Code) → (next : List Ev → Code) → Code
  | 0, _, _, _, fail, _ => fail (.code "nesting") []
  | _, [], log, _, _, next => next log
  | n + 1, s :: rest, log, done, fail, next =>
    let more : List Ev → Code := fun log => stmts args n rest log done fail next
    let andThen : (Val → List Ev → Code) → Res → List Ev → Code := fun k r log => match r with
      | .ok v => k v log
      | .err e => fail e log
    match s with
    | .make rd v start => v.code args log fun v => start.code args log fun st =>
        (if rd then Code.readable v st else Code.writable v st) fun o => .call keepStore [o] fun _ log => more log
    | .call f as => f.code args log fun f => exprs args log as fun vs => .call f vs (andThen fun _ log => more log)
    | .sub s as => .get (nth (received keepStore log) s) "subscribe" fun f => exprs args log as fun vs =>
        .call f vs (andThen fun u _ => .call keepUnsub [u] fun _ log => more log)
    | .unsub h => .call (nth (received keepUnsub log) h) [] (andThen fun _ log => more log)
    | .attempt b => stmts args n b log done (fun e _ => .call report [.str ("threw " ++ showExn e)] fun _ log => more log) more
    | .shape s => .own (nth (received keepStore log) s) fun l => descText l "" fun t => .call report [.str t] fun _ log => more log
    | .ret v => v.code args log fun v => done v log
    | .throw => fail (.user (.num 0)) log

/-- The body of a function. -/
def bodyCode (b : List Stmt) (args : List Val) (log : List Ev) : Code :=
  stmts args 200 b log (fun v _ => .ret v) (fun e _ => .throw e) fun _ => .ret .undef

/-- The functions of the program: the function `n + 3` is the entry `n` of the list, with one body for each call; the last one is for all further calls. -/
def program (fns : List (List (List Stmt))) : Nat → List Val → List Ev → Code := fun n args log =>
  if n < 3 then .ret .undef
  else
    let bodies := (fns[n - 3]?).getD []
    let calls := (log.filter fun | .call _ f _ => f = .obj (n + 1) | _ => false).length
    bodyCode ((bodies[min (calls - 1) (bodies.length - 1)]?).getD []) args log

/-! ### JSON -/

/-- The objects of a program that are no functions. -/
def plainObject (k : Nat) : Val := .obj (1000000 + k)

partial def parseExpr (names : List String) (j : Json) : Except String Expr := do
  match j with
  | .null => return .const .null
  | .bool b => return .const (.bool b)
  | .str s => return .const (.str s)
  | .num _ => return .const (.num (← j.getInt?))
  | .arr a =>
    let nat := fun (i : Nat) => (do (← j.getArrVal? i).getNat? : Except String Nat)
    match ← (a[0]?.getD Json.null).getStr? with
    | "undefined" => return .const .undef
    | "NaN" => return .const .nan
    | "-0" => return .const .negz
    | "object" => return .const (plainObject (← nat 1))
    | "arg" => return .arg (← nat 1)
    | "fn" =>
      let name ← (← j.getArrVal? 1).getStr?
      match names.idxOf? name with
      | some i => return .const (.obj (i + 4))
      | none => throw s!"unknown function {name}"
    | "store" => return .prop (← nat 1) (← (← j.getArrVal? 2).getStr?)
    | s => throw s!"unknown expression {s}"
  | _ => throw "bad expression"

partial def parseStmt (names : List String) (j : Json) : Except String Stmt := do
  let a := (← j.getArr?).toList
  let nat := fun (i : Nat) => (do (← j.getArrVal? i).getNat? : Except String Nat)
  let expr := fun (i : Nat) => match a[i]? with
    | none => pure (Expr.const .undef)
    | some e => parseExpr names e
  match ← (← j.getArrVal? 0).getStr? with
  | "writable" => return .make false (← expr 1) (← expr 2)
  | "readable" => return .make true (← expr 1) (← expr 2)
  | "call" => return .call (← expr 1) (← (a.drop 2).mapM (parseExpr names))
  | "set" => return .call (.prop (← nat 1) "set") [← expr 2]
  | "update" => return .call (.prop (← nat 1) "update") [← expr 2]
  | "subscribe" => return .sub (← nat 1) (← (a.drop 2).mapM (parseExpr names))
  | "unsubscribe" => return .unsub (← nat 1)
  | "try" => return .attempt (← (a.drop 1).mapM (parseStmt names))
  | "shape" => return .shape (← nat 1)
  | "return" => return .ret (← expr 1)
  | "throw" => return .throw
  | s => throw s!"unknown statement {s}"

def showVal (names : List String) (w : World) : Val → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => toString b
  | .num n => toString n
  | .negz => "-0"
  | .nan => "NaN"
  | .str s => s!"'{s}'"
  | .obj o =>
    if 1000000 ≤ o then s!"object {o - 1000000}"
    else if 4 ≤ o ∧ o < names.length + 4 then (names[o - 4]?).getD ""
    else if (w.fnOf (.obj o)).isSome then "function" else "object"

/-- What a program shows: the calls of its functions, with their arguments, and its reports. -/
def showEv (names : List String) (w : World) : Ev → Option String
  | .call _ (.obj o) args =>
    if o = 3 then match args with
      | [.str s] => some s
      | _ => none
    else if 4 ≤ o ∧ o < names.length + 4 then some s!"{(names[o - 4]?).getD ""}({String.intercalate ", " (args.map (showVal names w))})"
    else none
  | _ => none

/-- The subcommand `writable` (sec-annex-d-stdlib-executable). -/
def writableCmd (j : Json) : Except String Json := do
  let fns ← (← j.getObjVal? "fns").getArr?
  let names ← fns.toList.mapM fun f => f.getObjValAs? String "name"
  let bodies ← fns.toList.mapM fun f => do (← f.getObjValAs? (List (List Json)) "calls").mapM (·.mapM (parseStmt names))
  let main ← (← j.getObjValAs? (List Json) "main").mapM (parseStmt names)
  match runMain (program bodies) 20000 (names.length + 3) (bodyCode main [] []) with
  | none => throw "the program does not end"
  | some (r, w) =>
    return .mkObj [("log", .arr ((w.log.filterMap (showEv names w)).map Json.str).toArray), ("queue", .num w.queue.length),
      ("result", .str (match r with | .ok _ => "ok" | .err e => showExn e))]

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "writable",
     summary := "run a program over writable and readable stores of svelte/store whose callbacks are functions of the program, and log their calls",
     run := writableCmd }]

end Pkg20StdlibReactivity09
end SvelteStdlib
