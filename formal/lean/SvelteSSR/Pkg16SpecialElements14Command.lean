/-
  Annex D.7 (SvelteSSR), package 16-special-elements-14: the command `pkg-16-special-elements-14`, which runs `render`, `hydrate` and the operations after it on
  programs given as JSON (sec-svelte-boundary-server, sec-svelte-boundary-hydration). The input format is in the header of
  tools/lean-packages/16-special-elements-14.js.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Serialize
import SvelteSSR.Pkg16SpecialElements14Client

namespace SvelteSSR.Pkg16SpecialElements14.Cmd

open Lean (Json toJson)
open SvelteSSR (DNode Str)

/-! ## Values and expressions -/

/-- The values of the programs of the tests. `prom p name how` is a Promise (`p`) or another thenable, which is fulfilled with a string, rejected
    with an `Error`, or never settles; `fn name boom` is an `onerror` function. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | str (s : String)
  | error (m : String)
  | code (c : String)
  | type
  | noop
  | reset (n : Nat)
  | snip (i : Nat)
  | prom (p : Bool) (name : String) (how : Option (Bool × String))
  | fn (name : String) (boom : Option String)
deriving DecidableEq, Repr, Inhabited

/-- An expression: a value, a variable, one that boom an `Error`, one that logs a string first, the name of the value of a variable, a call of the function that a variable has, one that logs the two arguments of a `failed` snippet, and one that has
    another value in a browser. -/
inductive Ex where
  | lit (v : Val)
  | var (n : Nat)
  | throw (m : String)
  | say (s : String) (x : Ex)
  | naming (n : Nat)
  | call (n : Nat)
  | record (x r : Nat)
  | side (server client : Ex)
deriving Repr, Inhabited

/-- The name of a value in the logs of the tests. -/
def Val.name : Val → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => toString b
  | .str s => s
  | .error m => m
  | .code c => c
  | .type => "TypeError"
  | .noop => "function"
  | .reset _ => "function"
  | .snip _ => "function"
  | .prom .. => "thenable"
  | .fn .. => "function"

/-- The evaluation of an expression, on the server or on the client. -/
def eval (client : Bool) : Ex → (Nat → Val) → List String × Except Val Val
  | .lit v, _ => ([], .ok v)
  | .var n, ρ => ([], .ok (ρ n))
  | .throw m, _ => ([], .error (.error m))
  | .say s x, ρ => (s :: (eval client x ρ).1, (eval client x ρ).2)
  | .naming n, ρ => ([], .ok (.str (ρ n).name))
  | .call n, ρ => ([], if ρ n = .noop then .ok (.str "called") else .error .type)
  | .record x r, ρ => ([s!"snippet({(ρ x).name}, {match ρ r with | .reset n => s!"reset {n}" | v => v.name})"], .ok (.str ""))
  | .side s c, ρ => if client then eval client c ρ else eval client s ρ

/-- How a promise settles. -/
def settleOf : Option (Bool × String) → Settle Val
  | none => .never
  | some (true, s) => .done (.ok (.str s))
  | some (false, s) => .done (.error (.error s))

/-- The start of the marker of a `failed` snippet. -/
def mark : Str := ['[', '?']

/-- `JSON.stringify` of a string, without the characters that would end a comment (svelte-boundary.server.failed-serialization). -/
def quote (s : String) : Str :=
  (Json.str s).compress.toList.flatMap fun c => if c = '<' then "\\u003c".toList else if c = '>' then "\\u003e".toList else [c]

/-- JavaScript for the programs of the tests. -/
def host (client : Bool) : Host Ex Val where
  undef := .undef
  nullish v := v == .undef || v == .null
  truthy v := !(v == .undef || v == .null || v == .bool false || v == .str "")
  eval := eval client
  text v := match v with
    | .undef | .null => .ok ""
    | v => .ok v.name
  thn v := match v with
    | .prom true _ how => .promise (settleOf how)
    | .prom false _ how => .other (settleOf how)
    | _ => .none
  snip? v := match v with
    | .snip i => some i
    | _ => none
  notFn _ := .type
  err := .code
  noop := .noop
  reset := .reset
  call v := match v with
    | .fn _ boom => some fun _ _ => ([], boom.map .error)
    | _ => none
  marker v := match v with
    | .str s => .ok (mark ++ quote s)
    | .undef => .error .type
    | _ => .ok (mark ++ "{}".toList)
  parse m := match m with
    | '[' :: '?' :: s => match (Json.parse (String.ofList s)).toOption with
      | some (.str s) => some (.str s)
      | _ => none
    | _ => none

/-! ## Input -/

def optM {α : Type} (j : Json) (f : Json → Except String α) : Except String (Option α) :=
  if j.isNull then .ok none else (f j).map some

def items (j : Json) : Except String (List Json) := j.getArr?.map Array.toList

def how (j : Json) : Except String (Option (Bool × String)) := optM j fun j => do
  match ← items j with
  | [b, s] => pure ((← b.getBool?), (← s.getStr?))
  | _ => throw "how"

def value (j : Json) : Except String Val :=
  match j with
  | .str s => .ok (.str s)
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | j => do
    match ← items j with
    | [.str "undefined"] => pure .undef
    | [.str "snippet", i] => pure (.snip (← i.getNat?))
    | [.str "promise", .str n, h] => pure (.prom true n (← how h))
    | [.str "thenable", .str n, h] => pure (.prom false n (← how h))
    | [.str "fn", .str n, t] => pure (.fn n (← optM t Json.getStr?))
    | _ => throw "value"

partial def ex (j : Json) : Except String Ex := do
  match ← items j with
  | [.str "lit", v] => pure (.lit (← value v))
  | [.str "var", n] => pure (.var (← n.getNat?))
  | [.str "throw", .str m] => pure (.throw m)
  | [.str "say", .str s, x] => pure (.say s (← ex x))
  | [.str "show", n] => pure (.naming (← n.getNat?))
  | [.str "call", n] => pure (.call (← n.getNat?))
  | [.str "rec", x, r] => pure (.record (← x.getNat?) (← r.getNat?))
  | [.str "side", a, b] => pure (.side (← ex a) (← ex b))
  | _ => throw s!"expression {j}"

/-- `null`, `["own", i]` for a snippet of the boundary, or `["attr", x]`. -/
def source (j : Json) : Except String (Source Ex) :=
  if j.isNull then .ok .none else do
    match ← items j with
    | [.str "own", i] => pure (.own (← i.getNat?))
    | [.str "attr", x] => pure (.attr (← ex x))
    | _ => throw "source"

mutual
partial def node (j : Json) : Except String (T Ex) := do
  match ← items j with
  | [.str "text", .str s] => pure (.text s.toList)
  | [.str "expr", aw, x] => pure (.expr (← aw.getBool?) (← ex x))
  | [.str "if", aw, x, c, a] => pure (.ifb (← aw.getBool?) (← ex x) (← nodes c) (← nodes a))
  | [.str "el", .str t, cs] => pure (.box (.el t.toList) (← nodes cs))
  | [.str "head", cs] => pure (.box .head (← nodes cs))
  | [.str "title", cs] => pure (.box .title (← nodes cs))
  | [.str "comp", ss, cs] => do
    let ss ← (← items ss).mapM fun s => do match ← items s with
      | [n, x] => pure ((← n.getNat?), (← ex x))
      | _ => throw "script"
    pure (.comp ss (← nodes cs))
  | [.str "boundary", p, snips, cs] => do
    let snips ← (← items snips).mapM nodes
    pure (.bnd { onerror := ← optM (← p.getObjVal? "onerror") ex, failed := ← source (← p.getObjVal? "failed"),
                 pending := ← source (← p.getObjVal? "pending"), x := ← p.getObjValAs? Nat "x", r := ← p.getObjValAs? Nat "r" }
      (fun i => snips.getD i .nil) (← nodes cs))
  | _ => throw s!"node {j}"
partial def nodes (j : Json) : Except String (T Ex) := do
  pure ((← (← items j).mapM node).foldr .seq .nil)
end

/-- The value of a property on the client, whose expression is a value. -/
def constant : Source Ex → Except String Val
  | .none => .ok .undef
  | .own i => .ok (.snip i)
  | .attr (.lit v) => .ok v
  | _ => .error "not a constant"

/-- The template on the client, for what the client model has: no `svelte:head`, no `await` in an `{#if}` block, no instance scripts. -/
def onClient (n : Nat) (t : T Ex) : Except String (C Ex Val) :=
  match t with
  | .nil => .ok .nil
  | .seq a b => do pure (.seq (← onClient n a) (← onClient n b))
  | .text s => .ok (.text s)
  | .expr aw x => .ok (.expr aw x)
  | .ifb false x c a => do pure (.ifb x (← onClient n c) (← onClient n a))
  | .box (.el t) cs => do pure (.el t (← onClient n cs))
  | .comp [] t => onClient n t
  | .bnd b snips cs => do
    let onerror ← match b.onerror with
      | none => .ok .undef
      | some x => constant (.attr x)
    let table := (List.range n).map fun i => (onClient n (snips i)).toOption
    if table.any Option.isNone then throw "a snippet is not in the client model"
    pure (.bnd { onerror, failed := ← constant b.failed, pending := ← constant b.pending, x := b.x, r := b.r }
      (fun i => (table.getD i none).getD .nil) (← onClient n cs))
  | _ => throw "not in the client model"

/-- `transformError`: what it does with the exceptions of the list, by their names; the result for another exception `e` is the string `T(e)`. -/
def transformOf (j : Json) : Except String (Option (Val → Except Val Val)) := optM j fun j => do
  let table ← (← items j).mapM fun r => do match ← items r with
    | [.str e, .str "throw", .str m] => pure (e, Except.error (Val.error m))
    | [.str e, .str "return", v] => pure (e, Except.ok (← value v))
    | _ => throw "transform"
  pure fun e => (table.lookup e.name).getD (.ok (.str ("T(" ++ e.name ++ ")")))

/-! ## Output -/

def event : Ev Val → Json
  | .say s => .str s
  | .transform e => .str s!"transform {e.name}"
  | .onerror f v r => .str s!"{match f with | .fn n _ => n | _ => "?"}({v.name}, reset {r})"

def names (l : List Val) : Json := .arr (l.map fun v => Json.str v.name).toArray

def html (l : List (DNode Unit)) : Json := .str (String.ofList (serList (normList l : List (DNode Unit))))

def result : Result Val → Json
  | .done h b => Json.mkObj [("head", html h), ("body", html b)]
  | .threw e => Json.mkObj [("threw", .str e.name)]
  | .never => .str "never"

mutual
/-- A node of the document; a star marks an element that the server rendered. -/
def show1 : N → String
  | .text _ s => String.ofList s
  | .el old t cs => s!"<{String.ofList t}{if old then "*" else ""}>{showAll cs}</{String.ofList t}>"
def showAll : List N → String
  | [] => ""
  | x :: xs => show1 x ++ showAll xs
end

/-! ## Changes of the server output -/

mutual
/-- The nodes with `f` applied at the element number `k` in document order, and the rest of the count. -/
def alter1 (f : DNode Unit → List (DNode Unit)) : Nat → DNode Unit → List (DNode Unit) × Nat
  | 0, x => ([x], 0)
  | 1, .element a b c d e => (f (.element a b c d e), 0)
  | k + 1, .element a b c d e => ([.element a b c d (alterL f k e).1], (alterL f k e).2)
  | k, x => ([x], k)
def alterL (f : DNode Unit → List (DNode Unit)) : Nat → List (DNode Unit) → List (DNode Unit) × Nat
  | k, [] => ([], k)
  | k, x :: xs => ((alter1 f k x).1 ++ (alterL f (alter1 f k x).2 xs).1, (alterL f (alter1 f k x).2 xs).2)
end

/-- `null`, or `["insert", k]`: a `span` element is put before the element number `k`, counted from 1. -/
def alter (j : Json) (l : List (DNode Unit)) : Except String (List (DNode Unit)) :=
  if j.isNull then .ok l else do
    match ← items j with
    | [.str "insert", k] => pure (alterL (fun x => [.element .html "span".toList [] [] [], x]) (← k.getNat?) l).1
    | _ => throw "alter"

/-! ## Runs -/

/-- `{ template, transform, mode }`: a render. -/
def runServer (j : Json) : Except String Json := do
  let t ← nodes (← j.getObjVal? "template")
  let tf ← transformOf (← j.getObjVal? "transform")
  let m ← match ← j.getObjValAs? String "mode" with
    | "sync" => pure .sync
    | "async" => pure .async
    | _ => throw "mode"
  let r := render (host false) m tf t
  pure (Json.mkObj [("log", .arr (r.1.map event).toArray), ("result", result r.2)])

def op (j : Json) : Except String (Op Val) := do
  match ← items j with
  | [.str "micro"] => pure (.micro 20)
  | [.str "flush"] => pure (.flush 20)
  | [.str "unmount"] => pure .unmount
  | [.str "settle", names] => do
    let l ← (← items names).mapM Json.getStr?
    pure (.settle fun v => match v with
      | .prom _ n _ => l.contains n
      | _ => false)
  | _ => throw "op"

/-- The state after each operation: what has happened since the last one, the exceptions that left the component, and the document. -/
def steps (H : Host Ex Val) (tf : Val → Except Val Val) : State Ex Val → List (Op Val) → List Json
  | _, [] => []
  | s, o :: os =>
    let s' := step H tf { s with log := [], uncaught := [] } o
    Json.mkObj [("log", .arr (s'.log.map event).toArray), ("uncaught", names s'.uncaught), ("doc", .str (showAll (doc s'.inst)))] :: steps H tf s' os

/-- `{ template, server, client, alter, recover, ops, snippets }`: a render with the option `server` of `transformError`, its body, changed by `alter`, and the hydration
    with the option `client`. `snippets` is the largest number of snippets of a boundary. -/
def runHydrate (j : Json) : Except String Json := do
  let t ← nodes (← j.getObjVal? "template")
  let tf ← transformOf (← j.getObjVal? "server")
  let tc := (← transformOf (← j.getObjVal? "client")).getD .ok
  let recover ← optM (← j.getObjVal? "recover") Json.getBool?
  let c ← onClient (← j.getObjValAs? Nat "snippets") t
  let ops ← (← items (← j.getObjVal? "ops")).mapM op
  match (render (host false) .async tf t).2 with
  | .done _ body =>
    let H := host true
    let nodes ← alter (← j.getObjVal? "alter") (.comment mC :: body ++ [.comment mE])
    let h := hydrate H recover c nodes
    let log : Json := .arr (h.log.map event).toArray
    pure (Json.mkObj (("server", html body) :: match h.out with
      | .threw e ws => [("log", log), ("warnings", toJson ws), ("threw", .str (match e with
          | .user v => v.name
          | .svelte c => c))]
      | .returned i ws _ => [("log", log), ("warnings", toJson ws), ("doc", .str (showAll (doc i))),
          ("steps", .arr (steps H tc { inst := i, n := h.n } ops).toArray)]))
  | r => throw s!"the server does not render: {result r}"

/-- `pkg-16-special-elements-14`: one input, or a list. -/
def run (j : Json) : Except String Json :=
  let one (j : Json) : Except String Json := if (j.getObjVal? "mode").toOption.isSome then runServer j else runHydrate j
  match j with
  | .arr l => pure (.arr (l.map fun i => match one i with
      | .ok o => o
      | .error e => Json.mkObj [("error", .str e)]))
  | j => one j

def commands : List SvelteCore.Command :=
  [{ name := "pkg-16-special-elements-14",
     summary := "boundaries in server rendering and hydration: results, logs, documents (sec-svelte-boundary-server, sec-svelte-boundary-hydration)",
     run }]

end SvelteSSR.Pkg16SpecialElements14.Cmd
