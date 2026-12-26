/-
  Annex D.7 (SvelteSSR), package 08-async-09: the subcommand `pkg-08-async-09` of `svelte-model`. It runs `step`
  (`Pkg08Async09World.lean`), the definitions of the theorems, with the values `Val`.

  Input: { "programs": [node, ...], "inputs": [input, ...] }

    node  = { "text": s } | { "expr": e } | { "el": tag, "attr": [name, e], "kids": [node, ...] }
          | { "if": e, "then": [node, ...], "else": [node, ...] } | { "each": e, "as": x, "kids": [node, ...] }
          | { "await": e, "pending": [node, ...], "as": x, "then": [node, ...] }
          | { "comp": x, "prop": e, "script": [[x | null, e], ...], "kids": [node, ...] }
          | { "boundary": [node, ...], "failed": [x, [node, ...]], "pending": [node, ...] }
    e     = number | string | { "var": x } | { "op": [f, e, e] } | { "cond": [e, e, e] } | { "say": e }
          | { "load": p } | { "await": e } | { "call": function } | { "rune": "$effect.pending" }
    input = { "read": n, "transform": t } | { "await": n, "transform": t } | { "settle": [p, value] }
          | { "reject": [p, value] } | { "outside": true }
    t     = "value" | "throw"; without it, `transformError` is not given

  The operations `f`: 0 `a + b`, 1 `(a, b)`, 2 throws `a`, 3 `[a, b]`, 4 `a === b`. `transformError` returns, or throws,
  the text of the exception after a `T`, or an `X`.

  Output: { "steps": [{ "log": [entry, ...], "signals": [[name, aborted], ...] }, ...] }, one step for each input: the new entries
  of the log, and the signals that `getAbortSignal()` has returned so far (`r0` that of render 0, `o0` that of the first
  call outside any render).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Pkg08Async09Calls

namespace SvelteSSR.Pkg08Async09.Cmd

open Lean SvelteSSR SvelteSSR.Pkg08Async09

/-- The values of the command. -/
inductive Val where
  | undef
  | num (n : Int)
  | str (s : String)
  | bool (b : Bool)
  | pair (a b : Val)
  | promise (p : Nat)
  | running
  | err (code : String)
  | signal (i : Nat)
deriving Repr, DecidableEq, Inhabited

/-- StringifyTextValue (sec-stringifytextvalue); the text of an error is its code. -/
def Val.text : Val → String
  | .undef => ""
  | .num n => toString n
  | .str s => s
  | .bool b => toString b
  | .pair a b => a.text ++ "," ++ b.text
  | .promise _ | .running => "[object Promise]"
  | .err c => c
  | .signal _ => "[object AbortSignal]"

/-- The functions of the programs. -/
def op : Nat → Val → Val → Except Val Val
  | 0, .num a, .num b => .ok (.num (a + b))
  | 0, a, b => .ok (.str (a.text ++ b.text))
  | 1, _, b => .ok b
  | 2, a, _ => .error a
  | 3, a, b => .ok (.pair a b)
  | _, a, b => .ok (.bool (a == b))

/-- JavaScript for the command. Of two exceptions of concurrent content, the first in document order counts. -/
def host : Host Val where
  undef := .undef
  zero := .num 0
  op := op
  truthy
    | .undef => false
    | .num n => n != 0
    | .str s => s != ""
    | .bool b => b
    | _ => true
  text v := .ok v.text
  items
    | .pair a b => .ok [a, b]
    | _ => .ok []
  promise := .promise
  promise?
    | .promise p => some p
    | .running => some 0
    | _ => none
  running := .running
  err := .err
  signal := .signal
  pick _ _ := true

/-- A member of an object, if it is there. -/
def mem (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- The functions of the module `svelte` by name. -/
def fn : String → Except String Fn
  | "getAbortSignal" => .ok .getAbortSignal
  | "fork" => .ok .fork
  | "mount" => .ok .mount
  | "hydrate" => .ok .hydrate
  | "unmount" => .ok .unmount
  | "flushSync" => .ok .flushSync
  | n => .error s!"unknown function {n}"

/-- A constant. -/
def val : Json → Except String Val
  | .str s => .ok (.str s)
  | j => do pure (.num (← j.getInt?))

/-- An expression. -/
partial def expr (j : Json) : Except String (Expr Val) := do
  if let some x := mem j "var" then return .var (← x.getNat?)
  if let some a := mem j "op" then
    return .op (← (← a.getArrVal? 0).getNat?) (← expr (← a.getArrVal? 1)) (← expr (← a.getArrVal? 2))
  if let some a := mem j "cond" then
    return .cond (← expr (← a.getArrVal? 0)) (← expr (← a.getArrVal? 1)) (← expr (← a.getArrVal? 2))
  if let some a := mem j "say" then return .say (← expr a)
  if let some a := mem j "load" then return .load (← a.getNat?)
  if let some a := mem j "await" then return .await (← expr a)
  if let some a := mem j "call" then return .call (← fn (← a.getStr?))
  if (mem j "rune").isSome then return .pending
  return .lit (← val j)

/-- A list of nodes, in order. -/
def seqT : List (T Val) → T Val
  | [] => .nil
  | [t] => t
  | t :: ts => .seq t (seqT ts)

/-- A statement of a script. -/
def stmt (j : Json) : Except String (Stmt Val) := do
  pure ((← j.getArrVal? 0).getNat?.toOption, ← expr (← j.getArrVal? 1))

mutual
/-- A node. -/
partial def node (j : Json) : Except String (T Val) := do
  if let some s := mem j "text" then return .text (← s.getStr?)
  if let some e := mem j "expr" then return .expr (← expr e)
  if let some tag := mem j "el" then
    let attr ← match mem j "attr" with
      | some a => do pure (some (← (← a.getArrVal? 0).getStr?, ← expr (← a.getArrVal? 1)))
      | none => pure none
    return .el (← tag.getStr?) attr (← nodes j "kids")
  if let some e := mem j "if" then return .ifb (← expr e) (← nodes j "then") (← nodes j "else")
  if let some e := mem j "each" then return .each (← expr e) (← j.getObjValAs? Nat "as") (← nodes j "kids")
  if let some e := mem j "await" then
    return .await (← expr e) (← nodes j "pending") (← j.getObjValAs? Nat "as") (← nodes j "then")
  if let some x := mem j "comp" then
    let script ← match mem j "script" with
      | some s => do (← s.getArr?).toList.mapM stmt
      | none => pure []
    return .comp (← x.getNat?) (← expr (← j.getObjVal? "prop")) script (← nodes j "kids")
  if (mem j "boundary").isSome then
    let (x, f) ← match mem j "failed" with
      | some f => do pure (← (← f.getArrVal? 0).getNat?, seqT (← (← (← f.getArrVal? 1).getArr?).toList.mapM node))
      | none => pure (0, .nil)
    return .boundary (mem j "failed").isSome x f (mem j "pending").isSome (← nodes j "pending") (← nodes j "boundary")
  throw s!"unknown node {j.compress}"

/-- The nodes of a member, none without it. -/
partial def nodes (j : Json) (k : String) : Except String (T Val) := do
  match mem j k with
  | some l => return seqT (← (← l.getArr?).toList.mapM node)
  | none => return .nil
end

/-- The option `transformError`. -/
def transform (j : Json) : Option (Val → Except Val Val) :=
  match (mem j "transform").bind (·.getStr?.toOption) with
  | some "value" => some fun e => .ok (.str ("T" ++ e.text))
  | some "throw" => some fun e => .error (.str ("X" ++ e.text))
  | _ => none

/-- An input. -/
def input (ps : Array (T Val)) (j : Json) : Except String (In Val) := do
  let prog (n : Json) : Except String (T Val) := do
    match ps[← n.getNat?]? with
    | some t => pure t
    | none => throw "unknown program"
  if let some n := mem j "read" then return .read (← prog n) (transform j)
  if let some n := mem j "await" then return .await (← prog n) (transform j)
  if let some a := mem j "settle" then return .settle (← (← a.getArrVal? 0).getNat?) (.ok (← val (← a.getArrVal? 1)))
  if let some a := mem j "reject" then return .settle (← (← a.getArrVal? 0).getNat?) (.error (← val (← a.getArrVal? 1)))
  return .outside

/-- The name of a signal. -/
def sigName : Sig → String
  | .render i => s!"r{i}"
  | .outside k => s!"o{k}"

/-- An entry of the log. -/
def entry : Ev Val → Json
  | .say i v => .arr #["say", .num i, .str v.text]
  | .load i p => .arr #["load", .num i, .num p]
  | .signal i s b => .arr #["signal", match i with | some i => .num i | none => .null, .str (sigName s), .bool b]
  | .ended i (.ok r) => .arr #["ended", .num i, .str r.body]
  | .ended i (.error (.user e)) => .arr #["failed", .num i, .str e.text]
  | .ended i (.error (.svelte c)) => .arr #["failed", .num i, .str c]

/-- The signals that calls have returned, in the order of the calls, and whether they are aborted now. -/
def signals (w : W Val) : List Json :=
  let seen := w.log.filterMap fun
    | .signal _ s _ => some s
    | _ => none
  (seen.foldl (fun l s => if l.contains s then l else l ++ [s]) []).map fun s =>
    let b := match s with
      | .render i => ((w.rds[i]?).map (·.aborted)).getD false
      | .outside k => (w.outside[k]?).getD false
    .arr #[.str (sigName s), .bool b]

/-- The steps of the output. -/
def steps (w : W Val) : List (In Val) → List Json
  | [] => []
  | x :: xs =>
    let w' := step host w x
    .mkObj [("log", .arr ((w'.log.drop w.log.length).map entry).toArray), ("signals", .arr (signals w').toArray)] :: steps w' xs

/-- `pkg-08-async-09`: reads and awaited renders of programs on a server (async.ssr.sync-invalid,
    async.ssr.sync-independent-step, async.ssr.sync-pending, async.ssr.effect-pending, async.ssr.error-failed,
    async.ssr.error-rejects, async.ssr.abort-signal, async.ssr.abort-signal-outside-render, async.fork.server). -/
def command : SvelteCore.Command where
  name := "pkg-08-async-09"
  summary := "server rendering: reading and awaiting render results, rejections, abort signals, fork (Annex D.7, package 08-async-09)"
  run j := do
    let ps ← (← (← j.getObjVal? "programs").getArr?).mapM node
    let is ← (← (← j.getObjVal? "inputs").getArr?).toList.mapM (input ps)
    pure (.mkObj [("steps", .arr (steps {} is).toArray)])

end SvelteSSR.Pkg08Async09.Cmd
