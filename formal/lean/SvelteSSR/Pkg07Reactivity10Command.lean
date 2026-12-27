/-
  Annex D.7 (SvelteSSR), package 07-reactivity-10: the subcommand `pkg-07-reactivity-10` of `svelte-model`. It runs `react`
  (`Pkg07Reactivity10.lean`), whose states are states of `run`, the definition of the theorems (`react_run`).

  Input: { "hosts": n, "inputs": [input, ...] }

    input = { "code": e } | { "settle": [p, e] } | { "reject": [p, e] }       (e a literal)
    e     = null | number | string | [operation, argument, ...]:
            ["host", p], ["var", x], ["set", x, e], ["seq", e, ...], ["add", e, e], ["say", e], ["aborted", e], ["throw", e],
            ["catch", e, x, e], ["flushSync"], ["untrack", e], ["tick"], ["settled"], ["signal"],
            ["render", component, e], ["start", component, e] (the second argument is the code of the onDestroy callback, or
            null), ["then", e, x, e]
    component = { "script": [e | { "await": e, "as": x }, ...], "kids": [node, ...] }
    node  = { "expr": e } | { "await": e, "as": x, "then": e } | { "comp": component }
          | { "boundary": [node, ...], "as": x, "failed": [node, ...] }

  Output: { "steps": [{ "log": [entry, ...], "signals": [aborted, ...] }, ...] }, one step for each input: what the programs did, and
  the signals that exist (a signal is its number: the order in which they were first returned).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Pkg07Reactivity10

namespace SvelteSSR.Pkg07Reactivity10.Cmd

open Lean SvelteSSR.Pkg07Reactivity10

def mem (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- A literal. -/
def lit : Json → Except String Val
  | .null => .ok .undef
  | .num n => do .ok (.num (← (Json.num n).getInt?))
  | .str s => .ok (.str s)
  | .bool b => .ok (.bool b)
  | j => .error s!"not a literal: {j.compress}"

/-- `a; b; …`. -/
def seqs : List Exp → Exp
  | [] => .lit .undef
  | [e] => e
  | e :: es => .seq e (seqs es)

mutual
/-- An expression. -/
partial def exp (j : Json) : Except String Exp := do
  match j with
  | .arr a =>
    let at' (i : Nat) : Except String Json := j.getArrVal? i
    let e (i : Nat) : Except String Exp := do exp (← at' i)
    let nat (i : Nat) : Except String Nat := do (← at' i).getNat?
    match ← (← at' 0).getStr? with
    | "host" => return .lit (.promise (← nat 1))
    | "var" => return .var (← nat 1)
    | "set" => return .set (← nat 1) (← e 2)
    | "seq" => return seqs (← (a.toList.drop 1).mapM exp)
    | "add" => return .add (← e 1) (← e 2)
    | "say" => return .say (← e 1)
    | "aborted" => return .aborted (← e 1)
    | "throw" => return .throw (← e 1)
    | "catch" => return .tryCatch (← e 1) (← nat 2) (← e 3)
    | "flushSync" => return .flushSync
    | "untrack" => return .untrack (← e 1)
    | "tick" => return .tick
    | "settled" => return .settled
    | "signal" => return .getAbortSignal
    | "render" => return .render (← component (← at' 1)) (← e 2)
    | "start" => return .start (← component (← at' 1)) (← e 2)
    | "then" => return .react false (← e 1) (← nat 2) (← e 3)
    | op => throw s!"unknown operation {op}"
  | j => return .lit (← lit j)

/-- The code of a component: its script up to the first `await`, with the rest waiting, and then its template. -/
partial def component (j : Json) : Except String Exp := do
  return .seq (← script (← (← j.getObjVal? "script").getArr?).toList) (← nodes j "kids")

partial def script : List Json → Except String Exp
  | [] => return .lit .undef
  | j :: js => do
    match mem j "await" with
    | some p => return .react true (← exp p) (← j.getObjValAs? Nat "as") (← script js)
    | none => return .seq (← exp j) (← script js)

partial def nodes (j : Json) (k : String) : Except String Exp := do
  match mem j k with
  | none => return .lit .undef
  | some l => return seqs (← (← l.getArr?).toList.mapM node)

partial def node (j : Json) : Except String Exp := do
  if let some e := mem j "expr" then return ← exp e
  if let some p := mem j "await" then
    return .react true (← exp p) (← j.getObjValAs? Nat "as") (← exp (← j.getObjVal? "then"))
  if let some c := mem j "comp" then return .comp (← component c)
  if (mem j "boundary").isSome then
    return .boundary (← nodes j "boundary") (← j.getObjValAs? Nat "as") (← nodes j "failed")
  throw s!"unknown node {j.compress}"
end

def input (j : Json) : Except String In := do
  if let some e := mem j "code" then return .code (← exp e)
  if let some a := mem j "settle" then return .settle (← (← a.getArrVal? 0).getNat?) (.ok (← lit (← a.getArrVal? 1)))
  if let some a := mem j "reject" then return .settle (← (← a.getArrVal? 0).getNat?) (.error (← lit (← a.getArrVal? 1)))
  throw s!"unknown input {j.compress}"

def Val.show : Val → String
  | .undef => "undefined"
  | .bool b => toString b
  | .num n => toString n
  | .str s => s
  | .signal n => s!"signal {n}"
  | .promise _ => "promise"

def exportName : Export → String
  | .flushSync => "flushSync"
  | .untrack => "untrack"
  | .tick => "tick"
  | .settled => "settled"
  | .getAbortSignal => "getAbortSignal"

/-- An entry of the log. The end of a rendering is seen in the signals. -/
def entry : Ev → Option Json
  | .say _ v => some (.arr #["say", .str (Val.show v)])
  | .call f _ (.ok (.signal n)) b => some (.arr #[.str (exportName f), .str (Val.show (.signal n)), .bool b])
  | .call f _ (.ok v) _ => some (.arr #[.str (exportName f), .str (Val.show v)])
  | .call f _ (.error e) _ => some (.arr #[.str (exportName f), "throws", .str (Val.show e)])
  | .ended _ => none

/-- The steps of the output. -/
def steps (s : St) : List In → List Json
  | [] => []
  | i :: is =>
    let t := react .reference 1000 s i
    .mkObj [("log", .arr ((t.log.drop s.log.length).filterMap entry).toArray), ("signals", .arr (t.signals.map Json.bool).toArray)] ::
      steps t is

/-- `pkg-07-reactivity-10`: `flushSync`, `untrack`, `tick`, `settled` and `getAbortSignal` on a server
    (reactivity.server.flushsync, reactivity.server.untrack, reactivity.server.tick, reactivity.server.settled,
    reactivity.server.abort-signal). -/
def command : SvelteCore.Command where
  name := "pkg-07-reactivity-10"
  summary := "the scheduling functions and getAbortSignal() of svelte on the server (Annex D.7, package 07-reactivity-10)"
  run j := do
    let is ← (← (← j.getObjVal? "inputs").getArr?).toList.mapM input
    pure (.mkObj [("steps", .arr (steps { promises := List.replicate (← j.getObjValAs? Nat "hosts") none } is).toArray)])

end SvelteSSR.Pkg07Reactivity10.Cmd
