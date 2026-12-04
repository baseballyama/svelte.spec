/-
  Annex D.12 (SvelteElements), area "r1920b-opts": the subcommand `elements-opts` of
  `svelte-model` (sec-annex-d-core-executable, sec-annex-d-elements-r1920b-opts).

  Input `{ "kind": "host", "ops": [op, ...] }` runs `prun` of `R1920BOpts.lean` on an element of a
  class without props (the component and the oracle of `CEIntCommand.lean`), with op one of
    { "op": "connect" } | { "op": "disconnect" } | { "op": "settle" }
    { "op": "add", "t": t, "l": l, "c": capture, "once": b, "passive": b, "sig": k? }
    { "op": "remove", "t": t, "l": l, "c": capture }
    { "op": "abort", "k": k }
    { "op": "dom", "t": t, "cn": cancelable, "acts": { "<l>": act, ... } }
    { "op": "comp", "t": t }
  where act is { "prevent": b, "stop": b, "stopImm": b, "ops": [{ "op": "add" | "remove", "t", "l", "c" }] }
  (missing fields are false or empty). Output: { "results": [{ "calls": [l, ...], "ret": b }, ...] }
  for each `dom` and `comp` (`ret` is the return value of `dispatchEvent`, true for `comp`).

  Input `{ "kind": "action", "at": t, "p": passive, "ops": [op, ...] }` runs `arun` of
  `R1920BOptsAction.lean`, with op one of `add` and `remove` (user listeners, as above but without
  `sig`), { "op": "create", "h": h }, { "op": "rerun", "h": h }, { "op": "destroy" } and `dom` (acts
  keyed by user listener or handler). Output: for each `dom`, the calls (a user listener `l` as `l`,
  the action's listener as its current handler `h`) and `ret`.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteElements.CEIntCommand
import SvelteElements.R1920BOptsAction

namespace SvelteElements.R1920BOpts.Cmd

open Lean SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.CE.R1920BOpts SvelteElements.Concrete SvelteElements.CEInt.Cmd

def nopOf (j : Json) : Except String NOp := do
  let t ← j.getObjValAs? String "t"
  let l ← j.getObjValAs? Nat "l"
  let c := (j.getObjValAs? Bool "c").toOption.getD false
  match ← j.getObjValAs? String "op" with
  | "add" => pure (.add t l c)
  | "remove" => pure (.remove t l c)
  | o => throw s!"unknown listener op {o}"

def actOf (j : Json) : Except String Act := do
  let b (k : String) := (j.getObjValAs? Bool k).toOption.getD false
  let ops ← match j.getObjValAs? (List Json) "ops" with
    | .ok l => l.mapM nopOf
    | .error _ => pure []
  pure { prevent := b "prevent", stop := b "stop", stopImm := b "stopImm", ops }

/-- The acts of a DOM event, by callback (a missing callback does nothing). -/
def actsOf (j : Json) : Except String (Nat → Act) := do
  let pairs ← match j.getObjVal? "acts" with
    | .ok (.obj kvs) => kvs.toList.mapM fun (k, v) => do
        let n ← match k.toNat? with
          | some n => pure n
          | none => throw s!"bad callback {k}"
        pure (n, ← actOf v)
    | _ => pure []
  pure fun l => (pairs.lookup l).getD {}

def resJ (calls : List Nat) (ret : Bool) : Json :=
  Json.mkObj [("calls", Json.arr (calls.map fun (n : Nat) => Json.num (n : JsonNumber)).toArray),
    ("ret", Json.bool ret)]

def step1 (s : PHost Val) (o : POp Val) : Except String (PHost Val × List R1920B.OEv × PRes) :=
  match pstep comp0 oracle [] false s o with
  | .ok r => .ok r
  | .error e => .error ("exception " ++ e.show)

def settle : Nat → PHost Val → Except String (PHost Val)
  | 0, s => pure s
  | k + 1, s =>
    if s.x.h.queue.isEmpty then pure s
    else do settle k (← step1 s (.op .microtask)).1

def runHost (ops : List Json) : Except String (List Json) := do
  let rec go (s : PHost Val) : List Json → Except String (List Json)
    | [] => pure []
    | o :: os => do
      let t := (o.getObjValAs? String "t").toOption.getD ""
      let l := (o.getObjValAs? Nat "l").toOption.getD 0
      let c := (o.getObjValAs? Bool "c").toOption.getD false
      match ← o.getObjValAs? String "op" with
      | "connect" => go (← step1 s (.op .connect)).1 os
      | "disconnect" => go (← step1 s (.op .disconnect)).1 os
      | "settle" => go (← settle (2 * s.x.h.queue.length + 4) s) os
      | "add" =>
        let once := (o.getObjValAs? Bool "once").toOption.getD false
        let p := (o.getObjValAs? Bool "passive").toOption.getD false
        let sig := (o.getObjValAs? Nat "sig").toOption
        go (← step1 s (.addOpts t l c once p sig)).1 os
      | "remove" => go (← step1 s (.op (.remove t l c))).1 os
      | "abort" => go (← step1 s (.abort ((o.getObjValAs? Nat "k").toOption.getD 0))).1 os
      | "dom" =>
        let cn := (o.getObjValAs? Bool "cn").toOption.getD false
        let r ← step1 s (.domFire t cn (← actsOf o))
        return resJ r.2.2.1 r.2.2.2 :: (← go r.1 os)
      | "comp" =>
        let r ← step1 s (.compFire t)
        return resJ r.2.2.1 r.2.2.2 :: (← go r.1 os)
      | other => throw s!"unknown op {other}"
  go (PHost.new .absent false) ops

def runAction (at_ : String) (p : Bool) (ops : List Json) : Except String (List Json) := do
  let rec go (s : AEl) : List Json → Except String (List Json)
    | [] => pure []
    | o :: os => do
      let t := (o.getObjValAs? String "t").toOption.getD ""
      let l := (o.getObjValAs? Nat "l").toOption.getD 0
      let c := (o.getObjValAs? Bool "c").toOption.getD false
      let h := (o.getObjValAs? Nat "h").toOption.getD 0
      let run1 (op : AOp) : Except String (AEl × List Nat × Bool) :=
        match astep (V := Unit) at_ p s op with
        | .ok r => .ok r
        | .error _ => .error "exception"
      match ← o.getObjValAs? String "op" with
      | "add" =>
        let once := (o.getObjValAs? Bool "once").toOption.getD false
        let q := (o.getObjValAs? Bool "passive").toOption.getD false
        go (← run1 (.add t l c once q)).1 os
      | "remove" => go (← run1 (.remove t l c)).1 os
      | "create" => go (← run1 (.create h)).1 os
      | "rerun" => go (← run1 (.rerun h)).1 os
      | "destroy" => go (← run1 .destroy).1 os
      | "dom" =>
        let cn := (o.getObjValAs? Bool "cn").toOption.getD false
        let r ← run1 (.dom t cn (← actsOf o))
        let dec (n : Nat) : Nat :=
          if n % 2 = 0 then n / 2 else match s.cur with
            | some (w, hh) => if n = w then hh else n
            | none => n
        return resJ (r.2.1.map dec) r.2.2 :: (← go r.1 os)
      | other => throw s!"unknown op {other}"
  go AEl.empty ops

def run (j : Json) : Except String Json := do
  let ops ← j.getObjValAs? (List Json) "ops"
  let out ← match (j.getObjValAs? String "kind").toOption.getD "host" with
    | "action" =>
      runAction ((j.getObjValAs? String "at").toOption.getD "") ((j.getObjValAs? Bool "p").toOption.getD false) ops
    | _ => runHost ops
  return Json.mkObj [("results", Json.arr out.toArray)]

/-- The subcommand `elements-opts` (sec-annex-d-elements-r1920b-opts). -/
def elementsOpts : SvelteCore.Command where
  name := "elements-opts"
  summary := "DOM listener options (capture, once, passive, signal), aborts, listeners that stop the event or add and remove listeners on a custom element host, and the passive and nonpassive actions of svelte/legacy (SvelteElements/R1920BOpts*.lean), sec-annex-d-elements-r1920b-opts"
  run := run

end SvelteElements.R1920BOpts.Cmd
