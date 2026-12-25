/-
  Annex D.6 (SvelteRender): the subcommand `special-elements` of `svelte-model` (sec-annex-d-core-executable):
  the listeners, actions, attachments and `bind:this` of `svelte:window`, `svelte:document` and `svelte:body`
  of component instances (`SvelteRender/Pkg16SpecialElements04.lean`). The steps are the operations of `step`.

  Input (JSON): { "top": [node, ...], "steps": [<step>, ...] }; `top` are the document element and the body.
  A step is an array whose first element is its kind:
  * operations of the page: ["create"], ["insert", node, parent], ["remove", node], ["root", node] (a mount
    target), ["attr", node, name, <expression>], ["listen", node, type, capture, <function>];
  * ["body", node], ["set", variable, <value>], ["flush"], ["destroy", instance];
  * ["mount", [[host, [<item>, ...]], ...]]: a new instance; host is "window", "document" or "body"; an
    <item> is ["event", name, <expression>], ["action", variable, variable | null],
    ["attach", <expression>], ["bindThis", variable], ["class", name, <directive value>] or
    ["style", name, <directive value>]; a <directive value> is an <expression>, or { "call": <function> }, a
    call of the function;
  * with a result: ["dispatch", node, type, bubbles], ["log"], ["value", variable].
  An <expression> is a <function> or the number of a variable. A <value> is null, a Boolean, a String,
  { "undefined": true } or a <function>: { "name": string, "stop"?: bool, "imm"?: bool, "throws"?: bool,
  "cleanup"?: string }; `cleanup` is the name of the function that a call of an action or attachment returns
  to be called at its teardown.

  Output: { "results": [...] }. For a dispatch, the calls in order: [[name, this, [argument, ...], node of the
  listener, capture], ...]. For "log", the calls of actions, attachments and cleanup functions since the last
  "log": [[name, [argument, ...]], ...], where a cleanup function has null instead of its arguments. For
  "value", the value. A node is { "node": number }.
-/
import SvelteCore.Command
import SvelteRender.Pkg12Events03Command
import SvelteRender.Pkg16SpecialElements04

namespace SvelteRender.Pkg16SpecialElements04.Cmd

open Lean SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02 SvelteRender.Pkg12Events03
open SvelteRender.Pkg12Events02.Cmd (Fn fnOf)

/-- A function of user code: that of `event-page`, with the name of the cleanup function that it returns. -/
structure Func where
  fn : Fn
  cleanup : Option String := none
  deriving DecidableEq

/-- The cleanup function that a call returns (the parameter `ret` of `step`). -/
def ret (u : Func) (_ : List (JS Func)) : Option Func :=
  u.cleanup.map fun n => ⟨⟨n, {}, false⟩, none⟩

/-- A function from its JSON form. -/
def funcOf (j : Json) : Except String Func := do
  return ⟨← fnOf j, match j.getObjVal? "cleanup" with
    | .ok (.str s) => some s
    | _ => none⟩

/-- A value from its JSON form. -/
def valueOf : Json → Except String (JS Func)
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .str s => .ok (.str s)
  | j => match j.getObjVal? "undefined" with
    | .ok _ => .ok .undef
    | .error _ => .fn <$> funcOf j

/-- An expression from its JSON form. -/
def exprOf (j : Json) : Except String (HExpr Func) := match j.getNat? with
  | .ok n => .ok (.expr n)
  | .error _ => .func <$> funcOf j

/-- The value of a `class:` or `style:` directive from its JSON form. -/
def dirValOf (j : Json) : Except String (DirVal Func) := match j.getObjVal? "call" with
  | .ok f => .call <$> funcOf f
  | .error _ => .value <$> exprOf j

/-- The JSON form of a value. -/
def jsJson : JS Func → Json
  | .undef => Json.mkObj [("undefined", true)]
  | .null => .null
  | .bool b => .bool b
  | .str s => .str s
  | .fn u => Json.mkObj [("name", u.fn.name)]
  | .node n => Json.mkObj [("node", toJson n)]

/-- The JSON form of the this value or an argument of a handler. -/
def jvJson : JV → Json
  | .node n => Json.mkObj [("node", toJson n)]
  | .event => "event"
  | .undef => Json.mkObj [("undefined", true)]

/-- An item of a start tag from its JSON form. -/
def itemOf (j : Json) : Except String (SpItem Func) := do
  match (← j.getArr?).toList with
  | [.str "event", .str n, e] => return .event n (← exprOf e)
  | [.str "action", a, .null] => return .action (← a.getNat?) none
  | [.str "action", a, b] => return .action (← a.getNat?) (some (← b.getNat?))
  | [.str "attach", e] => return .attach (← exprOf e)
  | [.str "bindThis", x] => return .bindThis (← x.getNat?)
  | [.str "class", .str n, e] => return .classDir n (← dirValOf e)
  | [.str "style", .str n, e] => return .styleDir n (← dirValOf e)
  | _ => throw s!"bad item {j.compress}"

/-- An element from its JSON form. -/
def hostOf (j : Json) : Except String (Host × List (SpItem Func)) := do
  match (← j.getArr?).toList with
  | [.str h, items] =>
    let t ← match h with
      | "window" => pure Host.window
      | "document" => pure Host.document
      | "body" => pure Host.body
      | _ => throw s!"bad host {h}"
    return (t, ← (← items.getArr?).toList.mapM itemOf)
  | _ => throw s!"bad element {j.compress}"

/-- The state of a run: the world, how much of its log was shown, and the results. -/
structure RSt where
  W : World Func := World.init
  shown : Nat := 0
  out : List Json := []

/-- One step of the input (`step`, `World.fire`). -/
def runStep (top : List Nat) (s : RSt) (j : Json) : Except String RSt := do
  let a ← j.getArr?
  let at' (i : Nat) : Except String Json := match a[i]? with
    | some x => pure x
    | none => throw s!"missing part {i}: {j.compress}"
  let nat (i : Nat) := do (← at' i).getNat?
  let str (i : Nat) := do (← at' i).getStr?
  let bool (i : Nat) := do (← at' i).getBool?
  let op (o : Op Func) : Except String RSt := pure { s with W := step ret s.W o }
  match ← str 0 with
  | "create" => op (.page .create)
  | "insert" => op (.page (.insert (← nat 1) (← nat 2)))
  | "remove" => op (.page (.remove (← nat 1)))
  | "root" => op (.page (.mount (← nat 1)))
  | "attr" => op (.page (.attr (← nat 1) (← str 2) (← exprOf (← at' 3))))
  | "listen" => op (.page (.listen (← nat 1) (← str 2) (← bool 3) none (← funcOf (← at' 4))))
  | "body" => op (.body (← nat 1))
  | "set" => op (.set (← nat 1) (← valueOf (← at' 2)))
  | "flush" => op .flush
  | "destroy" => op (.destroy (← nat 1))
  | "mount" => op (.mount (← (← (← at' 1).getArr?).toList.mapM hostOf))
  | "dispatch" =>
    let r := s.W.fire ⟨⟨fun u => u.fn.eff, fun u => u.fn.prevents⟩, top, ← str 2, false, ← bool 3, true, ← nat 1⟩
    let calls := r.calls.map fun o => Json.arr
      #[o.fn.fn.name, jvJson o.this, Json.arr (o.args.map jvJson).toArray, toJson o.at_, toJson o.capture]
    return { s with out := s.out ++ [Json.arr calls.toArray] }
  | "log" =>
    let calls := (s.W.log.drop s.shown).map fun p => match p.2 with
      | .called u args => Json.arr #[u.fn.name, Json.arr (args.map jsJson).toArray]
      | .cleaned u => Json.arr #[u.fn.name, .null]
    return { s with shown := s.W.log.length, out := s.out ++ [Json.arr calls.toArray] }
  | "value" => return { s with out := s.out ++ [jsJson (s.W.vals (← nat 1))] }
  | k => throw s!"unknown step {k}"

/-- `special-elements` (sec-annex-d-core-executable). -/
def command : SvelteCore.Command where
  name := "special-elements"
  summary := "listeners, actions, attachments and bind:this of svelte:window, svelte:document, svelte:body"
  run j := do
    let top ← (← (← j.getObjVal? "top").getArr?).toList.mapM (·.getNat?)
    let s ← (← (← j.getObjVal? "steps").getArr?).toList.foldlM (runStep top) {}
    return Json.mkObj [("results", Json.arr s.out.toArray)]

end SvelteRender.Pkg16SpecialElements04.Cmd
