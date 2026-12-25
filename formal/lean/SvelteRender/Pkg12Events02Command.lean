/-
  Annex D.6 (SvelteRender): the subcommand `event-page` of `svelte-model` (sec-annex-d-core-executable):
  what the functions of user code receive when events are dispatched on a page whose listeners were added
  by event attributes, spread attributes, `on` and `addEventListener` (`SvelteRender/Pkg12Events02.lean`).

  Input (JSON): { "top": [node, ...], "steps": [<step>, ...] }; `top` are the document element and the
  body. A step is an array whose first element is its kind. Operations (`POp`): ["create"],
  ["attachShadow", host, closed], ["insert", node, parent], ["remove", node], ["disable", node, bool],
  ["register", type], ["mount", node], ["unmount", node], ["attr", node, name, <expression>],
  ["special", node, name, <expression>], ["spread", node, key, <value>],
  ["on", node, type, capture, passive, <function>], ["listen", node, type, capture, passive, <function>]
  with `passive` a boolean or null for an absent option.
  ["set", number, <value>]: the value of a handler expression from now on.
  A dispatch: ["dispatch", node, type, composed, bubbles, cancelable], of a new Event object.
  An <expression> is a <function> or the number of a handler expression that is not a function expression;
  a <value> is null (undefined or null), "other" (not callable), or a <function>, which is
  { "name": string, "stop": bool, "imm": bool, "throws": bool, "prevent": bool }, the flags optional.
  The nodes are numbered in the order of `create` and `attachShadow` from 2; 0 is the document, 1 the
  Window.

  Output: { "dispatches": [{ "calls": [[name, this, [argument, ...]], ...], "defaultPrevented": bool },
  ...] }: `this` is the number of a node or "undefined", an argument "event", a number or "undefined".
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteCore.Command
import SvelteRender.Pkg12Events02Calls

namespace SvelteRender.Pkg12Events02.Cmd

open Lean SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02

/-- A function of user code of the generated tests: its name in the log and what it does. -/
structure Fn where
  name : String
  eff : Eff
  prevents : Bool

/-- The state of a run: the page, the values of the handler expressions, the results. -/
structure RSt where
  page : Page Fn := Page.init
  values : List (Nat × Val Fn) := []
  out : List Json := []

/-- A function from its JSON form. -/
def fnOf (j : Json) : Except String Fn := do
  let flag (k : String) : Bool := match j.getObjVal? k with
    | .ok (.bool b) => b
    | _ => false
  return ⟨← (← j.getObjVal? "name").getStr?,
    { stop := flag "stop", imm := flag "imm", throws := flag "throws" }, flag "prevent"⟩

/-- A value from its JSON form. -/
def valOf : Json → Except String (Val Fn)
  | .null => .ok .nullish
  | .str "other" => .ok .other
  | j => .fn <$> fnOf j

/-- A handler expression from its JSON form (sec-createhandlerfunction). -/
def exprOf (j : Json) : Except String (HExpr Fn) := match j.getNat? with
  | .ok n => .ok (.expr n)
  | .error _ => .func <$> fnOf j

/-- The JSON form of a value of JavaScript. -/
def jvJson : JV → Json
  | .node n => toJson n
  | .event => "event"
  | .undef => "undefined"

/-- One step of the input (`pstep`, `Page.run`). -/
def runStep (top : List Nat) (st : RSt) (j : Json) : Except String RSt := do
  let a ← j.getArr?
  let at' (i : Nat) : Except String Json := match a[i]? with
    | some x => pure x
    | none => throw s!"missing part {i}: {j.compress}"
  let nat (i : Nat) := do (← at' i).getNat?
  let str (i : Nat) := do (← at' i).getStr?
  let bool (i : Nat) := do (← at' i).getBool?
  let opt (i : Nat) : Except String (Option Bool) := do match ← at' i with
    | .null => pure none
    | x => some <$> x.getBool?
  let op (o : POp Fn) : Except String RSt := pure { st with page := pstep st.page o }
  match ← str 0 with
  | "create" => op .create
  | "attachShadow" => op (.attachShadow (← nat 1) (← bool 2))
  | "insert" => op (.insert (← nat 1) (← nat 2))
  | "remove" => op (.remove (← nat 1))
  | "disable" => op (.disable (← nat 1) (← bool 2))
  | "register" => op (.register (← str 1))
  | "mount" => op (.mount (← nat 1))
  | "unmount" => op (.unmount (← nat 1))
  | "attr" => op (.attr (← nat 1) (← str 2) (← exprOf (← at' 3)))
  | "special" => op (.special (← nat 1) (← str 2) (← exprOf (← at' 3)))
  | "spread" => op (.spread (← nat 1) (← str 2) (← valOf (← at' 3)))
  | "on" => op (.on (← nat 1) (← str 2) (← bool 3) (← opt 4) (← fnOf (← at' 5)))
  | "listen" => op (.listen (← nat 1) (← str 2) (← bool 3) (← opt 4) (← fnOf (← at' 5)))
  | "set" => return { st with values := (← nat 1, ← valOf (← at' 2)) :: st.values }
  | "dispatch" =>
    let F : Fns Fn := ⟨fun e => (st.values.lookup e).getD .nullish, Fn.eff, Fn.prevents⟩
    let r := st.page.run F top (← str 2) (← bool 3) (← bool 4) (← bool 5) (← nat 1) {}
    let calls := r.calls.map fun o =>
      Json.arr #[o.fn.name, jvJson o.this, Json.arr (o.args.map jvJson).toArray]
    return { st with out := st.out ++ [Json.mkObj
      [("calls", Json.arr calls.toArray), ("defaultPrevented", toJson r.canceled)]] }
  | k => throw s!"unknown step {k}"

/-- `event-page` (sec-annex-d-core-executable). -/
def eventPage : SvelteCore.Command where
  name := "event-page"
  summary := "the calls, this values, arguments and passive listeners of events on a page"
  run j := do
    let top ← (← (← j.getObjVal? "top").getArr?).toList.mapM (·.getNat?)
    let st ← (← (← j.getObjVal? "steps").getArr?).toList.foldlM (runStep top) {}
    return Json.mkObj [("dispatches", Json.arr st.out.toArray)]

end SvelteRender.Pkg12Events02.Cmd
