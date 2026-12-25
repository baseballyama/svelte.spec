/-
  Annex D.6 (SvelteRender): the subcommand `event-elements` of `svelte-model` (sec-annex-d-core-executable):
  which functions of user code are called when events are dispatched on a page of elements with event
  attributes and spread attributes, and what is set on the elements (`SvelteRender/Pkg12Events03.lean`).

  Input (JSON): { "top": [node, ...], "steps": [<step>, ...] }; `top` are the document element and the
  body. A step is an array whose first element is its kind. The operations of `event-page` on the tree and of
  user code: ["create"], ["attachShadow", host, closed], ["insert", node, parent], ["remove", node],
  ["disable", node, bool], ["mount", node], ["unmount", node], ["special", node, name, <expression>],
  ["on", node, type, capture, passive, <function>], ["listen", node, type, capture, passive, <function>].
  ["element", { "name": string, "foreign": bool, "setters": [string, ...] }, dynamic, [<item>, ...]]:
  creates an element, which is a new node; `dynamic` tells that it is a `svelte:element`. An <item> is
  ["text", name, <value>], ["expr", name, <expression>] or ["spread", [[key, <expression>], ...]].
  ["set", number, <value>]: the value of an expression from now on. ["update", node]: the render effect of
  the attributes of an element runs.
  An <expression> is a <function> or the number of an expression; a <value> is null, a Boolean, a String,
  { "undefined": true } or a <function>, as in `event-page`.
  Results: ["dispatch", node, type, composed, bubbles, cancelable] of a new Event object, and
  ["dom", node].

  Output: { "results": [...] }: for a dispatch the names of the functions called, in order, each with the
  node of the listener that called it and whether in the capture phase, [[name, node, bool], ...]; for
  "dom" { "attributes": [[name, value], ...], "properties": [[name, value], ...] }, the content attributes
  and the properties that the runtime set.
-/
import SvelteCore.Command
import SvelteRender.Pkg12Events02Command
import SvelteRender.Pkg12Events03

namespace SvelteRender.Pkg12Events03.Cmd

open Lean SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02
open SvelteRender.Pkg12Events02.Cmd (Fn fnOf)

deriving instance DecidableEq for Eff
deriving instance DecidableEq for Fn

/-- The state of a run: the page of elements and the results. -/
structure RSt where
  st : ES Fn := ES.init
  out : List Json := []

/-- A value from its JSON form. -/
def valueOf : Json → Except String (AV Fn)
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .str s => .ok (.str s)
  | j => match j.getObjVal? "undefined" with
    | .ok _ => .ok .undef
    | .error _ => .fn <$> fnOf j

/-- An expression from its JSON form. -/
def exprOf (j : Json) : Except String (HExpr Fn) := match j.getNat? with
  | .ok n => .ok (.expr n)
  | .error _ => .func <$> fnOf j

/-- An item of a start tag from its JSON form. -/
def itemOf (j : Json) : Except String (Item Fn) := do
  match (← j.getArr?).toList with
  | [.str "text", .str n, v] => return .text n (← valueOf v)
  | [.str "expr", .str n, e] => return .expr n (← exprOf e)
  | [.str "spread", ps] =>
    let ps ← (← ps.getArr?).toList.mapM fun p => do
      match (← p.getArr?).toList with
      | [.str k, e] => return (k, ← exprOf e)
      | _ => throw s!"bad property {p.compress}"
    return .spread ps
  | _ => throw s!"bad item {j.compress}"

/-- An element from its JSON form. -/
def kindOf (j : Json) : Except String Kind := do
  return ⟨← (← j.getObjVal? "name").getStr?, ← (← j.getObjVal? "foreign").getBool?,
    ← (← (← j.getObjVal? "setters").getArr?).toList.mapM (·.getStr?)⟩

/-- A value as it is read back from an element: `setAttribute` converts it to a String. -/
def show' : AV Fn → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => toString b
  | .str s => s
  | .fn u => u.name

/-- The entries of `f` for the names `ns`, each once. -/
def entries (f : String → Option (AV Fn)) (ns : List String) : Json :=
  Json.arr ((ns.eraseDups.filterMap fun n => (f n).map fun v => Json.arr #[n, show' v]).toArray)

/-- One step of the input (`estep`, `ES.run`). -/
def runStep (top : List Nat) (s : RSt) (j : Json) : Except String RSt := do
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
  let op (o : EOp Fn) : Except String RSt := pure { s with st := estep s.st o }
  match ← str 0 with
  | "create" => op (.other .create)
  | "attachShadow" => op (.other (.attachShadow (← nat 1) (← bool 2)))
  | "insert" => op (.other (.insert (← nat 1) (← nat 2)))
  | "remove" => op (.other (.remove (← nat 1)))
  | "disable" => op (.other (.disable (← nat 1) (← bool 2)))
  | "mount" => op (.other (.mount (← nat 1)))
  | "unmount" => op (.other (.unmount (← nat 1)))
  | "special" => op (.other (.special (← nat 1) (← str 2) (← exprOf (← at' 3))))
  | "on" => op (.other (.on (← nat 1) (← str 2) (← bool 3) (← opt 4) (← fnOf (← at' 5))))
  | "listen" => op (.other (.listen (← nat 1) (← str 2) (← bool 3) (← opt 4) (← fnOf (← at' 5))))
  | "element" =>
    op (.element ⟨← kindOf (← at' 1), ← bool 2, ← (← (← at' 3).getArr?).toList.mapM itemOf⟩)
  | "set" => op (.set (← nat 1) (← valueOf (← at' 2)))
  | "update" => op (.update (← nat 1))
  | "dispatch" =>
    let r := s.st.run ⟨Fn.eff, Fn.prevents⟩ top (← str 2) (← bool 3) (← bool 4) (← bool 5) (← nat 1)
    let calls := r.calls.map fun o => Json.arr #[o.fn.name, toJson o.at_, toJson o.capture]
    return { s with out := s.out ++ [Json.arr calls.toArray] }
  | "dom" =>
    match s.st.els (← nat 1) with
    | none => throw s!"not an element: {j.compress}"
    | some el =>
      let attrs := el.dom.trace.filterMap fun o => match o.act with
        | .setAttr n _ => some (el.decl.kind.lc n)
        | _ => none
      let props := el.dom.trace.filterMap fun o => match o.act with
        | .setProp n _ => some n
        | _ => none
      return { s with out := s.out ++ [Json.mkObj
        [("attributes", entries el.dom.attrs attrs), ("properties", entries el.dom.props props)]] }
  | k => throw s!"unknown step {k}"

/-- `event-elements` (sec-annex-d-core-executable). -/
def eventElements : SvelteCore.Command where
  name := "event-elements"
  summary := "the calls of events, and the attributes and properties, of elements with event attributes"
  run j := do
    let top ← (← (← j.getObjVal? "top").getArr?).toList.mapM (·.getNat?)
    let s ← (← (← j.getObjVal? "steps").getArr?).toList.foldlM (runStep top) {}
    return Json.mkObj [("results", Json.arr s.out.toArray)]

end SvelteRender.Pkg12Events03.Cmd
