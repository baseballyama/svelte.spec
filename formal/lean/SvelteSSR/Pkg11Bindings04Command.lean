/-
  Annex D.7 (SvelteSSR), package 11-bindings-04: the subcommand `ssr-bindings` of `svelte-model`, which
  renders a component with bindings and spread attributes on the server (`bssr`,
  sec-bind-server-rendering).

  Input: { "vars": {name: val}, "fns": [[val, ...], ...], "comps": {name: comp}, "snippets": [comp, ...],
           "body": [node, ...] }

    val  = null | bool | text | integer | {"num": "NaN" | "-0"} | {"undef": true} | {"arr": [val, ...]}
         | {"obj": [[name, val], ...]} | {"fn": n}: the function n of "fns", which returns the values of its
           list, one for each call, and then the last one again
    comp = { "props": [name, ...], "body": [node, ...] }
    node = ["text", part, ...] | ["html", e] | ["el", tag, [item, ...], [node, ...]]
         | ["dyn", e, [item, ...], [node, ...]] | ["if", e, [node, ...], [node, ...]]
         | ["each", e, name, [node, ...], [node, ...]] | ["key", [node, ...]] | ["snippet", name, n]
         | ["render", name, [e, ...]] | ["comp", name, [[name, e], ...]]
         | ["comp", name, [[name, e], ...], e] and ["comp", name, [[name, e], ...], getter, setter]: with bind:this | ["boundary", [node, ...]]
    part = {"text": text} | {"e": e}
    item = ["attr", name] | ["attr", name, part] | ["on", type, e] | ["spread", e] | ["bind", name, e]
         | ["bind", name, getter, setter]
    e    = an expression of the tiny language (`SvelteRender/Tiny.lean`)

  Output: { "body": text, "calls": [n, ...] }, the calls of the functions of "fns" in order; or
  { "throws": text, "calls": [...] }.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Exe
import SvelteSSR.Pkg11Bindings04Start

namespace SvelteSSR.Pkg11Bindings04.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR SvelteSSR.Pkg11Bindings04

/-- ToString of the values of the command. -/
def textOf : TV → R TV String
  | .intr "NaN" => pure "NaN"
  | .intr "-0" => pure "0"
  | v => SvelteSSR.Cmd.tinyS.text v

/-- ToBoolean. -/
def truthyOf : TV → Bool
  | .intr "NaN" | .intr "-0" => false
  | v => Tiny.toBoolean v

/-- -0 as 0. -/
def noSign : TV → TV
  | .intr "-0" => .num 0
  | v => v

/-- IsStrictlyEqual, with NaN and -0. -/
def strictOf (a b : TV) : Bool :=
  match a with
  | .intr "NaN" => false
  | _ => Tiny.strictEq (noSign a) (noSign b)

/-- SameValueZero, with NaN and -0. -/
def zeroOf (a b : TV) : Bool := Tiny.strictEq (noSign a) (noSign b)

/-- The host of the command: the tiny language with NaN, -0 and functions with a state. -/
def host (fns : List (List TV)) : BCtx TV :=
  { SvelteSSR.Cmd.tinyS with
    text := textOf
    truthy := truthyOf
    strictEq := strictOf
    sameValueZero := zeroOf
    isFn := fun v => match v with
      | .host _ => true
      | _ => false
    invoke := fun l f _ => match f with
      | .host n =>
        let k := (l.filter fun c => match c.1 with
          | .host m => m == n
          | _ => false).length
        match fns[n]? with
        | some rs => pure ((rs[k]?).getD ((rs.getLast?).getD .undef))
        | none => throw (.js (.str "TypeError"))
      | _ => throw (.js (.str "TypeError"))
    arr? := fun v => match v with
      | .arr xs => some xs
      | _ => none
    includesOther := fun v x => match v with
      | .str s => do
        let t ← textOf x
        pure (t == "" || (s.splitOn t).length > 1)
      | _ => throw (.js (.str "TypeError"))
    props := fun v => match v with
      | .obj kvs => pure kvs
      | _ => pure [] }

/-- The host satisfies what the theorems assume. -/
theorem host_lawful (fns : List (List TV)) : (host fns).Lawful where
  undefined_nullish := rfl
  string_nullish v s h := by
    cases v with
    | str t => rfl
    | _ => exact nomatch (show (none : Option String) = some s from h)

/-- The elements of an array. -/
def arr (j : Json) : Except String (List Json) := do pure (← j.getArr?).toList

/-- An expression. -/
def js (s : String) : Js := { (default : Js) with text := s }

/-- A value. -/
partial def valOf (j : Json) : Except String TV := do
  match j with
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .num _ => pure (.num (← j.getInt?))
  | _ =>
    if let .ok n := j.getObjValAs? String "num" then return .intr n
    if let .ok xs := j.getObjVal? "arr" then return .arr (← (← arr xs).mapM valOf)
    if let .ok n := j.getObjValAs? Nat "fn" then return .host n
    if let .ok xs := j.getObjVal? "obj" then
      return .obj (← (← arr xs).mapM fun p => do
        match ← arr p with
        | [.str k, v] => pure (k, ← valOf v)
        | _ => throw "a property is expected")
    pure .undef

/-- A part of a text run. -/
def partOf (j : Json) : Except String TPart :=
  match j.getObjValAs? String "text" with
  | .ok s => pure (.text s)
  | .error _ => do pure (.expr (js (← j.getObjValAs? String "e")))

/-- An item of a start tag. -/
def itemOf (j : Json) : Except String BItem := do
  match ← arr j with
  | [.str "attr", .str n] => pure (.plain (.attr n .bool))
  | [.str "attr", .str n, p] => match ← partOf p with
    | .text s => pure (.plain (.attr n (.text s)))
    | .expr e => pure (.plain (.attr n (.expr e)))
  | [.str "on", .str n, .str e] => pure (.plain (.event n (js e)))
  | [.str "spread", .str e] => pure (.spread (js e))
  | [.str "bind", .str n, .str e] => pure (.bind n (.place (js e)))
  | [.str "bind", .str n, .str g, .str s] => pure (.bind n (.fn (js g) (js s)))
  | _ => throw s!"unknown item {j.compress}"

mutual
/-- A node. -/
partial def nodeOf (j : Json) : Except String BNode := do
  match ← arr j with
  | .str "text" :: ps => .text <$> ps.mapM partOf
  | [.str "html", .str e] => pure (.html (js e))
  | [.str "el", .str t, is, cs] => do pure (.element .html t (← (← arr is).mapM itemOf) (← nodesOf cs))
  | [.str "dyn", .str e, is, cs] => do pure (.dynamic .html (js e) (← (← arr is).mapM itemOf) (← nodesOf cs))
  | [.str "if", .str e, a, b] => do pure (.ifb (js e) (← nodesOf a) (← nodesOf b))
  | [.str "each", .str e, .str x, a, b] => do pure (.each (js e) (some (js x)) none (← nodesOf a) (← nodesOf b))
  | [.str "key", a] => .key <$> nodesOf a
  | [.str "snippet", .str n, i] => do pure (.snippet n (← i.getNat?))
  | [.str "render", .str n, es] => do
    pure (.render n (← (← arr es).mapM fun e => do pure (js (← e.getStr?))) false)
  | .str "comp" :: .str n :: ps :: this => do
    pure (.comp n (← (← arr ps).mapM fun p => do
      match ← arr p with
      | [.str k, .str e] => pure (k, .expr (js e))
      | _ => throw "a prop is expected") [] (← match this with
      | [] => pure none
      | [.str e] => pure (some (.place (js e)))
      | [.str g, .str s] => pure (some (.fn (js g) (js s)))
      | _ => throw "an expression of bind:this is expected"))
  | [.str "boundary", a] => .boundary none <$> nodesOf a
  | _ => throw s!"unknown node {j.compress}"

/-- Nodes. -/
partial def nodesOf (j : Json) : Except String (List BNode) := do (← arr j).mapM nodeOf
end

/-- The fields of an object, none when it is missing. -/
def fields (j : Json) (k : String) : List (String × Json) :=
  match j.getObjVal? k with
  | .ok (.obj kvs) => kvs.toList
  | _ => []

/-- The subcommand's function. -/
def run (j : Json) : Except String Json := do
  let vars ← (fields j "vars").mapM fun (k, v) => do pure (k, Bind.val (← valOf v))
  let fns ← match j.getObjVal? "fns" with
    | .ok fs => (← arr fs).mapM fun f => do (← arr f).mapM valOf
    | .error _ => pure []
  let comps ← (fields j "comps").mapM fun (k, c) => do
    let ps ← (← arr (← c.getObjVal? "props")).mapM (·.getStr?)
    pure (k, (⟨ps.map (·, none), ← nodesOf (← c.getObjVal? "body")⟩ : BComp))
  let snips ← match j.getObjVal? "snippets" with
    | .ok fs => (← arr fs).mapM fun c => do
      let ps ← (← arr (← c.getObjVal? "props")).mapM (·.getStr?)
      pure (⟨if ps.isEmpty then none else some (js (", ".intercalate ps)), ← nodesOf (← c.getObjVal? "body"), []⟩ : BSnip)
    | .error _ => pure []
  let body ← nodesOf (← j.getObjVal? "body")
  let r := bssr ⟨(List.range snips.length).zip snips, comps⟩ (host fns) SvelteSSR.Cmd.modelMarkers 16 vars body []
  let calls := toJson (r.2.map fun c => match c.1 with
    | .host n => n
    | _ => 0)
  match r.1 with
  | .ok (b, _) => pure (Json.mkObj [("body", .str (String.ofList b)), ("calls", calls)])
  | .error (.js v) => pure (Json.mkObj [("throws", .str (Tiny.toStr v)), ("calls", calls)])
  | .error (.model m) => throw m

/-- The subcommand `ssr-bindings` (sec-annex-d-core-executable). -/
def ssrBindings : SvelteCore.Command where
  name := "ssr-bindings"
  summary := "server rendering of a component with bindings and spread attributes, and the calls of its getters"
  run := run

end SvelteSSR.Pkg11Bindings04.Cmd
