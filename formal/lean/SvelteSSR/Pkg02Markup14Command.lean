/-
  Annex D.7 (SvelteSSR), work package 02-markup-14: the subcommand `form-ssr` of `svelte-model`, which renders a component with
  `select`, `option` and `textarea` elements on the server (`bssr`).

  The input is that of `ssr-bindings` (Pkg11Bindings04Command.lean), with `"refs"`, a table `[[name, text], ...]` of named character
  references, and with two more nodes:

    ["area", [item, ...], [part, ...]]: a `textarea` with content (`areaNode`)
    ["option", [item, ...], text]: an `option` whose content is text, given by its source (`optionKids`)

  Output: { "body": text } or { "throws": text }.
-/
import SvelteSSR.Pkg11Bindings04Command
import SvelteSSR.Pkg02Markup14

namespace SvelteSSR.Pkg02Markup14.Cmd

open Lean SvelteCore SvelteRender SvelteSSR SvelteSSR.Pkg11Bindings04 SvelteSSR.Pkg11Bindings04.Cmd
open SvelteRender.Pkg02Markup14 (Chunk)

/-- A chunk of the content of a `textarea`. -/
def chunkOf (j : Json) : Except String (Chunk Js) := do
  match ← SvelteSSR.Pkg11Bindings04.Cmd.partOf j with
  | .text s => pure (.text s)
  | .expr e => pure (.expr e)

mutual
/-- A node. -/
partial def nodeOf (refs : SvelteSyntax.NamedRefs) (j : Json) : Except String BNode := do
  match ← arr j with
  | [.str "area", is, ps] => do pure (areaNode (← (← arr is).mapM itemOf) (← (← arr ps).mapM chunkOf))
  | [.str "option", is, .str s] => do pure (.element .html "option" (← (← arr is).mapM itemOf) (optionKids refs s))
  | [.str "el", .str t, is, cs] => do pure (.element .html t (← (← arr is).mapM itemOf) (← nodesOf refs cs))
  | [.str "if", .str e, a, b] => do pure (.ifb (js e) (← nodesOf refs a) (← nodesOf refs b))
  | [.str "each", .str e, .str x, a, b] => do pure (.each (js e) (some (js x)) none (← nodesOf refs a) (← nodesOf refs b))
  | _ => SvelteSSR.Pkg11Bindings04.Cmd.nodeOf j

/-- Nodes. -/
partial def nodesOf (refs : SvelteSyntax.NamedRefs) (j : Json) : Except String (List BNode) := do (← arr j).mapM (nodeOf refs)
end

/-- The host of the command: that of `ssr-bindings` without functions. -/
def ctx : BCtx Tiny.TV := SvelteSSR.Pkg11Bindings04.Cmd.host []

/-- The subcommand's function. -/
def run (j : Json) : Except String Json := do
  let vars ← (fields j "vars").mapM fun (k, v) => do pure (k, Bind.val (← valOf v))
  let refs ← match j.getObjVal? "refs" with
    | .ok rs => (← arr rs).mapM fun r => do
      match ← arr r with
      | [.str n, .str s] => pure (n.toList.map Char.toNat, s.toList.map Char.toNat)
      | _ => throw "a named character reference is expected"
    | .error _ => pure []
  let body ← nodesOf refs (← j.getObjVal? "body")
  match (bssr ⟨[], []⟩ ctx SvelteSSR.Cmd.modelMarkers 16 vars body []).1 with
  | .ok (b, _) => pure (Json.mkObj [("body", .str (String.ofList b))])
  | .error (.js v) => pure (Json.mkObj [("throws", .str (Tiny.toStr v))])
  | .error (.model m) => throw m

/-- The host of the command satisfies the hypotheses of the theorems. -/
theorem host_ok : ctx.Lawful ∧ ∀ s, ctx.text (ctx.srv.ofString s) = .ok s ∧ ctx.nullish (ctx.srv.ofString s) = false := by
  refine ⟨host_lawful [], fun s => ⟨?_, rfl⟩⟩
  show textOf (.str s) = _
  have h := SvelteSSR.Cmd.tinyS_lawful.text_string _ s (SvelteSSR.Cmd.tinyS_lawful.string_ofString s)
  exact h

/-- The subcommand `form-ssr` (sec-annex-d-core-executable). -/
def formSsr : SvelteCore.Command where
  name := "form-ssr"
  summary := "server rendering of select, option and textarea elements: values, default values, selected options, escaped text"
  run := run

end SvelteSSR.Pkg02Markup14.Cmd
