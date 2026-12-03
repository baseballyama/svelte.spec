/-
  Annex D.7 (SvelteSSR): build-time checks of server rendering and hydration
  (sec-annex-d-ssr-executable). Each `#guard` evaluates the model on a small program with the tiny
  oracle (`SvelteSSR.Cmd.tinyS`) and the model's markers.
-/
import SvelteSSR.Exe

namespace SvelteSSR.Examples

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR SvelteSSR.Cmd

/-- An expression fragment with the given text (sec-annex-d-ssr-executable). -/
def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }

/-- A program without snippets and components (sec-annex-d-ssr-executable). -/
def P0 : Prog := { snippets := [], comps := [] }

/-- `<div title={s} onclick={s}>{s}</div>{#if f}<b>y</b>{:else}n{/if}<svg fill="red"><foreignObject><i>{a}</i></foreignObject></svg>{#each xs as x}<span class:on={x}>{x}</span>{/each}<svelte:head><title>{s}</title></svelte:head>`
    (sec-annex-d-ssr-executable). -/
def body : List RNode :=
  [.element .html "div" [.attr "title" (.expr (js "s")), .event "click" (js "s")] [.text [.expr (js "s")]],
   .ifb (js "f") [.element .html "b" [] [.text [.text "y"]]] [.text [.text "n"]],
   .element .svg "svg" [.attr "fill" (.text "red")]
     [.element .svg "foreignObject" [] [.element .html "i" [] [.text [.expr (js "a")]]]],
   .each (js "xs") (some (js "x")) none none [.element .html "span" [.classDir "on" (js "x")] [.text [.expr (js "x")]]] [],
   .element .html "svelte:head" [] [.element .html "title" [] [.text [.expr (js "s")]]]]

/-- A scope (sec-annex-d-ssr-executable). -/
def sc (s : String) (f : Bool) (xs : List Int) : Scope TV :=
  [("s", .val (.str s)), ("f", .val (.bool f)), ("a", .val (.num 1)),
   ("xs", .val (.arr (xs.map .num)))]

/-- The body and head HTML of the server output (sec-annex-d-ssr-executable). -/
def ssrOf (sc : Scope TV) : String × String :=
  match ssr P0 tinyS modelMarkers 8 sc body with
  | .ok (b, h) => (String.ofList b, String.ofList h)
  | .error _ => ("error", "")

#guard ssrOf (sc "a<b&\"" false [1, 0]) ==
  ("<!--[--><div title=\"a&lt;b&amp;&quot;\">a&lt;b&amp;\"</div><!--[else-->n<!--|--><!--]-->" ++
    "<svg fill=\"red\"><foreignObject><i>1</i></foreignObject></svg><!--[each--><span class=\"on\">1</span>" ++
    "<!--|--><span>0</span><!--|--><!--]--><!--]-->",
   "<!--[head--><title>a&lt;b&amp;\"</title><!--|--><!--]-->")

/-- The hypotheses of the theorems for `body` in a scope (sec-annex-d-ssr-theorems): `tadmList`,
    `progAdmB`, `Inst.healthyL`, `Inst.tsepL` and `wfList` of the body nodes, for the instance that
    the client mounts in the server context. -/
def hyps (sc : Scope TV) : List Bool :=
  match mount P0 tinyS.srv 0 8 [] sc body with
  | .ok is => [tadmList body, progAdmB P0, Inst.healthyL is, Inst.tsepL modelMarkers is,
      wfList .html (rootOut modelMarkers .root (dStripL (srvOfL modelMarkers is : List (DNode Unit))))]
  | .error _ => []

-- The hypotheses of ssr_render, ssr_parse, hydrate_ssr and ssr_hydrate hold together
-- (with tinyS_lawful and modelMarkers_ok), so the theorems are not vacuous.
#guard hyps (sc "x" false []) == [true, true, true, true, true]
#guard hyps (sc "a<b&\"" false [1, 0]) == [true, true, true, true, true]
#guard hyps (sc "b" true [2, 0, 3]) == [true, true, true, true, true]
-- An empty `{s}` followed by nothing: still separated
#guard hyps (sc "" true [1]) == [true, true, true, true, true]
-- The content of `{@html}` is not serializable (`wfNode (.raw _) = false`): outside `hwf`
#guard (match mount P0 tinyS.srv 0 8 [] (sc "<i>k</i>" false []) [.element .html "div" [] [.html (js "s")]] with
  | .ok is => wfList .html (rootOut modelMarkers .root (dStripL (srvOfL modelMarkers is : List (DNode Unit))))
  | .error _ => true) == false

/-- The client DOM, and the DOM that the model's parser builds from the server's body HTML,
    without markers (sec-annex-d-ssr-executable; `ssr_parse`). -/
def clientAndParsed (sc : Scope TV) : String × String :=
  match render P0 tinyS.srv 8 sc body, ssr P0 tinyS modelMarkers 8 sc body with
  | .ok ts, .ok (b, _) => (SvelteRender.Cmd.canon (Tree.stripL ts), canonD (dStripL (parseHtml (L := Unit) b)))
  | _, _ => ("error", "")

#guard (clientAndParsed (sc "a<b&\"" true [3])).1 == (clientAndParsed (sc "a<b&\"" true [3])).2
#guard (clientAndParsed (sc "x" false [])).1 == (clientAndParsed (sc "x" false [])).2

/-- The hydration of the server output of `sc1` with the scope `sc2` (sec-annex-d-ssr-executable). -/
def hydOf (sc1 sc2 : Scope TV) : Lean.Json :=
  let lw : Lowered := { prog := P0, body := body, fuel := 8, scopes := [] }
  match serverOf lw sc1 with
  | .ok s => hydrateJson lw s sc2
  | .error _ => .null

/-- A field of a JSON object, compressed (sec-annex-d-ssr-executable). -/
def field (j : Lean.Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok v => v.compress
  | .error _ => ""

-- api.hydrate.adopt: hydrating the server output with the same scope only claims nodes
#guard field (hydOf (sc "a" false [1, 0]) (sc "a" false [1, 0])) "adopted" == "true"
#guard field (hydOf (sc "a" false [1, 0]) (sc "a" false [1, 0])) "html" ==
  (Lean.Json.str (clientAndParsed (sc "a" false [1, 0])).1).compress
-- hydrate.text.repair, hydrate.attribute.repair, if.hydrate.mismatch, each.hydrate.count
#guard field (hydOf (sc "a" false [1, 0]) (sc "b" true [2, 0, 3])) "html" ==
  (Lean.Json.str (clientAndParsed (sc "b" true [2, 0, 3])).1).compress
#guard field (hydOf (sc "a" false [1, 0]) (sc "b" true [2, 0, 3])) "actions" ==
  "[\"claim\",\"setAttr\",\"claim\",\"setText\",{\"remove\":4},\"createBlock\",\"claim\",\"claim\",\"claim\",\"claim\",\"claim\",\"claim\",\"claim\",\"setText\",\"claim\",\"claim\",\"claim\",\"claim\",\"createBlock\",\"claim\",\"claim\",\"claim\",\"claim\",\"setText\",\"claim\",\"claim\"]"
-- each.hydrate.mismatch: the server rendered items, the client list is empty
#guard field (hydOf (sc "a" false [1, 0, 4]) (sc "a" false [])) "html" ==
  (Lean.Json.str (clientAndParsed (sc "a" false [])).1).compress
-- svelte-head.hydrate: the head content is claimed
#guard field (hydOf (sc "a" false [1]) (sc "b" false [1])) "head" == "\"<title>b</title>\""

/-- The content of one `svelte:head`: the text `x` (sec-annex-d-ssr-executable). -/
def headC : List (Inst TV) := [.text (0, []) "x"]

/-- A `meta` element of the page (sec-annex-d-ssr-executable). -/
def metaEl : DNode (Lis TV) := .element .html "meta".toList [] [] []

/-- The hydrated head as HTML, and the actions (sec-annex-d-ssr-executable). -/
def headOf (hs : List (DNode (Lis TV))) : String × List HAction :=
  match claimHeads modelMarkers [headC] hs with
  | .ok (k, n, l) => (String.ofList (serList (k ++ n)), l)
  | .error _ => ("mismatch", [])

-- svelte-head.hydrate: the head block is found after other nodes of the head, and claimed once
#guard headOf ([metaEl] ++ blk1 modelMarkers .head [.text "x".toList]) ==
  ("<meta><!--[head-->x<!--|--><!--]-->", [.claim, .claim, .claim, .claim])
-- svelte-head.hydrate.missing: without a head block, the content is created after the head's nodes
#guard headOf [metaEl] == ("<meta><!--[head-->x<!--|--><!--]-->", [.createBlock])

end SvelteSSR.Examples
