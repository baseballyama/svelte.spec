/-
  Annex D.7 (SvelteSSR): the subcommand `ssr-head` of `svelte-model`
  (sec-annex-d-ssr-full-head, sec-annex-d-core-executable).

  Input: { "tree": T } where T = { "comp": <component identity>, "injected": <css: "injected">,
  "ce": <compiled as a custom element>, "css": <its style sheet>,
  "head": [{ "content": <HTML> } | { "title": <escaped title text> }, ...],
  "children": [T, ...] }: a server render as a tree of instances in render order (`Head.CTree`).

  Output: { "contents": [<head content other than titles, in order>], "title": <the title
  element, or "">, "styles": [[<component>, <style sheet>], ...], "head": <the head HTML,
  `Head.headOf`> }.

  `ssr-all`: the input of `ssr`; output { "steps": [{ "healthy", "noFailed", "tsep", "wf",
  "idsNodup", "updated" }, ...] }: whether the hypotheses `hh`, `hf`, `ht` and `hwf` of
  `ssr_hydrate_all` (FullAttrs.lean) and `hn` of `ssr_hydrate_state` (FullUpdate.lean) hold in each
  step (sec-annex-d-ssr-full-attrs); `hL`, `hM` hold for `tinyS` and `modelMarkers`. `updated` is
  the canonical DOM, without markers, after hydrating the server output of step 0 with the scope
  of step 0 and updating the instance to the scope of the step: `realizeL` of the state that
  hydration leaves (`stOfL`) for the updated instance (sec-annex-d-ssr-full-update);
  `rehydrated` is the same after hydrating the server output of step 0 with the scope of step 1
  (`null` without a step 1).
-/
import SvelteSSR.FullHead
import SvelteSSR.Exe

namespace SvelteSSR.Head.Cmd

open Lean

/-- A head part from JSON (sec-annex-d-ssr-full-head). -/
def partOfJson (j : Json) : Except String HPart :=
  match j.getObjValAs? String "content", j.getObjValAs? String "title" with
  | .ok s, _ => pure (.content s)
  | _, .ok t => pure (.title t)
  | _, _ => throw "a head part is { content } or { title }"

/-- A tree of instances from JSON, to the depth `fuel` (sec-annex-d-ssr-full-head). -/
def treeOfJson : Nat → Json → Except String CTree
  | 0, _ => throw "the tree is too deep"
  | fuel + 1, j => do
    let comp ← j.getObjValAs? Nat "comp"
    let injected := (j.getObjValAs? Bool "injected").toOption.getD false
    let ce := (j.getObjValAs? Bool "ce").toOption.getD false
    let css := (j.getObjValAs? String "css").toOption.getD ""
    let head ← match j.getObjVal? "head" with
      | .ok (.arr a) => a.toList.mapM partOfJson
      | _ => pure []
    let kids ← match j.getObjVal? "children" with
      | .ok (.arr a) => a.toList.mapM (treeOfJson fuel)
      | _ => pure []
    pure (.node { comp, injected, ce, css } head kids)

/-- `svelte-model ssr-head` on one input (sec-annex-d-ssr-full-head). -/
def runHead (j : Json) : Except String Json := do
  let t ← treeOfJson 64 (← j.getObjVal? "tree")
  let ps := partsOf t
  pure (Json.mkObj [
    ("contents", Json.arr ((contents ps).map Json.str).toArray),
    ("title", Json.str (titleOut ps)),
    ("styles", Json.arr ((stylesOf t).map fun p => Json.arr #[toJson p.1, Json.str p.2]).toArray),
    ("head", Json.str (headOf t))])

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR.Cmd in
/-- The DOM after hydrating the server output of the first step with the scope `hsc` and updating
    the instance to the scope `sc` (sec-annex-d-ssr-full-update): `realizeL` of the state that
    hydration leaves, as a canonical DOM; `null` when the hydration does not succeed. -/
def updatedJson (lw : Lowered) (hsc : Option (Scope TV)) (sc : Scope TV) : Json :=
  match lw.scopes, hsc with
  | [], _ => Json.null
  | _, none => Json.null
  | sc0 :: _, some hsc =>
    match serverOf lw sc0 with
    | .error _ => Json.null
    | .ok server =>
      let target : List (DNode (Lis TV)) := parseHtml (serList server.1)
      match hydrate lw.prog tinyS modelMarkers 0 lw.fuel hsc lw.body target server.2 true with
      | .hydrated is body _ _ =>
        let st := stOfL is (stripList body)
        match update lw.prog tinyS.toRCtx 1 lw.fuel [] sc lw.body is with
        | .ok is' => Json.str (canonD (realizeL st is'))
        | .error _ => Json.null
      | _ => Json.null

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR.Cmd in
/-- `svelte-model ssr-all` on one input (sec-annex-d-ssr-full-attrs, sec-annex-d-ssr-full-update):
    the hypotheses of `ssr_hydrate_all` and `ssr_hydrate_state` in each step, and the DOM after
    hydration and an update. -/
def runAll (j : Json) : Except String Json := do
  let lw ← lowerInput j
  let out := lw.scopes.map fun sc =>
    match mount lw.prog tinyS.srv 0 lw.fuel [] sc lw.body,
        (sRender lw.prog tinyS modelMarkers lw.fuel sc lw.body : R TV (List (DNode (Lis TV)))) with
    | .ok is, .ok o =>
      Json.mkObj [("healthy", toJson (Inst.healthyL is)), ("noFailed", toJson (noFailedL modelMarkers o)),
        ("tsep", toJson (Inst.tsepL modelMarkers is)),
        ("wf", toJson (wfList .html (rootOut modelMarkers .root (dStripL o)))),
        ("idsNodup", toJson (decide (Inst.idsL is).Nodup)),
        ("updated", updatedJson lw lw.scopes[0]? sc),
        ("rehydrated", updatedJson lw lw.scopes[1]? sc)]
    | _, _ => Json.mkObj [("error", Json.str "the mount or the server render fails")]
  pure (Json.mkObj [("steps", Json.arr out.toArray)])

/-- The commands of the full model of SvelteSSR (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "ssr-head"
     summary := "server rendering: the head of the result (head content, last title, injected styles)"
     run := SvelteSSR.Cmd.batch runHead },
   { name := "ssr-all"
     summary := "server rendering: the hypotheses of ssr_hydrate_all in each step, and the DOM after hydration and an update"
     run := SvelteSSR.Cmd.batch runAll }]

/-- The head of a small render (svelte-head.hoisted, svelte-head.title.server,
    css.injected.server, ce.server.no-css): the parent's parts first, the last title after the
    head content, one style per injected component, none for a custom element. -/
example : headOf (.node ⟨0, true, false, "a"⟩ [.title "P", .content "<meta name=p>"]
    [.node ⟨1, true, false, "b"⟩ [.content "<meta name=c>", .title "C"] [],
     .node ⟨1, true, false, "b"⟩ [] [],
     .node ⟨2, true, true, "x"⟩ [] []]) =
    "<meta name=p><meta name=c><title>C</title><style>a</style><style>b</style>" := by decide

end SvelteSSR.Head.Cmd
