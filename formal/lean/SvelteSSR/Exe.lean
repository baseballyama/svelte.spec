/-
  Annex D.7 (SvelteSSR): the subcommands `ssr` and `hydrate` of `svelte-model`
  (sec-annex-d-ssr-executable).

  Input: the input of `render` (`SvelteRender/Command.lean`: `main`, `components`, `steps`,
  optional `fuel`); `hydrate` also takes `server` and `client`, two step indices.

  The fragments are lowered to the core language as `render` lowers them, and their JavaScript is
  evaluated with the tiny oracle (`SvelteRender/Tiny.lean`), which has no thenables
  (`tinyS`). The hydration markers are `modelMarkers` (`modelMarkers_ok`).

  `ssr` output: { "steps": [{ "body": <the body HTML of the server output in the step's scope>,
                              "head": <the head HTML>,
                              "html": <canonical DOM of `render` in the step's scope, special
                                       elements removed>,
                              "headHtml": <canonical DOM of the content of svelte:head>,
                              "parsed": <canonical DOM of the body HTML as the model parses it,
                                         without markers>,
                              "hydrated": <the hydration of the server output of step 0 with
                                           the step's scope>,
                              "hyps": <whether the hypotheses of the theorems hold:
                                       { "adm", "healthy", "tsep", "wf" }> }
                            | { "error": ... }, ...] }
  `hydrate` output: the hydration of the server output of step `server` with the scope of step
  `client`: { "outcome": "hydrated" | "recovered" | "failed", "html": <canonical DOM of the
  target without markers>, "head": <canonical DOM of the head>, "adopted": <every action adopts
  a node>, "actions": [...] }.

  The canonical DOM is that of `render` (`SvelteRender.Cmd.canon`), here computed on DOM nodes
  (`canonD`): class tokens and style declarations are read back from the `class` and `style`
  attributes that `dAttrs` writes.
-/
import SvelteSSR.Theorems
import SvelteRender.Command

namespace SvelteSSR.Cmd

open SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Cmd Lean

/-! ## The oracle and the markers -/

/-- The server context of the tiny oracle (sec-annex-d-ssr-executable): no value is a thenable
    (the tiny language has none), the Boolean of a Boolean value, no `transformError`, and an
    intrinsic as the function that does nothing. -/
def tinyS : SCtx TV :=
  { toRCtx := Tiny.ctx
    isThenable := fun _ => false
    boolOf? := fun v => match v with
      | .bool b => some b
      | _ => none
    transformError := none
    noop := .intr "noop" }

/-- The tiny oracle satisfies the facts of ECMA-262 that the theorems assume
    (sec-annex-d-ssr-render, sec-annex-d-ssr-executable): ToString of a String is that String,
    and `ofString` makes a String that is neither undefined nor null. -/
theorem tinyS_lawful : tinyS.Lawful where
  text_string v s h := by
    have su : (JsType.string == JsType.undefined) = false := by decide
    have sn : (JsType.string == JsType.null) = false := by decide
    simp only [tinyS, Tiny.ctx, ctxOf, oracle] at h
    by_cases hv : (Tiny.typeOf v == JsType.string) = true
    · cases v with
      | str t =>
        simp only [Tiny.typeOf, runO, Tiny.toStr] at h
        simp only [tinyS, Tiny.ctx, ctxOf, oracle, Tiny.typeOf, isNullish, su, sn,
          Bool.false_or, Bool.false_eq_true, ite_false, runO, Tiny.toStr]
        cases h
        rfl
      | _ => simp only [Tiny.typeOf] at hv; exact absurd hv (by decide)
    · simp [hv] at h
  string_ofString s := by
    have ss : (JsType.string == JsType.string) = true := by decide
    simp only [tinyS, Tiny.ctx, ctxOf, oracle, Tiny.typeOf, ss, ite_true, runO, Tiny.toStr]
    rfl
  nullish_ofString s := by
    simp only [tinyS, Tiny.ctx, ctxOf, oracle, Tiny.typeOf, isNullish]
    decide

/-- The hydration markers of the model (sec-hydration-markers, sec-annex-d-ssr-markers): every
    opening marker starts with `[`, the end marker is `]`, the item marker `|`. -/
def modelMarkers : Markers where
  opening b := match b with
    | .root => "[".toList
    | .ifT => "[if".toList
    | .ifF => "[else".toList
    | .each => "[each".toList
    | .eachElse => "[none".toList
    | .key => "[key".toList
    | .await0 => "[pending".toList
    | .await1 => "[then".toList
    | .await2 => "[catch".toList
    | .call => "[render".toList
    | .comp => "[comp".toList
    | .dynNone => "[el0".toList
    | .dynSome => "[el1".toList
    | .boundary => "[boundary".toList
    | .boundaryFailed => "[failed".toList
    | .html => "[html".toList
    | .head => "[head".toList
  close := "]".toList
  sep := "|".toList
  isOpen m := m.head? == some '['

/-- The markers of the model satisfy the conditions of the theorems (sec-annex-d-ssr-markers). -/
theorem modelMarkers_ok : modelMarkers.OK where
  opening_ok b := by cases b <;> rfl
  close_ok := rfl
  sep_ok := rfl
  opening_isOpen b := by cases b <;> rfl
  opening_inj b b' h := by
    cases b <;> cases b' <;> first | rfl | (simp [modelMarkers] at h)
  close_not_open := rfl
  sep_not_open := rfl
  sep_ne_close := by simp [modelMarkers]

/-! ## Canonical DOM of DOM nodes -/

/-- The class tokens of a `class` attribute value (sec-classtokenset). -/
def tokensOf (s : String) : List String :=
  classTokens s

/-- The declarations of a `style` attribute value as `dAttrs` writes them (`serDecls`), in the
    canonical form `name:value` (with `!important`) (sec-annex-d-ssr-executable). -/
def declsOf (s : String) : List String :=
  if s.isEmpty then []
  else (s.splitOn "; ").map fun d =>
    match d.splitOn ": " with
    | n :: rest =>
      let v := ": ".intercalate rest
      if v.endsWith " !important" then n ++ ":" ++ String.ofList (v.toList.take (v.length - 11)) ++ "!important"
      else n ++ ":" ++ v
    | [] => d

/-- The canonical attributes of DOM nodes (sec-annex-d-ssr-executable,
    sec-annex-d-render-executable; `SvelteRender.Cmd.canonAttrs`): class tokens sorted and
    without duplicates (sec-classtokenset), style declarations sorted, an empty `style` left out,
    and the attributes sorted by name. -/
def canonAttrsD (as : List (Str × Str)) : String :=
  let all := as.filterMap fun (k, v) =>
    let k := String.ofList k
    let v := String.ofList v
    if k == "class" then
      some (k, " ".intercalate (sortBy (fun a b => decide (a < b)) (tokensOf v).eraseDups))
    else if k == "style" then
      let ds := sortBy (fun a b => decide (a < b)) (declsOf v)
      if ds.isEmpty then none else some (k, ";".intercalate ds)
    else some (k, v)
  let all := sortBy (fun a b => decide (a.1 < b.1)) all
  String.join (all.map (fun (n, v) => s!" {n}=\"{SvelteRender.Cmd.escAttr v}\""))

mutual
/-- The canonical DOM of DOM nodes, with the pending text of a text run; comments are left out
    (sec-annex-d-ssr-executable, sec-annex-d-render-executable; `SvelteRender.Cmd.canonL`). -/
def canonDL {L : Type} : List (DNode L) → String → String
  | [], pending => SvelteRender.Cmd.escText pending
  | .text s :: ts, pending => canonDL ts (pending ++ String.ofList s)
  | .comment _ :: ts, pending => canonDL ts pending
  | .raw s :: ts, pending => match rawText? (String.ofList s) with
    | some t => canonDL ts (pending ++ t)
    | none => SvelteRender.Cmd.escText pending ++ String.ofList s ++ canonDL ts ""
  | .element ns t as _ cs :: ts, pending =>
    SvelteRender.Cmd.escText pending ++ "<" ++ nsPrefix ns ++ String.ofList t ++ canonAttrsD as ++ ">" ++
      canonDL cs "" ++ "</" ++ nsPrefix ns ++ String.ofList t ++ ">" ++ canonDL ts ""
end

/-- The canonical DOM of DOM nodes (sec-annex-d-ssr-executable). -/
def canonD {L : Type} (ns : List (DNode L)) : String := canonDL ns ""

/-! ## The commands -/

/-- The JSON form of a hydration action (sec-annex-d-ssr-executable). -/
def actionJson : HAction → Json
  | .claim => "claim"
  | .setText => "setText"
  | .setAttr => "setAttr"
  | .removeAttr => "removeAttr"
  | .createText s => Json.mkObj [("createText", Json.str (String.ofList s))]
  | .createBlock => "createBlock"
  | .remove n => Json.mkObj [("remove", toJson n)]

/-- A lowered program: the program, the body of the main component, the fuel and the scopes of
    the steps (sec-annex-d-ssr-executable). -/
structure Lowered where
  prog : Prog
  body : List RNode
  fuel : Nat
  scopes : List (Scope TV)

/-- Lowers the input of `render` (sec-annex-d-ssr-executable). -/
def lowerInput (j : Json) : Except String Lowered := do
  let inp ← (fromJson? j : Except String RenderIn)
  let names := inp.components.map (·.name)
  let lowerAll : Lower.LM (List (String × CompDef)) := inp.components.mapM fun c => do
    let body ← Lower.lowerComponent names Tiny.renderCall c.fragment
    pure (c.name, { props := c.props.map (fun p => (p.name, p.default.map mkJs)), body := body })
  let (comps, st) ← lowerAll.run {}
  let P : Prog := { snippets := st.snippets, comps := comps }
  let mainDef ← match P.comp inp.main with
    | some d => pure d
    | none => throw s!"unknown main component {inp.main}"
  let scopes ← inp.steps.mapM stepScope
  pure { prog := P, body := mainDef.body, fuel := inp.fuel.getD 64, scopes := scopes }

/-- The server output of a step as DOM nodes of the hydration (sec-annex-d-ssr-executable). -/
def serverOf (lw : Lowered) (sc : Scope TV) : R TV (List (DNode (Lis TV)) × List (DNode (Lis TV))) :=
  ssrTree lw.prog tinyS modelMarkers lw.fuel sc lw.body

/-- The hydration of the server output `server` with the scope `sc`, as JSON
    (sec-annex-d-ssr-executable): the body and head HTML are parsed by the model's parser. -/
def hydrateJson (lw : Lowered) (server : List (DNode (Lis TV)) × List (DNode (Lis TV)))
    (sc : Scope TV) : Json :=
  let target : List (DNode (Lis TV)) := parseHtml (serList server.1)
  match hydrate lw.prog tinyS modelMarkers 0 lw.fuel sc lw.body target server.2 true with
  | .hydrated _ body head log =>
    Json.mkObj [("outcome", "hydrated"), ("html", Json.str (canonD (dStripL body))),
      ("head", Json.str (canonD head)), ("adopted", toJson (log.all HAction.adopting)),
      ("actions", Json.arr (log.map actionJson).toArray)]
  | .recovered _ body head ws =>
    Json.mkObj [("outcome", "recovered"), ("html", Json.str (canonD body)),
      ("head", Json.str (canonD head)), ("warnings", toJson ws)]
  | .failed e ws =>
    Json.mkObj [("outcome", "failed"), ("warnings", toJson ws),
      ("error", match e with
        | .user v => Json.mkObj [("js", Json.str (Tiny.toStr v))]
        | .model m => Json.mkObj [("model", Json.str m)]
        | .hydrationFailed => "hydration_failed")]

/-- Whether the hypotheses of the theorems hold in a step (sec-annex-d-ssr-executable,
    sec-annex-d-ssr-theorems): `adm` (`tadmList` of the body and `progAdmB` of the program,
    `hadm` and `hP`), `healthy` (`Inst.healthyL`, `hh`), `tsep` (`Inst.tsepL`, `ht`) and `wf`
    (`wfList` of the body nodes, `hwf`) of the instance that the client mounts in the server's
    context. `tinyS_lawful` and `modelMarkers_ok` discharge `hL` and `hM`. -/
def hypsJson (lw : Lowered) (sc : Scope TV) : Json :=
  match mount lw.prog tinyS.srv 0 lw.fuel [] sc lw.body with
  | .ok is =>
    Json.mkObj [("adm", toJson (tadmList lw.body && progAdmB lw.prog)),
      ("healthy", toJson (Inst.healthyL is)), ("tsep", toJson (Inst.tsepL modelMarkers is)),
      ("wf", toJson (wfList .html (rootOut modelMarkers .root
        (dStripL (srvOfL modelMarkers is : List (DNode Unit))))))]
  | .error _ => Json.null

/-- `svelte-model ssr` on one input (sec-annex-d-ssr-executable). -/
def runSsr (j : Json) : Except String Json := do
  let lw ← lowerInput j
  let first := match lw.scopes with
    | sc :: _ => serverOf lw sc
    | [] => .error (.model "no step")
  let out := lw.scopes.map fun sc =>
    match serverOf lw sc with
    | .error e => errJson e
    | .ok (b, h) =>
      let body := String.ofList (serList b)
      let head := String.ofList (serList h)
      let parsed : List (DNode Unit) := parseHtml (serList b)
      let rend := match render lw.prog tinyS.srv lw.fuel sc lw.body with
        | .ok ts => [("html", Json.str (canon (Tree.stripL ts))),
            ("headHtml", Json.str (canon (headL ts)))]
        | .error e => [("html", errJson e)]
      let hyd := match first with
        | .ok s => [("hydrated", hydrateJson lw s sc)]
        | .error _ => []
      Json.mkObj ([("body", Json.str body), ("head", Json.str head),
        ("parsed", Json.str (canonD (dStripL parsed)))] ++ rend ++ hyd ++
        [("hyps", hypsJson lw sc)])
  pure (Json.mkObj [("steps", Json.arr out.toArray)])

/-- `svelte-model hydrate` on one input (sec-annex-d-ssr-executable). -/
def runHydrate (j : Json) : Except String Json := do
  let lw ← lowerInput j
  let si ← j.getObjValAs? Nat "server"
  let ci ← j.getObjValAs? Nat "client"
  let ssc ← match lw.scopes[si]? with
    | some s => pure s
    | none => throw "no such server step"
  let csc ← match lw.scopes[ci]? with
    | some s => pure s
    | none => throw "no such client step"
  match serverOf lw ssc with
  | .error e => pure (errJson e)
  | .ok s => pure (hydrateJson lw s csc)

/-- A single input object, or an array of them, answered by an array (sec-annex-d-ssr-executable). -/
def batch (f : Json → Except String Json) (j : Json) : Except String Json :=
  match j with
  | .arr items => pure (Json.arr (items.map fun i => match f i with
      | .ok o => o
      | .error e => Json.mkObj [("error", Json.mkObj [("input", Json.str e)])]))
  | _ => f j

/-- The commands of SvelteSSR (sec-annex-d-core-executable, sec-annex-d-ssr-executable). -/
def ssrCommands : List SvelteCore.Command :=
  [{ name := "ssr"
     summary := "server rendering: body and head HTML per step, with the client DOM and hydration"
     run := batch runSsr },
   { name := "hydrate"
     summary := "hydration of the server output of one step with the scope of another"
     run := batch runHydrate }]

end SvelteSSR.Cmd
