/-
  Annex D.12 (SvelteElements), package "01-source-text-12": the subcommand `elements-pkg-01-source-text-12` of
  `svelte-model` (tools/lean-packages/01-source-text-12.js). An input is one of:

  * `{component, comps, ns, pw, preserveComments, steps}`: a component, the components that it uses with the props that
    they declare, the compile options, and the values of the state for each step. The output has, for each value of the
    option `fragments`, the tree after each step (`render` with `mkHtml` and `mkTree`, updated by `updL`; null for
    `mkHtml` when the model of the HTML parser does not cover the template), and the
    server output of the first step (`serverHtml`); the nodes that the `svelte:head` elements render in each step
    (`renderHead`) and their server output in the first one; and whether the HTML parser gives the templates back (`mkChk`);
  * `{css}`: components with the compile option `css`, the attribute `css`, whether they are compiled as a custom
    element, and their style sheets: which of them the compiler returns (`Css.Src.comp`, `compile`), the style elements in
    the head of the document after a mount of the first one, which renders two instances of each other one (`run`), and those of the `head` of server rendering
    (`serverHead`);
  * `{dev}`: whether the operations of `Dev.ErrCase` that need no hydration report their error in this mode, for one
    input each that satisfies the condition, and what reading some global variables does (`Dev.readGlobal`).
-/
import SvelteElements.Pkg01SourceText12Parts
import SvelteElements.Pkg01SourceText12Css
import SvelteElements.Pkg01SourceText12Dev
import SvelteElements.Pkg22CustomRenderers03Command
import SvelteStyle.Pkg17Styling10Command
import SvelteRender.Pkg16SpecialElements09Command
import SvelteRender.Pkg11Bindings05Command
import SvelteRender.Pkg09ControlFlow05Command

namespace SvelteElements.Pkg01SourceText12.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Rows SvelteElements.Pkg22CustomRenderers03
open SvelteRender.Tiny (TV)
open SvelteElements.Pkg22CustomRenderers03.Cmd (tiny jsonVal scOf runT marksOf nodeJson)

/-! ## Rendering -/

/-- One update for each step, the first from nothing (the mount), under the fragment 0. -/
def steps (cfg : Cfg TV) (co : CompileRun) (mk : Creator) (src : List Node) :
    List (List (String × TV)) → Store Nat TV → List Nat → List (T TV Nat) → Nat → Except String (List Json)
  | [], _, _, _, _ => .ok []
  | s :: ss, st, marks, lay, len =>
    match render cfg co mk 200 src (scOf s) with
    | .error (.model m) => .error m
    | .error (.js v) => .error s!"exception {(Pkg22CustomRenderers03.Cmd.valJson v).compress}"
    | .ok ts =>
      let r := updL cfg 0 lay ts len
      match runT r.calls st len with
      | none => .error "invalid calls"
      | some (st', _) => do
        let marks := marks ++ marksOf len r.calls
        let rest ← steps cfg co mk src ss st' marks r.lay r.len
        return Json.arr (nodeJson st' marks 0).toArray :: rest

/-- The nodes of a component with the `<svelte:options>` elements that the front end takes out of the fragment. -/
def sourceOf (c : Component) : List Node := c.options.map .element ++ c.fragment

def nsOf : String → Except String Ns
  | "html" => .ok .html
  | "svg" => .ok .svg
  | "mathml" => .ok .mathml
  | s => .error s!"namespace {s}"

mutual
/-- A tree that has not been mounted, as `[name, attributes, children]`, `{"c": data}` or a text; markers give
    nothing. -/
def treeJson : T TV Unit → List Json
  | .text _ _ s => [.str s]
  | .comment _ _ m d => if m then [] else [Json.mkObj [("c", .str d)]]
  | .elem _ _ q items kids => [.arr #[.str q, .arr (items.map fun (k, v) =>
      .arr #[.str k, Pkg22CustomRenderers03.Cmd.valJson v]).toArray, .arr (treesJson kids).toArray]]
/-- `treeJson` for a list. -/
def treesJson : List (T TV Unit) → List Json
  | [] => []
  | t :: ts => treeJson t ++ treesJson ts
end

/-- A rendering of the command. -/
def runRender (j : Json) : Except String Json := do
  let c : Component ← j.getObjValAs? Component "component"
  let kids ← j.getObjValAs? (List Json) "comps"
  let comps ← kids.mapM fun k => do
    let name ← k.getObjValAs? String "name"
    let c : Component ← k.getObjValAs? Component "component"
    let ps ← k.getObjValAs? (List (String × Option String)) "props"
    return (name, ({ body := sourceOf c, props := ps.map fun (p, d) =>
      (p, d.map fun t => { kind := .expression, span := ⟨0, 0⟩, text := t }) } : CompSrc))
  let ns ← (← j.getObjValAs? (Option String) "ns").mapM nsOf
  let pw ← j.getObjValAs? (Option Bool) "pw"
  let preserve ← j.getObjValAs? Bool "preserveComments"
  let ss ← j.getObjValAs? (List (List (String × Json))) "steps"
  let ss ← ss.mapM fun s => s.mapM fun (k, v) => do return (k, ← jsonVal v)
  let cfg := tiny comps preserve false
  let co : CompileRun := { ns := ns, preserveWhitespace := pw }
  let src := sourceOf c
  let go (mk : Creator) := steps cfg co mk src ss (Store.empty.alloc 0 .fragment) [] [] 1
  let html : Json := match go mkHtml with
    | .ok l => .arr l.toArray
    | .error _ => .null
  let tree ← go mkTree
  let server ← match serverHtml cfg co 200 src (scOf (ss.headD [])) with
    | .ok s => pure (String.ofList s)
    | .error _ => .error "server"
  let head ← ss.mapM fun s => match renderHead cfg co mkTree 200 src (scOf s) with
    | .ok ts => .ok (Json.arr (treesJson ts).toArray)
    | .error _ => .error "head"
  let serverHead ← match renderHead cfg co mkId 200 src (scOf (ss.headD [])) with
    | .ok ts => pure (String.ofList (SvelteSSR.serList (srvL cfg ts)))
    | .error _ => .error "server head"
  return Json.mkObj [("head", .arr head.toArray), ("serverHead", .str serverHead), ("html", html), ("tree", .arr tree.toArray), ("server", .str server),
    ("safe", .bool (go mkChk).toBool)]

/-! ## Styles -/

/-- A component of `{css}`. -/
structure CssIn where
  opt : Option String := none
  attr : Option String := none
  customElement : Bool := false
  content : String
deriving FromJson

/-- The component of the model. -/
def CssIn.src (i : CssIn) : Except String Css.Src := do
  let o ← match i.opt with
    | none => pure none
    | some "injected" => pure (some Css.CssOpt.injected)
    | some "external" => pure (some Css.CssOpt.external)
    | some s => .error s!"css {s}"
  let base ← match ({ content := i.content, customElement := i.customElement } : SvelteStyle.Pkg17Styling10.CompIn).comp? with
    | some k => pure k
    | none => .error "a style sheet has a syntax error"
  return { opt := o, record := { css := i.attr }, base := base }

open SvelteStyle.Pkg17Styling10 in
/-- The components of `{css}`, each rendered twice by the first one. -/
def runCss (cs : List CssIn) : Except String Json := do
  let srcs ← cs.mapM CssIn.src
  let ks := (srcs.map Css.Src.comp).map compile
  let all := List.range ks.length
  let page : St := { nodes := [{ kind := .doc, parent := none, doc := 0 }, { kind := .head, parent := some 0, doc := 0 },
    { kind := .el "main" [] none, parent := some 0, doc := 0 }] }
  let s := run ks page [.mount 2 0 ((all.tail ++ all.tail).map fun c => .inst c []), .flush]
  let which (x : Content) : List Nat := all.filter fun c => ks[c]?.any fun k => k.content == x
  let server := (SvelteStyle.serverHead [] (rendered ks (all ++ all.tail))).filterMap fun x => match x with
    | .inr c => some c
    | .inl _ => none
  return Json.mkObj [("returned", toJson (ks.map fun k => k.returned.isSome)),
    ("client", toJson ((stylesIn s.nodes 1).flatMap which)), ("server", toJson server)]

/-! ## Development mode -/

/-- Whether a completion is the exception with a runtime error code. -/
def isErr {α : Type} (e : String) (r : Except TV α) : Bool := match r with
  | .error (.obj [("code", .str c)]) => c == e
  | _ => false

/-- The scope of the each block. -/
def itemScope : Scope Pkg09ControlFlow05.JV := [("x", .val (.num (.fin 1)))]

/-- The error codes with whether the operation of `Dev.ErrCase` throws them in a mode, for one input each. The operations
    that need a parent component, hydration or a server are tested with their chapters. -/
def devErrs (dev : Bool) : List (String × Bool) :=
  let c : Pkg10TemplateTags08.Cfg := ⟨.client, dev⟩
  let W := Pkg16SpecialElements09.Cmd.world dev []
  let fl : SvelteSSR.Pkg18SsrHydration06.Fl := ⟨dev, false⟩
  [("bind_invalid_checkbox_value", match Pkg11Bindings05.valueEffect Pkg11Bindings05.Cmd.ops (Pkg11Bindings05.Cmd.host []) dev
      Pkg11Bindings05.Cmd.ops.undef ⟨"checkbox", [], .tmpl .nil, none, none, none, "", []⟩ with
      | .error .checkbox => true
      | _ => false),
   ("component_api_changed", match (SvelteSSR.Pkg18SsrHydration06.mkObj fl 0 ["x"]).call "$set" with
      | .threw s => s == "component_api_changed"
      | _ => false),
   ("component_api_invalid_new", SvelteSSR.Pkg18SsrHydration06.checkTarget fl true == some "component_api_invalid_new"),
   ("each_key_volatile", match Dev.keyValue Pkg09ControlFlow05.oracle (Pkg09ControlFlow05.envOf { fresh := 100, iters := [] }) dev
        { kind := .expression, span := ⟨0, 0⟩, text := "[x]" } itemScope with
      | .error (.js (.intr s)) => s == "each_key_volatile"
      | _ => false),
   ("invalid_snippet", isErr "invalid_snippet" (Pkg10TemplateTags08.checkCallee c false false 0 .undef)),
   ("invalid_snippet_arguments", isErr "invalid_snippet_arguments" (Pkg10TemplateTags08.callFn c (.snippet 0) [])),
   ("snippet_without_render_tag", isErr "snippet_without_render_tag" (Pkg10TemplateTags08.str c (.host 0))),
   ("store_invalid_shape", match (SvelteStdlib.Pkg03Scoping05.storeGet
        { dev := dev, fixed := true, eager := false, callable := fun _ => false, sto := fun _ => ⟨fun _ => .throw .undef, fun _ => .throw .undef, fun _ => .throw .undef⟩, nDer := 0,
          der := fun _ => .ret .undef, nEff := 0, eff := fun _ => .ret .undef, tear := fun _ => none, life := fun _ _ => [],
          limit := 10 } .effect 0 0 (.num 1) (SvelteStdlib.Pkg03Scoping05.init (fun _ => .undef) (fun _ => .undef))).1 with
      | .err (.code s) => s == "store_invalid_shape"
      | _ => false),
   ("svelte_element_invalid_this_value", match (Pkg16SpecialElements09.checkThis W true (.bool true) 0).val with
      | .error (.js (.obj [("name", .str s)])) => s == "svelte_element_invalid_this_value"
      | _ => false)]

/-- `{dev}`. -/
def runDev (dev : Bool) (assigned : List (String × Nat)) (globals : List String) : Json :=
  Json.mkObj [("errors", Json.mkObj ((devErrs dev).map fun (k, b) => (k, .bool b))),
    ("globals", Json.mkObj (globals.map fun x => (x, match Dev.readGlobal dev true assigned x with
      | .value n => toJson n
      | .referenceError => "ReferenceError"
      | .error c => .str c)))]

/-- One input of the command. -/
def runOne (j : Json) : Except String Json := do
  if let .ok css := j.getObjVal? "css" then runCss (← fromJson? css)
  else if let .ok dev := j.getObjValAs? Bool "dev" then
    return runDev dev (← j.getObjValAs? (List (String × Nat)) "assigned") (← j.getObjValAs? (List String) "globals")
  else runRender j

/-- The subcommand (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-01-source-text-12"
  summary := "compile options that change the output: trees, server output, style sheets and development-only errors (SvelteElements/Pkg01SourceText12*.lean), sec-annex-d-elements"
  run := SvelteSSR.Cmd.batch runOne

end SvelteElements.Pkg01SourceText12.Cmd
