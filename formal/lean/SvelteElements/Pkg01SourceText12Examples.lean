/-
  Annex D.12 (SvelteElements), package "01-source-text-12": the hypotheses of the theorems are satisfiable, and the
  conclusions are not empty (sec-annex-d-lean-checking). The development-only errors have theirs in
  `Pkg01SourceText12DevCover.lean`.
-/
import SvelteElements.Pkg01SourceText12Options
import SvelteElements.Pkg01SourceText12Parts
import SvelteElements.Pkg01SourceText12Css
import SvelteElements.Pkg22CustomRenderers03Examples
import SvelteStyle.Pkg17Styling10Examples

namespace SvelteElements.Pkg01SourceText12.Examples

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt SvelteRender.Rows SvelteElements.Pkg22CustomRenderers03
open SvelteRender.Tiny (TV)
open SvelteElements.Pkg22CustomRenderers03.Examples (sp js aExpr aText aBare el exWith)
open SvelteElements.Pkg22CustomRenderers03.Cmd (scOf)
open SvelteSSR (Str DNode)

set_option autoImplicit false

def tx (s : String) : Node := .text ⟨s, s, sp⟩

/-- `<svelte:options namespace="…" />`. -/
def optNs (uri : String) : Node := el .options "svelte:options" [.attribute (aText "namespace" uri)] []

/-- `  a <!--k--> <svelte:element this={t}></svelte:element>`: no element determines the namespace. -/
def body : List Node :=
  [tx "  a ", .comment ⟨"k", sp⟩, tx " ", el (.special .element) "svelte:element" [.attribute (aExpr "this" "t")] []]

/-- `<div title="t"> b </div>{#if v}<b></b>{/if}`. -/
def html : List Node :=
  [el .regular "div" [.attribute (aText "title" "t")] [tx " b "],
   .ifBlock { branches := [{ test := js "v", body := [el .regular "b" [] []], span := sp }], alternate := none, span := sp }]

def sc1 : EScope TV := scOf [("v", .bool false), ("t", .str "a")]
def sc2 : EScope TV := scOf [("v", .bool true), ("t", .str "g")]

/-- A token as text. -/
def showTok : Tok TV → String
  | .ch c => c.toString
  | .comment d => "<!--" ++ String.ofList d ++ "-->"
  | .open_ q _ => "<" ++ q ++ ">"
  | .close => "</>"

/-- What a component shows, as text. -/
def shows (pc : Bool) (co : CompileRun) (mk : Creator) (src : List Node) (sc : EScope TV) : Option String :=
  (render (exWith pc) co mk 40 src sc).toOption.map fun ts => String.join ((toksL ts).map showTok)

/-! ## Rendering: the hypothesis `mkChk` holds, and each option changes the result -/

example : shows false {} mkChk body sc1 = some "a <h:a></>" := by decide +kernel
-- options.namespace
example : shows false { ns := some .svg } mkChk body sc1 = some "a <s:a></>" := by decide +kernel
-- options.preserve-comments
example : shows true {} mkChk body sc1 = some "a <!--k--> <h:a></>" := by decide +kernel
-- options.preserve-whitespace
example : shows false { preserveWhitespace := some true } mkChk body sc1 = some "  a  <h:a></>" := by decide +kernel
-- options.element.namespace-uri, options.element.no-output
example : shows false {} mkChk (optNs "http://www.w3.org/2000/svg" :: body) sc1 = some "a <s:a></>" := by decide +kernel
example : shows false {} mkChk (body ++ [optNs "http://www.w3.org/1998/Math/MathML"]) sc1 = some "a <m:a></>" := by
  decide +kernel
example : (resolveRun {} (shortSrc [optNs "http://www.w3.org/2000/svg"])).ns = .svg := by decide +kernel
example : shows false {} mkTree html sc2 = some "<h:div>b</><h:b></>" := by decide +kernel

/-- The hypothesis of `fragments_same_run` holds for a mount and an update. -/
theorem run_ok : ∃ r, runO (exWith true) {} mkChk 40 html [sc1, sc2] 0 1 = .ok r ∧ r.calls ≠ [] := by
  obtain ⟨r, h, e⟩ := Pkg22CustomRenderers03.Examples.ok_of (x := runO (exWith true) {} mkChk 40 html [sc1, sc2] 0 1)
    (f := fun r => r.calls.isEmpty) (b := false) (by decide +kernel)
  exact ⟨r, h, fun h => by simp [h] at e⟩
example := fun r (h : runO (exWith true) {} mkChk 40 html [sc1, sc2] 0 1 = .ok r) => fragments_same_run _ _ h

/-! ## The hypotheses about the options -/

theorem gs (W : Known) (s : List (String × TV)) : GS W (scOf s) := gs_vb W s

example : AllOK (exWith true) { ns := some .svg } { ns := some .svg } body :=
  known_compile _ _ rfl rfl (by intro s hs; simp [exWith, Pkg22CustomRenderers03.Cmd.tiny] at hs; subst hs; decide +kernel)
example : AllOK (exWith true) { preserveWhitespace := some true } { pw := true } body :=
  known_preserve _ _ rfl rfl (by intro s hs; simp [exWith, Pkg22CustomRenderers03.Cmd.tiny] at hs; subst hs; decide +kernel)
example : (recordOpts body).ns = none ∧ (recordOpts body).preserveWhitespace = none := by decide +kernel

/-- `NoElem` from a decidable condition. -/
theorem noElem_of (c : ClsCtx) (ns : List Node)
    (h : (ns.all fun n => (Markup.leavesOf (nnodeOf c 100000 n)).all fun l => match l with
      | .elem _ => false
      | _ => true) = true) : NoElem c ns := by
  intro n hn l hl k e
  subst e
  have := List.all_eq_true.mp (List.all_eq_true.mp h n hn) _ hl
  cases this

/-- `a{#if v}b{/if}`. -/
def texts : List Node :=
  [tx "a", .ifBlock { branches := [{ test := js "v", body := [tx "b"], span := sp }], alternate := none, span := sp }]
example : NoElem (rootCtxCo { ns := some .svg } texts).cls texts := noElem_of _ _ (by decide +kernel)
example : partNs (rootQ { ns := some .svg } texts sc1) = .svg :=
  root_undetermined _ _ _ (noElem_of _ _ (by decide +kernel))
example : (∀ n ∈ html, seFree 100000 n = true) := by decide +kernel
example : partNs (rootQ { ns := some .svg } html sc1) = .html := by decide +kernel

/-! ## Any HTML parser, and components with different options -/

/-- `<p>b</p>`: the model of the HTML parser does not cover `p`. -/
def para : List Node := [el .regular "p" [] [tx "b"]]
example : shows false {} mkChk para sc1 = none := by decide +kernel

/-- A parser that gives back the template of `para`, as that of the HTML standard does. -/
def pParser : Str → List DN := fun _ => [.element .html ['p'] [] [] [.text ['b']]]
theorem para_kept : ∃ r, runO (exWith true) {} (mkKeeps pParser) 40 para [sc1] 0 1 = .ok r := by
  have h : ∀ sk, sk = [DNode.element Ns.html ['p'] [] [] [DNode.text ['b']]] → mkKeeps pParser .html sk = some sk := by
    intro sk h; subst h; unfold mkKeeps; exact ite_eq_left rfl
  have h1 : render (exWith true) {} (mkKeeps pParser) 40 para sc1 = render (exWith true) {} mkId 40 para sc1 := by
    show evF _ _ _ (39 + 1) _ = evF _ _ _ (39 + 1) _
    simp only [evF]
    congr 1
    funext sc
    rw [show partNs (rootQ {} para sc1) = .html from by decide +kernel, h _ (by with_unfolding_all rfl)]
    rfl
  obtain ⟨ts, h2, _⟩ := Pkg22CustomRenderers03.Examples.ok_of (x := render (exWith true) {} mkId 40 para sc1)
    (f := fun r => r.isEmpty) (b := false) (by decide +kernel)
  refine ⟨runUI (exWith true) 0 [] [ts] 1, ?_⟩
  simp only [runO, renders, h1, h2]; rfl
example := fun r (h : runO (exWith true) {} (mkKeeps pParser) 40 para [sc1] 0 1 = .ok r) =>
  fragments_any_parser _ _ pParser h (fun _ => by simp)

/-- `<svelte:element this={t}></svelte:element>` with `namespace="svg"`, and a component `C` without the attribute. -/
def mixed : List Node :=
  [optNs "http://www.w3.org/2000/svg", el (.special .element) "svelte:element" [.attribute (aExpr "this" "t")] [],
   el .component "C" [] []]
/-- The component `C`. -/
def mixCfg : Cfg TV := { exWith true with comps := [("C", { body :=
  [.comment ⟨"k", sp⟩, tx " ", el (.special .element) "svelte:element" [.attribute (aText "this" "a")] []], props := [] })] }
example : ((render mixCfg {} mkTree 40 mixed sc1).toOption.map fun ts => String.join ((toksL ts).map showTok)) =
    some "<s:a></><!--k--> <h:a></>" := by decide +kernel
/-- The hypotheses of `render_shows` and `root_dyn` hold for it, without any fact known of all components. -/
example : AllOK mixCfg {} {} mixed :=
  ⟨⟨fun _ h => (by cases h), fun h => (by cases h)⟩, fun _ _ => ⟨fun _ h => (by cases h), fun h => (by cases h)⟩⟩
example {ts : List (T TV Unit)} (h : render mixCfg {} mkTree 40 mixed sc1 = .ok ts) :=
  root_dyn mixCfg {} {} ((render_shows mixCfg {} {} ⟨⟨fun _ h => (by cases h), fun h => (by cases h)⟩,
    fun _ _ => ⟨fun _ h => (by cases h), fun h => (by cases h)⟩⟩ (gs _ _)).1 h)
    (e := { form := .special .element, name := "svelte:element", nameSpan := sp, attributes := [.attribute (aExpr "this" "t")],
            children := [], ending := .endTag, span := sp }) (by simp [mixed, el]) rfl

/-- `<svelte:head><!--k--><b></b></svelte:head>`. -/
def withHead : List Node := [el (.special .head) "svelte:head" [] [.comment ⟨"k", sp⟩, el .regular "b" [] []]]
example : ((renderHead (exWith true) {} mkTree 40 withHead sc1).toOption.map fun ts => String.join ((toksL ts).map showTok)) =
    some "<!--k--><h:b></>" := by decide +kernel
example : ((renderHead (exWith false) {} mkTree 40 withHead sc1).toOption.map fun ts => String.join ((toksL ts).map showTok)) =
    some "<h:b></>" := by decide +kernel

/-! ## The server -/

/-- The server output of the example, whose parse is what it was written from. -/
example : (serverHtml (exWith true) {} 40 html sc2).toOption.map String.ofList =
    some "<div title=\"t\">b</div><b></b><!---->" := by decide +kernel
example : ((render (exWith true) {} mkId 40 html sc2).toOption.map fun ts => SvelteSSR.wfList .html (srvL (exWith true) ts)) =
    some true := by decide +kernel

/-! ## Styles -/

section css
open SvelteStyle.Pkg17Styling10

/-- An application of `css_injected` and `css_external` with every hypothesis discharged: the component 1 has the attribute,
    and the component 0 the default. -/
def srcs : List Css.Src := [{ base := exX }, { record := { css := some "injected" }, base := exB }]

example := Css.css_injected srcs 1 _ rfl rfl rfl
example := (Css.css_injected srcs 1 _ rfl rfl rfl).2.1 exPage 2 0 1 _ exFree rfl exRoot2 rfl rfl rfl 0 [.inst 1 []]
  (by simp [SvelteStyle.Pkg17Styling10.instsL, SvelteStyle.Pkg17Styling10.instsO])
example := Css.css_external srcs 0 _ rfl rfl rfl
example := (Css.css_external srcs 0 _ rfl rfl rfl).2.1 exPage exFree rfl [.mount 2 0 [.inst 1 []], .flush] 1
end css

end SvelteElements.Pkg01SourceText12.Examples
