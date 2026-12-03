/-
  Annex D.6 (SvelteRender), row 01: `#guard` runs of `lowerComponentCo`, the lowering of `render`
  started from the root context of the resolved compile options `namespace` and
  `preserveWhitespace` (sec-annex-d-render-rows-options). They show that the theorems of
  SvelteRender/RowsOptionsLower.lean are not vacuous: without `preserveWhitespace` the texts of
  the DOM differ from those of the template, with it they do not; the compile option `namespace`
  changes the namespace of a `svelte:element` that no element encloses, unless
  `<svelte:options namespace>` or an `xmlns` attribute decides it. These are checks of
  definitions on fixed inputs, not theorems.
-/
import SvelteRender.UnifyExamples
import SvelteRender.RowsOptionsLower

namespace SvelteRender.Rows.Examples

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Unify.Examples SvelteRender.Rows

/-- The texts of a lowered list, at any depth (up to `fuel`) of elements and blocks
    (sec-expression-tag-runtime). -/
def textsOf : Nat → List RNode → List String
  | 0, _ => []
  | fuel + 1, r => r.flatMap fun n => match n with
    | .text ps => ps.filterMap fun p => match p with
      | .text d => some d
      | _ => none
    | .element _ _ _ cs | .dynamic _ _ _ cs | .key _ cs | .boundary _ cs => textsOf fuel cs
    | .ifb _ c a => textsOf fuel c ++ textsOf fuel a
    | _ => []

/-- The namespaces of the `svelte:element` nodes of a lowered list, outside element content, up
    to depth `fuel` (sec-svelteelementnamespace). -/
def dynNs : Nat → List RNode → List Ns
  | 0, _ => []
  | fuel + 1, r => r.flatMap fun n => match n with
    | .dynamic ns _ _ _ => [ns]
    | .ifb _ c a => dynNs fuel c ++ dynNs fuel a
    | .key _ cs | .boundary _ cs => dynNs fuel cs
    | _ => []

/-- The texts of the lowering with the compile options `co` (sec-resolvecomponentoptions). -/
def textsCo (co : CompileRun) (frag : List Node) : List String :=
  match (lowerComponentCo co [] Tiny.renderCall frag).run {} with
  | .ok (r, _) => textsOf 8 r
  | .error e => [e]

/-- The namespaces of the `svelte:element` nodes of the lowering with the compile options `co`
    (sec-resolvecomponentoptions, sec-svelteelementnamespace). -/
def dynCo (co : CompileRun) (frag : List Node) : List Ns :=
  match (lowerComponentCo co [] Tiny.renderCall frag).run {} with
  | .ok (r, _) => dynNs 8 r
  | .error _ => []

/-- An attribute whose value is a single expression (sec-attributes). -/
def exprAttr (name e : String) : AttrItem :=
  .attribute { name := name, nameSpan := sp, value := .expression (js e) false sp, span := sp }

/-- A template with white space inside and around text nodes (sec-cleanfragmentnodes). -/
def spaced : List Node := [el "p" [txt "  a   b  "], ex "x", txt "  c  "]

/- Default options: CleanFragmentNodes trims the texts, which are then not texts of the template. -/
#guard textsCo {} spaced == ["a   b", "  c"]
/- options.preserve-whitespace: the compile option keeps every text as written
    (`lowerCo_preserve_compile`). -/
#guard textsCo { preserveWhitespace := some true } spaced == ["  a   b  ", "  c  "]
/- options.combine.element-wins: `<svelte:options preserveWhitespace={false}>` wins over the
    compile option. -/
#guard textsCo { preserveWhitespace := some true }
    (mk .options "svelte:options" [exprAttr "preserveWhitespace" "false"] [] :: spaced) ==
  ["a   b", "  c"]

/-- A `svelte:element` that no element encloses, below a block (sec-svelteelementnamespace). -/
def dynIf : List Node := [ifb "c" [mk (.special .element) "svelte:element" [thisAttr "'rect'"] []]]

/- options.namespace, ns.option: the compile option is the namespace of step 3
    (`lowerCo_namespace_compile`). -/
#guard dynCo {} dynIf == [.html]
#guard dynCo { ns := some .svg } dynIf == [.svg]
/- options.combine.element-wins: `<svelte:options namespace="html">` wins. -/
#guard dynCo { ns := some .svg } (mk .options "svelte:options" [textAttr "namespace" "html"] [] :: dynIf) ==
  [.html]
/- Step 1: an `xmlns` attribute decides the namespace whatever the option. -/
#guard dynCo { ns := some .svg }
    [mk (.special .element) "svelte:element"
      [thisAttr "'div'", textAttr "xmlns" "http://www.w3.org/1999/xhtml"] []] == [.html]

end SvelteRender.Rows.Examples
