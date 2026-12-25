/-
  Annex D.8 (SvelteStyle): examples of the models of FullFix, FullAnalysis, FullErrors,
  FullSheet and FullRuntime, checked when the library is built (sec-annex-d-style-examples).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullCommand
import SvelteStyle.FullLiterals

namespace SvelteStyle.FullExamples

open SvelteStyle

private def rel (id : Nat) (c : Option Comb) (ss : List Simple) : Rel := ⟨id, c, ss⟩

/-! ### Components in NestedSiblings (sec-possibleelementsiblings) -/

/-- `{#if x}<C><i>t</i></C>{/if}<p>t</p>` -/
private def tComp : List Node :=
  [.cond [some [.comp [.el 1 "i" [] [.text]]]] 0, .el 2 "p" [] [.text]]
/-- `i + p { color: red }` -/
private def sComp : List Item :=
  [.rule [⟨10, [rel 11 none [.type "i" none], rel 12 (some .next) [.type "p" none]]⟩] [.decl "color" "red"]]

-- the first version of the model (like the reference implementation) prunes `i + p`; the
-- corrected NestedSiblings keeps it
#guard (prune sComp tComp).used == []
#guard (pruneFix sComp tComp).used == [10]

/-! ### Falsy values of Gather, step 3.a (sec-possibleattributevalues) -/

#guard gather false false (.and_ (.and_ .other (.lit "x")) (.lit "y")) == some ["", "y"]
#guard gatherFix false false (.and_ (.and_ .other (.lit "x")) (.lit "y")) ==
  some ["", "false", "NaN", "0", "y"]
#guard gatherFix false false (.or_ (.and_ .other (.lit "x")) (.lit "y")) ==
  some ["", "false", "NaN", "0", "x", "y"]

/-- `<p title={(u && 'x') && 'y'}>t</p>` with `u` being `0` -/
private def tFalsy : List Node :=
  [.el 1 "p" [.attr "title" (.chunks [.expr (.and_ (.and_ .other (.lit "x")) (.lit "y")) "0"])] [.text]]
/-- `p[title="0"] { color: red }` -/
private def sFalsy : List Item :=
  [.rule [⟨10, [rel 11 none [.type "p" none, .attr "title" (some .eq) (some "0") ""]]⟩] [.decl "color" "red"]]

#guard (prune sFalsy tFalsy).used == []
#guard (pruneFix sFalsy tFalsy).used == [10]

/-! ### Step 2.c.iii of ScopeComplexSelector (sec-scopecomplexselector) -/

/-- `:root:global(.x):has(p) { color: red }` -/
private def sRoot : List Item :=
  [.rule [⟨10, [rel 11 none [.pc "root" none, .pc "global" (some [⟨20, [rel 21 none [.cls "x"]]⟩]),
    .pc "has" (some [⟨30, [rel 31 none [.type "p" none]]⟩])]]⟩] [.decl "color" "red"]]
private def tRoot : List Node := [.el 1 "p" [] [.text]]

#guard (effective sRoot (prune sRoot tRoot)).map (fun r => listText "S" r.sel) == [":root.x.S:has(p:where(.S))"]
#guard (effectiveFix sRoot (pruneFix sRoot tRoot)).map (fun r => listText "S" r.sel) ==
  [":root.x:has(p:where(.S))"]

/-! ### Early errors (sec-style-early-errors-list) -/

/-- `.x :global, .y { z { color: red } }` -/
private def sMixed1 : List Item :=
  [.rule [⟨10, [rel 11 none [.cls "x"], rel 12 (some .desc) [.pc "global" none]]⟩, ⟨13, [rel 14 none [.cls "y"]]⟩]
    [.rule [⟨15, [rel 16 none [.type "z" none]]⟩] [.decl "color" "red"]]]
/-- `.y, .x :global { z { color: red } }` -/
private def sMixed2 : List Item :=
  [.rule [⟨13, [rel 14 none [.cls "y"]]⟩, ⟨10, [rel 11 none [.cls "x"], rel 12 (some .desc) [.pc "global" none]]⟩]
    [.rule [⟨15, [rel 16 none [.type "z" none]]⟩] [.decl "color" "red"]]]

#guard sheetErrors sMixed1 == ["css_global_block_invalid_list"]
#guard sheetErrors sMixed2 == ["css_global_block_invalid_list"]
#guard sheetErrors [.rule [⟨1, [rel 2 (some .child) [.type "p" none]]⟩] []] == ["css_selector_invalid"]
#guard sheetErrors [.rule [⟨1, [rel 2 none [.pc "global" none]]⟩] [.decl "color" "red"]] ==
  ["css_global_block_invalid_declaration"]
#guard sheetErrors [.rule [⟨1, [rel 2 none [.type "p" none]]⟩] [.rule [⟨3, [rel 4 (some .child) [.type "b" none]]⟩] []]] == []

/-! ### Keyframes (sec-css-keyframes-effective) -/

private def sKf : List Item :=
  [.at "-webkit-keyframes" "k" (some []),
   .rule [⟨1, [rel 2 none [.type "p" none]]⟩] [.decl "-webkit-animation" "k 1s, kk 2s"]]

#guard kfRules false (kfSheet (fun p => "svelte-h-" ++ p) sKf) == [(false, "svelte-h-k")]
#guard animValues (kfSheet (fun p => "svelte-h-" ++ p) sKf) == ["svelte-h-k 1s, kk 2s"]
#guard kfEffName (fun p => "svelte-h-" ++ p) false "-global-k" == "k"
#guard kfEffName (fun p => "svelte-h-" ++ p) true "k" == "k"

-- the name of an at-rule is its prelude without comments and surrounding white space
#guard kfName " /* two */ two /* x; y */ " == "two"
#guard kfEffName (fun p => "svelte-h-" ++ p) false "/* c */ -global-k" == "k"
#guard localKeyframes [.at "keyframes" "/* two */ two" (some []), .at "keyframes" "/* */-global-k" none] == ["two"]

/-- A value rewritten with the local keyframes name `k`. -/
private def kv (v : String) : String := kfValue (fun p => "svelte-h-" ++ p) ["k"] v

-- `!` and comments delimit, delimiters inside comments and strings do not (css.keyframes.reference)
#guard kv "k!important" == "svelte-h-k!important"
#guard kv "other, k!important" == "other, svelte-h-k!important"
#guard kv "k/* x */" == "svelte-h-k/* x */"
#guard kv "/* a; k */ k" == "/* a; k */ svelte-h-k"
#guard kv "/*/k*/k" == "/*/k*/svelte-h-k"
#guard kv "\"k\", ' k ' k" == "\"k\", ' k ' svelte-h-k"
#guard kv "k\\!important" == "k\\!important"
#guard kv "k / k" == "svelte-h-k / svelte-h-k"
#guard kv "" == ""

/-! ### Custom properties (sec-component-custom-properties-client) -/

#guard styleGet (applyCustomProps [("display", "contents")] [("--a", some "1"), ("--b", none), ("--a", some "")]) "--a" == none
#guard styleGet (applyCustomProps [("display", "contents")] [("--a", some "1"), ("--b", some "2")]) "--b" == some "2"
#guard (wrapperOf .svg [("--a", ())]).map (·.tag) == some "g"
#guard (wrapperOf .html [("--a", ())]).map (·.style) == some [("display", "contents")]
#guard (wrapperOf .html [("a", ())]).isNone

/-! ### Typed literals in Gather, steps 1 and 3.a (sec-possibleattributevalues) -/

/-- `<p title={0 && 'x'}>t</p>`: the model's literal `"%0"` stands for the Number `0`
    (`literals` of `css-full`) -/
private def tLit0 : List Node :=
  [.el 1 "p" [.attr "title" (.chunks [.expr (.and_ (.lit "%0") (.lit "x")) "0"])] [.text]]
/-- `<p title={false && 'x'}>t</p>` -/
private def tLitF : List Node :=
  [.el 1 "p" [.attr "title" (.chunks [.expr (.and_ (.lit "%f") (.lit "x")) "false"])] [.text]]
/-- `p[title="false"] { color: red }` -/
private def sFalse : List Item :=
  [.rule [⟨10, [rel 11 none [.type "p" none, .attr "title" (some .eq) (some "false") ""]]⟩] [.decl "color" "red"]]

-- with the typed literals the corrected analysis keeps `p[title="0"]` and `p[title="false"]`
-- (the value of the attribute is `"0"`, `"false"`); the first version, like the reference
-- implementation, stringifies literals and prunes them (sec-annex-f-css-gather-falsy)
#guard (pruneFixWith [("%0", .num "0")] sFalsy tLit0).used == [10]
#guard (pruneFixWith [("%f", .bool false)] sFalse tLitF).used == [10]
#guard (pruneFixWith [("%0", .big "0")] sFalsy tLit0).used == [10]
#guard (prune sFalsy tLit0).used == []
#guard (prune sFalse tLitF).used == []
#guard gatherFixWith [("%0", .num "0")] false false (.and_ (.lit "%0") (.lit "x")) == some ["0", "x"]
#guard gatherFixWith [("%e", .str "")] false false (.and_ (.lit "%e") (.lit "x")) == some ["", "x"]
#guard gatherFixWith [("%1", .num "1")] false false (.and_ (.lit "%1") (.lit "x")) == some ["x"]

/-! ### Nested style elements (sec-nested-style-elements) -/

/-- `<div><style></style></div>` -/
private def tStyle : List Node := [.el 1 "div" [] [.el 2 "style" [] []]]
/-- `div > style { color: red }` -/
private def sStyle : List Item :=
  [.rule [⟨10, [rel 11 none [.type "div" none], rel 12 (some .child) [.type "style" none]]⟩] [.decl "color" "red"]]

-- the nested style element is matched and bears the scope (css.nested-style.element)
#guard (pruneFix sStyle tStyle).used == [10]
#guard (pruneFix sStyle tStyle).els.contains 2

/-! ### Bare `:global` with a leading combinator (sec-style-early-errors-global-block) -/

-- `> :global.x { color: red }` at the top level: modifier-start and combinator both apply
#guard sheetErrors [.rule [⟨1, [rel 2 (some .child) [.pc "global" none, .cls "x"]]⟩] [.decl "color" "red"]] ==
  ["css_selector_invalid", "css_global_block_invalid_modifier_start", "css_global_block_invalid_combinator"]

end SvelteStyle.FullExamples
