/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-02": the hypotheses of the theorems are
  satisfiable, and the conclusions are not empty (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg22CustomRenderers02Command
import SvelteElements.Pkg22CustomRenderers01Examples

namespace SvelteElements.Pkg22CustomRenderers02.Examples

open SvelteCore SvelteStatic SvelteStatic.Unified
open SvelteElements.Pkg22CustomRenderers01
open SvelteElements.Pkg22CustomRenderers02

def sp (n : Nat) : Span := ⟨n, n + 1⟩

/-- An input without facts, in legacy mode or in runes mode. -/
def exInput (runes : Bool) (o : ROpt) : UInput :=
  Cmd.mkInput
    { «syntax» := { externals := [], fragments := [⟨.expression, sp 20, .identifier "a", [], [], false, []⟩] },
      «static» := { bound := [], sites := [] },
      codes := (default : CodesTable).toJsCodes, compileOptions := .object [] }
    [⟨"runes", .bool runes⟩, ⟨"css", .string "injected"⟩] .undefined o "Main.svelte"

/-- The option of the examples. -/
def exOpt : ROpt := .value (.string "kit")

/-- `<name ...items>` with children. -/
def el (form : ElementForm) (name : String) (items : List AttrItem) (children : List Node)
    (n : Nat) : Node :=
  .element { form, name, nameSpan := sp n, attributes := items, children, ending := .endTag, span := sp n }

def dir (kind : DirectiveKind) (name : String) (n : Nat) : Directive :=
  { kind, name, modifiers := [], value := none, nameSpan := sp n, span := sp n }

/-- `<p>` with a `div` in it, which has a `bind:this`, an `on:` and a `transition:` directive, in a
    key block. -/
def exNodes : List Node :=
  [.keyBlock { expression := ⟨.expression, sp 1, "k"⟩, span := sp 0, body :=
    [el .regular "p" [] [el .regular "div"
      [.directive (dir .bind "this" 10), .directive (dir .on "click" 11),
       .directive (dir .transition "f" 12)] [] 3] 2] }]

/-- The hypotheses `hu` and `hm` of the theorems hold for the examples, for both modes. -/
example (runes : Bool) (ns : List Node) :
    Input (exInput runes exOpt) [⟨"runes", .bool runes⟩, ⟨"css", .string "injected"⟩] .undefined exOpt
      "Main.svelte" ∧
    moduleOf (exInput runes exOpt) exOpt "Main.svelte" (exComp [] ns) = .ok (.module "kit") ∧
    (exComp [] ns).options.length ≤ 1 ∧
    (optAttr (exComp [] ns) "customRenderer" = none ∨ (exOpt.at "Main.svelte").truthy = true) := by
  refine ⟨⟨rfl, rfl⟩, ?_, Nat.zero_le _, .inl rfl⟩
  unfold moduleOf exOpt
  rw [select_string _ "Main.svelte" (exComp [] ns) "kit" (by simp [Options.isRelativePath]) rfl]

/-- The hypotheses of `restrict_dom_components`: the module is null with the option `true`. -/
example (ns : List Node) : moduleOf (exInput true (.value (.bool true))) (.value (.bool true))
    "Main.svelte" (exComp [] ns) = .ok .null := by
  unfold moduleOf
  rw [select_true _ "Main.svelte" (exComp [] ns) rfl]

/-- The hypotheses `ho`, `hf`, `hd` and `hk` of the `restrict_*` theorems hold for an element that is
    nested in a block and in another element. -/
example : ∃ e : Element, Occurs (.element e) exNodes ∧ e.form = .regular ∧
    AttrItem.directive (dir .bind "this" 10) ∈ e.attributes ∧
    AttrItem.directive (dir .on "click" 11) ∈ e.attributes ∧
    AttrItem.directive (dir .transition "f" 12) ∈ e.attributes :=
  ⟨_, .inside (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
      (.inside (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
        (.here (List.mem_singleton.mpr rfl))),
    rfl, by simp, by simp, by simp⟩

/-- A component of allowed constructs: a component with `bind:this`, an element with `use:`,
    `class:` and `style:`, in a `svelte:boundary`. -/
def exAllowed : List Node :=
  [el (.special .boundary) "svelte:boundary" []
    [el .component "Child" [.directive { dir .bind "this" 10 with
        value := some (.expression ⟨.expression, sp 20, "a"⟩ false (sp 20)) }] [] 3,
     el .regular "box" [.directive (dir .use "act" 11), .directive (dir .class_ "x" 12),
       .directive (dir .style "y" 13)] [] 4] 2]

/-- The hypothesis `hall` of `accepted` holds for it. -/
example : AllowedComponent (exComp [] exAllowed) := by
  refine ⟨rfl, ?_⟩
  have leaf : ∀ n, Occurs n [] → False := by
    intro n h; cases h with
    | here h => cases h
    | inside h => cases h
  intro n h
  cases h with
  | here h =>
    simp only [exComp, exAllowed, List.mem_singleton] at h; subst h; rfl
  | inside h hf h2 =>
    simp only [exComp, exAllowed, List.mem_singleton] at h; subst h
    simp only [el, XCtx.childFragments, List.mem_singleton] at hf; subst hf
    cases h2 with
    | here h => simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl
    | inside h hf h2 =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;>
        (simp only [XCtx.childFragments, List.mem_singleton] at hf; subst hf; exact (leaf _ h2).elim)

/-- The codes of a check. -/
def codes (ds : List UDiag) : List String := ds.map (·.code.name)

-- by evaluation, since the rules are defined by well-founded recursion, which the kernel does not
-- unfold: the restricted constructs are errors in both modes, and the relaxed codes are gone, while
-- the DOM component has the relaxed codes and no `incompatible_with_custom_renderer`
#guard [true, false].all fun r =>
  let u := exInput r exOpt
  let c := exComp [] exNodes
  let d := asDom u [⟨"runes", .bool r⟩, ⟨"css", .string "injected"⟩] .undefined "Main.svelte"
  (codes (checkUnifiedFull u c)).count "incompatible_with_custom_renderer" == 3 &&
    !(codes (checkUnifiedFull u c)).contains "node_invalid_placement" &&
    (codes (checkUnifiedFull d c)).contains "node_invalid_placement" &&
    !(codes (checkUnifiedFull d c)).contains "incompatible_with_custom_renderer"
-- the hypothesis `hdom` of `accepted` holds for `exAllowed`, and there is no error (`Child` is not
-- declared, which is not a compile error)
#guard [true, false].all fun r =>
  let u := exInput r exOpt
  let c := exComp [] exAllowed
  let d := asDom u [⟨"runes", .bool r⟩, ⟨"css", .string "injected"⟩] .undefined "Main.svelte"
  (checkUnifiedFull d c).all (fun x => x.severity != .error) &&
    (checkUnifiedFull u c).all (fun x => x.severity != .error)
-- an accessibility warning of a DOM component that a custom renderer component does not have
#guard
  let c := exComp [] [el .regular "img" [] [] 1]
  let u := exInput true exOpt
  let d := asDom u [⟨"runes", .bool true⟩, ⟨"css", .string "injected"⟩] .undefined "Main.svelte"
  codes (checkUnifiedFull d c) == ["a11y_missing_attribute"] && (checkUnifiedFull u c).isEmpty

/-! ## Styles -/

/-- The values of `css_option_checked`, and one that is not accepted. -/
example : ∃ v v', v = OptValue.string "injected" ∧ v' = OptValue.undefined ∧ v ≠ v' :=
  ⟨_, _, rfl, rfl, by simp⟩
#guard cssAccepted (.string "injected") && cssAccepted .undefined &&
  cssAccepted (.function (.string "external")) && !cssAccepted (.string "none")

/-- A project with `css: "injected"` whose component has a `<style>` element. -/
def exStyled (o : ROpt) : Project :=
  { exProject o { exComp [] Pkg22CustomRenderers01.exNodes with styles := [Cmd.aStyle] } with
    base := [⟨"css", .string "injected"⟩] }

-- a mount of `mount_not_injected` with one instance and no style element, and the same component as a
-- DOM component (`mount_injected`), which has one
#guard match mountCompL (exStyled (.value (.string "kit"))) 9 .dom exPath with
  | .ok (_, ps) => ps == [exPath] &&
      (stylesAfter (exStyled (.value (.string "kit"))) (fun _ => .document 0) [] ps).isEmpty
  | .error _ => false
#guard match mountCompL (exStyled (.value .undefined)) 9 .dom exPath with
  | .ok (_, ps) => ps == [exPath] &&
      (stylesAfter (exStyled (.value .undefined)) (fun _ => .document 0) [] ps) == [(.head 0, 0)]
  | .error _ => false

/-- The hypothesis `hr` of `mount_not_injected`. -/
example (c : Component) (h : optAttr c "customRenderer" = none) :
    ((exStyled (.value (.string "kit"))).rendererModule exPath c).2 = .ok (.module "kit") := by
  unfold Project.rendererModule exStyled exProject
  rw [select_string _ (fileName exPath) c "kit" (by simp [Options.isRelativePath]) h]

open SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext SvelteElements.CE.CEInt in
/-- The hypothesis `h` of `custom_element_not_injected` holds for the document without operations of
    any classes and elements. -/
example {V : Type} [BEq V] (cls : Nat → Cls V) (hs : List (Nat × ShadowCfg × Root)) :
    ∃ d, drun cls (Doc.new hs) [] = .ok d := ⟨_, rfl⟩

/-! ## `textarea` -/

namespace Area

/-- `value="w"`. -/
def exValue : AttrItem :=
  .attribute { name := "value", nameSpan := sp 1, value := .chunks .double [.text "w" "w" (sp 2)],
               span := sp 1 }

open SvelteRender SvelteElements SvelteElements.Ext SvelteElements.Ext.Blk

/-- `<textarea value="w"> child{v}</textarea>`. -/
def exArea : Element :=
  { form := .regular, name := "textarea", nameSpan := sp 0,
    attributes := [exValue],
    children := [.text ⟨" child", " child", sp 3⟩, .expressionTag ⟨⟨.expression, sp 5, "v"⟩, sp 4⟩],
    ending := .endTag, span := sp 0 }

/-- The hypotheses `hform`, `hname` and `hr` of `lower_textarea`. -/
example : exArea.form = .regular ∧ exArea.name = "textarea" ∧
    (∀ x ∈ exArea.children, Textarea.isRunNode x = true) := by
  refine ⟨rfl, rfl, ?_⟩
  intro x hx
  simp only [exArea, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rfl

-- `h` of `lower_textarea`: the lowering succeeds
#guard ((Unify.lowerNodeU [] Tiny.renderCall 9 {} .html (.element exArea)).run {}).toOption.isSome

/-- The child of the `textarea` with the nodes `ns` in the source text, by the lowering. -/
def exKids (ns : List Node) : Option (List RNode) :=
  match ((Unify.lowerNodeU [] Tiny.renderCall 9 {} .html
    (.element { exArea with children := ns })).run {}).toOption with
  | some ([.element _ _ _ kids], _) => some kids
  | _ => none

/-- The text of the parts, with `{}` for an expression. -/
def exText : Option (List RNode) → Option (List (List String))
  | some kids => some (kids.map fun k => match k with
    | .text ps => ps.map fun p => match p with | .text s => s | .expr _ => "{}"
    | _ => [])
  | none => none

def exTxt (s : String) : Node := .text ⟨s, s, sp 3⟩
def exTag : Node := .expressionTag ⟨⟨.expression, sp 5, "v"⟩, sp 4⟩

-- one line feed at the start of the content as written is removed, before a tag too; not a second one,
-- and not one after a tag; a content that is one line feed gives no child
#guard exText (exKids [exTxt "\nb ", exTag]) == some [["b ", "{}"]]
#guard exText (exKids [exTxt "\n\nb"]) == some [["\nb"]]
#guard exText (exKids [exTxt "\r\nb"]) == some [["b"]]
#guard exText (exKids [exTxt "\n", exTag]) == some [["{}"]]
#guard exText (exKids [exTag, exTxt "\nb"]) == some [["{}", "\nb"]]
#guard exText (exKids [exTxt "\n"]) == some []

/-- A run (`hr` of `textarea_store`) of a `textarea` with a text and without attributes: a mount and
    an update. -/
example {V : Type} (P : SvelteRender.Prog) (C : RCtx V) (sc : Scope V) :
    ∃ first cur, CRun P C 1 [] [.element .html "textarea" [] [.text [.text "a"]]] 1 first [cur] cur :=
  ⟨_, _, .update (g := 0) (sc := sc) (ups := []) (.mount (sc := sc) rfl) (by decide) rfl⟩

/-- The target of `textarea_store`: an empty element and new nodes from 1 on. -/
example : ∃ (B : XRef String) (rp : Rec Nat String), B.1 0 = some { rp with children := [] } ∧
    rp.kind.type = .element ∧ Fresh B.1 1 :=
  ⟨(fun n => if n = 0 then some ⟨.element "root" [], [], none⟩ else none, []),
    ⟨.element "root" [], [], none⟩, rfl, rfl, fun j hj => by
      simp only [ite_eq_right_iff]; intro h; omega⟩

end Area

end SvelteElements.Pkg22CustomRenderers02.Examples
