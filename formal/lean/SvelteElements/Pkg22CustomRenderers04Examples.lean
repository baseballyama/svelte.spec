/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-04": the hypotheses of the theorems are
  satisfiable, and the conclusions are not empty (sec-annex-d-lean-checking). The examples use the
  configuration of the command, with a `ToString` that the kernel can evaluate.
-/
import SvelteElements.Pkg22CustomRenderers04Command
import SvelteElements.Pkg22CustomRenderers04Wrap
import SvelteElements.Pkg22CustomRenderers03Examples
import SvelteRender.Pkg14ElementDirectives04Tiny

namespace SvelteElements.Pkg22CustomRenderers04.Examples

open SvelteCore SvelteRender SvelteElements
open SvelteRender.Tiny (TV)
open SvelteElements.Pkg22CustomRenderers03 SvelteElements.Pkg22CustomRenderers03.Cmd
open SvelteElements.Pkg22CustomRenderers03.Examples (js aExpr aText el sp txt exCfg ok_of)

/-- Two custom renderers: with a `host` operation, and with an `embed` operation. -/
def r1 : Rd := .custom 1 false true
def r2 : Rd := .custom 2 true false

/-- The class of a value of the examples (sec-toclassattribute). -/
def clsOf : TV → Option String
  | .null | .undef => none
  | v => if txt v = "" then none else some (txt v)

/-- The configuration: the component `Kid` is `<p></p>` with the renderer `r2`. Its style sheet gives the
    scoping class `s` to elements with the name `p`. -/
def exX : CfgX TV where
  base := { exCfg with
    C := { exCfg.C with classOf := fun _ v => .ok (clsOf v) }
    comps := [("Kid", { body := [el .regular "p" [] []], props := [] })] }
  comp _ := ⟨r2, .html, fun e => if e.name == "p" then some "s" else none⟩
  snip _ := Cmd.noOwn
  nameOf v := match v with
    | .host 0 => some "Kid"
    | _ => none
  cls := ⟨Cmd.so, Cmd.ek, entries⟩
  sty := ⟨Cmd.so, Cmd.ek, entries, Cmd.css⟩
  keepStyle := false
  svgName := "g"
  svgDisplay := false

/-- A component with the renderer `r1`. -/
def o1 : Own := ⟨r1, .html, fun e => if e.name == "p" then some "s" else none⟩

/-! ## The laws -/

theorem ex_law : Law exX := ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
theorem ex_same : SameOK exX.base := fun a b h => strictEq_eq a b h
theorem ex_key : KeyLaw exX.base := ⟨(tiny_key [] true false).symm, (tiny_key [] true false).trans⟩
example : Pkg14ElementDirectives03.ClassLaws exX.cls exX.base.C := ⟨rfl, fun _ _ => rfl⟩
example : Pkg14ElementDirectives04.StyleLaws exX.sty exX.base.C := ⟨rfl⟩

/-- The configuration of the command satisfies the laws too. -/
theorem cmd_laws (srcs : List Cmd.Src) (c : Cmd.Choice) : Law (Cmd.tinyX srcs c) ∧ SameOK (Cmd.tinyX srcs c).base ∧
    KeyLaw (Cmd.tinyX srcs c).base ∧ Pkg14ElementDirectives03.ClassLaws (Cmd.tinyX srcs c).cls (Cmd.tinyX srcs c).base.C ∧
    Pkg14ElementDirectives04.StyleLaws (Cmd.tinyX srcs c).sty (Cmd.tinyX srcs c).base.C :=
  ⟨⟨⟨Pkg14ElementDirectives04.tiny_string, fun _ => rfl⟩, rfl⟩, tiny_same _ _ _, tiny_key _ _ _,
    ⟨rfl, fun _ _ => rfl⟩, ⟨rfl⟩⟩

/-! ## Start tags -/

def dir (kind : DirectiveKind) (name e : String) : AttrItem :=
  .directive { kind, name, nameSpan := sp, modifiers := [], value := some (.expression (js e) false sp), span := sp }

/-- The scopes of the examples: `v` is a String, another String, and null. -/
def s1 : EScope TV := scOf [("v", .str "x"), ("o", .obj [("On", .num 1), ("$$k", .num 1), ("Data", .num 1), ("class", .str "c")])]
def s2 : EScope TV := scOf [("v", .str "y"), ("o", .obj [("Data", .null)])]
def s3 : EScope TV := scOf [("v", .null), ("o", .obj [])]

/-- The value of an attribute of a start tag, as text; the outer `none` when the evaluation fails. -/
def attr (dyn : Bool) (hash : Option String) (sc : EScope TV) (its : List AttrItem) (k : String) :
    Option (Option String) :=
  (itemsX exX dyn hash sc its).toOption.map fun items => (want exX.base items k).map txt

/-- `<p class={v} class:on={v}>` with the scoping class `s`, and without one. -/
def clsItems : List AttrItem := [.attribute (aExpr "class" "v"), dir .class_ "on" "v"]
example : attr false (some "s") s1 clsItems "class" = some (some "x s on") ∧
    attr false (some "s") s3 clsItems "class" = some (some "s") ∧
    attr false none s3 clsItems "class" = some none ∧
    attr false none s2 [.attribute (aExpr "class" "v")] "class" = some (some "y") := by decide +kernel

/-- The hypotheses about names hold: `on` and `s` are valid class names, and no directive names `s`. -/
example : (∀ n ∈ Pkg14ElementDirectives03.classNames clsItems, Pkg14ElementDirectives03.ValidName n) ∧
    Pkg14ElementDirectives03.ValidName "s" ∧ "s" ∉ Pkg14ElementDirectives03.classNames clsItems ∧
    Pkg14ElementDirectives03.TagOK (some "s", clsItems) := by
  have h1 : Pkg14ElementDirectives03.ValidName "on" := by exact ⟨by decide +kernel, by unfold Pkg14ElementDirectives03.NoWs; decide +kernel⟩
  have h2 : Pkg14ElementDirectives03.ValidName "s" := by exact ⟨by decide +kernel, by unfold Pkg14ElementDirectives03.NoWs; decide +kernel⟩
  have h3 : Pkg14ElementDirectives03.classNames clsItems = ["on"] := rfl
  rw [h3]
  refine ⟨by simpa using h1, h2, by decide, ⟨by rw [h3]; decide, by rw [h3]; simpa using h1, ?_⟩⟩
  rintro h ⟨⟩; exact h2

/-- The hypotheses of `class_nullish` hold for `clsItems` in the scope `s3`. -/
example : clsItems.any Pkg14ElementDirectives03.isSpread = false ∧
    Pkg14ElementDirectives03.classAttribute (clsItems.filter isClassItem) = some (aExpr "class" "v") ∧
    ((exX.base.C.eval (vals s3) (js "v")).toOption.map fun v => ((exX.base.C.classOf true v).toOption, exX.base.C.truthy v)) =
      some (some none, false) ∧ Pkg14ElementDirectives03.classNames (clsItems.filter isClassItem) ≠ [] := by
  refine ⟨rfl, rfl, by decide +kernel, by decide⟩

/-- `<p style={v} style:color={v}>`: `Styled` holds, and the attribute is gone when `v` is null. -/
def styItems : List AttrItem := [.attribute (aExpr "style" "v"), dir .style "color" "v"]
example : Styled exX false s1 styItems := .inl rfl
#guard attr false none s1 [dir .style "color" "v"] "style" = some (some "color: x;") ∧
    attr false none s3 [dir .style "color" "v"] "style" = some none ∧
    attr false none s3 styItems "style" = some none

/-- `<p on="t" Data="t" {...o}>`: the spread mode, the last value for `Data`, and the keys that are
    ignored. -/
def sprItems : List AttrItem := [.attribute (aText "on" "t"), .attribute (aText "Data" "t"), .spread (js "o") sp]
example : spreadMode false sprItems = true ∧ keyX "$$k" = false ∧ keyX "On" = true ∧ keyX "ONk" = false ∧
    keyX "onk" = false ∧ keyX "on" = false ∧ keyX "Data" = true ∧ keyX "k" = true ∧
    attr false none s1 sprItems "Data" = some (some "1") ∧ attr false none s1 sprItems "$$k" = some none ∧
    attr false none s1 sprItems "on" = some none ∧ attr false none s2 sprItems "Data" = some none ∧
    attr false none s3 sprItems "Data" = some (some "t") := by decide +kernel

/-- The mode and the names of `spread_update`, and an update of a merged object: `Data` is set, a function or
    another value as it is, and removed when it is null; the keys `On` (of two code points) and `$$k` are an
    attribute and ignored. -/
example : (do
    let nds := [el .regular "p" [.spread (js "o") sp] []]
    let t1 ← (evRootX exX 40 r1 o1 nds s1).toOption
    let t2 ← (evRootX exX 40 r1 o1 nds s2).toOption
    let a := updL exX.base 0 [] t1 1
    let b := updL exX.base 0 a.lay t2 a.len
    let show_ (c : Call TV) : List String := match c with
      | .setAttr y k v => ["set " ++ toString y ++ " " ++ k ++ " " ++ txt v]
      | .remAttr y k => ["rem " ++ toString y ++ " " ++ k]
      | _ => []
    pure (a.calls.flatMap show_, b.calls.flatMap show_)) =
  some (["set 1 On 1", "set 1 Data 1", "set 1 class c s"], ["rem 1 On", "rem 1 Data", "set 1 class s"]) := by
  decide +kernel

/-! ## The scoping class -/

/-- An empty element at a position. -/
def elAt (name : String) (i : Nat) : Element := { form := .regular, name, nameSpan := sp, attributes := [], children := [], ending := .endTag, span := ⟨i, i + 1⟩ }

/-- A component with the elements `p` and `b`, at the positions 1 and 2, and the style sheet `sheet`. -/
def two (styles : List Style) : Component :=
  { source := "", ts := false, scripts := [], styles, options := [],
    fragment := [.element (elAt "p" 1), .element (elAt "b" 2)] }

/-- Without a style sheet no element is marked. -/
example : (marksOf Cmd.gform 9 (two [])).els = [] := rfl

/-- `p { }`. -/
def sheet : Style :=
  { span := sp, attributes := [], content := sp, sheet := ⟨[.rule ⟨⟨[⟨[⟨none, [.type "p" none sp], sp⟩], sp⟩], sp⟩, [.declaration ⟨"x", "y", sp⟩], sp⟩], sp⟩ }

-- With the style sheet `p { x: y }` the element `p` has the scoping class `h`, and `b` has none: both
-- sides of `scoping_class` occur.
#guard scopeOf Cmd.gform 9 "h" (two [sheet]) (elAt "p" 1) = some "h" ∧
    scopeOf Cmd.gform 9 "h" (two [sheet]) (elAt "b" 2) = none

/-! ## The wrapper -/

/-- `--a={v}`, `--b=""` and `c="t"`. -/
def cp : List AttrItem := [.attribute (aExpr "--a" "v"), .attribute (aText "--b" ""), .attribute (aText "c" "t")]

def kid : Element :=
  { form := .component, name := "Kid", nameSpan := sp, attributes := cp, children := [], ending := .endTag, span := sp }

/-- `<Box></Box><Kid --a={v} --b="" c="t" />`. -/
def nodes : List Node := [el .regular "Box" [] [], .element kid]

example : isComp kid = true ∧ customs kid.attributes ≠ [] ∧ ((customs kid.attributes).map (·.1)).Nodup ∧
    Node.element kid ∈ nodes := by
  refine ⟨rfl, ?_, ?_, by simp [nodes]⟩
  · have : (customs kid.attributes).length = 2 := by decide +kernel
    intro h; rw [h] at this; cases this
  · decide +kernel

/-- The declarations, in HTML and SVG positions; a null value and an empty String give none. -/
example : ((customVals exX s1 (customs cp)).toOption.map fun vs =>
      (styleText (wrapDecls exX .html vs), styleText (wrapDecls exX .svg vs))) =
      some (some "display: contents; --a: x;", some "--a: x;") ∧
    ((customVals exX s3 (customs cp)).toOption.map fun vs =>
      (styleText (wrapDecls exX .html vs), styleText (wrapDecls exX .svg vs))) =
      some (some "display: contents;", none) := by decide +kernel

/-- The hypotheses of `wrap_as_dom` hold. -/
example : (SvelteStyle.wrapperOf (cpNs .html) [("--a", ())]).isSome = true ∧
    (∀ n, (n, some "") ∉ [("--a", some "x"), ("--b", none)]) ∧
    (([("--a", some "x"), ("--b", none)] : List (String × Option String)).map (·.1)).Nodup ∧
    "display" ∉ ([("--a", some "x"), ("--b", none)] : List (String × Option String)).map (·.1) := by
  refine ⟨by decide +kernel, ?_, by decide, by decide⟩
  intro n h; simp at h

/-- A creation or an attribute call with its renderer, as text. -/
def showR (c : Rd × Call TV) : List String :=
  let r := match c.1 with
    | .dom => "dom: "
    | .custom i _ _ => toString i ++ ": "
  match c.2 with
  | .create false (.element n) => match crossOf n with
    | some _ => [r ++ "crossing"]
    | none => [r ++ "<" ++ unEl n ++ ">"]
  | .setAttr y k v => [r ++ "set " ++ toString y ++ " " ++ k ++ " " ++ txt v]
  | .remAttr y k => [r ++ "rem " ++ toString y ++ " " ++ k]
  | _ => []

/-- **A mount of `nodes` and two updates**: the wrapper is made by the renderer 1 of the enclosing content,
    the crossing too, and `p`, with the scoping class of its own component, by the renderer 2. An update
    sets only the `style` of the wrapper. -/
example : (do
    let t1 ← (evRootX exX 40 r1 o1 nodes s1).toOption
    let t2 ← (evRootX exX 40 r1 o1 nodes s2).toOption
    let t3 ← (evRootX exX 40 r1 o1 nodes s3).toOption
    let a := updL exX.base 0 [] t1 1
    let b := updL exX.base 0 a.lay t2 a.len
    pure ((rcL exX r1 0 [] t1 1).flatMap showR, (rcL exX r1 0 a.lay t2 a.len).flatMap showR,
      (rcL exX r1 0 b.lay t3 b.len).flatMap showR)) =
  some (["1: <Box>", "1: <svelte-css-wrapper>", "1: set 2 style display: contents; --a: x;", "1: crossing",
      "2: <p>", "2: set 4 class s"],
    ["1: set 2 style display: contents; --a: y;"], ["1: set 2 style display: contents;"]) := by decide +kernel

/-- **The same in DOM content** (`wrap_dom`): the wrapper and the crossing are nodes of the DOM. -/
example : (do
    let t1 ← (evRootX exX 40 .dom ⟨.dom, .html, fun _ => none⟩ nodes s1).toOption
    pure ((rcL exX .dom 0 [] t1 1).flatMap showR)) =
  some ["dom: <Box>", "dom: <svelte-css-wrapper>", "dom: set 2 style display: contents; --a: x;", "dom: crossing",
    "2: <p>", "2: set 4 class s"] := by decide +kernel

/-- The namespace of the position decides: the same component in `<svg>`, and in `foreignObject`. -/
example : (do
    let t1 ← (evRootX exX 40 r1 o1 [el .regular "svg" [] [.element kid]] s1).toOption
    let t2 ← (evRootX exX 40 r1 o1 [el .regular "svg" [] [el .regular "foreignObject" [] [.element kid]]] s1).toOption
    pure (((rcL exX r1 0 [] t1 1).flatMap showR).take 3, ((rcL exX r1 0 [] t2 1).flatMap showR).take 4)) =
  some (["1: <svg>", "1: <g>", "1: set 2 style --a: x;"],
    ["1: <svg>", "1: <foreignObject>", "1: <svelte-css-wrapper>", "1: set 3 style display: contents; --a: x;"]) := by
  decide +kernel

/-- `<svelte:component this={C} --a={v} />` and `<D --a={v} />`, with the component `Kid` as the value of `C`
    and `D`, then another `v`, then no component. -/
def dynNodes : List Node :=
  [.element { form := .special .component, name := "svelte:component", nameSpan := sp, children := [],
              attributes := [.attribute (aExpr "this" "C"), .attribute (aExpr "--a" "v")], ending := .endTag, span := sp },
   .element { form := .component, name := "D", nameSpan := sp, children := [],
              attributes := [.attribute (aExpr "--a" "v")], ending := .endTag, span := sp }]
def d1 : EScope TV := scOf [("C", .host 0), ("D", .host 0), ("v", .str "x")]
def d2 : EScope TV := scOf [("C", .host 0), ("D", .null), ("v", .str "y")]
def d3 : EScope TV := scOf [("C", .undef), ("D", .host 0), ("v", .str "y")]

/-- **Dynamic components** (`shown`): the wrapper is there also when no component is rendered, and it is the same
    node when the component goes or comes back. -/
example : (do
    let t1 ← (evRootX exX 40 r1 o1 dynNodes d1).toOption
    let t2 ← (evRootX exX 40 r1 o1 dynNodes d2).toOption
    let t3 ← (evRootX exX 40 r1 o1 dynNodes d3).toOption
    let a := updL exX.base 0 [] t1 1
    let b := updL exX.base 0 a.lay t2 a.len
    pure ((rcL exX r1 0 [] t1 1).flatMap showR, (rcL exX r1 0 a.lay t2 a.len).flatMap showR,
      (rcL exX r1 0 b.lay t3 b.len).flatMap showR)) =
  some (["1: <svelte-css-wrapper>", "1: set 1 style display: contents; --a: x;", "1: crossing", "2: <p>",
      "2: set 3 class s", "1: <svelte-css-wrapper>", "1: set 6 style display: contents; --a: x;", "1: crossing",
      "2: <p>", "2: set 8 class s"],
    ["1: set 1 style display: contents; --a: y;", "1: set 6 style display: contents; --a: y;"],
    ["1: crossing", "2: <p>", "2: set 12 class s"]) := by decide +kernel

/-- The hypotheses of `wrap_in_element` about the names hold, and the case `inside_svg` excludes occurs. -/
example : "x" ∉ BindEventsExt.Markup.svgNames ∧ Unify.isSvgEl {} "g" [] = true ∧ Unify.isSvgEl { anc := some true } "a" [] = true ∧
    Unify.isSvgEl {} "a" [] = false := by decide +kernel

/-- `XFrag` holds for the content of the example (hypothesis of `wrap_fragment`). -/
example : ∃ es, XFrag exX r1 o1 (rootP o1 nodes s1) es ∧ es ≠ [] := by
  obtain ⟨ts, h1, h2⟩ := ok_of (x := evFragX exX 40 o1 (rootP o1 nodes s1)) (f := fun t => (relL r1 (stripL t)).length)
    (b := 4) (by decide +kernel)
  refine ⟨_, evX_exact exX h1, fun h => ?_⟩
  rw [h] at h2; cases h2

/-- The hypotheses of `wrap_update`, `element_update` and `string_calls` hold for the update from `s1` to
    `s2`: it is an `UpdateX`, the root is a `Level`, and the nodes of the fragment `nodes` are in it, under
    the empty key. -/
example : ∃ st lay len t2 c0, UpdateX exX r1 o1 nodes st 0 len ⟨.fragment, [], none⟩ [] lay t2 ∧
    Level exX.base lay t2 lay t2 ∧ evFragX exX 40 o1 (rootP o1 nodes s1) = .ok c0 ∧
    evFragX exX 40 o1 (rootP o1 nodes s2) = .ok t2 ∧ (∀ t ∈ c0, preK [] t ∈ eraseL lay) ∧
    (∀ t ∈ t2, preK [] t ∈ t2) := by
  obtain ⟨t1, h1, _⟩ := ok_of (x := evFragX exX 40 o1 (rootP o1 nodes s1)) (f := fun _ => ()) (b := ()) (by decide +kernel)
  obtain ⟨t2, h2, _⟩ := ok_of (x := evFragX exX 40 o1 (rootP o1 nodes s2)) (f := fun _ => ()) (b := ()) (by decide +kernel)
  have root : ∀ {sc ts}, evFragX exX 40 o1 (rootP o1 nodes sc) = .ok ts → evRootX exX 40 r1 o1 nodes sc = .ok ts := by
    intro sc ts h
    show (evFragX exX 40 o1 (rootP o1 nodes sc) >>= fun ts => crossed exX r1 o1.rd ts) = _
    rw [h]
    rfl
  have h0 : Mounted exX.base (Store.empty.alloc 0 .fragment) 0 ⟨.fragment, [], none⟩ [] [] 1 :=
    mounted_target exX.base (r := ⟨.fragment, [], none⟩) (by simp [Store.alloc]) (.inr rfl) (Nat.lt_succ_self 0)
      (by simp) (fun y hy => by simp [Store.alloc, Store.empty, show y ≠ 0 by omega])
  obtain ⟨st, _, h⟩ := step_ref exX.base ex_same h0 t1 (evX_nice exX (root h1)).2.2
  refine ⟨st, _, _, t2, t1, ⟨h, ⟨40, s1, ?_⟩, ⟨40, s2, root h2⟩⟩, .here _ _, h1, h2, fun t ht => ?_, fun t ht => ht⟩
  · rw [erase_updL]; exact root h1
  · rw [erase_updL]; exact ht

end SvelteElements.Pkg22CustomRenderers04.Examples
