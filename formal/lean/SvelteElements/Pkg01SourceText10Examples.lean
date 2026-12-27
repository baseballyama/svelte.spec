/-
  Annex D.12 (SvelteElements), package 01-source-text-10: the hypotheses of the theorems of the package can
  be satisfied, for components `<svelte:options customElement={e} />` whose expression `e` is taken from
  the table `shapes`. The hypotheses about compile options are evaluated with `#guard`, because the
  equality of `OptValue` does not reduce in the kernel.
-/
import SvelteElements.Pkg01SourceText10Reqs

namespace SvelteElements.Pkg01SourceText10.Examples

open SvelteCore SvelteStatic SvelteStatic.Unified
open SvelteStatic.Pkg91AnnexBLegacy03 (withoutAttribute)
open SvelteElements.Pkg00Front07 (compile rulesCtx valueCodes setCe isCe Accepted)
open SvelteElements.Pkg01SourceText09 (diagnostics)
open SvelteElements.Pkg19CustomElements02 (IsNull)
open SvelteElements.Pkg22CustomRenderers01 (optAttr)

/-- The expression number `n` of `shapes`. -/
def js (n : Nat) : Js := { kind := .expression, span := ⟨1000 + n, 1001 + n⟩, text := "" }

/-- The property `name: e`. -/
def prop (name : String) (n : Nat) : JsProperty := { form := .init, key := .name name, value := js n }

/-- `{ tag: "x-a", props: { n: { type: "String", reflect: true, attribute: "x-a" } }, shadow: "open",
    extend: x, other: x }`. -/
def valid : List JsProperty :=
  [prop "tag" 1, prop "props" 11, prop "shadow" 5, prop "extend" 8, prop "other" 8]

/-- The expressions of the examples. -/
def shapes : List (Nat × ExprShape) :=
  [(1, .literal (.string "x-a")), (2, .literal (.string "xa")), (3, .literal (.string "font-face")),
   (4, .literal (.string "")), (5, .literal (.string "open")), (6, .literal (.string "String")),
   (7, .literal (.boolean true)), (8, .identifier "x"), (9, .literal .null),
   (10, .object [prop "type" 6, prop "reflect" 7, prop "attribute" 1]), (11, .object [prop "n" 10]),
   (12, .object [prop "type" 7]), (13, .object [prop "n" 12]),
   (20, .object valid), (21, .object [prop "tag" 2]), (22, .object [prop "tag" 8]),
   (23, .object [prop "tag" 3]), (24, .object [prop "tag" 4]), (25, .object [prop "props" 13]),
   (26, .object [prop "shadow" 1]), (27, .object [{ form := .spread, key := .name "", value := js 8 }]),
   (28, .object [{ form := .init, key := .computed (js 8), value := js 1 }]),
   (29, .paren (js 9))]

/-- An input with the expressions of `shapes` and the compile options `co`. -/
def input (co : List OptProp) : UInput :=
  { «syntax» :=
      { externals := [],
        fragments := shapes.map fun p =>
          { kind := .expression, span := (js p.1).span, shape := p.2, declarations := [],
            references := [], topLevelAwait := false, topLevel := [] } },
    «static» := { bound := [], sites := [] }, codes := ({} : CodesTable).toJsCodes,
    compileOptions := .object co }

/-- The attribute `customElement` with the value `v`. -/
def attr (v : AttrValue) : Attribute :=
  { name := "customElement", nameSpan := ⟨16, 29⟩, span := ⟨16, 40⟩, value := v }

/-- `<svelte:options customElement=v />`. -/
def comp (v : AttrValue) : Component :=
  { source := "", ts := false, scripts := [], styles := [], fragment := [],
    options := [{ form := .options, name := "svelte:options", nameSpan := ⟨1, 15⟩,
                  attributes := [.attribute (attr v)], children := [], ending := .selfClosing,
                  span := ⟨0, 43⟩ }] }

/-- `customElement={e}` for the expression number `n`. -/
def expr (n : Nat) : AttrValue := .expression (js n) false ⟨30, 40⟩
/-- `customElement="t"`. -/
def text (t : String) : AttrValue := .chunks .double [.text t t ⟨31, 34⟩]
/-- `customElement="a-{x}"`. -/
def mixed : AttrValue := .chunks .double [.text "a-" "a-" ⟨31, 33⟩, .expression (js 8) ⟨33, 36⟩]

/-! ## The hypotheses -/

example (v : AttrValue) : optAttr (comp v) "customElement" = some (attr v) := rfl
example (n : Nat) : IsExpression (expr n) (js n) := ⟨_, rfl⟩

/-- The hypothesis of `text_with_expression`. -/
example : mixed.chunkList = .text "a-" "a-" ⟨31, 33⟩ :: [.expression (js 8) ⟨33, 36⟩] := rfl

/-- `Setting`: the attribute is the only one. -/
example (v : AttrValue) : Pkg00Front07.Sole "customElement" (comp v).options (attr v) := ⟨_, rfl, rfl⟩

/-- `Setting`: the compile options are an object. -/
example (co : List OptProp) : ∃ ps, (input co).compileOptions = .object ps := ⟨_, rfl⟩

-- `Setting`: the closed fact about the equality test of `OptValue`
#guard [true, false].all fun b => OptValue.bool b == OptValue.bool b

/-- `Setting` holds for each form of the option, given that fact. -/
theorem setting (heq : BoolEq) (v : AttrValue) :
    Setting (input []) (comp v) (attr v) false ∧
    Setting (input [⟨"customElement", .bool true⟩]) (comp v) (attr v) true ∧
    Setting (input [⟨"customElement", .function (.bool true)⟩]) (comp v) (attr v) true :=
  ⟨⟨⟨_, rfl, rfl⟩, ⟨_, rfl⟩, .inl ⟨rfl, rfl⟩, heq⟩, ⟨⟨_, rfl, rfl⟩, ⟨_, rfl⟩, .inr (.inl rfl), heq⟩,
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl⟩, .inr (.inr rfl), heq⟩⟩

/-- `empty_tag` applied to `<svelte:options customElement="" />` without the compile option: it is
    accepted exactly when `<svelte:options />` is with the option. -/
theorem empty_example (heq : BoolEq) :
    Accepted (input []) (comp (text "")) ↔
      Accepted (setCe (input []) true) (withoutAttribute (comp (text "")) "customElement") :=
  (empty_tag (setting heq (text "")).1 (.inl ⟨_, _, rfl⟩)).2

-- both sides of `empty_example`, and of the same statement for the value `valid`, are true
#guard [text "", expr 20].all fun v =>
  (compile (input []) (comp v)).accepted &&
    (compile (setCe (input []) true) (withoutAttribute (comp v) "customElement")).accepted

-- `ceOption_of`: the value of the option, also of a function
#guard [([], false), ([⟨"customElement", .bool false⟩], false), ([⟨"customElement", .bool true⟩], true),
    ([⟨"customElement", .function (.bool true)⟩], true)].all fun (co, b0) =>
  [text "x-a", text "", expr 9, expr 20].all fun v =>
    (rulesCtx (input co) (comp v)).ceOption == some b0 &&
      [true, false].all fun b =>
        (rulesCtx (setCe (input co) b) (withoutAttribute (comp v) "customElement")).ceOption == some b

/-- `IsNull` holds for `customElement={null}`, also in parentheses. -/
example : IsNull (uSyn (input []).groups (input []).syntax) (attr (expr 9)) ∧
    IsNull (uSyn (input []).groups (input []).syntax) (attr (expr 29)) :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, ⟨_, _, rfl, by decide +kernel⟩⟩

/-- The object literal `valid` satisfies `ValidConfig` (options.ce.valid-object). -/
example : ValidConfig (uSyn (input []).groups (input []).syntax) valid := by
  have h : objectStep (rulesCtx (input []) (comp (expr 20))) valid = .ok (some valid) := by
    refine (?_ : ∀ r : Except XCode (Option (List JsProperty)), (match r with
      | .ok (some l) => decide (l = valid) | _ => false) = true → r = .ok (some valid)) _ (by decide +kernel)
    intro r h
    split at h
    · rw [of_decide_eq_true h]
    · cases h
  refine object_valid_iff.mp fun k hk => ?_
  have := (objectStep_error_iff (rulesCtx (input []) (comp (expr 20))) valid k).mpr hk
  rw [h] at this; cases this

/-! ## The tag names -/

example : TagNameMatch "x-a" := ⟨'x', [], ['a'], rfl, by decide, by simp, fun x hx => by
  rw [List.mem_singleton.mp hx]; exact ⟨(0x61, 0x7A), by decide, by decide⟩⟩
example : TagError "font-face" .svelte_options_reserved_tagname := .reserved (by decide)
example : TagError "xa" .svelte_options_invalid_tagname :=
  .invalid (by decide) (mt (matchesTagName_iff "xa").mpr (by decide +kernel))

/-! ## What the compiler reports -/

/-- The codes that `diagnostics` reports as errors for the value `v`. -/
def errors (v : AttrValue) : List String :=
  ((diagnostics (input []) (comp v)).filter (·.severity == .error)).map (·.code.name)

#guard [(.boolean, "svelte_options_invalid_customelement"), (expr 1, "svelte_options_invalid_customelement"),
    (expr 8, "svelte_options_invalid_customelement"), (expr 27, "svelte_options_invalid_customelement"),
    (expr 28, "svelte_options_invalid_customelement"), (mixed, "svelte_options_invalid_tagname"),
    (text "xa", "svelte_options_invalid_tagname"), (expr 21, "svelte_options_invalid_tagname"),
    (expr 22, "svelte_options_invalid_tagname"), (text "font-face", "svelte_options_reserved_tagname"),
    (expr 23, "svelte_options_reserved_tagname"), (expr 25, "svelte_options_invalid_customelement_props"),
    (expr 26, "svelte_options_invalid_customelement_shadow")].all fun (v, code) => errors v == [code]
#guard [text "x-a", text "", expr 9, expr 29, expr 20, expr 24].all fun v => errors v == []
-- `Setting.isCe_iff`: only `null` leaves the decision to the option
#guard [text "x-a", text "", expr 20, expr 24].all fun v => isCe (input []) (comp v)
#guard !isCe (input []) (comp (expr 9))

end SvelteElements.Pkg01SourceText10.Examples
