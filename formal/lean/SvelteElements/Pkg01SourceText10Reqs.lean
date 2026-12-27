/-
  Annex D.12 (SvelteElements), package 01-source-text-10: the requirements of
  sec-svelte-options-custom-element, stated for `Pkg01SourceText09.diagnostics`, every early error and
  warning that the compiler reports for a component and its compile options, for every
  component, all options and all answers of the oracles. The subcommand `pkg-01-source-text-09`
  runs `diagnostics`.

  * all rejections: `value_iff` (which code, and where), `rejected`, `one_code`
  * options.ce.boolean, options.ce.non-object, options.ce.object-shape: `invalid_iff`, `boolean`,
    `non_object`, `object_shape`
  * options.ce.tagname, options.ce.tagname-text-with-expression: `tagname_iff`,
    `text_with_expression`
  * options.ce.reserved: `reserved_iff`; options.ce.props: `props_iff`; options.ce.shadow:
    `shadow_iff`
  * options.ce.null: `null_accepted`, `null_configures_nothing`
  * options.ce.empty-tag: `empty_tag`; options.ce.valid-object: `valid_object`
-/
import SvelteElements.Pkg01SourceText09
import SvelteElements.Pkg01SourceText10
import SvelteElements.Pkg01SourceText10Clean

namespace SvelteElements.Pkg01SourceText10

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg08Async01
open SvelteStatic.Pkg91AnnexBLegacy03 (withoutAttribute)
open SvelteElements.Pkg00Front07 (compile rulesCtx Accepted PlainObject valueCodes Sole setCe isCe)
open SvelteElements.Pkg01SourceText09 (Reports missing)
open SvelteElements.Pkg19CustomElements02 (IsNull xctx isCustomElement_attr ofCompile_ceOption null_ceAttr
  ceAttr optionsAttr_attr)
open SvelteElements.Pkg22CustomRenderers01 (optAttr)

section
variable (u : UInput) (c : Component)

/-- `CeError u c k`: the compiler reports the code `k` of ReadCustomElementOption at the attribute `a`
    (sec-readcustomelementoption). -/
def CeError (a : Attribute) (k : XCode) : Prop := Reports u c (.ext k) a.span

theorem ok_false {k : XCode} (hk : k ∈ valueCodes) : XClean.ok (.ext k) = false := by
  revert k; decide

/-- **The errors of the `customElement` attribute** (sec-svelte-options-custom-element): the compiler
    reports one of the five codes at a position exactly when `<svelte:options>` has a `customElement`
    attribute at this position whose value has the error (`ValueError`). -/
theorem value_iff {k : XCode} (hk : k ∈ valueCodes) (sp : Span) :
    Reports u c (.ext k) sp ↔ ∃ a, optAttr c "customElement" = some a ∧ a.span = sp ∧
      ValueError (uSyn u.groups u.syntax) a.value k := by
  obtain ⟨f1, f2, f3⟩ := Pkg00Front07.valueCode_facts (a := { (default : Attribute) with span := sp }) hk
  have f3 : isAwaitDiag ⟨.ext k, sp⟩ = false := f3
  have hm : (UCode.ext k) ≠ missing := by
    rintro h; cases h; cases f1
  rw [Pkg01SourceText09.reports_iff u c hm]
  unfold compile
  dsimp only
  rw [checkAsync_other _ _ _ f3, Pkg22CustomRenderers02.unified_ext_iff,
    Pkg00Front07.mem_checkAll_error _ _ _ _ _ _ (d := xdiag k sp) f1]
  have hbase : xdiag k sp ∉ (check (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c).map XDiagnostic.ofBase := by
    intro h; obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  have f2 : XCtx.rendererExempt (xdiag k sp).code = false := f2
  rw [or_iff_right hbase, and_iff_left (fun _ => f2), XClean.mem_rules _ (ok_false hk)]
  show xdiag k sp ∈ (rulesCtx u c).checkOptionsAttributes ↔ _
  unfold XCtx.checkOptionsAttributes
  rw [List.mem_append]
  have h2 : xdiag k sp ∉ (match (rulesCtx u c).optionsAttr "customRenderer" with
      | some a => if (((rulesCtx u c).co.get "experimental").get "customRenderer").truthy
          then [] else [xdiag .svelte_options_customrenderer_disabled a.span]
      | none => []) := by
    intro h
    split at h
    · split at h
      · cases h
      · rw [List.mem_singleton] at h; cases h; revert hk; decide
    · cases h
  refine (or_iff_left h2).trans ?_
  show _ ∈ (match optAttr c "customElement" with | some a => _ | none => _) ↔ _
  cases optAttr c "customElement" with
  | none => simp
  | some a =>
    dsimp only
    simp only [Option.some.injEq, exists_eq_left']
    rw [show uSyn u.groups u.syntax = (rulesCtx u c).x.syn from rfl, ← readCustomElement_error_iff]
    cases hr : (rulesCtx u c).readCustomElement a with
    | error e =>
      simp only [List.mem_singleton, xdiag, XDiagnostic.mk.injEq, AnyCode.ext.injEq, Except.error.injEq]
      exact ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩
    | ok r =>
      simp only [reduceCtorEq, and_false, iff_false]
      split
      · rw [List.mem_singleton]; intro h; cases h; exact hm rfl
      · simp

variable {a : Attribute} (ha : optAttr c "customElement" = some a)
include ha

theorem ceError_iff {k : XCode} (hk : k ∈ valueCodes) :
    CeError u c a k ↔ ValueError (uSyn u.groups u.syntax) a.value k := by
  unfold CeError
  rw [value_iff u c hk]
  simp [ha]

/-- A value with an error rejects the component, with the code of the error at the attribute
    (sec-readcustomelementoption). -/
theorem rejected {k : XCode} (h : ValueError (uSyn u.groups u.syntax) a.value k) :
    CeError u c a k ∧ ¬Accepted u c := by
  have hk : k ∈ valueCodes := Pkg00Front07.readCustomElement_code (rulesCtx u c) a
    ((readCustomElement_error_iff (rulesCtx u c) a k).mpr h)
  have h := (ceError_iff u c ha hk).mpr h
  exact ⟨h, (Reports.rejected h (Pkg00Front07.valueCode_facts (a := a) hk).1).2⟩

/-- Only one code is reported for the attribute: that of the first step of ReadCustomElementOption
    that throws (sec-readcustomelementoption). -/
theorem one_code {k k' : XCode} (hk : k ∈ valueCodes) (hk' : k' ∈ valueCodes) (h : CeError u c a k)
    (h' : CeError u c a k') : k = k' :=
  valueError_unique (y := rulesCtx u c) ((ceError_iff u c ha hk).mp h) ((ceError_iff u c ha hk').mp h')

/-! ## svelte_options_invalid_customelement -/

/-- **options.ce.boolean, options.ce.non-object, options.ce.object-shape**:
    `svelte_options_invalid_customelement` is reported at the attribute exactly when it has no value,
    its value is an expression that is neither `null` nor an object literal, or its value is an
    object literal with a spread element or a key that is not an identifier name (a computed, string
    or number key). -/
theorem invalid_iff : CeError u c a .svelte_options_invalid_customelement ↔
    a.value = .boolean ∨
    (∃ e, IsExpression a.value e ∧ (uSyn u.groups u.syntax).bareShape e ≠ .literal .null ∧
      ∀ ps, (uSyn u.groups u.syntax).bareShape e ≠ .object ps) ∨
    ∃ e ps, IsExpression a.value e ∧ (uSyn u.groups u.syntax).bareShape e = .object ps ∧
      ∃ p ∈ ps, p.form = .spread ∨ ∀ n, p.key ≠ .name n := by
  rw [ceError_iff u c ha (by decide)]
  constructor
  · intro h
    cases h with
    | noValue h => exact .inl h
    | text _ h => cases h
    | nonObject h h1 h2 => exact .inr (.inl ⟨_, h, h1, h2⟩)
    | object h h1 h2 =>
      cases h2 with
      | shape hp h3 => exact .inr (.inr ⟨_, _, h, h1, _, hp, h3⟩)
      | tag _ _ _ h => cases h
  · rintro (h | ⟨e, h, h1, h2⟩ | ⟨e, ps, h, h1, p, hp, h2⟩)
    · exact .noValue h
    · exact .nonObject h h1 h2
    · exact .object h h1 (.shape hp h2)

/-- **options.ce.boolean**: a `customElement` attribute without a value is rejected with
    `svelte_options_invalid_customelement`. -/
theorem boolean (hv : a.value = .boolean) :
    CeError u c a .svelte_options_invalid_customelement ∧ ¬Accepted u c :=
  rejected u c ha (.noValue hv)

/-- **options.ce.non-object**: an expression that is neither `null` nor an object literal, without the
    parentheses that enclose it, is rejected with `svelte_options_invalid_customelement`. -/
theorem non_object {e : Js} (hv : IsExpression a.value e)
    (h1 : (uSyn u.groups u.syntax).bareShape e ≠ .literal .null)
    (h2 : ∀ ps, (uSyn u.groups u.syntax).bareShape e ≠ .object ps) :
    CeError u c a .svelte_options_invalid_customelement ∧ ¬Accepted u c :=
  rejected u c ha (.nonObject hv h1 h2)

/-- **options.ce.object-shape**: an object literal with a spread element or a computed key, whatever
    its other properties are, is rejected with `svelte_options_invalid_customelement`. -/
theorem object_shape {e : Js} {ps : List JsProperty} (hv : IsExpression a.value e)
    (h1 : (uSyn u.groups u.syntax).bareShape e = .object ps) {p : JsProperty} (hp : p ∈ ps)
    (h2 : p.form = .spread ∨ ∃ k, p.key = .computed k) :
    CeError u c a .svelte_options_invalid_customelement ∧ ¬Accepted u c := by
  refine rejected u c ha (.object hv h1 (.shape hp (h2.imp_right ?_)))
  rintro ⟨k, hk⟩ n hn
  rw [hk] at hn; cases hn

/-! ## The tag name -/

/-- **options.ce.tagname, options.ce.tagname-text-with-expression**: `svelte_options_invalid_tagname`
    is reported at the attribute exactly when its value is a text with something after it, or a
    single text that is a non-empty String that TagNameRegExp does not match, or an object literal
    (with identifier keys only) whose `tag` is not a string literal, or is one with such a String. -/
theorem tagname_iff : CeError u c a .svelte_options_invalid_tagname ↔
    (∃ raw d sp x rest, a.value.chunkList = .text raw d sp :: x :: rest) ∨
    (∃ raw d sp, a.value.chunkList = [.text raw d sp] ∧ d ≠ "" ∧ ¬TagNameMatch d) ∨
    ∃ e ps p, IsExpression a.value e ∧ (uSyn u.groups u.syntax).bareShape e = .object ps ∧
      PlainObject ps ∧ Property ps "tag" p ∧
      ∀ s, (uSyn u.groups u.syntax).shape p.value = .literal (.string s) → s ≠ "" ∧ ¬TagNameMatch s := by
  rw [ceError_iff u c ha (by decide)]
  constructor
  · intro h
    cases h with
    | mixed h => exact .inl ⟨_, _, _, _, _, h⟩
    | text h h' => cases h' with | invalid h1 h2 => exact .inr (.inl ⟨_, _, _, h, h1, h2⟩)
    | object h h1 h2 =>
      cases h2 with
      | tagKind h3 h4 h5 => exact .inr (.inr ⟨_, _, _, h, h1, h3, h4, fun s hs => absurd hs (h5 s)⟩)
      | tag h3 h4 h5 h6 =>
        cases h6 with
        | invalid h6 h7 =>
          exact .inr (.inr ⟨_, _, _, h, h1, h3, h4, fun s hs => by
            rw [h5] at hs; cases hs; exact ⟨h6, h7⟩⟩)
  · rintro (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h, h1, h2⟩ | ⟨e, ps, p, h, h1, h2, h3, h4⟩)
    · exact .mixed h
    · exact .text h (.invalid h1 h2)
    · refine .object h h1 ?_
      by_cases hs : ∃ s, (uSyn u.groups u.syntax).shape p.value = .literal (.string s)
      · obtain ⟨s, hs⟩ := hs
        exact .tag h2 h3 hs (.invalid (h4 s hs).1 (h4 s hs).2)
      · exact .tagKind h2 h3 (not_exists.mp hs)

/-- **options.ce.tagname-text-with-expression**: a value that starts with a text and contains an
    expression tag is rejected with `svelte_options_invalid_tagname`. (A value that starts with the
    expression tag is an expression for ReadCustomElementOption, `invalid_iff`.) -/
theorem text_with_expression {raw d : String} {sp sp' : Span} {rest : List Chunk} {e : Js}
    (hv : a.value.chunkList = .text raw d sp :: rest) (he : Chunk.expression e sp' ∈ rest) :
    CeError u c a .svelte_options_invalid_tagname ∧ ¬Accepted u c := by
  cases rest with
  | nil => cases he
  | cons x rest => exact rejected u c ha (.mixed hv)

/-- **options.ce.reserved**: `svelte_options_reserved_tagname` is reported at the attribute exactly
    when its value is a single text that is one of the eight reserved names, or an object literal
    (with identifier keys only) whose `tag` is a string literal with such a name. -/
theorem reserved_iff : CeError u c a .svelte_options_reserved_tagname ↔
    (∃ raw d sp, a.value.chunkList = [.text raw d sp] ∧ d ∈ reservedNames) ∨
    ∃ e ps p s, IsExpression a.value e ∧ (uSyn u.groups u.syntax).bareShape e = .object ps ∧
      PlainObject ps ∧ Property ps "tag" p ∧
      (uSyn u.groups u.syntax).shape p.value = .literal (.string s) ∧ s ∈ reservedNames := by
  rw [ceError_iff u c ha (by decide)]
  constructor
  · intro h
    cases h with
    | text h h' => cases h' with | reserved h1 => exact .inl ⟨_, _, _, h, h1⟩
    | object h h1 h2 =>
      cases h2 with
      | tag h3 h4 h5 h6 =>
        cases h6 with
        | reserved h6 => exact .inr ⟨_, _, _, _, h, h1, h3, h4, h5, h6⟩
  · rintro (⟨_, _, _, h, h1⟩ | ⟨e, ps, p, s, h, h1, h2, h3, h4, h5⟩)
    · exact .text h (.reserved h1)
    · exact .object h h1 (.tag h2 h3 h4 (.reserved h5))

/-! ## The other properties -/

/-- **options.ce.props**: `svelte_options_invalid_customelement_props` is reported at the attribute
    exactly when its value is an object literal that passes the checks of the keys and of `tag`, and
    whose `props` is invalid: not an object literal with identifier keys whose values are object
    literals with identifier keys, each `type` with one of the five Strings, `reflect` with a
    Boolean literal or `attribute` with a string literal (`PropsValue`). -/
theorem props_iff : CeError u c a .svelte_options_invalid_customelement_props ↔
    ∃ e ps p, IsExpression a.value e ∧ (uSyn u.groups u.syntax).bareShape e = .object ps ∧
      PlainObject ps ∧ (∀ q, Property ps "tag" q → TagValue (uSyn u.groups u.syntax) q.value) ∧
      Property ps "props" p ∧ ¬PropsValue (uSyn u.groups u.syntax) p.value := by
  rw [ceError_iff u c ha (by decide)]
  constructor
  · intro h
    cases h with
    | text _ h => cases h
    | object h h1 h2 =>
      cases h2 with
      | tag _ _ _ h => cases h
      | props h3 h4 h5 h6 => exact ⟨_, _, _, h, h1, h3, h4, h5, h6⟩
  · rintro ⟨e, ps, p, h, h1, h2, h3, h4, h5⟩
    exact .object h h1 (.props h2 h3 h4 h5)

/-- **options.ce.shadow**: `svelte_options_invalid_customelement_shadow` is reported at the attribute
    exactly when its value is an object literal that passes the checks of the keys, of `tag` and of
    `props`, and whose `shadow` is neither `"open"`, `"none"` nor an object literal. -/
theorem shadow_iff : CeError u c a .svelte_options_invalid_customelement_shadow ↔
    ∃ e ps p, IsExpression a.value e ∧ (uSyn u.groups u.syntax).bareShape e = .object ps ∧
      PlainObject ps ∧ (∀ q, Property ps "tag" q → TagValue (uSyn u.groups u.syntax) q.value) ∧
      (∀ q, Property ps "props" q → PropsValue (uSyn u.groups u.syntax) q.value) ∧
      Property ps "shadow" p ∧ ¬ShadowValue (uSyn u.groups u.syntax) p.value := by
  rw [ceError_iff u c ha (by decide)]
  constructor
  · intro h
    cases h with
    | text _ h => cases h
    | object h h1 h2 =>
      cases h2 with
      | tag _ _ _ h => cases h
      | shadow h3 h4 h5 h6 h7 => exact ⟨_, _, _, h, h1, h3, h4, h5, h6, h7⟩
  · rintro ⟨e, ps, p, h, h1, h2, h3, h4, h5, h6⟩
    exact .object h h1 (.shadow h2 h3 h4 h5 h6)

/-! ## The accepted values -/

/-- None of the codes of ReadCustomElementOption is reported, at any position, exactly when the
    value of the attribute has no error (sec-readcustomelementoption). -/
theorem no_code_iff : (∀ k ∈ valueCodes, ∀ sp, ¬Reports u c (.ext k) sp) ↔
    ∀ k, ¬ValueError (uSyn u.groups u.syntax) a.value k := by
  constructor
  · intro h k hk
    have hc : k ∈ valueCodes := Pkg00Front07.readCustomElement_code (rulesCtx u c) a
      ((readCustomElement_error_iff (rulesCtx u c) a k).mpr hk)
    exact h k hc _ (rejected u c ha hk).1
  · intro h k hk sp hr
    obtain ⟨a', h1, -, h2⟩ := (value_iff u c hk sp).mp hr
    rw [ha] at h1; cases h1
    exact h k h2

end

/-- The equality test of the values of compile options finds that a Boolean equals itself. The derived
    test of `OptValue` is a `partial` function, about which nothing can be proved; this closed fact,
    which does not depend on a component or its options, is the only thing that the theorems below
    assume about it. The examples evaluate it. -/
def BoolEq : Prop := ∀ b, (OptValue.bool b == OptValue.bool b) = true

/-- The compile option `customElement` is `b`: it is `b`, or a function that returns `b`, or it is not set
    and `b` is false (sec-resolvecomponentoptions step 6). -/
def OptionIs (co : OptValue) (b : Bool) : Prop :=
  (co.get "customElement" = .undefined ∧ b = false) ∨ co.get "customElement" = .bool b ∨
    co.get "customElement" = .function (.bool b)

/-- `XCtx.ceOption` is the value of the option (sec-resolvecomponentoptions step 6). -/
theorem ceOption_of (heq : BoolEq) {y : XCtx} {b : Bool} (h : OptionIs y.co b) :
    y.ceOption = some b := by
  have hc : ([OptValue.bool true, .bool false].contains (.bool b)) = true := by
    cases b
    · simp only [List.contains, List.elem, heq false]; split <;> rfl
    · simp [List.contains, List.elem, heq true]
  unfold XCtx.ceOption Options.evaluateFunction
  rcases h with ⟨h, rfl⟩ | h | h <;> rw [h] <;> dsimp only <;> rw [ite_eq_left hc]

/-- The setting in which the attribute can be left out: `a` is the only `customElement` attribute of
    the only `<svelte:options>` element (every other component is rejected,
    options.element.duplicate, attr.duplicate); the compile options are an object, and the option
    `customElement` is `b0`. -/
structure Setting (u : UInput) (c : Component) (a : Attribute) (b0 : Bool) : Prop where
  sole : Sole "customElement" c.options a
  options : ∃ ps, u.compileOptions = .object ps
  value : OptionIs u.compileOptions b0
  boolEq : BoolEq

theorem Setting.option {u : UInput} {c : Component} {a : Attribute} {b0 : Bool}
    (hs : Setting u c a b0) : (rulesCtx u c).ceOption = some b0 :=
  ceOption_of hs.boolEq hs.value

theorem Setting.reset {u : UInput} {c : Component} {a : Attribute} {b0 : Bool}
    (hs : Setting u c a b0) (b : Bool) :
    (rulesCtx (setCe u b) (withoutAttribute c "customElement")).ceOption = some b :=
  ceOption_of hs.boolEq (.inr (.inl
    (SvelteStatic.Pkg91AnnexBLegacy03.get_withOption u.compileOptions "customElement" b)))

section
variable {u : UInput} {c : Component} {a : Attribute} {b0 : Bool} (hs : Setting u c a b0)
include hs

theorem Setting.attr : optAttr c "customElement" = some a :=
  (optionsAttr_attr (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes u.compileOptions
    hs.sole.attr).1

/-- Whether the component is a custom element component (sec-resolvecomponentoptions step 7): the
    option is true, or the value of the attribute is not `null`. -/
theorem Setting.isCe_iff :
    isCe u c = true ↔ b0 = true ∨ ¬IsNull (uSyn u.groups u.syntax) a := by
  have h := (isCustomElement_attr (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes
    u.compileOptions hs.sole.attr).2.1
  have ho : (CheckOptions.ofCompile u.compileOptions).customElement = b0 :=
    ofCompile_ceOption (rulesCtx u c) hs.option
  rw [ho] at h
  exact h

/-- An accepted value is never a reason to reject the component: the errors of the component are those
    of the component without the attribute, with the option set to whether it is a custom element
    component. -/
theorem Setting.errors_iff (hv : ∀ k, ¬ValueError (uSyn u.groups u.syntax) a.value k) {d : UDiag}
    (hd : d.severity = .error) : d ∈ (compile u c).diagnostics ↔
      d ∈ (compile (setCe u (isCe u c)) (withoutAttribute c "customElement")).diagnostics := by
  obtain ⟨ps, hco⟩ := hs.options
  refine (Pkg00Front07.errors_without u c hco hs.sole hs.option (hs.reset _) hd).trans (or_iff_right ?_)
  rintro ⟨x, hx, -, rfl, -⟩
  rw [Pkg00Front07.customElementDiags_eq u c hs.sole] at hx
  split at hx
  · rename_i e he
    exact hv e ((readCustomElement_error_iff (rulesCtx u c) a e).mp he)
  · split at hx
    · rw [List.mem_singleton] at hx; subst hx
      rw [UDiag.severity_ofX] at hd; cases hd
    · cases hx

/-- An accepted value: no code of ReadCustomElementOption is reported, and the component is accepted
    exactly when it is accepted without the attribute. -/
theorem Setting.accepts (hv : ∀ k, ¬ValueError (uSyn u.groups u.syntax) a.value k) :
    (∀ k ∈ valueCodes, ∀ sp, ¬Reports u c (.ext k) sp) ∧
      (Accepted u c ↔ Accepted (setCe u (isCe u c)) (withoutAttribute c "customElement")) := by
  refine ⟨(no_code_iff u c hs.attr).mpr hv, ?_⟩
  rw [Pkg00Front07.accepted_iff_no_error, Pkg00Front07.accepted_iff_no_error]
  exact ⟨fun h d hd he => h d ((hs.errors_iff hv he).mpr hd) he,
    fun h d hd he => h d ((hs.errors_iff hv he).mp hd) he⟩

omit hs in
theorem null_valid {syn : JsSyntax} (hn : IsNull syn a) : ∀ k, ¬ValueError syn a.value k := by
  obtain ⟨e, sp, he, hs⟩ := hn
  have hx : ∀ {e'}, IsExpression a.value e' → e' = e := by
    rintro e' ⟨sp', h⟩; rw [he] at h; cases h; rfl
  intro k h
  cases h with
  | noValue h => rw [h] at he; cases he
  | mixed h | text h => rw [h] at he; cases he
  | nonObject h h1 => rw [hx h] at h1; exact h1 hs
  | object h h1 => rw [hx h, hs] at h1; cases h1

/-- **options.ce.null**, "accepted": `customElement={null}` has no code of ReadCustomElementOption, and
    the component has exactly the errors that it has without the attribute and with the same value of
    the compile option. So the attribute does not make it a custom element component: for example
    `$host()` stays an error without the option. -/
theorem null_accepted (hn : IsNull (uSyn u.groups u.syntax) a) :
    (∀ k ∈ valueCodes, ∀ sp, ¬Reports u c (.ext k) sp) ∧
      (∀ d : UDiag, d.severity = .error → (d ∈ (compile u c).diagnostics ↔
        d ∈ (compile (setCe u b0) (withoutAttribute c "customElement")).diagnostics)) ∧
      (Accepted u c ↔ Accepted (setCe u b0) (withoutAttribute c "customElement")) := by
  have hc : isCe u c = b0 := by
    rw [Bool.eq_iff_iff, hs.isCe_iff]; simp [hn]
  have h1 := hs.accepts (null_valid hn)
  have h2 := fun d hd => hs.errors_iff (null_valid hn) (d := d) hd
  rw [hc] at h1 h2
  exact ⟨h1.1, h2, h1.2⟩

/-- **options.ce.null**, "configure nothing": the client module of the component has no custom element
    configuration, and in every program it does what the module without the attribute does, for
    every value of the compile option (ce.compile.null). -/
theorem null_configures_nothing (hn : IsNull (uSyn u.groups u.syntax) a) :
    ceAttr (rulesCtx u c) = .null ∧
    ∀ {V W S : Type} (O : Pkg19CustomElements01.ModOracle V W Js S)
      (w : Pkg19CustomElements01.World V W S) (pre post : List (Pkg19CustomElements01.Mod W Js))
      (gs : List Es.PlacedGroup) (id : String) (hmr : Bool) (fallback : String → Option W),
      let m := Pkg19CustomElements02.modOf (rulesCtx u c) gs id hmr fallback
      Pkg19CustomElements01.run O w (pre ++ { m with attr := .absent } :: post) =
        Pkg19CustomElements01.run O w (pre ++ m :: post) :=
  ⟨null_ceAttr _ _ _ _ hs.sole.attr hn, fun O w pre post gs id hmr fallback =>
    Pkg19CustomElements02.null_same _ _ _ _ hs.sole.attr hn O w pre post gs id hmr fallback⟩

/-- A valid object literal (options.ce.valid-object): identifier keys only, and valid values of the
    properties `tag`, `props` and `shadow` where they are present. Nothing is asked of the value of
    `extend` and of properties with other keys. -/
structure ValidConfig (syn : JsSyntax) (ps : List JsProperty) : Prop where
  plain : PlainObject ps
  tag : ∀ p, Property ps "tag" p → TagValue syn p.value
  props : ∀ p, Property ps "props" p → PropsValue syn p.value
  shadow : ∀ p, Property ps "shadow" p → ShadowValue syn p.value

omit hs in
/-- An object literal has no error exactly when it is valid (options.ce.valid-object). -/
theorem object_valid_iff {syn : JsSyntax} {ps : List JsProperty} :
    (∀ k, ¬ObjectError syn ps k) ↔ ValidConfig syn ps := by
  constructor
  · intro h
    have h1 : PlainObject ps := Classical.byContradiction fun hn => by
      obtain ⟨p, hp, h2⟩ := (not_plain_iff ps).mp hn
      exact h _ (.shape hp h2)
    have h2 : ∀ p, Property ps "tag" p → TagValue syn p.value := by
      intro p hp
      by_cases hs : ∃ s, syn.shape p.value = .literal (.string s)
      · obtain ⟨s, hs⟩ := hs
        exact ⟨s, hs, fun k hk => h k (.tag h1 hp hs hk)⟩
      · exact absurd (.tagKind h1 hp (not_exists.mp hs)) (h _)
    have h3 : ∀ p, Property ps "props" p → PropsValue syn p.value :=
      fun p hp => Classical.byContradiction fun hn => h _ (.props h1 h2 hp hn)
    exact ⟨h1, h2, h3, fun p hp => Classical.byContradiction fun hn => h _ (.shadow h1 h2 h3 hp hn)⟩
  · intro ⟨h1, h2, h3, h4⟩ k h
    cases h with
    | shape hp h => exact (not_plain_iff ps).mpr ⟨_, hp, h⟩ h1
    | tagKind _ hp h => obtain ⟨s, hs, _⟩ := h2 _ hp; exact h s hs
    | tag _ hp hs hk => obtain ⟨s, hs', h⟩ := h2 _ hp; rw [hs] at hs'; cases hs'; exact h _ hk
    | props _ _ hp h => exact h (h3 _ hp)
    | shadow _ _ _ hp h => exact h (h4 _ hp)

omit hs in
theorem object_valid {syn : JsSyntax} {e : Js} {ps : List JsProperty} (hv : IsExpression a.value e)
    (ho : syn.bareShape e = .object ps) :
    (∀ k, ¬ValueError syn a.value k) ↔ ValidConfig syn ps := by
  rw [← object_valid_iff]
  refine forall_congr' fun k => not_congr ⟨fun h => ?_, .object hv ho⟩
  obtain ⟨sp, he⟩ := hv
  have hx : ∀ {e'}, IsExpression a.value e' → e' = e := by
    rintro e' ⟨sp', h⟩; rw [he] at h; cases h; rfl
  cases h with
  | noValue h => rw [h] at he; cases he
  | mixed h | text h => rw [h] at he; cases he
  | nonObject h _ h1 => rw [hx h] at h1; exact absurd ho (h1 ps)
  | object h h1 h2 => rw [hx h, ho] at h1; cases h1; exact h2

/-- **options.ce.valid-object**: an object literal is accepted exactly when it is valid
    (`ValidConfig`): none of the five codes is reported. For a valid one the component is accepted
    exactly when it is without the attribute, as a custom element component (the option set to
    true). -/
theorem valid_object {e : Js} {ps : List JsProperty} (hv : IsExpression a.value e)
    (ho : (uSyn u.groups u.syntax).bareShape e = .object ps) :
    ((∀ k ∈ valueCodes, ∀ sp, ¬Reports u c (.ext k) sp) ↔ ValidConfig (uSyn u.groups u.syntax) ps) ∧
    (ValidConfig (uSyn u.groups u.syntax) ps →
      (Accepted u c ↔ Accepted (setCe u true) (withoutAttribute c "customElement"))) := by
  refine ⟨(no_code_iff u c hs.attr).trans (object_valid hv ho), fun h => ?_⟩
  have hc : isCe u c = true := hs.isCe_iff.mpr (.inr (by
    rintro ⟨e', sp', h1, h2⟩
    obtain ⟨sp, h⟩ := hv
    rw [h] at h1; cases h1
    rw [ho] at h2; cases h2))
  have h1 := (hs.accepts ((object_valid hv ho).mpr h)).2
  rwa [hc] at h1

/-- **options.ce.empty-tag**: the empty tag name is accepted, as the text `customElement=""` and as the
    `tag` of an object literal, next to any valid other properties: none of the five codes is
    reported, and the component is accepted exactly when it is without the attribute, as a custom
    element component. -/
theorem empty_tag (hv : (∃ raw sp, a.value.chunkList = [.text raw "" sp]) ∨
      ∃ e ps p, IsExpression a.value e ∧ (uSyn u.groups u.syntax).bareShape e = .object ps ∧
        PlainObject ps ∧ Property ps "tag" p ∧
        (uSyn u.groups u.syntax).shape p.value = .literal (.string "") ∧
        (∀ q, Property ps "props" q → PropsValue (uSyn u.groups u.syntax) q.value) ∧
        ∀ q, Property ps "shadow" q → ShadowValue (uSyn u.groups u.syntax) q.value) :
    (∀ k ∈ valueCodes, ∀ sp, ¬Reports u c (.ext k) sp) ∧
      (Accepted u c ↔ Accepted (setCe u true) (withoutAttribute c "customElement")) := by
  rcases hv with ⟨raw, sp, hv⟩ | ⟨e, ps, p, hv, ho, h1, h2, h3, h4, h5⟩
  · have hc : isCe u c = true := hs.isCe_iff.mpr (.inr (by
      rintro ⟨e', sp', h1, -⟩; rw [hv] at h1; cases h1))
    have h := hs.accepts (fun k h => by
      cases h with
      | noValue h => rw [h] at hv; cases hv
      | mixed h => rw [hv] at h; cases h
      | text h h' => rw [hv] at h; cases h; exact (no_tagError_iff "").mpr (.inl rfl) _ h'
      | nonObject h | object h => obtain ⟨_, h⟩ := h; rw [hv] at h; cases h)
    rwa [hc] at h
  · have hvalid : ValidConfig (uSyn u.groups u.syntax) ps := by
      refine ⟨h1, fun q hq => ?_, h4, h5⟩
      have : q = p := by
        have a1 := (propNamed_iff "tag" q ps).mpr hq
        rw [(propNamed_iff "tag" p ps).mpr h2] at a1; cases a1; rfl
      subst this
      exact ⟨"", h3, (no_tagError_iff "").mpr (.inl rfl)⟩
    have h := valid_object hs hv ho
    exact ⟨h.1.mpr hvalid, h.2 hvalid⟩

end

end SvelteElements.Pkg01SourceText10
