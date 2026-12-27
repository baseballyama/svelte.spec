/-
  Annex D.12 (SvelteElements), work package 01-source-text-11, part 5: options.combine.element-wins
  (sec-resolvecomponentoptions).

  * `element_wins`: in the record that `resolve` returns, each of the six options has the value of the attribute
    of `<svelte:options>` when it is present, whatever the compile options are;
  * `compile_option_used`: without the attribute it has the value of the compile option, or its default;
  * the rest of the compiler reads these values: `mode_effective` (`runes`: the mode of the component),
    `legacy_effective` (`immutable`, `accessors`: `Pkg91AnnexBLegacy03`, the model of the runtime of legacy
    components), `render_effective` (`namespace`, `preserveWhitespace`: `SvelteRender.Rows.resolveRun`, the
    options of the lowering of `render`). For `css` see also `css_unused`.
-/
import SvelteElements.Pkg01SourceText11Reqs
import SvelteRender.RowsOptions

namespace SvelteElements.Pkg01SourceText11

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText11
open SvelteStatic.Pkg01SourceText09 (StaticValue)
open SvelteElements.Pkg22CustomRenderers01 (callArg optAttr)

/-! ## The values of the attributes -/

/-- `staticLit` is StaticOptionValue (sec-staticoptionvalue) for a value other than null. -/
theorem staticLit_of {syn : JsSyntax} {v : AttrValue} {l : JsLiteral} (h : StaticValue syn v l)
    (hl : l ≠ .null) : staticLit syn v = some l := by
  unfold staticLit
  cases h with
  | noValue => rfl
  | empty h => rw [h]
  | text h => rw [h]
  | literal h h' => rw [h]; dsimp only; rw [h']
  | notLiteral | several => exact absurd rfl hl

theorem attrBool_of {syn : JsSyntax} {a : Attribute} {b : Bool} (h : StaticValue syn a.value (.boolean b)) :
    attrBool syn a = some b := by
  unfold attrBool; rw [staticLit_of h (by simp)]

theorem attrNs_of {syn : JsSyntax} {a : Attribute} {s : String} (h : StaticValue syn a.value (.string s)) :
    attrNs syn a = nsOf s := by
  unfold attrNs; rw [staticLit_of h (by simp)]

/-- The record of a compilation that gets it (sec-resolvecomponentoptions). -/
theorem effective_eq {i : Input} {c : Component} {e : Effective} (h : (compile i c).effective = some e) :
    ∃ css runes ce renderer, (resolveCss i.options (callArg i.filename) c).result = .ok css ∧
      (resolveRunes i.syn i.options (callArg i.filename) c).result = .ok runes ∧
      e = { css, runes, «namespace» := pickNs i.syn c (i.object.get "namespace"),
            immutable := pickBool i.syn c "immutable" (i.object.get "immutable"),
            accessors := pickBool i.syn c "accessors" (i.object.get "accessors"),
            preserveWhitespace := pickBool i.syn c "preserveWhitespace" (i.object.get "preserveWhitespace"),
            customElement := ce, async := optionBool ((i.object.get "experimental").get "async"),
            customRenderer := renderer } := by
  unfold compile at h
  split at h
  · cases h
  · dsimp only at h
    obtain ⟨_, _, _, ⟨_, hr⟩ | ⟨_, css, runes, ce, v, h1, h2, _, _, hr⟩⟩ :=
      resolve_spec i.syn i.options i.filename c
    · rw [hr] at h; cases h
    · rw [hr] at h
      cases h
      refine ⟨css, runes, ce, v, h1, h2, ?_⟩
      simp only [at_get]
      rfl

/-- **options.combine.element-wins**: for every compile options object, an option that `<svelte:options>` sets has the
    value that the element gives it. (`css` has one accepted value there, `"injected"`; `nsOf` are the
    accepted Strings of `namespace`.) -/
theorem element_wins {i : Input} {c : Component} {e : Effective} (h : (compile i c).effective = some e) :
    (∀ a b, optAttr c "runes" = some a → StaticValue i.syn a.value (.boolean b) → e.runes = some b) ∧
    (∀ a s n, optAttr c "namespace" = some a → StaticValue i.syn a.value (.string s) → nsOf s = some n →
      e.namespace = n) ∧
    (∀ a, optAttr c "css" = some a → e.css = .injected) ∧
    (∀ a b, optAttr c "immutable" = some a → StaticValue i.syn a.value (.boolean b) → e.immutable = b) ∧
    (∀ a b, optAttr c "accessors" = some a → StaticValue i.syn a.value (.boolean b) → e.accessors = b) ∧
    (∀ a b, optAttr c "preserveWhitespace" = some a → StaticValue i.syn a.value (.boolean b) →
      e.preserveWhitespace = b) := by
  obtain ⟨css, runes, ce, v, h1, h2, rfl⟩ := effective_eq h
  have pick : ∀ n (o : OptValue) a b, optAttr c n = some a → StaticValue i.syn a.value (.boolean b) →
      pickBool i.syn c n o = b := by
    intro n o a b ha hb; unfold pickBool; rw [ha]; dsimp only; rw [attrBool_of hb]; rfl
  refine ⟨fun a b ha hb => ?_, fun a s n ha hs hn => ?_, fun a ha => ?_, pick _ _, pick _ _, pick _ _⟩
  · unfold resolveRunes at h2; rw [ha] at h2
    cases h2; exact attrBool_of hb
  · show pickNs i.syn c _ = n
    unfold pickNs; rw [ha]; dsimp only; rw [attrNs_of hs, hn]; rfl
  · unfold resolveCss at h1; rw [ha] at h1
    cases h1; rfl

/-- The compile option otherwise (sec-resolvecomponentoptions): without the attribute, an option has the value of
    the compile option (for `css` and `runes` also the result of a function), or its default. -/
theorem compile_option_used {i : Input} {c : Component} {e : Effective} (h : (compile i c).effective = some e) :
    (optAttr c "runes" = none → e.runes = match (i.options.get "runes").asFn with
      | some f => asBool (f (callArg i.filename))
      | none => asBool (i.object.get "runes")) ∧
    (optAttr c "namespace" = none → e.namespace = optionNs (i.object.get "namespace")) ∧
    (optAttr c "css" = none →
      cssMode (input (i.options.get "css") (.string "external") (callArg i.filename)) = some e.css) ∧
    (optAttr c "immutable" = none → e.immutable = optionBool (i.object.get "immutable")) ∧
    (optAttr c "accessors" = none → e.accessors = optionBool (i.object.get "accessors")) ∧
    (optAttr c "preserveWhitespace" = none →
      e.preserveWhitespace = optionBool (i.object.get "preserveWhitespace")) := by
  obtain ⟨css, runes, ce, v, h1, h2, rfl⟩ := effective_eq h
  have pick : ∀ n (o : OptValue), optAttr c n = none → pickBool i.syn c n o = optionBool o := by
    intro n o ha; unfold pickBool; rw [ha]
  refine ⟨fun ha => ?_, fun ha => ?_, fun ha => ?_, pick _ _, pick _ _, pick _ _⟩
  · unfold resolveRunes at h2; rw [ha] at h2
    dsimp only at h2 ⊢
    cases hf : (i.options.get "runes").asFn with
    | some f => rw [hf] at h2; cases h2; rfl
    | none => rw [hf] at h2; cases h2; rw [at_get]; rfl
  · show pickNs i.syn c _ = _
    unfold pickNs; rw [ha]
  · unfold resolveCss at h1; rw [ha] at h1
    dsimp only at h1 ⊢
    rw [evaluate_eq] at h1
    cases hm : cssMode (input (i.options.get "css") (.string "external") (callArg i.filename)) with
    | none => rw [hm] at h1; cases h1
    | some m => rw [hm] at h1; cases h1; rfl

/-! ## The other parts of the compiler read the record -/

/-- The plain attributes among the items of a start tag (sec-attributes-syntax), as `XCtx.plainAttrs`. -/
def plain (l : List AttrItem) : List Attribute := l.filterMap (fun | .attribute a => some a | _ => none)

theorem findSome_value (n : String) : ∀ l : List AttrItem,
    l.findSome? (fun | .attribute a => if a.name == n then some a.value else none | _ => none) =
      ((plain l).find? (·.name == n)).map (·.value)
  | [] => rfl
  | .attribute a :: l => by
    simp only [List.findSome?_cons, plain, List.filterMap_cons, List.find?_cons]
    cases h : a.name == n with
    | true => rfl
    | false => simpa [plain] using findSome_value n l
  | .spread _ _ :: l => by simpa [List.findSome?_cons, plain] using findSome_value n l
  | .directive _ :: l => by simpa [List.findSome?_cons, plain] using findSome_value n l
  | .attach _ _ :: l => by simpa [List.findSome?_cons, plain] using findSome_value n l

theorem optionAttribute_eq (c : Component) (n : String) :
    Pkg91AnnexBLegacy03.optionAttribute c n = (optAttr c n).map (·.value) := by
  unfold Pkg91AnnexBLegacy03.optionAttribute optAttr
  cases c.options.head? with
  | none => rfl
  | some e => exact findSome_value n e.attributes

theorem bareShape_literal {syn : JsSyntax} {e : Js} {l : JsLiteral} (h : syn.shape e = .literal l) :
    syn.bareShape e = .literal l := by
  unfold JsSyntax.bareShape
  cases e.span.stop - e.span.start with
  | zero => exact h
  | succ n => unfold bareShapeN; rw [h]

theorem chunk_of_single {v : AttrValue} {e : Js} (h : v.singleExpression? = some e) :
    ∃ sp, v.chunkList = [.expression e sp] := by
  unfold AttrValue.singleExpression? at h
  split at h <;> cases h <;> exact ⟨_, rfl⟩

/-- `Pkg01SourceText01.staticBool`, which does not look into parentheses, agrees with `staticLit`. -/
theorem attrBool_of_staticBool {syn : JsSyntax} {a : Attribute} {b : Bool}
    (h : SvelteStatic.Pkg01SourceText01.staticBool syn a.value = some b) : attrBool syn a = some b := by
  unfold SvelteStatic.Pkg01SourceText01.staticBool at h
  unfold attrBool staticLit
  split at h
  · rename_i hv; cases h; rw [hv]; rfl
  · split at h
    · rename_i b' hs
      cases h
      obtain ⟨e, he, hs⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨sp, hc⟩ := chunk_of_single he
      rw [hc]; dsimp only; rw [bareShape_literal hs]
    · cases h

/-- **`runes`**: the check of the component determines the mode with the resolved option (DetermineComponentMode,
    sec-determinecomponentmode): runes mode for `true` and legacy mode for `false`, wherever it was set. -/
theorem mode_effective {i : Input} {c : Component} {e : Effective} (h : (compile i c).effective = some e) :
    effectiveRunes i.syn (CheckOptions.ofCompile e.toCompile) c = e.runes ∧
    ∀ b, e.runes = some b → ((restInput i e).ctx c).mode = if b then .runes else .legacy := by
  have hco : (CheckOptions.ofCompile e.toCompile).runes = e.runes := by
    unfold CheckOptions.ofCompile Effective.toCompile
    rw [oget_cons_self]
    cases e.runes <;> rfl
  have key : effectiveRunes i.syn (CheckOptions.ofCompile e.toCompile) c = e.runes := by
    rw [Pkg91AnnexBLegacy03.effectiveRunes_attribute, optionAttribute_eq, hco]
    obtain ⟨css, runes, ce, v, h1, h2, rfl⟩ := effective_eq h
    dsimp only
    cases ha : optAttr c "runes" with
    | none => rfl
    | some a =>
      unfold resolveRunes at h2
      rw [ha] at h2
      cases h2
      simp only [Option.map_some]
      split
      · rename_i hv
        rw [attrBool_of_staticBool (b := true)]
        rw [Option.some.inj hv]; rfl
      · rename_i v hn hv
        split
        · rename_i b hs
          rw [attrBool_of_staticBool (b := b)]
          rw [Option.some.inj hv]
          unfold SvelteStatic.Pkg01SourceText01.staticBool
          split
          · exact absurd rfl hn
          · rw [hs]
        · rfl
      · rename_i hv; cases hv
  refine ⟨key, fun b hb => ?_⟩
  show determineMode i.syn _ (CheckOptions.ofCompile e.toCompile) c = _
  unfold determineMode
  rw [key, hb]
  cases b <;> rfl

/-- An attribute with a Boolean that `staticBool` reads: one without parentheses around the literal. -/
def Plain (syn : JsSyntax) (c : Component) (n : String) : Prop :=
  ∀ a, optAttr c n = some a → ∃ b, SvelteStatic.Pkg01SourceText01.staticBool syn a.value = some b

/-- **`immutable` and `accessors`**: the options with which the model of legacy components runs a component
    (`Pkg91AnnexBLegacy03.view`, sec-legacy-immutable, sec-legacy-accessors) are those of the record. -/
theorem legacy_effective {i : Input} {c : Component} {e : Effective} (h : (compile i c).effective = some e)
    (h1 : Plain i.syn c "immutable") (h2 : Plain i.syn c "accessors") :
    Pkg91AnnexBLegacy03.effectiveBool i.syn i.object c "immutable" = e.immutable ∧
      Pkg91AnnexBLegacy03.effectiveBool i.syn i.object c "accessors" = e.accessors := by
  obtain ⟨css, runes, ce, v, _, _, rfl⟩ := effective_eq h
  have key : ∀ n, Plain i.syn c n → Pkg91AnnexBLegacy03.effectiveBool i.syn i.object c n =
      pickBool i.syn c n (i.object.get n) := by
    intro n hp
    unfold Pkg91AnnexBLegacy03.effectiveBool pickBool
    rw [optionAttribute_eq]
    cases ha : optAttr c n with
    | none =>
      simp only [Option.map_none, optionBool]
      cases i.object.get n <;> simp [asBool]
    | some a =>
      obtain ⟨b, hb⟩ := hp a ha
      simp only [Option.map_some, hb, attrBool_of_staticBool hb]
  exact ⟨key _ h1, key _ h2⟩

section render
open SvelteRender SvelteRender.Rows SvelteRender.Unify

/-- The namespace as the model of rendering writes it. -/
def toNs : NsMode → Ns
  | .html => .html
  | .svg => .svg
  | .mathml => .mathml

/-- The compile options as the lowering of `render` takes them. -/
def compileRun (o : OptValue) : CompileRun :=
  { ns := match o.get "namespace" with
      | .string s => (nsOf s).map toNs
      | _ => none
    preserveWhitespace := asBool (o.get "preserveWhitespace") }

/-- No two attributes have the same name (a syntax error, sec-attributes-early-errors). -/
def Distinct (l : List AttrItem) : Prop :=
  l.Pairwise fun x y => ∀ a b, x = .attribute a → y = .attribute b → a.name ≠ b.name

theorem fold_ns : ∀ (l : List AttrItem) (r : RecordRun), Distinct l → (l.foldl recordStep r).ns =
    match (plain l).find? (·.name == "namespace") with
    | some a => some (nsOfValue a.value)
    | none => r.ns
  | [], _, _ => rfl
  | it :: l, r, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    have ih := fold_ns l (recordStep r it) h2
    rw [List.foldl_cons, ih]
    cases it with
    | «attribute» a =>
      simp only [plain, List.filterMap_cons, List.find?_cons]
      cases hn : a.name == "namespace" with
      | true =>
        have : (List.filterMap (fun | .attribute a => some a | _ => none) l).find?
            (fun x : Attribute => x.name == "namespace") = none := by
          rw [List.find?_eq_none]
          intro b hb hb'
          obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp hb
          cases it <;> cases he
          exact h1 _ hit _ _ rfl rfl ((beq_iff_eq.mp hn).trans (beq_iff_eq.mp hb').symm)
        simp only [this, recordStep, hn, ↓reduceIte]
      | false =>
        have : (recordStep r (.attribute a)).ns = r.ns := by
          simp only [recordStep, hn, Bool.false_eq_true, ↓reduceIte]
          split
          · split <;> rfl
          · rfl
        rw [this]
    | _ => rfl

theorem fold_pw : ∀ (l : List AttrItem) (r : RecordRun), Distinct l →
    (∀ a, (plain l).find? (·.name == "preserveWhitespace") = some a →
      ∃ b, staticOpt a.value = some (.inl b)) → (l.foldl recordStep r).preserveWhitespace =
    match (plain l).find? (·.name == "preserveWhitespace") with
    | some a => match staticOpt a.value with
      | some (.inl b) => some b
      | _ => none
    | none => r.preserveWhitespace
  | [], _, _, _ => rfl
  | it :: l, r, h, hb => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rw [List.foldl_cons]
    cases it with
    | «attribute» a =>
      simp only [plain, List.filterMap_cons, List.find?_cons] at hb ⊢
      cases hn : a.name == "preserveWhitespace" with
      | true =>
        have hno : (List.filterMap (fun | .attribute a => some a | _ => none) l).find?
            (fun x : Attribute => x.name == "preserveWhitespace") = none := by
          rw [List.find?_eq_none]
          intro b hb hb'
          obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp hb
          cases it <;> cases he
          exact h1 _ hit _ _ rfl rfl ((beq_iff_eq.mp hn).trans (beq_iff_eq.mp hb').symm)
        rw [hn] at hb
        obtain ⟨b, hs⟩ := hb a rfl
        have hns : (a.name == "namespace") = false := by
          rw [beq_iff_eq.mp hn]; rfl
        rw [fold_pw l _ h2 (fun a' ha' => by
          rw [show plain l = List.filterMap (fun | .attribute a => some a | _ => none) l from rfl,
            hno] at ha'; cases ha')]
        rw [show plain l = List.filterMap (fun | .attribute a => some a | _ => none) l from rfl, hno]
        simp only [recordStep, hns, hn, Bool.false_eq_true, ↓reduceIte, hs]
      | false =>
        rw [hn] at hb
        rw [fold_pw l _ h2 hb]
        have : (recordStep r (.attribute a)).preserveWhitespace = r.preserveWhitespace := by
          simp only [recordStep, hn, Bool.false_eq_true, ↓reduceIte]
          split <;> rfl
        rw [this]; rfl
    | _ => exact fold_pw l r h2 hb

/-- **`namespace` and `preserveWhitespace`**: the options with which the template of the component is lowered
    (`lowerComponentCo`, sec-instantiatefragment) are those of the record. `fragment` is the template as this
    lowering takes it, with the attributes of the `<svelte:options>` element; the hypotheses `hn` and `hw` say that the
    values of the two attributes are written in a form that `staticOpt` reads, which has no syntax oracle (a
    text, no value, or `{true}` and `{false}` without parentheses). -/
theorem render_effective {i : Input} {c : Component} {e : Effective} (h : (compile i c).effective = some e)
    {fragment : List Node} {el : Element} (hc : c.options.head? = some el)
    (hf : optionAttrs fragment = el.attributes) (hd : Distinct el.attributes)
    (hn : ∀ a, optAttr c "namespace" = some a → ∃ s, StaticValue i.syn a.value (.string s) ∧
      staticOpt a.value = some (.inr s))
    (hw : ∀ a, optAttr c "preserveWhitespace" = some a → ∃ b, StaticValue i.syn a.value (.boolean b) ∧
      staticOpt a.value = some (.inl b)) :
    resolveRun (compileRun i.object) fragment = ⟨toNs e.namespace, e.preserveWhitespace⟩ := by
  obtain ⟨css, runes, ce, v, _, _, rfl⟩ := effective_eq h
  have hattr : ∀ n, optAttr c n = (plain el.attributes).find? (·.name == n) := by
    intro n; unfold optAttr; rw [hc]; rfl
  unfold resolveRun recordOpts
  rw [hf]
  dsimp only
  rw [fold_ns _ _ hd, fold_pw _ _ hd (fun a ha => by
    obtain ⟨b, _, hb⟩ := hw a ((hattr _).trans ha); exact ⟨b, hb⟩), ← hattr, ← hattr]
  congr 1
  · unfold pickNs
    cases ha : optAttr c "namespace" with
    | none =>
      show (compileRun i.object).ns.getD .html = _
      unfold compileRun optionNs
      dsimp only
      cases i.object.get "namespace" with
      | string s => dsimp only; cases nsOf s <;> rfl
      | _ => rfl
    | some a =>
      obtain ⟨s, hs, ht⟩ := hn a ha
      dsimp only
      rw [attrNs_of hs]
      unfold nsOfValue
      rw [ht]
      unfold nsOf
      split <;> split <;> simp_all [toNs]
  · unfold pickBool
    cases ha : optAttr c "preserveWhitespace" with
    | none =>
      show (compileRun i.object).preserveWhitespace.getD false = _
      unfold compileRun optionBool; rfl
    | some a =>
      obtain ⟨b, hb, ht⟩ := hw a ha
      dsimp only
      rw [ht, attrBool_of hb]; rfl

end render

end SvelteElements.Pkg01SourceText11
