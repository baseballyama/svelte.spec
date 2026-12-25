/-
  Annex D.12 (SvelteElements), package "19-custom-elements-02": which components are custom element
  components (ce.compile.option-alone, ce.compile.null): the attribute of `svelte:options`, the
  compile option, the diagnostics of `checkAll` and the evaluation of the client module.
-/
import SvelteElements.Pkg19CustomElements02Slots
import SvelteElements.Pkg19CustomElements01Runs

namespace SvelteElements.Pkg19CustomElements02

open SvelteCore SvelteStatic SvelteElements.CE SvelteElements.Pkg19CustomElements01

variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (c : Component)

/-! ## The compile option -/

/-- The option that `check` reads (`CheckOptions.ofCompile`) is ceOption, the value of the option or the
    result of the function (sec-resolvecomponentoptions step 6), when it is a Boolean. (Any other
    value is the error `options_invalid_value`.) -/
theorem ofCompile_ceOption (y : XCtx) {b : Bool} (h : y.ceOption = some b) :
    (CheckOptions.ofCompile y.co).customElement = b := by
  have ev : ∀ {v r : OptValue} {l : List OptValue}, Options.evaluateFunction v l = some r →
      (match v with | .function r' => r' | _ => v) = r := by
    intro v r l h
    unfold Options.evaluateFunction at h
    dsimp only at h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    exact h.2
  unfold XCtx.ceOption at h
  dsimp only at h
  split at h
  · rename_i b' hb
    cases h
    have hv := ev hb
    unfold CheckOptions.ofCompile
    dsimp only
    revert hv
    cases y.co.get "customElement" with
    | undefined => intro hv; cases hv; rfl
    | bool b => intro hv; cases hv; cases b <;> rfl
    | function r => intro hv; cases hv; cases b <;> rfl
    | _ => intro hv; cases hv
  · cases h

/-! ## The attribute -/

variable {c}

theorem optionsAttr_attr {a : Attribute} (h : Attr c a) :
    (xctx syn st jc co c).optionsAttr "customElement" = some a ∧ a.name = "customElement" := by
  obtain ⟨e, he, ha⟩ := h
  have hm : a ∈ (XCtx.plainAttrs e).filter (·.name == "customElement") := by rw [ha]; simp
  refine ⟨?_, by simpa using (List.mem_filter.mp hm).2⟩
  unfold XCtx.optionsAttr
  show c.options.head?.bind _ = _
  rw [he]
  show (XCtx.plainAttrs e).find? _ = _
  rw [← List.head?_filter, ha]; rfl

theorem optionsAttr_noAttr (h : NoAttr c) :
    (xctx syn st jc co c).optionsAttr "customElement" = none := by
  unfold XCtx.optionsAttr
  show c.options.head?.bind _ = _
  cases hc : c.options with
  | nil => rfl
  | cons e es =>
    show (XCtx.plainAttrs e).find? _ = none
    rw [List.find?_eq_none]
    intro a ha hn
    obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp ha
    split at he
    · cases he
      exact h e (by rw [hc]; simp) a hit (by simpa using hn)
    · cases he

/-- The comparison with the literal `null` of ce.compile.null decides equality with the literal `null`. -/
theorem bne_null (s : ExprShape) : (s != .literal .null) = true ↔ s ≠ .literal .null := by
  cases s with
  | literal l => cases l <;> simp [bne] <;> first | rfl | decide
  | _ => exact iff_of_true rfl (by simp)

open Classical in
/-- The three definitions of isCustomElement (sec-resolvecomponentoptions step 7): the one of the rules
    of `checkAll` (`XCtx.isCustomElement`), the one that the rules for slots read
    (`Ctx.isCustomElement`) and the one of the placement of `$host` (`Pkg06Props01.isCE`). Each says
    that the component is a custom element component if and only if the option is true or the value of
    the attribute is not `null`; the option is the same for the three by `ofCompile_ceOption`. -/
theorem isCustomElement_attr {a : Attribute} (h : Attr c a) :
    ((xctx syn st jc co c).isCustomElement = true ↔
      (xctx syn st jc co c).ceOption = some true ∨ ¬IsNull syn a) ∧
    ((mkCtx syn st (CheckOptions.ofCompile co) c).isCustomElement = true ↔
      (CheckOptions.ofCompile co).customElement = true ∨ ¬IsNull syn a) ∧
    (Pkg06Props01.isCE (xctx syn st jc co c) = true ↔
      (CheckOptions.ofCompile co).customElement = true ∨ ¬IsNull syn a) := by
  have h1 := (optionsAttr_attr syn st jc co h).1
  have hn : (match a.value.chunkList.head? with
      | some (.expression e _) => syn.bareShape e != .literal .null
      | _ => true) = !decide (IsNull syn a) := by
    rw [← decide_not, Bool.eq_iff_iff, decide_eq_true_iff]
    unfold IsNull
    split
    · rename_i e sp he
      simp only [he, Option.some.injEq, Chunk.expression.injEq]
      rw [bne_null]
      constructor
      · rintro h ⟨_, _, ⟨rfl, rfl⟩, h'⟩; exact h h'
      · intro h h'; exact h ⟨e, sp, ⟨rfl, rfl⟩, h'⟩
    · rename_i hne
      refine iff_of_true rfl ?_
      rintro ⟨e, sp, he, _⟩; exact hne e sp he
  have e2 : (xctx syn st jc co c).isCustomElement =
      (!decide (IsNull syn a) || (xctx syn st jc co c).ceOption == some true) := by
    unfold XCtx.isCustomElement
    rw [h1]
    show ((match a.value.chunkList.head? with
      | some (.expression e _) => syn.bareShape e != .literal .null
      | _ => true) || _) = _
    rw [hn]
  have e3 : ∀ o : Bool, (o || !decide (IsNull syn a)) = true ↔ o = true ∨ ¬IsNull syn a := by
    intro o; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; simp [or_comm]
  · rw [← e3, Bool.coe_iff_coe]
    unfold Ctx.isCustomElement
    show ((CheckOptions.ofCompile co).customElement || c.options.any _) = _
    obtain ⟨e, he, ha⟩ := h
    rw [he]
    congr 1
    rw [List.any_cons, List.any_nil, Bool.or_false, ← hn, Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨it, hit, hp⟩
      split at hp
      · rename_i b
        rw [Bool.and_eq_true] at hp
        have : b ∈ (XCtx.plainAttrs e).filter (·.name == "customElement") :=
          List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, hit, rfl⟩, hp.1⟩
        rw [ha, List.mem_singleton] at this
        subst this; exact hp.2
      · cases hp
    · intro hp
      have : a ∈ (XCtx.plainAttrs e).filter (·.name == "customElement") := by rw [ha]; simp
      obtain ⟨hm, hnm⟩ := List.mem_filter.mp this
      obtain ⟨it, hit, hi⟩ := List.mem_filterMap.mp hm
      split at hi
      · cases hi
        exact ⟨_, hit, by dsimp only; rw [Bool.and_eq_true]; exact ⟨hnm, hp⟩⟩
      · cases hi
  · unfold Pkg06Props01.isCE
    rw [← e3, Bool.coe_iff_coe, h1]
    congr 1
    show (!Pkg06Props01.isNullValue syn a) = _
    congr 1
    unfold Pkg06Props01.isNullValue IsNull
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    split
    · rename_i e sp he
      simp [he]
    · rename_i hne
      refine iff_of_false (by simp) ?_
      rintro ⟨e, sp, he, _⟩; exact hne e sp he

/-- Without the attribute the component is a custom element component if and only if the option is
    true, for both contexts. -/
theorem isCustomElement_noAttr (h : NoAttr c) :
    (xctx syn st jc co c).isCustomElement = ((xctx syn st jc co c).ceOption == some true) ∧
    (mkCtx syn st (CheckOptions.ofCompile co) c).isCustomElement =
      (CheckOptions.ofCompile co).customElement := by
  constructor
  · unfold XCtx.isCustomElement
    rw [optionsAttr_noAttr syn st jc co h]; rfl
  · unfold Ctx.isCustomElement
    show ((CheckOptions.ofCompile co).customElement || c.options.any _) = _
    have : (c.options.any fun e => e.attributes.any fun
        | .attribute a => a.name == "customElement" && (match a.value.chunkList.head? with
          | some (.expression v _) => syn.bareShape v != .literal .null
          | _ => true)
        | _ => false) = false := by
      rw [List.any_eq_false]
      intro e he
      rw [Bool.not_eq_true, List.any_eq_false]
      intro it hit hp
      split at hp
      · rename_i a
        rw [Bool.and_eq_true] at hp
        exact h e he a hit (by simpa using hp.1)
      · cases hp
    exact (congrArg _ this).trans (Bool.or_false _)

/-! ## The warning `options_missing_custom_element` -/

/-- The warning is reported at `s` if and only if `s` is the attribute, its value is accepted, and the
    `customElement` option is (or returns) false; only `warningFilter` or a `svelte-ignore` comment of
    JavaScript at that place removes it (options.element.missing-custom-element). -/
theorem missing_iff {a : Attribute} (h : Attr c a) (filtered : List String) (s : Span) :
    xdiag .options_missing_custom_element s ∈ checkAll syn st jc co filtered c ↔
      s = a.span ∧ (∃ r, (xctx syn st jc co c).readCustomElement a = .ok r) ∧
      (xctx syn st jc co c).ceOption = some false ∧ "options_missing_custom_element" ∉ filtered ∧
      "options_missing_custom_element" ∉
        (mkCtx syn st (CheckOptions.ofCompile co) c).scriptIgnoreCodes s := by
  have hname : (AnyCode.ext .options_missing_custom_element).name = "options_missing_custom_element" := by
    decide +kernel
  have hbase : xdiag .options_missing_custom_element s ∉
      (check syn st (CheckOptions.ofCompile co) c).map XDiagnostic.ofBase := by
    intro h; obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  have hrule : xdiag .options_missing_custom_element s ∈ (xctx syn st jc co c).rules ↔
      s = a.span ∧ (∃ r, (xctx syn st jc co c).readCustomElement a = .ok r) ∧
        (xctx syn st jc co c).ceOption = some false := by
    rw [XClean.mem_rules _ rfl]
    unfold XCtx.checkOptionsAttributes
    rw [(optionsAttr_attr syn st jc co h).1, List.mem_append]
    dsimp only
    have h2 : xdiag .options_missing_custom_element s ∉
        (match (xctx syn st jc co c).optionsAttr "customRenderer" with
          | some a => if (((xctx syn st jc co c).co.get "experimental").get "customRenderer").truthy
              then [] else [xdiag .svelte_options_customrenderer_disabled a.span]
          | none => []) := by
      split
      · split <;> simp [xdiag]
      · simp
    refine (or_iff_left h2).trans ?_
    cases hr : (xctx syn st jc co c).readCustomElement a with
    | error e =>
      have := XClean.readCustomElement_clean _ a hr
      constructor
      · intro hm
        simp only [List.mem_singleton, xdiag, XDiagnostic.mk.injEq, AnyCode.ext.injEq] at hm
        rw [← hm.1] at this; cases this
      · rintro ⟨_, ⟨_, h⟩, _⟩; cases h
    | ok r =>
      cases hco : (xctx syn st jc co c).ceOption with
      | none => simp
      | some b => cases b <;> simp [xdiag]
  have hsev : (xdiag .options_missing_custom_element s).severity = .warning := rfl
  have key : ∀ l : List XDiagnostic, ((xdiag .options_missing_custom_element s) ∈
      (if (xctx syn st jc co c).isCustomRenderer then
        l.filter (fun d => !XCtx.rendererExempt d.code) else l)) ↔
      xdiag .options_missing_custom_element s ∈ l := by
    intro l; split
    · rw [List.mem_filter]
      exact and_iff_left rfl
    · rfl
  unfold checkAll
  dsimp only
  rw [List.mem_filter]
  have e1 : (!((xdiag .options_missing_custom_element s).severity == .warning &&
      filtered.contains (xdiag .options_missing_custom_element s).code.name)) = true ↔
      "options_missing_custom_element" ∉ filtered := by
    show (!(Severity.warning == .warning &&
      filtered.contains (AnyCode.ext .options_missing_custom_element).name)) = true ↔ _
    rw [hname]; simp
  have e2 : (!((xdiag .options_missing_custom_element s).severity == .warning &&
      ((mkCtx syn st (CheckOptions.ofCompile co) c).scriptIgnoreCodes s).contains
        (xdiag .options_missing_custom_element s).code.name)) = true ↔
      "options_missing_custom_element" ∉
        (mkCtx syn st (CheckOptions.ofCompile co) c).scriptIgnoreCodes s := by
    show (!(Severity.warning == .warning && List.contains _
      (AnyCode.ext .options_missing_custom_element).name)) = true ↔ _
    rw [hname]; simp
  rw [e1]
  refine (and_congr_left' (key _)).trans ?_
  rw [List.mem_append, or_iff_right hbase, List.mem_filter]
  refine (and_congr_left' (and_congr hrule e2)).trans ?_
  simp only [and_assoc, and_comm, and_left_comm]

/-! ## ce.compile.option-alone -/

/-- What an attribute with the tag name `t` gives: ReadCustomElementOption accepts it, its value is not
    `null`, and the module of the component has a configuration with the tag `t`, for every value of
    the compile option. -/
theorem hasTag_config {y : XCtx} {a : Attribute} {t : String}
    (hy : y.optionsAttr "customElement" = some a) (h : HasTag y a t) :
    (∃ r, y.readCustomElement a = .ok r) ∧ ¬IsNull y.x.syn a ∧
      ∃ cfg, cfg.tag = some t ∧ ∀ option, configOf option (ceAttr y) = some cfg := by
  obtain ⟨hne, hv, h | h⟩ := h
  · obtain ⟨q, raw, sp, ha⟩ := h
    have hs : y.x.staticOptionValue a.value = .str t := by rw [ha]; rfl
    have hr : y.readCustomElement a = .ok none := by
      unfold XCtx.readCustomElement
      rw [ha] at hs ⊢
      simp only [AttrValue.chunkList, List.head?_cons, hs, hv]
    refine ⟨⟨_, hr⟩, ?_, { tag := some t }, rfl, fun option => ?_⟩
    · rintro ⟨e, sp', he, _⟩
      rw [ha] at he; simp [AttrValue.chunkList] at he
    · have : ceAttr y = .tag t := by
        unfold ceAttr
        rw [hy]
        dsimp only
        rw [hr]
        dsimp only
        rw [hs, ha]
        simp only [AttrValue.chunkList, List.head?_cons, hne, ↓reduceIte]
      rw [this]; rfl
  · obtain ⟨e, sp, ps, p, ha, hsh, hr, hp, hs⟩ := h
    refine ⟨⟨_, hr⟩, ?_, config y ps, ?_, fun option => ?_⟩
    · rintro ⟨e', sp', he, hn⟩
      rw [ha] at he; cases he
      rw [hsh] at hn; cases hn
    · unfold config XCtx.propValueShape
      simp only [hp, Option.bind_some, hs, hne, ↓reduceIte]
    · have : ceAttr y = .obj (config y ps) := by
        unfold ceAttr; rw [hy]; dsimp only; rw [hr]
      rw [this]; rfl

/-- **ce.compile.option-alone**, first half: a component whose `svelte:options` element has a
    `customElement` attribute with a tag name is a custom element component, for every value `co` of the
    compile options (so also when the option `customElement` is false), for every rule that asks. -/
theorem option_alone {a : Attribute} {t : String} (h : Attr c a)
    (ht : HasTag (xctx syn st jc co c) a t) :
    (xctx syn st jc co c).isCustomElement = true ∧
      (mkCtx syn st (CheckOptions.ofCompile co) c).isCustomElement = true ∧
      Pkg06Props01.isCE (xctx syn st jc co c) = true := by
  have hn := (hasTag_config (optionsAttr_attr syn st jc co h).1 ht).2.1
  obtain ⟨h1, h2, h3⟩ := isCustomElement_attr syn st jc co h
  exact ⟨h1.mpr (.inr hn), h2.mpr (.inr hn), h3.mpr (.inr hn)⟩

/-- **ce.compile.option-alone**, second half: its tag is defined. In every program and for every
    JavaScript, whenever the evaluation of the client module of the component throws nothing, the tag
    maps to the class of `component.element` from there to the end of the program, for every value `co`
    of the compile options. (`hhmr`: with the `hmr` option, a tag that is defined already is kept,
    ce.compile.define-hmr. When the evaluation throws: `Pkg19CustomElements01.run_throws_iff`.) -/
theorem option_alone_define {a : Attribute} {t : String} (h : Attr c a)
    (ht : HasTag (xctx syn st jc co c) a t) {V W S : Type} {O : ModOracle V W Js S}
    {w0 w w1 w' : World V W S} {ms : List (Mod W Js)} {o : Outcome V} (gs : List Es.PlacedGroup)
    (id : String) (hmr : Bool) (fallback : String → Option W)
    (hat : At O w0 ms (modOf (xctx syn st jc co c) gs id hmr fallback) w w1 o w')
    (hthrew : o.threw = none) (hhmr : hmr = true →
      getAttr t (afterScript O w (modOf (xctx syn st jc co c) gs id hmr fallback)).registry = none) :
    ∃ v k, o.element = some v ∧ O.toClass v = some k ∧ getAttr t w1.registry = some k ∧
      getAttr t w'.registry = some k := by
  obtain ⟨cfg, h1, h2⟩ := (hasTag_config (optionsAttr_attr syn st jc co h).1 ht).2.2
  exact define_tag hat (h2 _) h1 hthrew hhmr

/-- The evaluation of a module reads the compile option and the attribute only through the
    configuration that the two give (sec-custom-element-compilation-static). -/
theorem evalMod_configOf {V W E S : Type} (O : ModOracle V W E S) (w : World V W S) (m : Mod W E)
    (option : Bool) (attr : CeAttr E) (h : configOf option attr = m.config) :
    evalMod O w { m with option, attr } = evalMod O w m := by
  have hc : ({ m with option, attr } : Mod W E).config = m.config := h
  unfold evalMod
  rw [hc]
  rfl

theorem run_configOf {V W E S : Type} (O : ModOracle V W E S) (w : World V W S)
    (pre post : List (Mod W E)) (m : Mod W E) (option : Bool) (attr : CeAttr E)
    (h : configOf option attr = m.config) :
    run O w (pre ++ { m with option, attr } :: post) = run O w (pre ++ m :: post) := by
  rw [run_append, run_append]
  simp only [run, evalMod_configOf O _ m option attr h]

/-- **ce.compile.option-alone**, "even when the `customElement` compile option is `false`": for a
    component whose attribute has a tag name, the option has no effect at all on what its module does.
    With the option `b` in place of the one of the compiler, the same program gives the same registry,
    classes and events and the same outcomes, also those that throw. -/
theorem option_alone_same {a : Attribute} {t : String} (h : Attr c a)
    (ht : HasTag (xctx syn st jc co c) a t) {V W S : Type} (O : ModOracle V W Js S) (w : World V W S)
    (pre post : List (Mod W Js)) (gs : List Es.PlacedGroup) (id : String) (hmr : Bool)
    (fallback : String → Option W) (b : Bool) :
    run O w (pre ++ { modOf (xctx syn st jc co c) gs id hmr fallback with option := b } :: post) =
      run O w (pre ++ modOf (xctx syn st jc co c) gs id hmr fallback :: post) := by
  obtain ⟨cfg, _, h2⟩ := (hasTag_config (optionsAttr_attr syn st jc co h).1 ht).2.2
  exact run_configOf O w pre post (modOf (xctx syn st jc co c) gs id hmr fallback) b
    (ceAttr (xctx syn st jc co c)) ((h2 b).trans (h2 _).symm)

/-- **ce.compile.option-alone**, the warning: for an attribute with a tag name, the compiler emits
    `options_missing_custom_element` if and only if the option is (or returns) false, unless
    `warningFilter` or a `svelte-ignore` comment removes the code. -/
theorem option_alone_warning {a : Attribute} {t : String} (h : Attr c a)
    (ht : HasTag (xctx syn st jc co c) a t) (filtered : List String)
    (hf : "options_missing_custom_element" ∉ filtered)
    (hi : "options_missing_custom_element" ∉
      (mkCtx syn st (CheckOptions.ofCompile co) c).scriptIgnoreCodes a.span) :
    (∃ s, xdiag .options_missing_custom_element s ∈ checkAll syn st jc co filtered c) ↔
      (xctx syn st jc co c).ceOption = some false := by
  have hr := (hasTag_config (optionsAttr_attr syn st jc co h).1 ht).1
  constructor
  · rintro ⟨s, hs⟩; exact ((missing_iff syn st jc co h filtered s).mp hs).2.2.1
  · intro ho; exact ⟨_, (missing_iff syn st jc co h filtered a.span).mpr ⟨rfl, hr, ho, hf, hi⟩⟩

/-! ## ce.compile.null -/

/-- **ce.compile.null**: `customElement={null}` does not make a component a custom element component:
    it is one if and only if the compile option is true, as without the attribute
    (`isCustomElement_noAttr`), for every rule that asks. -/
theorem null_not_custom_element {a : Attribute} (h : Attr c a) (hn : IsNull syn a) :
    ((xctx syn st jc co c).isCustomElement = true ↔ (xctx syn st jc co c).ceOption = some true) ∧
    (mkCtx syn st (CheckOptions.ofCompile co) c).isCustomElement =
      (CheckOptions.ofCompile co).customElement ∧
    Pkg06Props01.isCE (xctx syn st jc co c) = (CheckOptions.ofCompile co).customElement := by
  obtain ⟨h1, h2, h3⟩ := isCustomElement_attr syn st jc co h
  simp only [hn, not_true_eq_false, or_false] at h1 h2 h3
  exact ⟨h1, Bool.eq_iff_iff.mpr h2, Bool.eq_iff_iff.mpr h3⟩

/-- The module of a component with `customElement={null}` has the attribute `null`. -/
theorem null_ceAttr {a : Attribute} (h : Attr c a) (hn : IsNull syn a) :
    ceAttr (xctx syn st jc co c) = .null := by
  obtain ⟨e, sp, he, hs⟩ := hn
  have hs' : (xctx syn st jc co c).x.syn.bareShape e = .literal .null := hs
  have hr : (xctx syn st jc co c).readCustomElement a = .ok none := by
    unfold XCtx.readCustomElement
    split
    · rename_i hv; rw [hv] at he; cases he
    · rw [he]; dsimp only; rw [hs']
  unfold ceAttr
  rw [(optionsAttr_attr syn st jc co h).1]
  dsimp only
  rw [hr]
  dsimp only
  rw [he]

/-- **ce.compile.null**, the client module: with `customElement={null}` and the option false the
    component is an ordinary component. The evaluation of its module does what its script does and
    nothing else: it defines no element and creates no class, and the component has no `element`
    property (ce.compile.no-element). -/
theorem null_ordinary {a : Attribute} (h : Attr c a) (hn : IsNull syn a)
    (ho : (xctx syn st jc co c).ceOption = some false) {V W S : Type} {O : ModOracle V W Js S}
    {w0 w w1 w' : World V W S} {ms : List (Mod W Js)} {o : Outcome V} (gs : List Es.PlacedGroup)
    (id : String) (hmr : Bool) (fallback : String → Option W)
    (hat : At O w0 ms (modOf (xctx syn st jc co c) gs id hmr fallback) w w1 o w') :
    (modOf (xctx syn st jc co c) gs id hmr fallback).config = none ∧ o.element = none ∧
      w1 = afterScript O w (modOf (xctx syn st jc co c) gs id hmr fallback) := by
  have hopt : (modOf (xctx syn st jc co c) gs id hmr fallback).option = false :=
    ofCompile_ceOption (xctx syn st jc co c) ho
  have hattr : (modOf (xctx syn st jc co c) gs id hmr fallback).attr = .null :=
    null_ceAttr syn st jc co h hn
  refine ⟨?_, no_element hat hopt (.inr hattr)⟩
  unfold Mod.config
  rw [hattr, hopt]; rfl

/-- **ce.compile.null**, for every value of the option: in every program, the module of a component
    with `customElement={null}` does what the same module without the attribute does. -/
theorem null_same {a : Attribute} (h : Attr c a) (hn : IsNull syn a) {V W S : Type}
    (O : ModOracle V W Js S) (w : World V W S) (pre post : List (Mod W Js))
    (gs : List Es.PlacedGroup) (id : String) (hmr : Bool) (fallback : String → Option W) :
    run O w (pre ++ { modOf (xctx syn st jc co c) gs id hmr fallback with attr := .absent } :: post) =
      run O w (pre ++ modOf (xctx syn st jc co c) gs id hmr fallback :: post) := by
  refine run_configOf O w pre post (modOf (xctx syn st jc co c) gs id hmr fallback) _ .absent ?_
  show _ = configOf _ (ceAttr (xctx syn st jc co c))
  rw [null_ceAttr syn st jc co h hn]; rfl

/-! ## The rules for slots -/

/-- **ce.compile.slot-no-deprecation**, for `checkAll`: a component with a `customElement` attribute
    other than `null`, or with the option, has no `slot_element_deprecated`; with
    `customElement={null}` and the option false, or without both, a slot element of a runes-mode
    component has it (unless a comment or `warningFilter` removes it). -/
theorem slot_deprecated_checkAll {a : Attribute} (h : Attr c a) (filtered : List String) (s : Span) :
    (⟨.base .slot_element_deprecated, s⟩ : XDiagnostic) ∈ checkAll syn st jc co filtered c ↔
      (CheckOptions.ofCompile co).customElement = false ∧ IsNull syn a ∧
      (mkCtx syn st (CheckOptions.ofCompile co) c).runes = true ∧
      (∃ v ∈ fragVisits st c, ∃ i e, v.nodes[i]? = some (.element e) ∧
        Ctx.isSlotElement v.ancestors e = true ∧ e.span = s ∧
        ((mkCtx syn st (CheckOptions.ofCompile co) c).nodeIgnores v i).contains
          "slot_element_deprecated" = false) ∧
      (mkCtx syn st (CheckOptions.ofCompile co) c).suppressed (diag .slot_element_deprecated s) =
        false ∧ "slot_element_deprecated" ∉ filtered := by
  classical
  rw [mem_checkAll syn st c jc co filtered rfl, slot_deprecated_iff]
  have h2 := (isCustomElement_attr syn st jc co h).2.1
  have h3 : (mkCtx syn st (CheckOptions.ofCompile co) c).isCustomElement = false ↔
      (CheckOptions.ofCompile co).customElement = false ∧ IsNull syn a := by
    rw [← Bool.not_eq_true, h2, not_or, Bool.not_eq_true, Decidable.not_not]
  rw [h3]
  simp only [true_and]
  constructor
  · rintro ⟨⟨h1, ⟨h2, h3⟩, h4, h5⟩, h6⟩; exact ⟨h2, h3, h1, h4, h5, h6⟩
  · rintro ⟨h2, h3, h1, h4, h5, h6⟩; exact ⟨⟨h1, ⟨h2, h3⟩, h4, h5⟩, h6⟩

/-- **ce.compile.slot-and-render-tag**, for `checkAll`: a component with a `customElement` attribute
    and a render tag has `slot_snippet_conflict` if and only if it refers to `$$slots`, or it has a slot
    element, the attribute is `null` and the option is not true. -/
theorem slot_conflict_checkAll {a : Attribute} (h : Attr c a) (filtered : List String)
    (hspan : ∀ r ∈ classRefOccs syn st c,
      r.ref.span ∉ renderTags (mkCtx syn st (CheckOptions.ofCompile co) c)) :
    (∃ s, (⟨.base .slot_snippet_conflict, s⟩ : XDiagnostic) ∈ checkAll syn st jc co filtered c) ↔
      renderTags (mkCtx syn st (CheckOptions.ofCompile co) c) ≠ [] ∧
      (UsesSlots (mkCtx syn st (CheckOptions.ofCompile co) c) ∨
        (HasSlot (mkCtx syn st (CheckOptions.ofCompile co) c) ∧
          (CheckOptions.ofCompile co).customElement = false ∧ IsNull syn a)) := by
  classical
  have h2 := (isCustomElement_attr syn st jc co h).2.1
  have h3 : (mkCtx syn st (CheckOptions.ofCompile co) c).isCustomElement = false ↔
      (CheckOptions.ofCompile co).customElement = false ∧ IsNull syn a := by
    rw [← Bool.not_eq_true, h2, not_or, Bool.not_eq_true, Decidable.not_not]
  rw [← h3, ← slot_conflict_iff syn st _ c hspan]
  simp only [mem_checkAll syn st c jc co filtered (k := .slot_snippet_conflict) rfl, reduceCtorEq,
    false_and, not_false_eq_true, and_true]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨_, hs, rfl⟩
  · rintro ⟨⟨k, s⟩, hs, rfl⟩; exact ⟨s, hs⟩

end SvelteElements.Pkg19CustomElements02
