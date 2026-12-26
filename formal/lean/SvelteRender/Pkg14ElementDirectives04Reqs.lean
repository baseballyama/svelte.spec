/-
  Annex D.6 (SvelteRender), work package 14-element-directives-04: the requirements on `style:`
  directives on the client, for the elements of `Pkg14ElementDirectives04Tree.lean`.

  Every theorem named after a requirement is about `run`, the function of the subcommand
  `style-directives`: the instance after mounting a template in one scope and updating it in any
  sequence of others. `Host.get` is the value and the priority of a property in the inline style.
  The hypotheses are `StyleLaws` (the null of a removed key is nullish; proved for the oracle of the
  subcommand), and that the CSS names of the directives of every start tag are different: the early
  error `attribute_duplicate` excludes equal names (`distinct_css_names`), and for names that
  differ only in case the result is implementation-defined (sec-style-directive-early-errors). A
  run in which a directive value is not a value of its property does not end normally, so the
  theorems do not speak of it (sec-style-directive-invalid).

  * style.set, style.absent, style.important, style.text-value: `style_set`, `style_absent`,
    `style_important`, `style_text_value`, `style_expression_value`, `style_text_rules`;
  * style.custom-property, style.name.case: `style_custom_property`, `style_name_case`,
    `style_name_lower`;
  * style.precedence, style.update: `style_precedence`, `style_position`, `style_order`,
    `style_update`;
  * style.no-attribute: `style_no_attribute`;
  * style.spread: `style_spread`;
  * style.svelte-element: `style_svelte_element`, `style_svelte_element_run`,
    `style_svelte_element_none`, `style_render`;
  * style.shorthand: `style_shorthand`, `style_shorthand_step`, `style_shorthand_reads`,
    `style_shorthand_store`, `style_shorthand_rules`, `style_shorthand_reference`.
-/
import SvelteRender.Pkg14ElementDirectives04Tree
import SvelteRender.LinkStyle
import SvelteSyntax.Pkg14ElementDirectives02
import SvelteStatic.RuleTheorems
import SvelteStatic.Pkg11Bindings01
import SvelteStatic.Pkg14ElementDirectives02Quoted

namespace SvelteRender.Pkg14ElementDirectives04

open SvelteCore
open SvelteRender.Lower (avalOf lowerAttrs identJs)
open SvelteRender.BindEventsExt.Markup (lastOf)

variable {V : Type}

/-! ## The base -/

/-- The `style` attribute of a start tag; the last one if there are several, which is an early error
    (attr.duplicate). -/
def styleAttribute : List AttrItem → Option Attribute
  | [] => none
  | i :: is => (styleAttribute is).or (match i with
    | .attribute a => if a.name = "style" then some a else none
    | _ => none)

theorem styleAttribute_cons (i : AttrItem) (is : List AttrItem) :
    styleAttribute (i :: is) = (styleAttribute is).or (match i with
      | .attribute a => if a.name = "style" then some a else none
      | _ => none) := rfl

/-- **What `base` is in StyleDeclarations(base, directives)** for a start tag in a scope
    (sec-style-directive-runtime): with a spread attribute, the String of the last `style` value of
    the merged object (style.spread); otherwise that of the `style` attribute, wherever it is in the
    start tag; null without one or for a nullish value. -/
def IsBase (X : SX V) (C : RCtx V) (dyn : Bool) (sc : Scope V) (items : List AttrItem)
    (b : Option String) : Prop :=
  if items.any isSpread then
    ∃ ps, mergedItems X C sc items = .ok ps ∧ styleProp C (lastOf ps "style") = .ok b
  else match styleAttribute items with
    | none => b = none
    | some a => attrBase C dyn sc (avalOf a.value) = .ok b

theorem lastStyle_lowered : ∀ {items : List AttrItem} {as : List RAttr}, lowerAttrs items = .ok as →
    lastStyle as = (styleAttribute items).map (fun a => avalOf a.value)
  | [], as, h => by cases h; rfl
  | i :: is, as, h => by
    obtain ⟨tail, ht, -, -⟩ := lowerAttrs_ok h
    have ih := lastStyle_lowered ht
    unfold styleAttribute
    rw [lowerAttrs, ht] at h
    simp only [bind, Except.bind] at h
    cases i with
    | «attribute» a =>
      dsimp only at h ⊢
      by_cases hc : a.name = "style"
      · rw [ite_eq_right (by simp [hc]), ite_eq_left (by simpa using hc)] at h
        cases h
        rw [ite_eq_left hc, lastStyle, ih]
        cases styleAttribute is <;> rfl
      · rw [ite_eq_right hc, Option.or_none, ← ih]
        split at h
        · cases h; simp [lastStyle]
        · rw [ite_eq_right (by simpa using hc)] at h
          split at h
          · split at h <;> cases h
            · simp [lastStyle]
            · rfl
          · cases h; simp [lastStyle]
    | directive d =>
      dsimp only at h ⊢
      rw [Option.or_none, ← ih]
      cases hk : d.kind <;> simp only [hk] at h <;>
        first
        | (cases h; done)
        | (cases h; first | rfl | simp [lastStyle])
        | (split at h <;> cases h; simp [lastStyle])
    | attach e sp => cases h; simpa using ih
    | spread e sp => cases h

theorem ownItems_eq (items : List AttrItem) (h : items.any isSpread = false) : ownItems items = items := by
  unfold ownItems
  rw [List.filter_eq_self]
  intro i hi
  have := List.any_eq_false.mp h i hi
  simpa using this

theorem startTag_base {X : SX V} {C : RCtx V} {dyn : Bool} {sc : Scope V} {items : List AttrItem}
    {b : Option String} {ds : List Dir} (h : startTag X C dyn sc items = .ok (b, ds)) :
    IsBase X C dyn sc items b := by
  obtain ⟨as, h1, h⟩ := bind_ok h
  unfold IsBase
  split at h
  · rename_i hs
    rw [ite_eq_left hs]
    obtain ⟨ps, h2, h⟩ := bind_ok h
    obtain ⟨ds', -, h⟩ := bind_ok h
    obtain ⟨b', h3, h⟩ := bind_ok h
    cases (checked_ok h).1
    exact ⟨ps, h2, h3⟩
  · rename_i hs
    rw [ite_eq_right hs]
    have hl : lowerAttrs items = .ok as := by
      unfold lowered at h1
      rw [ownItems_eq items (by simpa using hs)] at h1
      cases hl : lowerAttrs items with
      | error m => rw [hl] at h1; cases h1
      | ok as' => rw [hl] at h1; cases h1; rfl
    obtain ⟨u, h2, h⟩ := bind_ok h
    obtain ⟨ds', -, h⟩ := bind_ok h
    cases (checked_ok h).1
    obtain ⟨acc, h2, h⟩ := bind_ok h2
    have hb := fold_base h2
    cases h
    rw [lastStyle_lowered hl] at hb
    cases hca : styleAttribute items with
    | none =>
      rw [hca] at hb
      simp only [Option.map_none] at hb
      rw [hb]; rfl
    | some a =>
      rw [hca] at hb
      obtain ⟨b', h3, h4⟩ := hb
      dsimp only
      rw [h4]; exact h3

theorem mem_styleDirs {items : List AttrItem} {d : Directive} :
    d ∈ styleDirs items ↔ .directive d ∈ items ∧ d.kind = .style := by
  unfold styleDirs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | directive d' =>
      dsimp only at h
      split at h
      · cases h; exact ⟨hi, by assumption⟩
      · cases h
    | _ => cases h
  · rintro ⟨hi, hk⟩
    exact ⟨_, hi, by simp [hk]⟩

theorem mem_cssNames {items : List AttrItem} {d : Directive} (hi : .directive d ∈ items)
    (hk : d.kind = .style) : cssName d.name ∈ cssNames items :=
  List.mem_map.mpr ⟨d, mem_styleDirs.mpr ⟨hi, hk⟩, rfl⟩

/-! ## One directive -/

/-- What a directive contributes (sec-styledeclarations): its value `v` is EvaluateAttributeValue of
    the written value; nothing when `v` is absent (`undefined`, `null` or the empty String), and
    otherwise the String of `v`. -/
theorem dirValue_ok {C : RCtx V} {sc : Scope V} {a : AVal} {r : Option String}
    (h : dirValue C sc a = .ok r) : ∃ v, attrValue C sc a = .ok v ∧
      ((absent C v = true ∧ r = none) ∨
        (absent C v = false ∧ ∃ s, C.text v = .ok s ∧ r = some s)) := by
  obtain ⟨v, h1, h⟩ := bind_ok h
  refine ⟨v, h1, ?_⟩
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · rename_i hn
    obtain ⟨s, h2, h⟩ := bind_ok h
    cases h
    exact .inr ⟨by simpa using hn, s, h2, rfl⟩

/-- The property of a directive in an element with the inline style of its start tag. -/
theorem now_dir {X : SX V} {C : RCtx V} {sc : Scope V} {h : Host V} (hn : Now X C sc h)
    (hok : (cssNames h.items).Nodup) {d : Directive} (hi : .directive d ∈ h.items) (hk : d.kind = .style) :
    ∃ r, dirValue C sc (valueOf d) = .ok r ∧
      h.get (cssName d.name) = if X.css.known (cssName d.name) then r.map (fun v => (v, important d)) else none := by
  obtain ⟨b, ds, hs, hg⟩ := hn
  obtain ⟨h1, h2⟩ := startTag_dirs hs
  obtain ⟨v, h3, h4⟩ := evalDirs_mem h1
    (List.mem_map.mpr ⟨d, mem_styleDirs.mpr ⟨hi, hk⟩, rfl⟩ : (d.name, valueOf d, important d) ∈ written h.items)
  refine ⟨v, h3, ?_⟩
  show h.st.sty.get _ = _
  rw [hg.props, winner_dir (by rw [startTag_names hs]; exact hok) h2 h4]

theorem now_other {X : SX V} {C : RCtx V} {sc : Scope V} {h : Host V} (hn : Now X C sc h) :
    ∃ b, IsBase X C h.dyn sc h.items b ∧ ∀ n, n ∉ cssNames h.items →
      h.get n = winner n none ((baseDecls X.css b).filter X.css.keeps) := by
  obtain ⟨b, ds, hs, hg⟩ := hn
  refine ⟨b, startTag_base hs, fun n hn => ?_⟩
  show h.st.sty.get _ = _
  rw [hg.props, winner_other (by rw [startTag_names hs]; exact hn)]

section
variable {X : SX V} {C : RCtx V} {ts : List TNode} {scs : List (Scope V)} {sc : Scope V}
  {is : List (TInst V)} {h : Host V} {d : Directive}

/-- The start tag of an element of an instance is a start tag of the template. -/
theorem host_tag {is : List (TInst V)} (hh : h ∈ hostsL ts is) (hr : run X C ts (scs ++ [sc]) = .ok is) :
    h.items ∈ tagsL ts := by
  obtain ⟨js, h1, h2⟩ := run_snoc hr
  exact stepL_hosts X C sc (P := fun h => h.items ∈ tagsL ts) (Q := fun _ => True)
    (T := fun p => p ∈ tagsL ts) (fun _ _ => trivial) (fun _ _ _ _ hT _ _ => hT) ts js is h2
    (fun _ h => h) (fun _ _ => trivial) h hh

/-- The property of a directive after mounting a template and any sequence of updates: the String of
    the value in the last scope with the priority of the directive, whatever the base, the other
    directives and the earlier values were; a name that is no property sets nothing. -/
theorem style_directive (HL : StyleLaws X C) (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup)
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is)
    (hi : .directive d ∈ h.items) (hk : d.kind = .style) :
    ∃ r, dirValue C sc (valueOf d) = .ok r ∧
      h.get (cssName d.name) = if X.css.known (cssName d.name) then r.map (fun v => (v, important d)) else none :=
  now_dir (step_good HL hok hr h hh) (hok _ (host_tag hh hr)) hi hk

/-! ## style.set, style.absent, style.important -/

/-- **style.set**: after mounting a template and any sequence of updates, a directive whose value `v`
    in the last scope is not absent has set the property of its CSS name to the String of `v`. -/
theorem style_set (HL : StyleLaws X C) (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup)
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is)
    (hi : .directive d ∈ h.items) (hk : d.kind = .style) (hp : X.css.known (cssName d.name) = true) {v : V}
    (hv : attrValue C sc (valueOf d) = .ok v) (hn : absent C v = false) :
    ∃ s, C.text v = .ok s ∧ h.get (cssName d.name) = some (s, important d) := by
  obtain ⟨r, h1, h2⟩ := style_directive HL hok hr hh hi hk
  obtain ⟨w, h3, h4⟩ := dirValue_ok h1
  rw [hv] at h3; cases h3
  rcases h4 with ⟨h4, -⟩ | ⟨-, s, h5, rfl⟩
  · rw [hn] at h4; cases h4
  · exact ⟨s, h5, by rw [h2, ite_eq_left hp]; rfl⟩

/-- **style.absent**: after mounting and any updates, the property of a directive is not set exactly
    when the value in the last scope is absent (`undefined`, `null` or the empty String), whatever
    the base and the earlier values were: it is not set on mount, and it is removed when the value
    becomes absent. Every other value sets it, falsy ones too. -/
theorem style_absent (HL : StyleLaws X C) (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup)
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is)
    (hi : .directive d ∈ h.items) (hk : d.kind = .style) :
    ∃ v, attrValue C sc (valueOf d) = .ok v ∧
      ((C.nullish v = true ∨ C.string? v = some "") → h.get (cssName d.name) = none) ∧
      (X.css.known (cssName d.name) = true → h.get (cssName d.name) = none →
        C.nullish v = true ∨ C.string? v = some "") := by
  obtain ⟨r, h1, h2⟩ := style_directive HL hok hr hh hi hk
  obtain ⟨v, h3, h4⟩ := dirValue_ok h1
  have hab : absent C v = true ↔ C.nullish v = true ∨ C.string? v = some "" := by
    unfold absent; simp
  refine ⟨v, h3, fun ha => ?_, fun hp hg => ?_⟩
  · have ha := hab.mpr ha
    rcases h4 with ⟨-, rfl⟩ | ⟨h5, -⟩
    · rw [h2]; split <;> rfl
    · rw [ha] at h5; cases h5
  · rw [h2, ite_eq_left hp] at hg
    rcases h4 with ⟨h4, -⟩ | ⟨-, s, -, rfl⟩
    · exact hab.mp h4
    · cases hg

/-- **style.important**: the declaration that a directive sets has the priority `important` exactly
    when the directive has the modifier; for the modifiers that the early errors accept (none, or
    only `important`, style.modifier.invalid), exactly when the list of modifiers is `important`. -/
theorem style_important (HL : StyleLaws X C) (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup)
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is)
    (hi : .directive d ∈ h.items) (hk : d.kind = .style)
    (hm : ¬ SvelteStatic.Pkg14ElementDirectives01.BadStyleModifiers d.modifiers) {s : String} {p : Bool}
    (hg : h.get (cssName d.name) = some (s, p)) : p = true ↔ d.modifiers = ["important"] := by
  obtain ⟨r, -, h2⟩ := style_directive HL hok hr hh hi hk
  rw [h2] at hg
  split at hg
  · cases r with
    | none => cases hg
    | some r =>
      cases hg
      unfold important
      rcases Decidable.not_not.mp (fun hc => hm ((SvelteStatic.Pkg14ElementDirectives01.badStyleModifiers_iff _).mpr hc)) with h | h <;>
        rw [h] <;> decide
  · cases hg

/-! ## style.text-value -/

/-- A String value is not nullish, is a String, and is converted to itself (ECMA-262 7.1.17); the value
    `v` is the String `s` when `C.string? v` is `s`. -/
structure StringLaw (C : RCtx V) : Prop where
  string : ∀ s, C.string? (C.ofString s) = some s
  value : ∀ v s, C.string? v = some s → C.text v = .ok s
  nullish : ∀ s, C.nullish (C.ofString s) = false
  text : ∀ s, C.text (C.ofString s) = .ok s

/-- The chunks of a value as the parts of a text run (sec-evaluateattributevalue step 4). -/
def partsOf (cs : List Chunk) : List TPart :=
  cs.map fun c => match c with
    | .text _ data _ => .text data
    | .expression e _ => .expr e

/-- **style.text-value**: a directive whose value is a text sets its property to the decoded text; one
    whose value is a sequence of chunks sets it to the concatenation of the texts and of the
    Strings of the expressions; an empty quoted value (and a sequence that gives the empty String)
    is absent. In every case the String is that of EvaluateAttributeValue of the value. -/
theorem style_text_value (HS : StringLaw C) (HL : StyleLaws X C) (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup)
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is)
    (hi : .directive d ∈ h.items) (hk : d.kind = .style) (hp : X.css.known (cssName d.name) = true)
    {q : Quote} {cs : List Chunk} (hv : d.value = some (.chunks q cs)) (hc : ∀ e sp, cs ≠ [.expression e sp]) :
    ∃ s, textRun C sc (partsOf cs) = .ok s ∧
      h.get (cssName d.name) = (if s = "" then none else some (s, important d)) := by
  obtain ⟨r, h1, h2⟩ := style_directive HL hok hr hh hi hk
  obtain ⟨v, h3, h4⟩ := dirValue_ok h1
  have key : ∃ s, textRun C sc (partsOf cs) = .ok s ∧ v = C.ofString s := by
    unfold valueOf at h3
    rw [hv] at h3
    match cs, hc with
    | [], _ => cases h3; exact ⟨"", rfl, rfl⟩
    | [.text a data sp], _ =>
      cases h3
      refine ⟨data, ?_, rfl⟩
      show Except.ok (data ++ "") = _
      rw [String.append_empty]
    | [.expression e sp], hc => exact absurd rfl (hc e sp)
    | c1 :: c2 :: cs, _ =>
      have h3 : attrValue C sc (.concat (partsOf (c1 :: c2 :: cs))) = .ok v := by
        cases c1 <;> exact h3
      obtain ⟨s, h5, h6⟩ := bind_ok h3
      cases h6
      exact ⟨s, h5, rfl⟩
  obtain ⟨s, h5, rfl⟩ := key
  refine ⟨s, h5, ?_⟩
  have hab : absent C (C.ofString s) = decide (s = "") := by
    unfold absent
    rw [HS.nullish, HS.string]
    by_cases h0 : s = "" <;> simp [h0]
  rw [hab] at h4
  rw [h2, ite_eq_left hp]
  rcases h4 with ⟨h4, rfl⟩ | ⟨h4, s', h6, rfl⟩
  · rw [ite_eq_left (by simpa using h4)]; rfl
  · rw [HS.text] at h6; cases h6
    rw [ite_eq_right (by simpa using h4)]; rfl

/-- **style.text-value, one expression**: a directive whose value is one expression, quoted or not, has
    the value of the expression itself: `style:color="{null}"` is absent, not the text `null`. -/
theorem style_expression_value (HL : StyleLaws X C) (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup)
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is)
    (hi : .directive d ∈ h.items) (hk : d.kind = .style) (hp : X.css.known (cssName d.name) = true)
    {e : Js} (hv : (∃ b sp, d.value = some (.expression e b sp)) ∨
      ∃ q sp, d.value = some (.chunks q [.expression e sp])) :
    ∃ v, C.eval sc e = .ok v ∧
      ((absent C v = true ∧ h.get (cssName d.name) = none) ∨
        (absent C v = false ∧ ∃ s, C.text v = .ok s ∧ h.get (cssName d.name) = some (s, important d))) := by
  obtain ⟨r, h1, h2⟩ := style_directive HL hok hr hh hi hk
  obtain ⟨v, h3, h4⟩ := dirValue_ok h1
  have he : valueOf d = .expr e := by
    unfold valueOf
    rcases hv with ⟨b, sp, hv⟩ | ⟨q, sp, hv⟩ <;> rw [hv] <;> rfl
  rw [he] at h3
  rw [ite_eq_left hp] at h2
  exact ⟨v, h3, h4.imp (fun ⟨h5, h6⟩ => ⟨h5, by rw [h2, h6]; rfl⟩)
    fun ⟨h5, s, h6, h7⟩ => ⟨h5, s, h6, by rw [h2, h7]; rfl⟩⟩

/-! ## style.custom-property, style.name.case -/

/-- **style.custom-property**: a directive whose name starts with `--` sets the custom property with
    that exact name, and no other directive of the element does, such as one whose name differs in
    case. (`NoWs` holds for every name that the grammar gives, `name_noWs`.) -/
theorem style_custom_property (HL : StyleLaws X C) (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup)
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is)
    (hi : .directive d ∈ h.items) (hk : d.kind = .style) (hw : NoWs d.name.toList)
    (hc : d.name.startsWith "--" = true) (hp : X.css.known d.name = true) :
    (∃ r, dirValue C sc (valueOf d) = .ok r ∧ h.get d.name = r.map (fun v => (v, important d))) ∧
    ∀ d', .directive d' ∈ h.items → d'.kind = .style → NoWs d'.name.toList → cssName d'.name = d.name →
      d'.name = d.name := by
  constructor
  · obtain ⟨r, h1, h2⟩ := style_directive HL hok hr hh hi hk
    rw [cssName_custom hw hc, ite_eq_left hp] at h2
    exact ⟨r, h1, h2⟩
  · intro d' _ _ hw' he
    cases hc' : d'.name.startsWith "--" with
    | true => rw [← he, cssName_custom hw' hc']
    | false =>
      have := cssName_ordinary hw' hc'
      rw [he, hc] at this; cases this

/-- **style.name.case, the property**: a directive whose name does not start with `--` sets the
    property whose name is the name in ASCII lower case. -/
theorem style_name_lower (HL : StyleLaws X C) (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup)
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is)
    (hi : .directive d ∈ h.items) (hk : d.kind = .style) (hw : NoWs d.name.toList)
    (hc : d.name.startsWith "--" = false) (hp : X.css.known d.name.toLower = true) :
    ∃ r, dirValue C sc (valueOf d) = .ok r ∧ h.get d.name.toLower = r.map (fun v => (v, important d)) := by
  obtain ⟨r, h1, h2⟩ := style_directive HL hok hr hh hi hk
  rw [cssName_eq hw, hc] at h2
  simp only [Bool.false_eq_true, ite_false] at h2
  rw [ite_eq_left hp] at h2
  exact ⟨r, h1, h2⟩

/-! ## style.precedence, style.update -/

/-- **style.precedence**: the property of every directive has the declaration of the directive, or none
    when its value is absent, whatever declarations of it, important or not, the base has; and every
    property that no directive names has the value and the priority that the declarations of the
    base give it. -/
theorem style_precedence (HL : StyleLaws X C) (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup)
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is) :
    (∀ d, .directive d ∈ h.items → d.kind = .style → ∃ r, dirValue C sc (valueOf d) = .ok r ∧
      h.get (cssName d.name) =
        if X.css.known (cssName d.name) then r.map (fun v => (v, important d)) else none) ∧
    ∃ b, IsBase X C h.dyn sc h.items b ∧ ∀ n, n ∉ cssNames h.items →
      h.get n = winner n none ((baseDecls X.css b).filter X.css.keeps) :=
  ⟨fun _ hi hk => style_directive HL hok hr hh hi hk, now_other (step_good HL hok hr h hh)⟩

/-- **style.update**: from the instance after any earlier steps, a step in a new scope gives every
    element the inline style of StyleDeclarations for the values in the new scope, although only the
    properties of the directives whose value changed are written when the base is the same: every
    property has the declaration that wins in the List for the new base and the new directive values;
    that of a directive is set to its new value, or removed when it is absent. -/
theorem style_update (HL : StyleLaws X C) (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup) {sc' : Scope V}
    {is' : List (TInst V)} (hr : run X C ts (scs ++ [sc]) = .ok is) (hu : stepL X C sc' ts is = .ok is')
    (hh : h ∈ hostsL ts is') :
    (∃ b ds, IsBase X C h.dyn sc' h.items b ∧ evalDirs C sc' (written h.items) = .ok ds ∧
      ∀ n, h.get n = winner n none ((declarations X.css b ds).filter X.css.keeps)) ∧
    ∀ d, .directive d ∈ h.items → d.kind = .style → ∃ r, dirValue C sc' (valueOf d) = .ok r ∧
      h.get (cssName d.name) =
        if X.css.known (cssName d.name) then r.map (fun v => (v, important d)) else none := by
  have hr' : run X C ts ((scs ++ [sc]) ++ [sc']) = .ok is' := by
    unfold run at hr ⊢
    rw [List.foldlM_append, hr]
    simp only [bind, Except.bind, List.foldlM_cons, hu, List.foldlM_nil]
    rfl
  obtain ⟨b, ds, hs, hg⟩ := step_good HL hok hr' h hh
  exact ⟨⟨b, ds, startTag_base hs, (startTag_dirs hs).1, hg.props⟩,
    fun d hi hk => style_directive HL hok hr' hh hi hk⟩

end

/-- **style.precedence, "whatever their relative order in the start tag"**: moving the `style`
    attribute of a start tag to another place changes neither the base nor the directives of
    StyleDeclarations (and so, by `style_precedence`, not the inline style). -/
theorem style_position {a : Attribute} (ha : a.name = "style") {l r l' r' : List AttrItem}
    (hm : l ++ r = l' ++ r') (hn : styleAttribute (l ++ r) = none) :
    styleAttribute (l ++ .attribute a :: r) = some a ∧ styleAttribute (l' ++ .attribute a :: r') = some a ∧
      written (l ++ .attribute a :: r) = written (l' ++ .attribute a :: r') := by
  have key : ∀ l r : List AttrItem, styleAttribute (l ++ r) = none →
      styleAttribute (l ++ .attribute a :: r) = some a := by
    intro l r h
    induction l with
    | nil =>
      show (styleAttribute r).or _ = _
      rw [show styleAttribute r = none from h]
      simp [ha]
    | cons i l ih =>
      rw [List.cons_append, styleAttribute_cons] at h ⊢
      obtain ⟨h1, h2⟩ := Option.or_eq_none_iff.mp h
      rw [ih h1]; rfl
  refine ⟨key l r hn, key l' r' (hm ▸ hn), ?_⟩
  have hc : ∀ l r : List AttrItem, written (l ++ .attribute a :: r) = written (l ++ r) := by
    intro l r; simp [written, styleDirs, List.filterMap_append]
  rw [hc, hc, hm]

/-- **style.precedence, the inline styles for every order**: take two elements, of any two templates
    after any steps that end in the same scope, whose start tags have no spread attribute and differ
    only in where the `style` attribute is among the other items. Every property has the same value
    and priority in both. -/
theorem style_order {X : SX V} {C : RCtx V} (HL : StyleLaws X C) {ts ts' : List TNode}
    (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup) (hok' : ∀ p ∈ tagsL ts', (cssNames p).Nodup)
    {scs scs' : List (Scope V)} {sc : Scope V} {is is' : List (TInst V)}
    (hr : run X C ts (scs ++ [sc]) = .ok is) (hr' : run X C ts' (scs' ++ [sc]) = .ok is')
    {h h' : Host V} (hh : h ∈ hostsL ts is) (hh' : h' ∈ hostsL ts' is') (hd : h.dyn = h'.dyn)
    {a : Attribute} (ha : a.name = "style") {l r l' r' : List AttrItem} (hm : l ++ r = l' ++ r')
    (hn : styleAttribute (l ++ r) = none) (hs : (l ++ r).any isSpread = false)
    (hi : h.items = l ++ .attribute a :: r) (hi' : h'.items = l' ++ .attribute a :: r') (n : String) :
    h.get n = h'.get n := by
  obtain ⟨b, ds, h1, hg⟩ := step_good HL hok hr h hh
  obtain ⟨b', ds', h1', hg'⟩ := step_good HL hok' hr' h' hh'
  obtain ⟨p1, p2, p3⟩ := style_position ha hm hn
  have hsp : ∀ l r : List AttrItem, (l ++ r).any isSpread = false →
      (l ++ .attribute a :: r).any isSpread = false := by
    intro l r h; simpa [isSpread] using h
  have e1 := (startTag_dirs h1).1
  have e1' := (startTag_dirs h1').1
  rw [hi, p3, ← hi', e1'] at e1
  cases e1
  have e2 := startTag_base h1
  have e2' := startTag_base h1'
  unfold IsBase at e2 e2'
  rw [hi, ite_eq_right (by simp only [hsp l r hs]; decide), p1] at e2
  rw [hi', ite_eq_right (by simp only [hsp l' r' (hm ▸ hs)]; decide), p2] at e2'
  dsimp only at e2 e2'
  rw [hd, e2'] at e2
  cases e2
  show h.st.sty.get n = h'.st.sty.get n
  rw [hg.props, hg'.props]

/-! ## style.no-attribute -/

/-- **style.no-attribute**: after mounting, an element with `style:` directives has no `style`
    attribute exactly when StyleDeclarations(base, directives) is empty, whether the base is null,
    empty, or has only declarations that the directives discard. -/
theorem style_no_attribute {X : SX V} {C : RCtx V} (HL : StyleLaws X C) {ts : List TNode}
    {sc : Scope V} {is : List (TInst V)} {h : Host V}
    (hr : run X C ts [sc] = .ok is) (hh : h ∈ hostsL ts is) (hd : styleDirs h.items ≠ []) :
    ∃ b ds, IsBase X C h.dyn sc h.items b ∧ evalDirs C sc (written h.items) = .ok ds ∧
      (h.st.sty.attr = none ↔ declarations X.css b ds = []) := by
  obtain ⟨js, h1, h2⟩ := run_snoc (scs := []) hr
  cases h1
  refine stepL_hosts X C sc
    (P := fun h => styleDirs h.items ≠ [] → ∃ b ds, IsBase X C h.dyn sc h.items b ∧
      evalDirs C sc (written h.items) = .ok ds ∧ (h.st.sty.attr = none ↔ declarations X.css b ds = []))
    (Q := fun h => h.st = fresh) (T := fun _ => True) (fun _ _ => rfl) ?_ ts [] is h2
    (fun _ _ => trivial) (by rw [hostsL_nil]; intro _ h; cases h) h hh hd
  rintro dyn items st st' - hst he hd
  obtain ⟨b, ds, hs, hc⟩ := elStep_ok HL he
  refine ⟨b, ds, startTag_base hs, (startTag_dirs hs).1, ?_⟩
  show st'.sty.attr = none ↔ _
  dsimp only at hst
  rw [hc, hst]
  refine mount_attribute X.css b fun h0 => hd ?_
  have := startTag_names hs
  rw [h0] at this
  exact List.map_eq_nil_iff.mp this.symm

/-! ## style.spread -/

/-- **style.spread**: on an element with a spread attribute, on mount and after every update (each
    recomputes the merged object), the base is the String of the last `style` in the source order of
    the attributes and spread properties, or null when it is nullish or there is none, also when an
    earlier merged object had a `style` that is gone; and the directives are applied on top of it. -/
theorem style_spread {X : SX V} {C : RCtx V} (HL : StyleLaws X C) {ts : List TNode}
    (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup) {scs : List (Scope V)} {sc : Scope V} {is : List (TInst V)}
    {h : Host V} (hr : run X C ts (scs ++ [sc]) = .ok is) (hh : h ∈ hostsL ts is)
    (hs : h.items.any isSpread = true) :
    ∃ ps b ds, mergedItems X C sc h.items = .ok ps ∧
      (match lastOf ps "style" with
        | some v => if C.nullish v then b = none else ∃ s, C.text v = .ok s ∧ b = some s
        | none => b = none) ∧
      evalDirs C sc (written h.items) = .ok ds ∧
      ∀ n, h.get n = winner n none ((declarations X.css b ds).filter X.css.keeps) := by
  obtain ⟨b, ds, hst, hg⟩ := step_good HL hok hr h hh
  have hb := startTag_base hst
  unfold IsBase at hb
  rw [ite_eq_left hs] at hb
  obtain ⟨ps, h1, h2⟩ := hb
  refine ⟨ps, b, ds, h1, ?_, (startTag_dirs hst).1, hg.props⟩
  cases hl : lastOf ps "style" with
  | none => rw [hl] at h2; cases h2; rfl
  | some v =>
    rw [hl] at h2
    have h2 : styleBaseV C v = .ok b := h2
    unfold styleBaseV at h2
    dsimp only
    split at h2
    · rename_i hn; rw [ite_eq_left hn]; cases h2; rfl
    · rename_i hn
      rw [ite_eq_right hn]
      obtain ⟨s, h3, h2⟩ := bind_ok h2
      cases h2
      exact ⟨s, h3, rfl⟩

/-! ## style.svelte-element -/

/-- **style.svelte-element**: whenever the tag expression of a `<svelte:element>` is a truthy String,
    a step renders an element with that tag (kept, or created when the tag changed or there was
    none), and the directives apply to it: every directive sets its property, or leaves it unset when
    its value is absent, and the other properties are those of the base. -/
theorem style_svelte_element {X : SX V} {C : RCtx V} (HL : StyleLaws X C) {ns : Ns} {te : Js}
    {items : List AttrItem} {kids : List TNode} (hT : (cssNames items).Nodup)
    {sc : Scope V} {x : Option (TInst V)} {x' : TInst V}
    (hx : ∀ y ∈ x, ∀ h ∈ hostsN (.dyn ns te items kids) y, Was X h.items h.st)
    (hs : stepN X C sc (.dyn ns te items kids) x = .ok x') {v : V} {t : String}
    (hv : C.eval sc te = .ok v) (ht : C.truthy v = true) (hst : C.string? v = some t) :
    ∃ st ks, x' = .dyn t st ks ∧
      (∀ d, .directive d ∈ items → d.kind = .style → ∃ r, dirValue C sc (valueOf d) = .ok r ∧
        st.sty.get (cssName d.name) =
          if X.css.known (cssName d.name) then r.map (fun v => (v, important d)) else none) ∧
      ∃ b, IsBase X C true sc items b ∧ ∀ n, n ∉ cssNames items →
        st.sty.get n = winner n none ((baseDecls X.css b).filter X.css.keeps) := by
  rw [stepN, hv] at hs
  simp only [bind, Except.bind, ht, ite_true, hst] at hs
  obtain ⟨st, h1, hs⟩ := bind_ok hs
  obtain ⟨ks, h2, hs⟩ := bind_ok hs
  cases hs
  have hN : Now X C sc ⟨true, items, st⟩ := elStep_now HL hT
    (kept_dyn (Q := fun h => Was X h.items h.st) (fun _ _ => .inl rfl) hx).1 h1
  exact ⟨st, ks, rfl, fun d hi hk => now_dir hN hT hi hk, now_other hN⟩

/-- **style.svelte-element, after any steps**: the instance of a `<svelte:element>` that is mounted and then
    updated any number of times, with tags that change, go away and come back, is the element with
    the tag of the last scope, and its directives and its base are applied to it. -/
theorem style_svelte_element_run {X : SX V} {C : RCtx V} (HL : StyleLaws X C) {ns : Ns} {te : Js}
    {items : List AttrItem} {kids : List TNode} (hT : ∀ p ∈ tagsL [.dyn ns te items kids], (cssNames p).Nodup)
    {scs : List (Scope V)} {sc : Scope V} {is : List (TInst V)}
    (hr : run X C [.dyn ns te items kids] (scs ++ [sc]) = .ok is) {v : V} {t : String}
    (hv : C.eval sc te = .ok v) (ht : C.truthy v = true) (hst : C.string? v = some t) :
    ∃ st ks, is = [.dyn t st ks] ∧
      (∀ d, .directive d ∈ items → d.kind = .style → ∃ r, dirValue C sc (valueOf d) = .ok r ∧
        st.sty.get (cssName d.name) =
          if X.css.known (cssName d.name) then r.map (fun v => (v, important d)) else none) ∧
      ∃ b, IsBase X C true sc items b ∧ ∀ n, n ∉ cssNames items →
        st.sty.get n = winner n none ((baseDecls X.css b).filter X.css.keeps) := by
  obtain ⟨js, h1, h2⟩ := run_snoc hr
  have hw := run_was HL hT scs [] js (by rw [hostsL_nil]; intro _ h; cases h) h1
  rw [stepL] at h2
  obtain ⟨x', h3, h2⟩ := bind_ok h2
  obtain ⟨rest, h4, h2⟩ := bind_ok h2
  rw [stepL] at h4
  cases h4; cases h2
  obtain ⟨st, ks, rfl, h5, h6⟩ := style_svelte_element HL (hT items (by simp [tagsL, tagsN])) (x := js.head?) (by
    cases js with
    | nil => intro y hy; cases hy
    | cons j js => intro y hy z hz; cases hy; exact hw z (by simp [hostsL, hz])) h3 hv ht hst
  exact ⟨st, ks, rfl, h5, h6⟩

/-- A falsy tag renders no element, so there is none for the directives (svelte-element.falsy). -/
theorem style_svelte_element_none {X : SX V} {C : RCtx V} {ns : Ns} {te : Js}
    {items : List AttrItem} {kids : List TNode} {sc : Scope V} {x : Option (TInst V)} {v : V}
    (hv : C.eval sc te = .ok v) (ht : C.truthy v = false) :
    stepN X C sc (.dyn ns te items kids) x = .ok .none := by
  rw [stepN, hv]
  simp only [bind, Except.bind, ht, Bool.false_eq_true, ite_false]
  rfl

/-- **The style that `render` gives an element with directives is the same**, for a regular element
    (style.set) and for the element of a `<svelte:element>` (style.svelte-element): for an element
    without a spread attribute whose base the CSS tokenizer reads as `parseDecls` does
    (`Link.Agrees`), every property has in the inline style that a run of the element here leaves,
    from any earlier state, the declaration that wins among those of the element data that
    `render`, `mount` and `update` compute (`attrsOf`). `render` treats an object that is converted to
    the empty String as absent (`renderValue`), so no directive has such a value (`hno`). -/
theorem style_render {X : SX V} {C : RCtx V} (HL : StyleLaws X C) (HS : StringLaw C) {dyn : Bool} {sc : Scope V}
    {items : List AttrItem} (hT : (cssNames items).Nodup) (hns : items.any isSpread = false)
    (hd : styleDirs items ≠ [])
    (hno : ∀ d, .directive d ∈ items → d.kind = .style → dirValue C sc (valueOf d) ≠ .ok (some ""))
    {st st' : ElSt V} (hw : Was X items st)
    (he : elStep X C dyn sc items st = .ok st') {as : List RAttr} (hl : lowerAttrs items = .ok as)
    {e : EData V} (ha : attrsOf C dyn sc as = .ok e)
    (hag : ∀ s, IsBase X C dyn sc items (some s) → Link.Agrees X.css.tok s) (n : String) :
    st'.sty.get n = winner n none ((e.style.getD []).filter X.css.keeps) := by
  obtain ⟨b, ds, hs, hg⟩ := elStep_now HL hT hw he
  have hb := startTag_base hs
  obtain ⟨acc, h1, h⟩ := bind_ok ha
  cases h
  have hin : styleIn C dyn sc as = .ok (acc.styleBase.join, acc.styleDirs.map (fun d => (cssName d.1, d.2))) := by
    unfold styleIn; rw [h1]; rfl
  have hdirs : ds = acc.styleDirs.map (fun d => (cssName d.1, d.2)) := by
    have h3 := styleIn_dirs hin
    rw [lowerAttrs_dirs hl] at h3
    have h4 := evalWith_eq (g := renderValue C sc) (startTag_dirs hs).1 (by
      intro n a i hm r hv
      obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
      cases he
      obtain ⟨hd1, hd2⟩ := mem_styleDirs.mp hd
      refine renderValue_eq (fun v => HS.value v "") hv fun h0 => ?_
      exact hno d hd1 hd2 (h0 ▸ hv))
    rw [h3] at h4; cases h4; rfl
  have hu : (b, ds) = (acc.styleBase.join, acc.styleDirs.map (fun d => (cssName d.1, d.2))) := by
    rw [← hdirs]
    unfold startTag lowered at hs
    rw [ownItems_eq items hns, hl] at hs
    simp only [bind, Except.bind, hns, Bool.false_eq_true, ite_false, hin] at hs
    obtain ⟨ds', -, hs⟩ := bind_ok hs
    cases (checked_ok hs).1
    rfl
  cases hu
  have hne : acc.styleDirs ≠ [] := by
    intro h0
    have := startTag_names hs
    rw [h0] at this
    exact hd (List.map_eq_nil_iff.mp this.symm)
  have hbase : Link.baseOf acc.styleBase = acc.styleBase.join := by
    rcases acc.styleBase with _ | _ | s <;> rfl
  have h2 := Link.styleState_styleDecls X.css.tok acc.styleBase acc.styleDirs hne
    (fun s h => hag s (by rw [h] at hb; exact hb))
  rw [declarations_styleDecls, hbase] at h2
  show st'.sty.get n = _
  rw [hg.props n]
  dsimp only
  rw [h2]
  split
  · rename_i h0
    rw [List.isEmpty_iff] at h0
    rw [h0]; rfl
  · rfl

/-! ## Start tags with the same values -/

/-- An expression has the same value whatever its position in the source: evaluation reads the text of
    an expression (ECMA-262), not where it is. -/
def TextLaw (C : RCtx V) : Prop :=
  ∀ (sc : Scope V) (e e' : Js), e.kind = e'.kind → e.text = e'.text → C.eval sc e = C.eval sc e'

/-- Two start tags that differ only in how their `style:` directives are written: at each place the
    same item, or two `style:` directives with the same CSS name and priority whose values are the
    same in every scope. -/
inductive SameTag (C : RCtx V) : List AttrItem → List AttrItem → Prop
  | nil : SameTag C [] []
  | same (i : AttrItem) {is is' : List AttrItem} : SameTag C is is' → SameTag C (i :: is) (i :: is')
  | dir {d d' : Directive} {is is' : List AttrItem} : d.kind = .style → d'.kind = .style →
      cssName d.name = cssName d'.name → important d = important d' →
      (∀ sc, attrValue C sc (valueOf d) = attrValue C sc (valueOf d')) →
      SameTag C is is' → SameTag C (.directive d :: is) (.directive d' :: is')

/-- The same for lowered start tags. -/
inductive SameLow (C : RCtx V) : List RAttr → List RAttr → Prop
  | nil : SameLow C [] []
  | same (a : RAttr) {as as' : List RAttr} : SameLow C as as' → SameLow C (a :: as) (a :: as')
  | dir {n n' : String} {v v' : AVal} (i : Bool) {as as' : List RAttr} : cssName n = cssName n' →
      (∀ sc, attrValue C sc v = attrValue C sc v') →
      SameLow C as as' → SameLow C (.styleDir n v i :: as) (.styleDir n' v' i :: as')

theorem SameLow.append {C : RCtx V} (pre : List RAttr) {as as' : List RAttr} (h : SameLow C as as') :
    SameLow C (pre ++ as) (pre ++ as') := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact .same a ih

/-- What an item adds to the lowered start tag does not depend on the items after it. -/
theorem lowerAttrs_one (i : AttrItem) {is : List AttrItem} {tail : List RAttr} (h : lowerAttrs is = .ok tail) :
    lowerAttrs (i :: is) = (lowerAttrs [i]).map (· ++ tail) := by
  have h0 : lowerAttrs [] = .ok [] := rfl
  rw [lowerAttrs, h]
  conv => rhs; rw [lowerAttrs, h0]
  simp only [bind, Except.bind]
  cases i with
  | «attribute» a =>
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · split <;> rfl
        · rfl
  | directive d =>
    dsimp only
    cases d.kind <;> dsimp only <;> first | rfl | (split <;> rfl)
  | attach e sp => rfl
  | spread e sp => rfl

theorem lowerAttrs_cons (i : AttrItem) :
    (∃ m, ∀ is tail, lowerAttrs is = .ok tail → lowerAttrs (i :: is) = .error m) ∨
    (∃ pre : List RAttr, ∀ is tail, lowerAttrs is = .ok tail → lowerAttrs (i :: is) = .ok (pre ++ tail)) := by
  cases h : lowerAttrs [i] with
  | error m => exact .inl ⟨m, fun is tail ht => by rw [lowerAttrs_one i ht, h]; rfl⟩
  | ok pre => exact .inr ⟨pre, fun is tail ht => by rw [lowerAttrs_one i ht, h]; rfl⟩

theorem lowerAttrs_error (i : AttrItem) {is : List AttrItem} {m : String} (h : lowerAttrs is = .error m) :
    lowerAttrs (i :: is) = .error m := by rw [lowerAttrs, h]; rfl

theorem lowerAttrs_dir {d : Directive} (hk : d.kind = .style) {is : List AttrItem} {tail : List RAttr}
    (h : lowerAttrs is = .ok tail) :
    lowerAttrs (.directive d :: is) = .ok (.styleDir d.name (valueOf d) (important d) :: tail) := by
  rw [lowerAttrs, h]
  simp only [bind, Except.bind, hk]
  rfl

theorem lowerAttrs_same {C : RCtx V} {is is' : List AttrItem} (h : SameTag C is is') :
    (∃ m, lowerAttrs (ownItems is) = .error m ∧ lowerAttrs (ownItems is') = .error m) ∨
    ∃ as as', lowerAttrs (ownItems is) = .ok as ∧ lowerAttrs (ownItems is') = .ok as' ∧ SameLow C as as' := by
  induction h with
  | nil => exact .inr ⟨[], [], rfl, rfl, .nil⟩
  | same i _ ih =>
    by_cases hs : isSpread i = true
    · unfold ownItems at *
      rw [List.filter_cons_of_neg (by simp [hs]), List.filter_cons_of_neg (by simp [hs])]
      exact ih
    · unfold ownItems at *
      rw [List.filter_cons_of_pos (by simpa using hs), List.filter_cons_of_pos (by simpa using hs)]
      rcases ih with ⟨m, h1, h2⟩ | ⟨as, as', h1, h2, h3⟩
      · exact .inl ⟨m, lowerAttrs_error i h1, lowerAttrs_error i h2⟩
      · rcases lowerAttrs_cons i with ⟨m, hm⟩ | ⟨pre, hp⟩
        · exact .inl ⟨m, hm _ _ h1, hm _ _ h2⟩
        · exact .inr ⟨_, _, hp _ _ h1, hp _ _ h2, h3.append pre⟩
  | dir hk hk' hn hi he _ ih =>
    unfold ownItems at *
    rw [List.filter_cons_of_pos (by rfl), List.filter_cons_of_pos (by rfl)]
    rcases ih with ⟨m, h1, h2⟩ | ⟨as, as', h1, h2, h3⟩
    · exact .inl ⟨m, lowerAttrs_error _ h1, lowerAttrs_error _ h2⟩
    · refine .inr ⟨_, _, lowerAttrs_dir hk h1, lowerAttrs_dir hk' h2, ?_⟩
      rw [← hi]
      exact .dir _ hn he h3

theorem dirValue_congr {C : RCtx V} {sc : Scope V} {a a' : AVal} (h : attrValue C sc a = attrValue C sc a') :
    dirValue C sc a = dirValue C sc a' := by unfold dirValue; rw [h]

theorem renderValue_congr {C : RCtx V} {sc : Scope V} {a a' : AVal} (h : attrValue C sc a = attrValue C sc a') :
    renderValue C sc a = renderValue C sc a' := by unfold renderValue; rw [h]

theorem SameLow.evalDirs {C : RCtx V} {as as' : List RAttr} (h : SameLow C as as') (sc : Scope V) :
    evalDirs C sc (dirsOf as) = evalDirs C sc (dirsOf as') := by
  induction h with
  | nil => rfl
  | same a _ ih =>
    unfold dirsOf at *
    rw [List.filterMap_cons, List.filterMap_cons]
    cases a <;> simp only [ih]
    simp only [evalWith, ih]
  | dir i hn he _ ih =>
    show Pkg14ElementDirectives04.evalDirs C sc ((_, _, i) :: dirsOf _) =
      Pkg14ElementDirectives04.evalDirs C sc ((_, _, i) :: dirsOf _)
    simp only [evalWith, ih, dirValue_congr (he sc), hn]

/-- The names of the triples of an accumulator, as CSS names. -/
def canon (ds : List (String × Option String × Bool)) : List Dir := ds.map (fun d => (cssName d.1, d.2))

/-- Two results that are the same failure, or accumulators that differ only in the case of the names
    of their directives. -/
def Rel : R V (AttrAcc V) → R V (AttrAcc V) → Prop
  | .error e, .error e' => e = e'
  | .ok r, .ok r' => ∃ ds, r' = { r with styleDirs := ds } ∧ canon ds = canon r.styleDirs
  | _, _ => False

theorem attrStep_dir (C : RCtx V) (dyn : Bool) (sc : Scope V) (acc : AttrAcc V) (n : String) (a : AVal) (i : Bool) :
    attrStep C dyn sc acc (.styleDir n a i) =
      (renderValue C sc a).map (fun v => { acc with styleDirs := acc.styleDirs ++ [(n, v, i)] }) := by
  unfold attrStep renderValue
  dsimp only
  cases attrValue C sc a with
  | error e => rfl
  | ok v =>
    simp only [bind, Except.bind]
    split
    · rfl
    · cases C.text v <;> rfl

theorem rel_step {C : RCtx V} {dyn : Bool} {sc : Scope V} {acc : AttrAcc V}
    {ds : List (String × Option String × Bool)} (h : canon ds = canon acc.styleDirs) {n n' : String}
    {v v' : AVal} (i : Bool) (hn : cssName n = cssName n') (hv : attrValue C sc v = attrValue C sc v') :
    Rel (attrStep C dyn sc acc (.styleDir n v i)) (attrStep C dyn sc { acc with styleDirs := ds } (.styleDir n' v' i)) := by
  rw [attrStep_dir, attrStep_dir, renderValue_congr hv]
  cases renderValue C sc v' with
  | error e => rfl
  | ok w =>
    refine ⟨_, rfl, ?_⟩
    unfold canon at h ⊢
    simp only [List.map_append, h, List.map_cons, List.map_nil, hn]

theorem rel_bind {α : Type} (x : R V α) {f g : α → R V (AttrAcc V)} (h : ∀ a, Rel (f a) (g a)) :
    Rel (x >>= f) (x >>= g) := by
  cases x with
  | error e => rfl
  | ok a => exact h a

theorem rel_same {C : RCtx V} {dyn : Bool} {sc : Scope V} {acc : AttrAcc V}
    {ds : List (String × Option String × Bool)} (h : canon ds = canon acc.styleDirs) (a : RAttr) :
    Rel (attrStep C dyn sc acc a) (attrStep C dyn sc { acc with styleDirs := ds } a) := by
  cases a with
  | styleDir n v i => exact rel_step h i rfl rfl
  | attr n v =>
    unfold attrStep
    cases dyn <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact rel_bind _ fun s => by cases s <;> exact ⟨ds, rfl, h⟩
    · exact rel_bind _ fun w => rel_bind _ fun s => by cases s <;> exact ⟨ds, rfl, h⟩
  | classAttr v c =>
    unfold attrStep
    cases dyn <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact rel_bind _ fun s => by cases v <;> exact rel_bind _ fun w => ⟨ds, rfl, h⟩
    · exact rel_bind _ fun w => rel_bind _ fun s => rel_bind _ fun w => ⟨ds, rfl, h⟩
  | styleAttr v =>
    unfold attrStep
    cases dyn <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact rel_bind _ fun s => ⟨ds, rfl, h⟩
    · exact rel_bind _ fun w => rel_bind _ fun s => ⟨ds, rfl, h⟩
  | classDir n e =>
    unfold attrStep
    exact rel_bind _ fun s => ⟨ds, rfl, h⟩
  | event t e =>
    unfold attrStep
    refine rel_bind _ fun s => ?_
    dsimp only
    split <;> exact ⟨ds, rfl, h⟩

theorem SameLow.styleIn {C : RCtx V} {as as' : List RAttr} (h : SameLow C as as') (dyn : Bool) (sc : Scope V) :
    styleIn C dyn sc as = styleIn C dyn sc as' := by
  have step : ∀ {x y : R V (AttrAcc V)} {as as' : List RAttr}, Rel x y →
      (∀ acc ds, canon ds = canon acc.styleDirs → Rel (as.foldlM (attrStep C dyn sc) acc)
        (as'.foldlM (attrStep C dyn sc) { acc with styleDirs := ds })) →
      Rel (x >>= fun acc => as.foldlM (attrStep C dyn sc) acc) (y >>= fun acc => as'.foldlM (attrStep C dyn sc) acc) := by
    intro x y as as' hr hs
    cases x with
    | error e => cases y with
      | error e' => cases hr; rfl
      | ok r' => cases hr
    | ok r => cases y with
      | error e' => cases hr
      | ok r' => obtain ⟨ds, rfl, hd⟩ := hr; exact hs r ds hd
  have : ∀ acc ds, canon ds = canon acc.styleDirs → Rel (as.foldlM (attrStep C dyn sc) acc)
      (as'.foldlM (attrStep C dyn sc) { acc with styleDirs := ds }) := by
    induction h with
    | nil => intro acc ds hd; exact ⟨ds, rfl, hd⟩
    | same a _ ih =>
      intro acc ds hd
      rw [List.foldlM_cons, List.foldlM_cons]
      exact step (rel_same hd a) ih
    | dir i hn he _ ih =>
      intro acc ds hd
      rw [List.foldlM_cons, List.foldlM_cons]
      exact step (rel_step hd i hn (he sc)) ih
  have h0 := this {} [] rfl
  unfold Pkg14ElementDirectives04.styleIn
  have e0 : ({ ({} : AttrAcc V) with styleDirs := [] } : AttrAcc V) = {} := rfl
  rw [e0] at h0
  revert h0
  generalize as.foldlM (attrStep C dyn sc) {} = x
  generalize as'.foldlM (attrStep C dyn sc) {} = y
  intro h0
  cases x with
  | error e => cases y with
    | error e' => cases h0; rfl
    | ok r' => cases h0
  | ok r => cases y with
    | error e' => cases h0
    | ok r' =>
      obtain ⟨ds, rfl, hd⟩ := h0
      show Except.ok (r.styleBase.join, canon r.styleDirs) = Except.ok (r.styleBase.join, canon ds)
      rw [hd]

theorem SameTag.spread {C : RCtx V} {is is' : List AttrItem} (h : SameTag C is is') :
    is.any isSpread = is'.any isSpread := by
  induction h with
  | nil => rfl
  | same i _ ih => simp [ih]
  | dir _ _ _ _ _ _ ih => simp [ih, isSpread]

theorem SameTag.merged {C : RCtx V} {is is' : List AttrItem} (h : SameTag C is is') (X : SX V) (sc : Scope V) :
    mergedItems X C sc is = mergedItems X C sc is' := by
  induction h with
  | nil => rfl
  | same i _ ih => cases i <;> simp only [mergedItems, ih]
  | dir _ _ _ _ _ _ ih => simp only [mergedItems, ih]

/-- **Two such start tags have the same effect** on an element in every state, in every scope. -/
theorem elStep_same {C : RCtx V} {is is' : List AttrItem} (h : SameTag C is is') (X : SX V) (dyn : Bool)
    (sc : Scope V) (st : ElSt V) :
    elStep X C dyn sc is st = elStep X C dyn sc is' st := by
  unfold elStep lowered
  rcases lowerAttrs_same h with ⟨m, h1, h2⟩ | ⟨as, as', h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only [bind, Except.bind]
    rw [h.spread, h.merged X sc, h3.evalDirs sc, h3.styleIn dyn sc]

mutual
/-- The template with the items of every start tag rewritten. -/
def mapT (f : AttrItem → AttrItem) : TNode → TNode
  | .el ns tag items kids => .el ns tag (items.map f) (mapTs f kids)
  | .dyn ns te items kids => .dyn ns te (items.map f) (mapTs f kids)
/-- The fragment with the items of every start tag rewritten. -/
def mapTs (f : AttrItem → AttrItem) : List TNode → List TNode
  | [] => []
  | t :: ts => mapT f t :: mapTs f ts
end

section
variable (X : SX V) (C : RCtx V) {f : AttrItem → AttrItem}

mutual
theorem stepN_map (hf : ∀ items, SameTag C (items.map f) items) (sc : Scope V) :
    ∀ (t : TNode) (x : Option (TInst V)), stepN X C sc (mapT f t) x = stepN X C sc t x
  | .el ns tag items kids, x => by
    rw [mapT, stepN, stepN, elStep_same (hf items)]
    simp only [stepL_map hf sc kids]
  | .dyn ns te items kids, x => by
    rw [mapT, stepN, stepN]
    simp only [elStep_same (hf items), stepL_map hf sc kids]
theorem stepL_map (hf : ∀ items, SameTag C (items.map f) items) (sc : Scope V) :
    ∀ (ts : List TNode) (xs : List (TInst V)), stepL X C sc (mapTs f ts) xs = stepL X C sc ts xs
  | [], xs => by rw [mapTs]
  | t :: ts, xs => by
    rw [mapTs, stepL, stepL, stepN_map hf sc t]
    simp only [stepL_map hf sc ts]
end

theorem run_map (hf : ∀ items, SameTag C (items.map f) items) (ts : List TNode) (scs : List (Scope V)) :
    run X C (mapTs f ts) scs = run X C ts scs := by
  unfold run
  congr 1; funext is sc
  exact stepL_map X C hf sc ts is

end

/-! ## style.name.case -/

/-- The `style:` directives that have a written value with their names changed to `g d`. (The name of a
    directive without a value is also the reference to its value, so changing it changes the value.) -/
def rename (g : Directive → String) : AttrItem → AttrItem
  | .directive d => if d.kind = .style ∧ d.value.isSome = true then .directive { d with name := g d } else .directive d
  | i => i

/-- `g` changes the ASCII case of names that do not start with `--`, and no other names. -/
def CaseOnly (g : Directive → String) : Prop :=
  ∀ d, g d = d.name ∨ (g d).toLower = d.name.toLower ∧ (g d).startsWith "--" = false ∧
    d.name.startsWith "--" = false ∧ NoWs (g d).toList ∧ NoWs d.name.toList

theorem rename_same (C : RCtx V) {g : Directive → String} (hg : CaseOnly g) :
    ∀ items : List AttrItem, SameTag C (items.map (rename g)) items
  | [] => .nil
  | i :: is => by
    have ih := rename_same C hg is
    rw [List.map_cons]
    cases i with
    | directive d =>
      by_cases h : d.kind = .style ∧ d.value.isSome = true
      · rw [show rename g (.directive d) = _ from ite_eq_left h]
        refine .dir h.1 h.1 ?_ rfl (fun sc => ?_) ih
        · rcases hg d with h1 | ⟨h1, h2, h3, h4, h5⟩
          · show cssName (g d) = _
            rw [h1]
          · exact cssName_case h4 h5 h2 h3 h1
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h.2
          simp only [valueOf, hv]
      · rw [show rename g (.directive d) = .directive d from ite_eq_right h]
        exact .same _ ih
    | _ => exact .same _ ih

/-- **style.name.case**: in every template, changing the ASCII case of the names of `style:` directives
    that do not start with `--` changes nothing: mounting and any sequence of updates give the same
    instance, with the same inline styles (`style_name_lower` says which property is set). -/
theorem style_name_case (X : SX V) (C : RCtx V) {g : Directive → String} (hg : CaseOnly g) (ts : List TNode)
    (scs : List (Scope V)) : run X C (mapTs (rename g) ts) scs = run X C ts scs :=
  run_map X C (rename_same C hg) ts scs

/-! ## style.shorthand -/

/-- A shorthand `style:` directive written with its value, `style:name={name}`: the expression is the
    text of the property name, at any position `at_` in the source. The other items are kept. -/
def longhand (at_ : Directive → Span) : AttrItem → AttrItem
  | .directive d =>
    if d.kind = .style ∧ d.value = none then
      .directive { d with value := some (.expression ⟨.expression, at_ d, d.name⟩ false (at_ d)) }
    else .directive d
  | i => i

theorem longhand_same {C : RCtx V} (ht : TextLaw C) (at_ : Directive → Span) :
    ∀ items : List AttrItem, SameTag C (items.map (longhand at_)) items
  | [] => .nil
  | i :: is => by
    have ih := longhand_same ht at_ is
    rw [List.map_cons]
    cases i with
    | directive d =>
      by_cases h : d.kind = .style ∧ d.value = none
      · rw [show longhand at_ (.directive d) = _ from ite_eq_left h]
        refine .dir h.1 h.1 rfl rfl (fun sc => ?_) ih
        simp only [valueOf, h.2, avalOf]
        exact ht sc _ _ rfl rfl
      · rw [show longhand at_ (.directive d) = .directive d from ite_eq_right h]
        exact .same _ ih
    | _ => exact .same _ ih

/-- **style.shorthand**: in every template, writing every shorthand directive `style:name` as
    `style:name={name}` changes nothing: mounting and any sequence of updates give the same
    instance, for every name (also `$color`), with or without the modifier and spread attributes. -/
theorem style_shorthand (X : SX V) {C : RCtx V} (ht : TextLaw C) (at_ : Directive → Span)
    (ts : List TNode) (scs : List (Scope V)) :
    run X C (mapTs (longhand at_) ts) scs = run X C ts scs :=
  run_map X C (longhand_same ht at_) ts scs

/-- **style.shorthand, for every renderer**: `attrStep` is the function with which `render` and the server
    renderer (`srvStep` of SvelteSSR) apply a `style:` directive; for every oracle, element and
    accumulator, `style:name` and `style:name={name}` have the same result, an exception included. -/
theorem style_shorthand_step {C : RCtx V} (ht : TextLaw C) (dyn : Bool) (sc : Scope V) (acc : AttrAcc V)
    {d : Directive} (hv : d.value = none) (b : Bool) (at_ sp : Span) :
    attrStep C dyn sc acc (.styleDir d.name (valueOf d) (important d)) =
      attrStep C dyn sc acc (.styleDir d.name
        (valueOf { d with value := some (.expression ⟨.expression, at_, d.name⟩ b sp) }) (important d)) := by
  rw [attrStep_dir, attrStep_dir]
  refine congrArg _ (renderValue_congr ?_)
  simp only [valueOf, hv, avalOf]
  exact ht sc _ _ rfl rfl

/-- An expression that is one identifier has the value of the innermost binding with that name
    (ECMA-262 13.1.3, sec-resolvebinding); `Ident` are the texts that are identifiers. -/
def IdentLaw (C : RCtx V) (Ident : String → Prop) : Prop :=
  ∀ (sc : Scope V) (sp : Span) (n x : String) (v : V), Ident n →
    sc.find? (fun b => b.1 == n) = some (x, .val v) → C.eval sc ⟨.expression, sp, n⟩ = .ok v

/-- **style.shorthand, the value**: a shorthand directive sets its property to the String of the value
    of the variable of its name in the last scope. -/
theorem style_shorthand_reads {X : SX V} {C : RCtx V} (HL : StyleLaws X C) {Ident : String → Prop}
    (hi : IdentLaw C Ident) {ts : List TNode} (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup) {scs : List (Scope V)}
    {sc : Scope V} {is : List (TInst V)} {h : Host V} (hr : run X C ts (scs ++ [sc]) = .ok is)
    (hh : h ∈ hostsL ts is) {d : Directive} (hd : .directive d ∈ h.items) (hk : d.kind = .style)
    (hv : d.value = none) (hn : Ident d.name) {x : String} {v : V}
    (hs : sc.find? (fun b => b.1 == d.name) = some (x, .val v)) :
    ∃ r, ((absent C v = true ∧ r = none) ∨
        (absent C v = false ∧ ∃ s, C.text v = .ok s ∧ r = some s)) ∧
      h.get (cssName d.name) =
        if X.css.known (cssName d.name) then r.map (fun v => (v, important d)) else none := by
  obtain ⟨r, h1, h2⟩ := style_directive HL hok hr hh hd hk
  obtain ⟨w, h3, h4⟩ := dirValue_ok h1
  have h3 : C.eval sc (identJs d.name d.nameSpan) = .ok w := by
    unfold valueOf at h3; rw [hv] at h3; exact h3
  rw [show identJs d.name d.nameSpan = ⟨.expression, d.nameSpan, d.name⟩ from rfl, hi sc _ _ x v hn hs] at h3
  cases h3
  exact ⟨r, h4, h2⟩

/-- The scope of a template with store subscriptions (sec-store-subscriptions): `$name` is bound to the
    current value of the store that the variable `name` holds. -/
def withStores (stores : List (String × V)) (sc : Scope V) : Scope V :=
  stores.map (fun p => ("$" ++ p.1, .val p.2)) ++ sc

theorem find_store {stores : List (String × V)} {sc : Scope V} {store : String} {v : V}
    (hs : stores.lookup store = some v) :
    (withStores stores sc).find? (fun b => b.1 == "$" ++ store) = some ("$" ++ store, .val v) := by
  unfold withStores
  rw [List.find?_append]
  have : (stores.map (fun p => ("$" ++ p.1, Bind.val p.2))).find? (fun b => b.1 == "$" ++ store) =
      some ("$" ++ store, .val v) := by
    induction stores with
    | nil => cases hs
    | cons p ps ih =>
      obtain ⟨m, w⟩ := p
      rw [List.lookup_cons] at hs
      rw [List.map_cons, List.find?_cons]
      by_cases hm : store = m
      · subst hm
        simp only [beq_self_eq_true] at hs ⊢
        cases hs; rfl
      · have h1 : (store == m) = false := by simpa using hm
        have h2 : (("$" ++ m : String) == "$" ++ store) = false := by
          rw [beq_eq_false_iff_ne]
          intro he
          apply hm
          have := congrArg String.toList he
          rw [String.toList_append, String.toList_append] at this
          exact (String.toList_inj.mp (List.append_cancel_left this)).symm
        rw [h1] at hs
        dsimp only
        rw [h2]
        exact ih hs
  rw [this]
  rfl

/-- **style.shorthand, a store subscription**: `style:$color` has the value of the store `color`: it is
    converted to a String when it is not absent (the run does not end normally if the conversion
    throws), and since `$color` is not the name of a property, no property is set, as with
    `style:$color={$color}` (`style_shorthand`). -/
theorem style_shorthand_store {X : SX V} {C : RCtx V} (HL : StyleLaws X C) {Ident : String → Prop}
    (hi : IdentLaw C Ident) {ts : List TNode} (hok : ∀ p ∈ tagsL ts, (cssNames p).Nodup) {scs : List (Scope V)}
    {sc : Scope V} {stores : List (String × V)} {is : List (TInst V)} {h : Host V}
    (hr : run X C ts (scs ++ [withStores stores sc]) = .ok is) (hh : h ∈ hostsL ts is) {d : Directive}
    (hd : .directive d ∈ h.items) (hk : d.kind = .style) (hv : d.value = none) {store : String}
    (hname : d.name = "$" ++ store) (hn : Ident d.name) {v : V} (hs : stores.lookup store = some v)
    (hp : X.css.known (cssName d.name) = false) :
    (absent C v = false → ∃ s, C.text v = .ok s) ∧ h.get (cssName d.name) = none := by
  obtain ⟨r, h1, h2⟩ := style_shorthand_reads HL hi hok hr hh hd hk hv hn (x := "$" ++ store) (v := v)
    (by rw [hname]; exact find_store hs)
  refine ⟨fun h0 => ?_, by rw [h2, hp]; rfl⟩
  rcases h1 with ⟨h1, -⟩ | ⟨-, s, h1, -⟩
  · rw [h0] at h1; cases h1
  · exact ⟨s, h1⟩

section static
open SvelteStatic SvelteStatic.Pkg14ElementDirectives02
open SvelteStatic.Pkg91AnnexBLegacy01 (withItems)
open SvelteStatic.Pkg14ElementDirectives01 (SingleExpression)
open SvelteStatic.Pkg11Bindings01 (itemRefs)

/-- **style.text-value, the early errors**: in every component, mode, nesting and start tag, a `style:`
    directive with any value (a text, chunks, an empty quoted value) adds no
    `directive_invalid_value` to the diagnostics of the rules of its element. -/
theorem style_text_rules {d : Directive} (hk : d.kind = .style) (x : Ctx) (f : FragVisit) (ign : List String)
    (el : Element) (l r : List AttrItem) (hh : Hosts f.ancestors el) (D : Diagnostic)
    (hD : D.code = .directive_invalid_value)
    (hm : D ∈ x.elementDiags f ign (withItems el (l ++ .directive d :: r))) :
    D ∈ x.elementDiags f ign (withItems el (l ++ r)) := by
  rw [adds x f ign el l r (.directive (d := d) (.inr (.inr hk))) hh] at hm
  refine hm.resolve_right fun h => ?_
  cases h with
  | name _ => cases hD
  | value h _ _ => rw [hk] at h; rcases h with h | h <;> cases h
  | component _ => cases hD
  | modifier _ _ => cases hD

/-- **style.shorthand, the early errors and warnings of the element**: in every component, mode,
    nesting and start tag, `style:name` and `style:name={name}` give the same diagnostics of the
    rules of the element, and the same key for duplicate names. -/
theorem style_shorthand_rules {d : Directive} (hk : d.kind = .style) (hv : d.value = none) (e : Js)
    (sp : Span) (x : Ctx) (f : FragVisit) (ign : List String) (el : Element) (l r : List AttrItem)
    (hh : Hosts f.ancestors el) (D : Diagnostic) :
    (D ∈ x.elementDiags f ign (withItems el (l ++ .directive d :: r)) ↔
      D ∈ x.elementDiags f ign (withItems el
        (l ++ .directive (withValue d (.expression e false sp)) :: r))) ∧
    Ctx.attrKey (.directive d) = Ctx.attrKey (.directive (withValue d (.expression e false sp))) := by
  refine ⟨?_, rfl⟩
  rw [adds x f ign el l r (.directive (d := d) (.inr (.inr hk))) hh,
    adds x f ign el l r (.directive (d := withValue d (.expression e false sp)) (.inr (.inr hk))) hh]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | name h => exact .name (d := withValue d (.expression e false sp)) h
    | value _ h1 _ => rw [hv] at h1; cases h1
    | component h => exact .component (d := withValue d (.expression e false sp)) h
    | modifier h h1 => exact .modifier (d := withValue d (.expression e false sp)) h h1
  · cases h with
    | name h => exact .name (d := d) h
    | value _ h1 h2 => cases h1; exact absurd ⟨e, sp, rfl⟩ h2
    | component h => exact .component (d := d) h
    | modifier h h1 => exact .modifier (d := d) h h1

/-- **style.shorthand, the reference**: `style:name` contains one reference to `name`, and
    `style:name={name}` the same one, at the same position and in the same scope, so that both resolve
    to the same binding, or, for a name that starts with `$`, to the same store subscription; when the
    syntax oracle reads the name as an identifier reference. -/
theorem style_shorthand_reference (syn : JsSyntax) (v : FragVisit) (el : Element) (d : Directive)
    (he : .element el ∈ v.nodes) (hd : .directive d ∈ el.attributes) (hk : d.kind = .style)
    (hv : d.value = none)
    (hr : syn.references (identJs d.name d.nameSpan) = [⟨d.name, d.nameSpan, .read, 0, false⟩]) :
    ∃ r ∈ nameRefs v, ∃ r', itemRefs syn v.env v.ancestors
        (.directive (withValue d (.expression (identJs d.name d.nameSpan) false d.nameSpan))) = [r'] ∧
      r.ref = r'.ref ∧ r.name = d.name ∧ r.occ.env = r'.occ.env ∧
      r.binding = resolve v.env d.name ∧ r'.binding = resolve v.env d.name := by
  refine ⟨⟨⟨d.name, d.nameSpan, .read, 0, false⟩,
    ⟨identJs d.name d.nameSpan, v.env, .template, .expression, v.ancestors⟩⟩, ?_,
    ⟨⟨d.name, d.nameSpan, .read, 0, false⟩,
      ⟨identJs d.name d.nameSpan, v.env, .template, .directive .style d.name, v.ancestors⟩⟩,
    ?_, rfl, rfl, rfl, rfl, rfl⟩
  · unfold nameRefs
    refine List.mem_flatMap.2 ⟨_, he, List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hd, ?_⟩)⟩
    simp only [hk, hv]
    exact List.mem_singleton.2 rfl
  · simp only [itemRefs, attrFrags, withValue, hk, Option.elim_some, valueExprs, AttrValue.chunkList,
      List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil]
    show List.flatMap _ (if false = true then _ else _) = _
    simp only [Bool.false_eq_true, ite_false, List.flatMap_cons, List.flatMap_nil, hr,
      List.map_cons, List.map_nil, List.append_nil]

/-! ## Where the hypotheses come from -/

/-- **attr.duplicate for `style:` directives**: when `check` reports no `attribute_duplicate`, and no
    two of its `style:` directives have names that differ only in case (or, for custom properties,
    are different, which is no restriction), the CSS names of the directives of an element are
    different, the hypothesis of the theorems, provided that at most one of them is named `this`, the
    name that attr.duplicate exempts. With names that differ only in case the result is
    implementation-defined (sec-style-directive-early-errors). -/
theorem distinct_css_names (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (hc : ∀ sp, diag .attribute_duplicate sp ∉ check syn st o c) {v : FragVisit} (hv : v ∈ fragVisits st c)
    {e : Element} (he : Node.element e ∈ v.nodes)
    (hthis : ((styleDirs e.attributes).map (·.name)).count "this" ≤ 1)
    (hcase : ∀ d ∈ styleDirs e.attributes, ∀ d' ∈ styleDirs e.attributes, cssName d.name = cssName d'.name →
      d.name = d'.name) : (cssNames e.attributes).Nodup := by
  have hraw : ((styleDirs e.attributes).map (·.name)).Nodup := by
    rw [List.Nodup, List.pairwise_iff_forall_sublist]
    intro a b hs hab
    subst hab
    have hne : (a != "this") = true := by
      rcases Classical.em (a = "this") with rfl | h
      · have h2 := hs.count_le "this"
        simp only [List.count_cons, List.count_nil, beq_self_eq_true, ite_true] at h2
        omega
      · simpa using h
    replace hs : List.Sublist [a, a] (((styleDirs e.attributes).map (·.name)).filter (· != "this")) := by
      have h2 := hs.filter (· != "this")
      simpa only [List.filter_cons, hne, ite_true, List.filter_nil] using h2
    have h1 : ((styleDirs e.attributes).map (·.name)).filter (· != "this") =
        ((e.attributes.filterMap Ctx.attrKey).filter (fun k => k.1 == 2)).map (·.2.1) := by
      generalize e.attributes = items
      induction items with
      | nil => rfl
      | cons i is ih =>
        have h0 : ∀ (k : Nat × String × Span) ks, k.1 ≠ 2 → (k :: ks).filter (fun k => k.1 == 2) =
            ks.filter (fun k => k.1 == 2) := fun k ks h => List.filter_cons_of_neg (by simpa using h)
        unfold styleDirs at ih ⊢
        rw [List.filterMap_cons, List.filterMap_cons]
        cases i with
        | «attribute» a =>
          by_cases hn : (a.name == "this") = true
          · simp only [Ctx.attrKey, hn, ite_true]; exact ih
          · simp only [Ctx.attrKey, hn, ite_false, Bool.false_eq_true]
            rw [h0 _ _ (by simp)]; exact ih
        | directive d =>
          cases hk : d.kind <;>
            simp only [Ctx.attrKey, hk, reduceCtorEq, ite_false, ite_true] <;>
            first
            | exact ih
            | (rw [h0 _ _ (by simp)]; exact ih)
            | (by_cases hn : (d.name == "this") = true
               · simp only [hn, ite_true]; rw [List.map_cons, List.filter_cons_of_neg (by simpa using hn)]; exact ih
               · simp only [hn, ite_false, Bool.false_eq_true]
                 rw [List.map_cons, List.filter_cons_of_pos (by simpa using hn), List.filter_cons_of_pos (by rfl),
                   List.map_cons, ih])
            | (by_cases hn : (d.name == "this") = true
               · simp only [hn, ite_true]; exact ih
               · simp only [hn, ite_false, Bool.false_eq_true]
                 rw [h0 _ _ (by simp)]; exact ih)
        | _ => exact ih
    rw [h1] at hs
    obtain ⟨ks, hks, he'⟩ := List.sublist_map_iff.mp hs
    match ks, he' with
    | [], he' => simp at he'
    | [_], he' => simp at he'
    | _ :: _ :: _ :: _, he' => simp at he'
    | [k1, k2], he' =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he'
      obtain ⟨l1, r1, hl, h2, h3⟩ : ∃ l1 r1, e.attributes.filterMap Ctx.attrKey = l1 ++ k2 :: r1 ∧ k1 ∈ l1 ∧
          k1.1 = k2.1 := by
        have hs2 : List.Sublist [k1, k2] (e.attributes.filterMap Ctx.attrKey) :=
          hks.trans List.filter_sublist
        have hk1 := (List.mem_filter.mp (hks.subset List.mem_cons_self)).2
        have hk2 := (List.mem_filter.mp (hks.subset (List.mem_cons_of_mem _ List.mem_cons_self))).2
        simp only [beq_iff_eq] at hk1 hk2
        obtain ⟨p, q, hpq, hp, hq⟩ := List.append_sublist_iff.mp (show List.Sublist ([k1] ++ [k2]) _ from hs2)
        obtain ⟨s, t, hst⟩ := List.append_of_mem (hq.subset List.mem_cons_self)
        refine ⟨p ++ s, t, by rw [hpq, hst, List.append_assoc], List.mem_append_left _ (hp.subset List.mem_cons_self), hk1.trans hk2.symm⟩
      obtain ⟨n1, m1, s1⟩ := k1
      obtain ⟨n2, m2, s2⟩ := k2
      dsimp only at he' h3
      obtain ⟨ha, hb⟩ := he'
      subst h3 ha hb
      exact hc s2 (check_attribute_duplicate syn st o c v hv e he hl h2)
  unfold cssNames
  rw [show (styleDirs e.attributes).map (fun d => cssName d.name) = ((styleDirs e.attributes).map (·.name)).map cssName
    from by rw [List.map_map]; rfl]
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ hraw
  intro a b ha hb hab he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
  obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hb
  exact hab (hcase d hd d' hd' he)

end static

section syntax_
open SvelteSyntax Generated Build
open SvelteSyntax.Pkg91AnnexBLegacy01 (Run)
open SvelteSyntax.Pkg14ElementDirectives02 (Dir PartChar dir_accepted directiveOf)

theorem partChar_valid {c : Nat} (h : PartChar c) :
    isAsciiWs (if h : c.isValidChar then Char.ofNatAux c h else '\uFFFD') = false := by
  have hw : ¬ _ := h.1.1
  split
  · rename_i hv
    cases hs : isAsciiWs (Char.ofNatAux c hv) with
    | false => rfl
    | true =>
      exfalso
      apply hw
      have hn : (Char.ofNatAux c hv).toNat = c := by simp [Char.ofNatAux, Char.toNat]
      simp only [isAsciiWs, Bool.or_eq_true, beq_iff_eq] at hs
      have : c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13 ∨ c = 12 := by
        rcases hs with (((h | h) | h) | h) | h <;> rw [h] at hn <;> simp at hn <;> omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> constructor!
  · decide

/-- **The name of a `style:` directive** (sec-style-directive-syntax, style.custom-property): for every
    source text, wherever `StyleDirective` matches, the item of the start tag is a `style:` directive
    whose name is the text of the source from the end of `style:` to the first code point that is not
    one of `StyleDirectiveNamePart`, with its case; it has no white space (`NoWs`). -/
theorem name_noWs (B : Build.Ctx) (X : Ext) (hX : ExtSound External.mayBeEmpty B.S X) {i j : Nat}
    {Γ Γ' : SvelteSyntax.Env} (hm : Match grammar B.S X (.ref NT.StyleDirective) i Γ (some (j, Γ'))) :
    ∃ n t, MatchT grammar B.S X (.ref NT.StartTagItem) i Γ (some (j, Γ, [t])) ∧
      ∃ (h : Ok t) (d : Directive), attrItem B t h = some (.directive d) ∧ d.kind = .style ∧
        Run PartChar B.S (i + 6) n ∧ d.name = cpsToString (B.S.extract (i + 6) n).toList ∧ NoWs d.name.toList := by
  obtain ⟨n, m, ms, vs, hhead, -, t, ht, hok, hv, hi⟩ := dir_accepted .style B X hX hm
  have hrun : Run PartChar B.S (i + 6) n := hhead.name
  refine ⟨n, t, ht, hok, _, hi, rfl, hrun, rfl, ?_⟩
  intro c hc
  have hc : c ∈ (cpsToString (B.S.extract (i + 6) n).toList).toList := hc
  unfold cpsToString at hc
  rw [String.toList_ofList, List.mem_map] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  refine partChar_valid ?_
  obtain ⟨q, hq, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hk)
  rw [Array.size_extract] at hq
  obtain ⟨c, h1, h2⟩ := hrun.2.1 (i + 6 + q) (by omega) (by omega)
  rw [Array.getElem_extract]
  rw [Array.getElem?_eq_some_iff] at h1
  obtain ⟨_, h1⟩ := h1
  rw [h1]; exact h2

end syntax_

end SvelteRender.Pkg14ElementDirectives04
