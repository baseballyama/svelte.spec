/-
  Annex D.3 (SvelteStatic), work package 00-front-13: the warnings about start tags, attributes,
  directives, blocks, script elements and `<svelte:options>`, as occurrences
  (conformance.compiler.warnings). For each code: the sites, the test that the executable runs, the
  condition of the clause, and the equation between them.
-/
import SvelteStatic.Pkg00Front13
import SvelteStatic.Pkg12Events06
import SvelteStatic.Pkg09ControlFlow04Rest
import SvelteStatic.Pkg02Markup05Reqs
import SvelteStatic.Pkg02Markup06Warnings

namespace SvelteStatic.Pkg00Front13

open SvelteCore SvelteStatic.Unified SvelteStatic.XCtx
open SvelteStatic.Pkg02Markup05 (stOf)
open SvelteStatic.Pkg02Markup07
open SvelteStatic.Pkg15Components02 (ComponentLike IsThis isThis_iff isComponentLike_iff form_beq RegularLike
  isRegularLike_iff)
open SvelteStatic.Pkg16SpecialElements02 (Regular ThisAttribute)
open SvelteStatic.Pkg02Markup06 (ancOf Violates)

variable (u : UInput) (c : Component)

/-! ## The sites -/

/-- An element of the template: the fragment `v` that has it, its index `i` there, and the element `e`. -/
structure ElemSite where
  v : FragVisit
  i : Nat
  e : Element

/-- Every element of the template, once (sec-elements). -/
def elems (st : JsStatic) (c : Component) : List ElemSite :=
  (fragVisits st c).flatMap fun v => v.nodes.zipIdx.filterMap fun
    | (.element e, i) => some ⟨v, i, e⟩
    | _ => none

/-- The elements of `elems` are the elements that the fragments of the template have, at their indices. -/
theorem mem_elems {st : JsStatic} {c : Component} {s : ElemSite} :
    s ∈ elems st c ↔ Seen st c s.v s.i s.e := by
  unfold elems Seen
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨⟨n, i⟩, hn, h⟩ := List.mem_filterMap.mp h
    cases n <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact ⟨hv, mem_zipIdx_iff.mp hn⟩
  · rintro ⟨hv, h⟩
    exact ⟨s.v, hv, List.mem_filterMap.mpr ⟨(.element s.e, s.i), mem_zipIdx_iff.mpr h, rfl⟩⟩

/-- Every plain attribute of every element of the template, once (sec-attributes-syntax). -/
def attrs (st : JsStatic) (c : Component) : List (ElemSite × Attribute) :=
  (elems st c).flatMap fun s => (plainAttrs s.e).map (Prod.mk s)

theorem mem_attrs {st : JsStatic} {c : Component} {p : ElemSite × Attribute} :
    p ∈ attrs st c ↔ Seen st c p.1.v p.1.i p.1.e ∧ .attribute p.2 ∈ p.1.e.attributes := by
  unfold attrs
  obtain ⟨s, a⟩ := p
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_elems, mem_plainAttrs]
  constructor
  · rintro ⟨_, h, _, ha, rfl, rfl⟩; exact ⟨h, ha⟩
  · rintro ⟨h, ha⟩; exact ⟨s, h, a, ha, rfl, rfl⟩

/-- Every directive of every element of the template, once (sec-element-directives). -/
def dirs (st : JsStatic) (c : Component) : List (ElemSite × Directive) :=
  (elems st c).flatMap fun s =>
    (s.e.attributes.filterMap fun | .directive d => some d | _ => none).map (Prod.mk s)

theorem mem_dirs {st : JsStatic} {c : Component} {p : ElemSite × Directive} :
    p ∈ dirs st c ↔ Seen st c p.1.v p.1.i p.1.e ∧ .directive p.2 ∈ p.1.e.attributes := by
  unfold dirs
  obtain ⟨s, d⟩ := p
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_elems, List.mem_filterMap]
  constructor
  · rintro ⟨_, h, d', ⟨x, hx, hd⟩, rfl, rfl⟩
    cases x <;> simp only [reduceCtorEq, Option.some.injEq] at hd
    subst hd; exact ⟨h, hx⟩
  · rintro ⟨h, ha⟩; exact ⟨s, h, d, ⟨_, ha, rfl⟩, rfl, rfl⟩

/-! ## The tests -/

/-- Neither a legacy slot element nor a title element (sec-classifyelement). -/
def plainB (s : ElemSite) : Bool := !(Ctx.isSlotElement s.v.ancestors s.e || Ctx.isTitleElement s.v.ancestors s.e)

/-- A regular element or `svelte:element` (`Host`). -/
def hostB (s : ElemSite) : Bool := Ctx.isRegularLike s.e && plainB s

/-- A regular element (sec-classifyelement). -/
def regularB (s : ElemSite) : Bool := s.e.form == .regular && plainB s

theorem hostB_iff (s : ElemSite) : hostB s = true ↔ Host s.v.ancestors s.e := by
  unfold hostB plainB
  rw [Bool.and_eq_true, Bool.not_eq_true', isRegularLike_iff, host_iff]

theorem regularB_iff (s : ElemSite) : regularB s = true ↔ Regular (ancOf (.element s.e)) s.v.ancestors := by
  unfold regularB plainB
  rw [Bool.and_eq_true, Bool.not_eq_true', form_beq, regular_iff]

theorem runesB_iff : (u.ctx c).runes = true ↔ (u.ctx c).mode = .runes := by
  show ((u.ctx c).mode == .runes) = true ↔ _
  cases (u.ctx c).mode <;> decide

/-! ## Attributes -/

/-- attr.warning.avoid-is: a regular element or `svelte:element` with an attribute named `is`. -/
def avoidIs : List Span := hits (attrs (stOf u) c) (·.2.span) fun p => hostB p.1 && p.2.name == "is"

theorem avoidIs_eq : avoidIs u c = occ (attrs (stOf u) c) (·.2.span)
    (fun p => Host p.1.v.ancestors p.1.e ∧ p.2.name = "is") :=
  hits_eq fun p _ => by rw [Bool.and_eq_true, hostB_iff, beq_iff_eq]

/-- attr.warning.illegal-colon: an attribute with an illegal colon in its name, of a regular element, a
    `svelte:element` or a component. -/
def illegalColon : List Span := hits (attrs (stOf u) c) (·.2.span) fun p =>
  (hostB p.1 || Ctx.isComponentLike p.1.e) &&
    (p.2.name.contains ':' &&
      !(p.2.name.startsWith "xmlns:" || p.2.name.startsWith "xlink:" || p.2.name.startsWith "xml:"))

theorem illegalColon_eq : illegalColon u c = occ (attrs (stOf u) c) (·.2.span)
    (fun p => (Host p.1.v.ancestors p.1.e ∨ ComponentLike p.1.e) ∧ IllegalColon p.2.name) :=
  hits_eq fun p _ => by
    rw [Bool.and_eq_true, Bool.or_eq_true, hostB_iff, isComponentLike_iff, illegalColon_iff]

/-- attr.warning.property-name: the attribute `className` or `htmlFor` of a regular element or
    `svelte:element`. -/
def propertyName : List Span := hits (attrs (stOf u) c) (·.2.span) fun p =>
  hostB p.1 && (p.2.name == "className" || p.2.name == "htmlFor")

theorem propertyName_eq : propertyName u c = occ (attrs (stOf u) c) (·.2.span)
    (fun p => Host p.1.v.ancestors p.1.e ∧ (p.2.name = "className" ∨ p.2.name = "htmlFor")) :=
  hits_eq fun p _ => by rw [Bool.and_eq_true, hostB_iff, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]

/-- Whether a value is quoted and consists of one expression chunk (attr.warning.quoted). -/
def quotedB : AttrValue → Bool
  | .chunks q [.expression _ _] => q != .unquoted
  | _ => false

theorem quotedB_iff (v : AttrValue) : quotedB v = true ↔ QuotedExpression v := by
  unfold quotedB QuotedExpression
  split
  · rename_i q ex sp
    rw [quote_beq]
    refine ⟨fun h => ⟨_, _, _, rfl, h⟩, ?_⟩
    rintro ⟨_, _, _, h1, h2⟩; cases h1; exact h2
  · rename_i h
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨q, ex, sp, h1, -⟩; exact h _ _ _ h1

/-- attr.warning.quoted: in runes mode, a quoted value with one expression, of an attribute of a component
    or a custom element. -/
def quoted : List Span := hits (attrs (stOf u) c) (·.2.span) fun p =>
  (u.ctx c).runes && (Ctx.isComponentLike p.1.e || isCustomElementTag p.1.e && regularB p.1) &&
    !(Ctx.thisAttribute? p.1.e).any (fun t => decide (t.span = p.2.span)) && quotedB p.2.value

theorem quoted_eq : quoted u c = occ (attrs (stOf u) c) (·.2.span)
    (fun p => (u.ctx c).mode = .runes ∧
      (ComponentLike p.1.e ∨ CustomTag p.1.e ∧ Regular (ancOf (.element p.1.e)) p.1.v.ancestors) ∧
      ¬ IsThis p.1.e p.2 ∧ QuotedExpression p.2.value) :=
  hits_eq fun p _ => by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, regularB_iff,
      isComponentLike_iff, customTag_iff, runesB_iff, Bool.not_eq_true', isThis_iff, quotedB_iff, and_assoc,
      and_assoc]

/-- event.warn.global-reference: an event attribute whose value is the undeclared identifier with the name
    of the attribute. -/
def globalEvent : List Span := hits (attrs (stOf u) c) (·.2.span) fun p =>
  Ctx.isEventAttribute p.2 &&
    (Pkg12Events06.isTarget p.1.e || hostB p.1 && decide (p.2.name.length > 2)) &&
    p.2.value.singleExpression?.any (fun ex => referenceName (uSyn u.groups u.syntax) ex == some p.2.name) &&
    (resolve (Pkg91AnnexBLegacy01.nodeEnv (stOf u) p.1.v (.element p.1.e)) p.2.name).isNone

theorem globalEvent_eq : globalEvent u c = occ (attrs (stOf u) c) (·.2.span)
    (fun p => (∃ t, Pkg12Events06.OnName p.2.name t ∧
        (Pkg12Events06.TargetElement p.1.e ∨ Host p.1.v.ancestors p.1.e ∧ t ≠ [])) ∧
      (∃ ex, Pkg12Events06.HandlerExpression p.2.value ex ∧
        Pkg12Events06.IsIdentifier (uSyn u.groups u.syntax) ex p.2.name) ∧
      resolve (Pkg91AnnexBLegacy01.nodeEnv (stOf u) p.1.v (.element p.1.e)) p.2.name = none) :=
  hits_eq fun p _ => by
    obtain ⟨s, a⟩ := p
    dsimp only
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, hostB_iff,
      Pkg12Events06.target_iff, decide_eq_true_eq, Option.isNone_iff_eq_none, Option.any_eq_true, and_assoc]
    have hname : (∃ ex, a.value.singleExpression? = some ex ∧
        (referenceName (uSyn u.groups u.syntax) ex == some a.name) = true) ↔
        ∃ ex, Pkg12Events06.HandlerExpression a.value ex ∧
          Pkg12Events06.IsIdentifier (uSyn u.groups u.syntax) ex a.name := by
      refine exists_congr fun ex => and_congr (Pkg12Events06.handler_iff _ _) ?_
      rw [beq_iff_eq, Pkg09ControlFlow04.referenceName_iff]
      exact Iff.rfl
    rw [hname]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      obtain ⟨⟨t, ht⟩, -⟩ := (Pkg12Events06.isEvent_iff a).mp h1
      exact ⟨⟨t, ht, h2.imp id fun h => ⟨h.1, (Pkg12Events06.onName_length ht).mp h.2⟩⟩, h3, h4⟩
    · rintro ⟨⟨t, ht, h2⟩, ⟨ex, h3, h5⟩, h4⟩
      refine ⟨⟨?_, h2.imp id fun h => ⟨h.1, (Pkg12Events06.onName_length ht).mpr h.2⟩⟩, ⟨ex, h3, h5⟩, h4⟩
      unfold Ctx.isEventAttribute
      rw [Bool.and_eq_true, Pkg12Events06.onName_iff]
      exact ⟨⟨t, ht⟩, by rw [(Pkg12Events06.handler_iff _ _).mpr h3]; rfl⟩

/-! ## Elements -/

/-- markup.warning.self-closing: a self-closing tag of a regular element that is not void, SVG or MathML. -/
def selfClosing : List Span := hits (elems (stOf u) c) (·.e.span) fun s =>
  regularB s && s.e.ending == .selfClosing &&
    !(isVoidName (stripPrefixes s.e.name) || svgElementNames.contains (stripPrefixes s.e.name) ||
      mathmlElementNames.contains (stripPrefixes s.e.name))

theorem selfClosing_eq : selfClosing u c = occ (elems (stOf u) c) (·.e.span)
    (fun s => Regular (ancOf (.element s.e)) s.v.ancestors ∧ s.e.ending = .selfClosing ∧
      NotSelfClosable s.e.name) :=
  hits_eq fun s _ => by
    rw [Bool.and_eq_true, Bool.and_eq_true, regularB_iff, Pkg02Markup06.ending_beq, Bool.not_eq_true',
      notSelfClosable_iff, and_assoc]

/-- Whether a name is that of an import that no reference of the component refers to
    (markup.warning.component-name-lowercase). -/
def unusedImportB (refs : List RefOcc) (env : Env) (n : String) : Bool :=
  match resolve env n with
  | some b => b.form == .import_ && (b.scope == .instance || b.scope == .module) &&
      !refs.any (fun r => r.binding.any (sameBinding b))
  | none => false

theorem unusedImportB_iff (refs : List RefOcc) (env : Env) (n : String) :
    unusedImportB refs env n = true ↔ UnusedImport refs env n := by
  have hr : ∀ b, (refs.any fun r => r.binding.any (sameBinding b)) = false ↔
      ∀ r ∈ refs, ∀ b', r.binding = some b' → ¬ (b.name = b'.name ∧ b.span = b'.span) := by
    intro b
    rw [← Bool.not_eq_true, List.any_eq_true, not_exists]
    refine forall_congr' fun r => ?_
    rw [not_and]
    refine imp_congr_right fun _ => ?_
    rw [Option.any_eq_true, not_exists]
    refine forall_congr' fun b' => ?_
    rw [not_and]
    refine imp_congr_right fun _ => ?_
    unfold sameBinding
    rw [Bool.and_eq_true, beq_iff_eq, span_beq]
  unfold unusedImportB UnusedImport
  split
  · rename_i b hb
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', hr, Bool.or_eq_true]
    simp only [beq_iff_eq, hb, Option.some.injEq, exists_eq_left', and_assoc]
  · rename_i hb
    simp [hb]

/-- markup.warning.component-name-lowercase: a regular element with the name of an import that is never
    referenced. -/
def lowercase : List Span := hits (elems (stOf u) c) (·.e.span) fun s =>
  regularB s && unusedImportB (u.ctx c).refs s.v.env s.e.name

theorem lowercase_eq : lowercase u c = occ (elems (stOf u) c) (·.e.span)
    (fun s => Regular (ancOf (.element s.e)) s.v.ancestors ∧ UnusedImport (u.ctx c).refs s.v.env s.e.name) :=
  hits_eq fun s _ => by rw [Bool.and_eq_true, regularB_iff, unusedImportB_iff]

/-- legacy.slot.deprecated: in runes mode, a slot element of a component that is not a custom element. -/
def slotDeprecated : List Span := hits (elems (stOf u) c) (·.e.span) fun s =>
  (u.ctx c).runes && !(u.ctx c).isCustomElement && Ctx.isSlotElement s.v.ancestors s.e

theorem slotDeprecated_eq : slotDeprecated u c = occ (elems (stOf u) c) (·.e.span)
    (fun s => (u.ctx c).mode = .runes ∧
      ¬ Pkg91AnnexBLegacy02.CustomElement (uSyn u.groups u.syntax) (CheckOptions.ofCompile u.compileOptions) c ∧
      ∃ around, s.v.ancestors = around.map Pkg91AnnexBLegacy02.ancOf ∧ Pkg91AnnexBLegacy02.SlotElement around s.e) :=
  hits_eq fun s hs => by
    rw [Bool.and_eq_true, Bool.and_eq_true, runesB_iff, Bool.not_eq_true', ← Bool.not_eq_true, and_assoc]
    refine and_congr_right fun _ => and_congr (not_congr (Pkg91AnnexBLegacy02.isCustomElement_iff _ _ _ _)) ?_
    obtain ⟨up, -, hk⟩ := Pkg91AnnexBLegacy02.fragVisits_place (mem_elems.mp hs).1
    constructor
    · intro h; exact ⟨_, hk.ancestors, by rw [hk.ancestors] at h; exact Pkg91AnnexBLegacy02.slotElement_iff.mp h⟩
    · rintro ⟨around, ha, h⟩; rw [ha]; exact Pkg91AnnexBLegacy02.slotElement_iff.mpr h

/-- legacy.svelte-component.deprecated, legacy.svelte-self.deprecated: in runes mode, a special element of
    the given form. -/
def specialDeprecated (k : ElementForm) : List Span := hits (elems (stOf u) c) (·.e.span) fun s =>
  (u.ctx c).runes && s.e.form == k

theorem specialDeprecated_eq (k : ElementForm) : specialDeprecated u c k = occ (elems (stOf u) c) (·.e.span)
    (fun s => (u.ctx c).mode = .runes ∧ s.e.form = k) :=
  hits_eq fun s _ => by rw [Bool.and_eq_true, runesB_iff, form_beq]

/-- svelte-element.invalid-this-warning: a `svelte:element` whose `this` attribute has a value that is not
    a single expression. -/
def invalidThis : List Span := hits (elems (stOf u) c) (·.e.span) fun s =>
  s.e.form == .special .element &&
    ((s.e.attributes.filterMap fun | .attribute a => some a | _ => none).find? (·.name == "this")).any
      (fun t => (match t.value with | .boolean => false | _ => true) && t.value.singleExpression?.isNone)

theorem invalidThis_eq : invalidThis u c = occ (elems (stOf u) c) (·.e.span)
    (fun s => s.e.form = .special .element ∧ ∃ t, ThisAttribute s.e t ∧ t.value ≠ .boolean ∧
      ¬ Pkg14ElementDirectives01.SingleExpression t.value) :=
  hits_eq fun s _ => by
    rw [Bool.and_eq_true, form_beq, Option.any_eq_true]
    refine and_congr_right fun _ => exists_congr fun t => and_congr (Pkg16SpecialElements02.find_this _ _) ?_
    rw [Bool.and_eq_true, Pkg14ElementDirectives01.SingleExpression]
    refine and_congr ?_ ?_
    · cases t.value <;> simp
    · simp only [← Pkg14ElementDirectives01.singleExpression_iff]
      cases t.value.singleExpression? <;> simp

/-! ## Directives -/

/-- legacy.on.deprecated: in runes mode, an `on:` directive of a regular element or `svelte:element`. -/
def onDeprecated : List Span := hits (dirs (stOf u) c) (·.2.span) fun p =>
  (u.ctx c).runes && hostB p.1 && p.2.kind == .on

theorem onDeprecated_eq : onDeprecated u c = occ (dirs (stOf u) c) (·.2.span)
    (fun p => (u.ctx c).mode = .runes ∧ Host p.1.v.ancestors p.1.e ∧ p.2.kind = .on) :=
  hits_eq fun p _ => by
    rw [Bool.and_eq_true, Bool.and_eq_true, runesB_iff, hostB_iff, Pkg10TemplateTags05.kind_beq, and_assoc]

/-- The identifiers that the context patterns of the each blocks of the template bind inside a rest
    element, by position (each.bind-rest). -/
def restSpans : List Span := (fragVisits (stOf u) c).flatMap fun v => v.nodes.flatMap fun
  | .eachBlock b => b.context.toList.flatMap fun p =>
      (Pkg09ControlFlow04.restsOf u.groups (stOf u) p).map (·.span)
  | _ => []

/-- The binding is declared by the context pattern of an each block of the template, inside a rest element
    (each.bind-rest). -/
def RestBinding (b : Binding) : Prop :=
  b.form = .eachItem ∧ ∃ v ∈ fragVisits (stOf u) c, ∃ e p i, .eachBlock e ∈ v.nodes ∧ e.context = some p ∧
    i ∈ (stOf u).boundNames p ∧ Pkg09ControlFlow04.InRest u.groups p i ∧ i.span = b.span

theorem restBinding_iff (b : Binding) :
    (b.form == .eachItem && (restSpans u c).contains b.span) = true ↔ RestBinding u c b := by
  unfold RestBinding restSpans
  rw [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_flatMap]
  refine and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ => ?_
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨n, hn, h⟩
    cases n with
    | eachBlock e =>
      obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
      obtain ⟨i, hi, he⟩ := List.mem_map.mp h
      obtain ⟨h1, h2⟩ := Pkg09ControlFlow04.mem_restsOf.mp hi
      exact ⟨e, p, i, hn, Option.mem_toList.mp hp, h1, h2, he⟩
    | _ => cases h
  · rintro ⟨e, p, i, hn, hp, h1, h2, he⟩
    exact ⟨_, hn, List.mem_flatMap.mpr ⟨p, Option.mem_toList.mpr hp,
      List.mem_map.mpr ⟨i, Pkg09ControlFlow04.mem_restsOf.mpr ⟨h1, h2⟩, he⟩⟩⟩

/-- each.bind-rest: a `bind:` directive whose expression refers to a name that the context pattern of an each
    block declares inside a rest element. An identifier counts in legacy mode only. -/
def bindRest : List Span :=
  let rests := restSpans u c
  hits (dirs (stOf u) c) (·.2.span) fun p =>
    p.2.kind == .bind && match (u.ctx c).bindTarget p.2 with
      | .ident n _ => !(u.ctx c).runes &&
          (resolve p.1.v.env n).any (fun b => b.form == .eachItem && rests.contains b.span)
      | .member (some (n, _)) =>
          (resolve p.1.v.env n).any (fun b => b.form == .eachItem && rests.contains b.span)
      | _ => false

theorem bindRest_eq : bindRest u c = occ (dirs (stOf u) c) (·.2.span)
    (fun p => p.2.kind = .bind ∧ ∃ n b,
      (((u.ctx c).mode ≠ .runes ∧ ∃ sp, Pkg11Bindings02.Reference (uSyn u.groups u.syntax) p.2 n sp) ∨
        Pkg11Bindings02.Member (uSyn u.groups u.syntax) p.2 n) ∧
      resolve p.1.v.env n = some b ∧ RestBinding u c b) :=
  hits_eq fun p _ => by
    obtain ⟨s, d⟩ := p
    dsimp only
    rw [Bool.and_eq_true, Pkg10TemplateTags05.kind_beq]
    refine and_congr_right fun _ => ?_
    have h1 := Pkg09ControlFlow04.bindTarget_ident (u.ctx c) d
    have h2 := Pkg09ControlFlow04.bindTarget_member (u.ctx c) d
    have hsyn : (u.ctx c).syn = uSyn u.groups u.syntax := rfl
    rw [hsyn] at h1 h2
    have hmode : ¬ (u.ctx c).mode = .runes ↔ (u.ctx c).runes = false := by rw [← runesB_iff, Bool.not_eq_true]
    simp only [← h1, ← h2, hmode]
    generalize (u.ctx c).bindTarget d = t
    split
    · rename_i n sp
      rw [Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true]
      simp only [restBinding_iff]
      constructor
      · rintro ⟨hr, b, hb, h⟩; exact ⟨n, b, .inl ⟨hr, sp, rfl⟩, hb, h⟩
      · rintro ⟨n', b, ⟨hr, _, h⟩ | ⟨_, h⟩, hb, h'⟩
        · cases h; exact ⟨hr, b, hb, h'⟩
        · cases h
    · rename_i n sp
      rw [Option.any_eq_true]
      simp only [restBinding_iff]
      constructor
      · rintro ⟨b, hb, h⟩; exact ⟨n, b, .inr ⟨sp, rfl⟩, hb, h⟩
      · rintro ⟨n', b, ⟨_, _, h⟩ | ⟨_, h⟩, hb, h'⟩
        · cases h
        · cases h; exact ⟨b, hb, h'⟩
    · rename_i ht1 ht2
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨n, b, ⟨_, sp, h⟩ | ⟨sp, h⟩, _, _⟩
      · exact ht1 _ _ h
      · exact ht2 _ _ h

/-! ## The content restrictions behind a block -/

/-- For every element of the template, the regular elements that the walk of sec-content-restrictions
    meets, by their number on the way. -/
def placed (st : JsStatic) (c : Component) : List (ElemSite × Nat) :=
  (elems st c).flatMap fun s =>
    (List.range (enclosingRegulars s.v.ancestors false).length).map (Prod.mk s)

/-- html.placement.block-warning: a regular element with an offending element behind a block, for every
    offending element. -/
def placementSsr : List Span := hits (placed (stOf u) c) (·.1.e.span) fun p =>
  let l := enclosingRegulars p.1.v.ancestors false
  regularB p.1 && match l[p.2]? with
    | some (a, true) => match (l.take p.2).map (·.1) with
      | [] => !isValidChild p.1.e.name a
      | q :: ns => !isValidDescendant p.1.e.name (q :: ns ++ [a])
    | _ => false

theorem placementSsr_eq : placementSsr u c = occ (placed (stOf u) c) (·.1.e.span)
    (fun p => Regular (ancOf (.element p.1.e)) p.1.v.ancestors ∧
      ∃ ns a, ns.length = p.2 ∧ Pkg02Markup06.Reach p.1.v.ancestors ns true a ∧ Violates p.1.e.name ns a) :=
  hits_eq fun p hp => by
    obtain ⟨s, j⟩ := p
    have hj : j < (enclosingRegulars s.v.ancestors false).length := by
      unfold placed at hp
      obtain ⟨s', _, h⟩ := List.mem_flatMap.mp hp
      obtain ⟨j', h, he⟩ := List.mem_map.mp h
      cases he; exact List.mem_range.mp h
    dsimp only
    rw [Bool.and_eq_true, regularB_iff]
    refine and_congr_right fun _ => ?_
    have key : ∀ ns a b, Pkg02Markup06.Reach s.v.ancestors ns b a ↔
        (enclosingRegulars s.v.ancestors false)[ns.length]? = some (a, b) ∧
          ((enclosingRegulars s.v.ancestors false).take ns.length).map (·.1) = ns := by
      intro ns a b
      rw [← Pkg02Markup06.reach_iff]; simp
    simp only [key]
    generalize enclosingRegulars s.v.ancestors false = l at hj
    have hlen : ((l.take j).map (·.1)).length = j := by simp; omega
    have hv : ∀ ns a, (match ns with
        | [] => !isValidChild s.e.name a
        | q :: ns => !isValidDescendant s.e.name (q :: ns ++ [a])) = true ↔ Violates s.e.name ns a := by
      intro ns a; cases ns <;> simp [Violates]
    split
    · rename_i a hx
      rw [hv]
      constructor
      · intro h; exact ⟨_, a, hlen, ⟨by rw [hlen]; exact hx, by rw [hlen]⟩, h⟩
      · rintro ⟨ns, a', rfl, ⟨h1, h2⟩, h⟩
        rw [hx] at h1; cases h1; rw [h2]; exact h
    · rename_i hx
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨ns, a', rfl, ⟨h1, h2⟩, h⟩
      exact hx _ h1

/-! ## Blocks -/

/-- The clause fragments of a block (sec-blocks-warnings). -/
def clausesOf : Node → List (List Node)
  | .ifBlock b => b.branches.map (·.body) ++ b.alternate.toList
  | .eachBlock b => b.body :: b.fallback.toList
  | .awaitBlock b => b.pending.toList ++ b.thenClause.toList.map (·.body) ++ b.catchClause.toList.map (·.body)
  | .keyBlock b => [b.body]
  | .snippetBlock b => [b.body]
  | _ => []

theorem mem_clausesOf {n : Node} {ns : List Node} :
    ns ∈ clausesOf n ↔ Pkg09ControlFlow04.ClauseFragment n ns := by
  constructor
  · intro h
    cases n <;> simp only [clausesOf, List.mem_append, List.mem_map, List.mem_cons, Option.mem_toList,
      List.not_mem_nil, or_false] at h
    · rcases h with ⟨br, h, rfl⟩ | h
      · exact .ifBranch h
      · exact .ifElse h
    · rcases h with rfl | h
      · exact .eachBody
      · exact .eachElse h
    · rcases h with (h | ⟨cl, h, rfl⟩) | ⟨cl, h, rfl⟩
      · exact .awaitPending h
      · exact .awaitThen h
      · exact .awaitCatch h
    · subst h; exact .keyBody
    · subst h; exact .snippetBody
  · intro h
    cases h <;> simp_all [clausesOf]
    exact .inl ⟨_, ‹_›, rfl⟩

/-- Every clause fragment of every block of the template, once (sec-blocks-warnings). -/
def clauseFragments (st : JsStatic) (c : Component) : List (List Node) :=
  (fragVisits st c).flatMap fun v => v.nodes.flatMap clausesOf

theorem mem_clauseFragments {st : JsStatic} {c : Component} {ns : List Node} : ns ∈ clauseFragments st c ↔
    ∃ v ∈ fragVisits st c, ∃ n ∈ v.nodes, Pkg09ControlFlow04.ClauseFragment n ns := by
  unfold clauseFragments
  simp only [List.mem_flatMap, mem_clausesOf]

/-- The position of a fragment: that of its first node. -/
def headSpan (ns : List Node) : Span := (ns.head?.map nodeSpan).getD noSpan

/-- block.empty: a clause fragment that is one text node whose source text is white space. -/
def blockEmpty : List Span := hits (clauseFragments (stOf u) c) headSpan fun
  | [.text t] => t.raw.toList.all isJsWhitespace
  | _ => false

theorem blockEmpty_eq : blockEmpty u c = occ (clauseFragments (stOf u) c) headSpan
    (fun ns => ∃ t, ns = [.text t] ∧ ∀ ch ∈ t.raw.toList, isJsWhitespace ch = true) :=
  hits_eq fun ns _ => by
    split
    · rename_i t; simp
    · rename_i h
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨t, rfl, -⟩; exact h t rfl

/-! ## Script elements and `<svelte:options>` -/

/-- source.script.unknown-attribute: an attribute of a top-level script element that is not `context`,
    `generics`, `lang` or `module` and not reserved. -/
def scriptAttribute : List Span := hits (c.scripts.flatMap (·.attributes)) (·.span) fun a =>
  !["context", "generics", "lang", "module"].contains a.name &&
    !["server", "client", "worker", "test", "default"].contains a.name

theorem scriptAttribute_eq : scriptAttribute c = occ (c.scripts.flatMap (·.attributes)) (·.span)
    (fun a => a.name ∉ ["context", "generics", "lang", "module"] ∧
      a.name ∉ ["server", "client", "worker", "test", "default"]) :=
  hits_eq fun a _ => by
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true, ← Bool.not_eq_true,
      List.contains_iff_mem, List.contains_iff_mem]

/-- source.script.context-deprecated: in runes mode, the attribute `context` of the module script. -/
def scriptContext : List Span := hits ((moduleScript c).toList.flatMap (·.attributes)) (·.span) fun a =>
  (u.ctx c).runes && a.name == "context"

theorem scriptContext_eq : scriptContext u c = occ ((moduleScript c).toList.flatMap (·.attributes)) (·.span)
    (fun a => (u.ctx c).mode = .runes ∧ a.name = "context") :=
  hits_eq fun a _ => by rw [Bool.and_eq_true, runesB_iff, beq_iff_eq]

/-- options.element.accessors-runes, options.element.immutable-runes: in runes mode, the attribute `n` of
    `<svelte:options>`. -/
def optionsAttribute (n : String) : List Span := hits (c.options.head?.toList.flatMap plainAttrs) (·.span)
  fun a => (u.ctx c).runes && a.name == n

theorem optionsAttribute_eq (n : String) :
    optionsAttribute u c n = occ (c.options.head?.toList.flatMap plainAttrs) (·.span)
      (fun a => (u.ctx c).mode = .runes ∧ a.name = n) :=
  hits_eq fun a _ => by rw [Bool.and_eq_true, runesB_iff, beq_iff_eq]

/-! ## Elements that another tag closes -/

open Pkg02Markup06 (Open St Tag run step start tags closing closeTo named handleStartTag Pending LastClosed)

/-- A tag `t` of the template with the tags `before` it, and an open element `o` that has `j` open elements
    inside it at this moment. `s` is the state of the machine of sec-closed-by-end-tag. -/
structure CloseSite where
  before : List Tag
  t : Tag
  s : St
  j : Nat
  o : Open

/-- For every tag, every element that is open before it, once (sec-closed-by-end-tag). -/
def closeSites (s : St) (before : List Tag) : List Tag → List CloseSite
  | [] => []
  | t :: ts => s.stack.zipIdx.map (fun p => ⟨before, t, s, p.2, p.1⟩) ++
      match step s t with
      | .ok s' => closeSites s' (before ++ [t]) ts
      | .error _ => []

theorem run_append {s s1 : St} : ∀ {us : List Tag} {t : Tag} {s2 : St}, run s us = .ok s1 →
    step s1 t = .ok s2 → run s (us ++ [t]) = .ok s2 := by
  intro us
  induction us generalizing s with
  | nil => intro t s2 h h'; cases h; simp [run, h']
  | cons x us ih =>
    intro t s2 h h'
    simp only [List.cons_append, run] at h ⊢
    split at h
    · exact ih h h'
    · cases h

/-- What a site of `closeSites` is: the machine reaches the state `s` after the tags before `t`, and `o` is
    the entry `j` of its stack. -/
theorem mem_closeSites {ts : List Tag} : ∀ {s0 s : St} {before : List Tag}, run s0 before = .ok s →
    ∀ x ∈ closeSites s before ts, run s0 x.before = .ok x.s ∧ x.s.stack[x.j]? = some x.o ∧
      ∃ vs, before ++ ts = x.before ++ x.t :: vs := by
  induction ts with
  | nil => intro _ _ _ _ x hx; cases hx
  | cons t ts ih =>
    intro s0 s before h x hx
    rw [closeSites, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ⟨h, List.mem_zipIdx_iff_getElem?.mp hp, ts, rfl⟩
    · split at hx
      · rename_i s' hs
        obtain ⟨h1, h2, vs, h3⟩ := ih (run_append h hs) x hx
        exact ⟨h1, h2, vs, by simpa using h3⟩
      · cases hx

/-- `element_implicitly_closed` (html.autoclose.warning-start, html.autoclose.warning-end). -/
def implicitlyClosed : List Span := hits (closeSites start [] (tags [] c.fragment)) (·.o.at) fun x =>
  match x.t with
  | .start m _ _ _ => x.j == 0 && match x.o with
    | .element true p _ => closesByStartTag p m
    | _ => false
  | .stop n => !named x.s.last n && match closeTo x.s.last n x.s.stack with
    | .ok (_, stk) => decide (x.j + stk.length + 1 < x.s.stack.length)
    | .error _ => false
  | _ => false

/-- **An open element is closed by a tag that is not its own** (sec-html-autoclose-warnings): a start tag
    closes the innermost open element, which is a regular element, by ClosesByStartTag
    (html.autoclose.warning-start); or an end tag `</n>` closes the open regular elements inside the
    innermost open element `n`, one of which is the element of the site, and `n` is not the name of the
    element most recently closed by a start tag (html.autoclose.warning-end). -/
def ClosedBy (x : CloseSite) : Prop :=
  (∃ m r sp op p sp', x.t = .start m r sp op ∧ x.j = 0 ∧ x.o = .element true p sp' ∧
      closesByStartTag p m = true) ∨
    ∃ n P r sp stk, x.t = .stop n ∧ x.s.stack = P ++ .element r n sp :: stk ∧ Pending P n ∧
      x.j < P.length ∧ ¬ ∃ d, LastClosed start x.before n d

theorem named_iff {ts : List Tag} {s : St} (h : run start ts = .ok s) (n : String) :
    named s.last n = true ↔ ∃ d, LastClosed start ts n d := by
  have key : ∀ d, s.last = some (n, d) ↔ LastClosed start ts n d := by
    intro d
    rw [Pkg02Markup06.last_iff ts h]
    constructor
    · rintro (⟨h, -⟩ | h)
      · cases h
      · exact h
    · exact .inr
  simp only [← key]
  unfold named
  cases s.last with
  | none => simp
  | some p => obtain ⟨m, d⟩ := p; simp

theorem implicitlyClosed_eq : implicitlyClosed c =
    occ (closeSites start [] (tags [] c.fragment)) (·.o.at) ClosedBy :=
  hits_eq fun x hx => by
    obtain ⟨h1, h2, -⟩ := mem_closeSites (s0 := start) (before := []) rfl x hx
    unfold ClosedBy
    split
    · rename_i m r sp op ht
      rw [ht, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hj, h⟩
        split at h
        · rename_i p sp' ho
          exact .inl ⟨m, r, sp, op, p, sp', rfl, hj, ho, h⟩
        · cases h
      · rintro (⟨m', r', sp1, op', p, sp', h, hj, ho, hc⟩ | ⟨n, P, r', sp', stk, h, -⟩)
        · cases h; rw [ho]; exact ⟨hj, hc⟩
        · cases h
    · rename_i n ht
      rw [ht, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, named_iff h1]
      constructor
      · rintro ⟨hl, h⟩
        split at h
        · rename_i ws stk hc
          obtain ⟨P, r, sp, hs, hP⟩ := Pkg02Markup06.closeTo_ok hc
          refine .inr ⟨n, P, r, sp, stk, rfl, hs, hP, ?_, hl⟩
          have h := decide_eq_true_eq.mp h
          rw [hs] at h; simp at h; omega
        · cases h
      · rintro (⟨m', r', sp1, op', p, sp', h, -⟩ | ⟨n', P, r, sp, stk, h, hs, hP, hj, hl⟩)
        · cases h
        · cases h
          refine ⟨hl, ?_⟩
          rw [hs, Pkg02Markup06.closeTo_pending hP]
          simp; omega
    · rename_i h1 h2
      simp only [Bool.false_eq_true, false_iff]
      rintro (⟨m', r', sp1, op', p, sp', h, -⟩ | ⟨n', P, r, sp, stk, h, -⟩)
      · exact h1 _ _ _ _ h
      · exact h2 _ h

end SvelteStatic.Pkg00Front13
