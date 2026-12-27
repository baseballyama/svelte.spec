/-
  Annex D.5 (SvelteStatic), work package 00-front-13: all compile warnings of the static semantics together
  (conformance.compiler.warnings, conformance.compiler.no-other-warnings).

  `table` is what the executable computes: for every code, the places where its rule applies. `clauses` is the
  specification: for every code, the occurrences of the condition that its clause states. `table_eq` is the
  equation between them, and `raw_times` says it for one code and one place, with multiplicity.
  `Kept` says which of these warnings a compiler reports (sec-svelte-ignore, sec-custom-renderer-relaxed-validation).
  The warnings about compile options and style sheets are added in SvelteElements/Pkg00Front13.lean.
-/
import SvelteStatic.Pkg00Front13A11y
import SvelteStatic.Pkg00Front13Words
import SvelteStatic.Pkg00Front13Scripts
import SvelteStatic.Pkg00Front08
import SvelteStatic.Pkg13Transitions01Trees

namespace SvelteStatic.Pkg00Front13

open SvelteCore SvelteStatic.Es SvelteStatic.A11y SvelteStatic.Unified
open SvelteStatic.Pkg02Markup05 (JsFacts stOf srcOf Suppressed suppressedB suppressedB_iff JsIgnored jsB)

/-- A warning: its code and its position. -/
abbrev Warning := String × Span

/-- How often `a` occurs in a list. -/
def times {α : Type} [DecidableEq α] (a : α) (l : List α) : Nat := l.countP fun x => decide (x = a)

section times
variable {α : Type} [DecidableEq α]

theorem times_append (a : α) (l m : List α) : times a (l ++ m) = times a l + times a m := List.countP_append

theorem times_pos {a : α} {l : List α} : 0 < times a l ↔ a ∈ l := by
  unfold times; simp [List.countP_pos_iff]

theorem times_filter (a : α) (l : List α) (t : α → Bool) :
    times a (l.filter t) = if t a = true then times a l else 0 := by
  unfold times
  rw [List.countP_filter]
  cases ht : t a
  · rw [ite_eq_right (by decide), List.countP_eq_zero]
    intro x _ h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, ht] at h; exact absurd h.2 (by decide)
  · rw [ite_eq_left rfl]
    refine List.countP_congr fun x _ => ?_
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, ht]⟩⟩

theorem times_nodup {a : α} {l : List α} (h : l.Nodup) : times a l = if a ∈ l then 1 else 0 := by
  unfold times
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.nodup_cons] at h
    rw [List.countP_cons, ih h.2]
    by_cases hx : x = a
    · subst hx; simp [h.1]
    · have : a ≠ x := fun h => hx h.symm
      simp [hx, this]

theorem times_label (k k' : String) (s : Span) (l : List Span) :
    times (k, s) (l.map (Prod.mk k')) = if k' = k then times s l else 0 := by
  unfold times
  rw [List.countP_map]
  by_cases h : k' = k
  · subst h; simp [Function.comp_def]
  · simp [Function.comp_def, h]

end times

/-- The spans of a table for one code. -/
def lookupAll (k : String) (t : List (String × List Span)) : List Span :=
  t.flatMap fun r => if r.1 = k then r.2 else []

/-- The warnings of a table. -/
def unfoldTable (t : List (String × List Span)) : List Warning := t.flatMap fun r => r.2.map (Prod.mk r.1)

theorem unfoldTable_times (k : String) (s : Span) (t : List (String × List Span)) :
    times (k, s) (unfoldTable t) = times s (lookupAll k t) := by
  unfold unfoldTable lookupAll
  induction t with
  | nil => rfl
  | cons r t ih =>
    rw [List.flatMap_cons, List.flatMap_cons, times_append, times_append, ih, times_label]
    split <;> rfl

section component
variable (u : UInput) (js : JsFacts) (c : Component)

mutual

/-- The value of a `let:` directive as a binding pattern (Annex B); the parser gives an object or array
    literal. -/
def letPattern : Es → Es
  | .node t ks s =>
    if t = "ObjectExpression" then .objectPat (letPatterns ks) s
    else if t = "ArrayExpression" then .arrayPat (letPatterns ks) s
    else .node t ks s
  | .property k v s => .property k (letPattern v) s
  | .rest a s => .rest (letPattern a) s
  | .assign _ t v s => .defaultVal (letPattern t) v s
  | e => e

/-- `letPattern` of the nodes of a list. -/
def letPatterns : List Es → List Es
  | [] => []
  | e :: es => letPattern e :: letPatterns es

end

/-- The syntax trees of a JavaScript fragment of the template (sec-annex-d-static-es). In the input, a pattern is
    the target of a declaration and the parameters are those of a function without a name. -/
def treesAt (j : Js) : List Es :=
  let es := Pkg13Transitions01.treesIn u.groups j
  let isLet := (dirs (stOf u) c).any fun p => p.2.kind == .let_ && (p.2.value.bind (·.singleExpression?)) == some j
  match j.kind with
  | .parameters => es.flatMap fun | .func _ [] ps [] _ _ => ps | e => [e]
  | .pattern => es.flatMap fun | .varDecl _ [.declarator t [] _] _ => [t] | e => [e]
  | _ => if isLet then es.map letPattern else es

/-- The component as a source for the rules about scripts and expressions, with the syntax trees of the input and
    the mode of the component (sec-component-structure, sec-scope-tree, sec-determinecomponentmode): in legacy
    mode no reference is a rune reference. -/
def source : Pkg04State03.Source :=
  { Pkg04State03.componentSource (fun j => (treesAt u c j).map Pkg05DerivedEffects01.erase) none c with
    runesOption := some (u.ctx c).runes }

theorem source_runes : (source u c).runes = (u.ctx c).runes := by
  unfold Pkg04State03.Source.runes source; dsimp only; rw [show (Pkg04State03.componentSource _ none c).isModule = false from rfl, Bool.false_or]

/-- The context of the rules for custom elements. -/
def codesCtx : XCtx := ⟨u.ctx c, u.codes, u.compileOptions⟩

/-- The input is well formed (sec-annex-d-static-es): the syntax trees have the shape and the positions of
    the trees of one source text. -/
def wellFormed : Bool := (source u c).ok && Pkg01SourceText03.treesOk u c

/-- What the executable computes: for each code but those of `a11yHits`, the places that its rule reports. -/
def table : List (String × List Span) :=
  let S := source u c
  let es := evals u js c
  [("attribute_avoid_is", avoidIs u c),
   ("attribute_global_event_reference", globalEvent u c),
   ("attribute_illegal_colon", illegalColon u c),
   ("attribute_invalid_property_name", propertyName u c),
   ("attribute_quoted", quoted u c),
   ("bidirectional_control_characters", bidi u js c),
   ("bind_invalid_each_rest", bindRest u c),
   ("block_empty", blockEmpty u c),
   ("component_name_lowercase", lowercase u c),
   ("custom_element_props_identifier", customProps (codesCtx u c) S.prog),
   ("element_implicitly_closed", implicitlyClosed c),
   ("element_invalid_self_closing_tag", selfClosing u c),
   ("event_directive_deprecated", onDeprecated u c),
   ("export_let_unused", unusedExport u c),
   ("legacy_code", wordHits (u.ctx c).runes es .legacy_code),
   ("legacy_component_creation", creation u c),
   ("node_invalid_placement_ssr", placementSsr u c),
   ("non_reactive_update", nonReactive (u.ctx c).runes S),
   ("options_deprecated_accessors", optionsAttribute u c "accessors"),
   ("options_deprecated_immutable", optionsAttribute u c "immutable"),
   ("perf_avoid_inline_class", inlineClass S),
   ("perf_avoid_nested_class", nestedClass S),
   ("reactive_declaration_invalid_placement", misplacedLabel (u.ctx c).runes S),
   ("reactive_declaration_module_script_dependency", moduleDependency u c),
   ("script_context_deprecated", scriptContext u c),
   ("script_unknown_attribute", scriptAttribute c),
   ("slot_element_deprecated", slotDeprecated u c),
   ("state_referenced_locally", referencedLocally S),
   ("store_rune_conflict", storeConflict u c),
   ("svelte_component_deprecated", specialDeprecated u c (.special .component)),
   ("svelte_element_invalid_this", invalidThis u c),
   ("svelte_self_deprecated", specialDeprecated u c (.special .self)),
   ("unknown_code", wordHits (u.ctx c).runes es .unknown_code)]

open SvelteStatic.Pkg02Markup07 SvelteStatic.Pkg04State03 SvelteStatic.Pkg05DerivedEffects01 in
open SvelteStatic.Pkg16SpecialElements02 (Regular ThisAttribute) in
open SvelteStatic.Pkg15Components02 (ComponentLike IsThis) in
open SvelteStatic.Pkg02Markup06 (ancOf Violates) in
/-- **The clauses that require a compile warning about a component**, one row for each code: the places
    that the clause speaks about, each once, with the position of the warning, and the condition of the clause.
    None of the conditions mentions a function of the checker; the predicates are those of the packages that
    prove the clauses. The accessibility warnings are in `a11yOcc`, and those about compile options and style
    sheets in SvelteElements/Pkg00Front13.lean. -/
noncomputable def clauses : List (String × List Span) :=
  let S := source u c
  let p := S.prog
  let syn := uSyn u.groups u.syntax
  let runes := (u.ctx c).mode = .runes
  [ -- attr.warning.is
   ("attribute_avoid_is", occ (attrs (stOf u) c) (·.2.span) fun p =>
      Host p.1.v.ancestors p.1.e ∧ p.2.name = "is"),
   -- event.warn.global-reference
   ("attribute_global_event_reference", occ (attrs (stOf u) c) (·.2.span) fun p =>
      (∃ t, Pkg12Events06.OnName p.2.name t ∧
        (Pkg12Events06.TargetElement p.1.e ∨ Host p.1.v.ancestors p.1.e ∧ t ≠ [])) ∧
      (∃ ex, Pkg12Events06.HandlerExpression p.2.value ex ∧ Pkg12Events06.IsIdentifier syn ex p.2.name) ∧
      resolve (Pkg91AnnexBLegacy01.nodeEnv (stOf u) p.1.v (.element p.1.e)) p.2.name = none),
   -- attr.warning.illegal-colon
   ("attribute_illegal_colon", occ (attrs (stOf u) c) (·.2.span) fun p =>
      (Host p.1.v.ancestors p.1.e ∨ ComponentLike p.1.e) ∧ IllegalColon p.2.name),
   -- attr.warning.property-name
   ("attribute_invalid_property_name", occ (attrs (stOf u) c) (·.2.span) fun p =>
      Host p.1.v.ancestors p.1.e ∧ (p.2.name = "className" ∨ p.2.name = "htmlFor")),
   -- attr.warning.quoted
   ("attribute_quoted", occ (attrs (stOf u) c) (·.2.span) fun p => runes ∧
      (ComponentLike p.1.e ∨ CustomTag p.1.e ∧ Regular (ancOf (.element p.1.e)) p.1.v.ancestors) ∧
      ¬ IsThis p.1.e p.2 ∧ QuotedExpression p.2.value),
   -- text.warning.bidi, text.warning.bidi-js
   ("bidirectional_control_characters", bidiOcc u js c),
   -- each.bind-rest
   ("bind_invalid_each_rest", occ (dirs (stOf u) c) (·.2.span) fun p => p.2.kind = .bind ∧ ∃ n b,
      ((¬ runes ∧ ∃ sp, Pkg11Bindings02.Reference syn p.2 n sp) ∨ Pkg11Bindings02.Member syn p.2 n) ∧
      resolve p.1.v.env n = some b ∧ RestBinding u c b),
   -- block.empty
   ("block_empty", occ (clauseFragments (stOf u) c) headSpan fun ns =>
      ∃ t, ns = [.text t] ∧ ∀ ch ∈ t.raw.toList, isJsWhitespace ch = true),
   -- markup.warning.component-name-lowercase
   ("component_name_lowercase", occ (elems (stOf u) c) (·.e.span) fun s =>
      Regular (ancOf (.element s.e)) s.v.ancestors ∧ UnusedImport (u.ctx c).refs s.v.env s.e.name),
   -- props.warn.custom-element
   ("custom_element_props_identifier", occ (Pkg06Props03.propsTargets p) (·.span) fun t =>
      Pkg06Props03.CustomElement (codesCtx u c) ∧ ¬ Pkg06Props03.PropsOption (codesCtx u c) ∧
      ((∃ n b, t = .ident n b) ∨ ∃ ps sp a rsp, t = .objectPat ps sp ∧ .rest a rsp ∈ ps)),
   -- markup.warning.implicitly-closed
   ("element_implicitly_closed",
      occ (closeSites Pkg02Markup06.start [] (Pkg02Markup06.tags [] c.fragment)) (·.o.at) ClosedBy),
   -- markup.warning.self-closing
   ("element_invalid_self_closing_tag", occ (elems (stOf u) c) (·.e.span) fun s =>
      Regular (ancOf (.element s.e)) s.v.ancestors ∧ s.e.ending = .selfClosing ∧ NotSelfClosable s.e.name),
   -- legacy.on.deprecated
   ("event_directive_deprecated", occ (dirs (stOf u) c) (·.2.span) fun p =>
      runes ∧ Host p.1.v.ancestors p.1.e ∧ p.2.kind = .on),
   -- legacy.props.unused
   ("export_let_unused", occ (propPlaces u c) id fun s => ¬ runes ∧
      ∃ b, Pkg91AnnexBLegacy03.DeclaredProp c b ∧ b.span = s ∧ ¬ Pkg91AnnexBLegacy03.PropUsed u c b),
   -- markup.ignore.legacy-code
   ("legacy_code", occ (words (evals u js c)) (·.1) fun p => (u.ctx c).runes = true ∧ WordHas .legacy_code p.2),
   -- legacy.api.creation-warning
   ("legacy_component_creation", occ (nodesL (u.groups.flatMap (·.roots))) newSpan fun e =>
      ∃ n isp args s esp, e = .node "ExpressionStatement" [.new (.ident n isp) args s] esp ∧
      hasTargetKey u.side.objects args = true ∧
      ∃ ro ∈ (u.ctx c).refs, ro.ref.span = isp ∧ ∃ b, ro.binding = some b ∧
        isDefaultSvelteBinding (u.ctx c).c b = true),
   -- html.placement.ssr-warning
   ("node_invalid_placement_ssr", occ (placed (stOf u) c) (·.1.e.span) fun p =>
      Regular (ancOf (.element p.1.e)) p.1.v.ancestors ∧
      ∃ ns a, ns.length = p.2 ∧ Pkg02Markup06.Reach p.1.v.ancestors ns true a ∧ Violates p.1.e.name ns a),
   -- state.warn.non-reactive-update
   ("non_reactive_update", occ p.decls (·.sp) fun d =>
      (u.ctx c).runes = true ∧ PlainDecl S d ∧ Reassigned S d.sp ∧ TemplateRead S d.sp),
   -- options.element.accessors-runes
   ("options_deprecated_accessors", occ (c.options.head?.toList.flatMap XCtx.plainAttrs) (·.span) fun a =>
      runes ∧ a.name = "accessors"),
   -- options.element.immutable-runes
   ("options_deprecated_immutable", occ (c.options.head?.toList.flatMap XCtx.plainAttrs) (·.span) fun a =>
      runes ∧ a.name = "immutable"),
   -- state.perf.inline-class
   ("perf_avoid_inline_class", occ (deepNodes S) (·.2.1.span) fun q =>
      (∃ n sup ms cs args s, q.2.1 = .new (.cls false n sup ms cs) args s) ∧ 0 < q.2.2),
   -- state.perf.nested-class
   ("perf_avoid_nested_class", occ (deepNodes S) (·.2.1.span) fun q =>
      (∃ n sup ms s, q.2.1 = .cls true n sup ms s) ∧
      ((q.1.place ≠ .moduleScript ∧ 1 < q.2.2) ∨ (q.1.place = .moduleScript ∧ 0 < q.2.2))),
   -- legacy.reactive.invalid-placement
   ("reactive_declaration_invalid_placement", occ (placedNodes S) (·.2.1.span) fun q =>
      (u.ctx c).runes = false ∧ (∃ b s, q.2.1 = .labeled true b s) ∧
      ¬ (q.1.place = .instanceScript ∧ q.2.2 = [])),
   -- legacy.reactive.module-dependency
   ("reactive_declaration_module_script_dependency", occ (reactiveRefs u c) (·.2.ref.span) fun q => ¬ runes ∧
      ∃ b, q.2.binding = some b ∧ b.scope = .module ∧
        (Pkg91AnnexBLegacy03.AssignedByExpr u c b ∨ Pkg01SourceText03.BoundIn u c b)),
   -- source.script.context-deprecated
   ("script_context_deprecated", occ ((moduleScript c).toList.flatMap (·.attributes)) (·.span) fun a =>
      runes ∧ a.name = "context"),
   -- source.script.unknown-attribute
   ("script_unknown_attribute", occ (c.scripts.flatMap (·.attributes)) (·.span) fun a =>
      a.name ∉ ["context", "generics", "lang", "module"] ∧
      a.name ∉ ["server", "client", "worker", "test", "default"]),
   -- legacy.slot.deprecated
   ("slot_element_deprecated", occ (elems (stOf u) c) (·.e.span) fun s => runes ∧
      ¬ Pkg91AnnexBLegacy02.CustomElement syn (CheckOptions.ofCompile u.compileOptions) c ∧
      ∃ around, s.v.ancestors = around.map Pkg91AnnexBLegacy02.ancOf ∧ Pkg91AnnexBLegacy02.SlotElement around s.e),
   -- state.warn.referenced-locally, derived.referenced-locally, props.warn.referenced-locally
   ("state_referenced_locally", occ (reads S) (·.2.sp) (LocalRead S)),
   -- store.sub.rune-conflict
   ("store_rune_conflict", occ ((stores u c).refs.map (·.ref.span)).eraseDups id fun s =>
      ∃ r, Pkg03Scoping04.Sub (stores u c) r ∧ r.ref.span = s ∧ isBaseRuneName r.name = true ∧
      (∃ b, Pkg03Scoping04.topDecl (stores u c).st (stores u c).c r.name = some b) ∧
      (Pkg03Scoping04.CalleeAt u.groups s ∨ Pkg03Scoping04.ArgumentAt u.groups s) ∧
      ¬ Pkg03Scoping04.RunesOff (stores u c).syn (stores u c).opts (stores u c).c),
   -- legacy.component.deprecated
   ("svelte_component_deprecated", occ (elems (stOf u) c) (·.e.span) fun s =>
      runes ∧ s.e.form = .special .component),
   -- svelte-element.invalid-this-warning
   ("svelte_element_invalid_this", occ (elems (stOf u) c) (·.e.span) fun s => s.e.form = .special .element ∧
      ∃ t, ThisAttribute s.e t ∧ t.value ≠ .boolean ∧ ¬ Pkg14ElementDirectives01.SingleExpression t.value),
   -- legacy.self.deprecated
   ("svelte_self_deprecated", occ (elems (stOf u) c) (·.e.span) fun s => runes ∧ s.e.form = .special .self),
   -- markup.ignore.unknown-code
   ("unknown_code", occ (words (evals u js c)) (·.1) fun p => (u.ctx c).runes = true ∧ WordHas .unknown_code p.2)]

/-- **Every rule reports exactly the occurrences of its clause**, with their multiplicity. -/
theorem table_eq (h : wellFormed u c = true) : table u js c = clauses u js c := by
  unfold wellFormed at h
  rw [Bool.and_eq_true] at h
  have hp := Pkg04State03.Source.ok.prog h.1
  unfold table clauses
  dsimp only
  rw [avoidIs_eq, globalEvent_eq, illegalColon_eq, propertyName_eq, quoted_eq, bidi_eq, bindRest_eq, blockEmpty_eq,
    lowercase_eq, customProps_eq, implicitlyClosed_eq, selfClosing_eq, onDeprecated_eq, unusedExport_eq,
    wordHits_eq, wordHits_eq, creation_eq, placementSsr_eq, nonReactive_eq _ _ hp, optionsAttribute_eq,
    optionsAttribute_eq, inlineClass_eq, nestedClass_eq, misplacedLabel_eq, moduleDependency_eq _ _ h.2,
    scriptContext_eq, scriptAttribute_eq, slotDeprecated_eq, referencedLocally_eq _ hp, storeConflict_eq,
    specialDeprecated_eq, specialDeprecated_eq, invalidThis_eq]

/-- The result of ComponentRendererModule (sec-componentrenderermodule). -/
abbrev renderer : RendererModule := rendererModule (uSyn u.groups u.syntax) u.renderer c

/-- The accessibility codes (sec-a11y-diagnostics). -/
def a11yCodes : List A11yCode :=
  [.a11y_accesskey, .a11y_aria_activedescendant_has_tabindex, .a11y_aria_attributes,
   .a11y_autocomplete_valid, .a11y_autofocus, .a11y_click_events_have_key_events,
   .a11y_consider_explicit_label, .a11y_distracting_elements, .a11y_figcaption_index,
   .a11y_figcaption_parent, .a11y_hidden, .a11y_img_redundant_alt, .a11y_incorrect_aria_attribute_type,
   .a11y_incorrect_aria_attribute_type_boolean, .a11y_incorrect_aria_attribute_type_id,
   .a11y_incorrect_aria_attribute_type_idlist, .a11y_incorrect_aria_attribute_type_integer,
   .a11y_incorrect_aria_attribute_type_token, .a11y_incorrect_aria_attribute_type_tokenlist,
   .a11y_incorrect_aria_attribute_type_tristate, .a11y_interactive_supports_focus, .a11y_invalid_attribute,
   .a11y_label_has_associated_control, .a11y_media_has_caption, .a11y_misplaced_role,
   .a11y_misplaced_scope, .a11y_missing_attribute, .a11y_missing_content,
   .a11y_mouse_events_have_key_events, .a11y_no_abstract_role,
   .a11y_no_interactive_element_to_noninteractive_role, .a11y_no_noninteractive_element_interactions,
   .a11y_no_noninteractive_element_to_interactive_role, .a11y_no_noninteractive_tabindex,
   .a11y_no_redundant_roles, .a11y_no_static_element_interactions, .a11y_positive_tabindex,
   .a11y_role_has_required_aria_props, .a11y_role_supports_aria_props,
   .a11y_role_supports_aria_props_implicit, .a11y_unknown_aria_attribute, .a11y_unknown_role]

/-- The accessibility code with a name. -/
def a11yNamed (k : String) : Option A11yCode := a11yCodes.find? fun a => decide (a.name = k)

/-- The warnings of the executable before suppression. -/
def raw : List Warning :=
  unfoldTable (table u js c) ++ (a11yHits (renderer u c) u.text.toJsText c).map fun p => (p.1.name, p.2)

/-- **The occurrences of the conditions of a code in a component** (conformance.compiler.warnings): those of its
    row in `clauses`, or those of the accessibility clause (`a11yOcc`). -/
noncomputable def occurrences (k : String) : List Span :=
  lookupAll k (clauses u js c) ++
    match a11yNamed k with
    | some a => a11yOcc (renderer u c) u.text.toJsText c a
    | none => []

theorem a11yNamed_name (a : A11yCode) : a11yNamed a.name = some a := by
  cases a <;> decide +kernel

theorem a11yNamed_iff {k : String} {a : A11yCode} : a11yNamed k = some a ↔ a.name = k := by
  constructor
  · intro h; simpa using List.find?_some h
  · rintro rfl; exact a11yNamed_name a

/-- Each occurrence of the condition of an accessibility code is computed once. -/
theorem a11y_times (k : String) (s : Span) (ren : RendererModule) (orc : JsText) :
    times (k, s) ((a11yHits ren orc c).map fun p => (p.1.name, p.2)) =
      times s (match a11yNamed k with | some a => a11yOcc ren orc c a | none => []) := by
  unfold times
  rw [List.countP_map]
  cases h : a11yNamed k with
  | some a =>
    rw [← a11yHits_count]
    congr 1
    funext p
    have hk := a11yNamed_iff.mp h
    obtain ⟨b, sp⟩ := p
    simp only [Function.comp, Prod.mk.injEq, decide_eq_decide]
    refine and_congr_left' ⟨fun h' => ?_, fun h' => by rw [h', hk]⟩
    rw [← Option.some.injEq, ← h, ← h', a11yNamed_name]
  | none =>
    simp only [List.countP_nil, List.countP_eq_zero, Function.comp, Prod.mk.injEq, decide_eq_true_eq]
    rintro ⟨b, sp⟩ _ ⟨h', _⟩
    simp only at h'
    rw [← h', a11yNamed_name] at h; cases h

/-- **Before suppression, every warning of the document is computed once for each occurrence of its
    condition, and no other** (conformance.compiler.warnings): for every code and every place. -/
theorem raw_times (h : wellFormed u c = true) (k : String) (s : Span) :
    times (k, s) (raw u js c) = times s (occurrences u js c k) := by
  unfold raw occurrences
  rw [times_append, times_append, unfoldTable_times, table_eq u js c h, a11y_times]

theorem lookupAll_code {k : String} {s : Span} {t : List (String × List Span)} (h : s ∈ lookupAll k t) :
    k ∈ t.map (·.1) := by
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
  split at h
  · rename_i hk; exact List.mem_map.mpr ⟨r, hr, hk⟩
  · cases h

/-- The codes of `clauses`. -/
def clauseCodes : List String :=
  ["attribute_avoid_is", "attribute_global_event_reference", "attribute_illegal_colon",
   "attribute_invalid_property_name", "attribute_quoted", "bidirectional_control_characters",
   "bind_invalid_each_rest", "block_empty", "component_name_lowercase", "custom_element_props_identifier",
   "element_implicitly_closed", "element_invalid_self_closing_tag", "event_directive_deprecated",
   "export_let_unused", "legacy_code", "legacy_component_creation", "node_invalid_placement_ssr",
   "non_reactive_update", "options_deprecated_accessors", "options_deprecated_immutable",
   "perf_avoid_inline_class", "perf_avoid_nested_class", "reactive_declaration_invalid_placement",
   "reactive_declaration_module_script_dependency", "script_context_deprecated", "script_unknown_attribute",
   "slot_element_deprecated", "state_referenced_locally", "store_rune_conflict", "svelte_component_deprecated",
   "svelte_element_invalid_this", "svelte_self_deprecated", "unknown_code"]

theorem clauses_codes : (clauses u js c).map (·.1) = clauseCodes := rfl

variable {u js c}

/-- `svelte-ignore` comments know every compile warning code. -/
theorem known_code : ∀ k ∈ Pkg00Front08.compileWarnings, k ∈ warningCodes := by decide +kernel

/-- Every code with an occurrence is a compile warning code of the document (Annex C). -/
theorem occurrences_code {k : String} {s : Span} (h : s ∈ occurrences u js c k) : k ∈ Pkg00Front08.compileWarnings := by
  unfold occurrences at h
  rw [List.mem_append] at h
  rcases h with h | h
  · have h' := lookupAll_code h
    rw [clauses_codes] at h'
    exact (by decide +kernel : ∀ k ∈ clauseCodes, k ∈ Pkg00Front08.compileWarnings) k h'
  · split at h
    · rename_i a ha
      rw [← a11yNamed_iff.mp ha]
      cases a <;> decide +kernel
    · cases h

end component

/-! ## Which of them are reported -/

section kept
variable (u : UInput) (js : JsFacts) (c : Component)

/-- The codes of the warnings that a component with a custom renderer does not cause
    (renderer.static.no-placement, renderer.static.no-self-closing-warning,
    renderer.static.no-attribute-name-warnings). -/
def relaxedCodes : List String :=
  ["node_invalid_placement_ssr", "element_invalid_self_closing_tag", "attribute_invalid_property_name",
   "attribute_avoid_is"]

/-- The codes of the warnings of the parser (markup.ignore.parse-warnings). -/
def parserCodes : List String :=
  ["element_implicitly_closed", "svelte_element_invalid_this", "script_unknown_attribute"]

/-- The renderer of the component is a module (sec-componentrenderermodule). -/
def Custom : Prop := ∃ m, renderer u c = .module m

/-- **A warning that the document requires**, given an occurrence of its condition: the component has no
    custom renderer or the warning is not relaxed for one, and no `svelte-ignore` comment suppresses it
    (`Suppressed`, sec-svelte-ignore-scope), which has no effect on the warnings of the parser. -/
def Kept (k : String) (s : Span) : Prop :=
  ¬ (Custom u c ∧ k ∈ relaxedCodes) ∧ (k ∈ parserCodes ∨ ¬ Suppressed u js c k s)

/-- The test of the executable for `Kept`. -/
def kept (w : Warning) : Bool :=
  !((match renderer u c with | .module _ => true | _ => false) && relaxedCodes.contains w.1) &&
    (parserCodes.contains w.1 || !suppressedB u js c w.1 w.2)

theorem kept_iff {k : String} (hk : k ∈ warningCodes) (s : Span) :
    kept u js c (k, s) = true ↔ Kept u js c k s := by
  have hc : (match renderer u c with | .module _ => true | _ => false) = true ↔ Custom u c := by
    unfold Custom; cases renderer u c <;> simp
  unfold kept Kept
  dsimp only
  rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, hc, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, suppressedB_iff _ _ _ hk, List.contains_iff_mem, List.contains_iff_mem]

end kept

/-! ## Svelte modules -/

section modul
variable (side : SideTable) (roots : List Es) (src : Array Char) (js : JsFacts)

/-- The module as a source (sec-svelte-modules). -/
def sourceM : Pkg04State03.Source := Pkg04State03.moduleSource (roots.map Pkg05DerivedEffects01.erase)

/-- The evaluations of SvelteIgnoreCodes for the comments of a module. -/
def evalsM : List (String × Span) :=
  (js.comments.filter (Pkg02Markup05.evaluatedB src js)).map fun k => (k.data, k.span)

/-- What the executable computes for a module. -/
def tableM : List (String × List Span) :=
  let S := sourceM roots
  [("bidirectional_control_characters", bidiM js),
   ("legacy_code", wordHits true (evalsM src js) .legacy_code),
   ("legacy_component_creation", creationM side roots),
   ("perf_avoid_inline_class", inlineClass S),
   ("perf_avoid_nested_class", nestedClass S),
   ("state_referenced_locally", referencedLocally S),
   ("unknown_code", wordHits true (evalsM src js) .unknown_code)]

/-- **The clauses that require a compile warning about a Svelte module** (as `clauses`). -/
noncomputable def clausesM : List (String × List Span) :=
  let S := sourceM roots
  [ -- text.warning.bidi-js
   ("bidirectional_control_characters", occ js.literals (·.span) fun l =>
      (l.kind = .string ∨ l.kind = .template) ∧ Pkg02Markup05.HasBidi l.value),
   -- markup.ignore.legacy-code
   ("legacy_code", occ (words (evalsM src js)) (·.1) fun p => WordHas .legacy_code p.2),
   -- legacy.api.creation-warning
   ("legacy_component_creation", occ (nodesL roots) newSpan fun e =>
      ∃ n isp args s esp, e = .node "ExpressionStatement" [.new (.ident n isp) args s] esp ∧
      hasTargetKey side.objects args = true ∧
      ∃ x d, (refs (analyze roots)).find? (fun x => x.sp == isp) = some x ∧
        x.resolved (decls (analyze roots)) = some d ∧ isDefaultSvelteImport side roots d = true),
   -- state.perf.inline-class
   ("perf_avoid_inline_class", occ (deepNodes S) (·.2.1.span) fun q =>
      (∃ n sup ms cs args s, q.2.1 = .new (.cls false n sup ms cs) args s) ∧ 0 < q.2.2),
   -- state.perf.nested-class
   ("perf_avoid_nested_class", occ (deepNodes S) (·.2.1.span) fun q =>
      (∃ n sup ms s, q.2.1 = .cls true n sup ms s) ∧
      ((q.1.place ≠ .moduleScript ∧ 1 < q.2.2) ∨ (q.1.place = .moduleScript ∧ 0 < q.2.2))),
   -- state.warn.referenced-locally, derived.referenced-locally
   ("state_referenced_locally", occ (reads S) (·.2.sp) (LocalRead S)),
   -- markup.ignore.unknown-code
   ("unknown_code", occ (words (evalsM src js)) (·.1) fun p => WordHas .unknown_code p.2)]

theorem tableM_eq (h : (sourceM roots).ok = true) : tableM side roots src js = clausesM side roots src js := by
  unfold tableM clausesM
  dsimp only
  rw [bidiM_eq, wordHits_eq, wordHits_eq, creationM_eq, inlineClass_eq, nestedClass_eq,
    referencedLocally_eq _ (Pkg04State03.Source.ok.prog h)]
  simp only [true_and]

/-- The occurrences of the conditions of a code in a module (conformance.compiler.warnings). -/
noncomputable def occurrencesM (k : String) : List Span := lookupAll k (clausesM side roots src js)

/-- As `raw_times`, for a module. -/
theorem rawM_times (h : (sourceM roots).ok = true) (k : String) (s : Span) :
    times (k, s) (unfoldTable (tableM side roots src js)) = times s (occurrencesM side roots src js k) := by
  rw [unfoldTable_times, tableM_eq _ _ _ _ h]; rfl

theorem occurrencesM_code {side : SideTable} {roots : List Es} {src : Array Char} {js : JsFacts} {k : String}
    {s : Span} (h : s ∈ occurrencesM side roots src js k) : k ∈ Pkg00Front08.compileWarnings := by
  have h' := lookupAll_code h
  exact (by decide +kernel : ∀ k ∈ ["bidirectional_control_characters", "legacy_code", "legacy_component_creation",
    "perf_avoid_inline_class", "perf_avoid_nested_class", "state_referenced_locally", "unknown_code"],
    k ∈ Pkg00Front08.compileWarnings) k h'

end modul

end SvelteStatic.Pkg00Front13
