/-
  Annex D.3 (SvelteStatic), package 01-source-text-09: which rules of `check` can report the four
  codes of the attributes of `<svelte:options>` (sec-svelte-options-early-errors).

  `watched` marks these codes and `Clean l` says that no diagnostic of `l` has one of them. Every
  group of rules of `Ctx.base` except `Ctx.checkOptionsElement` is clean, so `mem_check_iff` holds
  for all of `check`. The method is that of `Pkg16SpecialElements01Clean.lean`.
-/
import SvelteStatic.RuleTheorems

namespace SvelteStatic.Pkg01SourceText09

open SvelteCore

/-- The codes of options.element.attribute-kind, options.element.unknown-attribute,
    options.element.tag, and of the four rules for values (options.element.boolean,
    options.element.namespace-value, options.element.css-value,
    options.element.custom-renderer-value). -/
def watched : Code → Bool
  | .svelte_options_invalid_attribute | .svelte_options_unknown_attribute
  | .svelte_options_deprecated_tag | .svelte_options_invalid_attribute_value => true
  | _ => false

/-- No diagnostic of `l` has a watched code. -/
def Clean (l : List Diagnostic) : Prop := ∀ d ∈ l, watched d.code = false

/-- An optional diagnostic does not have a watched code. -/
def CleanO (o : Option Diagnostic) : Prop := ∀ d, o = some d → watched d.code = false

theorem clean_nil : Clean [] := fun _ h => by cases h

theorem clean_cons {d : Diagnostic} {l : List Diagnostic} (h : watched d.code = false)
    (hl : Clean l) : Clean (d :: l) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hl e he

theorem clean_append {l l' : List Diagnostic} (h : Clean l) (h' : Clean l') : Clean (l ++ l') := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h d hd
  · exact h' d hd

theorem clean_flatMap {α : Type} {l : List α} {f : α → List Diagnostic}
    (h : ∀ a, Clean (f a)) : Clean (l.flatMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hd
  exact h a d ha

theorem clean_map {α : Type} {l : List α} {f : α → Diagnostic}
    (h : ∀ a, watched (f a).code = false) : Clean (l.map f) := by
  intro d hd
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
  exact h a

theorem clean_filterMap {α : Type} {l : List α} {f : α → Option Diagnostic}
    (h : ∀ a, CleanO (f a)) : Clean (l.filterMap f) := by
  intro d hd
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hd
  exact h a d ha

theorem clean_warn {ign : List String} {code : Code} {sp : Span} (h : watched code = false) :
    Clean (Ctx.warn ign code sp) := by
  unfold Ctx.warn
  split
  · exact clean_nil
  · exact clean_cons h clean_nil

theorem cleanO_none : CleanO none := fun _ h => by cases h

theorem cleanO_some {d : Diagnostic} (h : watched d.code = false) : CleanO (some d) := by
  intro e he; cases he; exact h

/-- A code computed by a function that never gives a watched code. -/
def CleanC (o : Option Code) : Prop := ∀ c, o = some c → watched c = false

theorem cleanO_map {o : Option Code} {sp : Span} (h : CleanC o) :
    CleanO (o.map (fun c => diag c sp)) := by
  intro d hd
  cases o with
  | none => cases hd
  | some c => cases hd; exact h c rfl

theorem clean_toList_map {o : Option Code} {sp : Span} (h : CleanC o) :
    Clean (o.toList.map (fun c => diag c sp)) := by
  intro d hd
  cases o with
  | none => cases hd
  | some c =>
    simp only [Option.toList, List.map_cons, List.map_nil, List.mem_singleton] at hd
    subst hd; exact h c rfl

theorem cleanC_none : CleanC none := fun _ h => by cases h
theorem cleanC_some {c : Code} (h : watched c = false) : CleanC (some c) := by
  intro e he; cases he; exact h

theorem cleanO_bind {α : Type} {o : Option α} {f : α → Option Diagnostic}
    (h : ∀ a, CleanO (f a)) : CleanO (o.bind f) := by
  intro d hd
  cases o with
  | none => cases hd
  | some a => exact h a d hd

/-- Decides `Clean` by the structure of the list: every diagnostic in it is written with its code. -/
syntax "clean0109" : tactic
macro_rules
  | `(tactic| clean0109) => `(tactic| repeat' (first
      | assumption
      | with_reducible exact clean_nil
      | with_reducible exact cleanO_none
      | with_reducible exact cleanC_none
      | with_reducible exact clean_warn rfl
      | with_reducible exact cleanO_some rfl
      | with_reducible exact cleanC_some rfl
      | with_reducible exact clean_map (fun _ => rfl)
      | with_reducible refine clean_append ?_ ?_
      | with_reducible refine clean_cons rfl ?_
      | with_reducible refine clean_flatMap (fun _ => ?_)
      | with_reducible refine clean_filterMap (fun _ => ?_)
      | with_reducible refine clean_toList_map ?_
      | with_reducible refine cleanO_map ?_
      | with_reducible refine cleanO_bind (fun _ => ?_)
      | split
      | dsimp only))

variable (x : Ctx)

/-! ## The groups of rules other than those of the elements of the template and of the whole component -/

theorem clean_checkDuplicates : Clean x.checkDuplicates := by unfold Ctx.checkDuplicates; clean0109

theorem cleanC_checkDeclaredName (f : DeclForm) (n : String) :
    CleanC (Ctx.checkDeclaredName f n) := by unfold Ctx.checkDeclaredName; clean0109

theorem clean_checkDollarNames : Clean x.checkDollarNames := by
  have h := cleanC_checkDeclaredName
  unfold Ctx.checkDollarNames; clean0109
  all_goals exact h _ _

theorem clean_checkGlobalRefs : Clean x.checkGlobalRefs := by unfold Ctx.checkGlobalRefs; clean0109
theorem clean_checkArguments : Clean x.checkArguments := by unfold Ctx.checkArguments; clean0109
theorem clean_storeDiags (n : String) : Clean (x.storeDiags n) := by unfold Ctx.storeDiags; clean0109

theorem clean_checkStores : Clean x.checkStores := by
  unfold Ctx.checkStores; exact clean_flatMap (clean_storeDiags x)

theorem clean_checkDollarSnippets : Clean x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets; clean0109

theorem clean_checkImportsExports : Clean x.checkImportsExports := by
  unfold Ctx.checkImportsExports; clean0109

theorem clean_checkMode : Clean x.checkMode := by unfold Ctx.checkMode; clean0109

theorem cleanC_assignCode (b : Bool) (bd : Binding) : CleanC (x.assignCode b bd) := by
  unfold Ctx.assignCode; cases b <;> clean0109

theorem clean_checkBinds : Clean x.checkBinds := by
  have h := cleanC_assignCode x
  unfold Ctx.checkBinds; clean0109
  all_goals exact h _ _

theorem clean_checkAwait : Clean x.checkAwait := by unfold Ctx.checkAwait; clean0109

theorem cleanC_placementCode (f : FragOcc) (r : Rune) (p : RefParent) :
    CleanC (x.placementCode f r p) := by unfold Ctx.placementCode; clean0109

theorem clean_callDiags (r : RefOcc) (s : RefSite) (n : String) (sp : List Bool) (aw : Bool)
    (rest : List RefStep) : Clean (x.callDiags r s n sp aw rest) := by
  have h := cleanC_placementCode x
  unfold Ctx.callDiags; clean0109
  all_goals exact h _ _ _

theorem clean_walk (r : RefOcc) (s : RefSite) (sp : Span) :
    ∀ (steps : List RefStep) (n : String), Clean (Ctx.runeDiags.walk x r s sp n steps)
  | [], n => by unfold Ctx.runeDiags.walk; clean0109
  | .computed :: _, n => by unfold Ctx.runeDiags.walk; clean0109
  | .callee .. :: _, n => by unfold Ctx.runeDiags.walk; exact clean_callDiags x _ _ _ _ _ _
  | .member p :: rest, n => by
    have ih := clean_walk r s sp rest
    unfold Ctx.runeDiags.walk
    clean0109
    all_goals exact ih _

theorem clean_checkRunes : Clean x.checkRunes := by
  have h : ∀ r, Clean (x.runeDiags r) := fun r => clean_walk x _ _ _ _ _
  unfold Ctx.checkRunes; clean0109
  all_goals exact h _

theorem clean_checkProps : Clean x.checkProps := by
  unfold Ctx.checkProps
  split
  · exact clean_nil
  · dsimp only
    refine clean_append ?_ (by clean0109)
    intro d hd
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hd
    obtain ⟨dc, _, rfl⟩ := List.mem_map.mp hp
    revert h
    suffices Clean _ from this d
    split <;> clean0109

theorem clean_checkAssignments : Clean x.checkAssignments := by
  have h := cleanC_assignCode x
  unfold Ctx.checkAssignments; clean0109
  all_goals exact h _ _

theorem clean_checkScriptWarnings : Clean x.checkScriptWarnings := by
  unfold Ctx.checkScriptWarnings; clean0109

theorem clean_checkNonReactive : Clean x.checkNonReactive := by
  unfold Ctx.checkNonReactive; clean0109

theorem clean_checkLegacy : Clean x.checkLegacy := by unfold Ctx.checkLegacy; clean0109

theorem clean_checkAttributeDuplicates : Clean x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates; clean0109

/-! ## The rules of one element that are not those of this package -/

theorem clean_directiveDiags (e : Element) : Clean (Ctx.directiveDiags e) := by
  unfold Ctx.directiveDiags; clean0109

theorem clean_dups : ∀ (l : List (String × Span)) (seen : List String),
    Clean (Ctx.legacyElementDiags.dups l seen)
  | [], _ => by unfold Ctx.legacyElementDiags.dups; clean0109
  | (t, s) :: rest, seen => by
    have ih := clean_dups rest
    unfold Ctx.legacyElementDiags.dups; clean0109
    all_goals exact ih _

theorem clean_legacyElementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.legacyElementDiags v ign e) := by
  have h := clean_dups
  unfold Ctx.legacyElementDiags; clean0109
  all_goals exact h _ _

theorem clean_elementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.elementDiags v ign e) := by
  have h1 := clean_directiveDiags e
  have h2 := clean_legacyElementDiags x v ign e
  unfold Ctx.elementDiags; clean0109

theorem clean_checkComponentWide : Clean x.checkComponentWide := by
  unfold Ctx.checkComponentWide; clean0109

theorem clean_checkTemplate : Clean x.checkTemplate := by
  have h := clean_elementDiags x
  have hc := clean_checkComponentWide x
  unfold Ctx.checkTemplate Ctx.fragmentDiags; clean0109
  all_goals exact h _ _ _

/-! ## From the rules to `check` -/

/-- Of the groups of rules (`Ctx.base`), only the rules of `<svelte:options>` give a watched code. -/
theorem mem_base_iff (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.base ↔ d ∈ x.checkOptionsElement := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  simp only [Ctx.base, List.mem_append]
  constructor
  · intro h
    rcases h with (((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
      h) | h) | h) | h) | h) | h
    · exact (no (clean_checkDuplicates x) h).elim
    · exact (no (clean_checkDollarNames x) h).elim
    · exact (no (clean_checkGlobalRefs x) h).elim
    · exact (no (clean_checkArguments x) h).elim
    · exact (no (clean_checkStores x) h).elim
    · exact (no (clean_checkDollarSnippets x) h).elim
    · exact (no (clean_checkImportsExports x) h).elim
    · exact (no (clean_checkMode x) h).elim
    · exact (no (clean_checkBinds x) h).elim
    · exact (no (clean_checkAwait x) h).elim
    · exact (no (clean_checkRunes x) h).elim
    · exact (no (clean_checkProps x) h).elim
    · exact (no (clean_checkAssignments x) h).elim
    · exact (no (clean_checkTemplate x) h).elim
    · exact (no (clean_checkScriptWarnings x) h).elim
    · exact (no (clean_checkNonReactive x) h).elim
    · exact (no (clean_checkLegacy x) h).elim
    · exact (no (clean_checkAttributeDuplicates x) h).elim
    · exact h
  · intro h; exact .inr h

theorem severity_of_watched {d : Diagnostic} (hw : watched d.code = true) :
    d.severity = .error := by
  unfold Diagnostic.severity
  cases h : d.code <;> rw [h] at hw <;> first | rfl | (cases hw; done)

/-- **The four codes of the attributes of `<svelte:options>`** (sec-svelte-options-early-errors):
    `check` reports one of them exactly where the rules of `<svelte:options>` do, whatever the
    rest of the component is. -/
theorem mem_check_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ check syn st o c ↔ d ∈ (mkCtx syn st o c).checkOptionsElement := by
  have hs := severity_of_watched hw
  have h : d ∈ check syn st o c ↔
      d ∈ (mkCtx syn st o c).base ∨ d ∈ (mkCtx syn st o c).checkClassNames := by
    simp [check, suppressed_error _ d hs]
  rw [h, mem_base_iff _ d hw]
  refine ⟨fun h => h.elim id fun h => ?_, .inl⟩
  unfold Ctx.checkClassNames at h
  obtain ⟨r, -, h⟩ := List.mem_flatMap.mp h
  unfold Ctx.classNameDiags at h
  dsimp only at h
  split at h
  · simp only [List.mem_singleton] at h
    subst h; cases hw
  · have h := (List.mem_filter.mp h).1
    rw [mem_base_iff _ d hw] at h
    exact h

end SvelteStatic.Pkg01SourceText09
