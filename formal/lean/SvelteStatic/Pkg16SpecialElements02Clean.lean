/-
  Annex D.3 (SvelteStatic), package 16-special-elements-02: which rules of `check` can report the
  codes for the start tags of `svelte:window`, `svelte:document`, `svelte:body`, `svelte:head`,
  `svelte:element` and `svelte:boundary`, and for title elements.

  `watched` marks these codes. `Clean l` says that no diagnostic of `l` has one of them. Every group
  of rules of `Ctx.base` other than the rules of the elements of the template (`Ctx.elementDiags`)
  is clean, so that the "only if" halves of the theorems of `Pkg16SpecialElements02.lean` hold for
  all of `check`.
-/
import SvelteStatic.RuleTheorems

namespace SvelteStatic.Pkg16SpecialElements02

open SvelteCore

/-- The codes of sec-svelte-window-early-errors, sec-svelte-document-early-errors,
    sec-svelte-body-early-errors, sec-svelte-head-early-errors, sec-svelte-head-title,
    sec-svelte-element-early-errors, sec-svelte-element-warnings and
    sec-svelte-boundary-early-errors that depend on the start tag of one element, and
    `title_invalid_content`. -/
def watched : Code → Bool
  | .illegal_element_attribute | .svelte_body_illegal_attribute | .svelte_head_illegal_attribute
  | .title_illegal_attribute | .title_invalid_content | .svelte_element_missing_this
  | .svelte_element_invalid_this | .svelte_boundary_invalid_attribute
  | .svelte_boundary_invalid_attribute_value => true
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
syntax "clean1602" : tactic
macro_rules
  | `(tactic| clean1602) => `(tactic| repeat' (first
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

/-! ## The groups of rules other than those of the elements of the template -/

theorem clean_checkComponentWide : Clean x.checkComponentWide := by
  unfold Ctx.checkComponentWide; clean1602

theorem clean_checkDuplicates : Clean x.checkDuplicates := by unfold Ctx.checkDuplicates; clean1602

theorem cleanC_checkDeclaredName (f : DeclForm) (n : String) :
    CleanC (Ctx.checkDeclaredName f n) := by unfold Ctx.checkDeclaredName; clean1602

theorem clean_checkDollarNames : Clean x.checkDollarNames := by
  have h := cleanC_checkDeclaredName
  unfold Ctx.checkDollarNames; clean1602
  all_goals exact h _ _

theorem clean_checkGlobalRefs : Clean x.checkGlobalRefs := by unfold Ctx.checkGlobalRefs; clean1602
theorem clean_checkArguments : Clean x.checkArguments := by unfold Ctx.checkArguments; clean1602
theorem clean_storeDiags (n : String) : Clean (x.storeDiags n) := by unfold Ctx.storeDiags; clean1602

theorem clean_checkStores : Clean x.checkStores := by
  unfold Ctx.checkStores; exact clean_flatMap (clean_storeDiags x)

theorem clean_checkDollarSnippets : Clean x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets; clean1602

theorem clean_checkImportsExports : Clean x.checkImportsExports := by
  unfold Ctx.checkImportsExports; clean1602

theorem clean_checkMode : Clean x.checkMode := by unfold Ctx.checkMode; clean1602

theorem cleanC_assignCode (b : Bool) (bd : Binding) : CleanC (x.assignCode b bd) := by
  unfold Ctx.assignCode; cases b <;> clean1602

theorem clean_checkBinds : Clean x.checkBinds := by
  have h := cleanC_assignCode x
  unfold Ctx.checkBinds; clean1602
  all_goals exact h _ _

theorem clean_checkAwait : Clean x.checkAwait := by unfold Ctx.checkAwait; clean1602

theorem cleanC_placementCode (f : FragOcc) (r : Rune) (p : RefParent) :
    CleanC (x.placementCode f r p) := by unfold Ctx.placementCode; clean1602

theorem clean_callDiags (r : RefOcc) (s : RefSite) (n : String) (sp : List Bool) (aw : Bool)
    (rest : List RefStep) : Clean (x.callDiags r s n sp aw rest) := by
  have h := cleanC_placementCode x
  unfold Ctx.callDiags; clean1602
  all_goals exact h _ _ _

theorem clean_walk (r : RefOcc) (s : RefSite) (sp : Span) :
    ∀ (steps : List RefStep) (n : String), Clean (Ctx.runeDiags.walk x r s sp n steps)
  | [], n => by unfold Ctx.runeDiags.walk; clean1602
  | .computed :: _, n => by unfold Ctx.runeDiags.walk; clean1602
  | .callee .. :: _, n => by unfold Ctx.runeDiags.walk; exact clean_callDiags x _ _ _ _ _ _
  | .member p :: rest, n => by
    have ih := clean_walk r s sp rest
    unfold Ctx.runeDiags.walk
    clean1602
    all_goals exact ih _

theorem clean_checkRunes : Clean x.checkRunes := by
  have h : ∀ r, Clean (x.runeDiags r) := fun r => clean_walk x _ _ _ _ _
  unfold Ctx.checkRunes; clean1602
  all_goals exact h _

theorem clean_checkProps : Clean x.checkProps := by
  unfold Ctx.checkProps
  split
  · exact clean_nil
  · dsimp only
    refine clean_append ?_ (by clean1602)
    intro d hd
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hd
    obtain ⟨dc, _, rfl⟩ := List.mem_map.mp hp
    revert h
    suffices Clean _ from this d
    split <;> clean1602

theorem clean_checkAssignments : Clean x.checkAssignments := by
  have h := cleanC_assignCode x
  unfold Ctx.checkAssignments; clean1602
  all_goals exact h _ _

theorem clean_checkScriptWarnings : Clean x.checkScriptWarnings := by
  unfold Ctx.checkScriptWarnings; clean1602

theorem clean_checkNonReactive : Clean x.checkNonReactive := by
  unfold Ctx.checkNonReactive; clean1602

theorem clean_checkLegacy : Clean x.checkLegacy := by unfold Ctx.checkLegacy; clean1602

theorem clean_checkAttributeDuplicates : Clean x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates; clean1602

theorem clean_checkOptionsElement : Clean x.checkOptionsElement := by
  unfold Ctx.checkOptionsElement; clean1602

/-! ## The rules of one element that are not those of this package -/

theorem clean_directiveDiags (e : Element) : Clean (Ctx.directiveDiags e) := by
  unfold Ctx.directiveDiags; clean1602

theorem clean_dups : ∀ (l : List (String × Span)) (seen : List String),
    Clean (Ctx.legacyElementDiags.dups l seen)
  | [], _ => by unfold Ctx.legacyElementDiags.dups; clean1602
  | (t, s) :: rest, seen => by
    have ih := clean_dups rest
    unfold Ctx.legacyElementDiags.dups; clean1602
    all_goals exact ih _

theorem clean_legacyElementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.legacyElementDiags v ign e) := by
  have h := clean_dups
  unfold Ctx.legacyElementDiags; clean1602
  all_goals exact h _ _

end SvelteStatic.Pkg16SpecialElements02
