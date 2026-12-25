/-
  Annex D.3 (SvelteStatic), package 03-scoping-04: which rules of `check` can report the codes of
  sec-store-subscriptions-early-errors and sec-store-subscriptions-warnings
  (`store_invalid_scoped_subscription`, `store_invalid_subscription`, `store_rune_conflict`,
  `global_reference_invalid`). `Clean l` says that no diagnostic of `l` has one of them. Every
  group of rules of `Ctx.base` other than `checkGlobalRefs` and `checkStores` is clean
  (`mem_base_iff`). The method is the one of Pkg03Scoping01Clean.lean.
-/
import SvelteStatic.RuleTheorems
import SvelteStatic.Theorems

namespace SvelteStatic.Pkg03Scoping04.Clean

open SvelteCore

/-- The codes of ClassifyDollarReferences (sec-classifydollarreferences). -/
def watched : Code → Bool
  | .store_invalid_scoped_subscription | .store_invalid_subscription | .store_rune_conflict
  | .global_reference_invalid => true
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
syntax "clean" : tactic
macro_rules
  | `(tactic| clean) => `(tactic| repeat' (first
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

/-! ## The groups of rules other than the template -/

theorem cleanC_checkDeclaredName (f : DeclForm) (n : String) :
    CleanC (Ctx.checkDeclaredName f n) := by unfold Ctx.checkDeclaredName; clean

theorem clean_checkDollarNames : Clean x.checkDollarNames := by
  have h := cleanC_checkDeclaredName
  unfold Ctx.checkDollarNames; clean
  all_goals exact h _ _

theorem clean_checkDuplicates : Clean x.checkDuplicates := by unfold Ctx.checkDuplicates; clean
theorem clean_checkDollarSnippets : Clean x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets; clean

theorem clean_checkArguments : Clean x.checkArguments := by unfold Ctx.checkArguments; clean

theorem clean_checkImportsExports : Clean x.checkImportsExports := by
  unfold Ctx.checkImportsExports; clean

theorem clean_checkMode : Clean x.checkMode := by unfold Ctx.checkMode; clean

theorem cleanC_assignCode (b : Bool) (bd : Binding) : CleanC (x.assignCode b bd) := by
  unfold Ctx.assignCode; cases b <;> clean

theorem clean_checkBinds : Clean x.checkBinds := by
  have h := cleanC_assignCode x
  unfold Ctx.checkBinds; clean
  all_goals exact h _ _

theorem clean_checkAwait : Clean x.checkAwait := by unfold Ctx.checkAwait; clean

theorem cleanC_placementCode (f : FragOcc) (r : Rune) (p : RefParent) :
    CleanC (x.placementCode f r p) := by unfold Ctx.placementCode; clean

theorem clean_callDiags (r : RefOcc) (s : RefSite) (n : String) (sp : List Bool) (aw : Bool)
    (rest : List RefStep) : Clean (x.callDiags r s n sp aw rest) := by
  have h := cleanC_placementCode x
  unfold Ctx.callDiags; clean
  all_goals exact h _ _ _

theorem clean_walk (r : RefOcc) (s : RefSite) (sp : Span) :
    ∀ (steps : List RefStep) (n : String), Clean (Ctx.runeDiags.walk x r s sp n steps)
  | [], n => by unfold Ctx.runeDiags.walk; clean
  | .computed :: _, n => by unfold Ctx.runeDiags.walk; clean
  | .callee .. :: _, n => by unfold Ctx.runeDiags.walk; exact clean_callDiags x _ _ _ _ _ _
  | .member p :: rest, n => by
    have ih := clean_walk r s sp rest
    unfold Ctx.runeDiags.walk
    clean
    all_goals exact ih _

theorem clean_checkRunes : Clean x.checkRunes := by
  have h : ∀ r, Clean (x.runeDiags r) := fun r => clean_walk x _ _ _ _ _
  unfold Ctx.checkRunes; clean
  all_goals exact h _

theorem clean_checkProps : Clean x.checkProps := by
  unfold Ctx.checkProps
  split
  · exact clean_nil
  · dsimp only
    refine clean_append ?_ (by clean)
    intro d hd
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hd
    obtain ⟨dc, _, rfl⟩ := List.mem_map.mp hp
    revert h
    suffices Clean _ from this d
    split <;> clean

theorem clean_checkAssignments : Clean x.checkAssignments := by
  have h := cleanC_assignCode x
  unfold Ctx.checkAssignments; clean
  all_goals exact h _ _

theorem clean_checkScriptWarnings : Clean x.checkScriptWarnings := by
  unfold Ctx.checkScriptWarnings; clean

theorem clean_checkNonReactive : Clean x.checkNonReactive := by
  unfold Ctx.checkNonReactive; clean

theorem clean_checkLegacy : Clean x.checkLegacy := by unfold Ctx.checkLegacy; clean

theorem clean_checkAttributeDuplicates : Clean x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates; clean

theorem clean_checkOptionsElement : Clean x.checkOptionsElement := by
  unfold Ctx.checkOptionsElement; clean

theorem clean_checkComponentWide : Clean x.checkComponentWide := by
  unfold Ctx.checkComponentWide; clean

/-! ## The rules of one element that are not those of this package -/

theorem clean_directiveDiags (e : Element) : Clean (Ctx.directiveDiags e) := by
  unfold Ctx.directiveDiags; clean

theorem clean_dups : ∀ (l : List (String × Span)) (seen : List String),
    Clean (Ctx.legacyElementDiags.dups l seen)
  | [], _ => by unfold Ctx.legacyElementDiags.dups; clean
  | (t, s) :: rest, seen => by
    have ih := clean_dups rest
    unfold Ctx.legacyElementDiags.dups; clean
    all_goals exact ih _

theorem clean_legacyElementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.legacyElementDiags v ign e) := by
  have h := clean_dups
  unfold Ctx.legacyElementDiags; clean
  all_goals exact h _ _

theorem clean_elementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.elementDiags v ign e) := by
  have h1 := clean_directiveDiags
  have h2 := clean_legacyElementDiags x
  unfold Ctx.elementDiags; clean
  all_goals first | exact h1 _ | exact h2 _ _ _

theorem clean_fragmentDiags (v : FragVisit) : Clean (x.fragmentDiags v) := by
  have h := clean_elementDiags x
  unfold Ctx.fragmentDiags; clean
  all_goals exact h _ _ _

/-- **Only `checkGlobalRefs` and `checkStores` report the codes of ClassifyDollarReferences**
    (sec-classifydollarreferences, scope.dollar.global-reference). -/
theorem mem_base_iff {d : Diagnostic} (hw : watched d.code = true) :
    d ∈ x.base ↔ d ∈ x.checkGlobalRefs ∨ d ∈ x.checkStores := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False :=
    fun h hd => by have := h _ hd; rw [hw] at this; cases this
  constructor
  · intro h
    simp only [Ctx.base, Ctx.checkTemplate, List.mem_append] at h
    rcases h with (((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
      (h | h)) | h) | h) | h) | h) | h
    · exact (no (clean_checkDuplicates x) h).elim
    · exact (no (clean_checkDollarNames x) h).elim
    · exact .inl h
    · exact (no (clean_checkArguments x) h).elim
    · exact .inr h
    · exact (no (clean_checkDollarSnippets x) h).elim
    · exact (no (clean_checkImportsExports x) h).elim
    · exact (no (clean_checkMode x) h).elim
    · exact (no (clean_checkBinds x) h).elim
    · exact (no (clean_checkAwait x) h).elim
    · exact (no (clean_checkRunes x) h).elim
    · exact (no (clean_checkProps x) h).elim
    · exact (no (clean_checkAssignments x) h).elim
    · exact (no (clean_flatMap (clean_fragmentDiags x)) h).elim
    · exact (no (clean_checkComponentWide x) h).elim
    · exact (no (clean_checkScriptWarnings x) h).elim
    · exact (no (clean_checkNonReactive x) h).elim
    · exact (no (clean_checkLegacy x) h).elim
    · exact (no (clean_checkAttributeDuplicates x) h).elim
    · exact (no (clean_checkOptionsElement x) h).elim
  · intro h
    simp only [Ctx.base, List.mem_append]
    rcases h with h | h <;> simp only [h, true_or, or_true]

end SvelteStatic.Pkg03Scoping04.Clean
