/-
  Annex D.3 (SvelteStatic), package 09-control-flow-04: which rules of `check` can report
  `state_invalid_placement` (each.context-rune-name): only `Ctx.checkRunes`, for a rune reference
  (sec-state-placement) and for the context of an each block. The method is that of
  `Pkg09ControlFlow04Clean.lean`, for another code.
-/
import SvelteStatic.Pkg04State01Component

namespace SvelteStatic.Pkg09ControlFlow04.Placement

open SvelteCore

/-- The code of each.context-rune-name. -/
def watched : Code → Bool
  | .state_invalid_placement => true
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
syntax "tagclean" : tactic
macro_rules
  | `(tactic| tagclean) => `(tactic| repeat' (first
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

theorem clean_checkDuplicates : Clean x.checkDuplicates := by unfold Ctx.checkDuplicates; tagclean

theorem cleanC_checkDeclaredName (f : DeclForm) (n : String) :
    CleanC (Ctx.checkDeclaredName f n) := by unfold Ctx.checkDeclaredName; tagclean

theorem clean_checkDollarNames : Clean x.checkDollarNames := by
  have h := cleanC_checkDeclaredName
  unfold Ctx.checkDollarNames; tagclean
  all_goals exact h _ _

theorem clean_checkGlobalRefs : Clean x.checkGlobalRefs := by unfold Ctx.checkGlobalRefs; tagclean
theorem clean_checkArguments : Clean x.checkArguments := by unfold Ctx.checkArguments; tagclean
theorem clean_storeDiags (n : String) : Clean (x.storeDiags n) := by unfold Ctx.storeDiags; tagclean

theorem clean_checkStores : Clean x.checkStores := by
  unfold Ctx.checkStores; exact clean_flatMap (clean_storeDiags x)

theorem clean_checkDollarSnippets : Clean x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets; tagclean

theorem clean_checkImportsExports : Clean x.checkImportsExports := by
  unfold Ctx.checkImportsExports; tagclean

theorem cleanC_assignCode (b : Bool) (bd : Binding) : CleanC (x.assignCode b bd) := by
  unfold Ctx.assignCode; cases b <;> tagclean

theorem clean_checkBinds : Clean x.checkBinds := by
  have h := cleanC_assignCode x
  unfold Ctx.checkBinds; tagclean
  all_goals exact h _ _

theorem clean_checkMode : Clean x.checkMode := by unfold Ctx.checkMode; tagclean

theorem clean_checkAwait : Clean x.checkAwait := by unfold Ctx.checkAwait; tagclean

theorem clean_checkProps : Clean x.checkProps := by
  unfold Ctx.checkProps
  split
  · exact clean_nil
  · dsimp only
    refine clean_append ?_ (by tagclean)
    intro d hd
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hd
    obtain ⟨dc, _, rfl⟩ := List.mem_map.mp hp
    revert h
    suffices Clean _ from this d
    split <;> tagclean

theorem clean_checkAssignments : Clean x.checkAssignments := by
  have h := cleanC_assignCode x
  unfold Ctx.checkAssignments; tagclean
  all_goals exact h _ _

theorem clean_checkScriptWarnings : Clean x.checkScriptWarnings := by
  unfold Ctx.checkScriptWarnings; tagclean

theorem clean_checkNonReactive : Clean x.checkNonReactive := by
  unfold Ctx.checkNonReactive; tagclean

theorem clean_checkLegacy : Clean x.checkLegacy := by unfold Ctx.checkLegacy; tagclean

theorem clean_checkAttributeDuplicates : Clean x.checkAttributeDuplicates := by
  unfold Ctx.checkAttributeDuplicates; tagclean

theorem clean_checkOptionsElement : Clean x.checkOptionsElement := by
  unfold Ctx.checkOptionsElement; tagclean

theorem clean_checkComponentWide : Clean x.checkComponentWide := by
  unfold Ctx.checkComponentWide; tagclean

/-! ## The rules of one element that are not those of this package -/

theorem clean_directiveDiags (e : Element) : Clean (Ctx.directiveDiags e) := by
  unfold Ctx.directiveDiags; tagclean

theorem clean_dups : ∀ (l : List (String × Span)) (seen : List String),
    Clean (Ctx.legacyElementDiags.dups l seen)
  | [], _ => by unfold Ctx.legacyElementDiags.dups; tagclean
  | (t, s) :: rest, seen => by
    have ih := clean_dups rest
    unfold Ctx.legacyElementDiags.dups; tagclean
    all_goals exact ih _

theorem clean_legacyElementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.legacyElementDiags v ign e) := by
  have h := clean_dups
  unfold Ctx.legacyElementDiags; tagclean
  all_goals exact h _ _

theorem clean_elementDiags (v : FragVisit) (ign : List String) (e : Element) :
    Clean (x.elementDiags v ign e) := by
  have h1 := clean_directiveDiags e
  have h2 := clean_legacyElementDiags x v ign e
  unfold Ctx.elementDiags; tagclean

theorem clean_fragmentDiags (v : FragVisit) : Clean (x.fragmentDiags v) := by
  have h := clean_elementDiags x
  unfold Ctx.fragmentDiags; tagclean
  all_goals exact h _ _ _

theorem clean_checkTemplate : Clean x.checkTemplate := by
  unfold Ctx.checkTemplate
  exact clean_append (clean_flatMap (clean_fragmentDiags x)) (clean_checkComponentWide x)

/-! ## Where the code comes from -/

/-- The span of every diagnostic of a rune reference is that of the reference
    (sec-runes-early-errors). -/
theorem runeDiags_span {r : RefOcc} {d : Diagnostic} (h : d ∈ x.runeDiags r) :
    d.span = r.ref.span := by
  rw [Pkg04State01.runeDiags_eq] at h
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

/-- `state_invalid_placement` of `check`, at a span that is neither that of a reference nor that of
    the name of a class expression, is reported for the context of an each block of the template
    (each.context-rune-name). -/
theorem mem_check_context (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (s : Span) (hr : ∀ r ∈ refOccs syn st c, r.ref.span ≠ s)
    (hc : ∀ r ∈ classRefOccs syn st c, r.ref.span ≠ s) :
    diag .state_invalid_placement s ∈ check syn st o c ↔
      ∃ v ∈ fragVisits st c, ∃ b, Node.eachBlock b ∈ v.nodes ∧ ∃ p i, b.context = some p ∧
        st.boundNames p = [i] ∧ (i.name = "$state" ∨ i.name = "$derived") ∧
        Ctx.identifierPattern p = true ∧ p.span = s := by
  have hin : diag .state_invalid_placement s ∈ check syn st o c ↔
      diag .state_invalid_placement s ∈ (mkCtx syn st o c).checkRunes := by
    generalize hx : mkCtx syn st o c = x
    have no : ∀ {l : List Diagnostic}, Clean l → diag .state_invalid_placement s ∈ l → False :=
      fun h hd => by have := h _ hd; cases this
    unfold check
    simp only [hx, List.mem_filter, List.mem_append]
    constructor
    · rintro ⟨h | h, _⟩
      · simp only [Ctx.base, List.mem_append] at h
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
        · exact h
        · exact (no (clean_checkProps x) h).elim
        · exact (no (clean_checkAssignments x) h).elim
        · exact (no (clean_checkTemplate x) h).elim
        · exact (no (clean_checkScriptWarnings x) h).elim
        · exact (no (clean_checkNonReactive x) h).elim
        · exact (no (clean_checkLegacy x) h).elim
        · exact (no (clean_checkAttributeDuplicates x) h).elim
        · exact (no (clean_checkOptionsElement x) h).elim
      · unfold Ctx.checkClassNames at h
        obtain ⟨r, hr', h⟩ := List.mem_flatMap.mp h
        have hr' : r ∈ classRefOccs syn st c := by rw [← hx] at hr'; exact hr'
        unfold Ctx.classNameDiags at h
        dsimp only at h
        split at h
        · simp only [List.mem_singleton] at h; cases h
        · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
          exact absurd h.2.2.symm (hc r hr')
    · intro h
      exact ⟨.inl (by simp [Ctx.base, h]), rfl⟩
  rw [hin]
  unfold Ctx.checkRunes
  simp only [List.mem_append]
  constructor
  · rintro (((h | h) | h) | h)
    · obtain ⟨r, hr', h⟩ := List.mem_flatMap.mp h
      have := (Pkg04State01.mem_runeRefs.mp hr').1
      exact absurd (runeDiags_span _ h).symm (hr r this)
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
      obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
      split at h
      · rename_i b
        split at h
        · rename_i p hp
          split at h
          · rename_i i hi
            split at h
            · rename_i hif
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hif
              rw [List.mem_singleton] at h
              cases h
              exact ⟨v, hv, b, hn, p, i, hp, hi, hif.1, hif.2, rfl⟩
            · cases h
          · cases h
        · cases h
      · cases h
  · rintro ⟨v, hv, b, hb, p, i, hp, hi, hn, hq, rfl⟩
    refine .inr (List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨_, hb, ?_⟩⟩)
    have hi' : (mkCtx syn st o c).st.boundNames p = [i] := hi
    have hn' : ((i.name == "$state" || i.name == "$derived") && Ctx.identifierPattern p) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; exact ⟨hn, hq⟩
    simp only [hp, hi', hn', ↓reduceIte, List.mem_singleton]

end SvelteStatic.Pkg09ControlFlow04.Placement
