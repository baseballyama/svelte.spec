/-
  Annex D.5 (SvelteStatic), package 00-front-14: the early errors of a Svelte module as one relation
  (conformance.compiler.module, "MUST accept ... every Svelte module ... that it is not required to
  reject by conformance.compiler.reject").

  `EarlyError s async c sp` has one constructor for each rule of this document that rejects a Svelte
  module, stated on the syntax trees with the relations of the packages that state the rules
  (ResolveBinding, the rune calls, the class members, the exports). `earlyError_iff`: the check that
  the executable runs (`moduleFullLate`, the function of `check-module-unified`) reports an error of
  severity error exactly when the relation holds. The placement rules of the runes, which no earlier
  package states as an equivalence for a whole module, are `placement_iff`.
-/
import SvelteStatic.LateCommand
import SvelteStatic.Pkg01SourceText04
import SvelteStatic.Pkg03Scoping02Module
import SvelteStatic.Pkg01SourceText03Module
import SvelteStatic.Pkg04State01Tree
import SvelteStatic.Pkg04State04Fields

namespace SvelteStatic.Pkg00Front14

open SvelteCore SvelteStatic.Es SvelteStatic.Unified
open Pkg04State01 (RuneCallAt RuneErr runeCode Hidden codesG callG oneG modPlace Keypath IsRuneName)
open Pkg01SourceText04 (ModuleSyntax ModuleStatement TopBinding StateCall DerivedCall Assigned Exports)
open Pkg03Scoping02 (ReferenceError ModuleChecked)

/-! ## The placement of the runes -/

/-- The parents of a call of a state creation rune for which IsValidStateRunePlacement is true in a
    Svelte module (sec-isvalidstateruneplacement steps 2 to 4): the declarator whose initializer the
    call is, a class field that is neither static nor computed, and an assignment with `=` to a
    member of `this` with a valid key in an expression statement of a constructor. -/
inductive ValidParent : SParent → Prop
  | declarator (k : VarKind) (t : DeclTarget) (top : Bool) : ValidParent (.declInit k t top)
  | field : ValidParent (.classField false false)
  | assignment : ValidParent (.assignment "=" true true true)

/-- `Misplaced k r par`: a call of the rune `r` whose parent is `par` is an early error with the code
    `k` in a Svelte module (state.placement.invalid, derived.placement.invalid, effect.placement,
    props.early.placement, props.id.early.placement, bindable.early.location, host.early.placement,
    inspect.trace.early.placement). `$props`, `$props.id` and `$host` have no valid place in a Svelte
    module. -/
inductive Misplaced : Code → Rune → SParent → Prop
  | state {r : Rune} {par : SParent} :
      r = .state ∨ r = .stateRaw ∨ r = .derived ∨ r = .derivedBy → ¬ ValidParent par →
      Misplaced .state_invalid_placement r par
  | effect {r : Rune} {par : SParent} : r = .effect ∨ r = .effectPre →
      (∀ first ctor, par ≠ .exprStmt first ctor) → Misplaced .effect_invalid_placement r par
  | props {par : SParent} : Misplaced .props_invalid_placement .props par
  | propsId {par : SParent} : Misplaced .props_id_invalid_placement .propsId par
  | bindable {par : SParent} :
      (∀ s args o sp, par ≠ .bindableDefault (some (.call (.ident "$props" s) args o sp))) →
      Misplaced .bindable_invalid_location .bindable par
  | host {par : SParent} : Misplaced .host_invalid_placement .host par
  | inspectTrace {par : SParent} : (∀ ctor, par ≠ .exprStmt true ctor) →
      Misplaced .inspect_trace_invalid_placement .inspectTrace par

theorem validParent_iff {par : SParent} : ValidParent par ↔ modValidState par = true := by
  constructor
  · rintro (_ | _ | _) <;> rfl
  · intro h
    cases par with
    | declInit k t top => exact .declarator k t top
    | classField s c =>
      cases s <;> cases c <;> simp [modValidState] at h
      exact .field
    | assignment op a b c =>
      simp only [modValidState, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
      exact .assignment
    | _ => simp [modValidState] at h

theorem isPropsCall_iff {i : Option Es} : isPropsCallEs i = true ↔
    ∃ s args o sp, i = some (.call (.ident "$props" s) args o sp) := by
  constructor
  · intro h
    unfold isPropsCallEs at h
    split at h
    · exact ⟨_, _, _, _, rfl⟩
    · cases h
  · rintro ⟨s, args, o, sp, rfl⟩; rfl

theorem misplaced_iff {k : Code} {r : Rune} {par : SParent} :
    modPlacement r par = some k ↔ Misplaced k r par := by
  constructor
  · intro h
    unfold modPlacement at h
    split at h
    all_goals try (split at h)
    all_goals try (split at h)
    all_goals cases h
    all_goals first
      | exact .props
      | exact .propsId
      | exact .host
      | exact .state (by simp) (by rw [validParent_iff]; assumption)
      | (rename_i hp; exact .effect (by simp) hp)
      | (rename_i hp
         exact .bindable fun s args o sp he => hp (isPropsCall_iff.mpr (by
          cases he; exact ⟨_, _, _, _, rfl⟩)))
      | (rename_i hp; exact .bindable fun s args o sp he => hp _ he)
      | (rename_i hp; exact .inspectTrace hp)
  · intro h
    cases h with
    | state hr hv =>
      rw [validParent_iff] at hv
      rcases hr with rfl | rfl | rfl | rfl <;> simp [modPlacement, hv]
    | effect hr hp =>
      rcases hr with rfl | rfl <;> (unfold modPlacement; dsimp only; split) <;>
        first | rfl | exact absurd rfl (hp _ _)
    | props | propsId | host => rfl
    | bindable hp =>
      unfold modPlacement
      dsimp only
      split
      · split
        · rename_i i hi
          obtain ⟨s, args, o, sp, rfl⟩ := isPropsCall_iff.mp hi
          exact absurd rfl (hp s args o sp)
        · rfl
      · rfl
    | inspectTrace hp =>
      unfold modPlacement
      dsimp only
      split
      · exact absurd rfl (hp _)
      · rfl

/-- The codes of the placement rules. -/
def placeCode : Code → Bool
  | .state_invalid_placement | .effect_invalid_placement | .props_invalid_placement
  | .props_id_invalid_placement | .bindable_invalid_location | .host_invalid_placement
  | .inspect_trace_invalid_placement => true
  | _ => false

/-- **A misplaced rune call** (sec-runes-early-errors and the placement rules of the runes): from the
    reference with the name `n` and the steps `st`, whose outermost expression has the parent `par`,
    a call of a rune is reached that is misplaced. A call that is not the outermost expression
    (`$state(0).x`) has a member access or a call as its parent, which no rule allows. The spread
    check of the runes of chapter 06 and the argument check of `$host` precede the placement
    (props.early.spread-precedence, host.early.arguments). -/
def PlaceErr (k : Code) (par : SParent) (n : String) (st : List RefStep) : Prop :=
  ∃ r spread rest, RuneCallAt n st r spread rest ∧
    Misplaced k r (if rest = [] then par else .other) ∧ ¬ Hidden r spread ∧
    (r = .host → spread = [])

theorem mem_modPlace {k : Code} {par : SParent} {r : Rune} {rest : List RefStep} :
    k ∈ modPlace par r rest ↔ Misplaced k r (if rest = [] then par else .other) := by
  unfold modPlace
  rw [Option.mem_toList, ← misplaced_iff]
  cases rest <;> simp

theorem place_oneG {k : Code} (hk : placeCode k = true) {par : SParent} {r : Rune} {s : List Bool}
    {a : Bool} {rest : List RefStep} :
    k ∈ oneG (modPlace par) (fun _ _ => []) r s a rest ↔
      Misplaced k r (if rest = [] then par else .other) ∧ ¬ Hidden r s ∧ (r = .host → s = []) := by
  rw [← mem_modPlace]
  have h1 : k ≠ .rune_invalid_spread := by rintro rfl; cases hk
  have h2 : k ≠ .rune_invalid_arguments := by rintro rfl; cases hk
  have h3 : k ≠ .rune_invalid_arguments_length := by rintro rfl; cases hk
  have any_id : s.any id = true ↔ true ∈ s := by simp [List.any_eq_true]
  unfold oneG
  simp only [List.append_nil]
  by_cases hh : Hidden r s
  · obtain ⟨h4, h5⟩ := hh
    have h6 : (r != .inspect) = true := by
      cases r <;> first | rfl | exact absurd h4 (by decide)
    have h7 := any_id.mpr h5
    simp [h4, h6, h7, h1, Hidden, h5]
  · by_cases hr : r = .host
    · subst hr
      by_cases hs : s = []
      · subst hs
        simp [Hidden, Ctx.noArguments, Ctx.argsAllowed, Ctx.spreadPrecedes]
      · have : s.isEmpty = false := by cases s <;> simp_all
        have e1 : Ctx.noArguments .host = true := by decide
        have e2 : Ctx.spreadPrecedes .host = true := by decide
        have e3 : (Rune.host == Rune.host) = true := by decide
        have e4 : ¬ s.any id = true := fun h => hh ⟨e2, any_id.mp h⟩
        have e5 : s.any id = false := by simpa using e4
        rw [e1, e2, e3, this, e5]
        simp only [Bool.and_false, Bool.false_eq_true, ite_false, List.isEmpty_nil, Bool.not_true,
          Bool.not_false, Bool.and_self, ite_true, List.isEmpty_cons, List.nil_append, hs,
          forall_const, and_false, iff_false, List.mem_append, List.mem_singleton, h2, false_or]
        intro h
        split at h
        · exact h3 (List.mem_singleton.mp h)
        · cases h
    · have hb : (r == Rune.host) = false := by
        cases r <;> first | rfl | exact absurd rfl hr
      have hc : (Ctx.spreadPrecedes r &&
          !(if (r != Rune.inspect && s.any id) = true then [Code.rune_invalid_spread] else []).isEmpty)
          = false := by
        rw [Bool.and_eq_false_iff]
        by_cases h4 : Ctx.spreadPrecedes r = true
        · right
          have : ¬ true ∈ s := fun h5 => hh ⟨h4, h5⟩
          rw [← any_id] at this
          simp [this]
        · left; simpa using h4
      simp only [hc, hb, Bool.false_and, Bool.false_eq_true, ite_false, hh, not_false_eq_true,
        hr, false_implies, and_true, List.mem_append]
      constructor
      · rintro (((h | h) | h) | h)
        · split at h <;> simp_all
        · split at h <;> simp_all
        · split at h <;> simp_all
        · exact h
      · exact .inr

theorem place_callG {k : Code} (hk : placeCode k = true) {par : SParent} {n : String}
    {s : List Bool} {o a : Bool} {st : List RefStep} :
    k ∈ callG (modPlace par) (fun _ _ => []) n s a st ↔ PlaceErr k par n (.callee s o a :: st) := by
  constructor
  · intro h
    unfold callG at h
    split at h
    · rename_i s2 o' a' rest' hn
      rcases List.mem_append.mp h with h | h
      · split at h
        · cases h
        · rw [List.mem_singleton.mp h] at hk; cases hk
      · exact ⟨.inspectWith, s2, rest',
          Pkg04State01.runeCallAt_callee.mpr (.inr ⟨hn, rfl, _, _, rfl⟩), (place_oneG hk).mp h⟩
    · rename_i r hn _
      exact ⟨r, s, _, Pkg04State01.runeCallAt_callee.mpr (.inl ⟨hn, rfl, rfl⟩), (place_oneG hk).mp h⟩
    · cases h
  · rintro ⟨r, spread, rest, hcall, hc⟩
    rcases Pkg04State01.runeCallAt_callee.mp hcall with ⟨hn, rfl, rfl⟩ | ⟨hn, rfl, o', a', rfl⟩
    · by_cases hsh : ∃ s2 o a t, Rune.ofName? n = some .inspect ∧
          rest = .member "with" :: .callee s2 o a :: t
      · obtain ⟨s2, o2, a2, t, h, rfl⟩ := hsh
        rw [h] at hn; cases hn
        exact nomatch hc.1
      · rw [Pkg04State01.callG_some hn (fun s2 o a t h h' => hsh ⟨s2, o, a, t, h, h'⟩)]
        exact (place_oneG hk).mpr hc
    · exact nomatch hc.1

theorem place_codesG {k : Code} (hk : placeCode k = true) {par : SParent} :
    ∀ (st : List RefStep) (n : String),
      k ∈ codesG (modPlace par) (fun _ _ => []) n st ↔ PlaceErr k par n st
  | [], n => by
    simp only [codesG, List.mem_singleton, PlaceErr, Pkg04State01.not_runeCallAt_nil, false_and,
      exists_false, iff_false]
    rintro rfl; cases hk
  | .computed :: _, n => by
    simp only [codesG, List.mem_singleton, PlaceErr, Pkg04State01.not_runeCallAt_computed, false_and,
      exists_false, iff_false]
    rintro rfl; cases hk
  | .callee s o a :: rest, n => by simp only [codesG]; exact place_callG hk
  | .member p :: rest, n => by
    simp only [codesG]
    by_cases h : IsRuneName (n ++ "." ++ p)
    · rw [ite_eq_left (show (Rune.ofName? (n ++ "." ++ p)).isSome = true from h), place_codesG hk rest]
      simp only [PlaceErr, Pkg04State01.runeCallAt_member, h, true_and]
    · rw [ite_eq_right (show ¬(Rune.ofName? (n ++ "." ++ p)).isSome = true from h)]
      simp only [PlaceErr, Pkg04State01.runeCallAt_member, h, false_and, exists_false, iff_false]
      intro h'
      repeat' split at h'
      all_goals rw [List.mem_singleton.mp h'] at hk; cases hk

/-- A rune reference of the module (sec-rune-references): an identifier that `siteRefs` reaches, whose
    name is a base rune name and which resolves to no declaration of the module. -/
def RuneRef (roots : List Es) (r : SiteRef) : Prop :=
  r ∈ siteRefs roots ∧ Rune.baseNames.contains r.name = true ∧
    resolveIn (decls (analyze roots)) r.ctx.chain r.name = none

theorem runeRef_iff {roots : List Es} {r : SiteRef} : RuneRef roots r ↔
    r ∈ siteRefs roots ∧ isModRuneRef (decls (analyze roots)) r = true := by
  simp only [RuneRef, isModRuneRef, Bool.and_eq_true, Option.isNone_iff_eq_none]

theorem mem_runeDiags {roots : List Es} {k : Code} {s : Span} :
    diag k s ∈ moduleRuneDiags roots ↔
      ∃ r, RuneRef roots r ∧ r.sp = s ∧
        k ∈ codesG (modPlace r.parent) (fun _ _ => []) r.name r.steps := by
  unfold moduleRuneDiags
  simp only [List.mem_flatMap, runeRef_iff]
  constructor
  · rintro ⟨r, hr, hd⟩
    split at hd
    · rename_i hf
      simp only [modRuneDiags, modKeypath, List.mem_map] at hd
      obtain ⟨c, hc, he⟩ := hd
      simp only [diag, Diagnostic.mk.injEq] at he
      obtain ⟨rfl, hs⟩ := he
      rw [Pkg04State01.modKeypathCodes_eq] at hc
      exact ⟨r, ⟨hr, hf⟩, hs, hc⟩
    · cases hd
  · rintro ⟨r, ⟨hr, hf⟩, rfl, hc⟩
    refine ⟨r, hr, ?_⟩
    rw [ite_eq_left hf]
    simp only [modRuneDiags, modKeypath, List.mem_map]
    exact ⟨k, by rw [Pkg04State01.modKeypathCodes_eq]; exact hc, rfl⟩

/-- **The placement rules of the runes in every Svelte module** (state.placement.invalid,
    derived.placement.invalid, effect.placement, props.early.placement, props.id.early.placement,
    bindable.early.location, host.early.placement, inspect.trace.early.placement), in both
    directions. -/
theorem placement_iff {roots : List Es} {k : Code} (hk : placeCode k = true) {s : Span} :
    diag k s ∈ moduleRuneDiags roots ↔
      ∃ r, RuneRef roots r ∧ r.sp = s ∧ PlaceErr k r.parent r.name r.steps := by
  rw [mem_runeDiags]
  exact exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ => place_codesG hk _ _

/-- The other rules of sec-runes-early-errors, in the same form. -/
theorem runeErr_iff {roots : List Es} {k : Code} (hk : runeCode k = true) {s : Span} :
    diag k s ∈ moduleRuneDiags roots ↔
      ∃ r, RuneRef roots r ∧ r.sp = s ∧ RuneErr k r.name r.steps := by
  rw [Pkg04State01.mem_module_iff hk]
  simp only [runeRef_iff, and_assoc]

/-- The rules of the runes have no other code. -/
theorem runeDiags_code {roots : List Es} {d : Diagnostic} (h : d ∈ moduleRuneDiags roots) :
    runeCode d.code = true ∨ placeCode d.code = true := by
  obtain ⟨k, s⟩ := d
  obtain ⟨r, _, _, hc⟩ := mem_runeDiags.mp h
  clear h
  generalize r.name = n at hc
  generalize r.steps = st at hc
  induction st generalizing n with
  | nil => rw [List.mem_singleton.mp hc]; exact .inl rfl
  | cons x st ih =>
    have one : ∀ (r' : Rune) (s : List Bool) (a : Bool) (rest : List RefStep),
        k ∈ oneG (modPlace r.parent) (fun _ _ => []) r' s a rest →
          runeCode k = true ∨ placeCode k = true := by
      intro r' s a rest h
      have hp : k ∈ modPlace r.parent r' rest → placeCode k = true := by
        rw [mem_modPlace]; intro h; cases h <;> rfl
      unfold oneG at h
      simp only [List.append_nil] at h
      repeat' split at h
      all_goals
        simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, false_or, or_false] at h
      all_goals
        repeat' (rcases h with h | h)
      all_goals first
        | (subst h; exact .inl rfl)
        | exact .inl rfl
        | exact .inr (hp h)
    cases x with
    | computed => rw [List.mem_singleton.mp hc]; exact .inl rfl
    | callee s o a =>
      simp only [codesG] at hc
      unfold callG at hc
      split at hc
      · rcases List.mem_append.mp hc with h | h
        · split at h
          · cases h
          · rw [List.mem_singleton.mp h]; exact .inl rfl
        · exact one _ _ _ _ h
      · exact one _ _ _ _ hc
      · cases hc
    | member p =>
      simp only [codesG] at hc
      split at hc
      · exact ih _ hc
      · repeat' split at hc
        all_goals rw [List.mem_singleton.mp hc]; exact .inl rfl

end SvelteStatic.Pkg00Front14
