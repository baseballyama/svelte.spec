/-
  Annex D.3 (SvelteStatic), package 13-transitions-01: the early errors of `transition:`, `in:`,
  `out:` and `animate:` directives (sec-transition-directive-early-errors,
  sec-animate-directive-early-errors), stated for `check`, the function that the subcommand `check`
  of `svelte-model` runs.

  * transition.name.missing, animate.name.missing: `directive_name_missing_iff`, `name_missing`
  * transition.value.invalid, animate.value.invalid: `directive_value_invalid_iff`,
    `value_invalid`, `notSingleChunk_iff`
  * transition.duplicate: `transition_duplicate_iff`; transition.conflict: `transition_conflict_iff`
    (the order of the two rules is in `Pkg13Transitions01Order.lean`)
  * transition.component, animate.component: `component_transition_iff`
  * transition.await, animate.await: `illegal_await_iff`, `params_await`,
    `params_await_without_option`
  * animate.placement: `animation_placement_iff`; animate.missing-key: `animation_missing_key_iff`;
    animate.duplicate: `animation_duplicate_iff`; `moreThanOne_iff`, `significant_iff` and
    `whiteSpace_iff` for the significant nodes
  * animate.else-fallback: `animate_else_accepted`, `animate_else_no_diagnostic` (the runtime half
    is in `SvelteRender/Pkg13Transitions01Else.lean`)

  Each `_iff` theorem holds for every component, all options (so both modes) and all answers of the
  oracles, in both directions and for the whole of `check`.
-/
import SvelteStatic.Pkg13Transitions01Walk
import SvelteStatic.Pkg13Transitions01Clean
import SvelteStatic.Pkg15Components02

namespace SvelteStatic.Pkg13Transitions01

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate ComponentLike RegularLike isRegularLike_iff mem_dirs
  mem_ite component_directive_invalid otherDirective_iff DistinctItems)

/-! ## The notions of the requirements -/

/-- The kinds of a transition directive (sec-transition-directive-syntax,
    `TransitionDirectiveKind`). -/
def IsTransition (k : DirectiveKind) : Prop := k = .transition ∨ k = .in_ ∨ k = .out

/-- A directive of this package: a transition directive or an animate directive
    (sec-transition-directive, sec-animate-directive). -/
def IsMotion (k : DirectiveKind) : Prop := IsTransition k ∨ k = .animate

/-- "a value that is not a single expression chunk" (transition.value.invalid,
    animate.value.invalid): the list of the chunks of the value (`AttrValue.chunkList`) is not one
    expression chunk. -/
def NotSingleChunk (v : AttrValue) : Prop := ¬ ∃ ex sp, v.chunkList = [.expression ex sp]

/-- The element has a directive of kind `k` (sec-attributes-syntax). -/
def Has (e : Element) (k : DirectiveKind) : Prop :=
  ∃ d, .directive d ∈ e.attributes ∧ d.kind = k

/-- The element has two directives of kind `k`, one after the other in its start tag
    (transition.duplicate, animate.duplicate). -/
def Twice (e : Element) (k : DirectiveKind) : Prop :=
  ∃ l d m d' r, e.attributes = l ++ .directive d :: (m ++ .directive d' :: r) ∧
    d.kind = k ∧ d'.kind = k

/-- A significant node (sec-animate-directive-early-errors): not a comment, a `{@const}` tag or a
    declaration tag, and not a text node whose text consists only of white space. -/
def Significant (n : Node) : Prop :=
  (∀ c, n ≠ .comment c) ∧ (∀ t, n ≠ .constTag t) ∧ (∀ t, n ≠ .declarationTag t) ∧
    ∀ t, n = .text t → ∃ ch ∈ t.data.toList, isJsWhitespace ch = false

/-- The list has more than one significant node (animate.placement). -/
def TwoSignificant (ns : List Node) : Prop :=
  ∃ l n m n' r, ns = l ++ n :: (m ++ n' :: r) ∧ Significant n ∧ Significant n'

/-- The fragment that belongs to `o` is the body or the `{:else}` fragment of the each block `b`
    (animate.placement). -/
def OfEach (o : Owner) (b : EachBlock) : Prop := o = .eachBody b ∨ o = .eachElse b

/-- An element of the template with its place: `e` is a node of a fragment of the template that
    belongs to `o` (sec-fragments). -/
def Placed (c : Component) (o : Owner) (e : Element) : Prop :=
  ∃ ns, Frag c o ns ∧ Node.element e ∈ ns

theorem inTemplate_iff_placed (c : Component) (e : Element) :
    InTemplate c e ↔ ∃ o, Placed c o e := inTemplate_iff c e

/-! ## The definitions of the model compute these notions -/

/-- transition.value.invalid: "a value containing a text chunk [...] or a value with more than one
    chunk". For a value with a chunk (a directive whose value is absent has none), not being a single
    expression chunk is the same as containing a text chunk or having more than one chunk. -/
theorem notSingleChunk_iff (v : AttrValue) (h : v.chunkList ≠ []) :
    NotSingleChunk v ↔
      (∃ raw data sp, Chunk.text raw data sp ∈ v.chunkList) ∨ v.chunkList.length > 1 := by
  unfold NotSingleChunk
  generalize v.chunkList = l at *
  match l with
  | [] => exact (h rfl).elim
  | [.text a b c] => simp
  | [.expression a b] => simp
  | a :: b :: l => simp

/-- transition.value.invalid: the empty quoted value `""` and the value `/` are one text chunk
    (sec-attributes-syntax), and `"{a}{b}"` has two chunks. -/
theorem notSingleChunk_text (q : Quote) (raw data : String) (sp : Span) :
    NotSingleChunk (.chunks q [.text raw data sp]) := by
  rintro ⟨ex, sp, h⟩; cases h

theorem singleExpression_isNone_iff (v : AttrValue) :
    v.singleExpression?.isNone = true ↔ NotSingleChunk v := by
  unfold NotSingleChunk
  match v with
  | .boolean => simp [AttrValue.singleExpression?, AttrValue.chunkList]
  | .expression e s sp => simp [AttrValue.singleExpression?, AttrValue.chunkList]
  | .chunks q [] => simp [AttrValue.singleExpression?, AttrValue.chunkList]
  | .chunks q [.text ..] => simp [AttrValue.singleExpression?, AttrValue.chunkList]
  | .chunks q [.expression ..] => simp [AttrValue.singleExpression?, AttrValue.chunkList]
  | .chunks q (a :: b :: l) => simp [AttrValue.singleExpression?, AttrValue.chunkList]

/-- For the directives of this package, `Ctx.invalidDirectiveValue` is the condition of
    transition.value.invalid and animate.value.invalid. -/
theorem invalidValue_iff (d : Directive) (hk : IsMotion d.kind) :
    Ctx.invalidDirectiveValue d = true ↔ ∃ v, d.value = some v ∧ NotSingleChunk v := by
  unfold Ctx.invalidDirectiveValue
  cases hv : d.value with
  | none => simp
  | some v =>
    have := singleExpression_isNone_iff v
    rcases hk with (h | h | h) | h <;> simpa [h] using this

/-- The code points that String.prototype.trim removes (ECMA-262 WhiteSpace and LineTerminator),
    including U+00A0 NO-BREAK SPACE (sec-animate-directive-early-errors). -/
def whiteSpaceCodePoints : List Nat :=
  [0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x20, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005,
    0x2006, 0x2007, 0x2008, 0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000, 0xFEFF]

/-- `isJsWhitespace` holds exactly for the code points that String.prototype.trim removes. -/
theorem whiteSpace_iff (c : Char) : isJsWhitespace c = true ↔ c.toNat ∈ whiteSpaceCodePoints := by
  have e : ∀ d : Char, (c == d) = decide (c.toNat = d.toNat) := by
    intro d
    by_cases h : c = d
    · simp [h]
    · have : c.toNat ≠ d.toNat := fun h' => h (Char.toNat_inj.mp h')
      simp [h, this]
  unfold isJsWhitespace whiteSpaceCodePoints
  simp only [e, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false, show ' '.toNat = 32 from rfl, show '\t'.toNat = 9 from rfl,
    show '\n'.toNat = 10 from rfl, show '\r'.toNat = 13 from rfl]
  omega

/-- The model counts exactly the significant nodes (sec-animate-directive-early-errors). -/
theorem significant_iff (n : Node) : nodeSignificant n = true ↔ Significant n := by
  unfold Significant
  cases n <;> simp [nodeSignificant]

/-- A list with more than one element that satisfies a test has two of them, one after the other. -/
theorem two_iff {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).length > 1 ↔
    ∃ a x m y r, l = a ++ x :: (m ++ y :: r) ∧ p x = true ∧ p y = true := by
  have one : ∀ l : List α, (l.filter p).length > 0 ↔ ∃ m y r, l = m ++ y :: r ∧ p y = true := by
    intro l
    rw [gt_iff_lt, List.length_pos_iff_exists_mem]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨hy, hp⟩ := List.mem_filter.mp hy
      obtain ⟨m, r, rfl⟩ := List.append_of_mem hy
      exact ⟨m, y, r, rfl, hp⟩
    · rintro ⟨m, y, r, rfl, hp⟩
      exact ⟨y, List.mem_filter.mpr ⟨by simp, hp⟩⟩
  intro l
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : p z with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hz]), ih]
      constructor
      · rintro ⟨a, x, m, y, r, rfl, hx, hy⟩; exact ⟨z :: a, x, m, y, r, rfl, hx, hy⟩
      · rintro ⟨a, x, m, y, r, h, hx, hy⟩
        cases a with
        | nil => simp only [List.nil_append, List.cons.injEq] at h; rw [h.1, hx] at hz; cases hz
        | cons a0 a =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ⟨a, x, m, y, r, h.2, hx, hy⟩
    | true =>
      rw [List.filter_cons_of_pos hz, List.length_cons]
      constructor
      · intro h
        obtain ⟨m, y, r, rfl, hy⟩ := (one l).mp (by omega)
        exact ⟨[], z, m, y, r, rfl, hz, hy⟩
      · rintro ⟨a, x, m, y, r, h, hx, hy⟩
        have : (l.filter p).length > 0 := by
          cases a with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h
            exact (one l).mpr ⟨m, y, r, h.2, hy⟩
          | cons a0 a =>
            simp only [List.cons_append, List.cons.injEq] at h
            exact (one l).mpr ⟨a ++ x :: m, y, r, by simp [h.2], hy⟩
        omega

/-- animate.placement: the count that the model compares with 1 is that of "more than one
    significant node". -/
theorem moreThanOne_iff (ns : List Node) :
    (ns.filter nodeSignificant).length > 1 ↔ TwoSignificant ns := by
  rw [two_iff]
  simp only [TwoSignificant, significant_iff]

/-- The test for a directive of kind `k` on the items of a start tag. -/
def isKind (k : DirectiveKind) : AttrItem → Bool
  | .directive d => d.kind == k
  | _ => false

theorem kind_beq (a b : DirectiveKind) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem isKind_iff (k : DirectiveKind) (i : AttrItem) :
    isKind k i = true ↔ ∃ d, i = .directive d ∧ d.kind = k := by
  cases i <;> simp [isKind, kind_beq]

/-- The number of directives of a kind, counted on the items instead of the directives. -/
theorem count_eq (k : DirectiveKind) (l : List AttrItem) :
    ((l.filterMap (fun | .directive d => some d | _ => none)).filter (·.kind == k)).length =
      (l.filter (isKind k)).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases i with
    | directive d =>
      simp only [List.filterMap_cons]
      by_cases h : (d.kind == k) = true
      · have h' : isKind k (.directive d) = true := h
        rw [List.filter_cons_of_pos (l := l) h',
          List.filter_cons_of_pos (p := fun d : Directive => d.kind == k) h, List.length_cons,
          List.length_cons, ih]
      · have h' : ¬ isKind k (.directive d) = true := h
        rw [List.filter_cons_of_neg (l := l) h',
          List.filter_cons_of_neg (p := fun d : Directive => d.kind == k) h, ih]
    | _ => simpa [List.filterMap_cons, List.filter_cons, isKind] using ih

theorem count_gt_one (k : DirectiveKind) (e : Element) :
    ((e.attributes.filterMap (fun | .directive d => some d | _ => none)).filter
      (·.kind == k)).length > 1 ↔ Twice e k := by
  rw [count_eq, two_iff]
  simp only [isKind_iff, Twice]
  constructor
  · rintro ⟨a, x, m, y, r, h, ⟨d, rfl, hd⟩, d', rfl, hd'⟩; exact ⟨a, d, m, d', r, h, hd, hd'⟩
  · rintro ⟨a, d, m, d', r, h, hd, hd'⟩; exact ⟨a, _, m, _, r, h, ⟨d, rfl, hd⟩, d', rfl, hd'⟩

theorem count_pos (k : DirectiveKind) (e : Element) :
    ((e.attributes.filterMap (fun | .directive d => some d | _ => none)).filter
      (·.kind == k)).length > 0 ↔ Has e k := by
  rw [gt_iff_lt, List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨h, hk⟩ := List.mem_filter.mp h
    exact ⟨d, mem_dirs.mp h, (kind_beq _ _).mp hk⟩
  · rintro ⟨d, h, hk⟩
    exact ⟨d, List.mem_filter.mpr ⟨mem_dirs.mpr h, (kind_beq _ _).mpr hk⟩⟩

theorem Twice.has {e : Element} {k : DirectiveKind} (h : Twice e k) : Has e k := by
  obtain ⟨l, d, m, d', r, h, hk, -⟩ := h
  exact ⟨d, by simp [h], hk⟩

/-! ## The rules of one element -/

/-- The diagnostics with a watched code (other than `illegal_await_expression`) that the rules give
    for the element `e` in a fragment of kind `k` (sec-transition-directive-early-errors,
    sec-animate-directive-early-errors). -/
inductive Reported (k : FragKind) (e : Element) : Diagnostic → Prop where
  /-- transition.name.missing, animate.name.missing -/
  | name {d : Directive} : .directive d ∈ e.attributes → d.name = "" →
      Reported k e (diag .directive_missing_name d.span)
  /-- transition.value.invalid, animate.value.invalid -/
  | value {d : Directive} : .directive d ∈ e.attributes → Ctx.invalidDirectiveValue d = true →
      Reported k e (diag .directive_invalid_value d.span)
  /-- transition.duplicate -/
  | duplicate {t : DirectiveKind} : RegularLike e → IsTransition t → Twice e t →
      Reported k e (diag .transition_duplicate e.span)
  /-- transition.conflict -/
  | conflict : RegularLike e → Has e .transition → Has e .in_ ∨ Has e .out →
      Reported k e (diag .transition_conflict e.span)
  /-- animate.missing-key -/
  | missingKey {n : Nat} : RegularLike e → Has e .animate →
      k = .eachBody false n ∨ k = .eachElse false n →
      Reported k e (diag .animation_missing_key e.span)
  /-- animate.placement, the count of significant nodes -/
  | crowded {n : Nat} : RegularLike e → Has e .animate →
      k = .eachBody true n ∨ k = .eachElse true n → n > 1 →
      Reported k e (diag .animation_invalid_placement e.span)
  /-- animate.placement, the place of the element -/
  | misplaced : RegularLike e → Has e .animate →
      (∀ b n, k ≠ .eachBody b n ∧ k ≠ .eachElse b n) →
      Reported k e (diag .animation_invalid_placement e.span)
  /-- animate.duplicate -/
  | animateTwice : RegularLike e → Twice e .animate →
      Reported k e (diag .animation_duplicate e.span)

theorem mem_ite_of {p : Prop} [Decidable p] {y : Diagnostic} {l : List Diagnostic} (hp : p)
    (h : y ∈ l) : y ∈ (if p then l else []) := by simp [hp, h]

/-- The errors for the name and the value of a directive, in both groups of rules that have them
    (transition.name.missing, transition.value.invalid). -/
theorem mem_nameValue {d : Directive} {y : Diagnostic} :
    y ∈ (if d.name.isEmpty then [diag .directive_missing_name d.span] else []) ++
      (if Ctx.invalidDirectiveValue d then [diag .directive_invalid_value d.span] else []) ↔
      (d.name = "" ∧ y = diag .directive_missing_name d.span) ∨
      (Ctx.invalidDirectiveValue d = true ∧ y = diag .directive_invalid_value d.span) := by
  rw [List.mem_append, mem_ite, mem_ite, String.isEmpty_iff]

/-- `Ctx.directiveDiags` on the watched codes. -/
theorem mem_directiveDiags_iff (e : Element) (y : Diagnostic) (hw : watched y.code = true) :
    y ∈ Ctx.directiveDiags e ↔ ∃ d, .directive d ∈ e.attributes ∧
      ((d.name = "" ∧ y = diag .directive_missing_name d.span) ∨
       (Ctx.invalidDirectiveValue d = true ∧ y = diag .directive_invalid_value d.span)) := by
  unfold Ctx.directiveDiags
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · rename_i d
      rcases List.mem_append.mp h with h | h
      · exact ⟨d, hi, mem_nameValue.mp h⟩
      · have : Clean (if d.kind == .on && Ctx.isRegularLike e then
            (if d.modifiers.any (fun m => !Ctx.eventModifiers.contains m) then
              [diag .event_handler_invalid_modifier d.span] else []) ++
            (if d.modifiers.contains "passive" &&
                (d.modifiers.contains "preventDefault" || d.modifiers.contains "nonpassive") then
              [diag .event_handler_invalid_modifier_combination d.span] else [])
           else []) := by clean13
        rw [this y h] at hw; cases hw
    · cases h
  · rintro ⟨d, hd, h⟩
    exact ⟨_, hd, List.mem_append_left _ (mem_nameValue.mpr h)⟩

/-- **The rules of one element, both directions**: a diagnostic with a watched code is among those
    of `Ctx.elementDiags` exactly when `Reported` gives it. -/
theorem mem_elementDiags_iff (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (y : Diagnostic) (hw : watched y.code = true) :
    y ∈ x.elementDiags v ign e ↔ Reported v.kind e y := by
  have no : ∀ {l : List Diagnostic}, Clean l → y ∈ l → False := fun h hd => by
    have := h y hd; rw [hw] at this; cases this
  have hleg := clean_legacyElementDiags x v ign e
  unfold Ctx.elementDiags
  dsimp only
  constructor
  · intro hd
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no hleg hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · obtain ⟨d, hd', ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := (mem_directiveDiags_iff e y hw).mp hd
      · exact .name hd' h
      · exact .value hd' h
    iterate 5
      rcases List.mem_append.mp hd with hd | hd
      rotate_left
      · exact (no (by clean13) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    · exact (no (by clean13) hd).elim
    split at hd
    rotate_left
    · cases hd
    rename_i hr
    replace hr := (isRegularLike_iff e).mp hr
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · obtain ⟨h, rfl⟩ := mem_ite.mp hd
      exact .animateTwice hr ((count_gt_one _ _).mp h)
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · split at hd
      rotate_left
      · cases hd
      rename_i ha
      replace ha := (count_pos _ _).mp ha
      split at hd
      · rename_i keyed n hk
        cases keyed with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, List.mem_singleton] at hd
          subst hd; exact .missingKey hr ha (.inl hk)
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd
          obtain ⟨h, rfl⟩ := mem_ite.mp hd
          exact .crowded hr ha (.inl hk) h
      · rename_i keyed n hk
        cases keyed with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, List.mem_singleton] at hd
          subst hd; exact .missingKey hr ha (.inr hk)
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd
          obtain ⟨h, rfl⟩ := mem_ite.mp hd
          exact .crowded hr ha (.inr hk) h
      · rename_i h1 h2
        simp only [List.mem_singleton] at hd
        subst hd
        exact .misplaced hr ha (fun b n => ⟨h1 b n, h2 b n⟩)
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨h, rfl⟩ := mem_ite.mp hd
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact .duplicate hr (.inl rfl) ((count_gt_one _ _).mp h)
      · exact .duplicate hr (.inr (.inl rfl)) ((count_gt_one _ _).mp h)
      · exact .duplicate hr (.inr (.inr rfl)) ((count_gt_one _ _).mp h)
    · obtain ⟨h, rfl⟩ := mem_ite.mp hd
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .conflict hr ((count_pos _ _).mp h.1)
        (h.2.imp (count_pos _ _).mp (count_pos _ _).mp)
  · intro h
    -- the part of the list for the transition and animate directives of a regular element
    have trans : ∀ {l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 : List Diagnostic}, y ∈ l6 →
        y ∈ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12 := by
      intro l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 h
      simp only [List.mem_append, h, true_or, or_true]
    have key : ∀ {hr : RegularLike e} {l : List Diagnostic}, y ∈ l →
        y ∈ (if Ctx.isRegularLike e then l else []) := by
      intro hr l h; rw [ite_eq_left ((isRegularLike_iff e).mpr hr)]; exact h
    cases h with
    | @name d hd hn =>
      exact List.mem_append_left _ (List.mem_append_right _
        ((mem_directiveDiags_iff e _ hw).mpr ⟨d, hd, .inl ⟨hn, rfl⟩⟩))
    | @value d hd hn =>
      exact List.mem_append_left _ (List.mem_append_right _
        ((mem_directiveDiags_iff e _ hw).mpr ⟨d, hd, .inr ⟨hn, rfl⟩⟩))
    | @duplicate t hr ht h =>
      refine List.mem_append_left _ (trans (key (hr := hr) ?_))
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (mem_ite.mpr ⟨?_, rfl⟩)))
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases ht with rfl | rfl | rfl
      · exact .inl (.inl ((count_gt_one _ _).mpr h))
      · exact .inl (.inr ((count_gt_one _ _).mpr h))
      · exact .inr ((count_gt_one _ _).mpr h)
    | conflict hr h1 h2 =>
      refine List.mem_append_left _ (trans (key (hr := hr) ?_))
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (mem_ite.mpr ⟨?_, rfl⟩)))
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(count_pos _ _).mpr h1, h2.imp (count_pos _ _).mpr (count_pos _ _).mpr⟩
    | @missingKey n hr ha hk =>
      refine List.mem_append_left _ (trans (key (hr := hr) ?_))
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      refine mem_ite_of ((count_pos _ _).mpr ha) ?_
      rcases hk with hk | hk <;> simp [hk]
    | @crowded n hr ha hk hn =>
      refine List.mem_append_left _ (trans (key (hr := hr) ?_))
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      refine mem_ite_of ((count_pos _ _).mpr ha) ?_
      rcases hk with hk | hk <;> simp [hk, hn]
    | misplaced hr ha hk =>
      refine List.mem_append_left _ (trans (key (hr := hr) ?_))
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      refine mem_ite_of ((count_pos _ _).mpr ha) ?_
      split
      · rename_i b n h; exact ((hk b n).1 h).elim
      · rename_i b n h; exact ((hk b n).2 h).elim
      · exact List.mem_singleton.mpr rfl
    | animateTwice hr h =>
      refine List.mem_append_left _ (trans (key (hr := hr) ?_))
      exact List.mem_append_right _ (mem_ite.mpr ⟨(count_gt_one _ _).mpr h, rfl⟩)

/-! ## From the rules of one element to `check` -/

theorem severity_of_watched {y : Diagnostic} (hw : watched y.code = true) :
    y.severity = .error := by
  unfold Diagnostic.severity
  cases h : y.code <;> rw [h] at hw <;> first | rfl | (cases hw; done)

/-- The rules for the directives of `<svelte:options>` elements (`Ctx.checkOptionsElement`,
    sec-svelte-options) on the watched codes: the name and the value of a directive. -/
theorem mem_checkOptionsElement_iff (x : Ctx) (y : Diagnostic) (hw : watched y.code = true) :
    y ∈ x.checkOptionsElement ↔ ∃ e ∈ x.c.options, ∃ d, .directive d ∈ e.attributes ∧
      ((d.name = "" ∧ y = diag .directive_missing_name d.span) ∨
       (Ctx.invalidDirectiveValue d = true ∧ y = diag .directive_invalid_value d.span)) := by
  have no : ∀ {l : List Diagnostic}, Clean l → y ∈ l → False := fun h hd => by
    have := h y hd; rw [hw] at this; cases this
  unfold Ctx.checkOptionsElement
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨e, he, i, hi, h⟩
    refine ⟨e, he, ?_⟩
    split at h
    · exact (no (by clean13) h).elim
    · exact (no (by clean13) h).elim
    · exact (no (by clean13) h).elim
    · rename_i d
      rcases List.mem_append.mp h with h | h
      · exact ⟨d, hi, mem_nameValue.mp h⟩
      · exact (no (by clean13) h).elim
  · rintro ⟨e, he, d, hd, h⟩
    exact ⟨e, he, _, hd, List.mem_append_left _ (mem_nameValue.mpr h)⟩

/-- The groups of rules (`Ctx.base`) give a watched code exactly for the elements of the visited
    fragments (`Reported`), for the directives of `<svelte:options>`, and by `Ctx.checkAwait`. -/
theorem mem_base_iff (x : Ctx) (y : Diagnostic) (hw : watched y.code = true) :
    y ∈ x.base ↔ (∃ v ∈ x.visits, ∃ e, Node.element e ∈ v.nodes ∧ Reported v.kind e y) ∨
      y ∈ x.checkOptionsElement ∨ y ∈ x.checkAwait := by
  have no : ∀ {l : List Diagnostic}, Clean l → y ∈ l → False := fun h hd => by
    have := h y hd; rw [hw] at this; cases this
  have h1 : y ∈ x.base ↔ y ∈ x.visits.flatMap x.fragmentDiags ∨ y ∈ x.checkOptionsElement ∨
      y ∈ x.checkAwait := by
    simp only [Ctx.base, Ctx.checkTemplate, List.mem_append]
    constructor
    · intro h
      rcases h with (((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
        (h | h)) | h) | h) | h) | h) | h
      · exact (no (clean_checkDuplicates x) h).elim
      · exact (no (clean_checkDollarNames x) h).elim
      · exact (no (clean_checkGlobalRefs x) h).elim
      · exact (no (clean_checkArguments x) h).elim
      · exact (no (clean_checkStores x) h).elim
      · exact (no (clean_checkDollarSnippets x) h).elim
      · exact (no (clean_checkImportsExports x) h).elim
      · exact (no (clean_checkMode x) h).elim
      · exact (no (clean_checkBinds x) h).elim
      · exact .inr (.inr h)
      · exact (no (clean_checkRunes x) h).elim
      · exact (no (clean_checkProps x) h).elim
      · exact (no (clean_checkAssignments x) h).elim
      · exact .inl h
      · exact (no (clean_checkComponentWide x) h).elim
      · exact (no (clean_checkScriptWarnings x) h).elim
      · exact (no (clean_checkNonReactive x) h).elim
      · exact (no (clean_checkLegacy x) h).elim
      · exact (no (clean_checkAttributeDuplicates x) h).elim
      · exact .inr (.inl h)
    · rintro (h | h | h) <;> simp only [h, true_or, or_true]
  rw [h1]
  refine or_congr ?_ Iff.rfl
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    unfold Ctx.fragmentDiags at h
    dsimp only at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨n, i⟩, hn, h⟩ := List.mem_flatMap.mp h
      have hn' : n ∈ v.nodes := (List.mem_zipIdx' hn).2 ▸ List.getElem_mem _
      cases n with
      | element e => exact ⟨e, hn', (mem_elementDiags_iff x v _ e y hw).mp h⟩
      | _ => exact (no (by dsimp only; clean13) h).elim
    · exact (no (by clean13) h).elim
  · rintro ⟨v, hv, e, he, h⟩
    refine ⟨v, hv, ?_⟩
    unfold Ctx.fragmentDiags
    refine List.mem_append_left _ (List.mem_flatMap.mpr ?_)
    obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.mp he
    refine ⟨(.element e, i), ?_, (mem_elementDiags_iff x v _ e y hw).mpr h⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp only [List.getElem?_eq_getElem hi, hg]

/-- `check` reports a watched code exactly when the groups of rules do. The errors for the name of a
    class expression (scope.dollar.class-expression) are errors that the rules give to the
    component with one more reference; the watched codes do not depend on the references. -/
theorem mem_check_iff_base (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (y : Diagnostic) (hw : watched y.code = true)
    (hm : ∀ r, y ∈ ((mkCtx syn st o c).withRef r).checkAwait → y ∈ (mkCtx syn st o c).checkAwait) :
    y ∈ check syn st o c ↔ y ∈ (mkCtx syn st o c).base := by
  constructor
  · intro h
    have h : y ∈ (mkCtx syn st o c).base ∨ y ∈ (mkCtx syn st o c).checkClassNames :=
      List.mem_append.mp (List.mem_filter.mp h).1
    rcases h with h | h
    · exact h
    · unfold Ctx.checkClassNames at h
      obtain ⟨r, -, h⟩ := List.mem_flatMap.mp h
      unfold Ctx.classNameDiags at h
      dsimp only at h
      split at h
      · rw [List.mem_singleton] at h; subst h; cases hw
      · have h := (List.mem_filter.mp h).1
        rw [mem_base_iff _ _ hw] at h ⊢
        exact h.imp id (.imp id (hm r))
  · exact fun h => mem_check_of_base h (severity_of_watched hw)

/-- `Ctx.checkAwait` reports no other watched code than `illegal_await_expression`. -/
theorem checkAwait_code (x : Ctx) {y : Diagnostic} (hw : watched y.code = true)
    (h : y ∈ x.checkAwait) : y.code = .illegal_await_expression := by
  unfold Ctx.checkAwait at h
  dsimp only at h
  split at h
  · obtain ⟨sp, -, rfl⟩ := List.mem_map.mp h
    cases hw
  · simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · split at h
      · obtain ⟨sp, -, rfl⟩ := List.mem_map.mp h; cases hw
      · cases h
    · obtain ⟨f, -, h⟩ := List.mem_filterMap.mp h
      split at h <;> cases h <;> rfl
    · obtain ⟨sp, -, rfl⟩ := List.mem_map.mp h
      rfl

/-- **The seven codes, both directions and for the whole of `check`**: a watched code other than
    `illegal_await_expression` is reported exactly for an element of the template by `Reported`
    (with the kind of the fragment that the element is in), or for the name or value of a directive
    of `<svelte:options>`. -/
theorem mem_check_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (y : Diagnostic) (hw : watched y.code = true) (ha : y.code ≠ .illegal_await_expression) :
    y ∈ check syn st o c ↔
      (∃ v ∈ fragVisits st c, ∃ e, Node.element e ∈ v.nodes ∧ Reported v.kind e y) ∨
      ∃ e ∈ c.options, ∃ d, .directive d ∈ e.attributes ∧
        ((d.name = "" ∧ y = diag .directive_missing_name d.span) ∨
         (Ctx.invalidDirectiveValue d = true ∧ y = diag .directive_invalid_value d.span)) := by
  rw [mem_check_iff_base syn st o c y hw (fun r h => (ha (checkAwait_code _ hw h)).elim),
    mem_base_iff _ _ hw, mem_checkOptionsElement_iff _ _ hw]
  refine or_congr Iff.rfl ⟨?_, .inl⟩
  rintro (h | h)
  · exact h
  · exact (ha (checkAwait_code _ hw h)).elim

/-! ## transition.name.missing and animate.name.missing -/

/-- An element of the component: an element of the template (at any depth) or a `<svelte:options>`
    element (sec-svelte-options), whose start tags have directives. -/
def InComponent (c : Component) (e : Element) : Prop := InTemplate c e ∨ e ∈ c.options

/-- A code that depends only on one directive, from the rules to the elements of the component. -/
theorem directive_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (y : Diagnostic) (hw : watched y.code = true) (ha : y.code ≠ .illegal_await_expression)
    (Q : Directive → Prop)
    (h1 : ∀ k e, Reported k e y ↔ ∃ d, .directive d ∈ e.attributes ∧ Q d)
    (h2 : ∀ d, ((d.name = "" ∧ y = diag .directive_missing_name d.span) ∨
       (Ctx.invalidDirectiveValue d = true ∧ y = diag .directive_invalid_value d.span)) ↔ Q d) :
    y ∈ check syn st o c ↔ ∃ e, InComponent c e ∧ ∃ d, .directive d ∈ e.attributes ∧ Q d := by
  rw [mem_check_iff syn st o c y hw ha]
  simp only [h1, h2, InComponent]
  constructor
  · rintro (⟨v, hv, e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, .inl ((Pkg15Components02.mem_fragVisits_iff st c e).mp ⟨v, hv, he⟩), h⟩
    · exact ⟨e, .inr he, h⟩
  · rintro ⟨e, he | he, h⟩
    · obtain ⟨v, hv, he⟩ := (Pkg15Components02.mem_fragVisits_iff st c e).mpr he
      exact .inl ⟨v, hv, e, he, h⟩
    · exact .inr ⟨e, he, h⟩

/-- **transition.name.missing and animate.name.missing** (and the same rule for every other kind of
    directive): `check` reports `directive_missing_name` at a span exactly when there is, at that
    span, a directive of an element of the component whose name is empty. The name is the text that
    `TransitionDirectiveName` or `AnimateDirectiveName` matches, which is empty in `transition:` and
    in `in:|global`. -/
theorem directive_name_missing_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (sp : Span) :
    diag .directive_missing_name sp ∈ check syn st o c ↔
      ∃ e, InComponent c e ∧ ∃ d, .directive d ∈ e.attributes ∧ d.name = "" ∧ d.span = sp := by
  refine directive_iff syn st o c _ rfl (by simp [diag]) (fun d => d.name = "" ∧ d.span = sp) ?_ ?_
  · intro k e
    constructor
    · intro h
      generalize hy : diag Code.directive_missing_name sp = y at h
      cases h <;> cases hy
      rename_i d hd hn; exact ⟨d, hd, hn, rfl⟩
    · rintro ⟨d, hd, hn, rfl⟩; exact .name hd hn
  · intro d
    simp only [diag, Diagnostic.mk.injEq, true_and, reduceCtorEq, false_and, and_false, or_false]
    exact and_congr_right fun _ => eq_comm

/-- **transition.name.missing, animate.name.missing**: a transition or animate directive whose name is
    empty is rejected with `directive_missing_name`, whatever its modifiers and its value, on every
    element. -/
theorem name_missing (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (e : Element) (he : InComponent c e) (d : Directive) (hd : .directive d ∈ e.attributes)
    (_hk : IsMotion d.kind) (hn : d.name = "") :
    diag .directive_missing_name d.span ∈ check syn st o c :=
  (directive_name_missing_iff syn st o c d.span).mpr ⟨e, he, d, hd, hn, rfl⟩

/-! ## transition.value.invalid and animate.value.invalid -/

/-- `check` reports `directive_invalid_value` at a span exactly when there is, at that span, a
    directive of an element of the component whose value is invalid for its kind; for transition and
    animate directives `invalidValue_iff` says when that is. -/
theorem directive_value_invalid_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (sp : Span) :
    diag .directive_invalid_value sp ∈ check syn st o c ↔
      ∃ e, InComponent c e ∧ ∃ d, .directive d ∈ e.attributes ∧
        Ctx.invalidDirectiveValue d = true ∧ d.span = sp := by
  refine directive_iff syn st o c _ rfl (by simp [diag])
    (fun d => Ctx.invalidDirectiveValue d = true ∧ d.span = sp) ?_ ?_
  · intro k e
    constructor
    · intro h
      generalize hy : diag Code.directive_invalid_value sp = y at h
      cases h <;> cases hy
      rename_i d hd hn; exact ⟨d, hd, hn, rfl⟩
    · rintro ⟨d, hd, hn, rfl⟩; exact .value hd hn
  · intro d
    simp only [diag, Diagnostic.mk.injEq, true_and, reduceCtorEq, false_and, and_false, false_or]
    exact and_congr_right fun _ => eq_comm

/-- The items of the start tags of the component (of the template and of `<svelte:options>`) have
    different spans, as in every abstract syntax that comes from a source text: each item is a match
    of `StartTagItem` at its own position (sec-attributes-syntax). `check` reports a code at a
    span, so a statement about one directive needs this. -/
def DistinctDirectives (c : Component) : Prop :=
  ∀ e e', InComponent c e → InComponent c e' → ∀ d d', .directive d ∈ e.attributes →
    .directive d' ∈ e'.attributes → d.span = d'.span → d = d'

/-- **transition.value.invalid and animate.value.invalid**: for a transition or animate directive of
    an element of the component, `check` reports `directive_invalid_value` for it exactly when it
    has a value that is not a single expression chunk (`notSingleChunk_iff`: a value with a text
    chunk or with more than one chunk). A directive without a value, and one with the value `{expr}`,
    `"{expr}"` or `'{expr}'`, is not reported. -/
theorem value_invalid (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (hs : DistinctDirectives c) (e : Element) (he : InComponent c e) (d : Directive)
    (hd : .directive d ∈ e.attributes) (hk : IsMotion d.kind) :
    diag .directive_invalid_value d.span ∈ check syn st o c ↔
      ∃ v, d.value = some v ∧ NotSingleChunk v := by
  rw [directive_value_invalid_iff, ← invalidValue_iff d hk]
  constructor
  · rintro ⟨e', he', d', hd', h, hsp⟩
    rwa [hs e' e he' he d' d hd' hd hsp] at h
  · exact fun h => ⟨e, he, d, hd, h, rfl⟩

/-- The error half of `value_invalid`, without a hypothesis on spans. -/
theorem value_rejected (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (e : Element) (he : InComponent c e) (d : Directive) (hd : .directive d ∈ e.attributes)
    (hk : IsMotion d.kind) (v : AttrValue) (hv : d.value = some v) (h : NotSingleChunk v) :
    diag .directive_invalid_value d.span ∈ check syn st o c :=
  (directive_value_invalid_iff syn st o c d.span).mpr
    ⟨e, he, d, hd, (invalidValue_iff d hk).mpr ⟨v, hv, h⟩, rfl⟩

/-! ## transition.duplicate and transition.conflict -/

/-- A code that depends only on the element, from the rules to the elements of the template. -/
theorem element_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (y : Diagnostic) (hw : watched y.code = true) (ha : y.code ≠ .illegal_await_expression)
    (hn : y.code ≠ .directive_missing_name) (hv : y.code ≠ .directive_invalid_value)
    (Q : Element → Prop) (h1 : ∀ k e, Reported k e y ↔ Q e) :
    y ∈ check syn st o c ↔ ∃ e, InTemplate c e ∧ Q e := by
  rw [mem_check_iff syn st o c y hw ha]
  simp only [h1]
  constructor
  · rintro (⟨v, hv, e, he, h⟩ | ⟨e, he, d, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩)
    · exact ⟨e, (Pkg15Components02.mem_fragVisits_iff st c e).mp ⟨v, hv, he⟩, h⟩
    · exact (hn rfl).elim
    · exact (hv rfl).elim
  · rintro ⟨e, he, h⟩
    obtain ⟨v, hv, he⟩ := (Pkg15Components02.mem_fragVisits_iff st c e).mpr he
    exact .inl ⟨v, hv, e, he, h⟩

/-- **transition.duplicate**: `check` reports `transition_duplicate` for an element exactly when
    a regular element or `svelte:element` that occurs anywhere in the template has two transition
    directives of the same kind, whatever their names and modifiers. (When it also has directives
    that conflict, `first_error_iff` in `Pkg13Transitions01Order.lean` says which code comes first.) -/
theorem transition_duplicate_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (sp : Span) :
    diag .transition_duplicate sp ∈ check syn st o c ↔
      ∃ e, InTemplate c e ∧ RegularLike e ∧ (∃ k, IsTransition k ∧ Twice e k) ∧ e.span = sp := by
  refine element_iff syn st o c _ rfl (by simp [diag]) (by simp [diag]) (by simp [diag]) _ ?_
  intro k e
  constructor
  · intro h
    generalize hy : diag Code.transition_duplicate sp = y at h
    cases h <;> cases hy
    rename_i t hr ht h; exact ⟨hr, ⟨t, ht, h⟩, rfl⟩
  · rintro ⟨hr, ⟨t, ht, h⟩, rfl⟩; exact .duplicate hr ht h

/-- **transition.conflict**: `check` reports `transition_conflict` for an element exactly when a
    regular element or `svelte:element` that occurs anywhere in the template has a `transition:`
    directive and an `in:` or `out:` directive, in either order. -/
theorem transition_conflict_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (sp : Span) :
    diag .transition_conflict sp ∈ check syn st o c ↔
      ∃ e, InTemplate c e ∧ RegularLike e ∧ (Has e .transition ∧ (Has e .in_ ∨ Has e .out)) ∧
        e.span = sp := by
  refine element_iff syn st o c _ rfl (by simp [diag]) (by simp [diag]) (by simp [diag]) _ ?_
  intro k e
  constructor
  · intro h
    generalize hy : diag Code.transition_conflict sp = y at h
    cases h <;> cases hy
    rename_i hr h1 h2; exact ⟨hr, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨hr, ⟨h1, h2⟩, rfl⟩; exact .conflict hr h1 h2

/-! ## transition.component and animate.component -/

/-- **transition.component and animate.component**: for a transition or animate directive of an
    element of the template, `check` reports `component_invalid_directive` for it exactly when the
    element is a component element, `<svelte:component>` or `<svelte:self>`. -/
theorem component_transition_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (hs : DistinctItems c) (e : Element) (he : InTemplate c e) (d : Directive)
    (hd : .directive d ∈ e.attributes) (hk : IsMotion d.kind) :
    diag .component_invalid_directive d.span ∈ check syn st o c ↔ ComponentLike e := by
  rw [component_directive_invalid]
  constructor
  · rintro ⟨e', he', hc, d', hd', -, hsp⟩
    rwa [(hs e' e he' he _ hd' _ hd hsp).1] at hc
  · intro hc
    refine ⟨e, he, hc, d, hd, (otherDirective_iff _).mpr ?_, rfl⟩
    rcases hk with (h | h | h) | h <;> simp [h]

/-- The error half of `component_transition_iff`, without a hypothesis on spans. -/
theorem component_transition_rejected (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (e : Element) (he : InTemplate c e) (hc : ComponentLike e) (d : Directive)
    (hd : .directive d ∈ e.attributes) (hk : IsMotion d.kind) :
    diag .component_invalid_directive d.span ∈ check syn st o c :=
  (component_directive_invalid syn st o c d.span).mpr ⟨e, he, hc, d, hd,
    (otherDirective_iff _).mpr (by rcases hk with (h | h | h) | h <;> simp [h]), rfl⟩

/-! ## animate.duplicate, animate.missing-key and animate.placement -/

/-- **animate.duplicate**: `check` reports `animation_duplicate` for an element exactly when a
    regular element or `svelte:element` that occurs anywhere in the template has more than one
    animate directive, whether or not it is correctly placed. -/
theorem animation_duplicate_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (sp : Span) :
    diag .animation_duplicate sp ∈ check syn st o c ↔
      ∃ e, InTemplate c e ∧ RegularLike e ∧ Twice e .animate ∧ e.span = sp := by
  refine element_iff syn st o c _ rfl (by simp [diag]) (by simp [diag]) (by simp [diag]) _ ?_
  intro k e
  constructor
  · intro h
    generalize hy : diag Code.animation_duplicate sp = y at h
    cases h <;> cases hy
    rename_i hr h; exact ⟨hr, h, rfl⟩
  · rintro ⟨hr, h, rfl⟩; exact .animateTwice hr h

/-- A code that depends on the element and on what its fragment belongs to. -/
theorem placed_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (y : Diagnostic) (hw : watched y.code = true) (ha : y.code ≠ .illegal_await_expression)
    (hn : y.code ≠ .directive_missing_name) (hv : y.code ≠ .directive_invalid_value)
    (Q : Owner → Element → Prop) (h1 : ∀ ow k e, Matches ow k → (Reported k e y ↔ Q ow e)) :
    y ∈ check syn st o c ↔ ∃ ow e, Placed c ow e ∧ Q ow e := by
  rw [mem_check_iff syn st o c y hw ha,
    show (∃ v ∈ fragVisits st c, ∃ e, Node.element e ∈ v.nodes ∧ Reported v.kind e y) ↔ _ from
      frag_iff st c (fun ns k => ∃ e, Node.element e ∈ ns ∧ Reported k e y)
        (fun ns k k' hk hk' ⟨e, he, h⟩ => ⟨e, he, (h1 _ _ e hk').mpr ((h1 _ _ e hk).mp h)⟩)]
  constructor
  · rintro (⟨ow, ns, k, hf, hm, e, he, h⟩ | ⟨e, he, d, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩)
    · exact ⟨ow, e, ⟨ns, hf, he⟩, (h1 _ _ e hm).mp h⟩
    · exact (hn rfl).elim
    · exact (hv rfl).elim
  · rintro ⟨ow, e, ⟨ns, hf, he⟩, h⟩
    obtain ⟨v, -, -, hm, -⟩ := visit_of_frag st hf
    exact .inl ⟨ow, ns, v.kind, hf, hm, e, he, (h1 _ _ e hm).mpr h⟩

/-- **animate.missing-key**: `check` reports `animation_missing_key` for an element exactly when a
    regular element or `svelte:element` with an animate directive is a node of the body fragment or
    of the `{:else}` fragment of an each block of the template, at any depth, that has no key
    expression. A key expression that is the index counts as a key expression, and the number of
    significant nodes of the body does not matter. -/
theorem animation_missing_key_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (sp : Span) :
    diag .animation_missing_key sp ∈ check syn st o c ↔
      ∃ ow e, Placed c ow e ∧ RegularLike e ∧ Has e .animate ∧
        (∃ b, OfEach ow b ∧ b.key = none) ∧ e.span = sp := by
  refine placed_iff syn st o c _ rfl (by simp [diag]) (by simp [diag]) (by simp [diag])
    (fun ow e => RegularLike e ∧ Has e .animate ∧ (∃ b, OfEach ow b ∧ b.key = none) ∧
      e.span = sp) ?_
  intro ow k e hm
  constructor
  · intro h
    generalize hy : diag Code.animation_missing_key sp = y at h
    cases h <;> cases hy
    rename_i n hr h hk
    refine ⟨hr, h, ?_, rfl⟩
    rcases hk with rfl | rfl <;> cases ow <;> simp [Matches] at hm
    · rename_i b; exact ⟨b, .inl rfl, by cases h : b.key <;> simp_all⟩
    · rename_i b; exact ⟨b, .inr rfl, by cases h : b.key <;> simp_all⟩
  · rintro ⟨hr, h, ⟨b, rfl | rfl, hb⟩, rfl⟩
    · exact .missingKey hr h (.inl (by rw [show k = _ from hm, hb]; rfl))
    · exact .missingKey hr h (.inr (by rw [show k = _ from hm, hb]; rfl))

/-- **animate.placement**: `check` reports `animation_invalid_placement` for an element exactly when
    a regular element or `svelte:element` with an animate directive is, in the template of the
    component, either not a node of the body fragment or of the `{:else}` fragment of an each
    block (also when it is inside another element or block within the body), or a node of one of
    these fragments of an each block with a key expression whose body fragment has more than one
    significant node. (An each block without a key expression has `animation_missing_key` instead,
    whatever the number of significant nodes: "`animation_missing_key` checked before the count of
    significant nodes".) -/
theorem animation_placement_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (sp : Span) :
    diag .animation_invalid_placement sp ∈ check syn st o c ↔
      ∃ ow e, Placed c ow e ∧ RegularLike e ∧ Has e .animate ∧
        ((∀ b, ¬ OfEach ow b) ∨ ∃ b, OfEach ow b ∧ b.key ≠ none ∧ TwoSignificant b.body) ∧
        e.span = sp := by
  refine placed_iff syn st o c _ rfl (by simp [diag]) (by simp [diag]) (by simp [diag])
    (fun ow e => RegularLike e ∧ Has e .animate ∧
      ((∀ b, ¬ OfEach ow b) ∨ ∃ b, OfEach ow b ∧ b.key ≠ none ∧ TwoSignificant b.body) ∧
      e.span = sp) ?_
  intro ow k e hm
  constructor
  · intro h
    generalize hy : diag Code.animation_invalid_placement sp = y at h
    cases h <;> cases hy
    · rename_i n hr h hk hn
      refine ⟨hr, h, .inr ?_, rfl⟩
      rcases hk with rfl | rfl <;> cases ow <;> simp [Matches] at hm
      · rename_i b
        exact ⟨b, .inl rfl, by cases h : b.key <;> simp_all, (moreThanOne_iff _).mp (hm.2 ▸ hn)⟩
      · rename_i b
        exact ⟨b, .inr rfl, by cases h : b.key <;> simp_all, (moreThanOne_iff _).mp (hm.2 ▸ hn)⟩
    · rename_i hr h hk
      refine ⟨hr, h, .inl ?_, rfl⟩
      rintro b (rfl | rfl)
      · exact (hk _ _).1 hm
      · exact (hk _ _).2 hm
  · rintro ⟨hr, h, hp | ⟨b, hb, hkey, hn⟩, rfl⟩
    · refine .misplaced hr h (fun keyed n => ⟨?_, ?_⟩)
      · rintro rfl
        cases ow <;> simp [Matches] at hm
        rename_i b; exact hp b (.inl rfl)
      · rintro rfl
        cases ow <;> simp [Matches] at hm
        rename_i b; exact hp b (.inr rfl)
    · have hs : b.key.isSome = true := by cases h : b.key <;> simp_all
      refine .crowded hr h ?_ ((moreThanOne_iff _).mpr hn)
      rcases hb with rfl | rfl
      · exact .inl (by rw [show k = _ from hm, hs])
      · exact .inr (by rw [show k = _ from hm, hs])

/-! ## animate.else-fallback -/

/-- **animate.else-fallback, on the elements of a component**: in a component in which every element
    with an animate directive has only one and is a node of the body or of the `{:else}` fragment of an
    each block that has a key expression and at most one significant node in its body, `check` reports
    no `animation_*` error. The content of the `{:else}` fragment does not matter. -/
theorem animate_else_no_diagnostic (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component)
    (h : ∀ ow e, Placed c ow e → RegularLike e → Has e .animate → ¬ Twice e .animate ∧
      ∃ b, OfEach ow b ∧ b.key ≠ none ∧ ¬ TwoSignificant b.body) :
    ∀ y ∈ check syn st o c, y.code ≠ .animation_invalid_placement ∧
      y.code ≠ .animation_missing_key ∧ y.code ≠ .animation_duplicate := by
  have owner : ∀ {ow b b'}, OfEach ow b → OfEach ow b' → b = b' := by
    rintro ow b b' (rfl | rfl) (h | h) <;> cases h <;> rfl
  rintro ⟨code, sp⟩ hy
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · obtain ⟨ow, e, hp, hr, ha, hc, -⟩ := (animation_placement_iff syn st o c sp).mp hy
    obtain ⟨-, b, hb, -, hn⟩ := h ow e hp hr ha
    rcases hc with hc | ⟨b', hb', -, hn'⟩
    · exact hc b hb
    · exact hn (owner hb' hb ▸ hn')
  · obtain ⟨ow, e, hp, hr, ha, ⟨b', hb', hk'⟩, -⟩ := (animation_missing_key_iff syn st o c sp).mp hy
    obtain ⟨-, b, hb, hk, -⟩ := h ow e hp hr ha
    exact hk (owner hb hb' ▸ hk')
  · obtain ⟨e, he, hr, ht, -⟩ := (animation_duplicate_iff syn st o c sp).mp hy
    obtain ⟨ow, hp⟩ := (inTemplate_iff_placed c e).mp he
    exact (h ow e hp hr ht.has).1 ht

end SvelteStatic.Pkg13Transitions01
