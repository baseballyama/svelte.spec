/-
  Annex D.3 (SvelteStatic), package 13-transitions-01: which error of the transition and animate
  directives of one element comes first (the paragraphs after transition.await and animate.await), and
  the subcommand `check-transitions`.

  `check` reports every code whose condition holds; the clause says more: the directives are checked
  in source order, and the first violation gives the code. `firstError` is this scan; the subcommand
  runs it on every element of the template, next to `check` on the syntax trees of the expressions
  (`treeSyn`).

  * `first_error_iff`: the scan stops at the first directive that violates a rule given the
    directives before it, with the code of the clause (`Violates`)
  * `first_error_none_iff`: it finds an error exactly when `check` has one of the five codes for the
    element, so that the scan and `check` accept the same elements
  * `first_duplicate_iff`, `first_conflict_iff` (transition.duplicate, transition.conflict),
    `misplaced_before_duplicate` (animate.duplicate)
  * `placeError_iff`, `firstErrors_iff`: the same for the whole component, with the placement rules
    stated on the template
-/
import SvelteStatic.Pkg13Transitions01Trees
import SvelteStatic.Command

namespace SvelteStatic.Pkg13Transitions01

open SvelteCore SvelteStatic.Es
open SvelteStatic.Pkg15Components02 (RegularLike isRegularLike_iff mem_dirs)

/-! ## The scan -/

/-- Whether a directive of this kind is an intro directive: `in:` or `transition:`
    (sec-transition-directive-early-errors). -/
def isIntro (k : DirectiveKind) : Bool := k == .in_ || k == .transition

/-- Whether a directive of this kind is an outro directive: `out:` or `transition:`
    (sec-transition-directive-early-errors). -/
def isOutro (k : DirectiveKind) : Bool := k == .out || k == .transition

/-- What the directives before the current one have provided: the kind of the **intro directive** of
    the element, that of its **outro directive**, and whether it has an animate directive
    (sec-transition-directive-early-errors, sec-animate-directive-early-errors). -/
structure Seen where
  intro : Option DirectiveKind := none
  outro : Option DirectiveKind := none
  animate : Bool := false
deriving Repr, Inhabited

/-- The placement rules for an animate directive in a fragment of kind `k`, in the order of the
    clause: the place, then the key, then the count of significant nodes (animate.placement,
    animate.missing-key). -/
def placeError : FragKind → Option Code
  | .eachBody keyed n | .eachElse keyed n =>
    if !keyed then some .animation_missing_key
    else if n > 1 then some .animation_invalid_placement else none
  | _ => some .animation_invalid_placement

/-- The error of one directive, given the directives before it. -/
def directiveError (k : FragKind) (s : Seen) (d : Directive) : Option Code :=
  match (if isIntro d.kind && s.intro.isSome then s.intro
         else if isOutro d.kind then s.outro else none) with
  | some earlier =>
    some (if earlier == d.kind then .transition_duplicate else .transition_conflict)
  | none =>
    if d.kind == .animate then
      match placeError k with
      | some c => some c
      | none => if s.animate then some .animation_duplicate else none
    else none

/-- The state after a directive without an error. -/
def Seen.push (s : Seen) (d : Directive) : Seen :=
  { intro := if isIntro d.kind then some d.kind else s.intro
    outro := if isOutro d.kind then some d.kind else s.outro
    animate := s.animate || d.kind == .animate }

/-- The first error of a list of directives, in source order. -/
def scan (k : FragKind) : Seen → List Directive → Option Code
  | _, [] => none
  | s, d :: ds => match directiveError k s d with
    | some c => some c
    | none => scan k (s.push d) ds

/-- The directives of a start tag, in source order (sec-attributes-syntax). -/
def directives (e : Element) : List Directive :=
  e.attributes.filterMap (fun | .directive d => some d | _ => none)

/-- The first error of the transition and animate directives of the element `e` in a fragment of kind
    `k` (sec-transition-directive-early-errors, sec-animate-directive-early-errors): the rules apply
    to regular elements and `svelte:element`. -/
def firstError (k : FragKind) (e : Element) : Option Code :=
  if Ctx.isRegularLike e then scan k {} (directives e) else none

/-! ## The rules in the words of the clause -/

/-- Two transition directives clash: both are intro directives or both are outro directives. -/
def Clash (a b : DirectiveKind) : Prop :=
  ((a = .in_ ∨ a = .transition) ∧ (b = .in_ ∨ b = .transition)) ∨
    ((a = .out ∨ a = .transition) ∧ (b = .out ∨ b = .transition))

/-- The directive `d`, which follows the directives `pre` of the same element, is an error with the
    code `c`: it is an intro (outro) directive and there is already one, with `transition_duplicate`
    if the earlier directive is of the same kind and `transition_conflict` otherwise; or it is an
    animate directive that is not correctly placed; or it is a correctly placed one and there is
    already an animate directive. -/
inductive Violates (k : FragKind) (pre : List Directive) (d : Directive) : Code → Prop where
  | duplicate {d' : Directive} : d' ∈ pre → Clash d'.kind d.kind → d'.kind = d.kind →
      Violates k pre d .transition_duplicate
  | conflict {d' : Directive} : d' ∈ pre → Clash d'.kind d.kind → d'.kind ≠ d.kind →
      Violates k pre d .transition_conflict
  | place {c : Code} : d.kind = .animate → placeError k = some c → Violates k pre d c
  | again {d' : Directive} : d.kind = .animate → placeError k = none → d' ∈ pre →
      d'.kind = .animate → Violates k pre d .animation_duplicate

/-- No directive of `l` is an error, given the ones before it. -/
def NoError (k : FragKind) (l : List Directive) : Prop :=
  ∀ pre d post, l = pre ++ d :: post → ∀ c, ¬ Violates k pre d c

theorem isIntro_iff (k : DirectiveKind) : isIntro k = true ↔ k = .in_ ∨ k = .transition := by
  cases k <;> decide

theorem isOutro_iff (k : DirectiveKind) : isOutro k = true ↔ k = .out ∨ k = .transition := by
  cases k <;> decide

/-- The state `s` describes the directives `pre`. -/
structure Describes (s : Seen) (pre : List Directive) : Prop where
  intro : ∀ k, s.intro = some k ↔ ∃ d ∈ pre, d.kind = k ∧ isIntro k = true
  outro : ∀ k, s.outro = some k ↔ ∃ d ∈ pre, d.kind = k ∧ isOutro k = true
  animate : s.animate = true ↔ ∃ d ∈ pre, d.kind = .animate

/-- `directiveError` finds exactly the violation of the clause. -/
theorem directiveError_iff {k : FragKind} {s : Seen} {pre : List Directive} (h : Describes s pre)
    (d : Directive) (c : Code) : directiveError k s d = some c ↔ Violates k pre d c := by
  -- the intro directive and the outro directive are determined by the state
  have one : ∀ {d1 : Directive}, d1 ∈ pre → isIntro d1.kind = true → s.intro = some d1.kind :=
    fun h1 h2 => (h.intro _).mpr ⟨_, h1, rfl, h2⟩
  have two : ∀ {d1 : Directive}, d1 ∈ pre → isOutro d1.kind = true → s.outro = some d1.kind :=
    fun h1 h2 => (h.outro _).mpr ⟨_, h1, rfl, h2⟩
  have clashes : ∀ {d1 : Directive}, d1 ∈ pre → Clash d1.kind d.kind →
      directiveError k s d =
        some (if d1.kind = d.kind then .transition_duplicate else .transition_conflict) := by
    intro d1 h1 hc
    unfold directiveError
    cases hs : s.intro with
    | none =>
      have hi : ¬ isIntro d1.kind = true := fun hi => by rw [one h1 hi] at hs; cases hs
      rcases hc with ⟨ha, -⟩ | ⟨ha, hb⟩
      · exact (hi ((isIntro_iff _).mpr ha)).elim
      · rw [two h1 ((isOutro_iff _).mpr ha), (isOutro_iff _).mpr hb]
        simp [kind_beq]
    | some a =>
      by_cases hb : isIntro d.kind = true
      · rw [hb]
        simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, kind_beq]
        -- the earlier intro directive is `d1`, or `d1` is an `out:` before a `transition:`
        rcases hc with ⟨ha, -⟩ | ⟨ha, hb'⟩
        · rw [one h1 ((isIntro_iff _).mpr ha)] at hs; cases hs; rfl
        · rcases ha with ha | ha
          · have hd : d.kind = .transition := by
              rcases (isIntro_iff _).mp hb with h | h <;> rcases hb' with h' | h' <;>
                simp_all
            -- `a` is not `transition`: that would also be the outro directive
            have : a ≠ .transition := by
              rintro rfl
              obtain ⟨d2, h2, h3, -⟩ := (h.intro _).mp hs
              have := two h2 (by rw [h3]; rfl)
              rw [two h1 (by rw [ha]; rfl), ha, h3] at this
              cases this
            simp [hd, ha, this]
          · rw [one h1 (by rw [ha]; rfl)] at hs; cases hs; rfl
      · have hb' : isOutro d.kind = true := by
          rcases hc with ⟨-, hb'⟩ | ⟨-, hb'⟩
          · exact (hb ((isIntro_iff _).mpr hb')).elim
          · exact (isOutro_iff _).mpr hb'
        have ha : isOutro d1.kind = true := by
          rcases hc with ⟨-, hb'⟩ | ⟨ha, -⟩
          · exact (hb ((isIntro_iff _).mpr hb')).elim
          · exact (isOutro_iff _).mpr ha
        rw [two h1 ha]
        simp [hb, hb', kind_beq]
  constructor
  · intro hd
    by_cases hc : ∃ d1 ∈ pre, Clash d1.kind d.kind
    · obtain ⟨d1, h1, hc⟩ := hc
      rw [clashes h1 hc] at hd
      cases hd
      split
      · rename_i he; exact .duplicate h1 hc he
      · rename_i he; exact .conflict h1 hc he
    · unfold directiveError at hd
      split at hd
      · rename_i a ha
        refine (hc ?_).elim
        split at ha
        · rename_i hb
          simp only [Bool.and_eq_true] at hb
          obtain ⟨d1, h1, rfl, h2⟩ := (h.intro _).mp ha
          exact ⟨d1, h1, .inl ⟨(isIntro_iff _).mp h2, (isIntro_iff _).mp hb.1⟩⟩
        · split at ha
          · rename_i hb
            obtain ⟨d1, h1, rfl, h2⟩ := (h.outro _).mp ha
            exact ⟨d1, h1, .inr ⟨(isOutro_iff _).mp h2, (isOutro_iff _).mp hb⟩⟩
          · cases ha
      · split at hd
        · rename_i hk
          replace hk := (kind_beq _ _).mp hk
          split at hd
          · rename_i c' hp; cases hd; exact .place hk hp
          · rename_i hp
            split at hd
            · rename_i ha
              cases hd
              obtain ⟨d1, h1, h2⟩ := h.animate.mp ha
              exact .again hk hp h1 h2
            · cases hd
        · cases hd
  · intro hv
    cases hv with
    | duplicate h1 hc he => rw [clashes h1 hc, ite_eq_left he]
    | conflict h1 hc he => rw [clashes h1 hc, ite_eq_right he]
    | place hk hp => simp [directiveError, hk, isIntro, isOutro, hp, kind_beq]
    | again hk hp h1 h2 =>
      simp [directiveError, hk, isIntro, isOutro, hp, h.animate.mpr ⟨_, h1, h2⟩, kind_beq]

/-- The state after a directive without an error describes the longer list. -/
theorem Describes.push {k : FragKind} {s : Seen} {pre : List Directive} (h : Describes s pre)
    {d : Directive} (hn : directiveError k s d = none) : Describes (s.push d) (pre ++ [d]) := by
  have no : ∀ d1 ∈ pre, ¬ Clash d1.kind d.kind := by
    intro d1 h1 hc
    by_cases he : d1.kind = d.kind
    · rw [(directiveError_iff h d _).mpr (.duplicate h1 hc he)] at hn; cases hn
    · rw [(directiveError_iff h d _).mpr (.conflict h1 hc he)] at hn; cases hn
  constructor
  · intro a
    unfold Seen.push
    simp only [List.mem_append, List.mem_singleton]
    by_cases hi : isIntro d.kind = true
    · simp only [hi, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨d, .inr rfl, rfl, hi⟩
      · rintro ⟨d1, h1 | rfl, rfl, h2⟩
        · exact (no d1 h1 (.inl ⟨(isIntro_iff _).mp h2, (isIntro_iff _).mp hi⟩)).elim
        · rfl
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, h.intro]
      constructor
      · rintro ⟨d1, h1, h2⟩; exact ⟨d1, .inl h1, h2⟩
      · rintro ⟨d1, h1 | rfl, rfl, h2⟩
        · exact ⟨d1, h1, rfl, h2⟩
        · exact (hi h2).elim
  · intro a
    unfold Seen.push
    simp only [List.mem_append, List.mem_singleton]
    by_cases hi : isOutro d.kind = true
    · simp only [hi, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨d, .inr rfl, rfl, hi⟩
      · rintro ⟨d1, h1 | rfl, rfl, h2⟩
        · exact (no d1 h1 (.inr ⟨(isOutro_iff _).mp h2, (isOutro_iff _).mp hi⟩)).elim
        · rfl
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, h.outro]
      constructor
      · rintro ⟨d1, h1, h2⟩; exact ⟨d1, .inl h1, h2⟩
      · rintro ⟨d1, h1 | rfl, rfl, h2⟩
        · exact ⟨d1, h1, rfl, h2⟩
        · exact (hi h2).elim
  · unfold Seen.push
    simp only [List.mem_append, List.mem_singleton, Bool.or_eq_true, kind_beq, h.animate]
    constructor
    · rintro (⟨d1, h1, h2⟩ | h2)
      · exact ⟨d1, .inl h1, h2⟩
      · exact ⟨d, .inr rfl, h2⟩
    · rintro ⟨d1, h1 | rfl, h2⟩
      · exact .inl ⟨d1, h1, h2⟩
      · exact .inr h2

/-- The scan after the directives `pre`, none of which is an error. -/
theorem scan_iff (k : FragKind) : ∀ (l : List Directive) (s : Seen) (pre : List Directive),
    Describes s pre → NoError k pre → ∀ c, scan k s l = some c ↔
      ∃ m d post, l = m ++ d :: post ∧ NoError k (pre ++ m) ∧ Violates k (pre ++ m) d c := by
  intro l
  induction l with
  | nil => intro s pre _ _ c; simp [scan]
  | cons d l ih =>
    intro s pre hs hp c
    unfold scan
    cases hd : directiveError k s d with
    | some c' =>
      have hv := (directiveError_iff hs d c').mp hd
      constructor
      · intro h; cases h
        exact ⟨[], d, l, rfl, by simpa using hp, by simpa using hv⟩
      · rintro ⟨m, d1, post, h, h1, h2⟩
        cases m with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [List.append_nil] at h2
          have := (directiveError_iff hs d c).mpr h2
          rw [hd] at this; cases this; rfl
        | cons m0 m =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact (h1 pre d m rfl c' hv).elim
    | none =>
      have hp' : NoError k (pre ++ [d]) := by
        intro p1 d1 p2 h c' hv
        rcases List.append_eq_append_iff.mp h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
        · cases a with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h2
            obtain ⟨rfl, -⟩ := h2
            rw [List.append_nil] at h1
            subst h1
            rw [(directiveError_iff hs d c').mpr hv] at hd; cases hd
          | cons a0 a => simp at h2
        · cases a with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h2
            obtain ⟨rfl, -⟩ := h2
            rw [List.append_nil] at h1
            subst h1
            rw [(directiveError_iff hs d1 c').mpr hv] at hd; cases hd
          | cons a0 a =>
            simp only [List.cons_append, List.cons.injEq] at h2
            obtain ⟨rfl, -⟩ := h2
            exact hp p1 d1 a h1 c' hv
      simp only
      rw [ih _ _ (hs.push hd) hp' c]
      constructor
      · rintro ⟨m, d1, post, rfl, h1, h2⟩
        rw [List.append_assoc] at h1 h2
        exact ⟨d :: m, d1, post, rfl, h1, h2⟩
      · rintro ⟨m, d1, post, h, h1, h2⟩
        cases m with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [List.append_nil] at h2
          rw [(directiveError_iff hs d c).mpr h2] at hd; cases hd
        | cons m0 m =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨m, d1, post, rfl, by rw [List.append_assoc]; exact h1,
            by rw [List.append_assoc]; exact h2⟩

theorem noError_nil (k : FragKind) : NoError k [] := by
  intro pre d post h; cases pre <;> cases h

theorem describes_nil : Describes {} [] := by constructor <;> simp

/-- **The first error of an element** (the paragraph after transition.await, "The checks for duplicates
    and conflicts are made in source order", and the one after animate.await, "The rules are checked
    for each animate directive in source order"): `firstError` is `c` exactly when a directive of the
    element violates a rule with the code `c` given the directives before it, and none of these is an
    error. -/
theorem first_error_iff (k : FragKind) (e : Element) (c : Code) :
    firstError k e = some c ↔ RegularLike e ∧ ∃ pre d post, directives e = pre ++ d :: post ∧
      NoError k pre ∧ Violates k pre d c := by
  unfold firstError
  rw [← isRegularLike_iff]
  by_cases hr : Ctx.isRegularLike e = true
  · rw [ite_eq_left hr, scan_iff k _ _ [] describes_nil (noError_nil k)]
    simp [hr]
  · rw [ite_eq_right hr]; simp [hr]

/-- transition.duplicate, transition.conflict: which code comes first. The first error of an element
    is `transition_duplicate` exactly when the first directive that is an error comes after a
    transition directive of the same kind. In `in:a in:b transition:c` this is `in:b`. -/
theorem first_duplicate_iff (k : FragKind) (e : Element) :
    firstError k e = some .transition_duplicate ↔ RegularLike e ∧
      ∃ pre d post, directives e = pre ++ d :: post ∧ NoError k pre ∧ IsTransition d.kind ∧
        ∃ d' ∈ pre, d'.kind = d.kind := by
  rw [first_error_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨pre, d, post, h, hn, hv⟩
    refine ⟨pre, d, post, h, hn, ?_⟩
    cases hv with
    | duplicate h1 hc he =>
      refine ⟨?_, _, h1, he⟩
      rcases hc with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> simp [IsTransition, h]
    | place _ hp => unfold placeError at hp; split at hp <;> (try split at hp) <;> (try split at hp) <;> cases hp
  · rintro ⟨pre, d, post, h, hn, ht, d', h1, he⟩
    refine ⟨pre, d, post, h, hn, .duplicate h1 ?_ he⟩
    rw [he]
    rcases ht with h | h | h <;> simp [Clash, h]

/-- transition.conflict: the first error of an element is `transition_conflict` exactly when the first
    directive that is an error clashes with an earlier directive of another kind. In
    `in:a transition:b transition:c` this is `transition:b`, although `transition:c` repeats a
    kind. -/
theorem first_conflict_iff (k : FragKind) (e : Element) :
    firstError k e = some .transition_conflict ↔ RegularLike e ∧
      ∃ pre d post, directives e = pre ++ d :: post ∧ NoError k pre ∧
        ∃ d' ∈ pre, Clash d'.kind d.kind ∧ d'.kind ≠ d.kind := by
  rw [first_error_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨pre, d, post, h, hn, hv⟩
    refine ⟨pre, d, post, h, hn, ?_⟩
    cases hv with
    | conflict h1 hc he => exact ⟨_, h1, hc, he⟩
    | place _ hp => unfold placeError at hp; split at hp <;> (try split at hp) <;> (try split at hp) <;> cases hp
  · rintro ⟨pre, d, post, h, hn, d', h1, hc, he⟩
    exact ⟨pre, d, post, h, hn, .conflict h1 hc he⟩

/-- animate.duplicate: "For an element with two animate directives that is not correctly placed, the
    code is that of the placement error": in a fragment in which an animate directive is misplaced,
    `animation_duplicate` is never the first error. -/
theorem misplaced_before_duplicate (k : FragKind) (e : Element) (h : placeError k ≠ none) :
    firstError k e ≠ some .animation_duplicate := by
  rw [ne_eq, first_error_iff]
  rintro ⟨-, pre, d, post, -, -, hv⟩
  cases hv with
  | place _ hp => unfold placeError at hp; split at hp <;> (try split at hp) <;> (try split at hp) <;> cases hp
  | again _ hp => exact h hp

/-! ## The scan and `check` -/

/-- The five codes of the scan. -/
def ordered : Code → Bool
  | .transition_duplicate | .transition_conflict | .animation_invalid_placement
  | .animation_missing_key | .animation_duplicate => true
  | _ => false

theorem count_directives (k : DirectiveKind) (e : Element) :
    Twice e k ↔ ∃ a x m y r, directives e = a ++ x :: (m ++ y :: r) ∧ x.kind = k ∧ y.kind = k := by
  rw [← count_gt_one]
  refine (two_iff (fun d : Directive => d.kind == k) _).trans ?_
  simp only [kind_beq]
  exact Iff.rfl

theorem has_directives (k : DirectiveKind) (e : Element) :
    Has e k ↔ ∃ d ∈ directives e, d.kind = k := by
  constructor
  · rintro ⟨d, h, hk⟩; exact ⟨d, mem_dirs.mpr h, hk⟩
  · rintro ⟨d, h, hk⟩; exact ⟨d, mem_dirs.mp h, hk⟩

/-- **The scan reports what `check` reports**: the first error of an element is one of the codes that
    `check` gives for it. -/
theorem first_error_reported (k : FragKind) (e : Element) (c : Code)
    (h : firstError k e = some c) : ordered c = true ∧ Reported k e (diag c e.span) := by
  obtain ⟨hr, pre, d, post, hd, -, hv⟩ := (first_error_iff k e c).mp h
  have hmem : d ∈ directives e := by simp [hd]
  have pmem : ∀ {x}, x ∈ pre → x ∈ directives e := fun hx => by simp [hd, hx]
  have twice : ∀ {d' : Directive}, d' ∈ pre → d'.kind = d.kind → Twice e d.kind := by
    intro d' h1 he
    obtain ⟨a, m, rfl⟩ := List.append_of_mem h1
    exact (count_directives _ _).mpr ⟨a, d', m, d, post, by simp [hd], he, rfl⟩
  cases hv with
  | @duplicate d' h1 hc he =>
    refine ⟨rfl, .duplicate hr ?_ (twice h1 he)⟩
    rcases hc with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> simp [IsTransition, h]
  | @conflict d' h1 hc he =>
    have has : ∀ {x : Directive} {j}, x ∈ directives e → x.kind = j → Has e j := fun hx hj =>
      (has_directives _ _).mpr ⟨_, hx, hj⟩
    refine ⟨rfl, ?_⟩
    rcases hc with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩
    · exact (he (ha.trans hb.symm)).elim
    · exact .conflict hr (has hmem hb) (.inl (has (pmem h1) ha))
    · exact .conflict hr (has (pmem h1) ha) (.inl (has hmem hb))
    · exact (he (ha.trans hb.symm)).elim
    · exact (he (ha.trans hb.symm)).elim
    · exact .conflict hr (has hmem hb) (.inr (has (pmem h1) ha))
    · exact .conflict hr (has (pmem h1) ha) (.inr (has hmem hb))
    · exact (he (ha.trans hb.symm)).elim
  | place hk hp =>
    have ha : Has e .animate := (has_directives _ _).mpr ⟨_, hmem, hk⟩
    unfold placeError at hp
    split at hp
    · rename_i keyed n
      cases keyed with
      | false => simp at hp; subst hp; exact ⟨rfl, .missingKey hr ha (.inl rfl)⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        split at hp
        · rename_i hn; cases hp; exact ⟨rfl, .crowded hr ha (.inl rfl) hn⟩
        · cases hp
    · rename_i keyed n
      cases keyed with
      | false => simp at hp; subst hp; exact ⟨rfl, .missingKey hr ha (.inr rfl)⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        split at hp
        · rename_i hn; cases hp; exact ⟨rfl, .crowded hr ha (.inr rfl) hn⟩
        · cases hp
    · rename_i h1 h2
      cases hp
      exact ⟨rfl, .misplaced hr ha (fun b n => ⟨h1 b n, h2 b n⟩)⟩
  | again hk hp h1 h2 =>
    exact ⟨rfl, .animateTwice hr (hk ▸ twice h1 (h2.trans hk.symm))⟩

/-- **The scan accepts exactly the elements that `check` accepts**: there is no first error exactly
    when `check` has none of the five codes for the element. So the set of codes of `check` and the
    order of the clause agree on which programs are rejected. -/
theorem first_error_none_iff (x : Ctx) (v : FragVisit) (ign : List String) (e : Element) :
    firstError v.kind e = none ↔ ∀ y ∈ x.elementDiags v ign e, ordered y.code = false := by
  constructor
  · intro h y hy
    cases ho : ordered y.code with
    | false => rfl
    | true =>
      exfalso
      have hw : watched y.code = true := by
        obtain ⟨code, sp⟩ := y; cases code <;> first | rfl | (cases ho; done)
      have hrep := (mem_elementDiags_iff x v ign e y hw).mp hy
      -- a violation at some directive makes the scan stop
      have stop : ∀ {pre d post c}, RegularLike e → directives e = pre ++ d :: post →
          Violates v.kind pre d c → False := by
        intro pre d post c hr hd hv
        have key : ∀ (n : Nat) (pre : List Directive) (d : Directive) (post : List Directive)
            (c : Code), pre.length ≤ n → directives e = pre ++ d :: post → Violates v.kind pre d c →
            False := by
          intro n
          induction n with
          | zero =>
            intro pre d post c hl hd hv
            have : pre = [] := List.length_eq_zero_iff.mp (by omega)
            subst this
            have := (first_error_iff v.kind e c).mpr ⟨hr, [], d, post, hd, noError_nil _, hv⟩
            rw [h] at this; cases this
          | succ n ih =>
            intro pre d post c hl hd hv
            by_cases hn : NoError v.kind pre
            · have := (first_error_iff v.kind e c).mpr ⟨hr, pre, d, post, hd, hn, hv⟩
              rw [h] at this; cases this
            · refine hn (fun p1 d1 p2 hp c' hv' => ?_)
              refine ih p1 d1 (p2 ++ d :: post) c' ?_ (by rw [hd, hp]; simp) hv'
              have := congrArg List.length hp
              simp only [List.length_append, List.length_cons] at this
              omega
        exact key _ pre d post c (Nat.le_refl _) hd hv
      -- an animate directive that is misplaced
      have placed : RegularLike e → Has e .animate → placeError v.kind ≠ none → False := by
        intro hr ha hp
        obtain ⟨d, hd, hk⟩ := (has_directives _ _).mp ha
        obtain ⟨pre, post, hd⟩ := List.append_of_mem hd
        cases hc : placeError v.kind with
        | none => exact hp hc
        | some c => exact stop hr hd (.place hk hc)
      cases hrep with
      | name => cases ho
      | value => cases ho
      | duplicate hr ht h2 =>
        obtain ⟨a, d1, m, d2, r, hd, h1, h2⟩ := (count_directives _ _).mp h2
        refine stop (pre := a ++ d1 :: m) (d := d2) (post := r) hr (by simp [hd])
          (.duplicate (d' := d1) (by simp) ?_ (h1.trans h2.symm))
        rw [h1, h2]
        rcases ht with rfl | rfl | rfl <;> simp [Clash]
      | conflict hr h1 h2 =>
        obtain ⟨d1, hd1, hk1⟩ := (has_directives _ _).mp h1
        have : ∃ d2 ∈ directives e, d2.kind = .in_ ∨ d2.kind = .out := by
          rcases h2 with h2 | h2 <;> obtain ⟨d2, hd2, hk2⟩ := (has_directives _ _).mp h2
          · exact ⟨d2, hd2, .inl hk2⟩
          · exact ⟨d2, hd2, .inr hk2⟩
        obtain ⟨d2, hd2, hk2⟩ := this
        have hne : d1.kind ≠ d2.kind := by rw [hk1]; rcases hk2 with h | h <;> rw [h] <;> simp
        have hc : Clash d1.kind d2.kind := by rw [hk1]; rcases hk2 with h | h <;> rw [h] <;> simp [Clash]
        have hc' : Clash d2.kind d1.kind := by rw [hk1]; rcases hk2 with h | h <;> rw [h] <;> simp [Clash]
        obtain ⟨pre, post, hd⟩ := List.append_of_mem hd1
        rw [hd, List.mem_append, List.mem_cons] at hd2
        rcases hd2 with hd2 | rfl | hd2
        · exact stop hr hd (.conflict hd2 hc' (Ne.symm hne))
        · exact hne rfl
        · obtain ⟨m, r, rfl⟩ := List.append_of_mem hd2
          exact stop (pre := pre ++ d1 :: m) (post := r) hr (by simp [hd])
            (.conflict (d' := d1) (by simp) hc hne)
      | missingKey hr ha hk => exact placed hr ha (by rcases hk with hk | hk <;> simp [placeError, hk])
      | crowded hr ha hk hn =>
        exact placed hr ha (by rcases hk with hk | hk <;> simp [placeError, hk, hn])
      | misplaced hr ha hk =>
        refine placed hr ha ?_
        unfold placeError
        split
        · rename_i b n h; exact ((hk b n).1 h).elim
        · rename_i b n h; exact ((hk b n).2 h).elim
        · simp
      | animateTwice hr h2 =>
        have ha := h2.has
        cases hp : placeError v.kind with
        | some c => exact placed hr ha (by simp [hp])
        | none =>
          obtain ⟨a, d1, m, d2, r, hd, h1, h2⟩ := (count_directives _ _).mp h2
          exact stop (pre := a ++ d1 :: m) (d := d2) (post := r) hr (by simp [hd])
            (.again (d' := d1) h2 hp (by simp) h1)
  · intro h
    cases hf : firstError v.kind e with
    | none => rfl
    | some c =>
      obtain ⟨ho, hrep⟩ := first_error_reported _ _ _ hf
      have hw : watched c = true := by cases c <;> first | rfl | (cases ho; done)
      have := h _ ((mem_elementDiags_iff x v ign e (diag c e.span) hw).mpr hrep)
      rw [show ordered (diag c e.span).code = true from ho] at this; cases this

/-! ## The subcommand -/

/-- The first error of the transition and animate directives of every element of the template that has
    one, in the order of the visit (`firstError`; sec-annex-d-static-executable). -/
def firstErrors (st : JsStatic) (c : Component) : List Diagnostic :=
  (fragVisits st c).flatMap (fun v => v.nodes.filterMap (fun
    | .element e => (firstError v.kind e).map (fun code => diag code e.span)
    | _ => none))

/-- Every entry of `firstErrors` is a diagnostic of `check`. -/
theorem firstErrors_check (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    ∀ y ∈ firstErrors st c, y ∈ check syn st o c := by
  intro y hy
  obtain ⟨v, hv, hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨n, hn, hy⟩ := List.mem_filterMap.mp hy
  split at hy
  · rename_i e
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨ho, hr⟩ := first_error_reported _ _ _ hc
    have hw : watched c' = true := by cases c' <;> first | rfl | (cases ho; done)
    exact (mem_check_iff syn st o c _ hw (by rintro h; rw [show c' = _ from h] at ho; cases ho)).mpr
      (.inl ⟨v, hv, e, hn, hr⟩)
  · cases hy

/-- The placement error of an animate directive, in the words of the clause: outside of the fragments of
    each blocks, `animation_invalid_placement`; in a fragment of an each block without a key expression,
    `animation_missing_key`; and with a key expression, `animation_invalid_placement` when its body has
    more than one significant node ("with `animation_missing_key` checked before the count of
    significant nodes"). -/
inductive PlaceViolates (o : Owner) : Code → Prop where
  | outside : (∀ b, ¬ OfEach o b) → PlaceViolates o .animation_invalid_placement
  | noKey {b : EachBlock} : OfEach o b → b.key = none → PlaceViolates o .animation_missing_key
  | crowded {b : EachBlock} : OfEach o b → b.key ≠ none → TwoSignificant b.body →
      PlaceViolates o .animation_invalid_placement

/-- `placeError`, which reads the kind that the walk of the model gives to a fragment, is
    `PlaceViolates` for what the fragment belongs to (animate.placement, animate.missing-key). -/
theorem placeError_iff {o : Owner} {k : FragKind} (h : Matches o k) (c : Code) :
    placeError k = some c ↔ PlaceViolates o c := by
  have owner : ∀ {b b'}, OfEach o b → OfEach o b' → b = b' := by
    rintro b b' (rfl | rfl) (h | h) <;> cases h <;> rfl
  have each : ∀ b, OfEach o b →
      (placeError k = some c ↔ PlaceViolates o c) := by
    intro b hb
    have hk : placeError k = if !b.key.isSome then some .animation_missing_key
        else if (b.body.filter nodeSignificant).length > 1 then some .animation_invalid_placement
        else none := by
      rcases hb with rfl | rfl <;> (rw [show k = _ from h]; rfl)
    rw [hk]
    constructor
    · intro hc
      split at hc
      · rename_i hn; cases hc; exact .noKey hb (by simpa using hn)
      · rename_i hn
        split at hc
        · rename_i h1; cases hc
          exact .crowded hb (by intro h; simp [h] at hn) ((moreThanOne_iff _).mp h1)
        · cases hc
    · intro hc
      cases hc with
      | outside h => exact (h b hb).elim
      | noKey h hn => rw [owner hb h]; simp [hn]
      | crowded h hn h2 =>
        rw [owner hb h, ite_eq_right, ite_eq_left ((moreThanOne_iff _).mpr h2)]
        cases hs : (EachBlock.key _) <;> simp_all
  have other : (∀ b, ¬ OfEach o b) → placeError k = some .animation_invalid_placement →
      (placeError k = some c ↔ PlaceViolates o c) := by
    intro hn hp
    rw [hp]
    constructor
    · rintro h; cases h; exact .outside hn
    · intro h
      cases h with
      | outside => rfl
      | noKey h => exact (hn _ h).elim
      | crowded => rfl
  cases o with
  | eachBody b => exact each b (.inl rfl)
  | eachElse b => exact each b (.inr rfl)
  | root => exact other (by rintro b (h | h) <;> cases h) (by rw [show k = _ from h]; rfl)
  | element e => exact other (by rintro b (h | h) <;> cases h) (by rw [show k = _ from h]; rfl)
  | block =>
    refine other (by rintro b (h | h) <;> cases h) ?_
    rcases h with h | h | h | h | h | h | h <;> rw [h] <;> rfl

/-- **The first errors of a component** (the order paragraphs of
    sec-transition-directive-early-errors and sec-animate-directive-early-errors): the list that
    `check-transitions` gives has the code `c` at a span exactly when a regular element or
    `svelte:element` at that span, in a fragment of the template that belongs to `o`, has a directive
    that is an error with the code `c` given the directives before it, none of which is an error.
    The fragment is the one of the template (`Frag`), and an animate directive is misplaced as
    `PlaceViolates` says. -/
theorem firstErrors_iff (st : JsStatic) (comp : Component) (c : Code) (sp : Span) :
    diag c sp ∈ firstErrors st comp ↔ ∃ o e k, Placed comp o e ∧ Matches o k ∧ RegularLike e ∧
      e.span = sp ∧ ∃ pre d post, directives e = pre ++ d :: post ∧ NoError k pre ∧
        Violates k pre d c := by
  have h1 : diag c sp ∈ firstErrors st comp ↔ ∃ v ∈ fragVisits st comp, ∃ e,
      Node.element e ∈ v.nodes ∧ firstError v.kind e = some c ∧ e.span = sp := by
    unfold firstErrors
    simp only [List.mem_flatMap, List.mem_filterMap]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨n, hn, h⟩
      split at h
      · rename_i e
        obtain ⟨c', hc, h⟩ := Option.map_eq_some_iff.mp h
        cases h; exact ⟨e, hn, hc, rfl⟩
      · cases h
    · rintro ⟨e, hn, hc, rfl⟩
      exact ⟨_, hn, by simp only [hc, Option.map_some]⟩
  rw [h1, frag_iff st comp (fun ns k => ∃ e, Node.element e ∈ ns ∧ firstError k e = some c ∧
    e.span = sp)]
  · constructor
    · rintro ⟨o, ns, k, hf, hm, e, he, hc, hs⟩
      obtain ⟨hr, h⟩ := (first_error_iff k e c).mp hc
      exact ⟨o, e, k, ⟨ns, hf, he⟩, hm, hr, hs, h⟩
    · rintro ⟨o, e, k, ⟨ns, hf, he⟩, hm, hr, hs, h⟩
      exact ⟨o, ns, k, hf, hm, e, he, (first_error_iff k e c).mpr ⟨hr, h⟩, hs⟩
  · rintro ns k k' hk hk' ⟨e, he, hc, hs⟩
    refine ⟨e, he, ?_, hs⟩
    have : placeError k = placeError k' := by
      rcases hk with h | h | h | h | h | h | h <;> rcases hk' with h' | h' | h' | h' | h' | h' | h' <;>
        rw [h, h'] <;> rfl
    have scans : ∀ (l : List Directive) (s : Seen), scan k s l = scan k' s l := by
      intro l
      induction l with
      | nil => intro s; rfl
      | cons d l ih => intro s; simp only [scan, directiveError, this, ih]
    rw [← hc]
    unfold firstError
    rw [scans]

/-- One input of `check-transitions`: the output of `check` on the oracle that reads `await` from the
    syntax trees `es` (`treeSyn`), with `first`, the first error of each element that has one,
    `awaitCode`, the code of an `await` in a parameters expression, and the expressions of directives
    without a syntax tree (sec-annex-d-static-executable). -/
def runTransitions (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let gs : List PlacedGroup ← match j.getObjVal? "es" with
    | .ok Lean.Json.null | .error _ => pure []
    | .ok v => Lean.fromJson? v
  let syn := treeSyn gs i.«syntax».toJsSyntax
  let st := i.«static».toJsStatic
  let mode := determineMode syn st i.options i.component
  let missing := (fragOccs st i.component).filter (fun f => match f.role with
    | .directive .. => (treesIn gs f.js).isEmpty
    | _ => false)
  return Lean.Json.mkObj
    [("mode", Lean.toJson mode),
     ("diagnostics", Lean.Json.arr
       ((check syn st i.options i.component).map Diagnostic.toJson).toArray),
     ("first", Lean.Json.arr ((firstErrors st i.component).map Diagnostic.toJson).toArray),
     ("awaitCode", (diag (awaitCode i.options.experimentalAsync mode) ⟨0, 0⟩).toJson),
     ("missingTrees", Lean.toJson (missing.map (·.js.text)))]

/-- The subcommand `check-transitions` (sec-annex-d-core-executable). -/
def checkTransitionsCommand : Command where
  name := "check-transitions"
  summary := "`check`, and for each element the first error of its transition and animate " ++
    "directives in source order (input: as for check, or an array)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runTransitions x with
        | .ok o => pure o
        | .error e => pure (Lean.Json.mkObj [("error", Lean.Json.str e)]))
      return Lean.Json.arr outs.toArray
    | _ => runTransitions j

end SvelteStatic.Pkg13Transitions01
