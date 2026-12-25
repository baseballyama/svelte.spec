/-
  Annex D.3 (SvelteStatic), work package 13-transitions-02: what a transition or animate directive
  adds to the rules of an element (transition.syntax, animate.syntax), and modifiers that no rule
  reads (transition.modifier.local, animate.syntax).

  * `strip e` is the element without its `transition:`, `in:`, `out:` and `animate:` directives.
    `motion_strip`: on a regular element or `svelte:element`, in every component, mode and place,
    the rules of `check` for the element report what they report for `strip e` and the early errors
    of sec-transition-directive-early-errors and sec-animate-directive-early-errors (`Reported`),
    and nothing else.
  * `check_modifiers`: `check` gives the same diagnostics for every component whatever modifiers its
    motion directives have.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg13Transitions02Element

namespace SvelteStatic.Pkg13Transitions02

open SvelteCore Ctx
open Pkg13Transitions01 (IsMotion IsTransition Reported watched mem_elementDiags_iff Clean Has Twice
  NotSingleChunk invalidValue_iff)
open Pkg15Components02 (RegularLike isRegularLike_iff)

/-! ## Modifiers (transition.modifier.local, animate.syntax) -/

/-- A directive with other modifiers. -/
def withModifiers (g : Directive → List String) (d : Directive) : Directive :=
  { d with modifiers := g d }

theorem keeps_modifiers (g : Directive → List String) : KeepsCheck id (withModifiers g) where
  kind _ _ := rfl
  motion _ h := .inl h
  other _ _ := rfl
  name _ _ := rfl
  nameSpan _ _ := rfl
  span _ _ := rfl
  invalid _ _ := rfl
  isNone _ _ := rfl
  single _ _ := rfl
  exprs _ _ := rfl
  text _ _ := rfl

/-- **transition.modifier.local, "it is not an error"; animate.syntax, "modifiers are accepted and
    ignored"**: for every component and every choice `g` of modifiers for its transition and
    animate directives, on elements at any depth, `check` reports the same errors and warnings, at
    the same positions, as with the modifiers that are written. With `g` constantly `[]`: a
    component with unknown modifiers is rejected only if the component without them is. -/
theorem check_modifiers (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (g : Directive → List String) :
    check syn st o (mapMotion (withModifiers g) c) = check syn st o c :=
  check_mapMotion (keeps_modifiers g) syn st o c
    (sameMotion_of_kind (keeps_modifiers g).toKeepsName (fun _ => rfl) _)

/-! ## The element without its motion directives -/

/-- Whether an item of a start tag is a transition directive or an animate directive. -/
def isMotion : AttrItem → Bool
  | .directive d => decide (IsMotion d.kind)
  | _ => false

theorem isMotion_iff (i : AttrItem) : isMotion i = true ↔ ∃ d, i = .directive d ∧ IsMotion d.kind := by
  cases i with
  | directive d => simp [isMotion]
  | _ => simp [isMotion]

/-- The element without its transition and animate directives (sec-transition-directive,
    sec-animate-directive). -/
def strip (e : Element) : Element :=
  { e with attributes := e.attributes.filter (fun i => !isMotion i) }

/-- The directives that are not transition or animate directives. -/
def rest (l : List Directive) : List Directive := l.filter (fun d => !decide (IsMotion d.kind))

section
variable {β : Type}

theorem strip_filterMap {g : AttrItem → Option β} (h : ∀ d, IsMotion d.kind → g (.directive d) = none)
    (l : List AttrItem) : (l.filter (fun i => !isMotion i)).filterMap g = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases hi : isMotion i with
    | true =>
      obtain ⟨d, rfl, hd⟩ := (isMotion_iff i).mp hi
      rw [List.filter_cons_of_neg (by simp [hi]), List.filterMap_cons_none (h d hd), ih]
    | false =>
      rw [List.filter_cons_of_pos (by simp [hi]), List.filterMap_cons, List.filterMap_cons, ih]

theorem strip_any {g : AttrItem → Bool} (h : ∀ d, IsMotion d.kind → g (.directive d) = false)
    (l : List AttrItem) : (l.filter (fun i => !isMotion i)).any g = l.any g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases hi : isMotion i with
    | true =>
      obtain ⟨d, rfl, hd⟩ := (isMotion_iff i).mp hi
      rw [List.filter_cons_of_neg (by simp [hi]), List.any_cons, h d hd, ih, Bool.false_or]
    | false => rw [List.filter_cons_of_pos (by simp [hi]), List.any_cons, List.any_cons, ih]

theorem strip_findSome {g : AttrItem → Option β}
    (h : ∀ d, IsMotion d.kind → g (.directive d) = none) (l : List AttrItem) :
    (l.filter (fun i => !isMotion i)).findSome? g = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases hi : isMotion i with
    | true =>
      obtain ⟨d, rfl, hd⟩ := (isMotion_iff i).mp hi
      rw [List.filter_cons_of_neg (by simp [hi]), List.findSome?_cons, h d hd, ih]
    | false => rw [List.filter_cons_of_pos (by simp [hi]), List.findSome?_cons, List.findSome?_cons, ih]

theorem strip_dirs {g : AttrItem → Option Directive}
    (h1 : ∀ d, g (.directive d) = some d) (h2 : ∀ i, (∀ d, i ≠ .directive d) → g i = none)
    (l : List AttrItem) : (l.filter (fun i => !isMotion i)).filterMap g = rest (l.filterMap g) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases i with
    | directive d =>
      rw [List.filterMap_cons_some (h1 d)]
      by_cases hd : IsMotion d.kind
      · rw [List.filter_cons_of_neg (by simp [isMotion, hd]), ih]
        unfold rest
        rw [List.filter_cons_of_neg (by simp [hd])]
      · rw [List.filter_cons_of_pos (by simp [isMotion, hd]), List.filterMap_cons_some (h1 d), ih]
        unfold rest
        rw [List.filter_cons_of_pos (by simp [hd])]
    | _ =>
      rw [List.filter_cons_of_pos (by simp [isMotion]), List.filterMap_cons_none (h2 _ (by simp)),
        List.filterMap_cons_none (h2 _ (by simp)), ih]

theorem rest_filterMap {g : Directive → Option β} (h : ∀ d, IsMotion d.kind → g d = none)
    (l : List Directive) : (rest l).filterMap g = l.filterMap g := by
  unfold rest
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases hd : IsMotion d.kind
    · rw [List.filter_cons_of_neg (by simp [hd]), List.filterMap_cons_none (h d hd), ih]
    · rw [List.filter_cons_of_pos (by simp [hd]), List.filterMap_cons, List.filterMap_cons, ih]

theorem rest_flatMap {g : Directive → List β} (h : ∀ d, IsMotion d.kind → g d = [])
    (l : List Directive) : (rest l).flatMap g = l.flatMap g := by
  unfold rest
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases hd : IsMotion d.kind
    · rw [List.filter_cons_of_neg (by simp [hd]), List.flatMap_cons, h d hd, ih]; rfl
    · rw [List.filter_cons_of_pos (by simp [hd]), List.flatMap_cons, List.flatMap_cons, ih]

end

theorem strip_attrValue (l : List AttrItem) (k : String) :
    attrValueOf (l.filter (fun i => !isMotion i)) k = attrValueOf l k :=
  strip_findSome (fun _ _ => rfl) l

theorem strip_names (l : List AttrItem) :
    attrNames (l.filter (fun i => !isMotion i)) = attrNames l := by
  unfold attrNames
  rw [strip_filterMap (fun _ _ => rfl), strip_filterMap (fun _ _ => rfl)]

theorem mem_strip {e : Element} {d : Directive} (h : .directive d ∈ (strip e).attributes) :
    .directive d ∈ e.attributes ∧ ¬ IsMotion d.kind := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  exact ⟨h1, by simpa [isMotion] using h2⟩

/-- The early errors that `Reported` gives for the element without its motion directives are among
    those of the element. -/
theorem reported_strip {k : FragKind} {e : Element} {D : Diagnostic} (h : Reported k (strip e) D) :
    Reported k e D := by
  have hh : ∀ {t}, IsMotion t → ¬ Has (strip e) t := by
    rintro t ht ⟨d, hd, rfl⟩; exact (mem_strip hd).2 ht
  have h2 : ∀ {t}, IsMotion t → ¬ Twice (strip e) t := by
    rintro t ht ⟨l, d, m, d', r, he, rfl, _⟩
    exact (mem_strip (d := d) (by rw [he]; simp)).2 ht
  cases h with
  | name h1 h => exact .name (mem_strip h1).1 h
  | value h1 h => exact .value (mem_strip h1).1 h
  | duplicate _ h h' => exact (h2 (.inl h) h').elim
  | conflict _ h => exact (hh (.inl (.inl rfl)) h).elim
  | missingKey _ h => exact (hh (.inr rfl) h).elim
  | crowded _ h => exact (hh (.inr rfl) h).elim
  | misplaced _ h => exact (hh (.inr rfl) h).elim
  | animateTwice _ h => exact (h2 (.inr rfl) h).elim

/-- The rules of Annex B read nothing of a motion directive, except for a slot element. -/
theorem legacy_strip (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (hr : RegularLike e) (hs : isSlotElement v.ancestors e = false) :
    x.legacyElementDiags v ign (strip e) = x.legacyElementDiags v ign e := by
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  change x.legacyElementDiags v ign
    ⟨form, name, nsp, attrs.filter (fun i => !isMotion i), children, ending, sp⟩ = _
  have hs' : isSlotElement v.ancestors
    ⟨form, name, nsp, attrs.filter (fun i => !isMotion i), children, ending, sp⟩ = false := hs
  have hform : form = .regular ∨ form = .special .element := hr
  unfold legacyElementDiags
  dsimp only
  rw [hs, hs']
  simp only [strip_attrValue, strip_names]
  have hfrag : (form != .special .fragment) = true := by rcases hform with rfl | rfl <;> rfl
  simp only [hfrag, Bool.not_false, ↓reduceIte]
  have hlet := fun g h => strip_any (g := g) h attrs
  rcases hform with rfl | rfl <;> rw [hlet _ (fun d hd => motion_ne hd (by decide))]

/-- `directiveDiags` reports for a motion directive only its missing name and its invalid value. -/
theorem directives_strip (e : Element) (D : Diagnostic) (hw : watched D.code = false) :
    D ∈ directiveDiags e ↔ D ∈ directiveDiags (strip e) := by
  unfold directiveDiags
  rw [List.mem_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, List.mem_filter.mpr ⟨hi, ?_⟩, h⟩
    cases hm : isMotion i with
    | false => rfl
    | true =>
      obtain ⟨d, rfl, hd⟩ := (isMotion_iff i).mp hm
      simp only [motion_ne hd (k' := .on) (by decide), Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, List.append_nil, List.mem_append] at h
      rcases h with h | h <;> split at h <;> cases h <;> first | cases hw | (rename_i h; cases h)
  · rintro ⟨i, hi, h⟩
    exact ⟨i, (List.mem_filter.mp hi).1, h⟩

/-- Every diagnostic of the list has a watched code. -/
def AllWatched (l : List Diagnostic) : Prop := ∀ y ∈ l, watched y.code = true

theorem all_nil : AllWatched [] := fun _ h => by cases h
theorem all_one {d : Diagnostic} (h : watched d.code = true) : AllWatched [d] :=
  fun y hy => by rw [List.mem_singleton.mp hy]; exact h
theorem all_append {l l' : List Diagnostic} (h : AllWatched l) (h' : AllWatched l') :
    AllWatched (l ++ l') := fun y hy => (List.mem_append.mp hy).elim (h y) (h' y)

/-- **transition.syntax and animate.syntax, "subject to the early errors below"**: on a regular
    element (other than a slot element and the `title` element of `svelte:head`, which have rules
    of their own) or `svelte:element`, the rules of `check` report what they report for the element
    without its transition and animate directives, and the early errors of the two sections
    (`Reported`); nothing else. This holds for every component, mode, scope and place, for any
    number of directives, and for every name, modifier list and value. -/
theorem motion_strip (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (hr : RegularLike e) (ht : isTitleElement v.ancestors e = false)
    (hs : isSlotElement v.ancestors e = false) (D : Diagnostic) :
    D ∈ x.elementDiags v ign e ↔
      D ∈ x.elementDiags v ign (strip e) ∨ Reported v.kind e D := by
  cases hw : watched D.code with
  | true =>
    rw [mem_elementDiags_iff x v ign e D hw, mem_elementDiags_iff x v ign (strip e) D hw]
    exact ⟨.inr, fun h => h.elim reported_strip id⟩
  | false =>
    have hnr : ¬ Reported v.kind e D := by
      intro h
      have := (mem_elementDiags_iff x v ign e)
      cases h <;> cases hw
    simp only [hnr, or_false]
    have hleg := legacy_strip x v ign e hr hs
    have hdd := directives_strip e D hw
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    have hform : form = .regular ∨ form = .special .element := hr
    have ht' : isTitleElement v.ancestors (strip ⟨form, name, nsp, attrs, children, ending, sp⟩) =
      false := ht
    have hc : isComponentLike ⟨form, name, nsp, attrs, children, ending, sp⟩ = false := by
      rcases hform with rfl | rfl <;> rfl
    have hc' : isComponentLike (strip ⟨form, name, nsp, attrs, children, ending, sp⟩) = false := hc
    have hrl : isRegularLike (strip ⟨form, name, nsp, attrs, children, ending, sp⟩) =
      isRegularLike ⟨form, name, nsp, attrs, children, ending, sp⟩ := rfl
    have hthis : thisAttribute? (strip ⟨form, name, nsp, attrs, children, ending, sp⟩) =
        thisAttribute? ⟨form, name, nsp, attrs, children, ending, sp⟩ := by
      unfold thisAttribute? strip
      dsimp only
      rw [strip_filterMap (fun _ _ => rfl)]
    have app : ∀ {a a' b b' : List Diagnostic}, (D ∈ a ↔ D ∈ a') → (D ∈ b ↔ D ∈ b') →
        (D ∈ a ++ b ↔ D ∈ a' ++ b') := by
      intro a a' b b' h1 h2; rw [List.mem_append, List.mem_append, h1, h2]
    have of_eq : ∀ {a a' : List Diagnostic}, a = a' → (D ∈ a ↔ D ∈ a') := by
      rintro _ _ rfl; exact Iff.rfl
    have hd : ∀ (g : AttrItem → Option Directive), (∀ d, g (.directive d) = some d) →
        (∀ i, (∀ d, i ≠ .directive d) → g i = none) →
        (strip ⟨form, name, nsp, attrs, children, ending, sp⟩).attributes.filterMap g =
          rest (attrs.filterMap g) := fun g h1 h2 => strip_dirs h1 h2 attrs
    unfold elementDiags
    dsimp only
    refine app (app (app (app (app (app (app (app (app (app (app (app ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rcases hform with rfl | rfl
      · exact Iff.rfl
      · refine of_eq ?_
        unfold strip; dsimp only
        rw [strip_filterMap (fun _ _ => rfl)]
    · exact Iff.rfl
    · rw [ht, ht']; exact Iff.rfl
    · rw [hc, hc']; exact Iff.rfl
    · refine of_eq ?_
      rw [hd _ (fun _ => rfl) (fun i hi => by cases i <;> first | rfl | exact absurd rfl (hi _))]
      rw [rest_filterMap (fun d h => by rw [motion_ne h (by decide)]; rfl)]
    · have no : ∀ {l : List Diagnostic}, AllWatched l → D ∉ l := by
        intro l h hm; rw [h D hm] at hw; cases hw
      refine iff_of_false (no ?_) (no ?_) <;>
        repeat' (first
          | exact all_nil
          | exact all_one rfl
          | refine all_append ?_ ?_
          | split)
    · refine of_eq ?_
      rw [hthis, hrl, hc, hc']
      unfold strip; dsimp only
      rw [strip_filterMap (fun _ _ => rfl)]
    · rw [hc, hc']; exact Iff.rfl
    · refine of_eq ?_
      rw [hrl, hd _ (fun _ => rfl) (fun i hi => by cases i <;> first | rfl | exact absurd rfl (hi _))]
      rw [rest_flatMap (fun d h => by rw [motion_ne h (by decide)]; rfl)]
    · refine of_eq ?_
      unfold strip; dsimp only
      rw [strip_filterMap (fun _ _ => rfl)]
    · rw [hc, hc']; exact Iff.rfl
    · exact hdd
    · rw [hleg]

/-- **transition.syntax and animate.syntax, acceptance by the rules of the element**: if the
    element without its transition and animate directives has no error, the element has one exactly
    when one of the early errors of the two sections applies. -/
theorem motion_accepted (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (hr : RegularLike e) (ht : isTitleElement v.ancestors e = false)
    (hs : isSlotElement v.ancestors e = false)
    (h0 : ∀ D ∈ x.elementDiags v ign (strip e), D.severity ≠ .error) :
    (∀ D ∈ x.elementDiags v ign e, D.severity ≠ .error) ↔ ∀ D, ¬ Reported v.kind e D := by
  constructor
  · intro h D hD
    refine h D ((motion_strip x v ign e hr ht hs D).mpr (.inr hD)) ?_
    cases hD <;> rfl
  · intro h D hD
    rcases (motion_strip x v ign e hr ht hs D).mp hD with h' | h'
    · exact h0 D h'
    · exact (h D h').elim

end SvelteStatic.Pkg13Transitions02
