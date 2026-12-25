/-
  Annex D.3 (SvelteStatic), package 16-special-elements-01: ValidateRootOnlySpecialElement
  (sec-validaterootonlyspecialelement), which decides which error a component with several
  duplicate or misplaced root-only special elements gets, and the subcommand `check-root-only`.

  `check` lists every error of a component, in an order that has no meaning. The abstract operation
  goes through the root-only special elements in source order and throws the first error.
  `validate_none_iff` and `validate_some` say that the two agree: the operation throws exactly when
  `check` reports `svelte_meta_duplicate` or `svelte_meta_invalid_placement`, and it throws a code
  that `check` reports.
-/
import SvelteStatic.Pkg16SpecialElements01
import SvelteStatic.Command

namespace SvelteStatic.Pkg16SpecialElements01

open SvelteCore

/-- The derived equality test of the element forms is equality (used to decide membership of a list
    of names). -/
local instance lawfulForm : LawfulBEq ElementForm where
  eq_of_beq := (form_beq _ _).mp
  rfl := (form_beq _ _).mpr rfl

/-- What ValidateRootOnlySpecialElement reads of an element: its tag name, given by its form; whether
    its parent is the root fragment; and its span. -/
structure RootElem where
  name : ElementForm
  top : Bool
  span : Span
deriving Repr, Inhabited

/-- Whether an element is a root-only special element (sec-special-elements-syntax). -/
def isRootOnlyForm (f : ElementForm) : Bool :=
  f == .special .window || f == .special .document || f == .special .body || f == .special .head ||
    f == .options

/-- The root-only special elements of a component (sec-validaterootonlyspecialelement): the
    `<svelte:options>` elements at the top level, and those of the fragments of the template; a
    `svelte:options` element of the template is not at the top level. -/
def rootElems (st : JsStatic) (c : Component) : List RootElem :=
  c.options.map (fun e => ⟨.options, true, e.span⟩) ++
    (fragVisits st c).flatMap (fun v => (ownElems v.nodes).filterMap (fun e =>
      if isRootOnlyForm e.form then some ⟨e.form, v.kind == .root && !(e.form == .options), e.span⟩
      else none))

/-- **ValidateRootOnlySpecialElement** (sec-validaterootonlyspecialelement) for each element of a
    list, with the list `seen` of the names of the elements before it: step 2, a duplicate; step 3,
    a misplaced element; step 4, the name is seen. The result is the first error thrown. -/
def validateList (seen : List ElementForm) : List RootElem → Option Diagnostic
  | [] => none
  | e :: es =>
    if e.name ∈ seen then some (diag .svelte_meta_duplicate e.span)
    else if e.top = false then some (diag .svelte_meta_invalid_placement e.span)
    else validateList (seen ++ [e.name]) es

/-- The elements in source order: by the position at which they start. -/
def inSourceOrder (l : List RootElem) : List RootElem :=
  l.mergeSort (fun a b => decide (a.span.start ≤ b.span.start))

/-- The error that the validation of the root-only special elements of a component throws, if any
    (sec-validaterootonlyspecialelement: "in source order, where seen is initially empty"). -/
def validateRootOnly (st : JsStatic) (c : Component) : Option Diagnostic :=
  validateList [] (inSourceOrder (rootElems st c))

/-! ## The operation on a list -/

/-- No error is thrown exactly when the elements are at the top level and no name occurs twice, also
    not among those already seen (sec-validaterootonlyspecialelement). -/
theorem validateList_none_iff : ∀ (l : List RootElem) (seen : List ElementForm),
    validateList seen l = none ↔
      (∀ e ∈ l, e.top = true) ∧ (∀ e ∈ l, e.name ∉ seen) ∧ (l.map (·.name)).Nodup
  | [], seen => by simp [validateList]
  | e :: es, seen => by
    unfold validateList
    split
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      rintro ⟨-, h2, -⟩
      exact h2 e List.mem_cons_self h
    · rename_i h
      split
      · rename_i ht
        simp only [reduceCtorEq, false_iff]
        rintro ⟨h1, -, -⟩
        have := h1 e List.mem_cons_self
        rw [ht] at this; cases this
      · rename_i ht
        rw [validateList_none_iff es]
        simp only [List.mem_append, not_or, List.mem_cons, forall_eq_or_imp,
          List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨by simpa using ht, h1⟩, ⟨h, fun a ha => (h2 a ha).1⟩, fun a ha => (h2 a ha).2.1, h3⟩
        · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩, h3, h4⟩
          exact ⟨h1, fun a ha => ⟨h2 a ha, h3 a ha, List.not_mem_nil⟩, h4⟩

/-- **The first error** (sec-validaterootonlyspecialelement): the operation throws at the element
    `e` when no element before `e` has an error, that is, they are at the top level and have
    different names; the code is `svelte_meta_duplicate` if one of them has the name of `e`, also
    when `e` is misplaced, and otherwise `svelte_meta_invalid_placement`, and then `e` is not at the
    top level. -/
theorem validateList_some : ∀ (l : List RootElem) (seen : List ElementForm) (d : Diagnostic),
    validateList seen l = some d →
      ∃ pre e post, l = pre ++ e :: post ∧ validateList seen pre = none ∧
        ((e.name ∈ seen ++ pre.map (·.name) ∧ d = diag .svelte_meta_duplicate e.span) ∨
          (e.name ∉ seen ++ pre.map (·.name) ∧ e.top = false ∧
            d = diag .svelte_meta_invalid_placement e.span))
  | [], _, _, h => by cases h
  | e :: es, seen, d, h => by
    unfold validateList at h
    split at h
    · rename_i hs
      cases h
      exact ⟨[], e, es, rfl, rfl, .inl ⟨by simpa using hs, rfl⟩⟩
    · rename_i hs
      split at h
      · rename_i ht
        cases h
        exact ⟨[], e, es, rfl, rfl, .inr ⟨by simpa using hs, ht, rfl⟩⟩
      · rename_i ht
        obtain ⟨pre, e', post, rfl, h1, h2⟩ := validateList_some es _ d h
        refine ⟨e :: pre, e', post, rfl, ?_, ?_⟩
        · unfold validateList
          rw [ite_eq_right hs, ite_eq_right ht]; exact h1
        · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2

/-! ## The elements of a component -/

theorem isRootOnlyForm_iff (f : ElementForm) :
    isRootOnlyForm f = true ↔ (∃ k, RootOnly k ∧ f = .special k) ∨ f = .options := by
  simp only [isRootOnlyForm, Bool.or_eq_true, form_beq, RootOnly]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact .inl ⟨_, .inl rfl, h⟩
    · exact .inl ⟨_, .inr (.inl rfl), h⟩
    · exact .inl ⟨_, .inr (.inr (.inl rfl)), h⟩
    · exact .inl ⟨_, .inr (.inr (.inr rfl)), h⟩
    · exact .inr h
  · rintro (⟨k, rfl | rfl | rfl | rfl, h⟩ | h) <;> simp [h]

/-- An element that is not at the top level in `rootElems` has the placement error in `check`. -/
theorem misplaced_reported (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {r : RootElem} (hr : r ∈ rootElems st c) (ht : r.top = false) :
    diag .svelte_meta_invalid_placement r.span ∈ check syn st o c := by
  simp only [rootElems, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq] at hr
  rcases hr with ⟨e, -, rfl⟩ | ⟨v, hv, e, he, hf, rfl⟩
  · cases ht
  · rw [mem_ownElems] at he
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', form_beq] at ht
    refine (mem_check_iff syn st o c _ rfl).mpr (.inl ?_)
    by_cases ho : e.form = .options
    · obtain ⟨p, hp⟩ := (rep_fragVisits st c).mem.mp (mem_elemsOf.mpr ⟨v, hv, he⟩)
      exact ⟨p, e, hp, .options ho⟩
    · obtain ⟨k, hk, hk'⟩ := ((isRootOnlyForm_iff _).mp hf).resolve_right ho
      have hne : v.kind ≠ .root := by
        intro h
        have := ht.resolve_right ho
        rw [h] at this; cases this
      obtain ⟨p, hp, hl⟩ := (nested_iff_visit st c e).mp ⟨v, hv, hne, he⟩
      exact ⟨p, e, hp, .placement hk' hk hl⟩

/-- Conversely, a placement error in `check` is that of an element of `rootElems`. -/
theorem reported_misplaced (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {sp : Span} (h : diag .svelte_meta_invalid_placement sp ∈ check syn st o c) :
    ∃ r ∈ rootElems st c, r.top = false ∧ r.span = sp := by
  obtain ⟨p, e, hp, rfl, ⟨k, hk, hf, hl⟩ | hf⟩ := placement_source syn st o c sp h
  · obtain ⟨v, hv, hn, he⟩ := (nested_iff_visit st c e).mpr ⟨p, hp, hl⟩
    have hb : (v.kind == .root) = false := by
      cases hb : v.kind == .root
      · rfl
      · exact absurd ((kind_beq_root _).mp hb) hn
    refine ⟨⟨e.form, v.kind == .root && !(e.form == .options), e.span⟩, ?_, by simp [hb], rfl⟩
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, List.mem_filterMap.mpr
      ⟨e, mem_ownElems.mpr he, ?_⟩⟩)
    rw [ite_eq_left ((isRootOnlyForm_iff _).mpr (.inl ⟨k, hk, hf⟩))]
  · obtain ⟨v, hv, he⟩ := mem_elemsOf.mp ((rep_fragVisits st c).mem.mpr ⟨p, hp⟩)
    refine ⟨⟨e.form, v.kind == .root && !(e.form == .options), e.span⟩, ?_, ?_, rfl⟩
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, List.mem_filterMap.mpr
        ⟨e, mem_ownElems.mpr he, ?_⟩⟩)
      rw [ite_eq_left ((isRootOnlyForm_iff _).mpr (.inr hf))]
    · rw [hf]; exact Bool.and_false _

/-- The elements of `rootElems` with a given name, as `check` counts them. -/
theorem names_of_kind (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {k : SpecialKind} (hk : RootOnly k) :
    ((rootElems st c).map (·.name)).filter (· == .special k) =
      (ofKind (mkCtx syn st o c) k).map (·.form) := by
  have h0 : (c.options.map (fun e : Element => (⟨.options, true, e.span⟩ : RootElem)) |>.map
      (·.name)).filter (· == ElementForm.special k) = [] := by
    rw [List.map_map, List.filter_eq_nil_iff]
    intro f hf
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hf
    exact fun h => by cases (form_beq _ _).mp h
  unfold rootElems ofKind
  rw [List.map_append, List.filter_append, h0, List.nil_append]
  show _ = ((elemsOf (fragVisits st c)).filter _).map _
  unfold elemsOf
  induction fragVisits st c with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.filter_append, List.filter_append,
      List.map_append, ih]
    congr 1
    induction ownElems v.nodes with
    | nil => rfl
    | cons e es ih2 =>
      by_cases h : e.form = .special k
      · have h1 : isRootOnlyForm e.form = true := (isRootOnlyForm_iff _).mpr (.inl ⟨k, hk, h⟩)
        rw [List.filterMap_cons, ite_eq_left h1]
        simp only [List.map_cons, List.filter_cons, (form_beq _ _).mpr h, ite_true, ih2]
      · have h2 : (e.form == .special k) = false := by
          cases hb : e.form == .special k
          · rfl
          · exact absurd ((form_beq _ _).mp hb) h
        rw [List.filter_cons, h2]
        by_cases h1 : isRootOnlyForm e.form = true
        · rw [List.filterMap_cons, ite_eq_left h1]
          simp only [List.map_cons, List.filter_cons, h2, Bool.false_eq_true, ite_false, ih2]
        · rw [List.filterMap_cons, ite_eq_right h1]
          simpa using ih2

/-- The same for `svelte:options`. -/
theorem names_of_options (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    (((rootElems st c).map (·.name)).filter (· == .options)).length =
      (allOptions (mkCtx syn st o c)).length := by
  have h0 : (c.options.map (fun e : Element => (⟨.options, true, e.span⟩ : RootElem)) |>.map
      (·.name)).filter (· == ElementForm.options) = c.options.map (fun _ => .options) := by
    rw [List.map_map, List.filter_eq_self.mpr]
    · rfl
    · intro f hf
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hf
      rfl
  unfold rootElems allOptions
  rw [List.map_append, List.filter_append, h0, List.length_append, List.length_append,
    List.length_map]
  congr 1
  show _ = ((elemsOf (fragVisits st c)).filter _).length
  unfold elemsOf
  induction fragVisits st c with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.filter_append, List.filter_append,
      List.length_append, List.length_append, ih]
    congr 1
    induction ownElems v.nodes with
    | nil => rfl
    | cons e es ih2 =>
      by_cases h : e.form = .options
      · have h1 : isRootOnlyForm e.form = true := (isRootOnlyForm_iff _).mpr (.inr h)
        rw [List.filterMap_cons, ite_eq_left h1]
        simp only [List.map_cons, List.filter_cons, (form_beq _ _).mpr h, ite_true, ih2,
          List.length_cons]
      · have h2 : (e.form == .options) = false := by
          cases hb : e.form == .options
          · rfl
          · exact absurd ((form_beq _ _).mp hb) h
        rw [List.filter_cons, h2]
        by_cases h1 : isRootOnlyForm e.form = true
        · rw [List.filterMap_cons, ite_eq_left h1]
          simp only [List.map_cons, List.filter_cons, h2, Bool.false_eq_true, ite_false, ih2]
        · rw [List.filterMap_cons, ite_eq_right h1]
          simpa using ih2

/-- A list has no name twice exactly when each name occurs at most once. -/
theorem nodup_iff_filter : ∀ l : List ElementForm,
    l.Nodup ↔ ∀ f ∈ l, (l.filter (· == f)).length ≤ 1
  | [] => by simp
  | a :: l => by
    have ih := nodup_iff_filter l
    have refl : ∀ f : ElementForm, (f == f) = true := fun f => (form_beq f f).mpr rfl
    rw [List.nodup_cons, ih]
    constructor
    · rintro ⟨h1, h2⟩ f hf
      by_cases ha : a = f
      · subst ha
        have : l.filter (· == a) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx h
          exact h1 ((form_beq _ _).mp h ▸ hx)
        simp [this]
      · have hb : (a == f) = false := by
          cases hb : a == f
          · rfl
          · exact absurd ((form_beq _ _).mp hb) ha
        rw [List.filter_cons, hb]
        exact h2 f ((List.mem_cons.mp hf).resolve_left (fun h => ha h.symm))
    · intro h
      constructor
      · intro ha
        have := h a List.mem_cons_self
        rw [List.filter_cons, refl] at this
        have h3 : a ∈ l.filter (· == a) := List.mem_filter.mpr ⟨ha, refl a⟩
        have := List.length_pos_of_mem h3
        simp only [ite_true, List.length_cons] at *
        omega
      · intro f hf
        have := h f (List.mem_cons_of_mem _ hf)
        rw [List.filter_cons] at this
        split at this
        · simp only [List.length_cons] at this; omega
        · exact this

/-- A list has an entry after its first exactly when it has more than one. -/
theorem drop_ne_nil {α : Type} (l : List α) : (∃ x, x ∈ l.drop 1) ↔ 1 < l.length := by
  match l with
  | [] => simp
  | [_] => simp
  | _ :: b :: l => simp

/-- Two root-only elements with one name exist exactly when `check` reports a duplicate. -/
theorem nodup_iff_check (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    ((rootElems st c).map (·.name)).Nodup ↔ ∀ d ∈ check syn st o c, d.code ≠ .svelte_meta_duplicate := by
  have hc : (∃ d ∈ check syn st o c, d.code = .svelte_meta_duplicate) ↔
      (∃ k, RootOnly k ∧ 1 < (ofKind (mkCtx syn st o c) k).length) ∨
        1 < (allOptions (mkCtx syn st o c)).length := by
    simp only [← drop_ne_nil]
    constructor
    · rintro ⟨⟨code, sp⟩, hd, rfl⟩
      rcases (mem_check_iff syn st o c _ rfl).mp hd with ⟨p, e, -, h⟩ | ⟨k, hk, e, he, -⟩ |
        ⟨e, he, -⟩ | ⟨e, -, -, h⟩
      · generalize hd : (⟨Code.svelte_meta_duplicate, sp⟩ : Diagnostic) = d at h
        cases h <;> cases hd
      · exact .inl ⟨k, hk, e, he⟩
      · exact .inr ⟨e, he⟩
      · cases h
    · rintro (⟨k, hk, e, he⟩ | ⟨e, he⟩)
      · exact ⟨_, (mem_check_iff syn st o c (diag .svelte_meta_duplicate e.span) rfl).mpr
          (.inr (.inl ⟨k, hk, e, he, rfl⟩)), rfl⟩
      · exact ⟨_, (mem_check_iff syn st o c (diag .svelte_meta_duplicate e.span) rfl).mpr
          (.inr (.inr (.inl ⟨e, he, rfl⟩))), rfl⟩
  have hname : ∀ f ∈ (rootElems st c).map (·.name), (∃ k, RootOnly k ∧ f = .special k) ∨ f = .options := by
    intro f hf
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
    simp only [rootElems, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
      Option.ite_none_right_eq_some, Option.some.injEq] at hr
    rcases hr with ⟨e, -, rfl⟩ | ⟨v, hv, e, he, hf', rfl⟩
    · exact .inr rfl
    · exact (isRootOnlyForm_iff _).mp hf'
  have small : ∀ l : List ElementForm, l.length ≤ 1 ∨ 1 < l.length := fun l => by omega
  constructor
  · intro h d hd hcode
    rw [nodup_iff_filter] at h
    rcases hc.mp ⟨d, hd, hcode⟩ with ⟨k, hk, hl⟩ | hl
    · have e1 := names_of_kind syn st o c hk
      have hm : ElementForm.special k ∈ (rootElems st c).map (·.name) := by
        have hl' : 0 < (((rootElems st c).map (·.name)).filter (· == .special k)).length := by
          rw [e1, List.length_map]; omega
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hl'
        obtain ⟨hx, hb⟩ := List.mem_filter.mp hx
        exact (form_beq _ _).mp hb ▸ hx
      have := h _ hm
      rw [e1, List.length_map] at this
      omega
    · have e1 := names_of_options syn st o c
      have hm : ElementForm.options ∈ (rootElems st c).map (·.name) := by
        have hl' : 0 < (((rootElems st c).map (·.name)).filter (· == .options)).length := by
          rw [e1]; omega
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hl'
        obtain ⟨hx, hb⟩ := List.mem_filter.mp hx
        exact (form_beq _ _).mp hb ▸ hx
      have := h _ hm
      rw [e1] at this
      omega
  · intro h
    rw [nodup_iff_filter]
    intro f hf
    rcases small (((rootElems st c).map (·.name)).filter (· == f)) with hs | hs
    · exact hs
    · refine absurd (hc.mpr ?_) (fun ⟨d, hd, hcode⟩ => h d hd hcode)
      rcases hname f hf with ⟨k, hk, rfl⟩ | rfl
      · rw [names_of_kind syn st o c hk, List.length_map] at hs; exact .inl ⟨k, hk, hs⟩
      · rw [names_of_options syn st o c] at hs; exact .inr hs

/-! ## The operation and `check` -/

theorem mem_inSourceOrder {l : List RootElem} {r : RootElem} : r ∈ inSourceOrder l ↔ r ∈ l :=
  (List.mergeSort_perm l _).mem_iff

/-- **The validation accepts a component exactly when `check` has no duplicate and no misplaced
    root-only element** (sec-validaterootonlyspecialelement, svelte-window.top-level-ok). -/
theorem validate_none_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    validateRootOnly st c = none ↔ ∀ d ∈ check syn st o c,
      d.code ≠ .svelte_meta_duplicate ∧ d.code ≠ .svelte_meta_invalid_placement := by
  unfold validateRootOnly
  rw [validateList_none_iff]
  have hperm : ((inSourceOrder (rootElems st c)).map (·.name)).Nodup ↔
      ((rootElems st c).map (·.name)).Nodup :=
    ((List.mergeSort_perm (rootElems st c) _).map _).nodup_iff
  rw [hperm, nodup_iff_check syn st o c]
  simp only [mem_inSourceOrder]
  constructor
  · rintro ⟨h1, -, h2⟩ d hd
    refine ⟨h2 d hd, ?_⟩
    obtain ⟨code, sp⟩ := d
    rintro rfl
    obtain ⟨r, hr, ht, -⟩ := reported_misplaced syn st o c hd
    rw [h1 r hr] at ht; cases ht
  · intro h
    refine ⟨fun r hr => ?_, by simp, fun d hd => (h d hd).1⟩
    cases ht : r.top
    · exact absurd rfl (h _ (misplaced_reported syn st o c hr ht)).2
    · rfl

/-- **The error that the validation throws is one that `check` reports**
    (sec-validaterootonlyspecialelement): the first element `e` in source order that is a duplicate
    of one before it, or, if it is none, is misplaced. -/
theorem validate_some (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {d : Diagnostic} (h : validateRootOnly st c = some d) :
    (∃ d' ∈ check syn st o c, d'.code = d.code) ∧
      ∃ pre e post, inSourceOrder (rootElems st c) = pre ++ e :: post ∧
        (∀ r ∈ pre, r.top = true) ∧ (pre.map (·.name)).Nodup ∧
        ((e.name ∈ pre.map (·.name) ∧ d = diag .svelte_meta_duplicate e.span) ∨
          (e.name ∉ pre.map (·.name) ∧ e.top = false ∧
            d = diag .svelte_meta_invalid_placement e.span)) := by
  obtain ⟨pre, e, post, hl, hn, hd⟩ := validateList_some _ _ _ h
  rw [List.nil_append] at hd
  obtain ⟨h1, -, h2⟩ := (validateList_none_iff _ _).mp hn
  refine ⟨?_, pre, e, post, hl, h1, h2, hd⟩
  rcases hd with ⟨hm, rfl⟩ | ⟨-, ht, rfl⟩
  · cases hx : decide (∃ d' ∈ check syn st o c, d'.code = .svelte_meta_duplicate)
    · have hno : ∀ d' ∈ check syn st o c, d'.code ≠ .svelte_meta_duplicate :=
        fun d' hd' hc => (of_decide_eq_false hx) ⟨d', hd', hc⟩
      have := (nodup_iff_check syn st o c).mpr hno
      rw [← ((List.mergeSort_perm (rootElems st c) _).map (·.name)).nodup_iff] at this
      unfold inSourceOrder at hl
      rw [hl, List.map_append, List.map_cons, List.nodup_append] at this
      exact absurd rfl (this.2.2 _ hm _ List.mem_cons_self)
    · exact of_decide_eq_true hx
  · refine ⟨_, misplaced_reported syn st o c ?_ ht, rfl⟩
    rw [← mem_inSourceOrder, hl]
    exact List.mem_append_right _ List.mem_cons_self

/-- **Which error is thrown for a duplicate** (svelte-window.duplicate, svelte-document.duplicate,
    svelte-body.duplicate, svelte-head.duplicate): a component with more than one element of a form
    and no misplaced root-only element is rejected with `svelte_meta_duplicate`. -/
theorem validate_duplicate (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {k : SpecialKind} (hk : RootOnly k) (h : MoreThanOne c k)
    (hp : ∀ k, RootOnly k → ¬ Misplaced c k) (ho : ∀ p e, ElemAt c.fragment p e → e.form ≠ .options) :
    ∃ d, validateRootOnly st c = some d ∧ d.code = .svelte_meta_duplicate := by
  cases hv : validateRootOnly st c with
  | none =>
    obtain ⟨d, hd, hc⟩ := (duplicate_iff syn st o c).mpr (.inl ⟨k, hk, h⟩)
    exact absurd hc ((validate_none_iff syn st o c).mp hv d hd).1
  | some d =>
    refine ⟨d, rfl, ?_⟩
    obtain ⟨⟨d', hd', hc⟩, pre, e, post, -, -, -, ⟨-, rfl⟩ | ⟨-, -, rfl⟩⟩ := validate_some syn st o c hv
    · rfl
    · rcases (placement_iff syn st o c).mp ⟨d', hd', hc⟩ with ⟨k, hk, h⟩ | ⟨p, e, h, hf⟩
      · exact absurd h (hp k hk)
      · exact absurd hf (ho p e h)

/-- **Which error is thrown for a misplaced element** (svelte-window.placement,
    svelte-document.placement, svelte-body.placement, svelte-head.placement): a component with a
    misplaced root-only element and no two elements of one form is rejected with
    `svelte_meta_invalid_placement`. -/
theorem validate_placement (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {k : SpecialKind} (hk : RootOnly k) (h : Misplaced c k)
    (hp : ∀ k, RootOnly k → ¬ MoreThanOne c k) (ho : ¬ MoreThanOneOptions c) :
    ∃ d, validateRootOnly st c = some d ∧ d.code = .svelte_meta_invalid_placement := by
  cases hv : validateRootOnly st c with
  | none =>
    obtain ⟨d, hd, hc⟩ := (placement_iff syn st o c).mpr (.inl ⟨k, hk, h⟩)
    exact absurd hc ((validate_none_iff syn st o c).mp hv d hd).2
  | some d =>
    refine ⟨d, rfl, ?_⟩
    obtain ⟨⟨d', hd', hc⟩, pre, e, post, -, -, -, ⟨-, rfl⟩ | ⟨-, -, rfl⟩⟩ := validate_some syn st o c hv
    · rcases (duplicate_iff syn st o c).mp ⟨d', hd', hc⟩ with ⟨k, hk, h⟩ | h
      · exact absurd h (hp k hk)
      · exact absurd h ho
    · rfl

/-! ## The subcommand -/

/-- One input of `check-root-only`: the input of `check` (sec-annex-d-static-executable). The output
    is the error that ValidateRootOnlySpecialElement throws (`null` if none), the mode, and the
    diagnostics of `check`. -/
def runRootOnly (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let syn := i.«syntax».toJsSyntax
  let st := i.«static».toJsStatic
  return Lean.Json.mkObj
    [("thrown", match validateRootOnly st i.component with
        | some d => d.toJson
        | none => Lean.Json.null),
     ("mode", Lean.toJson (determineMode syn st i.options i.component)),
     ("diagnostics",
       Lean.Json.arr ((check syn st i.options i.component).map Diagnostic.toJson).toArray)]

/-- The subcommand `check-root-only` (sec-validaterootonlyspecialelement). -/
def checkRootOnlyCommand : Command where
  name := "check-root-only"
  summary := "root-only special elements: the error of ValidateRootOnlySpecialElement and the " ++
    "diagnostics of check (input: that of check, or an array)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runRootOnly x with
        | .ok o => pure o
        | .error e => pure (Lean.Json.mkObj [("error", Lean.Json.str e)]))
      return Lean.Json.arr outs.toArray
    | _ => runRootOnly j

end SvelteStatic.Pkg16SpecialElements01
