/-
  Annex D.3 (SvelteStatic), package 16-special-elements-01: the hypotheses of the theorems of the
  package can be satisfied, on two components and on a source text:

    <svelte:window></svelte:window><div><svelte:window> </svelte:window></div>

  has a duplicate, a misplaced element and a content that is one white space text, all three on the
  second `svelte:window` and none on the first; and

    <script></script><svelte:options /><svelte:head>t</svelte:head> <svelte:window /><div></div><svelte:body /><svelte:document />

  has one of each root-only special element at the top level.
-/
import SvelteStatic.Pkg16SpecialElements01Build
import SvelteStatic.Pkg16SpecialElements01Order

namespace SvelteStatic.Pkg16SpecialElements01.Examples

open SvelteCore

/-- An element of the examples, without attributes. -/
def el (form : ElementForm) (name : String) (children : List Node) (a b : Nat) : Element :=
  { form, name, nameSpan := ⟨a + 1, a + 1 + name.length⟩, attributes := [], children
    ending := .endTag, span := ⟨a, b⟩ }

/-- `<svelte:window></svelte:window>` (svelte-window.no-content). -/
def w1 : Element := el (.special .window) "svelte:window" [] 0 31
/-- `<svelte:window> </svelte:window>` (svelte-window.no-content). -/
def w2 : Element := el (.special .window) "svelte:window" [.text ⟨" ", " ", ⟨51, 52⟩⟩] 36 68
/-- The `div` around the second `svelte:window` (svelte-window.placement). -/
def box : Element := el .regular "div" [.element w2] 31 74

/-- The first component (svelte-window.duplicate). -/
def bad : Component :=
  { source := "<svelte:window></svelte:window><div><svelte:window> </svelte:window></div>"
    ts := false, scripts := [], styles := [], options := []
    fragment := [.element w1, .element box] }

theorem not_elemAt_nil {p : List Nat} {e : Element} : ¬ ElemAt [] p e := by
  intro h
  cases h with
  | here h => simp at h
  | nested h => simp at h

/-- The elements of a fragment with one node that is not an element and has no content. -/
theorem elemAt_text {t : Text} {p : List Nat} {e : Element} : ¬ ElemAt [.text t] p e := by
  intro h
  cases h with
  | @here _ i _ h => cases i <;> simp at h
  | @nested _ i _ _ _ _ _ h h2 =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [subFragments] at h2
    | succ => simp at h

/-- The first component has three elements. -/
theorem bad_positions {p : List Nat} {e : Element} (h : ElemAt bad.fragment p e) :
    (p = [0] ∧ e = w1) ∨ (p = [1] ∧ e = box) ∨ (p = [1, 0, 0] ∧ e = w2) := by
  have inner : ∀ {q e}, ElemAt [.element w2] q e → q = [0] ∧ e = w2 := by
    intro q e h
    rcases elemAt_iff.mp h with ⟨i, rfl, hg⟩ | ⟨i, n, q, rfl, h1, k, fs, p, rfl, h2, h3⟩
    · cases i with
      | zero => exact ⟨rfl, by simpa [eq_comm] using hg⟩
      | succ => simp at hg
    · cases i with
      | succ => simp at h1
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
        cases k with
        | succ => simp [subFragments] at h2
        | zero =>
          simp only [subFragments, List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2
          exact (elemAt_text h3).elim
  rcases elemAt_iff.mp h with ⟨i, rfl, hg⟩ | ⟨i, n, q, rfl, h1, k, fs, p, rfl, h2, h3⟩
  · match i with
    | 0 => exact .inl ⟨rfl, by simpa [bad, eq_comm] using hg⟩
    | 1 => exact .inr (.inl ⟨rfl, by simpa [bad, eq_comm] using hg⟩)
    | i + 2 => simp [bad] at hg
  · match i with
    | 0 =>
      simp only [bad, List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
      cases k with
      | succ => simp [subFragments] at h2
      | zero =>
        simp only [subFragments, List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2
        exact (not_elemAt_nil h3).elim
    | 1 =>
      simp only [bad, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
      subst h1
      cases k with
      | succ => simp [subFragments] at h2
      | zero =>
        simp only [subFragments, List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2
        obtain ⟨rfl, rfl⟩ := inner h3
        exact .inr (.inr ⟨rfl, rfl⟩)
    | i + 2 => simp [bad] at h1

theorem at_w1 : ElemAt bad.fragment [0] w1 := .here rfl
theorem at_w2 : ElemAt bad.fragment [1, 0, 0] w2 := .nested rfl rfl (.here rfl)

/-- `DistinctSpans` can be satisfied. -/
theorem bad_distinct : DistinctSpans bad := by
  refine ⟨?_, by simp [bad]⟩
  intro p q e e' h h' hs
  rcases bad_positions h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases bad_positions h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | rfl | exact absurd hs (by decide)

/-- svelte-window.duplicate, svelte-window.placement and svelte-window.no-content: the second
    `svelte:window` is misplaced and has content, the first is not and has none; and the component
    has a duplicate. -/
example (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) :
    diag .svelte_meta_invalid_placement w2.span ∈ check syn st o bad ∧
    diag .svelte_meta_invalid_placement w1.span ∉ check syn st o bad ∧
    diag .svelte_meta_invalid_content w2.span ∈ check syn st o bad ∧
    diag .svelte_meta_invalid_content w1.span ∉ check syn st o bad ∧
    ∃ p e, ElemAt bad.fragment p e ∧ e.form = .special .window ∧
      diag .svelte_meta_duplicate e.span ∈ check syn st o bad := by
  have hr : RootOnly .window := .inl rfl
  have hc : Childless .window := .inl rfl
  refine ⟨(placement_at_iff syn st o bad bad_distinct hr at_w2 rfl).mpr (by decide),
    fun h => absurd ((placement_at_iff syn st o bad bad_distinct hr at_w1 rfl).mp h) (by decide),
    (no_content_at_iff syn st o bad bad_distinct hc at_w2 rfl).mpr (by simp [w2, el]),
    fun h => (no_content_at_iff syn st o bad bad_distinct hc at_w1 rfl).mp h rfl,
    (duplicate_at_iff syn st o bad bad_distinct hr).mpr
      ⟨_, _, _, _, by decide, at_w1, at_w2, rfl, rfl⟩⟩

/-- A script of the second component (sec-script-element). -/
def scr : Script :=
  { span := ⟨0, 17⟩, attributes := [], content := ⟨.program, ⟨8, 8⟩, ""⟩, body := [] }

/-- The second component: one of each root-only special element at the top level, not in the order of
    the specification, with other nodes between them, a script and `<svelte:options>`
    (svelte-window.top-level-ok). -/
def good : Component :=
  { source := "", ts := false, scripts := [scr], styles := []
    options := [el .options "svelte:options" [] 17 35]
    fragment := [.element (el (.special .head) "svelte:head" [.text ⟨"t", "t", ⟨48, 49⟩⟩] 35 63),
      .text ⟨" ", " ", ⟨63, 64⟩⟩, .element (el (.special .window) "svelte:window" [] 64 81),
      .element (el .regular "div" [] 81 92), .element (el (.special .body) "svelte:body" [] 92 107),
      .element (el (.special .document) "svelte:document" [] 107 126)] }

/-- The elements of the second component. -/
theorem good_positions {p : List Nat} {e : Element} (h : ElemAt good.fragment p e) :
    ∃ i, p = [i] ∧ ((i = 0 ∧ e.form = .special .head) ∨ (i = 2 ∧ e.form = .special .window) ∨
      (i = 3 ∧ e.form = .regular) ∨ (i = 4 ∧ e.form = .special .body) ∨
      (i = 5 ∧ e.form = .special .document)) := by
  rcases elemAt_iff.mp h with ⟨i, rfl, hg⟩ | ⟨i, n, q, rfl, h1, k, fs, p, rfl, h2, h3⟩
  · refine ⟨i, rfl, ?_⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [good, el] at hg <;> subst hg <;> simp
    | i + 6 => simp [good] at hg
  · exfalso
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [good, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
      subst h1
      cases k <;> simp only [subFragments, el, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, List.getElem?_nil, reduceCtorEq] at h2 <;> subst h2 <;>
        first | exact not_elemAt_nil h3 | exact elemAt_text h3
    | i + 6 => simp [good] at h1

/-- svelte-window.top-level-ok: `check` has no duplicate and no misplaced element, and
    ValidateRootOnlySpecialElement throws nothing. -/
example (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) :
    (∀ d ∈ check syn st o good,
      d.code ≠ .svelte_meta_duplicate ∧ d.code ≠ .svelte_meta_invalid_placement) ∧
    validateRootOnly st good = none := by
  have h := top_level_ok syn st o good
    (fun p e k h _ _ => by obtain ⟨i, rfl, _⟩ := good_positions h; rfl)
    (fun p q e e' k h h' _ hf hf' => by
      obtain ⟨i, rfl, hi⟩ := good_positions h
      obtain ⟨j, rfl, hj⟩ := good_positions h'
      rw [hf] at hi; rw [hf'] at hj
      cases k <;> simp at hi hj <;> rw [hi, hj])
    (by simp [good])
    (fun p e h hf => by
      obtain ⟨i, rfl, hi⟩ := good_positions h
      rw [hf] at hi; simp at hi)
  exact ⟨h, (validate_none_iff syn st o good).mpr h⟩

/-- ValidateRootOnlySpecialElement throws for the first component. -/
example (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) :
    ∃ d, validateRootOnly st bad = some d ∧ ∃ d' ∈ check syn st o bad, d'.code = d.code := by
  cases h : validateRootOnly st bad with
  | none =>
    exact absurd rfl ((validate_none_iff syn st o bad).mp h _
      (placement syn st o bad (.inl rfl) at_w2 rfl (by decide))).2
  | some d => exact ⟨d, rfl, (validate_some syn st o bad h).1⟩

/-! The source text `<svelte:window> </svelte:window>` matches `SpecialElement`, so the hypotheses of
    `special_content` can be satisfied. -/

open SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build

/-- The source text of the example (svelte-window.no-content). -/
def src : Array Nat := (stringToCps "<svelte:window> </svelte:window>").toArray

theorem src_matches : ∃ Γ t, MatchT grammar src (fun _ _ => none) (.ref NT.SpecialElement) 0 []
    (some (src.size, Γ, [t])) := by
  have h : ((interp grammar src (fun _ _ => none) 200 (.ref NT.SpecialElement) 0 []).any
      (fun r => r.any (fun p => p.1 == src.size && p.2.2.length == 1))) = true := by decide +kernel
  obtain ⟨r, hr, h⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨⟨j, Γ, ts⟩, rfl, h⟩ := (Option.any_eq_true _ _).mp h
  have h := Bool.and_eq_true_iff.mp h
  have hj : j = src.size := beq_iff_eq.mp h.1
  have hl : ts.length = 1 := beq_iff_eq.mp h.2
  subst hj
  match ts, hl with
  | [t], _ => exact ⟨Γ, t, interp_sound hr⟩

end SvelteStatic.Pkg16SpecialElements01.Examples
