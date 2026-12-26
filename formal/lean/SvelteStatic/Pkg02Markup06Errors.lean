/-
  Annex D.3 (SvelteStatic), work package 02-markup-06: the errors of HandleEndTag
  (html.autoclose.end-tag-error, html.autoclose.end-tag-error-autoclosed, sec-closed-by-end-tag) on the
  template of a source text that the grammar matches.

  The grammar ends every open element in front of an end tag that does not name it, also a legacy slot
  element and a title element of `svelte:head`, which are no regular elements
  (sec-classifyelement). `closing`, the machine on the tags of the template, throws the error there;
  `svelte-model check-structure` runs it. For a source text that the grammar does not match, the code is
  that of `syntaxCode` (SvelteSyntax/Pkg02Markup01Ends.lean).

  * `handleEndTag_error`: when an end tag is an error, and with which code
  * `closing_error_iff`: the error of a template is that of its first such end tag
  * `error_irregular`: an accepted source text has such an error only at an implicitly closed element that
    is no regular element.
-/
import SvelteStatic.Pkg02Markup06Warnings

namespace SvelteStatic.Pkg02Markup06

open SvelteCore SvelteStatic.XCtx

/-- The next open node is one at which the process of html.autoclose.end-tag-error stops for the end tag
    `</N>`: none, the root or a block, or an element with another name that is no regular element
    (sec-closed-by-end-tag). -/
def StopsClosing (N : String) (stk : List Open) : Prop :=
  stk = [] ∨ (∃ stk', stk = .other :: stk') ∨ ∃ m sp stk', stk = .element false m sp :: stk' ∧ m ≠ N

/-- The code: `element_invalid_closing_tag_autoclosed` if the end tag names lastAutoClosed, otherwise
    `element_invalid_closing_tag` (html.autoclose.end-tag-error-autoclosed). -/
def errorFor (last : Option (String × Nat)) (N : String) : CloseError :=
  if named last N then .autoclosed else .invalid

theorem closeTo_error {last : Option (String × Nat)} {N : String} {e : CloseError} : ∀ {stk : List Open},
    closeTo last N stk = .error e ↔
      ∃ P stk', stk = P ++ stk' ∧ Pending P N ∧ StopsClosing N stk' ∧ e = errorFor last N := by
  intro stk
  constructor
  · intro h
    induction stk with
    | nil => cases h; exact ⟨[], [], rfl, by simp [Pending], .inl rfl, rfl⟩
    | cons o stk ih =>
      cases o with
      | other => cases h; exact ⟨[], _, rfl, by simp [Pending], .inr (.inl ⟨stk, rfl⟩), rfl⟩
      | element r m sp =>
        unfold closeTo at h
        by_cases hm : m = N
        · subst hm; simp at h
        · have hm' : (m == N) = false := by simpa using hm
          simp only [hm', Bool.false_eq_true, ite_false] at h
          cases r with
          | false => cases h; exact ⟨[], _, rfl, by simp [Pending], .inr (.inr ⟨m, sp, stk, rfl, hm⟩), rfl⟩
          | true =>
            simp only [ite_true] at h
            split at h
            · cases h
            · rename_i e' h'
              cases h
              obtain ⟨P, stk', rfl, hP, hs, he⟩ := ih h'
              refine ⟨.element true m sp :: P, stk', rfl, fun o ho => ?_, hs, he⟩
              rcases List.mem_cons.mp ho with rfl | ho
              · exact ⟨m, sp, rfl, hm⟩
              · exact hP o ho
  · rintro ⟨P, stk', rfl, hP, hs, rfl⟩
    induction P with
    | nil =>
      rcases hs with rfl | ⟨stk', rfl⟩ | ⟨m, sp, stk', rfl, hm⟩
      · rfl
      · rfl
      · have hm' : (m == N) = false := by simpa using hm
        simp only [List.nil_append, closeTo, hm', Bool.false_eq_true, ite_false]; rfl
    | cons o P ih =>
      obtain ⟨m, sp, rfl, hm⟩ := hP o List.mem_cons_self
      have ih := ih fun o ho => hP o (List.mem_cons_of_mem _ ho)
      have hm' : (m == N) = false := by simpa using hm
      simp only [List.cons_append, closeTo, hm', ih, Bool.false_eq_true, ite_false, ite_true]

/-- **HandleEndTag throws for the end tag `</N>`** (html.autoclose.end-tag-error,
    html.autoclose.end-tag-error-autoclosed) exactly when, above the regular elements `P` with other
    names, which it would close, the next open node is no regular element and does not have the name
    `N`; the code is that of `errorFor`. -/
theorem handleEndTag_error {s : St} {N : String} {e : CloseError} : handleEndTag s N = .error e ↔
    ∃ P stk, s.stack = P ++ stk ∧ Pending P N ∧ StopsClosing N stk ∧ e = errorFor s.last N := by
  rw [← closeTo_error]
  unfold handleEndTag
  split
  · rename_i h; rw [h]; simp
  · rename_i h; rw [h]; simp

theorem run_error {ts : List Tag} {e : CloseError} : ∀ {s : St}, run s ts = .error e ↔
    ∃ us t vs s0, ts = us ++ t :: vs ∧ run s us = .ok s0 ∧ step s0 t = .error e := by
  induction ts with
  | nil => intro s; simp [run]
  | cons t ts ih =>
    intro s
    constructor
    · intro h
      simp only [run] at h
      split at h
      · rename_i s1 h1
        obtain ⟨us, u, vs, s0, rfl, h2, h3⟩ := ih.mp h
        exact ⟨t :: us, u, vs, s0, rfl, by simp only [run, h1, h2], h3⟩
      · rename_i e' h1
        cases h
        exact ⟨[], t, ts, s, rfl, rfl, h1⟩
    · rintro ⟨us, u, vs, s0, h1, h2, h3⟩
      cases us with
      | nil => cases h1; cases h2; simp only [run, h3]
      | cons u' us =>
        cases h1
        obtain ⟨s1, h4, h5⟩ := run_cons h2
        simp only [run, h4]
        exact ih.mpr ⟨us, u, vs, s0, rfl, h5, h3⟩

/-- **html.autoclose.end-tag-error and html.autoclose.end-tag-error-autoclosed on a template**: `closing`
    throws one of the two codes exactly when, after the tags `us`, an end tag `</N>` follows for which the
    process reaches a node that is no regular element before an element `N`. `autoclosed` is the code
    exactly when `N` names the element most recently closed by a start tag whose parent no end tag has
    closed since (`LastClosed`). -/
theorem closing_error_iff {c : Component} {e : CloseError} (he : e ≠ .unclosed) : closing c = .error e ↔
    ∃ us N vs s0 P stk, tags [] c.fragment = us ++ .stop N :: vs ∧ run start us = .ok s0 ∧
      s0.stack = P ++ stk ∧ Pending P N ∧ StopsClosing N stk ∧
      (e = .autoclosed ↔ ∃ d, LastClosed start us N d) := by
  have code : ∀ {us N s0}, run start us = .ok s0 → (e = errorFor s0.last N ↔ (e = .autoclosed ↔ ∃ d, LastClosed start us N d)) := by
    intro us N s0 h
    have hn : named s0.last N = true ↔ ∃ d, LastClosed start us N d := by
      have key : ∀ d, s0.last = some (N, d) ↔ LastClosed start us N d := by
        intro d
        rw [last_iff us h]
        constructor
        · rintro (⟨h, -⟩ | h)
          · cases h
          · exact h
        · exact .inr
      simp only [← key]
      unfold named
      cases s0.last with
      | none => simp
      | some l => obtain ⟨n, d⟩ := l; simp
    rw [← hn]
    unfold errorFor
    cases named s0.last N <;> cases e <;> simp_all
  unfold closing
  rw [run_error]
  constructor
  · rintro ⟨us, t, vs, s0, h1, h2, h3⟩
    cases t with
    | start m r sp o => cases h3
    | enter => cases h3
    | leave =>
      simp only [step] at h3
      split at h3
      · cases h3
      · cases h3; exact absurd rfl he
    | stop N =>
      obtain ⟨P, stk, h4, h5, h6, h7⟩ := handleEndTag_error.mp h3
      exact ⟨us, N, vs, s0, P, stk, h1, h2, h4, h5, h6, (code h2).mp h7⟩
  · rintro ⟨us, N, vs, s0, P, stk, h1, h2, h4, h5, h6, h7⟩
    exact ⟨us, .stop N, vs, s0, h1, h2, handleEndTag_error.mpr ⟨P, stk, h4, h5, h6, (code h2).mpr h7⟩⟩

variable {X : SvelteSyntax.Ext} {C : SvelteSyntax.Build.Ctx} (y : XCtx)

/-- In a source text that the grammar matches, the machine throws an error only if an implicitly closed
    element is no regular element (a legacy slot element or a title element of `svelte:head`,
    sec-classifyelement). -/
theorem error_irregular (h : SvelteSyntax.Build.construct C X = some y.x.c) (hS : Encoded C.S) {e : CloseError}
    (he : closing y.x.c = .error e) : ¬ RegularImplicit y.x.c := by
  intro hR
  obtain ⟨st, h1, -⟩ := source_warnings y h hS hR
  rw [h1] at he; cases he

end SvelteStatic.Pkg02Markup06
