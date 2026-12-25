/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: css.unused.ignore, the comment before the style
  element. `SvelteStatic.XCtx.styleIgnoreComment` finds the comment in the abstract syntax of a component and
  `SvelteStatic.Ctx.ignoreCodes` is SvelteIgnoreCodes; `reported` drops the warnings of `warnings` when the
  comment names `css_unused_selector`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling05
import SvelteStatic.CodesRules

namespace SvelteStyle.Pkg17Styling05

open SvelteCore SvelteStatic

/-- The codes that the comment before the style element names (sec-css-unused-selector-warnings,
    sec-svelteignorecodes); `runes` is whether the component is in runes mode. -/
def styleIgnores (runes : Bool) (c : Component) (s : Style) : List String :=
  match XCtx.styleIgnoreComment c s with
  | some d => if isIgnoreComment d then Ctx.ignoreCodes runes d else []
  | none => []

/-- The warnings `css_unused_selector` of a component with the style element `s`, from those of its style
    sheet (css.unused.ignore). -/
def reported (runes : Bool) (c : Component) (s : Style) (ws : List Nat) : List Nat :=
  if (styleIgnores runes c s).contains "css_unused_selector" then [] else ws

/-- The top-level nodes before the style element, in source order (sec-css-unused-selector-warnings). -/
def topBefore (c : Component) (s : Style) : List SvelteCore.Node :=
  ((c.fragment ++ c.options.map SvelteCore.Node.element).filter
    (fun n => (nodeSpan n).stop ≤ s.span.start)).mergeSort (fun a b => (nodeSpan a).start ≤ (nodeSpan b).start)

/-- A text node of white space only (sec-css-unused-selector-warnings). -/
def WsText : SvelteCore.Node → Prop
  | .text t => t.data.toList.all isJsWhitespace = true
  | _ => False

/-- `cm` is the comment before the style element `s` (sec-css-unused-selector-warnings): among the top-level
    nodes before it, only text of white space follows `cm`, and nothing else is between them and `s`. -/
def CommentBefore (c : Component) (s : Style) (cm : Comment) : Prop :=
  ∃ pre ws, topBefore c s = pre ++ .comment cm :: ws ∧ (∀ n ∈ ws, WsText n) ∧
    ∃ last, (topBefore c s).getLast? = some last ∧ (nodeSpan last).stop = s.span.start

theorem back_iff (d : String) : ∀ l : List SvelteCore.Node, XCtx.styleIgnoreComment.back l = some d ↔
    ∃ ws cm rest, l = ws ++ .comment cm :: rest ∧ cm.data = d ∧ ∀ n ∈ ws, WsText n := by
  intro l
  induction l with
  | nil => rw [XCtx.styleIgnoreComment.back]; simp
  | cons n l ih =>
    have other : (∀ cm, n ≠ .comment cm) → ¬ WsText n →
        ¬ ∃ ws cm rest, n :: l = ws ++ .comment cm :: rest ∧ cm.data = d ∧ ∀ n ∈ ws, WsText n := by
      rintro h1 h2 ⟨ws, cm, rest, heq, _, hws⟩
      cases ws with
      | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact h1 cm heq.1
      | cons w ws => simp only [List.cons_append, List.cons.injEq] at heq; exact h2 (heq.1 ▸ hws w (by simp))
    cases n with
    | comment cm =>
      rw [XCtx.styleIgnoreComment.back]
      constructor
      · intro h; exact ⟨[], cm, l, rfl, by simpa using h, by simp⟩
      · rintro ⟨ws, cm', rest, heq, hd, hws⟩
        cases ws with
        | nil => simp only [List.nil_append, List.cons.injEq, SvelteCore.Node.comment.injEq] at heq; rw [heq.1, hd]
        | cons w ws =>
          simp only [List.cons_append, List.cons.injEq] at heq
          have := hws w (by simp)
          rw [← heq.1] at this; exact this.elim
    | text t =>
      rw [XCtx.styleIgnoreComment.back]
      by_cases ht : t.data.toList.all isJsWhitespace = true
      · rw [ite_eq_left ht, ih]
        constructor
        · rintro ⟨ws, cm, rest, heq, hd, hws⟩
          refine ⟨.text t :: ws, cm, rest, by rw [heq]; rfl, hd, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ht
          · exact hws x hx
        · rintro ⟨ws, cm, rest, heq, hd, hws⟩
          cases ws with
          | nil => simp at heq
          | cons w ws =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact ⟨ws, cm, rest, heq.2, hd, fun x hx => hws x (by simp [hx])⟩
      · rw [ite_eq_right ht]
        exact ⟨fun h => by simp at h, fun h => absurd h (other (by simp) ht)⟩
    | _ =>
      rw [XCtx.styleIgnoreComment.back]
      · exact ⟨fun h => by simp at h, fun h => absurd h (other (by simp) id)⟩
      all_goals simp

/-- The model finds exactly the comment before the style element (css.unused.ignore). -/
theorem comment_iff (c : Component) (s : Style) (d : String) :
    XCtx.styleIgnoreComment c s = some d ↔ ∃ cm, CommentBefore c s cm ∧ cm.data = d := by
  have hdef : XCtx.styleIgnoreComment c s = match (topBefore c s).getLast? with
    | none => none
    | some last => if (nodeSpan last).stop != s.span.start then none
        else XCtx.styleIgnoreComment.back (topBefore c s).reverse := rfl
  rw [hdef]
  cases hl : (topBefore c s).getLast? with
  | none =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨cm, ⟨_, _, _, _, last, h, _⟩, _⟩
    rw [hl] at h; simp at h
  | some last =>
    simp only
    by_cases hs : (nodeSpan last).stop = s.span.start
    · rw [ite_eq_right (by simp [hs]), back_iff]
      constructor
      · rintro ⟨ws, cm, rest, heq, hd, hws⟩
        refine ⟨cm, ⟨rest.reverse, ws.reverse, ?_, ?_, last, hl, hs⟩, hd⟩
        · rw [← List.reverse_reverse (topBefore c s), heq]; simp
        · intro n hn; exact hws n (List.mem_reverse.mp hn)
      · rintro ⟨cm, ⟨pre, ws, heq, hws, _⟩, hd⟩
        refine ⟨ws.reverse, cm, pre.reverse, by rw [heq]; simp, hd, ?_⟩
        intro n hn; exact hws n (List.mem_reverse.mp hn)
    · rw [ite_eq_left (by simpa using hs)]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨cm, ⟨_, _, _, _, last', h, h'⟩, _⟩
      rw [hl] at h; cases h; exact hs h'

/-- **css.unused.ignore.** If the comment before the style element is a `svelte-ignore` comment that names
    `css_unused_selector` (SvelteIgnoreCodes), no warning is reported for the style sheet; otherwise every
    warning is. -/
theorem ignore_iff (runes : Bool) (c : Component) (s : Style) (ws : List Nat) :
    ((∃ cm, CommentBefore c s cm ∧ isIgnoreComment cm.data = true ∧ "css_unused_selector" ∈ Ctx.ignoreCodes runes cm.data) →
      reported runes c s ws = []) ∧
    ((¬ ∃ cm, CommentBefore c s cm ∧ isIgnoreComment cm.data = true ∧ "css_unused_selector" ∈ Ctx.ignoreCodes runes cm.data) →
      reported runes c s ws = ws) := by
  have key : (styleIgnores runes c s).contains "css_unused_selector" = true ↔
      ∃ cm, CommentBefore c s cm ∧ isIgnoreComment cm.data = true ∧ "css_unused_selector" ∈ Ctx.ignoreCodes runes cm.data := by
    unfold styleIgnores
    cases h : XCtx.styleIgnoreComment c s with
    | none =>
      simp only [List.contains_nil, Bool.false_eq_true, false_iff]
      rintro ⟨cm, hc, _⟩
      have := (comment_iff c s cm.data).mpr ⟨cm, hc, rfl⟩
      rw [h] at this; simp at this
    | some d =>
      obtain ⟨cm, hc, rfl⟩ := (comment_iff c s d).mp h
      by_cases hi : isIgnoreComment cm.data = true
      · simp only [hi, ↓reduceIte, List.contains_iff_mem]
        constructor
        · intro h'; exact ⟨cm, hc, hi, h'⟩
        · rintro ⟨cm', hc', _, h'⟩
          have := (comment_iff c s cm'.data).mpr ⟨cm', hc', rfl⟩
          rw [h] at this; rw [Option.some.inj this]; exact h'
      · simp only [hi, Bool.false_eq_true, ↓reduceIte, List.contains_nil, false_iff]
        rintro ⟨cm', hc', hi', _⟩
        have := (comment_iff c s cm'.data).mpr ⟨cm', hc', rfl⟩
        rw [h] at this; rw [Option.some.inj this] at hi; exact hi hi'
  unfold reported
  exact ⟨fun h => ite_eq_left (key.mpr h), fun h => ite_eq_right (fun h' => h (key.mp h'))⟩

/-- `topBefore` for a component without `svelte:options`, whose top-level nodes `before ++ after` are in source
    order, as the parser gives them, with the style element between `before` and `after`
    (sec-css-unused-selector-warnings). -/
theorem topBefore_eq (c : Component) (s : Style) (before after : List SvelteCore.Node) (ho : c.options = [])
    (hf : c.fragment = before ++ after) (hs : before.Pairwise fun a b => (nodeSpan a).start ≤ (nodeSpan b).start)
    (hb : ∀ n ∈ before, (nodeSpan n).stop ≤ s.span.start) (ha : ∀ n ∈ after, s.span.start < (nodeSpan n).stop) :
    topBefore c s = before := by
  unfold topBefore
  have h1 : before.filter (fun n => decide ((nodeSpan n).stop ≤ s.span.start)) = before :=
    List.filter_eq_self.mpr fun n hn => by simpa using hb n hn
  have h2 : after.filter (fun n => decide ((nodeSpan n).stop ≤ s.span.start)) = [] :=
    List.filter_eq_nil_iff.mpr fun n hn => by have := ha n hn; simp; omega
  rw [ho, hf]
  simp only [List.map_nil, List.append_nil, List.filter_append, h1, h2]
  exact List.mergeSort_of_pairwise (by simpa using hs)

end SvelteStyle.Pkg17Styling05
