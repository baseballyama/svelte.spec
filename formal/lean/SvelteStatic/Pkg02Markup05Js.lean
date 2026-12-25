/-
  Annex D.3 (SvelteStatic), work package 02-markup-05: which JavaScript node a JavaScript comment
  precedes (markup.ignore.script, markup.ignore.script-trailing, sec-svelte-ignore-evaluation).

  The input is the source text and, from an ECMAScript parser, the comments, the spans of the nodes of
  the programs and expressions, and the literals (`JsFacts`). Which comment applies to which node is
  not an input: `Trailing` and `Precedes` define it on the source text, and `trailingB` and
  `precedesB` decide it.
-/
import SvelteStatic.Analysis

namespace SvelteStatic.Pkg02Markup05

open SvelteCore

/-- A JavaScript line or block comment: its content (the text after `//`, or between `/*` and `*/`)
    and its span (sec-svelte-ignore). -/
structure JsComment where
  data : String
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The kinds of literals that text.warning.bidi-js distinguishes: a string literal, an element of a
    template literal (`TemplateCharacters`), a regular expression literal, and any other literal. -/
inductive LitKind where
  | string
  | template
  | regexp
  | other
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A literal with its value: the value of a string literal, the cooked value of a template literal
    element, and the source text of any other literal (text.warning.bidi-js). -/
structure JsText where
  kind : LitKind
  value : String
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The ECMAScript syntax that the rules of this package read, for all the JavaScript of a component:
    the comments in source order, the spans of the nodes (statements, declarations, expressions and
    their parts, not the program itself), the spans of the parenthesized expressions (from the `(` to the
    `)`; syntax trees often have no nodes for them), and the literals. -/
structure JsFacts where
  comments : List JsComment := []
  nodes : List Span := []
  parens : List Span := []
  literals : List JsText := []
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The spans that a comment can precede (markup.ignore.script): those of the statements, declarations
    and expressions, with the parenthesized expressions. -/
def JsFacts.targets (js : JsFacts) : List Span := js.nodes ++ js.parens

/-- `sp` lies within `outer`. -/
def Within (sp outer : Span) : Prop := outer.start ≤ sp.start ∧ sp.stop ≤ outer.stop

theorem contains_iff {outer sp : Span} : outer.contains sp = true ↔ Within sp outer := by
  simp [Span.contains, Within]

theorem Within.trans {a b c : Span} (h : Within a b) (h' : Within b c) : Within a c :=
  ⟨Nat.le_trans h'.1 h.1, Nat.le_trans h.2 h'.2⟩

/-! ## Trailing comments (markup.ignore.script-trailing) -/

/-- The code points that may stand between the end of a node and its trailing comment. -/
def isSeparator (c : Char) : Bool := c == ',' || c == ')' || c == ' ' || c == '\t'

/-- **A trailing comment** (markup.ignore.script-trailing): the comment follows the end of a node, with
    only `,`, `)`, spaces and tabs between the end of that node and the comment. -/
def Trailing (src : Array Char) (nodes : List Span) (k : JsComment) : Prop :=
  ∃ n ∈ nodes, n.stop ≤ k.span.start ∧
    ∀ i, n.stop ≤ i → i < k.span.start → ∃ c, src[i]? = some c ∧ isSeparator c = true

/-- `Trailing`, decided. -/
def trailingB (src : Array Char) (nodes : List Span) (k : JsComment) : Bool :=
  nodes.any (fun n => n.stop ≤ k.span.start &&
    (List.range (k.span.start - n.stop)).all (fun d => (src[n.stop + d]?).any isSeparator))

theorem trailing_iff (src : Array Char) (nodes : List Span) (k : JsComment) :
    trailingB src nodes k = true ↔ Trailing src nodes k := by
  simp only [trailingB, Trailing, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Option.any_eq_true]
  refine exists_congr (fun n => and_congr_right (fun _ => and_congr_right (fun hle => ?_)))
  constructor
  · intro h i h1 h2
    have := h (i - n.stop) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  · intro h d hd
    exact h _ (Nat.le_add_right _ _) (by omega)

/-! ## The node that a comment precedes (sec-svelte-ignore-evaluation) -/

/-- Only white space and comments stand between the positions `i` and `j` of the source text. -/
inductive Gap (src : Array Char) (cs : List JsComment) : Nat → Nat → Prop
  | refl (i : Nat) : Gap src cs i i
  | space {i j : Nat} {c : Char} : src[i]? = some c → isJsWhitespace c = true → Gap src cs (i + 1) j →
      Gap src cs i j
  | comment {i j : Nat} {k : JsComment} : k ∈ cs → k.span.start = i → i < k.span.stop →
      Gap src cs k.span.stop j → Gap src cs i j

theorem Gap.le {src : Array Char} {cs : List JsComment} {i j : Nat} (h : Gap src cs i j) : i ≤ j := by
  induction h <;> omega

/-- `Gap`, decided, with a bound of the number of steps. -/
def gapB (src : Array Char) (cs : List JsComment) : Nat → Nat → Nat → Bool
  | 0, i, j => i == j
  | f + 1, i, j => i == j || (decide (i < j) &&
      (((src[i]?).any isJsWhitespace && gapB src cs f (i + 1) j) ||
        cs.any (fun k => k.span.start == i && decide (i < k.span.stop) && gapB src cs f k.span.stop j)))

theorem gap_iff (src : Array Char) (cs : List JsComment) (f : Nat) : ∀ i j, j - i ≤ f →
    (gapB src cs f i j = true ↔ Gap src cs i j) := by
  induction f with
  | zero =>
    intro i j hf
    simp only [gapB, beq_iff_eq]
    constructor
    · rintro rfl; exact .refl _
    · intro h; have := h.le; omega
  | succ f ih =>
    intro i j hf
    simp only [gapB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.any_eq_true, Option.any_eq_true]
    constructor
    · rintro (rfl | ⟨hl, ⟨⟨c, hc, hw⟩, h⟩ | ⟨k, hk, ⟨hs, he⟩, h⟩⟩)
      · exact .refl _
      · exact .space hc hw ((ih _ _ (by omega)).mp h)
      · exact .comment hk hs he ((ih _ _ (by omega)).mp h)
    · intro h
      cases h with
      | refl => exact .inl rfl
      | space hc hw h =>
        have := h.le
        exact .inr ⟨by omega, .inl ⟨⟨_, hc, hw⟩, (ih _ _ (by omega)).mpr h⟩⟩
      | comment hk hs he h =>
        have := h.le
        exact .inr ⟨by omega, .inr ⟨_, hk, ⟨hs, he⟩, (ih _ _ (by omega)).mpr h⟩⟩

/-- **A JavaScript comment precedes a node** (sec-svelte-ignore-evaluation, markup.ignore.script): only
    white space and other comments lie between the end of the comment and the start of the node, and
    the comment is not a trailing comment of a node. -/
def Precedes (src : Array Char) (js : JsFacts) (k : JsComment) (n : Span) : Prop :=
  Gap src js.comments k.span.stop n.start ∧ ¬ Trailing src js.nodes k

/-- `Precedes`, decided. -/
def precedesB (src : Array Char) (js : JsFacts) (k : JsComment) (n : Span) : Bool :=
  gapB src js.comments (n.start - k.span.stop) k.span.stop n.start && !trailingB src js.nodes k

theorem precedes_iff (src : Array Char) (js : JsFacts) (k : JsComment) (n : Span) :
    precedesB src js k n = true ↔ Precedes src js k n := by
  simp only [precedesB, Precedes, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    trailing_iff, gap_iff src js.comments _ _ _ (Nat.le_refl _)]

end SvelteStatic.Pkg02Markup05
