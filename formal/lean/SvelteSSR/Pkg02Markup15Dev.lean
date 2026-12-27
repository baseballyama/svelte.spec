/-
  Annex D.7 (SvelteSSR), work package 02-markup-15: the report of an invalid placement by the server renderer in
  development mode (html.placement.ssr-dev).

  `Pkg16SpecialElements10.lean` renders a program with the stack of open elements, across components and snippets, and
  collects the pairs that IsValidChild or IsValidDescendant rejects (`dRender`, `reports_iff`). Here the reports become
  the messages that the renderer writes to the console of the server, and `script` elements of the head output, each of
  which calls `console.error` with one message, as a JavaScript string literal (`literal`).
-/
import SvelteSSR.Pkg16SpecialElements10Server

namespace SvelteSSR.Pkg02Markup15.Dev

open SvelteCore SvelteRender SvelteSSR
open SvelteSSR.Pkg16SpecialElements10 (DCtx Rep dRender serXL reports_iff reports_tree elemsL reportsOf)
open SvelteStatic (isValidChild isValidDescendant)

set_option autoImplicit false

variable {V : Type}

/-- The code of the message (html.placement.ssr-dev). -/
def code : String := "node_invalid_placement_ssr"

/-- The message of a report: it contains the code; `wording` is implementation-defined. -/
def message (wording : Rep → String) (r : Rep) : String := code ++ ": " ++ wording r

/-- One code point in a JavaScript string literal between `"`: `<` is written as an escape, so that the literal cannot
    end the `script` element. -/
def quoteC (c : Char) : Str :=
  if c = '\\' then ['\\', '\\'] else if c = '"' then ['\\', '"'] else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r'] else if c = '<' then ['\\', 'x', '3', 'c'] else [c]

/-- The string literal of a String. -/
def literal (s : Str) : Str := '"' :: s.flatMap quoteC ++ ['"']

/-- The value of a string literal after its opening `"` (ECMA-262, for the escapes that `quoteC` writes); none if the
    text is no such literal. -/
def value : Str → Option Str
  | ['"'] => some []
  | '\\' :: '\\' :: cs => (value cs).map ('\\' :: ·)
  | '\\' :: '"' :: cs => (value cs).map ('"' :: ·)
  | '\\' :: 'n' :: cs => (value cs).map ('\n' :: ·)
  | '\\' :: 'r' :: cs => (value cs).map ('\r' :: ·)
  | '\\' :: 'x' :: '3' :: 'c' :: cs => (value cs).map ('<' :: ·)
  | c :: cs => if c = '\\' ∨ c = '"' ∨ c = '\n' ∨ c = '\r' then none else (value cs).map (c :: ·)
  | [] => none

/-- `<script>console.error(` -/
def scriptOpen : Str := "<script>console.error(".toList
/-- `)</script>` -/
def scriptClose : Str := ")</script>".toList

/-- The `script` element that reports a message in the browser (html.placement.ssr-dev). -/
def script (m : String) : Str := scriptOpen ++ literal m.toList ++ scriptClose

/-- Each value once, at its first place. -/
def once : List String → List String
  | [] => []
  | m :: ms => m :: (once ms).filter (fun x => !(x == m))

/-- What `render` gives in development mode or production mode (`dev`): the body, the head output with the `script`
    elements of the reports after its HTML, and the messages written to the console of the server
    (html.placement.ssr-dev). -/
def render (P : Prog) (D : DCtx V) (M : Markers) (dev : Bool) (wording : Rep → String) (fuel : Nat) (sc : Scope V)
    (ns : List RNode) : R V (Str × Str × List String) := do
  let x ← dRender (L := Unit) P D M dev fuel [] sc ns
  let ms := once (x.2.map (message wording))
  pure (serXL (rootOut M .root (dStripL x.1)), serXL (dHeadL M x.1) ++ ms.flatMap script, ms)

/-! ## Theorems -/

theorem value_quote (c : Char) (cs : Str) : value (quoteC c ++ cs) = (value cs).map (c :: ·) := by
  unfold quoteC
  repeat' split
  all_goals try (rename_i h; subst h; simp [value])
  rename_i h1 h2 h3 h4 _
  simp only [List.cons_append, List.nil_append]
  rw [value.eq_def]
  split
  all_goals simp_all

theorem value_literal : ∀ s : Str, value (s.flatMap quoteC ++ ['"']) = some s
  | [] => rfl
  | c :: s => by
    rw [List.flatMap_cons, List.append_assoc, value_quote, value_literal s]; rfl

theorem quote_no_lt (c : Char) : '<' ∉ quoteC c := by
  unfold quoteC
  repeat' split
  all_goals simp_all [eq_comm]

/-- **The script reports the message** (html.placement.ssr-dev): the text of the `script` element is a call of
    `console.error` with a string literal whose value is the message; the literal has no `<`, so the element ends where
    `script` ends it. -/
theorem script_reports (m : String) : ∃ l, script m = "<script>console.error(\"".toList ++ l ++ ")</script>".toList ∧
    value l = some m.toList ∧ '<' ∉ l := by
  refine ⟨m.toList.flatMap quoteC ++ ['"'], ?_, value_literal _, ?_⟩
  · simp [script, scriptOpen, scriptClose, literal]
  · rw [List.mem_append, List.mem_flatMap]
    rintro (⟨c, _, h⟩ | h)
    · exact quote_no_lt c h
    · revert h; decide

/-- The message contains the code (html.placement.ssr-dev). -/
theorem message_code (wording : Rep → String) (r : Rep) : code.toList <+: (message wording r).toList := by
  unfold message
  rw [String.toList_append, String.toList_append, List.append_assoc]
  exact List.prefix_append _ _

theorem mem_once {x : String} : ∀ {l : List String}, x ∈ once l ↔ x ∈ l
  | [] => Iff.rfl
  | m :: l => by
    simp only [once, List.mem_cons, List.mem_filter, mem_once (l := l), Bool.not_eq_true', beq_eq_false_iff_ne]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact .inl h
      · by_cases e : x = m
        · exact .inl e
        · exact .inr ⟨h, e⟩

/-- An element with the tag `child` is in the output `xs`, inside the elements `op`, the parent first, across all
    components and snippets, and `other` is its parent and does not admit it (IsValidChild), or an element further
    outwards and does not (IsValidDescendant). -/
def Violation (xs : List (DNode Unit)) (r : Rep) : Prop :=
  ∃ op, (r.child, op) ∈ elemsL [] xs ∧
    ((r.direct = true ∧ op[0]? = some r.other ∧ isValidChild r.child r.other = false) ∨
      (r.direct = false ∧ ∃ i, op[i + 1]? = some r.other ∧ isValidDescendant r.child (op.take (i + 2)) = false))

/-- **Invalid placements are reported** (html.placement.ssr-dev): when a program, with any components and snippets, is
    rendered in development mode, the head output is its HTML followed by `script` elements, one for each message. Every
    violation among the rendered elements has its message there, and every message is that of a violation; so without
    one the head output has no such element. The renderer writes the same messages to the console of the server. -/
theorem placement_dev (P : Prog) (D : DCtx V) (M : Markers) (wording : Rep → String) (fuel : Nat) (sc : Scope V)
    (ns : List RNode) {body head : Str} {log : List String}
    (h : render P D M true wording fuel sc ns = .ok (body, head, log)) :
    ∃ xs, (∃ r, dRender P D M true fuel [] sc ns = .ok (xs, r)) ∧
      body = serXL (rootOut M .root (dStripL xs)) ∧ head = serXL (dHeadL M xs) ++ log.flatMap script ∧
      (∀ r, Violation xs r → message wording r ∈ log) ∧
      (∀ m ∈ log, ∃ r, Violation xs r ∧ m = message wording r) ∧
      ((∀ r, ¬ Violation xs r) → head = serXL (dHeadL M xs) ∧ log = []) := by
  unfold render at h
  obtain ⟨⟨xs, r⟩, hx, h⟩ := E.bind_ok h
  have h := E.pure_ok h
  cases h
  have key := reports_iff P D M fuel sc ns xs r hx
  have h2 : ∀ m ∈ once (r.map (message wording)), ∃ r, Violation xs r ∧ m = message wording r := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_once.mp hm)
    exact ⟨x, (key x).mp hx, rfl⟩
  refine ⟨xs, ⟨r, hx⟩, rfl, rfl, fun x hv => mem_once.mpr (List.mem_map_of_mem ((key x).mpr hv)), h2, fun hn => ?_⟩
  have he : once (r.map (message wording)) = [] := by
    cases hl : once (r.map (message wording)) with
    | nil => rfl
    | cons m l =>
      obtain ⟨x, hx, _⟩ := h2 m (by rw [hl]; exact List.mem_cons_self)
      exact absurd hx (hn x)
  dsimp only
  rw [he]
  exact ⟨by simp, rfl⟩

/-- In production mode nothing is reported (html.placement.ssr-dev asks for development mode). -/
theorem placement_prod (P : Prog) (D : DCtx V) (M : Markers) (wording : Rep → String) (fuel : Nat) (sc : Scope V)
    (ns : List RNode) {body head : Str} {log : List String}
    (h : render P D M false wording fuel sc ns = .ok (body, head, log)) : log = [] := by
  unfold render at h
  obtain ⟨⟨xs, r⟩, hx, h⟩ := E.bind_ok h
  have h := E.pure_ok h
  cases h
  have : r = [] := by rw [reports_tree P D M false fuel [] sc ns xs r hx]; simp [reportsOf]
  subst this; rfl

end SvelteSSR.Pkg02Markup15.Dev
