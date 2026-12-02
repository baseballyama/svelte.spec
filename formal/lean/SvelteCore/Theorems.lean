/-
  Annex D.3 (SvelteCore): properties of the shared definitions.
  See spec/93-annex-d-formal/03-core.md (sec-annex-d-core-theorems).
-/
import SvelteCore.Template

namespace SvelteCore

/-- The rune names of the table of sec-rune-names are pairwise distinct: GetRuneName
    (sec-getrunename) identifies the rune from its name. -/
theorem Rune.ofName?_name (r : Rune) : Rune.ofName? r.name = some r := by
  cases r <;> rfl

/-- A value written `"{e}"` or `'{e}'` has the same expression as `{e}` (bind.syntax.quoted,
    sec-bind-directive-syntax; use.syntax, sec-use-directive-syntax; class.syntax,
    sec-class-directive-syntax; the parameters expression of sec-transition-directive-syntax; the
    expression value of an event attribute, sec-event-attributes-syntax). -/
theorem AttrValue.singleExpression?_quoted (q : Quote) (e : Js) (sp : Span) :
    (AttrValue.chunks q [Chunk.expression e sp]).singleExpression? =
      (AttrValue.expression e false sp).singleExpression? := rfl

/-- A value whose first chunk is text has no expression value: white space around the expression
    inside the quotation marks is text, so `name=" {e} "` does not have an expression value
    (sec-event-attributes-syntax). -/
theorem AttrValue.singleExpression?_text (q : Quote) (raw data : String) (sp : Span)
    (cs : List Chunk) :
    (AttrValue.chunks q (Chunk.text raw data sp :: cs)).singleExpression? = none := by
  cases cs <;> rfl

/-- A value has an expression value exactly when its list of texts and expression tags is a single
    expression tag (StaticOptionValue step 2, sec-staticoptionvalue: "a value written as `{expr}`,
    `"{expr}"` or `'{expr}'` is a list of one expression tag"). -/
theorem AttrValue.singleExpression?_iff (v : AttrValue) (e : Js) :
    v.singleExpression? = some e ↔ ∃ sp, v.chunkList = [Chunk.expression e sp] := by
  cases v with
  | boolean => simp [singleExpression?, chunkList]
  | expression e' s sp =>
    simp only [singleExpression?, chunkList, Option.some.injEq, List.cons.injEq, Chunk.expression.injEq,
      and_true, exists_and_left]
    constructor
    · intro h; exact ⟨h, sp, rfl⟩
    · intro ⟨h, _⟩; exact h
  | chunks q cs =>
    match cs with
    | [] => simp [singleExpression?, chunkList]
    | [Chunk.expression e' sp] =>
      simp only [singleExpression?, chunkList, Option.some.injEq, List.cons.injEq,
        Chunk.expression.injEq, and_true, exists_and_left]
      constructor
      · intro h; exact ⟨h, sp, rfl⟩
      · intro ⟨h, _⟩; exact h
    | [Chunk.text r d sp] => simp [singleExpression?, chunkList]
    | _ :: _ :: _ => simp [singleExpression?, chunkList]

end SvelteCore
