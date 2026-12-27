/-
  Annex D.7 (SvelteSSR), work package 02-markup-10: a start tag that satisfies the hypotheses of
  `server_boolean_string`, with the values of the command `render-spread`.
-/
import SvelteSSR.Pkg02Markup10
import SvelteSSR.Pkg19CustomElements08Command
import SvelteRender.Pkg02Markup09Examples

namespace SvelteSSR.Pkg02Markup10.Examples

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR.Pkg19CustomElements08

/-- The values of the command; an expression is a name of the scope, and ToString of a String is written so that the
    kernel can evaluate it. -/
def S : XCtx TV :=
  { Cmd.host with
    eval := SvelteRender.Pkg02Markup09.Examples.C.eval
    text := fun v => match v with
      | .str s => pure s
      | v => Cmd.host.text v
    string? := fun v => match v with
      | .str s => some s
      | _ => none }

/-- The values of the command satisfy `StringLaws`. -/
theorem host_strings : StringLaws S := by
  intro v s h
  cases v with
  | str t =>
    cases h
    refine ⟨rfl, rfl, ?_⟩
    show Tiny.toBoolean (.str s) = true ∨ s = ""
    by_cases ht : s = ""
    · exact .inr ht
    · exact .inl (by simp [Tiny.toBoolean, ht])
  | _ => cases h

/-- `<input {...o} disabled="">` -/
def items : List Item := [.spread { kind := .expression, span := ⟨0, 0⟩, text := "o" }, .plain (.attr "disabled" (.text ""))]
/-- `o = { disabled: false, Required: 'x' }` -/
def sc : Scope TV := [("o", .val (.obj [("disabled", .bool false), ("Required", .str "x")]))]

example : StringLaws S ∧ items.any Item.isSpread = true ∧ isCE .html "input" items = false ∧
    ∃ t, srvTag S .html "input" items sc = .ok t := by
  have hce : isCE .html "input" items = false := by simp [isCE, isHtml, hasIs, items]
  refine ⟨host_strings, rfl, hce, ?_⟩
  have h : SvelteRender.Pkg02Markup09.Examples.holds (srvTag S .html "input" items sc) (fun _ => true) = true := by
    unfold srvTag srvAttrs
    rw [hce]
    decide +kernel
  obtain ⟨t, h, -⟩ := SvelteRender.Pkg02Markup09.Examples.of_holds h
  exact ⟨t, h⟩
#guard (match srvTag S .html "input" items sc with
  | .ok t => t.d.attrs == [("required", ""), ("disabled", "")]
  | .error _ => false)

/-- `server_empty_string` and `server_skipped`: `<svg {...o}>` with `o = { disabled: '', f: () => 1, $$x: 'a' }`. -/
def items2 : List Item := [.spread { kind := .expression, span := ⟨0, 0⟩, text := "o" }]
def sc2 : Scope TV := [("o", .val (.obj [("disabled", .str ""), ("f", .host 1), ("$$x", .str "a")]))]

example : (∀ v s, S.string? v = some s → S.text v = .ok s) ∧ items2.any Item.isSpread = true ∧
    ∃ t, srvTag S .svg "svg" items2 sc2 = .ok t ∧ t.d.attrs = [("disabled", "")] := by
  refine ⟨fun v s h => ?_, rfl, ?_⟩
  · cases v with
    | str t => cases h; rfl
    | _ => cases h
  have h : SvelteRender.Pkg02Markup09.Examples.holds (srvTag S .svg "svg" items2 sc2)
      (fun t => decide (t.d.attrs = [("disabled", "")])) = true := by
    have hce : isCE .svg "svg" items2 = false := rfl
    unfold srvTag srvAttrs
    rw [hce]
    decide +kernel
  obtain ⟨t, h, ht⟩ := SvelteRender.Pkg02Markup09.Examples.of_holds h
  exact ⟨t, h, of_decide_eq_true ht⟩

end SvelteSSR.Pkg02Markup10.Examples
