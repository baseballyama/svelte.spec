/-
  Annex D.7 (SvelteSSR), work package 02-markup-11: start tags that satisfy the hypotheses of the theorems about the
  server output, checked by the kernel, and the output of the command for some values.
-/
import SvelteSSR.Pkg02Markup11Command
import SvelteRender.Pkg02Markup11Examples

namespace SvelteSSR.Pkg02Markup11.Examples

open SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Pkg02Markup11
open SvelteRender.Pkg02Markup11.Examples (C laws js expr quoted text bare spread sc ob css tag1 tag2 tag3)
open SvelteRender.Lower (avalOf)
open SvelteRender.BindEventsExt.Markup (lastOf)

/-- A compiler that knows the expression `e` of the examples, which is the empty String in every scope of the
    values `D`. -/
def K : Compiler TV := { known := fun e => if e.text = "e" then some (.str "") else none, keep := true }

/-- The values of the examples, where the name `e` is a constant. -/
def D : Vals TV := { C with eval := fun s e => if e.text = "e" then pure (.str "") else C.eval s e }

theorem lawsD : Laws D := ⟨laws.1, laws.2, laws.3, laws.4, laws.5, laws.6, laws.7, laws.8⟩

/-- `Compiler.Sound`: this one, and that of the command for its values (`Cmd.compiler_sound`). -/
theorem sound : K.Sound D := by
  intro e v h s
  unfold K at h
  dsimp only at h
  split at h
  · rename_i he
    cases h
    show (if e.text = "e" then _ else _) = _
    rw [ite_eq_left he]; rfl
  · cases h

/-- `server_tokens`, `server_class`, `server_static_empty`, `server_style`, `server_hydrates`: a start tag whose class and
    style have every character that is escaped. -/
example : nameOKU "p".toList = true ∧ NoNul D K (sc (.str "a\"<&>b")) tag1 ∧ inTemplate "style" tag1 = false ∧
    (∃ out, serverTag D K (sc (.str "a\"<&>b")) "p" tag1 = .ok out) ∧
    HasValue D (sc (.str "a\"<&>b")) tag1 "style" (.str "a\"<&>b") := by
  have h1 : serverClass D K (sc (.str "a\"<&>b")) tag1 = .ok (some "a\"<&>b") := by
    rw [serverClass_eq lawsD sound]
    show (D.str (.str "a\"<&>b") >>= fun s => pure (attrOf s)) = _
    rw [lawsD.str_string (.str "a\"<&>b") _ (lawsD.string_ofString _)]; rfl
  have hv : HasValue D (sc (.str "a\"<&>b")) tag1 "style" (.str "a\"<&>b") := ⟨_, rfl, (fun h => by cases h), rfl⟩
  have h2 : serverStyle D K (sc (.str "a\"<&>b")) tag1 = .ok (some "a\"<&>b") := by
    unfold serverStyle
    rw [serverStyleString_eq lawsD sound, styleOf_value lawsD hv]
    unfold styleBaseV
    rw [show D.nullish (.str "a\"<&>b") = false from rfl, lawsD.text_string (.str "a\"<&>b") _ (lawsD.string_ofString _)]
    rfl
  refine ⟨by decide, ?_, by decide +kernel, ⟨_, by unfold serverTag; rw [h1, h2]; rfl⟩, hv⟩
  rintro t (h | h)
  · rw [h1] at h; cases h; decide
  · rw [h2] at h; cases h; decide

/-- `server_class_empty`: `class={e}` with a known empty String, `class="{e}{e}"`, `class={v}` and `{...o}` with the
    value null. -/
example : folded D K (avalOf (.expression (js "e") false ⟨0, 0⟩)) = some "" ∧
    folded D K (avalOf (.chunks .double [.expression (js "e") ⟨0, 0⟩, .expression (js "e") ⟨0, 0⟩])) = some "" ∧
    D.eval (sc .null) (js "v") = .ok .null ∧ classString D true .null = .ok "" ∧
    ∃ ps, merged D (sc .null) tag3 = .ok ps ∧ lastOf ps "class" = some .null := by
  have hs : ∀ s, D.string? (.str s) = some s := lawsD.string_ofString
  refine ⟨?_, ?_, rfl, rfl, ⟨_, rfl, rfl⟩⟩
  · show D.string? (.str "") = _
    exact hs ""
  · have ht := lawsD.text_string _ _ (hs "")
    show foldParts D K [.expr (js "e"), .expr (js "e")] = _
    have hk : K.known (js "e") = some (.str "") := rfl
    simp only [foldParts, hk, ht]
    rfl

/-- The output of the command, as text. -/
def out (items : List AttrItem) (v : TV) : Option String :=
  match serverTag C Cmd.compiler (sc v) "p" items with
  | .ok s => some (String.ofList s)
  | .error _ => none

#guard out tag1 (.str "a\"<&b") == some "<p class=\"a&quot;&lt;&amp;b\" style=\"a&quot;&lt;&amp;b\">"
#guard out tag1 .null == some "<p>"
#guard out tag1 (.str "") == some "<p>"
#guard out tag3 (.str "") == some "<p style=\"\">"
#guard out [text "class" "", text "style" ""] .null == some "<p style=\"\">"
#guard out [bare "class"] .null == some "<p class=\"\">"
#guard out [spread "o", bare "class"] .null == some "<p class=\"true\">"
#guard out [expr "class" "''"] .null == some "<p>"
#guard out [quoted "class" "v"] ob == some "<p class=\"[object Object]\">"

end SvelteSSR.Pkg02Markup11.Examples
