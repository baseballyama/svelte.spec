/-
  Annex D.7 (SvelteSSR), work package 02-markup-14: the hypotheses of the theorems can hold, with the host of the examples of work
  package 11-bindings-04 (that of the executable, `H_eq`), and what the definitions give in small cases.

  See spec/93-annex-d-formal/07-ssr.md, sec-annex-d-ssr-pkg-02-14.
-/
import SvelteSSR.Pkg11Bindings04Examples
import SvelteSSR.Pkg02Markup14Command

namespace SvelteSSR.Pkg02Markup14.Examples

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR SvelteSSR.Pkg11Bindings04
open SvelteSSR.Pkg11Bindings04.Cmd (js host_lawful)
open SvelteSSR.Pkg11Bindings04.Ex (H H_eq vars go of_good ex st el sp noKey_sp)
open SvelteRender.Pkg02Markup14 (Chunk lower)
open SvelteRender.Pkg02Markup12 (Ws Solid ws_all)

/-- What the theorems assume of the host. -/
example : H.Lawful ∧ ∀ s, H.text (H.srv.ofString s) = .ok s ∧ H.nullish (H.srv.ofString s) = false :=
  ⟨H_eq ▸ host_lawful _, fun _ => ⟨rfl, rfl⟩⟩

theorem noKey_id (nm : String) (h : keyOf .html "id" ≠ nm) : NoKey H .html vars nm [sp, st "id" "i"] := by
  intro i hi b ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact noKey_sp _ _ ha
  · exact h ha.1.symm

theorem unbound {nm e : String} : Unbound ([sp, st "id" "i"] ++ ex nm e :: []) := by
  intro n b h; simp [sp, st, ex] at h

/-- `area_attribute`: a `textarea` with a value, next to a spread attribute. -/
theorem witness_area :
    "value".toLower = "value" ∧ Unbound ([sp, st "id" "i"] ++ ex "value" "v" :: []) ∧ NoKey H .html vars "value" [sp, st "id" "i"] ∧
    NoKey H .html vars "value" [] ∧ ∃ b hd l, go [el "textarea" ([sp, st "id" "i"] ++ ex "value" "v" :: [])] = (.ok (b, hd), l) :=
  ⟨by decide +kernel, unbound, noKey_id _ (by decide +kernel), fun _ h => absurd h List.not_mem_nil, of_good (by decide +kernel)⟩

/-- `area_content`: static text, and content with an expression tag. -/
theorem witness_content (cs : List (Chunk Js)) (h : cs = [.text "\n\nx"] ∨ cs = [.text "a", .expr (js "v")]) :
    Unbound [sp, st "id" "i"] ∧ NoKey H .html vars "value" [sp, st "id" "i"] ∧ (∀ s, lower (.content cs) = .static s → s ≠ "") ∧
    ∃ b hd l, go [areaNode [sp, st "id" "i"] cs] = (.ok (b, hd), l) := by
  refine ⟨by intro n b h; simp [sp, st] at h, noKey_id _ (by decide +kernel), ?_, ?_⟩
  · rcases h with rfl | rfl
    · intro s hs
      have : s = "\nx" := by
        have h : lower (.content [Chunk.text "\n\nx"] : SvelteRender.Pkg02Markup14.Src Js) = .static "\nx" := by with_unfolding_all rfl
        rw [h] at hs; cases hs; rfl
      rw [this]; decide +kernel
    · intro s hs; cases hs
  · rcases h with rfl | rfl <;> exact of_good (by decide +kernel)

/-- `area_default_value`. -/
theorem witness_default :
    Unbound ([sp, st "id" "i"] ++ ex "defaultValue" "v" :: []) ∧
    NoKey H .html vars "value" ([sp, st "id" "i"] ++ ex "defaultValue" "v" :: []) ∧
    NoKey H .html vars "defaultvalue" [sp, st "id" "i"] ∧
    ∃ b hd l, go [el "textarea" ([sp, st "id" "i"] ++ ex "defaultValue" "v" :: [])] = (.ok (b, hd), l) := by
  refine ⟨unbound, ?_, noKey_id _ (by decide +kernel), of_good (by decide +kernel)⟩
  intro i hi b ha
  rcases List.mem_append.mp hi with h | h
  · exact noKey_id _ (by decide +kernel) i h b ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; exact absurd ha.1 (by decide +kernel)

/-- Options with a value and with text. (The spread attributes are for the kernel, as in Pkg11Bindings04Examples.lean.) -/
def opts : List BNode :=
  [el "option" [sp, st "value" "a"] [.text [.text "A"]], el "optgroup" [sp] [el "option" [sp] [.text [.text "a<b"]]]]

/-- `select_value`: the value is not undefined; `select_default`: there is no `value`; `select_without_value`: neither. -/
theorem witness_select :
    (∀ v, attrValue H.srv vars (.expr (js "v")) = .ok v → H.isUndefined v = false) ∧
    (∃ b hd l, go [el "select" ([sp, st "id" "i"] ++ ex "value" "v" :: []) opts] = (.ok (b, hd), l)) ∧
    (∃ b hd l, go [el "select" ([sp, st "id" "i"] ++ ex "defaultValue" "v" :: []) opts] = (.ok (b, hd), l)) ∧
    ∃ b hd l, go [el "select" [sp, st "id" "i"] opts] = (.ok (b, hd), l) := by
  refine ⟨fun v h => ?_, of_good (by decide +kernel), of_good (by decide +kernel), of_good (by decide +kernel)⟩
  have hv : attrValue H.srv vars (.expr (js "v")) = .ok (.str "a<b") := by with_unfolding_all rfl
  rw [hv] at h; cases h; rfl

/-- `option_text`: a source with white space around the text and inside it. -/
example : Ws [' ', '\n'] ∧ Solid "a b".toList ∧ Ws ['\t'] := by
  refine ⟨ws_all.mp rfl, ⟨⟨'a', [' ', 'b'], rfl, rfl⟩, ['a', ' '], 'b', rfl, rfl⟩, ws_all.mp rfl⟩

def refs : SvelteSyntax.NamedRefs := [("amp;", "&"), ("lt;", "<")].map (fun p => (p.1.toList.map Char.toNat, p.2.toList.map Char.toNat))
#guard optionText refs " \n a &amp; &lt;b> " = "a & <b>"
#guard optionText refs " 1\n" = "1" && optionText refs " \n" = ""

end SvelteSSR.Pkg02Markup14.Examples
