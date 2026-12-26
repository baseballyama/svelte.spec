/-
  Annex D (SvelteElements), package 02-markup-08: an update that satisfies the hypotheses of
  `destroyed_removed`, checked by the kernel.
-/
import SvelteElements.Pkg02Markup08Destroy
import SvelteRender.Pkg02Markup08Examples

namespace SvelteElements.Pkg02Markup08.Examples

open SvelteCore SvelteRender SvelteRender.Pkg02Markup08 SvelteRender.Pkg02Markup08.Examples

def P0 : SvelteRender.Prog := { snippets := [], comps := [] }

/-- `<div>{#if x}<p>a</p>{/if}</div>` -/
def body : List RNode :=
  [.element .html "div" [] [.ifb (js "x") [.element .html "p" [] [.text [.text "a"]]] []]]

def shown : List (Inst String) :=
  [.elem (0, [0]) .html "div" ⟨[], none, none, []⟩
    [.ifb true [.elem (0, [0, 0, 0]) .html "p" ⟨[], none, none, []⟩ [.text (0, [0, 0, 0, 0]) "a"]]]]

def hidden : List (Inst String) := [.elem (0, [0]) .html "div" ⟨[], none, none, []⟩ [.ifb false []]]

/-- The branch of the block inside the `div` is destroyed, and its `p` and text are not in the DOM. -/
example : mount P0 C 0 5 [] [("x", .val "1")] body = .ok shown → update P0 C 1 5 [] [("x", .val "")] body shown =
    .ok hidden → ∀ id ∈ nodeIdsL (domL [Inst.elem (V := String) (0, [0, 0, 0]) .html "p" ⟨[], none, none, []⟩
      [.text (0, [0, 0, 0, 0]) "a"]]), id ∉ nodeIdsL (domL hidden) :=
  fun hm hu => destroyed_removed (C := C) (fun a b h => by simp only [C, beq_iff_eq] at *; exact h.symm)
    (fun a b c h1 h2 => by simp only [C, beq_iff_eq] at *; exact h1.trans h2) (.mount hm) Nat.zero_lt_one hu
    (.here (.inElem (.here (.ifb (by decide)))))

/-- The hypotheses of the previous example hold. -/
example : mount P0 C 0 5 [] [("x", .val "1")] body = .ok shown := by rfl
example : update P0 C 1 5 [] [("x", .val "")] body shown = .ok hidden := by rfl

end SvelteElements.Pkg02Markup08.Examples
