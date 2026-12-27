/-
  Annex D.6 (SvelteRender), work package 02-markup-11: the values of the command `class-style-attributes`, those of
  the tiny language (`SvelteRender/Tiny.lean`), and the proof that they satisfy `Laws`.
-/
import SvelteRender.Pkg02Markup11Reqs
import SvelteRender.Pkg14ElementDirectives04Tiny

namespace SvelteRender.Pkg02Markup11

open SvelteCore SvelteRender.Tiny
open SvelteRender.Pkg14ElementDirectives04 (tiny_string)

/-- Whether an expression is a literal, a template literal or a binary expression (sec-toclassattribute). The tiny
    language has no template literals; `&&`, `||` and `??` are logical and no binary expressions. -/
def tinyDirect (e : Js) : Bool := match parseExpr e.text with
  | some (.lit _) => true
  | some (.bin op _ _) => !["&&", "||", "??"].contains op
  | _ => false

/-- The values of the command. -/
def tiny : Vals TV := Vals.ofOracle oracle env tinyDirect 64

/-- The values of the command satisfy the facts of ECMA-262 that the theorems use. -/
theorem tiny_laws : Laws tiny where
  shape_ofString _ := rfl
  shape_string v s h := by cases v <;> first | rfl | cases h
  string_ofString := tiny_string
  str_string v s h := by
    cases v with
    | str t =>
      rw [show tiny.string? (.str t) = some t from tiny_string t] at h; cases h
      show Except.ok (toStr (.str s)) = _
      simp [toStr]
    | _ => cases h
  text_string v s h := by
    cases v with
    | str t =>
      rw [show tiny.string? (.str t) = some t from tiny_string t] at h; cases h
      show Except.ok (toStr (.str s)) = _
      simp [toStr]
    | _ => cases h
  nullish_shape v sh h := by
    cases v <;> cases h <;> constructor <;> intro h <;> first | rfl | cases h
  shape_true := rfl
  str_true := by show Except.ok (toStr (.bool true)) = _; simp [toStr]

end SvelteRender.Pkg02Markup11
