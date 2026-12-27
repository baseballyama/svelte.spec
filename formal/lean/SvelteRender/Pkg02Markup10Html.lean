/-
  Annex D.6 (SvelteRender), work package 02-markup-10: the values of the command `render-spread`. They are those of
  `render-attributes` (`Pkg02Markup09.tiny`) with null, functions (`.host n` is `() => n`) and the own properties of
  objects. `tiny_slaws` discharges the hypothesis `SLaws` of the theorems. The interfaces are `htmlIdl`.
-/
import SvelteRender.Pkg02Markup10
import SvelteRender.Pkg02Markup09Html

namespace SvelteRender.Pkg02Markup10

open SvelteCore SvelteRender.Pkg02Markup09

/-- The values of the command. -/
def tiny : SCtx Tiny.TV :=
  { Pkg02Markup09.tiny with
    null := .null
    isFn := fun v => match v with
      | .host _ => true
      | _ => false
    props := fun v => match v with
      | .obj kvs => pure kvs
      | .undef | .null | .num _ | .bool _ | .host _ => pure []
      | _ => throw (.model "the spread of a String or an array") }

/-- The values of the command satisfy the facts of ECMA-262 that the theorems use. -/
theorem tiny_slaws : SLaws tiny where
  toLaws := ⟨tiny_laws.1, tiny_laws.2, tiny_laws.3, tiny_laws.4, tiny_laws.5, tiny_laws.6, tiny_laws.7, tiny_laws.8⟩
  nullish_null := rfl
  nullish_undefined := rfl
  isUndefined_undefined := rfl
  truthy_nullish v h := by cases v <;> first | rfl | cases h
  string_nullish v h := by cases v <;> first | rfl | cases h
  fn_nullish v h := by cases v <;> first | rfl | cases h
  fn_string v h := by cases v <;> first | rfl | cases h
  class_nullish b v h := by cases v <;> first | (cases b <;> rfl) | cases h

end SvelteRender.Pkg02Markup10
