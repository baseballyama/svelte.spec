/-
  Annex D.7 (SvelteSSR), work package 02-markup-09: start tags that satisfy the hypotheses of the theorems about
  the server output, checked by the kernel with the values of `Pkg02Markup09Examples.lean` of `SvelteRender`.
-/
import SvelteSSR.Pkg02Markup09
import SvelteSSR.Pkg19CustomElements08Command
import SvelteRender.Pkg02Markup09Examples

namespace SvelteSSR.Pkg02Markup09.Examples

open SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Pkg02Markup09
open SvelteRender.Pkg02Markup09.Examples (ex s1 s2 holds of_holds)

/-- The values of the command; an expression is a name of the scope. -/
def S : Pkg19CustomElements08.XCtx TV :=
  { Pkg19CustomElements08.Cmd.host with
    eval := SvelteRender.Pkg02Markup09.Examples.C.eval
    text := tiny.text
    string? := tiny.string? }

/-- The attributes of a start tag of the server. -/
def out (tag : String) (items : List Pkg02Markup09.Item) (sc : Scope TV) : Option (List (String × String)) :=
  match serverAttrs S .html tag items sc with
  | .ok as => some as
  | .error _ => none

/-- `<progress onclick={f} value={n} max="5">`, where `n` is 0. -/
def prog : List Pkg02Markup09.Item := [("onclick", ex "f"), ("value", ex "n"), ("max", .text "5")]

/-- `server_value`, `server_attr`, `server_from`: `value` is written for 0, and nothing for `onclick`. -/
example : (∀ i ∈ [prog[2]], writes .html "value" i = false) ∧ (∀ i ∈ prog, writes .html "onclick" i = false) :=
  ⟨by decide +kernel, by decide +kernel⟩
#guard out "progress" prog s1 == some [("value", "0"), ("max", "5")]

/-- `<input ONCLICK={f} READONLY={t} data-a={v}>`. -/
def upper : List Pkg02Markup09.Item := [("ONCLICK", ex "f"), ("READONLY", ex "t"), ("data-a", ex "v")]

/-- `server_uppercase`: the text of the function is written under the lowercased name. -/
example : "ONCLICK".startsWith "on" = false ∧ "ONCLICK".toLower.startsWith "on" = true ∧
    ∀ i ∈ [upper[1], upper[2]], writes .html "ONCLICK".toLower i = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
#guard out "input" upper s1 == some [("onclick", "() => 1"), ("readonly", ""), ("data-a", "a")]

/-- `server_alias`: `READONLY` with a truthy value (above), and with a falsy one. -/
example : "READONLY".toLower ∈ tableNames ∧ ("READONLY" ≠ "defaultValue" ∧ "READONLY" ≠ "defaultChecked") ∧
    "READONLY".toLower ∈ booleanNames ∧ S.nullish S.undefined = true ∧
    (∀ w, S.string? w = some "" → S.truthy w = false) ∧ "input".contains '-' = false ∧
    Pkg19CustomElements08.isCE .html "input" (upper.map (toItem .html)) = false ∧
    ∀ i ∈ [upper[2]], writes .html "READONLY".toLower i = false := by
  have hc : "input".contains '-' = false := by simp
  refine ⟨by decide +kernel, by decide, by decide +kernel, rfl, fun w h => ?_, hc, ?_, by decide +kernel⟩
  · cases w <;> cases h; rfl
  · unfold Pkg19CustomElements08.isCE
    rw [hc]
    decide +kernel
#guard out "input" upper s2 == some [("onclick", "() => 2"), ("data-a", "b")]

/-- `server_alias_plain`: `<input DEFAULTVALUE={v}>` writes `defaultvalue`; with the spelling `defaultValue` the
    start tag is outside the model. -/
example : "DEFAULTVALUE".toLower ∈ tableNames ∧ "DEFAULTVALUE".toLower ∉ booleanNames :=
  ⟨by decide +kernel, by decide +kernel⟩
#guard out "input" [("DEFAULTVALUE", ex "v")] s1 == some [("defaultvalue", "a")]
#guard out "input" [("defaultValue", ex "v")] s1 == none

end SvelteSSR.Pkg02Markup09.Examples
