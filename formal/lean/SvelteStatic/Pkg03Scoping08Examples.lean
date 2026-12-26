/-
  Annex D.3 (SvelteStatic), work package 03-scoping-08: the hypothesis of `generics_ignored` holds for components with
  `generics` attributes, and is needed.
-/
import SvelteStatic.Pkg03Scoping08Generics
import SvelteStatic.Pkg01SourceText06Examples

namespace SvelteStatic.Pkg03Scoping08.Examples

open SvelteCore SvelteStatic.Unified SvelteStatic.Pkg02Markup05 SvelteStatic.Pkg01SourceText06
open SvelteStatic.Pkg01SourceText06.Examples (input attr script comp)

/-- `<script module generics="<"></script><script lang="ts" generics foo></script>` (ts.generics). -/
def two : Component :=
  comp [script 0 [attr "module" none 8, attr "generics" (some "<") 10],
    script 50 [attr "lang" (some "ts") 58, attr "generics" none 60, attr "foo" none 62]]

/-- The diagnostics are those without the two attributes, and the attribute `foo` still gives its warning (ts.generics). -/
example : checkIgnores (input true) {} (drop two) = checkIgnores (input true) {} two ∧
    (⟨.base .script_unknown_attribute, ⟨62, 63⟩⟩ : UDiag) ∈ checkIgnores (input true) {} two := by
  refine ⟨generics_ignored two _ _ (by decide), (mem_only (k := .base .script_unknown_attribute)).mp ?_ |>.1⟩
  rw [script_unknown_attribute]
  decide +kernel

/-- `<script generics generics></script>`: the second attribute is an error source.static-attribute.duplicate, as for every
    name, so `generics_ignored` needs its hypothesis. -/
example : (⟨.base .attribute_duplicate, ⟨10, 11⟩⟩ : UDiag) ∈
    checkIgnores (input true) {} (comp [script 0 [attr "generics" none 8, attr "generics" none 10]]) :=
  (attribute_duplicate _ _ _ _).mpr (.inl ⟨_, List.mem_append_left _ (List.mem_cons_self),
    [attr "generics" none 8], _, [], rfl, rfl, attr "generics" none 8, List.mem_cons_self, rfl⟩)

end SvelteStatic.Pkg03Scoping08.Examples
