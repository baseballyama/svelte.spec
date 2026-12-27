/-
  Annex D.12 (SvelteElements), package "01-source-text-12": every development-only runtime error of Annex C occurs
  in some run of the operations of `ErrCase`, so that no constructor and no hypothesis of it is empty.
-/
import SvelteElements.Pkg01SourceText12Dev
import SvelteRender.Pkg16SpecialElements09Command
import SvelteRender.Pkg11Bindings05Command
import SvelteRender.Pkg09ControlFlow05Examples
import SvelteReactivity.Pkg06Props07Examples
import SvelteReactivity.Pkg05DerivedEffects03Examples
import SvelteStdlib.Pkg03Scoping05Examples
import SvelteSSR.Pkg18SsrHydration03Examples

namespace SvelteElements.Pkg01SourceText12.Dev

open SvelteCore SvelteRender

set_option autoImplicit false

/-- The code `c` occurs in development mode. -/
def Occurs (c : String) : Prop := ∃ occ cond : Prop, ErrCase true c occ cond ∧ occ

theorem Occurs.of {c : String} {occ cond : Prop} (h : ErrCase true c occ cond) (hc : cond) : Occurs c :=
  ⟨occ, cond, h, (err_iff h).2 ⟨rfl, hc⟩⟩

theorem o_checkbox : Occurs "bind_invalid_checkbox_value" :=
  .of (.checkbox (V := Pkg11Bindings05.Cmd.Val) Pkg11Bindings05.Cmd.ops (Pkg11Bindings05.Cmd.host []) true Pkg11Bindings05.Cmd.ops.undef
    ⟨"checkbox", [], .tmpl .nil, none, none, none, "", []⟩) rfl

theorem o_methods : Occurs "component_api_changed" :=
  .of (.methods ⟨true, false⟩ 0 ["x"] (by decide)) rfl

theorem o_new : Occurs "component_api_invalid_new" :=
  .of (.construct ⟨true, false⟩ true) ⟨rfl, rfl⟩

theorem o_self : Occurs "derived_references_self" :=
  .of (.self SvelteReactivity.Pkg05DerivedEffects03.Ex.c (by decide) 0 (stk := [0]) (chk := []) (d := 0)
    (st := SvelteReactivity.Pkg05DerivedEffects03.Ex.st false false none 0) (by decide) rfl (by decide)) trivial

theorem o_key : Occurs "each_key_volatile" :=
  .of (.key Pkg09ControlFlow05.oracle Pkg09ControlFlow05.Examples.E true (Pkg09ControlFlow05.Examples.js "[x]")
    (Pkg09ControlFlow05.Examples.itemS [.undef] 0) _ _ rfl) rfl

theorem o_hydratable : Occurs "hydratable_missing_but_required" :=
  .of (.hydratable (V := Nat) (S := Nat) (E := Nat) ⟨some, id, fun _ => [], fun _ => [], fun _ => []⟩ true true [] "k" (.ok 1)) ⟨rfl, rfl⟩

theorem o_clobbering : Occurs "hydratable_clobbering" := by
  open SvelteSSR.Pkg18SsrHydration03 SvelteSSR.Pkg18SsrHydration03.Examples in
  have h : callsOf 0 ((go 60 (pClobber 120 122)).log.take 2) = [⟨"k", .ok 120⟩, ⟨"k", .ok 122⟩] := rfl
  refine .of (.clobbering SvelteSSR.Pkg18SsrHydration03.Examples.tiny true _ 0 _
    (SvelteSSR.Pkg18SsrHydration03.Examples.go_reach 60 (SvelteSSR.Pkg18SsrHydration03.Examples.pClobber 120 122)) 0 _ rfl _ rfl rfl ?_)
    ⟨1, ⟨"k", .ok 122⟩, 122, 2, 0, rfl, rfl, by decide, by decide, by decide⟩
  intro c hc v hv p hp
  have hc := (h ▸ hc : c ∈ [⟨"k", .ok 120⟩, ⟨"k", .ok 122⟩])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> cases hv <;> simp [SvelteSSR.Pkg18SsrHydration03.Examples.tiny] at hp <;> simp [hp]

theorem o_render : Occurs "invalid_snippet" := .of (.render true false false 0 .undef) ⟨rfl, rfl, rfl⟩

theorem o_call : Occurs "invalid_snippet_arguments" :=
  .of (.call ⟨.client, true⟩ 0 []) (by rw [← Pkg10TemplateTags08.accepts_iff]; decide)

theorem o_convert : Occurs "snippet_without_render_tag" := .of (.convert ⟨.client, true⟩ 0) trivial

theorem o_rest : Occurs "props_rest_readonly" :=
  .of (.rest (SvelteReactivity.Pkg15Components04.objOf SvelteReactivity.Pkg15Components04.Examples.E
      SvelteReactivity.Pkg15Components04.Examples.L) [] SvelteReactivity.Pkg06Props07.Examples.t true (.str "a")
      .undef SvelteReactivity.Pkg06Props07.Examples.h0) trivial

theorem o_rune : Occurs "rune_outside_svelte" := .of (.rune true true [] "$state") ⟨rfl, by decide, rfl⟩

theorem o_store : Occurs "store_invalid_shape" :=
  .of (.store { SvelteStdlib.Pkg03Scoping05.Examples.cfg with dev := true }
    (SvelteStdlib.Pkg03Scoping05.init (fun _ => .undef) (fun _ => .undef)) .effect 0 0 (.num 1)) (by simp)

theorem o_this : Occurs "svelte_element_invalid_this_value" :=
  .of (.this (Pkg16SpecialElements09.Cmd.world true []) (.bool true) 0) ⟨rfl, rfl⟩

/-- **Every development-only runtime error of Annex C occurs in development mode**, except `invariant_violation`, which
    reports a failure of the implementation (options.dev.diagnostics). -/
theorem errors_covered : ∀ c ∈ devErrors, c ≠ "invariant_violation" → Occurs c := by
  have all : ∀ c ∈ devErrors, c ∈ ["bind_invalid_checkbox_value", "component_api_changed", "component_api_invalid_new",
      "derived_references_self", "each_key_volatile", "hydratable_missing_but_required", "invalid_snippet",
      "props_rest_readonly", "rune_outside_svelte", "hydratable_clobbering", "invalid_snippet_arguments",
      "invariant_violation", "snippet_without_render_tag", "store_invalid_shape", "svelte_element_invalid_this_value"] := by
    decide +kernel
  intro c hc hn
  have := all c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact o_checkbox
  · exact o_methods
  · exact o_new
  · exact o_self
  · exact o_key
  · exact o_hydratable
  · exact o_render
  · exact o_rest
  · exact o_rune
  · exact o_clobbering
  · exact o_call
  · exact absurd rfl hn
  · exact o_convert
  · exact o_store
  · exact o_this

end SvelteElements.Pkg01SourceText12.Dev
