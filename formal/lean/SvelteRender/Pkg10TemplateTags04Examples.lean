/-
  Annex D.6 (SvelteRender), package 10-template-tags-04: the hypotheses of `export_rendered` can be
  satisfied together: the exporter of the examples of SvelteStatic,

    <script module>export { s, a as b, nope };</script>
    {#snippet a()}{/snippet}

  lowered with the render calls of the tiny language, and an importer with
  `import { b as l } from ...`. See sec-exporting-snippets.
-/
import SvelteRender.Pkg10TemplateTags04
import SvelteRender.Tiny
import SvelteStatic.Pkg10TemplateTags04Examples

namespace SvelteRender.Pkg10TemplateTags04.Examples

open SvelteCore SvelteRender.Tiny SvelteStatic SvelteStatic.Pkg10TemplateTags04
open SvelteStatic.Pkg10TemplateTags04.Examples (xcomp xspec xacc)
open SvelteStatic.Pkg01SourceText03.Examples (input trees snippetA spec)

/-- The lowering of the exporter: the nodes and the snippet table (sec-snippet-block). -/
theorem lowered : ∃ d, Unify.lowerComponent [] Tiny.renderCall xcomp.fragment {} =
    .ok ([.snippet "a" 0], { next := 1, snippets := [(0, d)] }) := ⟨_, rfl⟩

/-- `export_rendered`: every render tag `{@render l()}` of the importer shows the body of `a`. -/
example (m rest : Scope TV) (x : TV) : ∃ sid d, (snippetBinds m [.snippet "a" 0]).lookup "a" =
    some (.snip sid m) ∧ LoweredFrom [] Tiny.renderCall snippetA d ∧ ∃ sc : Scope TV,
      sc.lookup "l" = some (.snip sid m) ∧ ∀ g k p,
        (mount ⟨[(0, d)], []⟩ Tiny.ctx g (k + 1) p ([("x", .val x)] ++ sc ++ rest) [.render "l" [] false]).map
          Inst.viewL = (snippetScope Tiny.ctx m d []).bind
            (fun s => render ⟨[(0, d)], []⟩ Tiny.ctx k s d.body) := by
  obtain ⟨d0, h⟩ := lowered
  obtain ⟨sid, d, h1, h2, h3, h4, _, h5⟩ := export_rendered (input trees true) xcomp xspec
    (b := snippetA) List.mem_cons_self rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) xacc (specifier_unique (by decide +kernel) xspec) (by decide +kernel) h
    (P := ⟨[(0, d0)], []⟩) (fun _ h => h) (by simp) Tiny.ctx m
  have hs : sid = 0 := by
    have : (snippetBinds m [.snippet "a" 0]).lookup "a" = some (.snip 0 m) := rfl
    rw [show snippetA.name.name = "a" from rfl, this] at h2
    cases h2; rfl
  subst hs
  have hd : d = d0 := by cases h3; rfl
  subst hd
  refine ⟨0, d, h2, h4, importScope (moduleExports m _ _) [("b", "l")], ?_, fun g k p =>
    (h5 [("b", "l")] "l" (by simp) (.head _) [("x", .val x)] rest rfl [] false [] rfl g k p).1⟩
  simp only [importScope, List.filterMap_cons, List.filterMap_nil]
  have h1' : (moduleExports m [.snippet "a" 0] _).lookup "b" = some (.snip 0 m) := h1
  rw [h1']; rfl

end SvelteRender.Pkg10TemplateTags04.Examples
