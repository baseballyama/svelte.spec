/-
  Annex D.7 (SvelteSSR), package 10-template-tags-06: a render tag among the nodes of a fragment in the server
  output with its markers (render.server, snippet.server).

  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.SsrIntHead

namespace SvelteSSR.Pkg10TemplateTags06

open SvelteCore SvelteRender

set_option autoImplicit false

variable {V L : Type} (P : Prog) (S : SCtx V) (M : Markers)
  (call : Scope V → List RNode → R V (List (DNode L)))

/-- **[render.server], [snippet.server]**: the server output of a fragment with a render tag whose callee is
    the snippet `d` exists exactly when that of the nodes before the tag, of the body in the snippet scope
    of the values of the arguments, and of the nodes after the tag exist; it is their concatenation in
    this order, the body between the markers of a render tag. -/
theorem ssr_tag (s : Scope V) (pre post : List RNode) {f : String} {args : List Js} {opt : Bool} {sid : Nat}
    {clo : Scope V} {d : SnipDef} (hl : s.lookup f = some (.snip sid clo)) (hs : P.snip sid = some d)
    (out : List (DNode L)) :
    sList P S M call s (pre ++ .render f args opt :: post) = .ok out ↔
      ∃ a b vs s' c, sList P S M call s pre = .ok a ∧ args.mapM (S.srv.eval s) = .ok vs ∧
        snippetScope S.srv clo d vs = .ok s' ∧ call s' d.body = .ok c ∧
        sList P S M call s post = .ok b ∧ out = a ++ (blk1 M .call c ++ b) := by
  rw [sList_append]
  simp only [sList, sNode, hl, hs]
  constructor
  · rintro ⟨a, x, h1, h2, rfl⟩
    obtain ⟨y, h3, h2⟩ := E.bind_ok h2
    obtain ⟨b, h4, h2⟩ := E.bind_ok h2
    cases E.pure_ok h2
    obtain ⟨vs, h5, h3⟩ := E.bind_ok h3
    obtain ⟨s', h6, h3⟩ := E.bind_ok h3
    obtain ⟨c, h7, h3⟩ := E.bind_ok h3
    cases E.pure_ok h3
    exact ⟨a, b, vs, s', c, h1, h5, h6, h7, h4, rfl⟩
  · rintro ⟨a, b, vs, s', c, h1, h2, h3, h4, h5, rfl⟩
    refine ⟨a, blk1 M .call c ++ b, h1, ?_, rfl⟩
    simp only [h2, h3, h4, h5, bind, Except.bind, pure, Except.pure]

end SvelteSSR.Pkg10TemplateTags06
