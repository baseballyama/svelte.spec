/-
  Annex D.6 (SvelteRender), package 10-template-tags-06: a render tag among the nodes of a fragment in the
  core semantics (`SvelteRender/Semantics.lean`), for instantiation and for updates, and the snippet blocks
  that the translation of `snippet-instances` reads from the abstract syntax of a template.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg15Components05Render
import SvelteRender.Pkg10TemplateTags06Command

namespace SvelteRender.Pkg10TemplateTags06

open SvelteCore
open SvelteRender.Pkg15Components05 (rList_append)

set_option autoImplicit false

section
variable {V : Type} (P : Prog) (C : RCtx V)

/-- What a render tag of the snippet `d`, which closes over `clo`, shows in the scope `s`: the DOM of the body
    in the snippet scope of the values of the arguments (sec-rendersnippet). -/
def snippetDom (n : Nat) (s clo : Scope V) (d : SnipDef) (args : List Js) : R V (List (Tree V)) := do
  let vs ← args.mapM (C.eval s)
  let s' ← snippetScope C clo d vs
  render P C n s' d.body

/-- **[render.renders], [snippet.render.body]** in the core semantics: the DOM of the nodes before the render
    tag, then the DOM of the body, then the DOM of the nodes after the tag. -/
theorem core_tag (n : Nat) (s : Scope V) (pre post : List RNode) {f : String} {args : List Js} {opt : Bool}
    {sid : Nat} {clo : Scope V} {d : SnipDef} (hl : s.lookup f = some (.snip sid clo))
    (hs : P.snip sid = some d) :
    rList P C (render P C n) s (pre ++ .render f args opt :: post) = (do
      let a ← rList P C (render P C n) s pre
      let k ← snippetDom P C n s clo d args
      let b ← rList P C (render P C n) s post
      pure (a ++ k ++ b)) := by
  rw [rList_append]
  have hc : rNode P C (render P C n) s (.render f args opt) = snippetDom P C n s clo d args := by
    simp only [rNode, snippetDom, hl, hs]
  simp only [rList, hc]
  cases rList P C (render P C n) s pre with
  | error e => rfl
  | ok a =>
    cases snippetDom P C n s clo d args with
    | error e => rfl
    | ok k =>
      cases rList P C (render P C n) s post with
      | error e => rfl
      | ok b => simp [bind, Except.bind, pure, Except.pure]

/-- `core_tag` for the DOM that instantiation creates. -/
theorem core_mount (g n : Nat) (p : List Nat) (i : Nat) (s : Scope V) (pre post : List RNode) {f : String}
    {args : List Js} {opt : Bool} {sid : Nat} {clo : Scope V} {d : SnipDef}
    (hl : s.lookup f = some (.snip sid clo)) (hs : P.snip sid = some d) :
    (mList P C g (mount P C g n) p i s (pre ++ .render f args opt :: post)).map Inst.viewL = (do
      let a ← rList P C (render P C n) s pre
      let k ← snippetDom P C n s clo d args
      let b ← rList P C (render P C n) s post
      pure (a ++ k ++ b)) := by
  rw [mList_view P C (render P C n) (mount P C g n) (mount_view P C g n), core_tag P C n s pre post hl hs]

/-- `core_tag` for the DOM after an update in the new scope `s`, from any well-formed instance `is` of the
    fragment (**[render.args-reactive], [snippet.params.reactive]**: the body has the new values of the
    arguments). -/
theorem core_update (g n : Nat) (p : List Nat) (i : Nat) (s : Scope V) (pre post : List RNode) {f : String}
    {args : List Js} {opt : Bool} {sid : Nat} {clo : Scope V} {d : SnipDef}
    (hl : s.lookup f = some (.snip sid clo)) (hs : P.snip sid = some d) (is : List (Inst V))
    (hw : WFs P (pre ++ .render f args opt :: post) is) (hh : Inst.healthyL is = true) :
    (uList P C g (mount P C g n) (update P C g n) p i s (pre ++ .render f args opt :: post) is).map
        Inst.viewL = (do
      let a ← rList P C (render P C n) s pre
      let k ← snippetDom P C n s clo d args
      let b ← rList P C (render P C n) s post
      pure (a ++ k ++ b)) := by
  rw [uList_view P C (render P C n) (mount P C g n) (update P C g n) (mount_view P C g n)
    (update_view P C g n) g _ p i s is hw hh, core_tag P C n s pre post hl hs]

end

/-! ## The snippet blocks of a source fragment -/

namespace Cmd

open SvelteRender.Tiny

/-- **[snippet.scope.hoisting]**, the premise of `renders_declared` in terms of the source: every snippet
    block of a fragment of the abstract syntax, at any position, is a snippet block of its translation, with
    its name, its parameters and the translation of its body. -/
theorem frag_snippet {b : SnippetBlock} : ∀ (n : Nat) {F : List Node} {ns : List (Nd TV)},
    frag n F = .ok ns → .snippetBlock b ∈ F → ∃ m ps body, parseParams b.parameters.text = some ps ∧
      frag m b.body = .ok body ∧
      .snippet b.name.name (ps.map (paramOf (fuelOf b.parameters.text))) body ∈ ns
  | 0, _, _, h => by simp only [frag] at h; cases h
  | n + 1, [], _, _ => fun h => by cases h
  | n + 1, nd :: F, ns, h => fun hb => by
    simp only [frag] at h
    cases h1 : node n nd with
    | error e => rw [h1] at h; cases h
    | ok xs =>
      cases h2 : frag n F with
      | error e => rw [h1, h2] at h; cases h
      | ok ys =>
        rw [h1, h2] at h
        cases h
        rcases List.mem_cons.mp hb with rfl | hb
        · cases n with
          | zero => simp only [node] at h1; cases h1
          | succ n =>
            simp only [node] at h1
            split at h1
            · rename_i ps hp
              cases h3 : frag n b.body with
              | error e => rw [h3] at h1; cases h1
              | ok body =>
                rw [h3] at h1
                cases h1
                exact ⟨n, ps, body, hp, h3, by simp⟩
            · cases h1
        · obtain ⟨m, ps, body, h3, h4, h5⟩ := frag_snippet n h2 hb
          exact ⟨m, ps, body, h3, h4, List.mem_append_right _ h5⟩

end Cmd

end SvelteRender.Pkg10TemplateTags06
