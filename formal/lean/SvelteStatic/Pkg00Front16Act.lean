/-
  Annex D.5 (SvelteStatic), work package 00-front-16: the two forms of "the same with other positions"
  (notation.tests.whitespace-insignificant). `gComponent` (SvelteSyntax, Pkg00Front16Map.lean) is what the
  theorems on the parser are about, `A` and `S` (Pkg00Front16Types.lean, Pkg00Front16Component.lean) what
  the theorems on the checks are about.
-/
import SvelteSyntax.Pkg00Front16Ends
import SvelteStatic.Pkg00Front16Static

namespace SvelteStatic.Pkg00Front16

open SvelteCore SvelteSyntax.Pkg00Front16

/-- The map of positions of an `Mv` (sec-grammar-notation-abstract-syntax). -/
def pm (σ : Mv) : Pm := ⟨σ.st, σ.en, σ.en⟩

section
variable (σ : Mv)

theorem span_a : gSpan (pm σ) = A.SvelteCore.Span σ := rfl
theorem espan_a (e : ElementEnd) (s : Span) : gESpan (pm σ) e s = A.SvelteCore.Span σ s := by
  unfold gESpan; split <;> rfl
theorem js_a : gJs (pm σ) = A.SvelteCore.Js σ := rfl
theorem ident_a : gIdent (pm σ) = A.SvelteCore.Ident σ := rfl
theorem chunk_a : gChunk (pm σ) = A.SvelteCore.Chunk σ := by funext c; cases c <;> rfl
theorem value_a : gValue (pm σ) = A.SvelteCore.AttrValue σ := by
  funext c; cases c <;> first | rfl | simp only [gValue, act_simp, chunk_a]
theorem directive_a : gDirective (pm σ) = A.SvelteCore.Directive σ := by
  funext c; simp only [gDirective, act_simp, value_a]; rfl
theorem item_a : gItem (pm σ) = A.SvelteCore.AttrItem σ := by
  funext c; cases c <;> first | rfl | (simp only [gItem, act_simp, directive_a, value_a]; try rfl)

mutual
theorem node_a : ∀ n, gNode (pm σ) n = A.SvelteCore.Node σ n
  | .text _ | .comment _ | .expressionTag _ | .htmlTag _ | .renderTag _ | .constTag _ | .debugTag _
  | .declarationTag _ => rfl
  | .element e => by simp only [gNode, A.SvelteCore.Node, element_a e]
  | .ifBlock ⟨bs, a, s⟩ => by
    simp only [gNode, gIf, A.SvelteCore.Node, A.SvelteCore.IfBlock, branches_a bs, optNodes_a a, span_a]
  | .eachBlock ⟨e, c, i, k, b, f, s⟩ => by
    simp only [gNode, gEach, A.SvelteCore.Node, A.SvelteCore.EachBlock, nodes_a b, optNodes_a f, span_a, js_a, ident_a]
  | .awaitBlock ⟨e, p, t, c, s⟩ => by
    simp only [gNode, gAwait, A.SvelteCore.Node, A.SvelteCore.AwaitBlock, optNodes_a p, optClause_a t, optClause_a c,
      span_a, js_a]
  | .keyBlock ⟨e, b, s⟩ => by simp only [gNode, gKey, A.SvelteCore.Node, A.SvelteCore.KeyBlock, nodes_a b, span_a, js_a]
  | .snippetBlock ⟨n, t, p, b, s⟩ => by
    simp only [gNode, gSnippet, A.SvelteCore.Node, A.SvelteCore.SnippetBlock, nodes_a b, span_a, js_a, ident_a]
theorem nodes_a : ∀ ns, gNodes (pm σ) ns = AL.SvelteCore.Node σ ns
  | [] => rfl
  | n :: ns => by simp only [gNodes, AL.SvelteCore.Node, node_a n, nodes_a ns]
theorem element_a : ∀ e, gElement (pm σ) e = A.SvelteCore.Element σ e
  | ⟨f, n, ns, a, c, e, s⟩ => by
    simp only [gElement, A.SvelteCore.Element, nodes_a c, espan_a, span_a, item_a]
theorem branch_a : ∀ e, gBranch (pm σ) e = A.SvelteCore.IfBranch σ e
  | ⟨t, b, s⟩ => by simp only [gBranch, A.SvelteCore.IfBranch, nodes_a b, span_a, js_a]
theorem branches_a : ∀ e, gBranches (pm σ) e = AL.SvelteCore.IfBranch σ e
  | [] => rfl
  | b :: bs => by simp only [gBranches, AL.SvelteCore.IfBranch, branch_a b, branches_a bs]
theorem optNodes_a : ∀ e, gOptNodes (pm σ) e = AOL.SvelteCore.Node σ e
  | none => rfl
  | some b => by simp only [gOptNodes, AOL.SvelteCore.Node, nodes_a b]
theorem clause_a : ∀ e, gClause (pm σ) e = A.SvelteCore.AwaitClause σ e
  | ⟨p, b, o, s⟩ => by simp only [gClause, A.SvelteCore.AwaitClause, nodes_a b, span_a, js_a]
theorem optClause_a : ∀ e, gOptClause (pm σ) e = AO.SvelteCore.AwaitClause σ e
  | none => rfl
  | some b => by simp only [gOptClause, AO.SvelteCore.AwaitClause, clause_a b]
end

theorem import_a : gImport (pm σ) = A.SvelteCore.ImportSpecifier σ := by funext i; cases i <;> rfl
theorem top_a : gTopLevel (pm σ) = A.SvelteCore.TopLevelItem σ := by
  funext i; cases i <;> first | rfl | (simp only [gTopLevel, act_simp, import_a]; rfl)
theorem script_a : gScript (pm σ) = A.SvelteCore.Script σ := by
  funext s; simp only [gScript, act_simp, top_a]; rfl

end

/-! ## Nodes inside of a fragment -/

theorem child_g (m : Pm) (n : Node) : XCtx.childFragments (gNode m n) = (XCtx.childFragments n).map (gNodes m) := by
  cases n with
  | element e => obtain ⟨_, _, _, _, _, _, _⟩ := e; rfl
  | ifBlock b =>
    obtain ⟨bs, a, s⟩ := b
    have : (gBranches m bs).map (·.body) = (bs.map (·.body)).map (gNodes m) := by
      rw [gBranches_map, List.map_map, List.map_map]
      refine List.map_congr_left fun b _ => ?_
      obtain ⟨_, _, _⟩ := b; rfl
    simp only [gNode, gIf, XCtx.childFragments, this, List.map_append]
    cases a <;> rfl
  | eachBlock b => obtain ⟨_, _, _, _, _, f, _⟩ := b; cases f <;> rfl
  | awaitBlock b =>
    obtain ⟨_, p, t, c, _⟩ := b
    have hc : ∀ c : AwaitClause, (gClause m c).body = gNodes m c.body := by intro c; obtain ⟨_, _, _, _⟩ := c; rfl
    cases p <;> cases t <;> cases c <;>
      simp [gNode, gAwait, XCtx.childFragments, gOptNodes, gOptClause, hc]
  | keyBlock b => obtain ⟨_, _, _⟩ := b; rfl
  | snippetBlock b => obtain ⟨_, _, _, _, _⟩ := b; rfl
  | _ => rfl

theorem inside_g (m : Pm) {x : Node} {ns : List Node} (h : Inside x ns) : Inside (gNode m x) (gNodes m ns) := by
  induction h with
  | here h => rw [gNodes_map]; exact .here (List.mem_map_of_mem h)
  | @deep a f ns h1 h2 _ ih =>
    refine .deep (m := gNode m a) (f := gNodes m f) ?_ ?_ ih
    · rw [gNodes_map]; exact List.mem_map_of_mem h1
    · rw [child_g]; exact List.mem_map_of_mem h2

theorem inside_inv (m : Pm) {x : Node} {ms : List Node} (h : Inside x ms) :
    ∀ ns, ms = gNodes m ns → ∃ y, x = gNode m y ∧ Inside y ns := by
  induction h with
  | here h =>
    rintro ns rfl
    rw [gNodes_map] at h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact ⟨y, rfl, .here hy⟩
  | deep h1 h2 _ ih =>
    rintro ns rfl
    rw [gNodes_map] at h1
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
    rw [child_g] at h2
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
    obtain ⟨y, rfl, hy⟩ := ih f rfl
    exact ⟨y, rfl, .deep hz hf hy⟩

/-! ## Components -/

theorem spanN_eq (n : Node) : spanN n = nodeSpan n := by cases n <;> rfl

theorem l2_map {α : Type} {R : α → α → Prop} {f g : α → α} : ∀ {l' l : List α}, l'.map f = l.map g →
    (∀ x' x, f x' = g x → R x' x) → L2 R l' l
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => nomatch h
  | x' :: l', x :: l, h, hR => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons (hR _ _ h.1) (l2_map h.2 hR)

/-- **A component with moved positions** (sec-component-structure): from `gComponent` to `S`. -/
theorem moved_of (σ : Mv) {c' c : Component} (ht : c'.ts = c.ts)
    (h : gComponent Pm.id c' = gComponent (pm σ) c) (hs : Stops σ c) : S.SvelteCore.Component σ c' c := by
  simp only [gComponent, Component.mk.injEq] at h
  obtain ⟨-, -, h1, h2, h3, h4⟩ := h
  have gid : ∀ s : Script, gScript Pm.id s = s := fun s => by
    have : ∀ i, gTopLevel Pm.id i = i := by
      intro i
      have hd : ∀ d, gDeclarator Pm.id d = d := by
        intro d; obtain ⟨_, ns, i⟩ := d
        cases i <;> simp [gDeclarator, gJs_id, gIdent_id]
      have hi : ∀ d, gImport Pm.id d = d := by intro d; cases d <;> rfl
      have he : ∀ d, gExport Pm.id d = d := by intro d; rfl
      cases i <;> simp [gTopLevel, gJs_id, gIdent_id, List.map_id'', hd, hi, he]
    simp only [gScript]
    rw [List.map_id'' (f := gStatic Pm.id) (fun _ => rfl), List.map_id'' this]; rfl
  refine ⟨trivial, ht, l2_map h1 ?_, l2_map h2 ?_, l2_map h3 ?_, ?_, hs⟩
  · intro x' x h; rw [← script_a, ← h, gid]
  · intro x' x h
    simp only [nStyle, Style.mk.injEq] at h
    refine ⟨h.1, l2_map h.2.1 (fun a b h => h), trivial, h.2.2.2, trivial⟩
  · intro x' x h; rw [← element_a, ← h, gElement_id]
  · rw [gNodes_map, gNodes_map] at h4
    exact l2_map h4 fun x' x h => by rw [← node_a, ← h, gNode_id]

end SvelteStatic.Pkg00Front16
