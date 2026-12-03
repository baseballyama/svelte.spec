/-
  Annex D.5 (SvelteStatic): the checked elements of the accessibility diagnostics are complete
  (sec-a11y-applicability, sec-annex-d-static-a11y, sec-annex-d-static-es).

  `ElemIn anc ns e ancE` states, independently of `checkedElements`, that the element `e` occurs
  with ancestors `ancE` in the template nodes `ns` (whose ancestors are `anc`): in the list itself, in the content of an element
  (any form: regular elements, components, special elements), or in a branch of an `if`, `each`,
  `await`, `key` or snippet block (a11y.scope.elements: "every regular element of the template,
  wherever it appears"; the content of components and special elements is checked,
  a11y.scope.not-components). `checkedElements_complete` proves that every such occurrence that
  is a checked element (`isChecked`: a regular element or a `svelte:element`,
  a11y.scope.elements, a11y.scope.svelte-element, a11y.scope.not-components) is listed by
  `checkedElements`; with `checkedElements_form` (SvelteStatic/A11yTheorems.lean) the list has
  exactly the checked elements of the template.
-/
import SvelteStatic.A11y

namespace SvelteStatic.A11y

open SvelteCore

/-- `ElemIn anc ns e ancE`: the element `e`, whose ancestors are `ancE`, occurs in the list of
    template nodes `ns`, whose ancestors are `anc` (a11y.scope.elements, sec-a11y-applicability):
    in the list itself, in the content of an element of any form, or in a branch of a block. -/
inductive ElemIn : List Anc → List Node → Element → List Anc → Prop where
  | here {anc : List Anc} {ns : List Node} {e : Element} :
      Node.element e ∈ ns → ElemIn anc ns e anc
  | inElement {anc : List Anc} {ns : List Node} {e e' : Element} {ancE : List Anc} :
      Node.element e' ∈ ns →
      ElemIn (Anc.element e'.form e'.name (attrNames e'.attributes) :: anc) e'.children e ancE →
      ElemIn anc ns e ancE
  | inIf {anc : List Anc} {ns : List Node} {e : Element} {ancE : List Anc} {b : IfBlock}
      {br : IfBranch} : Node.ifBlock b ∈ ns → br ∈ b.branches →
      ElemIn (Anc.block .if_ :: anc) br.body e ancE → ElemIn anc ns e ancE
  | inElse {anc : List Anc} {ns : List Node} {e : Element} {ancE : List Anc} {b : IfBlock}
      {alt : List Node} : Node.ifBlock b ∈ ns → b.alternate = some alt →
      ElemIn (Anc.block .if_ :: anc) alt e ancE → ElemIn anc ns e ancE
  | inEach {anc : List Anc} {ns : List Node} {e : Element} {ancE : List Anc} {b : EachBlock} :
      Node.eachBlock b ∈ ns → ElemIn (Anc.block .each :: anc) b.body e ancE → ElemIn anc ns e ancE
  | inEachElse {anc : List Anc} {ns : List Node} {e : Element} {ancE : List Anc} {b : EachBlock}
      {fb : List Node} : Node.eachBlock b ∈ ns → b.fallback = some fb →
      ElemIn (Anc.block .each :: anc) fb e ancE → ElemIn anc ns e ancE
  | inPending {anc : List Anc} {ns : List Node} {e : Element} {ancE : List Anc} {b : AwaitBlock}
      {p : List Node} : Node.awaitBlock b ∈ ns → b.pending = some p →
      ElemIn (Anc.block .await :: anc) p e ancE → ElemIn anc ns e ancE
  | inThen {anc : List Anc} {ns : List Node} {e : Element} {ancE : List Anc} {b : AwaitBlock}
      {cl : AwaitClause} : Node.awaitBlock b ∈ ns → b.thenClause = some cl →
      ElemIn (Anc.block .await :: anc) cl.body e ancE → ElemIn anc ns e ancE
  | inCatch {anc : List Anc} {ns : List Node} {e : Element} {ancE : List Anc} {b : AwaitBlock}
      {cl : AwaitClause} : Node.awaitBlock b ∈ ns → b.catchClause = some cl →
      ElemIn (Anc.block .await :: anc) cl.body e ancE → ElemIn anc ns e ancE
  | inKey {anc : List Anc} {ns : List Node} {e : Element} {ancE : List Anc} {b : KeyBlock} :
      Node.keyBlock b ∈ ns → ElemIn (Anc.block .key :: anc) b.body e ancE → ElemIn anc ns e ancE
  | inSnippet {anc : List Anc} {ns : List Node} {e : Element} {ancE : List Anc}
      {b : SnippetBlock} : Node.snippetBlock b ∈ ns →
      ElemIn (Anc.block .snippet :: anc) b.body e ancE → ElemIn anc ns e ancE

/-- Whether a node is neither a comment nor a text node (the nodes that `occNodes` visits). (sec-a11y-applicability) -/
def nodeVisited : Node → Bool
  | .comment _ | .text _ => false
  | _ => true

/-- A visited node of a list contributes its checked elements, with some ignore data, to those
    of the list. -/
theorem occNodes_sub (anc : List Anc) (n : Node) (hv : nodeVisited n = true) :
    ∀ (ns : List Node), n ∈ ns → ∀ (ign pend : List String), ∃ ign',
      ∀ o ∈ occNode anc ign' n, o ∈ occNodes anc ign pend ns := by
  intro ns
  induction ns with
  | nil => intro h; cases h
  | cons m ns ih =>
    intro hm ign pend
    rcases List.mem_cons.mp hm with e | e
    · subst e
      refine ⟨ign ++ pend, fun o ho => ?_⟩
      cases n <;> simp only [nodeVisited] at hv <;> simp only [occNodes] <;>
        exact List.mem_append_left _ ho
    · cases m with
      | comment cm =>
        obtain ⟨i, hi⟩ := ih e ign (if isIgnoreComment cm.data then pend ++ [cm.data] else pend)
        exact ⟨i, fun o ho => by simp only [occNodes]; exact hi o ho⟩
      | text t =>
        obtain ⟨i, hi⟩ := ih e ign pend
        exact ⟨i, fun o ho => by simp only [occNodes]; exact hi o ho⟩
      | _ =>
        obtain ⟨i, hi⟩ := ih e ign []
        exact ⟨i, fun o ho => by simp only [occNodes]; exact List.mem_append_right _ (hi o ho)⟩

theorem occBranch_eq (anc : List Anc) (ign : List String) (br : IfBranch) :
    occBranch anc ign br = occNodes anc ign [] br.body := by
  cases br; rfl

theorem occBranches_sub (anc : List Anc) (ign : List String) (br : IfBranch) :
    ∀ (bs : List IfBranch), br ∈ bs → ∀ o ∈ occNodes anc ign [] br.body, o ∈ occBranches anc ign bs
  | [], h => by cases h
  | b :: bs, h => by
    intro o ho
    simp only [occBranches]
    rcases List.mem_cons.mp h with e | e
    · subst e; exact List.mem_append_left _ (by rw [occBranch_eq]; exact ho)
    · exact List.mem_append_right _ (occBranches_sub anc ign br bs e o ho)

/-- Every occurrence of a checked element in a list of template nodes is one of the checked
    elements of the list, whatever the ignore data. -/
theorem occNodes_complete {anc : List Anc} {ns : List Node} {e : Element} {ancE : List Anc}
    (h : ElemIn anc ns e ancE) (hc : isChecked ancE e = true) :
    ∀ (ign pend : List String), ∃ o ∈ occNodes anc ign pend ns, o.elem = ⟨e, ancE⟩ := by
  induction h with
  | @here anc ns e hm =>
    intro ign pend
    obtain ⟨i, hi⟩ := occNodes_sub anc (.element e) rfl ns hm ign pend
    refine ⟨⟨⟨e, anc⟩, i⟩, hi _ ?_, rfl⟩
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    simp only [occNode, occElement]
    exact List.mem_append_left _ (by simp [hc])
  | @inElement anc ns e e' ancE hm _ ih =>
    intro ign pend
    obtain ⟨i, hi⟩ := occNodes_sub anc (.element e') rfl ns hm ign pend
    obtain ⟨o, ho, he⟩ := ih hc i []
    refine ⟨o, hi _ ?_, he⟩
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e'
    simp only [occNode, occElement]
    exact List.mem_append_right _ ho
  | @inIf anc ns e ancE b br hm hb _ ih =>
    intro ign pend
    obtain ⟨i, hi⟩ := occNodes_sub anc (.ifBlock b) rfl ns hm ign pend
    obtain ⟨o, ho, he⟩ := ih hc i []
    refine ⟨o, hi _ ?_, he⟩
    obtain ⟨branches, alternate, sp⟩ := b
    simp only [occNode, occIf]
    exact List.mem_append_left _ (occBranches_sub _ _ br branches hb o ho)
  | @inElse anc ns e ancE b alt hm hb _ ih =>
    intro ign pend
    obtain ⟨i, hi⟩ := occNodes_sub anc (.ifBlock b) rfl ns hm ign pend
    obtain ⟨o, ho, he⟩ := ih hc i []
    refine ⟨o, hi _ ?_, he⟩
    obtain ⟨branches, alternate, sp⟩ := b
    simp only at hb; subst hb
    simp only [occNode, occIf, occOpt]
    exact List.mem_append_right _ ho
  | @inEach anc ns e ancE b hm _ ih =>
    intro ign pend
    obtain ⟨i, hi⟩ := occNodes_sub anc (.eachBlock b) rfl ns hm ign pend
    obtain ⟨o, ho, he⟩ := ih hc i []
    refine ⟨o, hi _ ?_, he⟩
    obtain ⟨_, _, _, _, body, fallback, _⟩ := b
    simp only [occNode, occEach]
    exact List.mem_append_left _ ho
  | @inEachElse anc ns e ancE b fb hm hb _ ih =>
    intro ign pend
    obtain ⟨i, hi⟩ := occNodes_sub anc (.eachBlock b) rfl ns hm ign pend
    obtain ⟨o, ho, he⟩ := ih hc i []
    refine ⟨o, hi _ ?_, he⟩
    obtain ⟨_, _, _, _, body, fallback, _⟩ := b
    simp only at hb; subst hb
    simp only [occNode, occEach, occOpt]
    exact List.mem_append_right _ ho
  | @inPending anc ns e ancE b p hm hb _ ih =>
    intro ign pend
    obtain ⟨i, hi⟩ := occNodes_sub anc (.awaitBlock b) rfl ns hm ign pend
    obtain ⟨o, ho, he⟩ := ih hc i []
    refine ⟨o, hi _ ?_, he⟩
    obtain ⟨_, pending, th, ca, _⟩ := b
    simp only at hb; subst hb
    simp only [occNode, occAwait, occOpt]
    exact List.mem_append_left _ (List.mem_append_left _ ho)
  | @inThen anc ns e ancE b cl hm hb _ ih =>
    intro ign pend
    obtain ⟨i, hi⟩ := occNodes_sub anc (.awaitBlock b) rfl ns hm ign pend
    obtain ⟨o, ho, he⟩ := ih hc i []
    refine ⟨o, hi _ ?_, he⟩
    obtain ⟨_, pending, th, ca, _⟩ := b
    simp only at hb; subst hb
    obtain ⟨_, body, _, _⟩ := cl
    simp only [occNode, occAwait, occClause]
    exact List.mem_append_left _ (List.mem_append_right _ ho)
  | @inCatch anc ns e ancE b cl hm hb _ ih =>
    intro ign pend
    obtain ⟨i, hi⟩ := occNodes_sub anc (.awaitBlock b) rfl ns hm ign pend
    obtain ⟨o, ho, he⟩ := ih hc i []
    refine ⟨o, hi _ ?_, he⟩
    obtain ⟨_, pending, th, ca, _⟩ := b
    simp only at hb; subst hb
    obtain ⟨_, body, _, _⟩ := cl
    simp only [occNode, occAwait, occClause]
    exact List.mem_append_right _ ho
  | @inKey anc ns e ancE b hm _ ih =>
    intro ign pend
    obtain ⟨i, hi⟩ := occNodes_sub anc (.keyBlock b) rfl ns hm ign pend
    obtain ⟨o, ho, he⟩ := ih hc i []
    refine ⟨o, hi _ ?_, he⟩
    obtain ⟨_, body, _⟩ := b
    simp only [occNode, occKey]
    exact ho
  | @inSnippet anc ns e ancE b hm _ ih =>
    intro ign pend
    obtain ⟨i, hi⟩ := occNodes_sub anc (.snippetBlock b) rfl ns hm ign pend
    obtain ⟨o, ho, he⟩ := ih hc i []
    refine ⟨o, hi _ ?_, he⟩
    obtain ⟨_, _, _, body, _⟩ := b
    simp only [occNode, occSnippet]
    exact ho

/-- a11y.scope.elements, a11y.scope.svelte-element, a11y.scope.not-components
    (sec-a11y-applicability): every occurrence of a checked element in the template of a
    component, wherever it appears (in elements, components, special elements and blocks), is one
    of `checkedElements`; the checks of the clause are performed for it. -/
theorem checkedElements_complete (c : Component) (e : Element) (anc : List Anc)
    (h : ElemIn [] c.fragment e anc) (hc : isChecked anc e = true) :
    ∃ o ∈ checkedElements c, o.elem = ⟨e, anc⟩ := by
  unfold checkedElements
  exact occNodes_complete h hc [] []

end SvelteStatic.A11y
