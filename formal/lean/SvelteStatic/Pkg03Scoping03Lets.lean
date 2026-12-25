/-
  Annex D.5 (SvelteStatic), package 03-scoping-03: a component as a program (`assignProg`) with the
  scopes of `let:` directives of sec-let-directive-scoping.

  `componentProg` (package 05-derived-effects-01) declares the names of the `let:` directives of an
  element in the scope of its whole content. `assignProg` is that program with the two corrections
  that `Pkg91AnnexBLegacy01.checkLets` makes for the names of `check`, so that the rules of
  sec-assignments-early-errors resolve an assigned name as the specification does:

  * the start tag of an element is in the scope of its own `let:` directives, unless the element is
    a component element without a `slot` attribute (`tagChain`);
  * an element for a named slot among the children of such a component element is outside the scope
    of the `let:` directives of the component element (the parameter `hid`).

  `node_frags`, `script_frag` and `bind_frag` say which fragments the program has.
-/
import SvelteStatic.Pkg05DerivedEffects01Component
import SvelteStatic.Pkg91AnnexBLegacy01Scope

namespace SvelteStatic.Pkg03Scoping03

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Pkg91AnnexBLegacy01 (Slotless namedSlot)

section Lower

variable (tree : Js → List Es)

/-- The scope chain of the start tag of an element of a fragment with the scope chain `ch`: it is in
    the scope of the `let:` directives of the element, unless the element is a component element
    without a `slot` attribute (sec-let-directive-scoping). -/
def tagChain (ch : List ScopeId) (e : Element) : List ScopeId :=
  if Slotless (.element e.form e.name (attrNames e.attributes)) then ch
  else scopeAt e.span.start 1 :: ch

/-- The JavaScript fragments of a node itself, as `ownFrags`, with the start tag of an element in
    the scope chain `tagChain` (sec-scope-tree, sec-let-directive-scoping). -/
def ownScoped (ch : List ScopeId) : Node → List Frag
  | .element e => e.attributes.flatMap (itemFrags tree (tagChain ch e)) ++
      e.attributes.flatMap (letFrags tree (scopeAt e.span.start 1 :: ch))
  | n => ownFrags tree ch n

mutual

/-- The fragments of a node and of its content (sec-fragments, sec-scope-tree). -/
def nodeScoped (hid ch : List ScopeId) : Node → List Frag
  | .element e =>
    if namedSlot (attrNames e.attributes) then
      ownScoped tree hid (.element e) ++ elementScoped hid e
    else ownScoped tree ch (.element e) ++ elementScoped ch e
  | .ifBlock b => ownScoped tree ch (.ifBlock b) ++ ifScoped ch b
  | .eachBlock b => ownScoped tree ch (.eachBlock b) ++ eachScoped ch b
  | .awaitBlock b => ownScoped tree ch (.awaitBlock b) ++ awaitScoped ch b
  | .keyBlock b => ownScoped tree ch (.keyBlock b) ++ keyScoped ch b
  | .snippetBlock b => ownScoped tree ch (.snippetBlock b) ++ snippetScoped ch b
  | .text t => ownScoped tree ch (.text t)
  | .comment t => ownScoped tree ch (.comment t)
  | .expressionTag t => ownScoped tree ch (.expressionTag t)
  | .htmlTag t => ownScoped tree ch (.htmlTag t)
  | .renderTag t => ownScoped tree ch (.renderTag t)
  | .constTag t => ownScoped tree ch (.constTag t)
  | .debugTag t => ownScoped tree ch (.debugTag t)
  | .declarationTag t => ownScoped tree ch (.declarationTag t)

/-- The fragments of the nodes of a fragment, whose scope is the head of `ch`; `hid` is the scope
    chain of the elements for named slots among them. (sec-fragments, sec-let-directive-scoping) -/
def nodesScoped (hid ch : List ScopeId) : List Node → List Frag
  | [] => []
  | n :: ns => nodeScoped hid ch n ++ nodesScoped hid ch ns

/-- The content of an element: the elements for named slots in a component element without a `slot`
    attribute do not see the bindings of its `let:` directives. (scope.fragment,
    sec-let-directive-scoping) -/
def elementScoped (ch : List ScopeId) : Element → List Frag
  | ⟨form, name, _, attrs, children, _, sp⟩ =>
    nodesScoped (scopeAt sp.start 2 ::
      if Slotless (.element form name (attrNames attrs)) then ch else scopeAt sp.start 1 :: ch) (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) children

/-- The content of an if block. (sec-if-block) -/
def ifScoped (ch : List ScopeId) : IfBlock → List Frag
  | ⟨branches, alternate, sp⟩ =>
    branchesScoped ch sp.start 2 branches ++ optNodesScoped (scopeAt sp.start 1 :: ch) alternate

/-- The branches of an if block, each in its own scope. (sec-if-block) -/
def branchesScoped (ch : List ScopeId) (n j : Nat) : List IfBranch → List Frag
  | [] => []
  | b :: bs => branchScoped (scopeAt n j :: ch) b ++ branchesScoped ch n (j + 1) bs

/-- One branch of an if block. (sec-if-block) -/
def branchScoped (ch : List ScopeId) : IfBranch → List Frag
  | ⟨_, body, _⟩ => nodesScoped ch ch body

/-- An optional fragment. (sec-fragments) -/
def optNodesScoped (ch : List ScopeId) : Option (List Node) → List Frag
  | none => []
  | some ns => nodesScoped ch ch ns

/-- The content of an each block. (scope.each) -/
def eachScoped (ch : List ScopeId) : EachBlock → List Frag
  | ⟨_, _, _, _, body, fallback, sp⟩ =>
    nodesScoped (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) body ++
      optNodesScoped (scopeAt sp.start 3 :: ch) fallback

/-- A then or catch clause. (scope.await) -/
def clauseScoped (ch : List ScopeId) : Option AwaitClause → List Frag
  | none => []
  | some ⟨_, body, _, _⟩ => nodesScoped ch ch body

/-- The content of an await block. (scope.await) -/
def awaitScoped (ch : List ScopeId) : AwaitBlock → List Frag
  | ⟨_, pending, th, ca, sp⟩ =>
    optNodesScoped (scopeAt sp.start 1 :: ch) pending ++
      clauseScoped (scopeAt sp.start 3 :: scopeAt sp.start 2 :: ch) th ++
      clauseScoped (scopeAt sp.start 5 :: scopeAt sp.start 4 :: ch) ca

/-- The content of a key block. (sec-key-block) -/
def keyScoped (ch : List ScopeId) : KeyBlock → List Frag
  | ⟨_, body, sp⟩ => nodesScoped (scopeAt sp.start 1 :: ch) (scopeAt sp.start 1 :: ch) body

/-- The content of a snippet block. (scope.snippet) -/
def snippetScoped (ch : List ScopeId) : SnippetBlock → List Frag
  | ⟨_, _, _, body, sp⟩ => nodesScoped (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) body

end

/-- **A component as a program** (sec-component-structure, sec-scope-tree): `componentProg` with the
    fragments of the template in the scopes of sec-let-directive-scoping. -/
def assignProg (opt : Option Bool) (c : Component) : Prog :=
  { componentProg tree opt c with
    frags := moduleFrags tree c ++ instanceFrags tree c ++
      nodesScoped tree [templateScope, instanceScope, moduleScope]
        [templateScope, instanceScope, moduleScope] c.fragment }

/-! ## The program has every fragment of the component -/

theorem nodesScoped_sub {hid ch : List ScopeId} : ∀ {ns : List Node} {n : Node}, n ∈ ns →
    nodeScoped tree hid ch n ⊆ nodesScoped tree hid ch ns
  | m :: ns, n, h => by
    intro f hf
    simp only [nodesScoped, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hf
    · exact .inr (nodesScoped_sub h hf)

theorem branchesScoped_sub {ch : List ScopeId} {n : Nat} : ∀ {bs : List IfBranch} {b : IfBranch}
    {j : Nat}, b ∈ bs → ∃ ch', nodesScoped tree ch' ch' b.body ⊆ branchesScoped tree ch n j bs
  | b' :: bs, b, j, h => by
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨t, body, sp⟩ := b
      exact ⟨scopeAt n j :: ch, fun f hf => by
        simp only [branchesScoped, branchScoped]; exact List.mem_append_left _ hf⟩
    · obtain ⟨ch', h'⟩ := branchesScoped_sub (j := j + 1) h
      exact ⟨ch', fun f hf => by
        simp only [branchesScoped]; exact List.mem_append_right _ (h' hf)⟩

theorem own_sub_node {hid ch : List ScopeId} {n : Node} :
    ∃ ch', ownScoped tree ch' n ⊆ nodeScoped tree hid ch n := by
  cases n with
  | element e =>
    simp only [nodeScoped]
    split
    · exact ⟨hid, fun _ h => List.mem_append_left _ h⟩
    · exact ⟨ch, fun _ h => List.mem_append_left _ h⟩
  | _ =>
    refine ⟨ch, ?_⟩
    simp only [nodeScoped]
    first | exact fun _ h => h | exact fun _ h => List.mem_append_left _ h

/-- **Every JavaScript fragment of every node of the template is a fragment of the program**, in the
    scope chain of the fragment that contains the node (sec-fragments, sec-template-expressions). -/
theorem nodesScoped_mem {ns : List Node} {n : Node} (h : NodeIn ns n) :
    ∀ hid ch, ∃ ch', ownScoped tree ch' n ⊆ nodesScoped tree hid ch ns := by
  induction h with
  | @here ns n h =>
    intro hid ch
    obtain ⟨ch', h'⟩ := own_sub_node tree (hid := hid) (ch := ch) (n := n)
    exact ⟨ch', fun f hf => nodesScoped_sub tree h (h' hf)⟩
  | @element ns n e hm _ ih =>
    intro hid ch
    obtain ⟨form, name, nsp, attrs, children, ed, sp⟩ := e
    have key : ∀ ch, ∃ ch', ownScoped tree ch' n ⊆
        elementScoped tree ch ⟨form, name, nsp, attrs, children, ed, sp⟩ := fun ch => by
      simp only [elementScoped]; exact ih _ _
    obtain ⟨ch1, h1⟩ := key hid
    obtain ⟨ch2, h2⟩ := key ch
    by_cases hs : namedSlot (attrNames attrs) = true
    · exact ⟨ch1, fun f hf => nodesScoped_sub tree hm (by
        simp only [nodeScoped, hs, ite_true]; exact List.mem_append_right _ (h1 hf))⟩
    · exact ⟨ch2, fun f hf => nodesScoped_sub tree hm (by
        simp only [nodeScoped, hs, ite_false, Bool.false_eq_true]
        exact List.mem_append_right _ (h2 hf))⟩
  | @ifBranch ns n b br hm hb _ ih =>
    intro hid ch
    obtain ⟨branches, alternate, sp⟩ := b
    obtain ⟨ch1, h1⟩ := branchesScoped_sub tree (ch := ch) (n := sp.start) (j := 2) hb
    obtain ⟨ch', h⟩ := ih ch1 ch1
    exact ⟨ch', fun f hf => nodesScoped_sub tree hm (by
      simp only [nodeScoped, ifScoped]
      exact List.mem_append_right _ (List.mem_append_left _ (h1 (h hf))))⟩
  | @ifElse ns n b alt hm hb _ ih =>
    intro hid ch
    obtain ⟨branches, alternate, sp⟩ := b
    simp only at hb; subst hb
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 1 :: ch) (scopeAt sp.start 1 :: ch)
    exact ⟨ch', fun f hf => nodesScoped_sub tree hm (by
      simp only [nodeScoped, ifScoped, optNodesScoped]
      exact List.mem_append_right _ (List.mem_append_right _ (h hf)))⟩
  | @each ns n b hm _ ih =>
    intro hid ch
    obtain ⟨_, _, _, _, body, fallback, sp⟩ := b
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch)
    exact ⟨ch', fun f hf => nodesScoped_sub tree hm (by
      simp only [nodeScoped, eachScoped]
      exact List.mem_append_right _ (List.mem_append_left _ (h hf)))⟩
  | @eachElse ns n b alt hm hb _ ih =>
    intro hid ch
    obtain ⟨_, _, _, _, body, fallback, sp⟩ := b
    simp only at hb; subst hb
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 3 :: ch) (scopeAt sp.start 3 :: ch)
    exact ⟨ch', fun f hf => nodesScoped_sub tree hm (by
      simp only [nodeScoped, eachScoped, optNodesScoped]
      exact List.mem_append_right _ (List.mem_append_right _ (h hf)))⟩
  | @pending ns n b p hm hb _ ih =>
    intro hid ch
    obtain ⟨_, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 1 :: ch) (scopeAt sp.start 1 :: ch)
    exact ⟨ch', fun f hf => nodesScoped_sub tree hm (by
      simp only [nodeScoped, awaitScoped, optNodesScoped]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (h hf))))⟩
  | @then_ ns n b cl hm hb _ ih =>
    intro hid ch
    obtain ⟨_, pending, th, ca, sp⟩ := b
    obtain ⟨_, body, _, _⟩ := cl
    simp only at hb; subst hb
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 3 :: scopeAt sp.start 2 :: ch) (scopeAt sp.start 3 :: scopeAt sp.start 2 :: ch)
    exact ⟨ch', fun f hf => nodesScoped_sub tree hm (by
      simp only [nodeScoped, awaitScoped, clauseScoped]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (h hf))))⟩
  | @catch_ ns n b cl hm hb _ ih =>
    intro hid ch
    obtain ⟨_, pending, th, ca, sp⟩ := b
    obtain ⟨_, body, _, _⟩ := cl
    simp only at hb; subst hb
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 5 :: scopeAt sp.start 4 :: ch) (scopeAt sp.start 5 :: scopeAt sp.start 4 :: ch)
    exact ⟨ch', fun f hf => nodesScoped_sub tree hm (by
      simp only [nodeScoped, awaitScoped, clauseScoped]
      exact List.mem_append_right _ (List.mem_append_right _ (h hf)))⟩
  | @key ns n b hm _ ih =>
    intro hid ch
    obtain ⟨_, body, sp⟩ := b
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 1 :: ch) (scopeAt sp.start 1 :: ch)
    exact ⟨ch', fun f hf => nodesScoped_sub tree hm (by
      simp only [nodeScoped, keyScoped]; exact List.mem_append_right _ (h hf))⟩
  | @snippet ns n b hm _ ih =>
    intro hid ch
    obtain ⟨_, _, _, body, sp⟩ := b
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch)
    exact ⟨ch', fun f hf => nodesScoped_sub tree hm (by
      simp only [nodeScoped, snippetScoped]; exact List.mem_append_right _ (h hf))⟩

variable {tree} {opt : Option Bool} {c : Component}

/-- **Every fragment of the template is checked** (sec-template-expressions): for a node anywhere in
    the template, the program of the component has the fragments of the node. -/
theorem node_frags {n : Node} (h : NodeIn c.fragment n) :
    ∃ ch, ownScoped tree ch n ⊆ (assignProg tree opt c).frags := by
  obtain ⟨ch, h⟩ := nodesScoped_mem tree h [templateScope, instanceScope, moduleScope]
    [templateScope, instanceScope, moduleScope]
  exact ⟨ch, fun f hf => List.mem_append_right _ (h hf)⟩

/-- **Every statement of the scripts is checked** (sec-script-content): a statement of the module
    script is a fragment of the program whose place is the module script, and one of the instance
    script is a fragment whose place is the instance script. -/
theorem script_frag {s : Script} {e : Es} (he : e ∈ tree s.content) :
    (moduleScript c = some s → ⟨e, .stmt, .moduleScript, ctxOf moduleTop [moduleScope]⟩ ∈
      (assignProg tree opt c).frags) ∧
    (instanceScript c = some s → ⟨e, .stmt, .instanceScript, ctxOf instanceTop (stmtChain e)⟩ ∈
      (assignProg tree opt c).frags) := by
  constructor <;> intro h
  · refine List.mem_append_left _ (List.mem_append_left _ ?_)
    simp only [moduleFrags, h]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [instanceFrags, h]
    exact List.mem_map.mpr ⟨e, he, rfl⟩

/-- **Every `bind:` directive is checked** (sec-assignments): the expression of every
    `bind:` directive of every element of the template is a fragment of the program with the role of
    a binding. -/
theorem bind_frag {e : Element} {d : Directive} {x : Es} (h : NodeIn c.fragment (.element e))
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind) (hx : BindExpr tree d x) :
    ∃ f ∈ (assignProg tree opt c).frags, f.role = .bind ∧ f.place = .template ∧ f.root = x := by
  obtain ⟨ch, h⟩ := node_frags (tree := tree) (opt := opt) h
  refine ⟨⟨x, .bind, .template, ctxOf templateTop (tagChain ch e)⟩, h ?_, rfl, rfl, rfl⟩
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hd, ?_⟩)
  simp only [itemFrags, hk, bindFrags]
  rcases hx with ⟨hv, rfl⟩ | ⟨v, j, hv, hj, hx⟩
  · simp [hv]
  · simp only [hv, hj]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩

end Lower

end SvelteStatic.Pkg03Scoping03
