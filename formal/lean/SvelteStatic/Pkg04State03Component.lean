/-
  Annex D.5 (SvelteStatic), package 04-state-03: a component as a source (`componentSource`): the
  statements of its scripts, and the fragments of every node of its template with the scope chain of
  the node (those of Pkg05DerivedEffects01Component.lean), and the names of component elements and
  directives, which are references too (sec-identifier-resolution).

  `NodeAt` says where a node occurs in a template, and whether it is inside an if, each, await or key
  block, from the structure of the template only; `mem_visits` proves that the traversal of the
  executable gives exactly these occurrences.
-/
import SvelteStatic.Pkg04State03
import SvelteStatic.Checks

namespace SvelteStatic.Pkg04State03

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01

/-! ## The nodes of a template -/

/-- A fragment of nodes in its place: whether it is inside an if, each, await or key block, its
    scope chain, and its nodes. -/
abbrev Place3 := Bool × List ScopeId × List Node

/-- The fragments that a node contains (sec-fragments), in the place `(blocked, ch)` of the node: the
    content of an element or of a snippet block is in a block when the node is; the fragments of an
    if, each, await or key block are (state.warn.non-reactive-update-bind-this). The scope chains
    are those of `nodeFrags` (sec-scope-tree). -/
def inner (blocked : Bool) (ch : List ScopeId) : Node → List Place3
  | .element e => [(blocked, scopeAt e.span.start 2 :: scopeAt e.span.start 1 :: ch, e.children)]
  | .ifBlock b =>
    b.branches.mapIdx (fun i br => (true, scopeAt b.span.start (2 + i) :: ch, br.body)) ++
      b.alternate.toList.map (fun ns => (true, scopeAt b.span.start 1 :: ch, ns))
  | .eachBlock b =>
    (true, scopeAt b.span.start 2 :: scopeAt b.span.start 1 :: ch, b.body) ::
      b.fallback.toList.map (fun ns => (true, scopeAt b.span.start 3 :: ch, ns))
  | .awaitBlock b =>
    b.pending.toList.map (fun ns => (true, scopeAt b.span.start 1 :: ch, ns)) ++
      b.thenClause.toList.map (fun cl =>
        (true, scopeAt b.span.start 3 :: scopeAt b.span.start 2 :: ch, cl.body)) ++
      b.catchClause.toList.map (fun cl =>
        (true, scopeAt b.span.start 5 :: scopeAt b.span.start 4 :: ch, cl.body))
  | .keyBlock b => [(true, scopeAt b.span.start 1 :: ch, b.body)]
  | .snippetBlock b => [(blocked, scopeAt b.span.start 2 :: scopeAt b.span.start 1 :: ch, b.body)]
  | _ => []

/-- `NodeAt p blocked ch n`: the node `n` occurs in the fragment `p` or in a fragment nested in it at
    any depth; `ch` is the scope chain of the fragment that contains it, and `blocked` is whether it
    is inside an if, each, await or key block (or `p` is). (sec-fragments,
    state.warn.non-reactive-update-bind-this) -/
inductive NodeAt : Place3 → Bool → List ScopeId → Node → Prop
  | here {b : Bool} {ch : List ScopeId} {ns : List Node} {n : Node} : n ∈ ns →
      NodeAt (b, ch, ns) b ch n
  | inside {b b' : Bool} {ch ch' : List ScopeId} {ns : List Node} {m n : Node} {q : Place3} :
      m ∈ ns → q ∈ inner b ch m → NodeAt q b' ch' n → NodeAt (b, ch, ns) b' ch' n

/-- A node in its place. -/
abbrev Visit := Bool × List ScopeId × Node

mutual

/-- The nodes of a node and of its content, in source order, each in its place. (sec-fragments) -/
def visitN (bl : Bool) (ch : List ScopeId) : Node → List Visit
  | .element e => (bl, ch, .element e) :: visitElement bl ch e
  | .ifBlock b => (bl, ch, .ifBlock b) :: visitIf ch b
  | .eachBlock b => (bl, ch, .eachBlock b) :: visitEach ch b
  | .awaitBlock b => (bl, ch, .awaitBlock b) :: visitAwait ch b
  | .keyBlock b => (bl, ch, .keyBlock b) :: visitKey ch b
  | .snippetBlock b => (bl, ch, .snippetBlock b) :: visitSnippet bl ch b
  | .text t => [(bl, ch, .text t)]
  | .comment t => [(bl, ch, .comment t)]
  | .expressionTag t => [(bl, ch, .expressionTag t)]
  | .htmlTag t => [(bl, ch, .htmlTag t)]
  | .renderTag t => [(bl, ch, .renderTag t)]
  | .constTag t => [(bl, ch, .constTag t)]
  | .debugTag t => [(bl, ch, .debugTag t)]
  | .declarationTag t => [(bl, ch, .declarationTag t)]

/-- The nodes of a fragment. (sec-fragments) -/
def visits (bl : Bool) (ch : List ScopeId) : List Node → List Visit
  | [] => []
  | n :: ns => visitN bl ch n ++ visits bl ch ns

/-- The content of an element. (sec-elements-syntax) -/
def visitElement (bl : Bool) (ch : List ScopeId) : Element → List Visit
  | ⟨_, _, _, _, children, _, sp⟩ => visits bl (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) children

/-- The content of an if block. (sec-if-block) -/
def visitIf (ch : List ScopeId) : IfBlock → List Visit
  | ⟨branches, alternate, sp⟩ =>
    visitBranches ch sp.start 2 branches ++ visitOpt (scopeAt sp.start 1 :: ch) alternate

/-- The branches of an if block. (sec-if-block) -/
def visitBranches (ch : List ScopeId) (n j : Nat) : List IfBranch → List Visit
  | [] => []
  | b :: bs => visitBranch (scopeAt n j :: ch) b ++ visitBranches ch n (j + 1) bs

/-- One branch of an if block. (sec-if-block) -/
def visitBranch (ch : List ScopeId) : IfBranch → List Visit
  | ⟨_, body, _⟩ => visits true ch body

/-- An optional fragment of a block. (sec-fragments) -/
def visitOpt (ch : List ScopeId) : Option (List Node) → List Visit
  | none => []
  | some ns => visits true ch ns

/-- The content of an each block. (sec-each-block) -/
def visitEach (ch : List ScopeId) : EachBlock → List Visit
  | ⟨_, _, _, _, body, fallback, sp⟩ =>
    visits true (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) body ++
      visitOpt (scopeAt sp.start 3 :: ch) fallback

/-- A then or catch clause. (sec-await-block) -/
def visitClause (ch : List ScopeId) : Option AwaitClause → List Visit
  | none => []
  | some ⟨_, body, _, _⟩ => visits true ch body

/-- The content of an await block. (sec-await-block) -/
def visitAwait (ch : List ScopeId) : AwaitBlock → List Visit
  | ⟨_, pending, th, ca, sp⟩ =>
    visitOpt (scopeAt sp.start 1 :: ch) pending ++
      visitClause (scopeAt sp.start 3 :: scopeAt sp.start 2 :: ch) th ++
      visitClause (scopeAt sp.start 5 :: scopeAt sp.start 4 :: ch) ca

/-- The content of a key block. (sec-key-block) -/
def visitKey (ch : List ScopeId) : KeyBlock → List Visit
  | ⟨_, body, sp⟩ => visits true (scopeAt sp.start 1 :: ch) body

/-- The content of a snippet block. (sec-snippet-block) -/
def visitSnippet (bl : Bool) (ch : List ScopeId) : SnippetBlock → List Visit
  | ⟨_, _, _, body, sp⟩ => visits bl (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) body

end

/-- The nodes of the fragments `ps`. -/
def visitPlaces (ps : List Place3) : List Visit := ps.flatMap (fun p => visits p.1 p.2.1 p.2.2)

theorem visitOpt_eq (ch : List ScopeId) (o : Option (List Node)) :
    visitOpt ch o = visitPlaces (o.toList.map (fun ns => (true, ch, ns))) := by
  cases o <;> simp [visitOpt, visitPlaces]

theorem visitClause_eq (ch : List ScopeId) (o : Option AwaitClause) :
    visitClause ch o = visitPlaces (o.toList.map (fun cl => (true, ch, cl.body))) := by
  cases o with
  | none => simp [visitClause, visitPlaces]
  | some cl => obtain ⟨_, _, _, _⟩ := cl; simp [visitClause, visitPlaces]

theorem visitPlaces_append (a b : List Place3) :
    visitPlaces (a ++ b) = visitPlaces a ++ visitPlaces b := by simp [visitPlaces]

theorem visitBranches_eq (ch : List ScopeId) (n : Nat) : ∀ (bs : List IfBranch) (j : Nat),
    visitBranches ch n j bs =
      visitPlaces (bs.mapIdx (fun i br => (true, scopeAt n (j + i) :: ch, br.body)))
  | [], _ => by simp [visitBranches, visitPlaces]
  | ⟨t, body, sp⟩ :: bs, j => by
    rw [visitBranches, visitBranches_eq ch n bs (j + 1)]
    simp only [visitBranch, List.mapIdx_cons, visitPlaces, List.flatMap_cons, Nat.add_zero,
      Nat.add_assoc, Nat.add_comm 1]

/-- The traversal of a node is the node followed by the traversal of the fragments that it
    contains. (sec-fragments) -/
theorem visitN_eq (bl : Bool) (ch : List ScopeId) (n : Node) :
    visitN bl ch n = (bl, ch, n) :: visitPlaces (inner bl ch n) := by
  cases n with
  | element e => obtain ⟨_, _, _, _, _, _, _⟩ := e; simp [visitN, visitElement, inner, visitPlaces]
  | ifBlock b =>
    obtain ⟨_, _, _⟩ := b
    simp only [visitN, visitIf, inner, visitPlaces_append, visitOpt_eq, visitBranches_eq]
  | eachBlock b =>
    obtain ⟨_, _, _, _, _, _, _⟩ := b
    simp only [visitN, visitEach, inner, visitOpt_eq]
    simp [visitPlaces]
  | awaitBlock b =>
    obtain ⟨_, _, _, _, _⟩ := b
    simp only [visitN, visitAwait, inner, visitPlaces_append, visitOpt_eq, visitClause_eq]
  | keyBlock b => obtain ⟨_, _, _⟩ := b; simp [visitN, visitKey, inner, visitPlaces]
  | snippetBlock b =>
    obtain ⟨_, _, _, _, _⟩ := b; simp [visitN, visitSnippet, inner, visitPlaces]
  | _ => simp [visitN, inner, visitPlaces]

theorem mem_visits_of {bl : Bool} {ch : List ScopeId} {n : Node} {v : Visit} : ∀ {ns : List Node},
    n ∈ ns → v ∈ visitN bl ch n → v ∈ visits bl ch ns
  | m :: ns, h, hv => by
    simp only [visits, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hv
    · exact .inr (mem_visits_of h hv)

/-- Every occurrence of a node is visited. -/
theorem visits_complete {p : Place3} {bl : Bool} {ch : List ScopeId} {n : Node}
    (h : NodeAt p bl ch n) : (bl, ch, n) ∈ visits p.1 p.2.1 p.2.2 := by
  induction h with
  | here h => exact mem_visits_of h (by rw [visitN_eq]; exact List.mem_cons_self)
  | inside hm hq _ ih =>
    refine mem_visits_of hm ?_
    rw [visitN_eq]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hq, ih⟩)

mutual

/-- Every visit of a node is the node itself or an occurrence in a fragment that it contains. -/
theorem visitN_sound (n : Node) : ∀ (bl : Bool) (ch : List ScopeId) (v : Visit),
    v ∈ visitN bl ch n → v = (bl, ch, n) ∨ ∃ q ∈ inner bl ch n, NodeAt q v.1 v.2.1 v.2.2 := by
  intro bl ch v h
  match n, h with
  | .element ⟨_, _, _, _, cs, _, sp⟩, h =>
    simp only [visitN, visitElement, List.mem_cons] at h
    exact h.imp id (fun h => ⟨_, by simp [inner], visits_sound cs _ _ v h⟩)
  | .ifBlock ⟨bs, alt, sp⟩, h =>
    simp only [visitN, visitIf, List.mem_cons, List.mem_append] at h
    refine h.imp id (fun h => ?_)
    rcases h with h | h
    · obtain ⟨i, br, hi, h⟩ := branches_sound bs ch sp.start 2 v h
      exact ⟨_, List.mem_append_left _ (List.mem_mapIdx.mpr
        ⟨i, (List.getElem?_eq_some_iff.mp hi).1, rfl⟩), by
          rw [(List.getElem?_eq_some_iff.mp hi).2]; exact h⟩
    · match alt, h with
      | some ns, h => exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨ns, by simp, rfl⟩),
          visits_sound ns _ _ v (by simpa [visitOpt] using h)⟩
  | .eachBlock ⟨_, _, _, _, body, fb, sp⟩, h =>
    simp only [visitN, visitEach, List.mem_cons, List.mem_append] at h
    refine h.imp id (fun h => ?_)
    rcases h with h | h
    · exact ⟨_, List.mem_cons_self, visits_sound body _ _ v h⟩
    · match fb, h with
      | some ns, h => exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ns, by simp, rfl⟩),
          visits_sound ns _ _ v (by simpa [visitOpt] using h)⟩
  | .awaitBlock ⟨_, pe, th, ca, sp⟩, h =>
    simp only [visitN, visitAwait, List.mem_cons, List.mem_append] at h
    refine h.imp id (fun h => ?_)
    rcases h with (h | h) | h
    · match pe, h with
      | some ns, h =>
        exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨ns, by simp, rfl⟩)),
          visits_sound ns _ _ v (by simpa [visitOpt] using h)⟩
    · match th, h with
      | some ⟨a, ns, c, d⟩, h =>
        exact ⟨_, List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨⟨a, ns, c, d⟩, by simp, rfl⟩)),
          visits_sound ns _ _ v (by simpa [visitClause] using h)⟩
    · match ca, h with
      | some ⟨a, ns, c, d⟩, h =>
        exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨⟨a, ns, c, d⟩, by simp, rfl⟩),
          visits_sound ns _ _ v (by simpa [visitClause] using h)⟩
  | .keyBlock ⟨_, body, sp⟩, h =>
    simp only [visitN, visitKey, List.mem_cons] at h
    exact h.imp id (fun h => ⟨_, by simp [inner], visits_sound body _ _ v h⟩)
  | .snippetBlock ⟨_, _, _, body, sp⟩, h =>
    simp only [visitN, visitSnippet, List.mem_cons] at h
    exact h.imp id (fun h => ⟨_, by simp [inner], visits_sound body _ _ v h⟩)
  | .text _, h | .comment _, h | .expressionTag _, h | .htmlTag _, h | .renderTag _, h
  | .constTag _, h | .debugTag _, h | .declarationTag _, h =>
    exact .inl (by simpa [visitN] using h)

/-- Every visit of a fragment is an occurrence. -/
theorem visits_sound (ns : List Node) : ∀ (bl : Bool) (ch : List ScopeId) (v : Visit),
    v ∈ visits bl ch ns → NodeAt (bl, ch, ns) v.1 v.2.1 v.2.2 := by
  intro bl ch v h
  match ns, h with
  | n :: ns, h =>
    simp only [visits, List.mem_append] at h
    rcases h with h | h
    · rcases visitN_sound n bl ch v h with rfl | ⟨q, hq, h⟩
      · exact .here List.mem_cons_self
      · exact .inside List.mem_cons_self hq h
    · have := visits_sound ns bl ch v h
      cases this with
      | here h => exact .here (List.mem_cons_of_mem _ h)
      | inside h1 h2 h3 => exact .inside (List.mem_cons_of_mem _ h1) h2 h3

/-- Every visit of the branches of an if block is an occurrence in one of them. -/
theorem branches_sound (bs : List IfBranch) : ∀ (ch : List ScopeId) (n j : Nat) (v : Visit),
    v ∈ visitBranches ch n j bs → ∃ i br, bs[i]? = some br ∧
      NodeAt (true, scopeAt n (j + i) :: ch, br.body) v.1 v.2.1 v.2.2 := by
  intro ch n j v h
  match bs, h with
  | ⟨t, body, sp⟩ :: bs, h =>
    simp only [visitBranches, visitBranch, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, _, rfl, visits_sound body _ _ v h⟩
    · obtain ⟨i, br, h1, h2⟩ := branches_sound bs ch n (j + 1) v h
      exact ⟨i + 1, br, by simpa using h1, by rwa [Nat.add_assoc, Nat.add_comm 1 i] at h2⟩

end

/-- **The traversal gives exactly the occurrences of the nodes of a template**, each with its scope
    chain and with whether it is inside an if, each, await or key block. -/
theorem mem_visits {bl : Bool} {ch : List ScopeId} {ns : List Node} {b : Bool} {c : List ScopeId}
    {n : Node} : (b, c, n) ∈ visits bl ch ns ↔ NodeAt (bl, ch, ns) b c n :=
  ⟨visits_sound ns bl ch _, visits_complete⟩

/-! ## The fragments of a node -/

section Lower

variable (tree : Js → List Es)

/-- Whether an item of a start tag is a `bind:this` directive (sec-bind-this). -/
def isThisItem : AttrItem → Bool
  | .directive d => decide (d.kind = .bind) && d.name == "this"
  | _ => false

/-- Whether the event attributes of an element of the form `f` are handled as such
    (sec-event-attributes-syntax): a regular element, `svelte:element`, `svelte:window`,
    `svelte:document` or `svelte:body`; not a component. -/
def hasEvents : ElementForm → Bool
  | .regular | .special .element | .special .window | .special .document | .special .body => true
  | _ => false

/-- Whether an item of a start tag of an element of the form `f` is an event attribute
    (sec-event-attributes-syntax, IsEventAttribute). -/
def isEventItem (f : ElementForm) : AttrItem → Bool
  | .attribute a => hasEvents f && SvelteStatic.Ctx.isEventAttribute a
  | _ => false

/-- The references by the names of an element and of its directives (sec-identifier-resolution, as
    `nameRefs`): the first segment of the name of a component element and of a `use:`,
    `transition:`, `in:`, `out:` or `animate:` directive, and the name of a shorthand `class:` or
    `style:` directive. -/
def nameIdents (e : Element) : List (String × Span) :=
  (if e.form == .component then [(firstSegment e.name, e.nameSpan)] else []) ++
  e.attributes.filterMap (fun
    | .directive d =>
      match d.kind with
      | .use | .transition | .in_ | .out | .animate => some (firstSegment d.name, d.nameSpan)
      | .class_ | .style => if d.value.isNone then some (d.name, d.nameSpan) else none
      | _ => none
    | _ => none)

/-- The fragments of a node itself in its place (`ownFrags`), with the names that it references. -/
def nodeT (bl : Bool) (ch : List ScopeId) : Node → List TFrag
  | .element e =>
    e.attributes.flatMap (fun it => (itemFrags tree ch it).map (fun f =>
      ⟨f, isThisItem it && !bl, isEventItem e.form it⟩)) ++
    (e.attributes.flatMap (letFrags tree (scopeAt e.span.start 1 :: ch))).map (fun f => ⟨f, false, false⟩) ++
    (nameIdents e).map (fun q =>
      ⟨⟨.ident q.1 q.2, .expr, .template, ctxOf templateTop ch⟩, false, false⟩)
  | n => (ownFrags tree ch n).map (fun f => ⟨f, false, false⟩)

/-- The initial values of the names of a const tag (sec-const-tag). -/
def tagInitsOf : Node → List (Span × Es)
  | .constTag t => (tree t.pattern).flatMap (fun p => (boundIds p).flatMap (fun q =>
      (tree t.init).map (fun e => (q.2, e))))
  | _ => []

/-- The place of the root fragment of a component (sec-scope-tree item 3). -/
def rootPlace (c : Component) : Place3 :=
  (false, [templateScope, instanceScope, moduleScope], c.fragment)

/-- **A component as a source** (sec-component-structure, sec-scope-tree), with the compile option
    `runes`. -/
def componentSource (opt : Option Bool) (c : Component) : Source :=
  let vs := visits false [templateScope, instanceScope, moduleScope] c.fragment
  { scripts := moduleFrags tree c ++ instanceFrags tree c
    template := vs.flatMap (fun v => nodeT tree v.1 v.2.1 v.2.2)
    runesOption := runesOption tree opt c
    storeChain := some [instanceScope, moduleScope]
    storeImports := c.scripts.flatMap (fun s => s.body.flatMap storeImportSpans)
    rootScope := templateScope
    tagInits := vs.flatMap (fun v => tagInitsOf tree v.2.2) }

variable {tree} {opt : Option Bool} {c : Component}

/-- **The fragments of the template are those of its nodes**, wherever they occur. -/
theorem mem_template {t : TFrag} : t ∈ (componentSource tree opt c).template ↔
    ∃ bl ch n, NodeAt (rootPlace c) bl ch n ∧ t ∈ nodeT tree bl ch n := by
  simp only [componentSource, List.mem_flatMap]
  constructor
  · rintro ⟨⟨bl, ch, n⟩, h, ht⟩; exact ⟨bl, ch, n, mem_visits.mp h, ht⟩
  · rintro ⟨bl, ch, n, h, ht⟩; exact ⟨(bl, ch, n), mem_visits.mpr h, ht⟩

/-- A fragment is marked as that of a `bind:this` directive exactly when it is one of such a
    directive of an element that is not inside an if, each, await or key block
    (state.warn.non-reactive-update-bind-this). -/
theorem bindThis_iff {bl : Bool} {ch : List ScopeId} {n : Node} {t : TFrag}
    (h : t ∈ nodeT tree bl ch n) (hb : t.bindThis = true) :
    bl = false ∧ ∃ e d, n = .element e ∧ .directive d ∈ e.attributes ∧ d.kind = .bind ∧
      d.name = "this" ∧ t.frag ∈ bindFrags tree ch d := by
  cases n with
  | element e =>
    simp only [nodeT, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with (⟨it, h1, f, h2, rfl⟩ | ⟨f, _, rfl⟩) | ⟨q, _, rfl⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      cases it with
      | directive d =>
        simp only [isThisItem, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
        refine ⟨hb.2, e, d, rfl, h1, hb.1.1, hb.1.2, ?_⟩
        simpa [itemFrags, hb.1.1] using h2
      | _ => simp [isThisItem] at hb
    · cases hb
    · cases hb
  | _ =>
    simp only [nodeT, List.mem_map] at h
    obtain ⟨f, _, rfl⟩ := h
    cases hb

/-- Every fragment of a `bind:` directive is a fragment of the template with the role of a binding,
    marked by whether it is `bind:this` outside every block. -/
theorem bind_mem {bl : Bool} {ch : List ScopeId} {e : Element} {d : Directive} {f : Frag}
    (h : NodeAt (rootPlace c) bl ch (.element e)) (hd : .directive d ∈ e.attributes)
    (hk : d.kind = .bind) (hf : f ∈ bindFrags tree ch d) :
    ⟨f, d.name == "this" && !bl, false⟩ ∈ (componentSource tree opt c).template := by
  refine mem_template.mpr ⟨bl, ch, _, h, ?_⟩
  simp only [nodeT, List.mem_append, List.mem_flatMap, List.mem_map]
  refine .inl (.inl ⟨_, hd, f, by simpa [itemFrags, hk] using hf, ?_⟩)
  simp [isThisItem, isEventItem, hk]

/-- The value of an event attribute is a fragment of the template that is marked as such
    (sec-event-attributes-syntax). -/
theorem event_mem {bl : Bool} {ch : List ScopeId} {e : Element} {a : Attribute} {f : Frag}
    (h : NodeAt (rootPlace c) bl ch (.element e)) (ha : .attribute a ∈ e.attributes)
    (hf : hasEvents e.form = true) (hk : SvelteStatic.Ctx.isEventAttribute a = true)
    (hv : f ∈ valueFrags tree ch a.value) :
    ⟨f, false, true⟩ ∈ (componentSource tree opt c).template := by
  refine mem_template.mpr ⟨bl, ch, _, h, ?_⟩
  simp only [nodeT, List.mem_append, List.mem_flatMap, List.mem_map]
  refine .inl (.inl ⟨_, ha, f, hv, ?_⟩)
  simp [isThisItem, isEventItem, hk, hf]

end Lower

end SvelteStatic.Pkg04State03
