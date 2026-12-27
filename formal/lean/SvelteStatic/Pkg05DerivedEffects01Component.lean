/-
  Annex D.5 (SvelteStatic), package 05-derived-effects-01: a component as a program
  (`componentProg`): the statements of its scripts and every JavaScript fragment of its template,
  each in the scope chain in which it occurs (sec-scope-tree), so that `check` and its theorems are
  about components as well as about Svelte modules.

  The syntax trees of the JavaScript fragments are a parameter (`tree`), as everywhere in the
  library: ECMAScript parsing is not formalized. The theorems of this file say which fragments the
  program has: the statements of both scripts (`script_frag`), the expression of every `bind:`
  directive (`bind_frag`), and every fragment of every node of the template (`node_frags`),
  wherever the node occurs (`NodeIn`, defined on the structure of the template only).
-/
import SvelteStatic.Pkg05DerivedEffects01Vars
import SvelteStatic.Pkg05DerivedEffects01Ts
import SvelteStatic.Analysis

namespace SvelteStatic.Pkg05DerivedEffects01

open SvelteCore SvelteStatic.Es

/-- The scope number `j` of the node that starts at `n` (sec-scope-tree: the scope of a fragment, of
    an each, await or snippet block). -/
def scopeAt (n j : Nat) : ScopeId := ⟨⟨n, j⟩, .outer⟩

/-- The module scope (sec-scope-tree item 1). -/
def moduleScope : ScopeId := outerScope
/-- The instance scope (sec-scope-tree item 2). Its span starts after it stops, so that it is
    different from the scope of every node. -/
def instanceScope : ScopeId := scopeAt 1 0
/-- The template scope, of the root fragment (sec-scope-tree item 3). -/
def templateScope : ScopeId := scopeAt 2 0

/-- The marker of the top level of the module script, which counts as one function
    (derived.referenced-locally). -/
def moduleTop : FnInfo := ⟨⟨3, 0⟩, false, false⟩
/-- The marker of the top level of the instance script. (derived.referenced-locally) -/
def instanceTop : FnInfo := ⟨⟨4, 0⟩, false, false⟩
/-- The marker of the template outside every function. (derived.referenced-locally) -/
def templateTop : FnInfo := ⟨⟨5, 0⟩, false, false⟩

/-- The context of a fragment in the scope chain `ch` at the top level `top`. -/
def ctxOf (top : FnInfo) (ch : List ScopeId) : Es.Ctx := ⟨ch, [], [top], [], false, false, false⟩

section Lower

variable (tree : Js → List Es)

/-- The fragments of a JavaScript fragment of the template (sec-template-expressions). -/
def jsFrags (r : Role) (ch : List ScopeId) (j : Js) : List Frag :=
  (tree j).map (fun e => ⟨e, r, .template, ctxOf templateTop ch⟩)

/-- The fragments of a `bind:` directive (sec-bind-directive-syntax): the expression of its value,
    or, without a value, the identifier of its name. -/
def bindFrags (ch : List ScopeId) (d : Directive) : List Frag :=
  match d.value with
  | none => [⟨.ident d.name d.nameSpan, .bind, .template, ctxOf templateTop ch⟩]
  | some v => match v.singleExpression? with
    | some j => jsFrags tree .bind ch j
    | none => []

/-- The fragments of an attribute value (sec-attributes-syntax). -/
def valueFrags (ch : List ScopeId) (v : AttrValue) : List Frag :=
  v.chunkList.flatMap (fun
    | .expression e _ => jsFrags tree .expr ch e
    | .text .. => [])

/-- The fragments of an item of a start tag (sec-attributes-syntax). The value of a `let:`
    directive (Annex B) is a pattern and is in `letFrags`. -/
def itemFrags (ch : List ScopeId) : AttrItem → List Frag
  | .attribute a => valueFrags tree ch a.value
  | .spread e _ | .attach e _ => jsFrags tree .expr ch e
  | .directive d =>
    match d.kind with
    | .bind => bindFrags tree ch d
    | .let_ => []
    | _ => match d.value with
      | some v => valueFrags tree ch v
      | none => []

/-- The bindings of the `let:` directives of an element (Annex B, sec-snippets-children-let). -/
def letFrags (ch : List ScopeId) : AttrItem → List Frag
  | .directive d =>
    match d.kind, d.value with
    | .let_, none => [⟨.ident d.name d.nameSpan, .pattern .const_, .template, ctxOf templateTop ch⟩]
    | .let_, some v => match v.singleExpression? with
      | some j => jsFrags tree (.pattern .const_) ch j
      | none => []
    | _, _ => []
  | _ => []

/-- The fragments of an optional pattern. (sec-template-declarations) -/
def optFrags (r : Role) (ch : List ScopeId) (j : Option Js) : List Frag :=
  match j with
  | some j => jsFrags tree r ch j
  | none => []

/-- The fragment that declares a name of the template (sec-template-declarations). -/
def nameFrag (f : DeclForm) (ch : List ScopeId) (i : Ident) : Frag :=
  ⟨.ident i.name i.span, .pattern f, .template, ctxOf templateTop ch⟩

/-- The JavaScript fragments of a node itself, not of the nodes of its content, in the scope chain
    `ch` of the fragment that contains the node (sec-scope-tree items 4 and 5): an each block
    declares its context and index, an await clause its value or error, and a snippet its
    parameters in a scope of its own; a const tag, a declaration tag and a snippet block declare
    their names in the scope of the fragment. -/
def ownFrags (ch : List ScopeId) : Node → List Frag
  | .text _ | .comment _ => []
  | .expressionTag t => jsFrags tree .expr ch t.expr
  | .htmlTag t => jsFrags tree .expr ch t.expr
  | .renderTag t => jsFrags tree .expr ch t.expr
  | .debugTag t => optFrags tree .expr ch t.expr
  | .constTag t => jsFrags tree (.pattern .const_) ch t.pattern ++ jsFrags tree .constInit ch t.init
  | .declarationTag t => jsFrags tree .declTag ch t.declaration
  | .element e => e.attributes.flatMap (itemFrags tree ch) ++
      e.attributes.flatMap (letFrags tree (scopeAt e.span.start 1 :: ch))
  | .ifBlock b => b.branches.flatMap (fun br => jsFrags tree .expr ch br.test)
  | .eachBlock b =>
    let s := scopeAt b.span.start 1 :: ch
    jsFrags tree .expr ch b.expression ++ optFrags tree (.pattern .let_) s b.context ++
      (b.index.toList.map (nameFrag .const_ s)) ++ optFrags tree .expr s b.key
  | .awaitBlock b =>
    jsFrags tree .expr ch b.expression ++
      optFrags tree (.pattern .const_) (scopeAt b.span.start 2 :: ch)
        (b.thenClause.bind (·.pattern)) ++
      optFrags tree (.pattern .const_) (scopeAt b.span.start 4 :: ch)
        (b.catchClause.bind (·.pattern))
  | .keyBlock b => jsFrags tree .expr ch b.expression
  | .snippetBlock b => nameFrag .function_ ch b.name ::
      jsFrags tree (.pattern .parameter) (scopeAt b.span.start 1 :: ch) b.parameters

mutual

/-- The fragments of a node and of its content (sec-fragments, sec-scope-tree). -/
def nodeFrags (ch : List ScopeId) : Node → List Frag
  | .element e => ownFrags tree ch (.element e) ++ elementFrags ch e
  | .ifBlock b => ownFrags tree ch (.ifBlock b) ++ ifFrags ch b
  | .eachBlock b => ownFrags tree ch (.eachBlock b) ++ eachFrags ch b
  | .awaitBlock b => ownFrags tree ch (.awaitBlock b) ++ awaitFrags ch b
  | .keyBlock b => ownFrags tree ch (.keyBlock b) ++ keyFrags ch b
  | .snippetBlock b => ownFrags tree ch (.snippetBlock b) ++ snippetFrags ch b
  | .text t => ownFrags tree ch (.text t)
  | .comment t => ownFrags tree ch (.comment t)
  | .expressionTag t => ownFrags tree ch (.expressionTag t)
  | .htmlTag t => ownFrags tree ch (.htmlTag t)
  | .renderTag t => ownFrags tree ch (.renderTag t)
  | .constTag t => ownFrags tree ch (.constTag t)
  | .debugTag t => ownFrags tree ch (.debugTag t)
  | .declarationTag t => ownFrags tree ch (.declarationTag t)

/-- The fragments of the nodes of a fragment, whose scope is the head of `ch`. (sec-fragments) -/
def nodesFrags (ch : List ScopeId) : List Node → List Frag
  | [] => []
  | n :: ns => nodeFrags ch n ++ nodesFrags ch ns

/-- The content of an element. (scope.fragment) -/
def elementFrags (ch : List ScopeId) : Element → List Frag
  | ⟨_, _, _, _, children, _, sp⟩ =>
    nodesFrags (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) children

/-- The content of an if block. (sec-if-block) -/
def ifFrags (ch : List ScopeId) : IfBlock → List Frag
  | ⟨branches, alternate, sp⟩ =>
    branchesFrags ch sp.start 2 branches ++ optNodesFrags (scopeAt sp.start 1 :: ch) alternate

/-- The branches of an if block, each in its own scope. (sec-if-block) -/
def branchesFrags (ch : List ScopeId) (n j : Nat) : List IfBranch → List Frag
  | [] => []
  | b :: bs => branchFrags (scopeAt n j :: ch) b ++ branchesFrags ch n (j + 1) bs

/-- One branch of an if block. (sec-if-block) -/
def branchFrags (ch : List ScopeId) : IfBranch → List Frag
  | ⟨_, body, _⟩ => nodesFrags ch body

/-- An optional fragment. (sec-fragments) -/
def optNodesFrags (ch : List ScopeId) : Option (List Node) → List Frag
  | none => []
  | some ns => nodesFrags ch ns

/-- The content of an each block. (scope.each) -/
def eachFrags (ch : List ScopeId) : EachBlock → List Frag
  | ⟨_, _, _, _, body, fallback, sp⟩ =>
    nodesFrags (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) body ++
      optNodesFrags (scopeAt sp.start 3 :: ch) fallback

/-- A then or catch clause. (scope.await) -/
def clauseFrags (ch : List ScopeId) : Option AwaitClause → List Frag
  | none => []
  | some ⟨_, body, _, _⟩ => nodesFrags ch body

/-- The content of an await block. (scope.await) -/
def awaitFrags (ch : List ScopeId) : AwaitBlock → List Frag
  | ⟨_, pending, th, ca, sp⟩ =>
    optNodesFrags (scopeAt sp.start 1 :: ch) pending ++
      clauseFrags (scopeAt sp.start 3 :: scopeAt sp.start 2 :: ch) th ++
      clauseFrags (scopeAt sp.start 5 :: scopeAt sp.start 4 :: ch) ca

/-- The content of a key block. (sec-key-block) -/
def keyFrags (ch : List ScopeId) : KeyBlock → List Frag
  | ⟨_, body, sp⟩ => nodesFrags (scopeAt sp.start 1 :: ch) body

/-- The content of a snippet block. (scope.snippet) -/
def snippetFrags (ch : List ScopeId) : SnippetBlock → List Frag
  | ⟨_, _, _, body, sp⟩ => nodesFrags (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch) body

end

/-- The scope chain of a statement of the instance script: its scope and the module scope; an
    import declaration declares in the module scope (sec-scope-tree items 1 and 2,
    scope.import-hoisting). -/
def stmtChain : Es → List ScopeId
  | .importDecl .. => [moduleScope]
  | _ => [instanceScope, moduleScope]

/-- The statements of the module script as fragments (sec-script-content). -/
def moduleFrags (c : Component) : List Frag :=
  match moduleScript c with
  | some s => (tree s.content).map (fun e => ⟨e, .stmt, .moduleScript, ctxOf moduleTop [moduleScope]⟩)
  | none => []

/-- The statements of the instance script as fragments (sec-script-content). -/
def instanceFrags (c : Component) : List Frag :=
  match instanceScript c with
  | some s => (tree s.content).map
      (fun e => ⟨e, .stmt, .instanceScript, ctxOf instanceTop (stmtChain e)⟩)
  | none => []

/-- The default exports of a top-level statement of a script (source.export.default-declaration,
    source.export.default-specifier). -/
def defaultExports : TopLevelItem → List Span
  | .exportDefault _ code => [code.span]
  | .exportNamed specs _ _ => (specs.filter (fun s => s.exported == "default")).map (·.span)
  | _ => []

/-- The local names imported from `svelte/store` (IsStoreSubscription step 7,
    sec-isstoresubscription). -/
def storeImportSpans : TopLevelItem → List Span
  | .importDecl src specs _ _ =>
    if src == "svelte/store" then specs.map (fun
      | .defaultImport i | .namespaceImport i | .named _ i _ => i.span) else []
  | _ => []

/-- The effective value of the `runes` option (sec-svelte-options), as `effectiveRunes`, with the
    literal read from the syntax tree of the attribute value. -/
def runesOption (opt : Option Bool) (c : Component) : Option Bool :=
  let attr : Option AttrValue := c.options.head?.bind (fun e => e.attributes.findSome? (fun
    | .attribute a => if a.name == "runes" then some a.value else none
    | _ => none))
  match attr with
  | some .boolean => some true
  | some v => match v.singleExpression?.map tree with
    | some [.lit (.boolean b) _] => some b
    | _ => opt
  | none => opt

/-- **A component as a program** (sec-component-structure, sec-scope-tree): the statements of the
    module script, those of the instance script, and the fragments of the template, with the
    compile option `runes`. -/
def componentProg (opt : Option Bool) (c : Component) : Prog where
  frags := moduleFrags tree c ++ instanceFrags tree c ++
    nodesFrags tree [templateScope, instanceScope, moduleScope] c.fragment
  runesOn := (runesOption tree opt c).getD
    ((moduleFrags tree c ++ instanceFrags tree c ++
      nodesFrags tree [templateScope, instanceScope, moduleScope] c.fragment).any Frag.hasTopAwait)
  illegalDefaults := c.scripts.flatMap (fun s => s.body.flatMap defaultExports)
  runesOff := runesOption tree opt c == some false
  storeChain := some [instanceScope, moduleScope]
  storeImports := c.scripts.flatMap (fun s => s.body.flatMap storeImportSpans)
  rootScope := templateScope

/-! ## The program has every fragment of the component -/

/-- The node `n` occurs in the list of nodes `ns` or in the content of one of them, at any depth
    (sec-fragments). -/
inductive NodeIn : List Node → Node → Prop
  | here {ns : List Node} {n : Node} : n ∈ ns → NodeIn ns n
  | element {ns : List Node} {n : Node} {e : Element} :
      .element e ∈ ns → NodeIn e.children n → NodeIn ns n
  | ifBranch {ns : List Node} {n : Node} {b : IfBlock} {br : IfBranch} :
      .ifBlock b ∈ ns → br ∈ b.branches → NodeIn br.body n → NodeIn ns n
  | ifElse {ns : List Node} {n : Node} {b : IfBlock} {alt : List Node} :
      .ifBlock b ∈ ns → b.alternate = some alt → NodeIn alt n → NodeIn ns n
  | each {ns : List Node} {n : Node} {b : EachBlock} :
      .eachBlock b ∈ ns → NodeIn b.body n → NodeIn ns n
  | eachElse {ns : List Node} {n : Node} {b : EachBlock} {alt : List Node} :
      .eachBlock b ∈ ns → b.fallback = some alt → NodeIn alt n → NodeIn ns n
  | pending {ns : List Node} {n : Node} {b : AwaitBlock} {p : List Node} :
      .awaitBlock b ∈ ns → b.pending = some p → NodeIn p n → NodeIn ns n
  | then_ {ns : List Node} {n : Node} {b : AwaitBlock} {cl : AwaitClause} :
      .awaitBlock b ∈ ns → b.thenClause = some cl → NodeIn cl.body n → NodeIn ns n
  | catch_ {ns : List Node} {n : Node} {b : AwaitBlock} {cl : AwaitClause} :
      .awaitBlock b ∈ ns → b.catchClause = some cl → NodeIn cl.body n → NodeIn ns n
  | key {ns : List Node} {n : Node} {b : KeyBlock} :
      .keyBlock b ∈ ns → NodeIn b.body n → NodeIn ns n
  | snippet {ns : List Node} {n : Node} {b : SnippetBlock} :
      .snippetBlock b ∈ ns → NodeIn b.body n → NodeIn ns n

theorem nodesFrags_sub {ch : List ScopeId} : ∀ {ns : List Node} {n : Node}, n ∈ ns →
    nodeFrags tree ch n ⊆ nodesFrags tree ch ns
  | m :: ns, n, h => by
    intro f hf
    simp only [nodesFrags, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hf
    · exact .inr (nodesFrags_sub h hf)

theorem branchesFrags_sub {ch : List ScopeId} {n : Nat} : ∀ {bs : List IfBranch} {b : IfBranch}
    {j : Nat}, b ∈ bs → ∃ ch', nodesFrags tree ch' b.body ⊆ branchesFrags tree ch n j bs
  | b' :: bs, b, j, h => by
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨t, body, sp⟩ := b
      exact ⟨scopeAt n j :: ch, fun f hf => by
        simp only [branchesFrags, branchFrags]; exact List.mem_append_left _ hf⟩
    · obtain ⟨ch', h'⟩ := branchesFrags_sub (j := j + 1) h
      exact ⟨ch', fun f hf => by
        simp only [branchesFrags]; exact List.mem_append_right _ (h' hf)⟩

theorem own_sub_node {ch : List ScopeId} {n : Node} : ownFrags tree ch n ⊆ nodeFrags tree ch n := by
  cases n <;> simp only [nodeFrags] <;>
    first | exact fun _ h => h | exact fun _ h => List.mem_append_left _ h

/-- **Every JavaScript fragment of every node of the template is a fragment of the program**, in the
    scope chain of the fragment that contains the node (sec-fragments, sec-template-expressions). -/
theorem nodesFrags_mem {ns : List Node} {n : Node} (h : NodeIn ns n) :
    ∀ ch, ∃ ch', ownFrags tree ch' n ⊆ nodesFrags tree ch ns := by
  induction h with
  | here h => exact fun ch => ⟨ch, fun f hf => nodesFrags_sub tree h (own_sub_node tree hf)⟩
  | @element ns n e hm _ ih =>
    intro ch
    obtain ⟨_, _, _, _, children, _, sp⟩ := e
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch)
    exact ⟨ch', fun f hf => nodesFrags_sub tree hm (by
      simp only [nodeFrags, elementFrags]; exact List.mem_append_right _ (h hf))⟩
  | @ifBranch ns n b br hm hb _ ih =>
    intro ch
    obtain ⟨branches, alternate, sp⟩ := b
    obtain ⟨ch1, h1⟩ := branchesFrags_sub tree (ch := ch) (n := sp.start) (j := 2) hb
    obtain ⟨ch', h⟩ := ih ch1
    exact ⟨ch', fun f hf => nodesFrags_sub tree hm (by
      simp only [nodeFrags, ifFrags]
      exact List.mem_append_right _ (List.mem_append_left _ (h1 (h hf))))⟩
  | @ifElse ns n b alt hm hb _ ih =>
    intro ch
    obtain ⟨branches, alternate, sp⟩ := b
    simp only at hb; subst hb
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 1 :: ch)
    exact ⟨ch', fun f hf => nodesFrags_sub tree hm (by
      simp only [nodeFrags, ifFrags, optNodesFrags]
      exact List.mem_append_right _ (List.mem_append_right _ (h hf)))⟩
  | @each ns n b hm _ ih =>
    intro ch
    obtain ⟨_, _, _, _, body, fallback, sp⟩ := b
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch)
    exact ⟨ch', fun f hf => nodesFrags_sub tree hm (by
      simp only [nodeFrags, eachFrags]
      exact List.mem_append_right _ (List.mem_append_left _ (h hf)))⟩
  | @eachElse ns n b alt hm hb _ ih =>
    intro ch
    obtain ⟨_, _, _, _, body, fallback, sp⟩ := b
    simp only at hb; subst hb
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 3 :: ch)
    exact ⟨ch', fun f hf => nodesFrags_sub tree hm (by
      simp only [nodeFrags, eachFrags, optNodesFrags]
      exact List.mem_append_right _ (List.mem_append_right _ (h hf)))⟩
  | @pending ns n b p hm hb _ ih =>
    intro ch
    obtain ⟨_, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 1 :: ch)
    exact ⟨ch', fun f hf => nodesFrags_sub tree hm (by
      simp only [nodeFrags, awaitFrags, optNodesFrags]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (h hf))))⟩
  | @then_ ns n b cl hm hb _ ih =>
    intro ch
    obtain ⟨_, pending, th, ca, sp⟩ := b
    obtain ⟨_, body, _, _⟩ := cl
    simp only at hb; subst hb
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 3 :: scopeAt sp.start 2 :: ch)
    exact ⟨ch', fun f hf => nodesFrags_sub tree hm (by
      simp only [nodeFrags, awaitFrags, clauseFrags]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (h hf))))⟩
  | @catch_ ns n b cl hm hb _ ih =>
    intro ch
    obtain ⟨_, pending, th, ca, sp⟩ := b
    obtain ⟨_, body, _, _⟩ := cl
    simp only at hb; subst hb
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 5 :: scopeAt sp.start 4 :: ch)
    exact ⟨ch', fun f hf => nodesFrags_sub tree hm (by
      simp only [nodeFrags, awaitFrags, clauseFrags]
      exact List.mem_append_right _ (List.mem_append_right _ (h hf)))⟩
  | @key ns n b hm _ ih =>
    intro ch
    obtain ⟨_, body, sp⟩ := b
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 1 :: ch)
    exact ⟨ch', fun f hf => nodesFrags_sub tree hm (by
      simp only [nodeFrags, keyFrags]; exact List.mem_append_right _ (h hf))⟩
  | @snippet ns n b hm _ ih =>
    intro ch
    obtain ⟨_, _, _, body, sp⟩ := b
    obtain ⟨ch', h⟩ := ih (scopeAt sp.start 2 :: scopeAt sp.start 1 :: ch)
    exact ⟨ch', fun f hf => nodesFrags_sub tree hm (by
      simp only [nodeFrags, snippetFrags]; exact List.mem_append_right _ (h hf))⟩

variable {tree} {opt : Option Bool} {c : Component}

/-- **Every fragment of the template is checked** (sec-template-expressions): for a node anywhere in
    the template, the program of the component has the fragments of the node. -/
theorem node_frags {n : Node} (h : NodeIn c.fragment n) :
    ∃ ch, ownFrags tree ch n ⊆ (componentProg tree opt c).frags := by
  obtain ⟨ch, h⟩ := nodesFrags_mem tree h [templateScope, instanceScope, moduleScope]
  exact ⟨ch, fun f hf => List.mem_append_right _ (h hf)⟩

/-- **Every statement of the scripts is checked** (sec-script-content): a statement of the module
    script is a fragment of the program whose place is the module script, and one of the instance
    script is a fragment whose place is the instance script. -/
theorem script_frag {s : Script} {e : Es} (he : e ∈ tree s.content) :
    (moduleScript c = some s → ⟨e, .stmt, .moduleScript, ctxOf moduleTop [moduleScope]⟩ ∈
      (componentProg tree opt c).frags) ∧
    (instanceScript c = some s → ⟨e, .stmt, .instanceScript, ctxOf instanceTop (stmtChain e)⟩ ∈
      (componentProg tree opt c).frags) := by
  constructor <;> intro h
  · refine List.mem_append_left _ (List.mem_append_left _ ?_)
    simp only [moduleFrags, h]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [instanceFrags, h]
    exact List.mem_map.mpr ⟨e, he, rfl⟩

/-- The expression of a `bind:` directive (sec-bind-directive-syntax): the tree of the expression of
    its value, or, without a value, the identifier of its name. -/
def BindExpr (tree : Js → List Es) (d : Directive) (e : Es) : Prop :=
  (d.value = none ∧ e = .ident d.name d.nameSpan) ∨
  ∃ v j, d.value = some v ∧ v.singleExpression? = some j ∧ e ∈ tree j

/-- **Every `bind:` directive is checked** (derived.override.const-binding): the expression of every
    `bind:` directive of every element of the template is a fragment of the program with the role of
    a binding. -/
theorem bind_frag {e : Element} {d : Directive} {x : Es} (h : NodeIn c.fragment (.element e))
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind) (hx : BindExpr tree d x) :
    ∃ f ∈ (componentProg tree opt c).frags, f.role = .bind ∧ f.place = .template ∧ f.root = x := by
  obtain ⟨ch, h⟩ := node_frags (tree := tree) (opt := opt) h
  refine ⟨⟨x, .bind, .template, ctxOf templateTop ch⟩, h ?_, rfl, rfl, rfl⟩
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hd, ?_⟩)
  simp only [itemFrags, hk, bindFrags]
  rcases hx with ⟨hv, rfl⟩ | ⟨v, j, hv, hj, hx⟩
  · simp [hv]
  · simp only [hv, hj]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩

/-- A fragment of the program is, erased, a fragment of the erased program (ts.erase.static). -/
theorem erase_frag {p : Prog} {f : Frag} (h : f ∈ p.frags) :
    { f with root := erase f.root } ∈ p.erase.frags := List.mem_map.mpr ⟨f, h, rfl⟩

/-- **[derived.placement.invalid]**, step 2.a of IsValidStateRunePlacement: when the initializer of
    a `{@const}` tag, anywhere in the template, is a rune call of `$derived` or `$derived.by`,
    `state_invalid_placement` is reported at it. -/
theorem const_tag_invalid {t : ConstTag} {x callee : Es} {args : List Es} {o : Bool} {s cs : Span}
    {r : Rune} {ds : List Unified.UDiag} (h : NodeIn c.fragment (.constTag t)) (hx : x ∈ tree t.init)
    (he : erase x = .call callee args o cs) (hc : RuneCallee r s callee)
    (hr : r = .derived ∨ r = .derivedBy)
    (hrune : (componentProg tree opt c).erase.runeAt s = true)
    (hok : checkTs (componentProg tree opt c) = .ok ds) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds := by
  obtain ⟨ch, h⟩ := node_frags (tree := tree) (opt := opt) h
  have hf := erase_frag (p := componentProg tree opt c)
    (f := ⟨x, .constInit, .template, ctxOf templateTop ch⟩)
    (h (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
  exact (derived_placement_iff hok ⟨⟨hf, .refl _ _⟩, ⟨callee, o, cs, he, hc⟩, hrune⟩ hr).mpr
    (by simp [ValidStatePlacement])

/-- **[derived.override.const-binding]** for components: for every `bind:` directive of every
    element of the template whose expression, without TypeScript wrappers, is an identifier
    (`bind:value={d}`, `bind:value={d as T}`, `bind:d`) that denotes a derived variable declared by
    a declaration of kind `k`: `constant_binding` is reported if and only if the declaration is a
    `const` declaration. -/
theorem component_const_binding_iff {e : Element} {d : Directive} {x : Es} {n m : String}
    {s b : Span} {g : Frag} {k : VarKind} {anc : List Es} {ds : List Unified.UDiag}
    (h : NodeIn c.fragment (.element e)) (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind)
    (hx : BindExpr tree d x) (he : erase x = .ident n s)
    (hok : checkTs (componentProg tree opt c) = .ok ds)
    (hv : DerivedVar (componentProg tree opt c).erase g m b k anc)
    (hden : Denotes (componentProg tree opt c).erase s b) :
    ⟨.base .constant_binding, s⟩ ∈ ds ↔ k = .const_ := by
  obtain ⟨f, hf, h1, _, rfl⟩ := bind_frag (tree := tree) (opt := opt) h hd hk hx
  exact const_binding_iff hok (erase_frag hf) h1 he hv hden

/-- **[derived.override.const-binding]** for components, the last sentence: with the hypotheses of
    `component_const_binding_iff`, a binding to a derived variable that is not declared with
    `const` is accepted: nothing is reported at the expression. -/
theorem component_let_binding_accepted {e : Element} {d : Directive} {x : Es} {n m : String}
    {s b : Span} {g : Frag} {k : VarKind} {anc : List Es} {ds : List Unified.UDiag}
    (h : NodeIn c.fragment (.element e)) (hd : .directive d ∈ e.attributes) (hk : d.kind = .bind)
    (hx : BindExpr tree d x) (he : erase x = .ident n s)
    (hok : checkTs (componentProg tree opt c) = .ok ds)
    (hv : DerivedVar (componentProg tree opt c).erase g m b k anc)
    (hden : Denotes (componentProg tree opt c).erase s b) (hc : k ≠ .const_) (code : Unified.UCode) :
    ⟨code, s⟩ ∉ ds := by
  obtain ⟨f, hf, h1, h2, rfl⟩ := bind_frag (tree := tree) (opt := opt) h hd hk hx
  exact let_binding_accepted hok (erase_frag hf) h1 h2 he hv hden hc code

/-- **[derived.export]**, `export default` in a component: every `export default` declaration of a
    script, and every specifier `export { d as default }`, is rejected with
    `module_illegal_default_export`, whatever it exports. -/
theorem component_default_export {s : Script} {it : TopLevelItem} {sp : Span}
    {ds : List Unified.UDiag} (hs : s ∈ c.scripts) (hi : it ∈ s.body)
    (h : (∃ v code, it = .exportDefault v code ∧ code.span = sp) ∨
      ∃ specs src code, it = .exportNamed specs src code ∧
        ∃ x ∈ specs, x.exported = "default" ∧ x.span = sp)
    (hok : checkTs (componentProg tree opt c) = .ok ds) :
    ⟨.base .module_illegal_default_export, sp⟩ ∈ ds := by
  refine illegal_default hok (List.mem_flatMap.mpr ⟨s, hs, List.mem_flatMap.mpr ⟨it, hi, ?_⟩⟩)
  rcases h with ⟨v, code, rfl, rfl⟩ | ⟨specs, src, code, rfl, x, hx, he, rfl⟩
  · simp [defaultExports]
  · exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [he]⟩, rfl⟩

end Lower

end SvelteStatic.Pkg05DerivedEffects01
