/-
  Annex D.5 (SvelteStatic), coverage of Annex C: the compile error `const_tag_invalid_reference`
  (snippet.props.const-reference-async, sec-snippets-children-const), which `check` and
  `checkAll` did not decide.

  With the `experimental.async` compile option, a snippet prop of a component element (or a
  `failed` or `pending` snippet that is a direct child of `svelte:boundary`) may not reference a
  binding that a const tag or a declaration tag of the content of the same element declares.

  `constRefSpans` decides the code over the fragments of the template (`fragVisits`) and the
  references of the component (`refOccs`), with the scope chains of `check`. The theorems state
  it against `Violation`, which names an element occurrence of the template (`ElemIn` of
  SvelteStatic/A11yComplete.lean, defined by the structure of the template only), a snippet
  block that is a direct child of its content, a const tag or declaration tag that is a direct
  child of the same content, and a reference of the component inside the snippet block that
  resolves to a binding of that tag. Only the element, snippet and tag part is stated without
  the walk: the references and their bindings are still those of `check` (`refOccs`, whose
  fragment occurrences and scope chains `fragOccs` builds from `fragVisits`, and ResolveBinding
  in those chains). `constRefSpans_iff`: a span is reported exactly when the option is set and
  such a violation exists at it. The lemmas `visit_of_elemIn` and `elemIn_of_visit` prove that
  the content fragments that `fragVisits` lists are exactly the contents of the element
  occurrences of the template, so the choice of the element and of its content does not depend
  on the walk.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-rows).
-/
import SvelteStatic.A11yComplete
import SvelteStatic.Command

namespace SvelteStatic.Rows

open SvelteCore SvelteStatic.A11y

/-! ## The rule -/

/-- Whether an element of this form is a component element (sec-snippets-children-content): a
    component, a `svelte:component` element or a `svelte:self` element. -/
def isComponentForm : ElementForm → Bool
  | .component => true
  | .special .component => true
  | .special .self => true
  | _ => false

/-- Whether a snippet block that is a direct child of the content of an element of form `form`
    is constrained by snippet.props.const-reference-async: a snippet prop of a component element
    (sec-snippets-children-content), or a snippet named `failed` or `pending` of
    `svelte:boundary` (sec-svelte-boundary). -/
def isConstrainedSnippet (form : ElementForm) (s : SnippetBlock) : Bool :=
  isComponentForm form ||
    (form == .special .boundary && (s.name.name == "failed" || s.name.name == "pending"))

/-- The snippet blocks among the nodes of a content (its direct children,
    sec-snippets-children-content). -/
def snippetsOf (ns : List Node) : List SnippetBlock :=
  ns.filterMap (fun | .snippetBlock s => some s | _ => none)

/-- Whether a node is a const tag or a declaration tag (sec-const-tag, sec-declaration-tag;
    "Const tags and declaration tags are nodes of the implicit children content",
    sec-snippets-children-content). -/
def isDeclTag : Node → Bool
  | .constTag _ | .declarationTag _ => true
  | _ => false

/-- The bindings that the const tags and declaration tags of a content declare, in the scope of
    the content (sec-template-declarations, scope.fragment: `nodeDecls` with the scope kind of
    the content of an element). -/
def contentDecls (st : JsStatic) (ns : List Node) : List Binding :=
  ns.flatMap (fun n => if isDeclTag n then nodeDecls st .fragment n else [])

/-- The spans of the references that violate snippet.props.const-reference-async in one fragment
    of the template: when the fragment is the content of an element of form `form`, the
    references of the component inside a constrained snippet block of the content that resolve
    (ResolveBinding, in the scope of the reference, sec-resolvebinding) to a binding of a const
    tag or declaration tag of the content. -/
def visitConstRefs (refs : List RefOcc) (st : JsStatic) (v : FragVisit) : List Span :=
  match v.kind with
  | .children form _ _ =>
    ((snippetsOf v.nodes).filter (isConstrainedSnippet form)).flatMap (fun s =>
      (refs.filter (fun r => s.span.contains r.ref.span &&
          (match r.binding with
           | some b => (contentDecls st v.nodes).contains b
           | none => false))).map (·.ref.span))
  | _ => []

/-- snippet.props.const-reference-async: the spans at which `const_tag_invalid_reference` is
    reported, when the `experimental.async` compile option is enabled (sec-async-enabling), for
    every fragment of the template (sec-fragments) and every reference of the component
    (sec-identifier-resolution). Without the option there are none
    (snippet.props.const-reference). -/
def constRefSpans (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    List Span :=
  if o.experimentalAsync then (fragVisits st c).flatMap (visitConstRefs (refOccs syn st c) st)
  else []

/-! ## The rule, with the elements of the template stated without the walk -/

/-- A violation of snippet.props.const-reference-async at the span `sp`: an element `e` occurs in
    the template (`ElemIn`, a11y.scope.elements' notion of "wherever it appears", defined on the
    structure of the template); a snippet block `s` is a direct child of its content and is
    constrained (a snippet prop of a component element, or `failed`/`pending` of
    `svelte:boundary`); a node `n` of the same content is a const tag or a declaration tag and
    declares the binding `b`; and a reference `r` of the component (`refOccs`, the references of
    `check`, whose scope chains come from its walk) lies inside `s` and resolves to `b`
    (sec-resolvebinding). -/
def Violation (syn : JsSyntax) (st : JsStatic) (c : Component) (sp : Span) : Prop :=
  ∃ (e : Element) (ancE : List Anc) (s : SnippetBlock) (n : Node) (b : Binding) (r : RefOcc),
    ElemIn [] c.fragment e ancE ∧ Node.snippetBlock s ∈ e.children ∧
    isConstrainedSnippet e.form s = true ∧
    n ∈ e.children ∧ isDeclTag n = true ∧ b ∈ nodeDecls st .fragment n ∧
    r ∈ refOccs syn st c ∧ s.span.contains r.ref.span = true ∧ r.binding = some b ∧
    r.ref.span = sp

/-! ## The contents of the template are the content fragments of `fragVisits` -/

theorem elemIn_mono {anc : List Anc} {l l' : List Node} {e : Element} {a : List Anc}
    (h : ElemIn anc l e a) (hs : ∀ x ∈ l, x ∈ l') : ElemIn anc l' e a := by
  cases h with
  | here hm => exact .here (hs _ hm)
  | inElement hm h => exact .inElement (hs _ hm) h
  | inIf hm hb h => exact .inIf (hs _ hm) hb h
  | inElse hm hb h => exact .inElse (hs _ hm) hb h
  | inEach hm h => exact .inEach (hs _ hm) h
  | inEachElse hm hb h => exact .inEachElse (hs _ hm) hb h
  | inPending hm hb h => exact .inPending (hs _ hm) hb h
  | inThen hm hb h => exact .inThen (hs _ hm) hb h
  | inCatch hm hb h => exact .inCatch (hs _ hm) hb h
  | inKey hm h => exact .inKey (hs _ hm) h
  | inSnippet hm h => exact .inSnippet (hs _ hm) h

/-- A visited node of a list contributes its fragments, with some ignore data, to those of the
    list (`visitNodes`, as `occNodes_sub` for `occNodes`). -/
theorem visitNodes_sub (st : JsStatic) (env : Env) (anc : List Anc) (n : Node)
    (hv : nodeVisited n = true) :
    ∀ (ns : List Node), n ∈ ns → ∀ (ign pend : List String), ∃ ign',
      ∀ v ∈ visitNode st env anc ign' n, v ∈ visitNodes st env anc ign pend ns := by
  intro ns
  induction ns with
  | nil => intro h; cases h
  | cons m ns ih =>
    intro hm ign pend
    rcases List.mem_cons.mp hm with e | e
    · subst e
      refine ⟨ign ++ pend, fun o ho => ?_⟩
      cases n <;> simp only [nodeVisited] at hv <;> simp only [visitNodes] <;>
        exact List.mem_append_left _ ho
    · cases m with
      | comment cm =>
        obtain ⟨i, hi⟩ := ih e ign (if isIgnoreComment cm.data then pend ++ [cm.data] else pend)
        exact ⟨i, fun o ho => by simp only [visitNodes]; exact hi o ho⟩
      | text t =>
        obtain ⟨i, hi⟩ := ih e ign pend
        exact ⟨i, fun o ho => by simp only [visitNodes]; exact hi o ho⟩
      | _ =>
        obtain ⟨i, hi⟩ := ih e ign []
        exact ⟨i, fun o ho => by simp only [visitNodes]; exact List.mem_append_right _ (hi o ho)⟩

theorem visitBranches_sub (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String)
    (br : IfBranch) : ∀ (bs : List IfBranch), br ∈ bs →
      ∀ v ∈ visitBranch st env anc ign br, v ∈ visitBranches st env anc ign bs
  | [], h => by cases h
  | b :: bs, h => by
    intro v hv
    simp only [visitBranches]
    rcases List.mem_cons.mp h with e | e
    · subst e; exact List.mem_append_left _ hv
    · exact List.mem_append_right _ (visitBranches_sub st env anc ign br bs e v hv)

/-- The content fragment of an element `e` with the attributes and children of `e`
    (sec-fragments). -/
def IsContentOf (e : Element) (v : FragVisit) : Prop :=
  v.kind = .children e.form e.name (hasSlotAttr e.attributes) ∧ v.nodes = e.children

/-- Every element occurrence of the template has its content among the fragments that the
    visit lists (scope.fragment: each content is a fragment with its own scope). -/
theorem visit_of_elemIn (st : JsStatic) {anc : List Anc} {ns : List Node} {e : Element}
    {ancE : List Anc} (h : ElemIn anc ns e ancE) :
    ∀ (env : Env) (ign pend : List String),
      ∃ v ∈ visitNodes st env anc ign pend ns, IsContentOf e v := by
  induction h with
  | @here anc ns e hm =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.element e) rfl ns hm ign pend
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    let v0 : FragVisit :=
      { kind := .children form name (hasSlotAttr attrs), nodes := children
        env := plainFrame st .fragment (letBindings st attrs) children :: env
        ancestors := Anc.element form name (attrNames attrs) :: anc, ignores := i }
    refine ⟨v0, hi _ ?_, rfl, rfl⟩
    simp only [visitNode, visitElement]
    exact List.mem_cons_self
  | @inElement anc ns e e' ancE hm _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.element e') rfl ns hm ign pend
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e'
    obtain ⟨v, hv, he⟩ := ih (plainFrame st .fragment (letBindings st attrs) children :: env) i []
    refine ⟨v, hi _ ?_, he⟩
    simp only [visitNode, visitElement]
    exact List.mem_cons_of_mem _ hv
  | @inIf anc ns e ancE b br hm hb _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.ifBlock b) rfl ns hm ign pend
    obtain ⟨test, body, bsp⟩ := br
    obtain ⟨v, hv, he⟩ := ih (plainFrame st .fragment [] body :: env) i []
    refine ⟨v, hi _ ?_, he⟩
    obtain ⟨branches, alternate, sp⟩ := b
    simp only [visitNode, visitIf]
    refine List.mem_append_left _ (visitBranches_sub st env _ i _ branches hb v ?_)
    simp only [visitBranch]
    exact List.mem_cons_of_mem _ hv
  | @inElse anc ns e ancE b alt hm hb _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.ifBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := ih (plainFrame st .fragment [] alt :: env) i []
    refine ⟨v, hi _ ?_, he⟩
    obtain ⟨branches, alternate, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitIf, visitElse]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
  | @inEach anc ns e ancE b hm _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.eachBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := ih (eachFrame st b :: env) i []
    refine ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    simp only [visitNode, visitEach]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ hv)
  | @inEachElse anc ns e ancE b fb hm hb _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.eachBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := ih (plainFrame st .fragment [] fb :: env) i []
    refine ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitEach, visitEachElse]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
  | @inPending anc ns e ancE b p hm hb _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.awaitBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := ih (plainFrame st .fragment [] p :: env) i []
    refine ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitAwait, visitPending]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hv))
  | @inThen anc ns e ancE b cl hm hb _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.awaitBlock b) rfl ns hm ign pend
    obtain ⟨pat, body, inOpen, csp⟩ := cl
    obtain ⟨v, hv, he⟩ :=
      ih (awaitFrame st .thenValue ⟨pat, body, inOpen, csp⟩ :: env) i []
    refine ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitAwait, visitClause]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hv))
  | @inCatch anc ns e ancE b cl hm hb _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.awaitBlock b) rfl ns hm ign pend
    obtain ⟨pat, body, inOpen, csp⟩ := cl
    obtain ⟨v, hv, he⟩ :=
      ih (awaitFrame st .catchError ⟨pat, body, inOpen, csp⟩ :: env) i []
    refine ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitAwait, visitClause]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
  | @inKey anc ns e ancE b hm _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.keyBlock b) rfl ns hm ign pend
    obtain ⟨expr, body, sp⟩ := b
    obtain ⟨v, hv, he⟩ := ih (plainFrame st .fragment [] body :: env) i []
    refine ⟨v, hi _ ?_, he⟩
    simp only [visitNode, visitKey]
    exact List.mem_cons_of_mem _ hv
  | @inSnippet anc ns e ancE b hm _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.snippetBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := ih (snippetFrame st b :: env) i []
    refine ⟨v, hi _ ?_, he⟩
    obtain ⟨name, tps, params, body, sp⟩ := b
    simp only [visitNode, visitSnippet]
    exact List.mem_cons_of_mem _ hv

/-- The property of the converse: a fragment of the content kind is the content of an element
    that occurs in the nodes `ns` (whose ancestors are `anc`) (sec-fragments). -/
def FromElem (anc : List Anc) (ns : List Node) (v : FragVisit) : Prop :=
  ∀ form name slot, v.kind = .children form name slot →
    ∃ e ancE, ElemIn anc ns e ancE ∧ e.form = form ∧ e.children = v.nodes

theorem fromElem_mono {anc : List Anc} {l l' : List Node} {v : FragVisit}
    (h : FromElem anc l v) (hs : ∀ x ∈ l, x ∈ l') : FromElem anc l' v := by
  intro form name slot hk
  obtain ⟨e, a, he, h1, h2⟩ := h form name slot hk
  exact ⟨e, a, elemIn_mono he hs, h1, h2⟩

/-- Every fragment of the content kind that the visit lists is the content of an element
    occurrence of the template (the converse of `visit_of_elemIn`). -/
theorem elemIn_of_visit (st : JsStatic) (env : Env) (anc : List Anc) (ign pend : List String)
    (ns : List Node) : ∀ v ∈ visitNodes st env anc ign pend ns, FromElem anc ns v := by
  refine visitNodes.induct st
    (motive_1 := fun env anc ign n => ∀ v ∈ visitNode st env anc ign n, FromElem anc [n] v)
    (motive_2 := fun env anc ign b => ∀ v ∈ visitSnippet st env anc ign b,
      FromElem anc [.snippetBlock b] v)
    (motive_3 := fun env anc ign pend ns => ∀ v ∈ visitNodes st env anc ign pend ns,
      FromElem anc ns v)
    (motive_4 := fun env anc ign b => ∀ v ∈ visitKey st env anc ign b,
      FromElem anc [.keyBlock b] v)
    (motive_5 := fun env anc ign b => ∀ v ∈ visitAwait st env anc ign b,
      FromElem anc [.awaitBlock b] v)
    (motive_6 := fun env anc ign form kind cl => (∀ f n s, kind ≠ .children f n s) →
      ∀ v ∈ visitClause st env anc ign form kind cl, ∃ cl', cl = some cl' ∧ FromElem anc cl'.body v)
    (motive_7 := fun env anc ign p => ∀ v ∈ visitPending st env anc ign p,
      ∃ body, p = some body ∧ FromElem anc body v)
    (motive_8 := fun env anc ign b => ∀ v ∈ visitEach st env anc ign b,
      FromElem anc [.eachBlock b] v)
    (motive_9 := fun env anc ign keyed size p => ∀ v ∈ visitEachElse st env anc ign keyed size p,
      ∃ body, p = some body ∧ FromElem anc body v)
    (motive_10 := fun env anc ign b => ∀ v ∈ visitIf st env anc ign b,
      FromElem anc [.ifBlock b] v)
    (motive_11 := fun env anc ign p => ∀ v ∈ visitElse st env anc ign p,
      ∃ body, p = some body ∧ FromElem anc body v)
    (motive_12 := fun env anc ign bs => ∀ v ∈ visitBranches st env anc ign bs,
      ∃ br ∈ bs, FromElem anc br.body v)
    (motive_13 := fun env anc ign br => ∀ v ∈ visitBranch st env anc ign br,
      FromElem anc br.body v)
    (motive_14 := fun env anc ign e => ∀ v ∈ visitElement st env anc ign e,
      FromElem anc [.element e] v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    env anc ign pend ns
  -- visitNode, one case per constructor that has fragments
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intro t env anc ign h1 h2 h3 h4 h5 h6 v hv
    cases t <;> simp_all [visitNode]
  -- visitElement
  · intro env anc ign form name nsp attrs children ending sp
    intros; rename_i ih v hv
    simp only [visitElement, List.mem_cons] at hv
    rcases hv with rfl | hv
    · intro f n s hk
      simp only [FragKind.children.injEq] at hk
      obtain ⟨rfl, -, -⟩ := hk
      exact ⟨⟨form, name, nsp, attrs, children, ending, sp⟩, anc,
        .here List.mem_cons_self, rfl, rfl⟩
    · intro f n s hk
      obtain ⟨e, a, he, h1, h2⟩ := ih v hv f n s hk
      exact ⟨e, a, .inElement (e' := ⟨form, name, nsp, attrs, children, ending, sp⟩)
        List.mem_cons_self he, h1, h2⟩
  -- visitBranch
  · intro env anc ign test body sp
    intros; rename_i ih v hv
    simp only [visitBranch, List.mem_cons] at hv
    rcases hv with rfl | hv
    · intro f n s hk; simp at hk
    · exact ih v hv
  -- visitIf
  · intro env anc ign branches alternate sp ih1 ih2 v hv
    simp only [visitIf, List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨br, hbr, hf⟩ := ih1 v hv
      intro f n s hk
      obtain ⟨e, a, he, h1, h2⟩ := hf f n s hk
      exact ⟨e, a, .inIf (b := ⟨branches, alternate, sp⟩) List.mem_cons_self hbr he, h1, h2⟩
    · obtain ⟨body, hb, hf⟩ := ih2 v hv
      intro f n s hk
      obtain ⟨e, a, he, h1, h2⟩ := hf f n s hk
      exact ⟨e, a, .inElse (b := ⟨branches, alternate, sp⟩) List.mem_cons_self hb he, h1, h2⟩
  -- visitEach
  · intro env anc ign expr ctx idx key body fallback sp
    intros; rename_i ih1 ih2 v hv
    simp only [visitEach, List.mem_append, List.mem_cons] at hv
    rcases hv with (rfl | hv) | hv
    · intro f n s hk; simp at hk
    · intro f n s hk
      obtain ⟨e, a, he, h1, h2⟩ := ih1 v hv f n s hk
      exact ⟨e, a, .inEach (b := ⟨expr, ctx, idx, key, body, fallback, sp⟩)
        List.mem_cons_self he, h1, h2⟩
    · obtain ⟨fb, hb, hf⟩ := ih2 v hv
      intro f n s hk
      obtain ⟨e, a, he, h1, h2⟩ := hf f n s hk
      exact ⟨e, a, .inEachElse (b := ⟨expr, ctx, idx, key, body, fallback, sp⟩)
        List.mem_cons_self hb he, h1, h2⟩
  -- visitAwait
  · intro env anc ign expr pending th ca sp
    intros; rename_i ih1 ih2 ih3 v hv
    simp only [visitAwait, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · obtain ⟨p, hp, hf⟩ := ih1 v hv
      intro f n s hk
      obtain ⟨e, a, he, h1, h2⟩ := hf f n s hk
      exact ⟨e, a, .inPending (b := ⟨expr, pending, th, ca, sp⟩) List.mem_cons_self hp he, h1, h2⟩
    · obtain ⟨cl, hc, hf⟩ := ih2 (fun _ _ _ h => by cases h) v hv
      intro f n s hk
      obtain ⟨e, a, he, h1, h2⟩ := hf f n s hk
      exact ⟨e, a, .inThen (b := ⟨expr, pending, th, ca, sp⟩) List.mem_cons_self hc he, h1, h2⟩
    · obtain ⟨cl, hc, hf⟩ := ih3 (fun _ _ _ h => by cases h) v hv
      intro f n s hk
      obtain ⟨e, a, he, h1, h2⟩ := hf f n s hk
      exact ⟨e, a, .inCatch (b := ⟨expr, pending, th, ca, sp⟩) List.mem_cons_self hc he, h1, h2⟩
  -- visitKey
  · intro env anc ign expr body sp
    intros; rename_i ih v hv
    simp only [visitKey, List.mem_cons] at hv
    rcases hv with rfl | hv
    · intro f n s hk; simp at hk
    · intro f n s hk
      obtain ⟨e, a, he, h1, h2⟩ := ih v hv f n s hk
      exact ⟨e, a, .inKey (b := ⟨expr, body, sp⟩) List.mem_cons_self he, h1, h2⟩
  -- visitSnippet
  · intro env anc ign name tps params body sp
    intros; rename_i ih v hv
    simp only [visitSnippet, List.mem_cons] at hv
    rcases hv with rfl | hv
    · intro f n s hk; simp at hk
    · intro f n s hk
      obtain ⟨e, a, he, h1, h2⟩ := ih v hv f n s hk
      exact ⟨e, a, .inSnippet (b := ⟨name, tps, params, body, sp⟩) List.mem_cons_self he, h1, h2⟩
  -- visitNodes
  · intro env anc ign pend v hv; simp [visitNodes] at hv
  · intro env anc ign pend ns cm ih v hv
    simp only [visitNodes] at hv
    exact fromElem_mono (ih v hv) (fun x hx => List.mem_cons_of_mem _ hx)
  · intro env anc ign pend ns t ih v hv
    simp only [visitNodes] at hv
    exact fromElem_mono (ih v hv) (fun x hx => List.mem_cons_of_mem _ hx)
  · intro env anc ign pend n ns h1 h2 ih1 ih2 v hv
    have hv' : v ∈ visitNode st env anc (ign ++ pend) n ++ visitNodes st env anc ign [] ns := by
      cases n with
      | comment cm => exact (h1 cm rfl).elim
      | text t => exact (h2 t rfl).elim
      | _ => simpa [visitNodes] using hv
    simp only [List.mem_append] at hv'
    rcases hv' with hv | hv
    · exact fromElem_mono (ih1 v hv) (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self)
    · exact fromElem_mono (ih2 v hv) (fun x hx => List.mem_cons_of_mem _ hx)
  -- visitBranches
  · intro env anc ign v hv; simp [visitBranches] at hv
  · intro env anc ign br brs ih1 ih2 v hv
    simp only [visitBranches, List.mem_append] at hv
    rcases hv with hv | hv
    · exact ⟨br, List.mem_cons_self, ih1 v hv⟩
    · obtain ⟨b, hb, hf⟩ := ih2 v hv
      exact ⟨b, List.mem_cons_of_mem _ hb, hf⟩
  -- visitPending
  · intro env anc ign v hv; simp [visitPending] at hv
  · intro env anc ign body
    intros; rename_i ih v hv
    simp only [visitPending, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨body, rfl, fun f n s hk => by simp at hk⟩
    · exact ⟨body, rfl, ih v hv⟩
  -- visitEachElse
  · intro env anc ign keyed size v hv; simp [visitEachElse] at hv
  · intro env anc ign keyed size body
    intros; rename_i ih v hv
    simp only [visitEachElse, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨body, rfl, fun f n s hk => by simp at hk⟩
    · exact ⟨body, rfl, ih v hv⟩
  -- visitElse
  · intro env anc ign v hv; simp [visitElse] at hv
  · intro env anc ign body
    intros; rename_i ih v hv
    simp only [visitElse, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨body, rfl, fun f n s hk => by simp at hk⟩
    · exact ⟨body, rfl, ih v hv⟩
  -- visitClause
  · intro env anc ign form kind _ v hv; simp [visitClause] at hv
  · intro env anc ign form kind pat body inOpen sp
    intros; rename_i ih hkind v hv
    simp only [visitClause, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨⟨pat, body, inOpen, sp⟩, rfl, fun f n s hk => absurd hk (hkind f n s)⟩
    · exact ⟨⟨pat, body, inOpen, sp⟩, rfl, ih v hv⟩

/-! ## The theorem -/

theorem mem_snippetsOf {s : SnippetBlock} {ns : List Node} :
    s ∈ snippetsOf ns ↔ Node.snippetBlock s ∈ ns := by
  unfold snippetsOf
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, h⟩
    cases n <;> simp at h
    subst h; exact hn
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_contentDecls {st : JsStatic} {ns : List Node} {b : Binding} :
    b ∈ contentDecls st ns ↔ ∃ n ∈ ns, isDeclTag n = true ∧ b ∈ nodeDecls st .fragment n := by
  unfold contentDecls
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨n, hn, h⟩
    by_cases hd : isDeclTag n = true
    · simp only [hd, ↓reduceIte] at h; exact ⟨n, hn, hd, h⟩
    · simp [hd] at h
  · rintro ⟨n, hn, hd, h⟩
    exact ⟨n, hn, by simp only [hd, ↓reduceIte]; exact h⟩

/-- The spans of one content fragment, as a relation. -/
theorem mem_visitConstRefs (refs : List RefOcc) (st : JsStatic) (v : FragVisit) (sp : Span) :
    sp ∈ visitConstRefs refs st v ↔
      ∃ form name slot, v.kind = .children form name slot ∧
        ∃ s n b r, Node.snippetBlock s ∈ v.nodes ∧ isConstrainedSnippet form s = true ∧
          n ∈ v.nodes ∧ isDeclTag n = true ∧ b ∈ nodeDecls st .fragment n ∧
          r ∈ refs ∧ s.span.contains r.ref.span = true ∧ r.binding = some b ∧ r.ref.span = sp := by
  unfold visitConstRefs
  constructor
  · intro h
    split at h
    · rename_i form name slot hk
      simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at h
      obtain ⟨s, ⟨hs, hc⟩, r, ⟨hr, hcond⟩, rfl⟩ := h
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hin, hb⟩ := hcond
      cases hrb : r.binding with
      | none => simp [hrb] at hb
      | some b =>
        simp only [hrb, List.contains_iff_mem] at hb
        obtain ⟨n, hn, hd, hnb⟩ := mem_contentDecls.mp hb
        exact ⟨form, name, slot, hk, s, n, b, r, mem_snippetsOf.mp hs, hc, hn, hd, hnb, hr, hin,
          hrb, rfl⟩
    · simp at h
  · rintro ⟨form, name, slot, hk, s, n, b, r, hs, hc, hn, hd, hnb, hr, hin, hrb, rfl⟩
    rw [hk]
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map]
    refine ⟨s, ⟨mem_snippetsOf.mpr hs, hc⟩, r, ⟨hr, ?_⟩, rfl⟩
    simp only [hin, hrb, Bool.true_and, List.contains_iff_mem]
    exact mem_contentDecls.mpr ⟨n, hn, hd, hnb⟩

/-- **snippet.props.const-reference-async, both directions.** `const_tag_invalid_reference` is
    reported at a span exactly when the `experimental.async` option is enabled and a reference
    at that span, inside a snippet prop of a component element of the template (or a `failed`
    or `pending` snippet of `svelte:boundary`), resolves to a binding of a const tag or
    declaration tag of the content of the same element. Without the option nothing is reported
    (snippet.props.const-reference). -/
theorem constRefSpans_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (sp : Span) :
    sp ∈ constRefSpans syn st o c ↔ o.experimentalAsync = true ∧ Violation syn st c sp := by
  unfold constRefSpans
  constructor
  · intro h
    by_cases ho : o.experimentalAsync = true
    · simp only [ho, ↓reduceIte, List.mem_flatMap] at h
      obtain ⟨v, hv, hsp⟩ := h
      obtain ⟨form, name, slot, hk, s, n, b, r, hs, hc, hn, hd, hnb, hr, hin, hrb, hrs⟩ :=
        (mem_visitConstRefs _ _ _ _).mp hsp
      refine ⟨ho, ?_⟩
      simp only [fragVisits, List.mem_cons] at hv
      rcases hv with rfl | hv
      · simp at hk
      · obtain ⟨e, ancE, he, hf, hch⟩ := elemIn_of_visit st _ _ _ _ _ v hv form name slot hk
        refine ⟨e, ancE, s, n, b, r, he, hch ▸ hs, hf ▸ hc, hch ▸ hn, hd, hnb, hr, hin, hrb, hrs⟩
    · simp [ho] at h
  · rintro ⟨ho, e, ancE, s, n, b, r, he, hs, hc, hn, hd, hnb, hr, hin, hrb, hrs⟩
    simp only [ho, ↓reduceIte, List.mem_flatMap]
    obtain ⟨v, hv, hk, hch⟩ := visit_of_elemIn st he (rootEnv st c) [] []
    refine ⟨v, ?_, ?_⟩
    · simp only [fragVisits]; exact List.mem_cons_of_mem _ hv
    · exact (mem_visitConstRefs _ _ _ _).mpr ⟨e.form, e.name, hasSlotAttr e.attributes, hk,
        s, n, b, r, hch ▸ hs, hc, hch ▸ hn, hd, hnb, hr, hin, hrb, hrs⟩

/-- snippet.props.const-reference: without `experimental.async`, the code is never reported. -/
theorem constRefSpans_sync (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (ho : o.experimentalAsync = false) : constRefSpans syn st o c = [] := by
  simp [constRefSpans, ho]

end SvelteStatic.Rows
