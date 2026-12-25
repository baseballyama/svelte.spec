/-
  Annex D.3 (SvelteStatic), work package 91-annex-b-legacy-01: the names that `let:` directives
  declare and the content of their element (legacy.let.constant).

  `content_visit` gives the scope of the content of an element in the walk of the model: its
  innermost frame declares the names of the `let:` directives first, and the element is its
  innermost ancestor. The scopes of sec-let-directive-scoping (named slots, the start tag) and the
  statements about constants are in Pkg91AnnexBLegacy01Scope.lean.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.RowsConstRef
import SvelteStatic.Unified
import SvelteStatic.Pkg91AnnexBLegacy01

namespace SvelteStatic.Pkg91AnnexBLegacy01

open SvelteCore SvelteStatic.A11y SvelteStatic.Rows Pkg15Components02

/-- `v` is the content of the element `e`, in the scope that declares the names of the `let:`
    directives of `e` and the declarations of its content (sec-snippets-children-let). -/
def ContentOf (st : JsStatic) (e : Element) (v : FragVisit) : Prop :=
  v.kind = .children e.form e.name (hasSlotAttr e.attributes) ∧ v.nodes = e.children ∧
    (∃ anc, v.ancestors = .element e.form e.name (attrNames e.attributes) :: anc) ∧
    ∃ env, v.env = contentFrame st e.form e.attributes e.children :: env

/-- The walk visits the content of every element of the template in that scope. This is
    `visit_of_elemIn` with the scope. -/
theorem content_of_elemIn (st : JsStatic) {anc : List Anc} {ns : List Node} {e : Element}
    {ancE : List Anc} (h : ElemIn anc ns e ancE) :
    ∀ (env : Env) (ign pend : List String),
      ∃ v ∈ visitNodes st env anc ign pend ns, ContentOf st e v := by
  induction h with
  | @here anc ns e hm =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.element e) rfl ns hm ign pend
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    let v0 : FragVisit :=
      { kind := .children form name (hasSlotAttr attrs), nodes := children
        env := contentFrame st form attrs children :: env
        ancestors := Anc.element form name (attrNames attrs) :: anc, ignores := i }
    refine ⟨v0, hi _ ?_, rfl, rfl, ⟨anc, rfl⟩, env, rfl⟩
    simp only [visitNode, visitElement]
    exact List.mem_cons_self
  | @inElement anc ns e e' ancE hm _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.element e') rfl ns hm ign pend
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e'
    obtain ⟨v, hv, he⟩ := ih (contentFrame st form attrs children :: env) i []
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

theorem content_visit (st : JsStatic) {c : Component} {e : Element} (he : InTemplate c e) :
    ∃ v ∈ fragVisits st c, ContentOf st e v := by
  obtain ⟨anc, h⟩ := he
  obtain ⟨v, hv, h⟩ := content_of_elemIn st h (rootEnv st c) [] []
  exact ⟨v, List.mem_cons_of_mem _ hv, h⟩

/-- The names that a `let:` directive declares (sec-let-directive-syntax): the names of the
    pattern of its value, or its own name when it has none. -/
def Declares (st : JsStatic) (d : Directive) (n : String) : Prop :=
  (∃ f, d.value.bind (·.singleExpression?) = some f ∧ ∃ i ∈ st.boundNames f, i.name = n) ∨
    (d.value.bind (·.singleExpression?) = none ∧ d.name = n)

/-- Every binding of the `let:` directives has the form `letDirective`. -/
theorem letBindings_form {st : JsStatic} {k : ScopeKind} {items : List AttrItem} {b : Binding}
    (h : b ∈ letBindings st k items) : b.form = .letDirective := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
      · cases List.mem_singleton.mp h; rfl
    · cases h
  · cases h

theorem declares_mem {st : JsStatic} {k : ScopeKind} {items : List AttrItem} {d : Directive}
    (hd : .directive d ∈ items) (hk : d.kind = .let_) {n : String} (h : Declares st d n) :
    ∃ b ∈ letBindings st k items, b.name = n := by
  rcases h with ⟨f, hf, i, hi, rfl⟩ | ⟨hf, rfl⟩
  · refine ⟨{ name := i.name, span := i.span, form := .letDirective, scope := k },
      List.mem_flatMap.mpr ⟨_, hd, ?_⟩, rfl⟩
    dsimp only
    rw [ite_eq_left ((kind_beq _ _).mpr hk), hf]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  · refine ⟨{ name := d.name, span := d.nameSpan, form := .letDirective, scope := k },
      List.mem_flatMap.mpr ⟨_, hd, ?_⟩, rfl⟩
    dsimp only
    rw [ite_eq_left ((kind_beq _ _).mpr hk), hf]
    exact List.mem_singleton.mpr rfl

/-- The fragments of a node are fragments of the template. -/
theorem nodeFrags_place {st : JsStatic} {env : Env} {anc : List Anc} {n : Node} {f : FragOcc}
    (h : f ∈ nodeFrags st env anc n) : f.place = .template := by
  cases n with
  | element e =>
    obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
    cases i with
    | directive d =>
      unfold attrFrags at h; dsimp only at h
      split at h
      · cases h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
    | «attribute» a => obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
    | _ => cases List.mem_singleton.mp h; rfl
  | awaitBlock b =>
    simp only [nodeFrags, List.mem_append, List.mem_singleton] at h
    rcases h with (rfl | h) | h
    · rfl
    · cases hc : b.thenClause with
      | none => rw [hc] at h; cases h
      | some cl => rw [hc] at h; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
    · cases hc : b.catchClause with
      | none => rw [hc] at h; cases h
      | some cl => rw [hc] at h; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
  | _ =>
    simp [nodeFrags] at h
    try (first
      | (subst h; rfl)
      | (obtain ⟨_, _, rfl⟩ := h; rfl; done)
      | (rcases h with rfl | rfl <;> rfl)
      | (rcases h with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl))

section
variable (syn : JsSyntax)

/-- The names that a `bind:` directive assigns as an identifier (sec-bind-directive-syntax): its
    own name when it has no value (not `this`, which is no identifier, bind.early.expression), or the identifier that is its value after TypeScript erasure. -/
inductive BindsName : Directive → String → Span → Prop where
  | shorthand {d : Directive} : d.value = none → d.name ≠ "this" → BindsName d d.name d.nameSpan
  | value {d : Directive} {f : Js} {n : String} : d.value.bind (·.singleExpression?) = some f →
      syn.shape (eraseTs syn f) = .identifier n → BindsName d n (eraseTs syn f).span

theorem bindsName_target {x : Ctx} {d : Directive} {n : String} {isp : Span}
    (h : BindsName x.syn d n isp) : x.bindTarget d = .ident n isp := by
  cases h with
  | shorthand h ht => simp [Ctx.bindTarget, h, ht]
  | value h1 h2 =>
    unfold Ctx.bindTarget
    rw [h1]
    simp only [h2]
end
end SvelteStatic.Pkg91AnnexBLegacy01
