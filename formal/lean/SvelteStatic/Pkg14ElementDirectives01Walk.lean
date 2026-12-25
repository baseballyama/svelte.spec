/-
  Annex D.3 (SvelteStatic), package 14-element-directives-01: the scope of an element of the
  template (use.name.scope, sec-scope-tree, sec-template-declarations).

  `ScopeIn st env ns e envE` says, on the structure of the template and without the walk of the
  model, that the element `e` occurs in the nodes `ns`, whose scope is `env`, and that the scope of
  the fragment that contains it is `envE`: each construct on the way adds the scope of its fragment
  (each block: context, index and declarations of the body; snippet block: parameters and
  declarations; `{:then}` and `{:catch}`: pattern and declarations; any other fragment: its
  declarations). `elementScope_iff` proves that the walk (`fragVisits`), from which `check` takes
  the references of directive names, gives an element exactly this scope. The proofs follow those of
  `Pkg15Components02Walk.lean`, with the scope in place of the ancestors.
-/
import SvelteStatic.Pkg15Components02Walk

namespace SvelteStatic.Pkg14ElementDirectives01

open SvelteCore SvelteStatic.A11y SvelteStatic.Rows

/-- The element `e` occurs in the nodes `ns` of a fragment with scope chain `env`, in the list or
    in a nested fragment, and the fragment that contains it has the scope chain `envE`
    (sec-scope-tree items 3 to 5, scope.fragment, scope.each, scope.snippet, scope.await). -/
inductive ScopeIn (st : JsStatic) : Env → List Node → Element → Env → Prop where
  | here {env : Env} {ns : List Node} {e : Element} :
      Node.element e ∈ ns → ScopeIn st env ns e env
  | inElement {env : Env} {ns : List Node} {e e' : Element} {envE : Env} :
      Node.element e' ∈ ns →
      ScopeIn st (contentFrame st e'.form e'.attributes e'.children :: env)
        e'.children e envE → ScopeIn st env ns e envE
  | inIf {env : Env} {ns : List Node} {e : Element} {envE : Env} {b : IfBlock} {br : IfBranch} :
      Node.ifBlock b ∈ ns → br ∈ b.branches →
      ScopeIn st (plainFrame st .fragment [] br.body :: env) br.body e envE → ScopeIn st env ns e envE
  | inElse {env : Env} {ns : List Node} {e : Element} {envE : Env} {b : IfBlock}
      {alt : List Node} : Node.ifBlock b ∈ ns → b.alternate = some alt →
      ScopeIn st (plainFrame st .fragment [] alt :: env) alt e envE → ScopeIn st env ns e envE
  | inEach {env : Env} {ns : List Node} {e : Element} {envE : Env} {b : EachBlock} :
      Node.eachBlock b ∈ ns → ScopeIn st (eachFrame st b :: env) b.body e envE →
      ScopeIn st env ns e envE
  | inEachElse {env : Env} {ns : List Node} {e : Element} {envE : Env} {b : EachBlock}
      {fb : List Node} : Node.eachBlock b ∈ ns → b.fallback = some fb →
      ScopeIn st (plainFrame st .fragment [] fb :: env) fb e envE → ScopeIn st env ns e envE
  | inPending {env : Env} {ns : List Node} {e : Element} {envE : Env} {b : AwaitBlock}
      {p : List Node} : Node.awaitBlock b ∈ ns → b.pending = some p →
      ScopeIn st (plainFrame st .fragment [] p :: env) p e envE → ScopeIn st env ns e envE
  | inThen {env : Env} {ns : List Node} {e : Element} {envE : Env} {b : AwaitBlock}
      {cl : AwaitClause} : Node.awaitBlock b ∈ ns → b.thenClause = some cl →
      ScopeIn st (awaitFrame st .thenValue cl :: env) cl.body e envE → ScopeIn st env ns e envE
  | inCatch {env : Env} {ns : List Node} {e : Element} {envE : Env} {b : AwaitBlock}
      {cl : AwaitClause} : Node.awaitBlock b ∈ ns → b.catchClause = some cl →
      ScopeIn st (awaitFrame st .catchError cl :: env) cl.body e envE → ScopeIn st env ns e envE
  | inKey {env : Env} {ns : List Node} {e : Element} {envE : Env} {b : KeyBlock} :
      Node.keyBlock b ∈ ns → ScopeIn st (plainFrame st .fragment [] b.body :: env) b.body e envE →
      ScopeIn st env ns e envE
  | inSnippet {env : Env} {ns : List Node} {e : Element} {envE : Env} {b : SnippetBlock} :
      Node.snippetBlock b ∈ ns → ScopeIn st (snippetFrame st b :: env) b.body e envE →
      ScopeIn st env ns e envE

theorem scopeIn_mono {st : JsStatic} {env : Env} {l l' : List Node} {e : Element} {a : Env}
    (h : ScopeIn st env l e a) (hs : ∀ x ∈ l, x ∈ l') : ScopeIn st env l' e a := by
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

/-- If the fragment `ns` is visited (as `hd`) followed by the fragments nested in it, an element
    seen in `ns` is a node of one of them, with its scope. -/
theorem seen_visit {st : JsStatic} {env : Env} {anc : List Anc} {ign : List String}
    {ns : List Node} {e : Element} {envE : Env}
    (h : (Node.element e ∈ ns ∧ env = envE) ∨
      ∃ v ∈ visitNodes st env anc ign [] ns, Node.element e ∈ v.nodes ∧ v.env = envE)
    (hd : FragVisit) (hn : hd.nodes = ns ∧ hd.env = env) :
    ∃ v ∈ hd :: visitNodes st env anc ign [] ns, Node.element e ∈ v.nodes ∧ v.env = envE := by
  rcases h with ⟨h, rfl⟩ | ⟨v, hv, h⟩
  · exact ⟨hd, List.mem_cons_self, hn.1 ▸ h, hn.2⟩
  · exact ⟨v, List.mem_cons_of_mem _ hv, h⟩

/-- Every element occurrence of a list of nodes is a node of the list or of a fragment that the
    visit of the list gives (scope.fragment). -/
theorem seen_of_scopeIn {st : JsStatic} {env : Env} {ns : List Node} {e : Element}
    {envE : Env} (h : ScopeIn st env ns e envE) :
    ∀ (anc : List Anc) (ign pend : List String),
      (Node.element e ∈ ns ∧ env = envE) ∨
        ∃ v ∈ visitNodes st env anc ign pend ns, Node.element e ∈ v.nodes ∧ v.env = envE := by
  induction h with
  | here hm => intros; exact .inl ⟨hm, rfl⟩
  | @inElement env ns e e' envE hm _ ih =>
    intro anc ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.element e') rfl ns hm ign pend
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e'
    obtain ⟨v, hv, he⟩ := seen_visit (ih (Anc.element form name (attrNames attrs) :: anc) i [])
      { kind := .children form name (hasSlotAttr attrs), nodes := children
        env := contentFrame st form attrs children :: env
        ancestors := Anc.element form name (attrNames attrs) :: anc, ignores := i } ⟨rfl, rfl⟩
    exact .inr ⟨v, hi _ (by simpa only [visitNode, visitElement] using hv), he⟩
  | @inIf env ns e envE b br hm hb _ ih =>
    intro anc ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.ifBlock b) rfl ns hm ign pend
    obtain ⟨test, body, bsp⟩ := br
    obtain ⟨v, hv, he⟩ := seen_visit (ih (Anc.block .if_ :: anc) i [])
      { kind := .ifBranch, nodes := body, env := plainFrame st .fragment [] body :: env
        ancestors := Anc.block .if_ :: anc, ignores := i } ⟨rfl, rfl⟩
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨branches, alternate, sp⟩ := b
    simp only [visitNode, visitIf]
    refine List.mem_append_left _ (visitBranches_sub st env _ i _ branches hb v ?_)
    simpa only [visitBranch] using hv
  | @inElse env ns e envE b alt hm hb _ ih =>
    intro anc ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.ifBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := seen_visit (ih (Anc.block .if_ :: anc) i [])
      { kind := .ifElse, nodes := alt, env := plainFrame st .fragment [] alt :: env
        ancestors := Anc.block .if_ :: anc, ignores := i } ⟨rfl, rfl⟩
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨branches, alternate, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitIf, visitElse]
    exact List.mem_append_right _ hv
  | @inEach env ns e envE b hm _ ih =>
    intro anc ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.eachBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := seen_visit (ih (Anc.block .each :: anc) i [])
      { kind := .eachBody b.key.isSome (b.body.filter nodeSignificant).length
        nodes := b.body, env := eachFrame st b :: env
        ancestors := Anc.block .each :: anc, ignores := i } ⟨rfl, rfl⟩
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    simp only [visitNode, visitEach]
    exact List.mem_append_left _ hv
  | @inEachElse env ns e envE b fb hm hb _ ih =>
    intro anc ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.eachBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := seen_visit (ih (Anc.block .each :: anc) i [])
      { kind := .eachElse b.key.isSome (b.body.filter nodeSignificant).length
        nodes := fb, env := plainFrame st .fragment [] fb :: env
        ancestors := Anc.block .each :: anc, ignores := i } ⟨rfl, rfl⟩
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitEach, visitEachElse]
    exact List.mem_append_right _ hv
  | @inPending env ns e envE b p hm hb _ ih =>
    intro anc ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.awaitBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := seen_visit (ih (Anc.block .await :: anc) i [])
      { kind := .awaitPending, nodes := p, env := plainFrame st .fragment [] p :: env
        ancestors := Anc.block .await :: anc, ignores := i } ⟨rfl, rfl⟩
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitAwait, visitPending]
    exact List.mem_append_left _ (List.mem_append_left _ hv)
  | @inThen env ns e envE b cl hm hb _ ih =>
    intro anc ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.awaitBlock b) rfl ns hm ign pend
    obtain ⟨pat, body, inOpen, csp⟩ := cl
    obtain ⟨v, hv, he⟩ :=
      seen_visit (ih (Anc.block .await :: anc) i [])
        { kind := .awaitThen, nodes := body
          env := awaitFrame st .thenValue ⟨pat, body, inOpen, csp⟩ :: env
          ancestors := Anc.block .await :: anc, ignores := i } ⟨rfl, rfl⟩
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitAwait, visitClause]
    exact List.mem_append_left _ (List.mem_append_right _ hv)
  | @inCatch env ns e envE b cl hm hb _ ih =>
    intro anc ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.awaitBlock b) rfl ns hm ign pend
    obtain ⟨pat, body, inOpen, csp⟩ := cl
    obtain ⟨v, hv, he⟩ :=
      seen_visit (ih (Anc.block .await :: anc) i [])
        { kind := .awaitCatch, nodes := body
          env := awaitFrame st .catchError ⟨pat, body, inOpen, csp⟩ :: env
          ancestors := Anc.block .await :: anc, ignores := i } ⟨rfl, rfl⟩
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitAwait, visitClause]
    exact List.mem_append_right _ hv
  | @inKey env ns e envE b hm _ ih =>
    intro anc ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.keyBlock b) rfl ns hm ign pend
    obtain ⟨expr, body, sp⟩ := b
    obtain ⟨v, hv, he⟩ := seen_visit (ih (Anc.block .key :: anc) i [])
      { kind := .keyBody, nodes := body, env := plainFrame st .fragment [] body :: env
        ancestors := Anc.block .key :: anc, ignores := i } ⟨rfl, rfl⟩
    exact .inr ⟨v, hi _ (by simpa only [visitNode, visitKey] using hv), he⟩
  | @inSnippet env ns e envE b hm _ ih =>
    intro anc ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.snippetBlock b) rfl ns hm ign pend
    obtain ⟨name, tps, params, body, sp⟩ := b
    obtain ⟨v, hv, he⟩ := seen_visit (ih (Anc.block .snippet :: anc) i [])
      { kind := .snippetBody, nodes := body
        env := snippetFrame st ⟨name, tps, params, body, sp⟩ :: env
        ancestors := Anc.block .snippet :: anc, ignores := i } ⟨rfl, rfl⟩
    exact .inr ⟨v, hi _ (by simpa only [visitNode, visitSnippet] using hv), he⟩

/-- Every element node of the fragment `v` occurs in the nodes `ns` (in the scope `env`), in
    the scope of `v`
    (scope.fragment). -/
def Within (st : JsStatic) (env : Env) (ns : List Node) (v : FragVisit) : Prop :=
  ∀ e, Node.element e ∈ v.nodes → ScopeIn st env ns e v.env

theorem within_mono {st : JsStatic} {env : Env} {l l' : List Node} {v : FragVisit}
    (h : Within st env l v) (hs : ∀ x ∈ l, x ∈ l') : Within st env l' v := by
  intro e he
  exact scopeIn_mono (h e he) hs

theorem within_self {st : JsStatic} {v : FragVisit} {ns : List Node} (h : v.nodes = ns) :
    Within st v.env ns v := fun _ he => .here (h ▸ he)

/-- Every element node of a fragment that the visit lists occurs in the template (the converse of
    `seen_of_scopeIn`). -/
theorem within_of_visit (st : JsStatic) (env : Env) (anc : List Anc) (ign pend : List String)
    (ns : List Node) : ∀ v ∈ visitNodes st env anc ign pend ns, Within st env ns v := by
  refine visitNodes.induct st
    (motive_1 := fun env anc ign n => ∀ v ∈ visitNode st env anc ign n, Within st env [n] v)
    (motive_2 := fun env anc ign b => ∀ v ∈ visitSnippet st env anc ign b,
      Within st env [.snippetBlock b] v)
    (motive_3 := fun env anc ign pend ns => ∀ v ∈ visitNodes st env anc ign pend ns,
      Within st env ns v)
    (motive_4 := fun env anc ign b => ∀ v ∈ visitKey st env anc ign b,
      Within st env [.keyBlock b] v)
    (motive_5 := fun env anc ign b => ∀ v ∈ visitAwait st env anc ign b,
      Within st env [.awaitBlock b] v)
    (motive_6 := fun env anc ign form kind cl =>
      ∀ v ∈ visitClause st env anc ign form kind cl, ∃ cl', cl = some cl' ∧ Within st (awaitFrame st form cl' :: env) cl'.body v)
    (motive_7 := fun env anc ign p => ∀ v ∈ visitPending st env anc ign p,
      ∃ body, p = some body ∧ Within st (plainFrame st .fragment [] body :: env) body v)
    (motive_8 := fun env anc ign b => ∀ v ∈ visitEach st env anc ign b,
      Within st env [.eachBlock b] v)
    (motive_9 := fun env anc ign keyed size p => ∀ v ∈ visitEachElse st env anc ign keyed size p,
      ∃ body, p = some body ∧ Within st (plainFrame st .fragment [] body :: env) body v)
    (motive_10 := fun env anc ign b => ∀ v ∈ visitIf st env anc ign b,
      Within st env [.ifBlock b] v)
    (motive_11 := fun env anc ign p => ∀ v ∈ visitElse st env anc ign p,
      ∃ body, p = some body ∧ Within st (plainFrame st .fragment [] body :: env) body v)
    (motive_12 := fun env anc ign bs => ∀ v ∈ visitBranches st env anc ign bs,
      ∃ br ∈ bs, Within st (plainFrame st .fragment [] br.body :: env) br.body v)
    (motive_13 := fun env anc ign br => ∀ v ∈ visitBranch st env anc ign br,
      Within st (plainFrame st .fragment [] br.body :: env) br.body v)
    (motive_14 := fun env anc ign e => ∀ v ∈ visitElement st env anc ign e,
      Within st env [.element e] v)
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
    intro e he
    have ha : ScopeIn st (contentFrame st form attrs children :: env) children
        e v.env := by
      rcases hv with rfl | hv
      · exact .here he
      · exact ih v hv e he
    exact .inElement (e' := ⟨form, name, nsp, attrs, children, ending, sp⟩)
      List.mem_cons_self ha
  -- visitBranch
  · intro env anc ign test body sp
    intros; rename_i ih v hv
    simp only [visitBranch, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact within_self rfl
    · exact ih v hv
  -- visitIf
  · intro env anc ign branches alternate sp ih1 ih2 v hv
    simp only [visitIf, List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨br, hbr, hf⟩ := ih1 v hv
      intro e he
      have ha := hf e he
      exact .inIf (b := ⟨branches, alternate, sp⟩) List.mem_cons_self hbr ha
    · obtain ⟨body, hb, hf⟩ := ih2 v hv
      intro e he
      have ha := hf e he
      exact .inElse (b := ⟨branches, alternate, sp⟩) List.mem_cons_self hb ha
  -- visitEach
  · intro env anc ign expr ctx idx key body fallback sp
    intros; rename_i ih1 ih2 v hv
    simp only [visitEach, List.mem_append, List.mem_cons] at hv
    rcases hv with (rfl | hv) | hv
    · intro e he
      exact .inEach (b := ⟨expr, ctx, idx, key, body, fallback, sp⟩)
        List.mem_cons_self (.here he)
    · intro e he
      have ha := ih1 v hv e he
      exact .inEach (b := ⟨expr, ctx, idx, key, body, fallback, sp⟩) List.mem_cons_self ha
    · obtain ⟨fb, hb, hf⟩ := ih2 v hv
      intro e he
      have ha := hf e he
      exact .inEachElse (b := ⟨expr, ctx, idx, key, body, fallback, sp⟩)
        List.mem_cons_self hb ha
  -- visitAwait
  · intro env anc ign expr pending th ca sp
    intros; rename_i ih1 ih2 ih3 v hv
    simp only [visitAwait, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · obtain ⟨p, hp, hf⟩ := ih1 v hv
      intro e he
      have ha := hf e he
      exact .inPending (b := ⟨expr, pending, th, ca, sp⟩) List.mem_cons_self hp ha
    · obtain ⟨cl, hc, hf⟩ := ih2 v hv
      intro e he
      have ha := hf e he
      exact .inThen (b := ⟨expr, pending, th, ca, sp⟩) List.mem_cons_self hc ha
    · obtain ⟨cl, hc, hf⟩ := ih3 v hv
      intro e he
      have ha := hf e he
      exact .inCatch (b := ⟨expr, pending, th, ca, sp⟩) List.mem_cons_self hc ha
  -- visitKey
  · intro env anc ign expr body sp
    intros; rename_i ih v hv
    simp only [visitKey, List.mem_cons] at hv
    rcases hv with rfl | hv
    · intro e he
      exact .inKey (b := ⟨expr, body, sp⟩) List.mem_cons_self (.here he)
    · intro e he
      have ha := ih v hv e he
      exact .inKey (b := ⟨expr, body, sp⟩) List.mem_cons_self ha
  -- visitSnippet
  · intro env anc ign name tps params body sp
    intros; rename_i ih v hv
    simp only [visitSnippet, List.mem_cons] at hv
    rcases hv with rfl | hv
    · intro e he
      exact .inSnippet (b := ⟨name, tps, params, body, sp⟩) List.mem_cons_self (.here he)
    · intro e he
      have ha := ih v hv e he
      exact .inSnippet (b := ⟨name, tps, params, body, sp⟩) List.mem_cons_self ha
  -- visitNodes
  · intro env anc ign pend v hv; simp [visitNodes] at hv
  · intro env anc ign pend ns cm ih v hv
    simp only [visitNodes] at hv
    exact within_mono (ih v hv) (fun x hx => List.mem_cons_of_mem _ hx)
  · intro env anc ign pend ns t ih v hv
    simp only [visitNodes] at hv
    exact within_mono (ih v hv) (fun x hx => List.mem_cons_of_mem _ hx)
  · intro env anc ign pend n ns h1 h2 ih1 ih2 v hv
    have hv' : v ∈ visitNode st env anc (ign ++ pend) n ++ visitNodes st env anc ign [] ns := by
      cases n with
      | comment cm => exact (h1 cm rfl).elim
      | text t => exact (h2 t rfl).elim
      | _ => simpa [visitNodes] using hv
    simp only [List.mem_append] at hv'
    rcases hv' with hv | hv
    · exact within_mono (ih1 v hv) (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self)
    · exact within_mono (ih2 v hv) (fun x hx => List.mem_cons_of_mem _ hx)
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
    · exact ⟨body, rfl, within_self rfl⟩
    · exact ⟨body, rfl, ih v hv⟩
  -- visitEachElse
  · intro env anc ign keyed size v hv; simp [visitEachElse] at hv
  · intro env anc ign keyed size body
    intros; rename_i ih v hv
    simp only [visitEachElse, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨body, rfl, within_self rfl⟩
    · exact ⟨body, rfl, ih v hv⟩
  -- visitElse
  · intro env anc ign v hv; simp [visitElse] at hv
  · intro env anc ign body
    intros; rename_i ih v hv
    simp only [visitElse, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨body, rfl, within_self rfl⟩
    · exact ⟨body, rfl, ih v hv⟩
  -- visitClause
  · intro env anc ign form kind v hv; simp [visitClause] at hv
  · intro env anc ign form kind pat body inOpen sp
    intros; rename_i ih v hv
    simp only [visitClause, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨⟨pat, body, inOpen, sp⟩, rfl, within_self rfl⟩
    · exact ⟨⟨pat, body, inOpen, sp⟩, rfl, ih v hv⟩

/-- The scope of the element `e` of the template of `c` is `env`: `e` occurs in the template, at any
    depth, in a fragment with this scope (sec-scoping, sec-scope-tree). -/
def ElementScope (st : JsStatic) (c : Component) (e : Element) (env : Env) : Prop :=
  ScopeIn st (rootEnv st c) c.fragment e env

/-- **The scope that the model gives an element is that of the structure of the template**
    (use.name.scope, "the scope of the host element"). -/
theorem elementScope_iff (st : JsStatic) (c : Component) (e : Element) (env : Env) :
    (∃ v ∈ fragVisits st c, Node.element e ∈ v.nodes ∧ v.env = env) ↔ ElementScope st c e env := by
  constructor
  · rintro ⟨v, hv, he, rfl⟩
    simp only [fragVisits, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact .here he
    · exact within_of_visit st _ _ _ _ _ v hv e he
  · intro h
    simp only [fragVisits]
    exact seen_visit (seen_of_scopeIn h [] [] []) _ ⟨rfl, rfl⟩

end SvelteStatic.Pkg14ElementDirectives01
