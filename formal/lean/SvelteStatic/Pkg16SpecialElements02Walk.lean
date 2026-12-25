/-
  Annex D.3 (SvelteStatic), package 16-special-elements-02: the elements that the rules of `check`
  see, each with its ancestors.

  Whether an element named `title` is a title element depends on its ancestors
  (sec-svelte-head-title). `Placed c e a` says that `e` occurs in the template of `c` below the
  ancestors `a`; it is defined on the structure of the template (`ElemIn`, A11yComplete.lean) and
  does not mention the walk of the model. `mem_fragVisits_iff` proves that the walk (`fragVisits`)
  gives exactly these pairs. (The theorem of the same name of package 15-components-02 is about the
  elements without their ancestors.)
-/
import SvelteStatic.RowsConstRef

namespace SvelteStatic.Pkg16SpecialElements02

open SvelteCore SvelteStatic.A11y SvelteStatic.Rows

/-- The element `e` occurs in the template of `c`, at any depth, and the elements and blocks around
    it are `a`, innermost first (sec-fragments, sec-svelte-head-title). -/
def Placed (c : Component) (e : Element) (a : List Anc) : Prop := ElemIn [] c.fragment e a

/-- The visited fragment `v` has the element `e` as a node and the ancestors `a`
    (sec-fragments). -/
def Holds (v : FragVisit) (e : Element) (a : List Anc) : Prop :=
  Node.element e ∈ v.nodes ∧ v.ancestors = a

/-- An element node of a list, which has the ancestors of the list, or an element node of a
    fragment nested in the list, with the ancestors of that fragment. -/
def Seen (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) (ns : List Node)
    (e : Element) (a : List Anc) : Prop :=
  (Node.element e ∈ ns ∧ a = anc) ∨ ∃ v ∈ visitNodes st env anc ign [] ns, Holds v e a

/-- If the fragment `ns` is visited (as `hd`) followed by the fragments nested in it, an element
    seen in `ns` is a node of one of them. -/
theorem seen_visit {st : JsStatic} {env : Env} {anc : List Anc} {ign : List String}
    {ns : List Node} {e : Element} {a : List Anc} (h : Seen st env anc ign ns e a) (hd : FragVisit)
    (hn : hd.nodes = ns) (ha : hd.ancestors = anc) :
    ∃ v ∈ hd :: visitNodes st env anc ign [] ns, Holds v e a := by
  rcases h with ⟨h, rfl⟩ | ⟨v, hv, h⟩
  · exact ⟨hd, List.mem_cons_self, hn ▸ h, ha⟩
  · exact ⟨v, List.mem_cons_of_mem _ hv, h⟩

/-- Every element occurrence of a list of nodes is a node of the list or of a fragment that the
    visit of the list gives (scope.fragment). -/
theorem seen_of_elemIn (st : JsStatic) {anc : List Anc} {ns : List Node} {e : Element}
    {ancE : List Anc} (h : ElemIn anc ns e ancE) :
    ∀ (env : Env) (ign pend : List String),
      (Node.element e ∈ ns ∧ ancE = anc) ∨ ∃ v ∈ visitNodes st env anc ign pend ns, Holds v e ancE := by
  induction h with
  | here hm => intros; exact .inl ⟨hm, rfl⟩
  | @inElement anc ns e e' ancE hm _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.element e') rfl ns hm ign pend
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e'
    obtain ⟨v, hv, he⟩ := seen_visit (ih (contentFrame st form attrs children :: env) i [])
      { kind := .children form name (hasSlotAttr attrs), nodes := children
        env := contentFrame st form attrs children :: env
        ancestors := Anc.element form name (attrNames attrs) :: anc, ignores := i } rfl rfl
    exact .inr ⟨v, hi _ (by simpa only [visitNode, visitElement] using hv), he⟩
  | @inIf anc ns e ancE b br hm hb _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.ifBlock b) rfl ns hm ign pend
    obtain ⟨test, body, bsp⟩ := br
    obtain ⟨v, hv, he⟩ := seen_visit (ih (plainFrame st .fragment [] body :: env) i [])
      { kind := .ifBranch, nodes := body, env := plainFrame st .fragment [] body :: env
        ancestors := Anc.block .if_ :: anc, ignores := i } rfl rfl
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨branches, alternate, sp⟩ := b
    simp only [visitNode, visitIf]
    refine List.mem_append_left _ (visitBranches_sub st env _ i _ branches hb v ?_)
    simpa only [visitBranch] using hv
  | @inElse anc ns e ancE b alt hm hb _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.ifBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := seen_visit (ih (plainFrame st .fragment [] alt :: env) i [])
      { kind := .ifElse, nodes := alt, env := plainFrame st .fragment [] alt :: env
        ancestors := Anc.block .if_ :: anc, ignores := i } rfl rfl
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨branches, alternate, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitIf, visitElse]
    exact List.mem_append_right _ hv
  | @inEach anc ns e ancE b hm _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.eachBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := seen_visit (ih (eachFrame st b :: env) i [])
      { kind := .eachBody b.key.isSome (b.body.filter nodeSignificant).length
        nodes := b.body, env := eachFrame st b :: env
        ancestors := Anc.block .each :: anc, ignores := i } rfl rfl
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    simp only [visitNode, visitEach]
    exact List.mem_append_left _ hv
  | @inEachElse anc ns e ancE b fb hm hb _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.eachBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := seen_visit (ih (plainFrame st .fragment [] fb :: env) i [])
      { kind := .eachElse b.key.isSome (b.body.filter nodeSignificant).length
        nodes := fb, env := plainFrame st .fragment [] fb :: env
        ancestors := Anc.block .each :: anc, ignores := i } rfl rfl
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitEach, visitEachElse]
    exact List.mem_append_right _ hv
  | @inPending anc ns e ancE b p hm hb _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.awaitBlock b) rfl ns hm ign pend
    obtain ⟨v, hv, he⟩ := seen_visit (ih (plainFrame st .fragment [] p :: env) i [])
      { kind := .awaitPending, nodes := p, env := plainFrame st .fragment [] p :: env
        ancestors := Anc.block .await :: anc, ignores := i } rfl rfl
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitAwait, visitPending]
    exact List.mem_append_left _ (List.mem_append_left _ hv)
  | @inThen anc ns e ancE b cl hm hb _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.awaitBlock b) rfl ns hm ign pend
    obtain ⟨pat, body, inOpen, csp⟩ := cl
    obtain ⟨v, hv, he⟩ :=
      seen_visit (ih (awaitFrame st .thenValue ⟨pat, body, inOpen, csp⟩ :: env) i [])
        { kind := .awaitThen, nodes := body
          env := awaitFrame st .thenValue ⟨pat, body, inOpen, csp⟩ :: env
          ancestors := Anc.block .await :: anc, ignores := i } rfl rfl
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitAwait, visitClause]
    exact List.mem_append_left _ (List.mem_append_right _ hv)
  | @inCatch anc ns e ancE b cl hm hb _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.awaitBlock b) rfl ns hm ign pend
    obtain ⟨pat, body, inOpen, csp⟩ := cl
    obtain ⟨v, hv, he⟩ :=
      seen_visit (ih (awaitFrame st .catchError ⟨pat, body, inOpen, csp⟩ :: env) i [])
        { kind := .awaitCatch, nodes := body
          env := awaitFrame st .catchError ⟨pat, body, inOpen, csp⟩ :: env
          ancestors := Anc.block .await :: anc, ignores := i } rfl rfl
    refine .inr ⟨v, hi _ ?_, he⟩
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitAwait, visitClause]
    exact List.mem_append_right _ hv
  | @inKey anc ns e ancE b hm _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.keyBlock b) rfl ns hm ign pend
    obtain ⟨expr, body, sp⟩ := b
    obtain ⟨v, hv, he⟩ := seen_visit (ih (plainFrame st .fragment [] body :: env) i [])
      { kind := .keyBody, nodes := body, env := plainFrame st .fragment [] body :: env
        ancestors := Anc.block .key :: anc, ignores := i } rfl rfl
    exact .inr ⟨v, hi _ (by simpa only [visitNode, visitKey] using hv), he⟩
  | @inSnippet anc ns e ancE b hm _ ih =>
    intro env ign pend
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc (.snippetBlock b) rfl ns hm ign pend
    obtain ⟨name, tps, params, body, sp⟩ := b
    obtain ⟨v, hv, he⟩ := seen_visit (ih (snippetFrame st ⟨name, tps, params, body, sp⟩ :: env) i [])
      { kind := .snippetBody, nodes := body
        env := snippetFrame st ⟨name, tps, params, body, sp⟩ :: env
        ancestors := Anc.block .snippet :: anc, ignores := i } rfl rfl
    exact .inr ⟨v, hi _ (by simpa only [visitNode, visitSnippet] using hv), he⟩

/-- Every element node of the fragment `v` occurs in the nodes `ns` (whose ancestors are `anc`). -/
def Within (anc : List Anc) (ns : List Node) (v : FragVisit) : Prop :=
  ∀ e, Node.element e ∈ v.nodes → ElemIn anc ns e v.ancestors

theorem within_mono {anc : List Anc} {l l' : List Node} {v : FragVisit}
    (h : Within anc l v) (hs : ∀ x ∈ l, x ∈ l') : Within anc l' v := by
  intro e he
  exact elemIn_mono (h e he) hs

theorem within_self {anc : List Anc} {v : FragVisit} {ns : List Node} (h : v.nodes = ns)
    (ha : v.ancestors = anc) : Within anc ns v := fun _ he => ha ▸ .here (h ▸ he)

/-- Every element node of a fragment that the visit lists occurs in the template (the converse of
    `seen_of_elemIn`). -/
theorem within_of_visit (st : JsStatic) (env : Env) (anc : List Anc) (ign pend : List String)
    (ns : List Node) : ∀ v ∈ visitNodes st env anc ign pend ns, Within anc ns v := by
  refine visitNodes.induct st
    (motive_1 := fun env anc ign n => ∀ v ∈ visitNode st env anc ign n, Within anc [n] v)
    (motive_2 := fun env anc ign b => ∀ v ∈ visitSnippet st env anc ign b,
      Within anc [.snippetBlock b] v)
    (motive_3 := fun env anc ign pend ns => ∀ v ∈ visitNodes st env anc ign pend ns,
      Within anc ns v)
    (motive_4 := fun env anc ign b => ∀ v ∈ visitKey st env anc ign b,
      Within anc [.keyBlock b] v)
    (motive_5 := fun env anc ign b => ∀ v ∈ visitAwait st env anc ign b,
      Within anc [.awaitBlock b] v)
    (motive_6 := fun env anc ign form kind cl =>
      ∀ v ∈ visitClause st env anc ign form kind cl, ∃ cl', cl = some cl' ∧ Within anc cl'.body v)
    (motive_7 := fun env anc ign p => ∀ v ∈ visitPending st env anc ign p,
      ∃ body, p = some body ∧ Within anc body v)
    (motive_8 := fun env anc ign b => ∀ v ∈ visitEach st env anc ign b,
      Within anc [.eachBlock b] v)
    (motive_9 := fun env anc ign keyed size p => ∀ v ∈ visitEachElse st env anc ign keyed size p,
      ∃ body, p = some body ∧ Within anc body v)
    (motive_10 := fun env anc ign b => ∀ v ∈ visitIf st env anc ign b,
      Within anc [.ifBlock b] v)
    (motive_11 := fun env anc ign p => ∀ v ∈ visitElse st env anc ign p,
      ∃ body, p = some body ∧ Within anc body v)
    (motive_12 := fun env anc ign bs => ∀ v ∈ visitBranches st env anc ign bs,
      ∃ br ∈ bs, Within anc br.body v)
    (motive_13 := fun env anc ign br => ∀ v ∈ visitBranch st env anc ign br,
      Within anc br.body v)
    (motive_14 := fun env anc ign e => ∀ v ∈ visitElement st env anc ign e,
      Within anc [.element e] v)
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
    have h : ElemIn (Anc.element form name (attrNames attrs) :: anc) children e v.ancestors := by
      rcases hv with rfl | hv
      · exact .here he
      · exact ih v hv e he
    exact .inElement (e' := ⟨form, name, nsp, attrs, children, ending, sp⟩)
      List.mem_cons_self h
  -- visitBranch
  · intro env anc ign test body sp
    intros; rename_i ih v hv
    simp only [visitBranch, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact within_self rfl rfl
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
    · exact ⟨body, rfl, within_self rfl rfl⟩
    · exact ⟨body, rfl, ih v hv⟩
  -- visitEachElse
  · intro env anc ign keyed size v hv; simp [visitEachElse] at hv
  · intro env anc ign keyed size body
    intros; rename_i ih v hv
    simp only [visitEachElse, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨body, rfl, within_self rfl rfl⟩
    · exact ⟨body, rfl, ih v hv⟩
  -- visitElse
  · intro env anc ign v hv; simp [visitElse] at hv
  · intro env anc ign body
    intros; rename_i ih v hv
    simp only [visitElse, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨body, rfl, within_self rfl rfl⟩
    · exact ⟨body, rfl, ih v hv⟩
  -- visitClause
  · intro env anc ign form kind v hv; simp [visitClause] at hv
  · intro env anc ign form kind pat body inOpen sp
    intros; rename_i ih v hv
    simp only [visitClause, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨⟨pat, body, inOpen, sp⟩, rfl, within_self rfl rfl⟩
    · exact ⟨⟨pat, body, inOpen, sp⟩, rfl, ih v hv⟩

/-- **The elements that the rules see, with their ancestors** (sec-fragments,
    sec-svelte-head-title): a fragment that the walk of the model visits holds the element `e` and
    has the ancestors `a` exactly when `e` occurs in the template below the ancestors `a`,
    innermost first. The right side is defined on the structure of the template. -/
theorem mem_fragVisits_iff (st : JsStatic) (c : Component) (e : Element) (a : List Anc) :
    (∃ v ∈ fragVisits st c, Holds v e a) ↔ Placed c e a := by
  constructor
  · rintro ⟨v, hv, he, rfl⟩
    simp only [fragVisits, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact .here he
    · exact within_of_visit st _ _ _ _ _ v hv e he
  · intro h
    simp only [fragVisits]
    exact seen_visit (seen_of_elemIn st h (rootEnv st c) [] []) _ rfl rfl

end SvelteStatic.Pkg16SpecialElements02
