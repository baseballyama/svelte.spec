/-
  Annex D.3 (SvelteStatic), package 03-scoping-01: the scope tree of the template, stated on the
  structure of the template and not on the walk of the model (sec-scope-tree,
  sec-template-declarations).

  * `Opens st n fr ns`: the node `n` opens a nested fragment with the nodes `ns`, whose own scope
    declares the bindings of the frame `fr`: one constructor for each construct of
    sec-template-declarations.
  * `Scoped`, `Child`, `Below`: a fragment with its scope chain; the fragments nested directly and
    at any depth in another one. A nested fragment has a scope of its own, whose parent is the
    scope of the fragment that contains the construct (scope.fragment).
  * `InTemplate st c F`: `F` is the root fragment of `c` or nested in it.
  * `Tag st n e fr?`: the expression, pattern or parameter list `e` stands in a tag of the node
    `n`; it is evaluated in the scope in which the node occurs (`none`) or in the scope `fr` that
    the construct creates (`some fr`): the "evaluated in" clauses of scope.each, scope.await and
    scope.snippet.
  * `RefAt syn st F env n sp`: a reference `n` at `sp` stands directly in the fragment `F`, and
    `env` is the scope of the reference (sec-resolvebinding).

  `fragVisits_iff` and `template_references` prove that the definitions that `check` runs
  (`fragVisits`, `refOccs`) compute exactly these relations.
-/
import SvelteStatic.Pkg15Components02Walk
import SvelteStatic.Theorems

namespace SvelteStatic.Pkg03Scoping01

open SvelteCore SvelteStatic.Rows SvelteStatic.A11y

/-! ## The nested fragments of a node -/

/-- `Opens st n fr ns`: the node `n` contains the fragment `ns`, whose own scope declares the
    bindings of `fr` (scope.fragment: "the children of an element or component, and every branch
    of a block"; scope.each, scope.await and scope.snippet for the bindings; the bindings of
    `let:` directives are those of Annex B). -/
inductive Opens (st : JsStatic) : Node → Frame → List Node → Prop
  | element (e : Element) :
      Opens st (.element e) (contentFrame st e.form e.attributes e.children)
        e.children
  | ifBranch (b : IfBlock) (br : IfBranch) : br ∈ b.branches →
      Opens st (.ifBlock b) (plainFrame st .fragment [] br.body) br.body
  | ifElse (b : IfBlock) (ns : List Node) : b.alternate = some ns →
      Opens st (.ifBlock b) (plainFrame st .fragment [] ns) ns
  | eachBody (b : EachBlock) : Opens st (.eachBlock b) (eachFrame st b) b.body
  | eachElse (b : EachBlock) (ns : List Node) : b.fallback = some ns →
      Opens st (.eachBlock b) (plainFrame st .fragment [] ns) ns
  | awaitPending (b : AwaitBlock) (ns : List Node) : b.pending = some ns →
      Opens st (.awaitBlock b) (plainFrame st .fragment [] ns) ns
  | awaitThen (b : AwaitBlock) (cl : AwaitClause) : b.thenClause = some cl →
      Opens st (.awaitBlock b) (awaitFrame st .thenValue cl) cl.body
  | awaitCatch (b : AwaitBlock) (cl : AwaitClause) : b.catchClause = some cl →
      Opens st (.awaitBlock b) (awaitFrame st .catchError cl) cl.body
  | key (b : KeyBlock) : Opens st (.keyBlock b) (plainFrame st .fragment [] b.body) b.body
  | snippet (b : SnippetBlock) : Opens st (.snippetBlock b) (snippetFrame st b) b.body

/-- A fragment with the scope chain of its own scope, innermost first (scope.fragment). -/
structure Scoped where
  env : Env
  nodes : List Node

/-- `G` is a fragment nested directly in `F`: a node of `F` opens it, and the parent of its scope
    is the scope of `F` (scope.fragment). -/
def Child (st : JsStatic) (F G : Scoped) : Prop :=
  ∃ n ∈ F.nodes, ∃ fr ns, Opens st n fr ns ∧ G = ⟨fr :: F.env, ns⟩

/-- `G` is `F` or is nested in `F` at any depth (scope.fragment: "in that fragment, including its
    nested fragments"). -/
inductive Below (st : JsStatic) : Scoped → Scoped → Prop
  | refl (F : Scoped) : Below st F F
  | step {F G H : Scoped} : Child st F G → Below st G H → Below st F H

/-- The root fragment in the template scope, whose parents are the instance scope and the module
    scope (sec-scope-tree items 1-3). -/
def rootScoped (st : JsStatic) (c : Component) : Scoped := ⟨rootEnv st c, c.fragment⟩

/-- `F` is a fragment of the template of `c` with its scope chain (scope.fragment). -/
def InTemplate (st : JsStatic) (c : Component) (F : Scoped) : Prop := Below st (rootScoped st c) F

theorem Below.trans {st : JsStatic} {F G H : Scoped} (h₁ : Below st F G) (h₂ : Below st G H) :
    Below st F H := by
  induction h₁ with
  | refl => exact h₂
  | step hc _ ih => exact .step hc (ih h₂)

theorem Below.child {st : JsStatic} {F G H : Scoped} (h₁ : Below st F G) (h₂ : Child st G H) :
    Below st F H := h₁.trans (.step h₂ (.refl _))

/-- Induction on the fragments below `F` from the outside to the inside. -/
theorem Below.snoc_ind {st : JsStatic} {F : Scoped} {P : Scoped → Prop} (h0 : P F)
    (hs : ∀ G H, Below st F G → P G → Child st G H → P H) :
    ∀ {G}, Below st F G → P G := by
  have key : ∀ {A G}, Below st A G → Below st F A → P A → P G := by
    intro A G h
    induction h with
    | refl => exact fun _ hp => hp
    | step hc _ ih => exact fun hb hp => ih (hb.child hc) (hs _ _ hb hp hc)
  exact fun {_} h => key h (.refl _) h0

theorem inTemplate_root (st : JsStatic) (c : Component) : InTemplate st c (rootScoped st c) :=
  .refl _

theorem InTemplate.opens {st : JsStatic} {c : Component} {F : Scoped} (h : InTemplate st c F)
    {n : Node} (hn : n ∈ F.nodes) {fr : Frame} {ns : List Node} (ho : Opens st n fr ns) :
    InTemplate st c ⟨fr :: F.env, ns⟩ := Below.child h ⟨n, hn, fr, ns, ho, rfl⟩

/-- The scope chain of a nested fragment passes through the scope of the fragment around it. -/
theorem Below.suffix {st : JsStatic} {F G : Scoped} (h : Below st F G) :
    ∃ pre, G.env = pre ++ F.env := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | step hc _ ih =>
    obtain ⟨n, _, fr, ns, _, rfl⟩ := hc
    obtain ⟨pre, he⟩ := ih
    exact ⟨pre ++ [fr], by simp [he]⟩

/-! ## The walk of the model lists exactly these fragments -/

/-- The fragment of a visit of the model, with its scope chain. -/
def scopedOf (v : FragVisit) : Scoped := ⟨v.env, v.nodes⟩

/-- `v` is a fragment opened by `n` in the scope `env`, or nested in one. -/
def FromNode (st : JsStatic) (env : Env) (n : Node) (v : FragVisit) : Prop :=
  ∃ fr ns, Opens st n fr ns ∧ Below st ⟨fr :: env, ns⟩ (scopedOf v)

/-- `v` is nested in the fragment `ns` with the scope chain `env`. -/
def FromNodes (st : JsStatic) (env : Env) (ns : List Node) (v : FragVisit) : Prop :=
  ∃ n ∈ ns, FromNode st env n v

theorem below_of_fromNodes {st : JsStatic} {env : Env} {ns : List Node} {v : FragVisit}
    (h : FromNodes st env ns v) : Below st ⟨env, ns⟩ (scopedOf v) := by
  obtain ⟨n, hn, fr, ns', ho, hb⟩ := h
  exact .step ⟨n, hn, fr, ns', ho, rfl⟩ hb

theorem below_cons {st : JsStatic} {env : Env} {ns : List Node} {hd v : FragVisit}
    {l : List FragVisit} (hd' : scopedOf hd = ⟨env, ns⟩) (hv : v ∈ hd :: l)
    (ih : ∀ v ∈ l, FromNodes st env ns v) : Below st ⟨env, ns⟩ (scopedOf v) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · rw [hd']; exact .refl _
  · exact below_of_fromNodes (ih v hv)

/-- Every fragment that the visit of a list of nodes gives is nested in the list, with the scope
    chain of the structure (one direction of `fragVisits_iff`). -/
theorem fromNodes_of_visit (st : JsStatic) (env : Env) (anc : List Anc) (ign pend : List String)
    (ns : List Node) : ∀ v ∈ visitNodes st env anc ign pend ns, FromNodes st env ns v := by
  refine visitNodes.induct st
    (motive_1 := fun env anc ign n => ∀ v ∈ visitNode st env anc ign n, FromNode st env n v)
    (motive_2 := fun env anc ign b => ∀ v ∈ visitSnippet st env anc ign b,
      FromNode st env (.snippetBlock b) v)
    (motive_3 := fun env anc ign pend ns => ∀ v ∈ visitNodes st env anc ign pend ns,
      FromNodes st env ns v)
    (motive_4 := fun env anc ign b => ∀ v ∈ visitKey st env anc ign b,
      FromNode st env (.keyBlock b) v)
    (motive_5 := fun env anc ign b => ∀ v ∈ visitAwait st env anc ign b,
      FromNode st env (.awaitBlock b) v)
    (motive_6 := fun env anc ign form kind cl =>
      ∀ v ∈ visitClause st env anc ign form kind cl, ∃ cl', cl = some cl' ∧
        Below st ⟨awaitFrame st form cl' :: env, cl'.body⟩ (scopedOf v))
    (motive_7 := fun env anc ign p => ∀ v ∈ visitPending st env anc ign p,
      ∃ body, p = some body ∧
        Below st ⟨plainFrame st .fragment [] body :: env, body⟩ (scopedOf v))
    (motive_8 := fun env anc ign b => ∀ v ∈ visitEach st env anc ign b,
      FromNode st env (.eachBlock b) v)
    (motive_9 := fun env anc ign keyed size p => ∀ v ∈ visitEachElse st env anc ign keyed size p,
      ∃ body, p = some body ∧
        Below st ⟨plainFrame st .fragment [] body :: env, body⟩ (scopedOf v))
    (motive_10 := fun env anc ign b => ∀ v ∈ visitIf st env anc ign b,
      FromNode st env (.ifBlock b) v)
    (motive_11 := fun env anc ign p => ∀ v ∈ visitElse st env anc ign p,
      ∃ body, p = some body ∧
        Below st ⟨plainFrame st .fragment [] body :: env, body⟩ (scopedOf v))
    (motive_12 := fun env anc ign bs => ∀ v ∈ visitBranches st env anc ign bs,
      ∃ br ∈ bs, Below st ⟨plainFrame st .fragment [] br.body :: env, br.body⟩ (scopedOf v))
    (motive_13 := fun env anc ign br => ∀ v ∈ visitBranch st env anc ign br,
      Below st ⟨plainFrame st .fragment [] br.body :: env, br.body⟩ (scopedOf v))
    (motive_14 := fun env anc ign e => ∀ v ∈ visitElement st env anc ign e,
      FromNode st env (.element e) v)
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
    simp only [visitElement] at hv
    exact ⟨_, _, .element ⟨form, name, nsp, attrs, children, ending, sp⟩, below_cons rfl hv ih⟩
  -- visitBranch
  · intro env anc ign test body sp
    intros; rename_i ih v hv
    simp only [visitBranch] at hv
    exact below_cons rfl hv ih
  -- visitIf
  · intro env anc ign branches alternate sp ih1 ih2 v hv
    simp only [visitIf, List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨br, hbr, hf⟩ := ih1 v hv
      exact ⟨_, _, .ifBranch ⟨branches, alternate, sp⟩ br hbr, hf⟩
    · obtain ⟨body, hb, hf⟩ := ih2 v hv
      exact ⟨_, _, .ifElse ⟨branches, alternate, sp⟩ body hb, hf⟩
  -- visitEach
  · intro env anc ign expr ctx idx key body fallback sp
    intros; rename_i ih1 ih2 v hv
    simp only [visitEach, List.mem_append] at hv
    rcases hv with hv | hv
    · exact ⟨_, _, .eachBody ⟨expr, ctx, idx, key, body, fallback, sp⟩, below_cons rfl hv ih1⟩
    · obtain ⟨fb, hb, hf⟩ := ih2 v hv
      exact ⟨_, _, .eachElse ⟨expr, ctx, idx, key, body, fallback, sp⟩ fb hb, hf⟩
  -- visitAwait
  · intro env anc ign expr pending th ca sp
    intros; rename_i ih1 ih2 ih3 v hv
    simp only [visitAwait, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · obtain ⟨p, hp, hf⟩ := ih1 v hv
      exact ⟨_, _, .awaitPending ⟨expr, pending, th, ca, sp⟩ p hp, hf⟩
    · obtain ⟨cl, hc, hf⟩ := ih2 v hv
      exact ⟨_, _, .awaitThen ⟨expr, pending, th, ca, sp⟩ cl hc, hf⟩
    · obtain ⟨cl, hc, hf⟩ := ih3 v hv
      exact ⟨_, _, .awaitCatch ⟨expr, pending, th, ca, sp⟩ cl hc, hf⟩
  -- visitKey
  · intro env anc ign expr body sp
    intros; rename_i ih v hv
    simp only [visitKey] at hv
    exact ⟨_, _, .key ⟨expr, body, sp⟩, below_cons rfl hv ih⟩
  -- visitSnippet
  · intro env anc ign name tps params body sp
    intros; rename_i ih v hv
    simp only [visitSnippet] at hv
    exact ⟨_, _, .snippet ⟨name, tps, params, body, sp⟩, below_cons rfl hv ih⟩
  -- visitNodes
  · intro env anc ign pend v hv; simp [visitNodes] at hv
  · intro env anc ign pend ns cm ih v hv
    simp only [visitNodes] at hv
    obtain ⟨n, hn, h⟩ := ih v hv
    exact ⟨n, List.mem_cons_of_mem _ hn, h⟩
  · intro env anc ign pend ns t ih v hv
    simp only [visitNodes] at hv
    obtain ⟨n, hn, h⟩ := ih v hv
    exact ⟨n, List.mem_cons_of_mem _ hn, h⟩
  · intro env anc ign pend n ns h1 h2 ih1 ih2 v hv
    have hv' : v ∈ visitNode st env anc (ign ++ pend) n ++ visitNodes st env anc ign [] ns := by
      cases n with
      | comment cm => exact (h1 cm rfl).elim
      | text t => exact (h2 t rfl).elim
      | _ => simpa [visitNodes] using hv
    simp only [List.mem_append] at hv'
    rcases hv' with hv | hv
    · exact ⟨n, List.mem_cons_self, ih1 v hv⟩
    · obtain ⟨m, hm, h⟩ := ih2 v hv
      exact ⟨m, List.mem_cons_of_mem _ hm, h⟩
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
    simp only [visitPending] at hv
    exact ⟨body, rfl, below_cons rfl hv ih⟩
  -- visitEachElse
  · intro env anc ign keyed size v hv; simp [visitEachElse] at hv
  · intro env anc ign keyed size body
    intros; rename_i ih v hv
    simp only [visitEachElse] at hv
    exact ⟨body, rfl, below_cons rfl hv ih⟩
  -- visitElse
  · intro env anc ign v hv; simp [visitElse] at hv
  · intro env anc ign body
    intros; rename_i ih v hv
    simp only [visitElse] at hv
    exact ⟨body, rfl, below_cons rfl hv ih⟩
  -- visitClause
  · intro env anc ign form kind v hv; simp [visitClause] at hv
  · intro env anc ign form kind pat body inOpen sp
    intros; rename_i ih v hv
    simp only [visitClause] at hv
    exact ⟨⟨pat, body, inOpen, sp⟩, rfl, below_cons rfl hv ih⟩

theorem opens_visited {st : JsStatic} {n : Node} {fr : Frame} {ns : List Node}
    (h : Opens st n fr ns) : nodeVisited n = true := by cases h <;> rfl

/-- The visit of a node contains the visit of every fragment that it opens, followed by the
    fragments nested in that one. -/
theorem visit_opens {st : JsStatic} {n : Node} {fr : Frame} {ns : List Node}
    (h : Opens st n fr ns) (env : Env) (anc : List Anc) (ign : List String) :
    ∃ anc' hd, scopedOf hd = ⟨fr :: env, ns⟩ ∧
      ∀ v ∈ hd :: visitNodes st (fr :: env) anc' ign [] ns, v ∈ visitNode st env anc ign n := by
  cases h with
  | element e =>
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    exact ⟨_, ⟨.children form name (hasSlotAttr attrs), children,
      _, Anc.element form name (attrNames attrs) :: anc, ign⟩, rfl,
      fun v hv => by simpa only [visitNode, visitElement] using hv⟩
  | ifBranch b br hb =>
    obtain ⟨branches, alternate, sp⟩ := b
    obtain ⟨test, body, bsp⟩ := br
    refine ⟨Anc.block .if_ :: anc, ⟨.ifBranch, body, _, Anc.block .if_ :: anc, ign⟩, rfl, fun v hv => ?_⟩
    simp only [visitNode, visitIf]
    refine List.mem_append_left _ (visitBranches_sub st env _ ign _ branches hb v ?_)
    simpa only [visitBranch] using hv
  | ifElse b ns hb =>
    obtain ⟨branches, alternate, sp⟩ := b
    simp only at hb; subst hb
    refine ⟨Anc.block .if_ :: anc, ⟨.ifElse, ns,
      _, Anc.block .if_ :: anc, ign⟩, rfl, fun v hv => ?_⟩
    simp only [visitNode, visitIf, visitElse]
    exact List.mem_append_right _ hv
  | eachBody b =>
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    refine ⟨Anc.block .each :: anc,
      ⟨.eachBody key.isSome (body.filter nodeSignificant).length, body,
      _, Anc.block .each :: anc, ign⟩, rfl,
      fun v hv => ?_⟩
    simp only [visitNode, visitEach]
    exact List.mem_append_left _ hv
  | eachElse b ns hb =>
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    simp only at hb; subst hb
    refine ⟨Anc.block .each :: anc,
      ⟨.eachElse key.isSome (body.filter nodeSignificant).length, ns,
      _, Anc.block .each :: anc, ign⟩, rfl,
      fun v hv => ?_⟩
    simp only [visitNode, visitEach, visitEachElse]
    exact List.mem_append_right _ hv
  | awaitPending b ns hb =>
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    refine ⟨Anc.block .await :: anc, ⟨.awaitPending, ns,
      _, Anc.block .await :: anc, ign⟩, rfl, fun v hv => ?_⟩
    simp only [visitNode, visitAwait, visitPending]
    exact List.mem_append_left _ (List.mem_append_left _ hv)
  | awaitThen b cl hb =>
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    obtain ⟨pat, body, inOpen, csp⟩ := cl
    refine ⟨Anc.block .await :: anc, ⟨.awaitThen, body,
      _, Anc.block .await :: anc, ign⟩, rfl, fun v hv => ?_⟩
    simp only [visitNode, visitAwait, visitClause]
    exact List.mem_append_left _ (List.mem_append_right _ hv)
  | awaitCatch b cl hb =>
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    obtain ⟨pat, body, inOpen, csp⟩ := cl
    refine ⟨Anc.block .await :: anc, ⟨.awaitCatch, body,
      _, Anc.block .await :: anc, ign⟩, rfl, fun v hv => ?_⟩
    simp only [visitNode, visitAwait, visitClause]
    exact List.mem_append_right _ hv
  | key b =>
    obtain ⟨expr, body, sp⟩ := b
    exact ⟨_, ⟨.keyBody, body,
      _, Anc.block .key :: anc, ign⟩, rfl,
      fun v hv => by simpa only [visitNode, visitKey] using hv⟩
  | snippet b =>
    obtain ⟨name, tps, params, body, sp⟩ := b
    exact ⟨_, ⟨.snippetBody, body,
      _, Anc.block .snippet :: anc, ign⟩, rfl,
      fun v hv => by simpa only [visitNode, visitSnippet] using hv⟩

/-- Every fragment nested in a list of nodes is one that the visit of the list gives (the other
    direction of `fragVisits_iff`). -/
theorem visit_of_below {st : JsStatic} {F G : Scoped} (h : Below st F G) :
    ∀ (anc : List Anc) (ign pend : List String),
      G = F ∨ ∃ v ∈ visitNodes st F.env anc ign pend F.nodes, scopedOf v = G := by
  induction h with
  | refl => intros; exact .inl rfl
  | @step F H G hc _ ih =>
    intro anc ign pend
    obtain ⟨n, hn, fr, ns, ho, rfl⟩ := hc
    obtain ⟨i, hi⟩ := visitNodes_sub st F.env anc n (opens_visited ho) F.nodes hn ign pend
    obtain ⟨anc', hd, hhd, hsub⟩ := visit_opens ho F.env anc i
    rcases ih anc' i [] with rfl | ⟨v, hv, he⟩
    · exact .inr ⟨hd, hi _ (hsub _ List.mem_cons_self), hhd⟩
    · exact .inr ⟨v, hi _ (hsub _ (List.mem_cons_of_mem _ hv)), he⟩

/-- **The scope tree of the template** (scope.fragment, sec-scope-tree): the fragments that the
    model visits, each with its scope chain, are exactly the root fragment in the template scope
    and the fragments nested in it, each in a scope of its own whose parent is the scope of the
    fragment that contains the construct. -/
theorem fragVisits_iff (st : JsStatic) (c : Component) (F : Scoped) :
    (∃ v ∈ fragVisits st c, scopedOf v = F) ↔ InTemplate st c F := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp only [fragVisits, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact .refl _
    · exact below_of_fromNodes (fromNodes_of_visit st _ _ _ _ _ v hv)
  · intro h
    simp only [fragVisits]
    rcases visit_of_below h [] [] [] with rfl | ⟨v, hv, he⟩
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨v, List.mem_cons_of_mem _ hv, he⟩

/-! ## The bindings of each scope -/

/-- The binding of an identifier declared with a form in a scope of the given kind. -/
def binds (form : BindingForm) (k : ScopeKind) (i : Ident) : Binding :=
  { name := i.name, span := i.span, form, scope := k }

theorem mem_identBindings {form : BindingForm} {k : ScopeKind} {ids : List Ident} {b : Binding} :
    b ∈ identBindings form k ids ↔ ∃ i ∈ ids, b = binds form k i := by
  simp only [identBindings, List.mem_map, binds, eq_comm]

/-- `Declares st k n b`: the node `n`, at the top level of a fragment whose scope has the kind `k`,
    declares `b` in that scope: the name of a snippet block, the identifiers of the pattern of a
    `{@const}` tag, and those of a declaration tag (sec-template-declarations). -/
inductive Declares (st : JsStatic) (k : ScopeKind) : Node → Binding → Prop
  | snippet (s : SnippetBlock) : Declares st k (.snippetBlock s) (binds .snippet k s.name)
  | constTag (t : ConstTag) (i : Ident) : i ∈ st.boundNames t.pattern →
      Declares st k (.constTag t) (binds .constTag k i)
  | declaration (t : DeclarationTag) (i : Ident) : i ∈ st.boundNames t.declaration →
      Declares st k (.declarationTag t)
        (binds (if t.declaration.text.startsWith "const" then .declConst else .declLet) k i)

theorem declares_iff (st : JsStatic) (k : ScopeKind) (n : Node) (b : Binding) :
    b ∈ nodeDecls st k n ↔ Declares st k n b := by
  constructor
  · intro h
    cases n <;> simp only [nodeDecls, List.not_mem_nil, List.mem_singleton, mem_identBindings] at h
    · subst h; exact .snippet _
    · obtain ⟨i, hi, rfl⟩ := h; exact .constTag _ i hi
    · obtain ⟨i, hi, rfl⟩ := h; exact .declaration _ i hi
  · intro h
    cases h with
    | snippet s => simp [nodeDecls, binds]
    | constTag t i hi => exact mem_identBindings.mpr ⟨i, hi, rfl⟩
    | declaration t i hi => exact mem_identBindings.mpr ⟨i, hi, rfl⟩

theorem mem_fragDecls (st : JsStatic) (k : ScopeKind) (ns : List Node) (b : Binding) :
    b ∈ fragDecls st k ns ↔ ∃ n ∈ ns, Declares st k n b := by
  simp only [fragDecls, List.mem_flatMap, declares_iff]

/-- **The contents of the each scope** (scope.each): the identifiers of the context pattern, the
    index, and the declarations at the top level of the body, and nothing else. -/
theorem each_scope_contents (st : JsStatic) (b : EachBlock) (d : Binding) :
    d ∈ (eachFrame st b).bindings ↔
      (∃ p, b.context = some p ∧ ∃ i ∈ st.boundNames p, d = binds .eachItem .each i) ∨
      (∃ i, b.index = some i ∧ d = binds .eachIndex .each i) ∨
      (∃ n ∈ b.body, Declares st .each n d) := by
  unfold eachFrame
  simp only [List.mem_append, mem_fragDecls, or_assoc]
  refine or_congr ?_ (or_congr ?_ Iff.rfl)
  · cases b.context <;> simp [mem_identBindings]
  · cases b.index <;> simp [mem_identBindings]

/-- **The contents of the snippet scope** (scope.snippet): the identifiers of the parameters and
    the declarations at the top level of the body, and nothing else. -/
theorem snippet_scope_contents (st : JsStatic) (b : SnippetBlock) (d : Binding) :
    d ∈ (snippetFrame st b).bindings ↔
      (∃ i ∈ st.boundNames b.parameters, d = binds .snippetParam .snippet i) ∨
      (∃ n ∈ b.body, Declares st .snippet n d) := by
  simp only [snippetFrame, List.mem_append, mem_fragDecls, mem_identBindings]

/-- **The contents of the scope of a `{:then}` or `{:catch}` branch** (scope.await): the
    identifiers of the pattern of its clause and the declarations at the top level of its
    fragment, and nothing else. -/
theorem await_scope_contents (st : JsStatic) (form : BindingForm) (cl : AwaitClause)
    (d : Binding) :
    d ∈ (awaitFrame st form cl).bindings ↔
      (∃ p, cl.pattern = some p ∧ ∃ i ∈ st.boundNames p, d = binds form .awaitBranch i) ∨
      (∃ n ∈ cl.body, Declares st .awaitBranch n d) := by
  simp only [awaitFrame, List.mem_append, mem_fragDecls]
  refine or_congr ?_ Iff.rfl
  cases cl.pattern <;> simp [mem_identBindings]

/-- **The contents of the scope of any other fragment** (scope.fragment): the declarations of its
    nodes and nothing else, apart from the bindings of the `let:` directives of the element whose
    content it is (Annex B). -/
theorem plain_scope_contents (st : JsStatic) (k : ScopeKind) (extra : List Binding)
    (ns : List Node) (d : Binding) :
    d ∈ (plainFrame st k extra ns).bindings ↔ d ∈ extra ∨ ∃ n ∈ ns, Declares st k n d := by
  simp only [plainFrame, List.mem_append, mem_fragDecls]

/-- **The contents of the scope of the content of an element** (scope.fragment, Annex B): the
    `let:` directives and the declarations of the nodes; on an element that is not a component,
    the declarations of the nodes come first and shadow the directives. -/
theorem content_scope_contents (st : JsStatic) (f : ElementForm) (l : List AttrItem)
    (ns : List Node) (d : Binding) :
    d ∈ (contentFrame st f l ns).bindings ↔
      d ∈ letBindings st (if isComponentForm f then .fragment else .lets) l ∨
        ∃ n ∈ ns, Declares st .fragment n d := by
  unfold contentFrame
  split
  · exact plain_scope_contents ..
  · simp only [List.mem_append, mem_fragDecls]; exact Or.comm

theorem contentFrame_kind (st : JsStatic) (f : ElementForm) (l : List AttrItem) (ns : List Node) :
    (contentFrame st f l ns).kind = .fragment := by unfold contentFrame; split <;> rfl

theorem declares_scope {st : JsStatic} {k : ScopeKind} {n : Node} {b : Binding}
    (h : Declares st k n b) : b.scope = k := by cases h <;> rfl

theorem letBindings_scope {st : JsStatic} {k : ScopeKind} {l : List AttrItem} {b : Binding}
    (h : b ∈ letBindings st k l) : b.scope = k := by
  unfold letBindings at h
  obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
  cases a with
  | directive d =>
    simp only at h
    split at h
    · split at h
      · obtain ⟨i, _, rfl⟩ := mem_identBindings.mp h; rfl
      · simp only [List.mem_singleton] at h; subst h; rfl
    · cases h
  | _ => cases h

/-- **The scopes that a frame stands for** (scope.duplicate, scope.fragment): the bindings of the
    scope of the fragment come first; only the content of an element that is not a component has
    others, the `let:` directives, which declare in a scope around it. -/
def TwoScopes (fr : Frame) : Prop :=
  ∃ own lets, fr.bindings = own ++ lets ∧ (∀ b ∈ own, b.scope = fr.kind) ∧
    (∀ b ∈ lets, b.scope = .lets) ∧ fr.kind ≠ .lets

theorem opens_scopes {st : JsStatic} {n : Node} {fr : Frame} {ns : List Node}
    (h : Opens st n fr ns) : TwoScopes fr := by
  have own : ∀ {k : ScopeKind} {l : List Binding}, k ≠ .lets → (∀ b ∈ l, b.scope = k) →
      TwoScopes ⟨k, l⟩ := fun hk h => ⟨_, [], by simp, h, by simp, hk⟩
  have hdecl : ∀ k ns, ∀ b ∈ fragDecls st k ns, b.scope = k := by
    intro k ns b hb
    obtain ⟨_, _, hb⟩ := (mem_fragDecls ..).mp hb
    exact declares_scope hb
  have plain : ∀ ex ns, (∀ b ∈ ex, b.scope = .fragment) → TwoScopes (plainFrame st .fragment ex ns) := by
    intro ex ns hex
    refine own (by simp) fun b hb => ?_
    rcases List.mem_append.mp hb with hb | hb
    · exact hex b hb
    · exact hdecl _ _ b hb
  cases h with
  | element e =>
    unfold contentFrame
    split
    · exact plain _ _ fun b hb => letBindings_scope hb
    · exact ⟨_, _, rfl, fun b hb => hdecl _ _ b hb, fun b hb => letBindings_scope hb, by simp⟩
  | eachBody b =>
    refine own (by simp) fun d hd => ?_
    rcases (each_scope_contents st b d).mp hd with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, hd⟩
    · rfl
    · rfl
    · exact declares_scope hd
  | snippet b =>
    refine own (by simp) fun d hd => ?_
    rcases (snippet_scope_contents st b d).mp hd with ⟨_, _, rfl⟩ | ⟨_, _, hd⟩
    · rfl
    · exact declares_scope hd
  | awaitThen b cl _ | awaitCatch b cl _ =>
    refine own (by simp) fun d hd => ?_
    rcases (await_scope_contents st _ cl d).mp hd with ⟨_, _, _, _, rfl⟩ | ⟨_, _, hd⟩
    · rfl
    · exact declares_scope hd
  | _ => exact plain _ _ (by simp)

/-- What stands before a binding of the scope of the fragment is in the same scope. -/
theorem TwoScopes.before {fr : Frame} (h : TwoScopes fr) {l₁ l₂ : List Binding} {d : Binding}
    (hl : fr.bindings = l₁ ++ d :: l₂) (hd : d.scope = fr.kind) : ∀ a ∈ l₁, a.scope = fr.kind := by
  obtain ⟨own, lets, hb, h1, h2, hk⟩ := h
  rw [hb] at hl
  rcases List.append_eq_append_iff.mp hl with ⟨m, rfl, hm⟩ | ⟨m, rfl, _⟩
  · have : d ∈ lets := by rw [hm]; simp
    exact absurd (hd ▸ h2 d this) hk
  · intro a ha; exact h1 a (List.mem_append_left _ ha)

/-- The scope of a nested fragment declares what the nodes of the fragment declare
    (scope.fragment). -/
theorem opens_declares {st : JsStatic} {n : Node} {fr : Frame} {ns : List Node}
    (h : Opens st n fr ns) {m : Node} (hm : m ∈ ns) {d : Binding} (hd : Declares st fr.kind m d) :
    d ∈ fr.bindings := by
  cases h
  all_goals first
    | exact (plain_scope_contents ..).mpr (.inr ⟨m, hm, hd⟩)
    | (rw [contentFrame_kind] at hd; exact (content_scope_contents ..).mpr (.inr ⟨m, hm, hd⟩))
    | exact (each_scope_contents ..).mpr (.inr (.inr ⟨m, hm, hd⟩))
    | exact (await_scope_contents ..).mpr (.inr ⟨m, hm, hd⟩)
    | exact (snippet_scope_contents ..).mpr (.inr ⟨m, hm, hd⟩)

/-- Every fragment of the template has its own scope, the first of its chain, which declares
    what the nodes of the fragment declare (scope.fragment). -/
theorem inTemplate_own {st : JsStatic} {c : Component} {F : Scoped} (h : InTemplate st c F) :
    ∃ fr env, F.env = fr :: env ∧
      ∀ m ∈ F.nodes, ∀ d, Declares st fr.kind m d → d ∈ fr.bindings := by
  refine Below.snoc_ind (P := fun F => ∃ fr env, F.env = fr :: env ∧
    ∀ m ∈ F.nodes, ∀ d, Declares st fr.kind m d → d ∈ fr.bindings) ?_ ?_ h
  · exact ⟨rootFrame st c, _, rfl, fun m hm d hd =>
      (plain_scope_contents ..).mpr (.inr ⟨m, hm, hd⟩)⟩
  · rintro G H _ _ ⟨n, _, fr, ns, ho, rfl⟩
    exact ⟨fr, _, rfl, fun m hm d hd => opens_declares ho hm hd⟩

/-! ## The expressions and the names of a fragment -/

/-- The expressions of the value of an attribute or directive (sec-attributes-syntax): those of
    its chunks. -/
def InValue (v : AttrValue) (e : Js) : Prop := ∃ sp, Chunk.expression e sp ∈ v.chunkList

/-- `InItem a e`: the expression `e` stands in the item `a` of a start tag: in the value of an
    attribute, in a spread attribute, in the value of a directive other than `let:` (whose value
    is a pattern that declares), or in an attach tag (sec-template-expressions). -/
inductive InItem : AttrItem → Js → Prop
  | «attribute» (a : Attribute) (e : Js) : InValue a.value e → InItem (.attribute a) e
  | spread (e : Js) (sp : Span) : InItem (.spread e sp) e
  | directive (d : Directive) (v : AttrValue) (e : Js) : d.kind ≠ .let_ → d.value = some v →
      InValue v e → InItem (.directive d) e
  | attach (e : Js) (sp : Span) : InItem (.attach e sp) e

/-- `Tag st n e fr?`: the expression, pattern or parameter list `e` stands in a tag of the node
    `n`, and is evaluated in the scope in which `n` occurs (`none`), or in a scope `fr` that the
    construct creates, a child of that scope (`some fr`) (sec-template-expressions, scope.each,
    scope.await, scope.snippet): for the pattern of an await clause and the parameters of a
    snippet, the scope that holds only the names of the pattern (`awaitHead`, `snippetHead`). -/
inductive Tag (st : JsStatic) : Node → Js → Option Frame → Prop
  | expression (t : ExpressionTag) : Tag st (.expressionTag t) t.expr none
  | item (e : Element) (a : AttrItem) (x : Js) : a ∈ e.attributes → InItem a x →
      Tag st (.element e) x none
  | ifTest (b : IfBlock) (br : IfBranch) : br ∈ b.branches → Tag st (.ifBlock b) br.test none
  | eachCollection (b : EachBlock) : Tag st (.eachBlock b) b.expression none
  | eachContext (b : EachBlock) (p : Js) : b.context = some p →
      Tag st (.eachBlock b) p (some (eachFrame st b))
  | eachKey (b : EachBlock) (k : Js) : b.key = some k →
      Tag st (.eachBlock b) k (some (eachFrame st b))
  | awaited (b : AwaitBlock) : Tag st (.awaitBlock b) b.expression none
  | thenPattern (b : AwaitBlock) (cl : AwaitClause) (p : Js) : b.thenClause = some cl →
      cl.pattern = some p → Tag st (.awaitBlock b) p (some (awaitHead st .thenValue cl))
  | catchPattern (b : AwaitBlock) (cl : AwaitClause) (p : Js) : b.catchClause = some cl →
      cl.pattern = some p → Tag st (.awaitBlock b) p (some (awaitHead st .catchError cl))
  | keyExpression (b : KeyBlock) : Tag st (.keyBlock b) b.expression none
  | snippetParameters (b : SnippetBlock) :
      Tag st (.snippetBlock b) b.parameters (some (snippetHead st b))
  | html (t : HtmlTag) : Tag st (.htmlTag t) t.expr none
  | render (t : RenderTag) : Tag st (.renderTag t) t.expr none
  | constPattern (t : ConstTag) : Tag st (.constTag t) t.pattern none
  | constInit (t : ConstTag) : Tag st (.constTag t) t.init none
  | debug (t : DebugTag) (e : Js) : t.expr = some e → Tag st (.debugTag t) e none
  | declaration (t : DeclarationTag) : Tag st (.declarationTag t) t.declaration none

/-- The scope chain of an expression of a tag: that of the fragment, or that of the scope of the
    construct in front of it. -/
def tagEnv (env : Env) : Option Frame → Env
  | none => env
  | some fr => fr :: env

/-- `HeadOf fr fr'`: `fr` holds the first bindings of the scope `fr'` (scope.await, scope.snippet:
    the names of the pattern, without the declarations of the fragment). -/
def HeadOf (fr fr' : Frame) : Prop :=
  fr'.kind = fr.kind ∧ ∃ l, fr'.bindings = fr.bindings ++ l

/-- A name that the head declares is declared by the whole scope with the same binding. -/
theorem HeadOf.lookup {fr fr' : Frame} (h : HeadOf fr fr') {n : String} {b d : Binding}
    (hd : d ∈ fr.bindings) (hn : d.name = n) (hl : fr'.lookup n = some b) :
    fr.lookup n = some b := by
  obtain ⟨_, l, hb⟩ := h
  unfold Frame.lookup at hl ⊢
  rw [hb, List.find?_append] at hl
  cases hf : fr.bindings.find? (fun x => x.name == n) with
  | some x => rw [hf] at hl; exact hl
  | none => exact absurd (by simp [hn]) (List.find?_eq_none.mp hf d hd)

/-- The scope of a construct in which an expression of its tag is evaluated is the scope of one of
    the fragments of the construct (scope.each: the body), or the head of it (scope.await: the
    names of the pattern of the branch; scope.snippet: the parameters). -/
theorem tag_opens {st : JsStatic} {n : Node} {e : Js} {fr : Frame} (h : Tag st n e (some fr)) :
    ∃ fr' ns, Opens st n fr' ns ∧ HeadOf fr fr' := by
  cases h with
  | eachContext b p hp => exact ⟨_, _, .eachBody b, rfl, [], by simp⟩
  | eachKey b k hk => exact ⟨_, _, .eachBody b, rfl, [], by simp⟩
  | thenPattern b cl p hc hp => exact ⟨_, _, .awaitThen b cl hc, rfl, _, rfl⟩
  | catchPattern b cl p hc hp => exact ⟨_, _, .awaitCatch b cl hc, rfl, _, rfl⟩
  | snippetParameters b => exact ⟨_, _, .snippet b, rfl, _, rfl⟩

theorem mem_valueExprs {v : AttrValue} {e : Js} : e ∈ valueExprs v ↔ InValue v e := by
  unfold valueExprs InValue
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨ch, hc, h⟩
    cases ch with
    | expression e' sp => cases h; exact ⟨sp, hc⟩
    | _ => cases h
  · rintro ⟨sp, h⟩; exact ⟨_, h, rfl⟩

theorem attrFrags_iff (env : Env) (anc : List Anc) (a : AttrItem) (e : Js) (env' : Env) :
    (∃ f ∈ attrFrags env anc a, f.js = e ∧ f.env = env') ↔ InItem a e ∧ env' = env := by
  constructor
  · rintro ⟨f, hf, rfl, rfl⟩
    refine ⟨?_, (attrFrags_env env anc a f hf).2⟩
    cases a with
    | «attribute» a =>
      simp only [attrFrags, List.mem_map] at hf
      obtain ⟨e, he, rfl⟩ := hf
      exact .«attribute» a e (mem_valueExprs.mp he)
    | spread e sp =>
      simp only [attrFrags, List.mem_singleton] at hf; subst hf; exact .spread e sp
    | attach e sp =>
      simp only [attrFrags, List.mem_singleton] at hf; subst hf; exact .attach e sp
    | directive d =>
      simp only [attrFrags] at hf
      split at hf
      · cases hf
      · rename_i hk
        have hk' : d.kind ≠ .let_ := fun h => hk (by rw [h]; rfl)
        cases hv : d.value with
        | none => rw [hv] at hf; cases hf
        | some v =>
          rw [hv] at hf
          simp only [Option.elim, List.mem_map] at hf
          obtain ⟨e, he, rfl⟩ := hf
          exact .directive d v e hk' hv (mem_valueExprs.mp he)
  · rintro ⟨h, rfl⟩
    cases h with
    | «attribute» a e h =>
      exact ⟨_, List.mem_map.mpr ⟨e, mem_valueExprs.mpr h, rfl⟩, rfl, rfl⟩
    | spread e sp => exact ⟨_, List.mem_cons_self, rfl, rfl⟩
    | attach e sp => exact ⟨_, List.mem_cons_self, rfl, rfl⟩
    | directive d v e hk hv h =>
      have hk' : (d.kind == .let_) = false := by
        cases hd : d.kind <;> first | rfl | exact absurd hd hk
      refine ⟨⟨e, env', .template, .directive d.kind d.name, anc⟩, ?_, rfl, rfl⟩
      simp only [attrFrags, hk', Bool.false_eq_true, ↓reduceIte, hv, Option.elim, List.mem_map]
      exact ⟨e, mem_valueExprs.mpr h, rfl⟩

/-- **The scope of every expression of a tag** (scope.expr.scope, scope.each, scope.await,
    scope.snippet): the JavaScript fragments that the model finds in the tags of a node, with
    their scope chains, are exactly those of `Tag`. -/
theorem nodeFrags_iff (st : JsStatic) (env : Env) (anc : List Anc) (n : Node) (e : Js)
    (env' : Env) :
    (∃ f ∈ nodeFrags st env anc n, f.js = e ∧ f.env = env') ↔
      ∃ fr, Tag st n e fr ∧ env' = tagEnv env fr := by
  constructor
  · rintro ⟨f, hf, rfl, rfl⟩
    cases n with
    | text t => cases hf
    | comment c => cases hf
    | expressionTag t =>
      simp only [nodeFrags, List.mem_singleton] at hf; subst hf; exact ⟨none, .expression t, rfl⟩
    | element e =>
      simp only [nodeFrags, List.mem_flatMap] at hf
      obtain ⟨a, ha, hf⟩ := hf
      obtain ⟨hi, he⟩ := (attrFrags_iff env anc a f.js f.env).mp ⟨f, hf, rfl, rfl⟩
      exact ⟨none, .item e a _ ha hi, he⟩
    | ifBlock b =>
      simp only [nodeFrags, List.mem_map] at hf
      obtain ⟨br, hb, rfl⟩ := hf
      exact ⟨none, .ifTest b br hb, rfl⟩
    | eachBlock b =>
      simp only [nodeFrags, List.mem_append, List.mem_singleton, List.mem_map,
        Option.mem_toList] at hf
      rcases hf with (rfl | ⟨p, hp, rfl⟩) | ⟨k, hk, rfl⟩
      · exact ⟨none, .eachCollection b, rfl⟩
      · exact ⟨some _, .eachContext b p hp, rfl⟩
      · exact ⟨some _, .eachKey b k hk, rfl⟩
    | awaitBlock b =>
      simp only [nodeFrags, List.mem_append, List.mem_singleton] at hf
      rcases hf with (rfl | hf) | hf
      · exact ⟨none, .awaited b, rfl⟩
      · cases hc : b.thenClause with
        | none => rw [hc] at hf; cases hf
        | some cl =>
          rw [hc] at hf
          simp only [Option.elim, List.mem_map, Option.mem_toList] at hf
          obtain ⟨p, hp, rfl⟩ := hf
          exact ⟨some _, .thenPattern b cl p hc hp, rfl⟩
      · cases hc : b.catchClause with
        | none => rw [hc] at hf; cases hf
        | some cl =>
          rw [hc] at hf
          simp only [Option.elim, List.mem_map, Option.mem_toList] at hf
          obtain ⟨p, hp, rfl⟩ := hf
          exact ⟨some _, .catchPattern b cl p hc hp, rfl⟩
    | keyBlock b =>
      simp only [nodeFrags, List.mem_singleton] at hf; subst hf
      exact ⟨none, .keyExpression b, rfl⟩
    | snippetBlock b =>
      simp only [nodeFrags, List.mem_singleton] at hf; subst hf
      exact ⟨some _, .snippetParameters b, rfl⟩
    | htmlTag t =>
      simp only [nodeFrags, List.mem_singleton] at hf; subst hf; exact ⟨none, .html t, rfl⟩
    | renderTag t =>
      simp only [nodeFrags, List.mem_singleton] at hf; subst hf; exact ⟨none, .render t, rfl⟩
    | constTag t =>
      simp only [nodeFrags, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨none, .constPattern t, rfl⟩
      · exact ⟨none, .constInit t, rfl⟩
    | debugTag t =>
      simp only [nodeFrags, List.mem_map, Option.mem_toList] at hf
      obtain ⟨e, he, rfl⟩ := hf
      exact ⟨none, .debug t e he, rfl⟩
    | declarationTag t =>
      simp only [nodeFrags, List.mem_singleton] at hf; subst hf
      exact ⟨none, .declaration t, rfl⟩
  · rintro ⟨fr, h, rfl⟩
    cases h with
    | item e a x ha hi =>
      obtain ⟨f, hf, h⟩ := (attrFrags_iff env anc a _ env).mpr ⟨hi, rfl⟩
      exact ⟨f, List.mem_flatMap.mpr ⟨a, ha, hf⟩, h⟩
    | thenPattern b cl p hc hp =>
      exact ⟨⟨_, awaitHead st .thenValue cl :: env, .template, .pattern, anc⟩,
        by simp [nodeFrags, hc, hp], rfl, rfl⟩
    | catchPattern b cl p hc hp =>
      exact ⟨⟨_, awaitHead st .catchError cl :: env, .template, .pattern, anc⟩,
        by simp [nodeFrags, hc, hp], rfl, rfl⟩
    | eachContext b p hp =>
      exact ⟨⟨_, eachFrame st b :: env, .template, .pattern, anc⟩, by simp [nodeFrags, hp], rfl, rfl⟩
    | eachKey b k hk =>
      exact ⟨⟨_, eachFrame st b :: env, .template, .expression, anc⟩, by simp [nodeFrags, hk],
        rfl, rfl⟩
    | ifTest b br hb =>
      exact ⟨⟨br.test, env, .template, .expression, anc⟩, List.mem_map.mpr ⟨br, hb, rfl⟩, rfl, rfl⟩
    | debug t e he =>
      exact ⟨⟨_, env, .template, .expression, anc⟩, by simp [nodeFrags, he], rfl, rfl⟩
    | _ => simp [nodeFrags, tagEnv]

/-- `NameRef e n sp`: a name of the start tag of the element `e` that is a reference and is not
    written in an expression (sec-resolvebinding): the first segment of the tag name of a
    component, the first segment of the name of a `use:`, `transition:`, `in:`, `out:` or
    `animate:` directive, and the name of a `bind:`, `class:` or `style:` directive without a
    value (the shorthand). The name of a shorthand attribute `{name}` is an expression
    (`InItem`). -/
inductive NameRef (e : Element) : String → Span → Prop
  | component : e.form = .component → NameRef e (firstSegment e.name) e.nameSpan
  | directive (d : Directive) : AttrItem.directive d ∈ e.attributes →
      (d.kind = .use ∨ d.kind = .transition ∨ d.kind = .in_ ∨ d.kind = .out ∨ d.kind = .animate) →
      NameRef e (firstSegment d.name) d.nameSpan
  | shorthand (d : Directive) : AttrItem.directive d ∈ e.attributes →
      (d.kind = .bind ∨ d.kind = .class_ ∨ d.kind = .style) → d.value = none →
      NameRef e d.name d.nameSpan

/-- The reference that the model records for a name of a start tag (`nameRefs`). -/
def nameOcc (v : FragVisit) (n : String) (sp : Span) : RefOcc :=
  ⟨⟨n, sp, .read, 0, false⟩, ⟨⟨.expression, sp, n⟩, v.env, .template, .expression, v.ancestors⟩⟩

theorem component_of_beq {f : ElementForm} (h : (f == .component) = true) : f = .component := by
  cases f <;> first | rfl | exact absurd h Bool.false_ne_true

theorem nameRefs_iff (v : FragVisit) (env : Env) (n : String) (sp : Span) :
    (∃ r ∈ nameRefs v, r.occ.env = env ∧ r.ref.name = n ∧ r.ref.span = sp) ↔
      env = v.env ∧ ∃ e, Node.element e ∈ v.nodes ∧ NameRef e n sp := by
  unfold nameRefs
  constructor
  · rintro ⟨r, hr, rfl, rfl, rfl⟩
    obtain ⟨nd, hn, hr⟩ := List.mem_flatMap.mp hr
    cases nd with
    | element e =>
      simp only [List.mem_append, List.mem_flatMap] at hr
      rcases hr with hr | ⟨a, ha, hr⟩
      · split at hr
        · rename_i hf
          simp only [List.mem_singleton] at hr; subst hr
          exact ⟨rfl, e, hn, .component (component_of_beq hf)⟩
        · cases hr
      · cases a with
        | directive d =>
          simp only at hr
          split at hr
          all_goals first
            | (rename_i hk
               simp only [List.mem_singleton] at hr; subst hr
               exact ⟨rfl, e, hn, .directive d ha (by simp [hk])⟩)
            | (rename_i hk
               split at hr
               · rename_i hv
                 simp only [List.mem_singleton] at hr; subst hr
                 exact ⟨rfl, e, hn, .shorthand d ha (by simp [hk]) (by simpa using hv)⟩
               · cases hr)
            | cases hr
        | _ => cases hr
    | _ => cases hr
  · rintro ⟨rfl, e, hn, h⟩
    cases h with
    | component hf =>
      refine ⟨nameOcc v _ _, List.mem_flatMap.mpr ⟨_, hn, ?_⟩, rfl, rfl, rfl⟩
      refine List.mem_append_left _ ?_
      simp [hf, nameOcc]
      exact ⟨rfl, rfl⟩
    | directive d hd hk =>
      refine ⟨nameOcc v _ _, List.mem_flatMap.mpr ⟨_, hn, ?_⟩, rfl, rfl, rfl⟩
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hd, ?_⟩)
      rcases hk with hk | hk | hk | hk | hk <;> simp [hk, nameOcc] <;> rfl
    | shorthand d hd hk hv =>
      refine ⟨nameOcc v _ _, List.mem_flatMap.mpr ⟨_, hn, ?_⟩, rfl, rfl, rfl⟩
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hd, ?_⟩)
      rcases hk with hk | hk | hk <;> simp [hk, hv, nameOcc]

/-! ## The references of the template -/

/-- `RefAt syn st F env n sp`: a reference `n` at the span `sp` stands directly in the fragment
    `F` (in a tag of one of its nodes, not in a nested fragment), and `env` is the scope chain of
    the scope of the reference (sec-resolvebinding, scope.expr.scope): a free reference of an
    expression of a tag, in the scope that `Tag` gives, or a name of a start tag, in the scope of
    `F`. The free references of an expression are those that no scope inside the expression
    declares (ECMA-262, the syntax oracle). -/
inductive RefAt (syn : JsSyntax) (st : JsStatic) (F : Scoped) : Env → String → Span → Prop
  | expression (n : Node) (e : Js) (fr : Option Frame) (r : JsReference) : n ∈ F.nodes →
      Tag st n e fr → r ∈ syn.references e → RefAt syn st F (tagEnv F.env fr) r.name r.span
  | name (e : Element) (n : String) (sp : Span) : Node.element e ∈ F.nodes → NameRef e n sp →
      RefAt syn st F F.env n sp

/-- The scope of a reference is the scope of the fragment in which it stands or of a fragment of
    the construct in whose tag it stands (scope.expr.scope: "the scope of the fragment, element or
    block in which the expression occurs"); in the pattern of an await clause or the parameters of a
    snippet, the head of that scope (`HeadOf`). -/
theorem refAt_scope {syn : JsSyntax} {st : JsStatic} {F : Scoped} {env : Env} {n : String}
    {sp : Span} (h : RefAt syn st F env n sp) :
    env = F.env ∨ ∃ H fr fr', Child st F H ∧ H.env = fr' :: F.env ∧ env = fr :: F.env ∧
      HeadOf fr fr' := by
  cases h with
  | name => exact .inl rfl
  | expression nd e fr r hn ht hr =>
    cases fr with
    | none => exact .inl rfl
    | some fr =>
      obtain ⟨fr', ns, ho, hh⟩ := tag_opens ht
      exact .inr ⟨⟨fr' :: F.env, ns⟩, fr, fr', ⟨nd, hn, fr', ns, ho, rfl⟩, rfl, rfl, hh⟩

/-- The references that `check` finds in the template, one by one: a free reference of an
    expression of a tag, or a name of a start tag. -/
theorem mem_refOccs_template (syn : JsSyntax) (st : JsStatic) (c : Component) (r : RefOcc) :
    r ∈ refOccs syn st c ∧ r.occ.place = .template ↔
      ∃ v ∈ fragVisits st c, (∃ n ∈ v.nodes, r.occ ∈ nodeFrags st v.env v.ancestors n ∧
        r.ref ∈ syn.references r.occ.js) ∨ r ∈ nameRefs v := by
  have hname : ∀ v, r ∈ nameRefs v → r.occ.place = .template := by
    intro v h
    unfold nameRefs at h
    obtain ⟨nd, _, h⟩ := List.mem_flatMap.mp h
    cases nd with
    | element e =>
      simp only [List.mem_append, List.mem_flatMap] at h
      rcases h with h | ⟨a, _, h⟩
      · split at h
        · simp only [List.mem_singleton] at h; subst h; rfl
        · cases h
      · cases a with
        | directive d =>
          simp only at h
          split at h
          all_goals first
            | (simp only [List.mem_singleton] at h; subst h; rfl)
            | (split at h
               · simp only [List.mem_singleton] at h; subst h; rfl
               · cases h)
            | cases h
        | _ => cases h
    | _ => cases h
  unfold refOccs
  simp only [List.mem_append, List.mem_flatMap]
  constructor
  · rintro ⟨⟨f, hf, h⟩ | ⟨v, hv, h⟩, hp⟩
    · simp only [fragOccs, List.mem_append, List.mem_map, List.mem_flatMap] at hf
      rcases hf with (⟨it, _, rfl⟩ | ⟨it, _, rfl⟩) | ⟨v, hv, n, hn, hf⟩
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
        simp only [beq_self_eq_true, ↓reduceIte] at hp; cases hp
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
        cases hp
      · have hpl := (nodeFrags_env st v.env v.ancestors n f hf).1
        have hpl' : (f.place == .moduleScript) = false := by rw [hpl]; rfl
        simp only [hpl', Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        exact ⟨v, hv, .inl ⟨n, hn, hf, hx⟩⟩
    · exact ⟨v, hv, .inr h⟩
  · rintro ⟨v, hv, ⟨n, hn, hf, hx⟩ | h⟩
    · have hpl := (nodeFrags_env st v.env v.ancestors n r.occ hf).1
      refine ⟨.inl ⟨r.occ, ?_, ?_⟩, hpl⟩
      · simp only [fragOccs, List.mem_append, List.mem_flatMap]
        exact .inr ⟨v, hv, n, hn, hf⟩
      · have hpl' : (r.occ.place == .moduleScript) = false := by rw [hpl]; rfl
        simp only [hpl', Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map.mpr ⟨r.ref, hx, rfl⟩
    · exact ⟨.inr ⟨v, hv, h⟩, hname v h⟩

/-- **The references of the template and their scopes** (scope.expr.scope, sec-resolvebinding): the
    references that `check` finds in the template, with their scope chains, are exactly those that
    stand in a fragment of the template (`RefAt`), each in the scope that
    sec-template-declarations gives it. -/
theorem template_references (syn : JsSyntax) (st : JsStatic) (c : Component) (env : Env)
    (n : String) (sp : Span) :
    (∃ r ∈ refOccs syn st c, r.occ.place = .template ∧ r.occ.env = env ∧ r.ref.name = n ∧
      r.ref.span = sp) ↔ ∃ F, InTemplate st c F ∧ RefAt syn st F env n sp := by
  constructor
  · rintro ⟨r, hr, hp, rfl, rfl, rfl⟩
    obtain ⟨v, hv, h⟩ := (mem_refOccs_template syn st c r).mp ⟨hr, hp⟩
    refine ⟨scopedOf v, (fragVisits_iff st c _).mp ⟨v, hv, rfl⟩, ?_⟩
    rcases h with ⟨nd, hn, hf, hx⟩ | h
    · obtain ⟨fr, ht, he⟩ := (nodeFrags_iff st v.env v.ancestors nd _ _).mp ⟨_, hf, rfl, rfl⟩
      rw [he]
      exact .expression nd _ fr r.ref hn ht hx
    · obtain ⟨he, e, hn, hnr⟩ := (nameRefs_iff v _ _ _).mp ⟨r, h, rfl, rfl, rfl⟩
      rw [he]
      exact .name e _ _ hn hnr
  · rintro ⟨F, hF, h⟩
    obtain ⟨v, hv, rfl⟩ := (fragVisits_iff st c F).mpr hF
    cases h with
    | expression nd e fr r hn ht hr =>
      obtain ⟨f, hf, rfl, he⟩ := (nodeFrags_iff st v.env v.ancestors nd e _).mpr ⟨fr, ht, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_refOccs_template syn st c ⟨r, f⟩).mpr ⟨v, hv, .inl ⟨nd, hn, hf, hr⟩⟩
      exact ⟨_, h1, h2, he, rfl, rfl⟩
    | name e _ _ hn hnr =>
      obtain ⟨r, hr, he, h⟩ := (nameRefs_iff v v.env n sp).mpr ⟨rfl, e, hn, hnr⟩
      obtain ⟨h1, h2⟩ := (mem_refOccs_template syn st c r).mpr ⟨v, hv, .inr hr⟩
      exact ⟨r, h1, h2, he, h⟩

end SvelteStatic.Pkg03Scoping01
