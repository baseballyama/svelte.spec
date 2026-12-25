/-
  Annex D.3 (SvelteStatic), package 13-transitions-01: the fragments of a template and what each
  of them belongs to (sec-fragments, sec-each-block-syntax).

  The placement rules of `animate:` (animate.placement, animate.missing-key) speak about "a node of
  the body fragment or of the `{:else}` fragment of an each block". `Frag c o ns` says that `ns` is
  a fragment of the template of `c` that belongs to `o`: the root, an element, the body or the
  `{:else}` clause of a given each block, or a clause of another block. It is defined on the
  structure of the template and does not mention the walk of the model. `frag_iff` proves that the
  fragments that `check` visits (`fragVisits`), with the kind that the rules read (`FragKind`), are
  exactly these.
-/
import SvelteStatic.Pkg15Components02Walk

namespace SvelteStatic.Pkg13Transitions01

open SvelteCore SvelteStatic.A11y SvelteStatic.Rows

/-- What a fragment of a template belongs to (sec-fragments): it is the root fragment, the content
    of an element, the body or the `{:else}` fragment of an each block (sec-each-block-syntax), or a
    fragment of an if, await, key or snippet block. -/
inductive Owner where
  | root
  | element (e : Element)
  | eachBody (b : EachBlock)
  | eachElse (b : EachBlock)
  | block

/-- `Nested n o ns`: the node `n` has the fragment `ns` directly inside it, which belongs to `o`
    (sec-elements-syntax, sec-blocks-syntax). -/
inductive Nested : Node → Owner → List Node → Prop where
  | element (e : Element) : Nested (.element e) (.element e) e.children
  | ifBranch {b : IfBlock} {br : IfBranch} : br ∈ b.branches → Nested (.ifBlock b) .block br.body
  | ifElse {b : IfBlock} {ns : List Node} : b.alternate = some ns → Nested (.ifBlock b) .block ns
  | eachBody (b : EachBlock) : Nested (.eachBlock b) (.eachBody b) b.body
  | eachElse {b : EachBlock} {ns : List Node} :
      b.fallback = some ns → Nested (.eachBlock b) (.eachElse b) ns
  | pending {b : AwaitBlock} {ns : List Node} :
      b.pending = some ns → Nested (.awaitBlock b) .block ns
  | thenClause {b : AwaitBlock} {cl : AwaitClause} :
      b.thenClause = some cl → Nested (.awaitBlock b) .block cl.body
  | catchClause {b : AwaitBlock} {cl : AwaitClause} :
      b.catchClause = some cl → Nested (.awaitBlock b) .block cl.body
  | key (b : KeyBlock) : Nested (.keyBlock b) .block b.body
  | snippet (b : SnippetBlock) : Nested (.snippetBlock b) .block b.body

/-- `Frag c o ns`: `ns` is a fragment of the template of `c`, at any depth, and belongs to `o`
    (sec-fragments). -/
inductive Frag (c : Component) : Owner → List Node → Prop where
  | root : Frag c .root c.fragment
  | nested {o o' : Owner} {ns ns' : List Node} {n : Node} :
      Frag c o ns → n ∈ ns → Nested n o' ns' → Frag c o' ns'

/-- The kind that the walk of the model gives to a fragment that belongs to `o` (`FragKind`): for
    the fragments of an each block it records whether the block has a key expression and how many
    significant nodes its body has (animate.placement, animate.missing-key). -/
def Matches : Owner → FragKind → Prop
  | .root, k => k = .root
  | .element e, k => k = .children e.form e.name (hasSlotAttr e.attributes)
  | .eachBody b, k => k = .eachBody b.key.isSome (b.body.filter nodeSignificant).length
  | .eachElse b, k => k = .eachElse b.key.isSome (b.body.filter nodeSignificant).length
  | .block, k => k = .ifBranch ∨ k = .ifElse ∨ k = .awaitPending ∨ k = .awaitThen ∨
      k = .awaitCatch ∨ k = .keyBody ∨ k = .snippetBody

/-- A fragment directly inside a node is visited with the node, with its kind, followed by the
    fragments nested in it. -/
theorem nested_visit (st : JsStatic) {n : Node} {o : Owner} {ns : List Node} (h : Nested n o ns)
    (env : Env) (anc : List Anc) (ign : List String) :
    ∃ v ∈ visitNode st env anc ign n, v.nodes = ns ∧ Matches o v.kind ∧
      ∃ env' anc', ∀ w ∈ visitNodes st env' anc' ign [] ns, w ∈ visitNode st env anc ign n := by
  have pack : ∀ (hd : FragVisit) (env' : Env) (anc' : List Anc) (l : List FragVisit),
      hd.nodes = ns → Matches o hd.kind →
      (∀ w ∈ hd :: visitNodes st env' anc' ign [] ns, w ∈ l) →
      ∃ v ∈ l, v.nodes = ns ∧ Matches o v.kind ∧
        ∃ env' anc', ∀ w ∈ visitNodes st env' anc' ign [] ns, w ∈ l := fun hd env' anc' l h1 h2 h3 =>
    ⟨hd, h3 hd List.mem_cons_self, h1, h2, env', anc',
      fun w hw => h3 w (List.mem_cons_of_mem _ hw)⟩
  cases h with
  | element e =>
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    simp only [visitNode, visitElement]
    refine pack _ _ _ _ ?_ ?_ (fun w hw => hw) <;> simp [Matches]
  | @ifBranch b br hb =>
    obtain ⟨test, body, bsp⟩ := br
    obtain ⟨branches, alternate, sp⟩ := b
    simp only [visitNode, visitIf]
    refine pack _ _ _ _ ?_ ?_ (fun w hw => List.mem_append_left _
      (visitBranches_sub st env _ ign _ branches hb w (by simpa only [visitBranch] using hw))) <;>
      simp [Matches]
  | @ifElse b ns hb =>
    obtain ⟨branches, alternate, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitIf, visitElse]
    refine pack _ _ _ _ ?_ ?_ (fun w hw => List.mem_append_right _ hw) <;> simp [Matches]
  | eachBody b =>
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    simp only [visitNode, visitEach]
    refine pack _ _ _ _ ?_ ?_ (fun w hw => List.mem_append_left _ hw) <;> simp [Matches]
  | @eachElse b ns hb =>
    obtain ⟨expr, ctx, idx, key, body, fallback, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitEach, visitEachElse]
    refine pack _ _ _ _ ?_ ?_ (fun w hw => List.mem_append_right _ hw) <;> simp [Matches]
  | @pending b ns hb =>
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    simp only at hb; subst hb
    simp only [visitNode, visitAwait, visitPending]
    refine pack _ _ _ _ ?_ ?_
      (fun w hw => List.mem_append_left _ (List.mem_append_left _ hw)) <;> simp [Matches]
  | @thenClause b cl hb =>
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    obtain ⟨pat, body, inOpen, csp⟩ := cl
    simp only at hb; subst hb
    simp only [visitNode, visitAwait, visitClause]
    refine pack _ _ _ _ ?_ ?_
      (fun w hw => List.mem_append_left _ (List.mem_append_right _ hw)) <;> simp [Matches]
  | @catchClause b cl hb =>
    obtain ⟨expr, pending, th, ca, sp⟩ := b
    obtain ⟨pat, body, inOpen, csp⟩ := cl
    simp only at hb; subst hb
    simp only [visitNode, visitAwait, visitClause]
    refine pack _ _ _ _ ?_ ?_ (fun w hw => List.mem_append_right _ hw) <;> simp [Matches]
  | key b =>
    obtain ⟨expr, body, sp⟩ := b
    simp only [visitNode, visitKey]
    refine pack _ _ _ _ ?_ ?_ (fun w hw => hw) <;> simp [Matches]
  | snippet b =>
    obtain ⟨name, tps, params, body, sp⟩ := b
    simp only [visitNode, visitSnippet]
    refine pack _ _ _ _ ?_ ?_ (fun w hw => hw) <;> simp [Matches]

/-- Every fragment of the template is visited, with its kind. -/
theorem visit_of_frag (st : JsStatic) {c : Component} {o : Owner} {ns : List Node}
    (h : Frag c o ns) :
    ∃ v ∈ fragVisits st c, v.nodes = ns ∧ Matches o v.kind ∧
      ∃ env anc ign, ∀ w ∈ visitNodes st env anc ign [] ns, w ∈ fragVisits st c := by
  induction h with
  | root =>
    simp only [fragVisits]
    exact ⟨_, List.mem_cons_self, rfl, rfl, _, _, _, fun w hw => List.mem_cons_of_mem _ hw⟩
  | @nested o o' ns ns' n _ hn hs ih =>
    obtain ⟨_, _, _, _, env, anc, ign, hsub⟩ := ih
    obtain ⟨i, hi⟩ := visitNodes_sub st env anc n (by cases hs <;> rfl) ns hn ign []
    obtain ⟨v, hv, h1, h2, env', anc', h3⟩ := nested_visit st hs env anc i
    exact ⟨v, hsub _ (hi _ hv), h1, h2, env', anc', i, fun w hw => hsub _ (hi _ (h3 _ hw))⟩

/-- The converse, for the fragments visited below a fragment of the template. -/
theorem frag_of_visitNodes (st : JsStatic) (c : Component) (env : Env) (anc : List Anc)
    (ign pend : List String) (ns : List Node) (h : ∃ o, ∃ ns', Frag c o ns' ∧ ∀ n ∈ ns, n ∈ ns') :
    ∀ v ∈ visitNodes st env anc ign pend ns, ∃ o, Frag c o v.nodes ∧ Matches o v.kind := by
  revert h
  let Good (l : List FragVisit) : Prop := ∀ v ∈ l, ∃ o, Frag c o v.nodes ∧ Matches o v.kind
  let In (n : Node) : Prop := ∃ o ns, Frag c o ns ∧ n ∈ ns
  let Sub (l : List Node) : Prop := ∃ o, ∃ ns', Frag c o ns' ∧ ∀ n ∈ l, n ∈ ns'
  have step : ∀ {n o ns}, In n → Nested n o ns → Frag c o ns :=
    fun ⟨_, _, h, hn⟩ hs => .nested h hn hs
  have self : ∀ {o ns}, Frag c o ns → Sub ns := fun h => ⟨_, _, h, fun _ hn => hn⟩
  have gcons : ∀ {v : FragVisit} {l : List FragVisit} {o : Owner}, Frag c o v.nodes →
      Matches o v.kind → Good l → Good (v :: l) := by
    intro v l o h1 h2 h3 w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨o, h1, h2⟩
    · exact h3 w hw
  have gapp : ∀ {l l' : List FragVisit}, Good l → Good l' → Good (l ++ l') := by
    intro l l' h h' w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact h w hw
    · exact h' w hw
  have gnil : Good [] := fun _ h => by cases h
  refine visitNodes.induct st
    (motive_1 := fun env anc ign n => In n → Good (visitNode st env anc ign n))
    (motive_2 := fun env anc ign b => In (.snippetBlock b) → Good (visitSnippet st env anc ign b))
    (motive_3 := fun env anc ign pend ns => Sub ns → Good (visitNodes st env anc ign pend ns))
    (motive_4 := fun env anc ign b => In (.keyBlock b) → Good (visitKey st env anc ign b))
    (motive_5 := fun env anc ign b => In (.awaitBlock b) → Good (visitAwait st env anc ign b))
    (motive_6 := fun env anc ign form kind cl => (∀ cl', cl = some cl' → Frag c .block cl'.body) →
      Matches .block kind → Good (visitClause st env anc ign form kind cl))
    (motive_7 := fun env anc ign p => (∀ ns, p = some ns → Frag c .block ns) →
      Good (visitPending st env anc ign p))
    (motive_8 := fun env anc ign b => In (.eachBlock b) → Good (visitEach st env anc ign b))
    (motive_9 := fun env anc ign keyed size p => (∀ ns, p = some ns → ∃ b, Frag c (.eachElse b) ns ∧
        keyed = b.key.isSome ∧ size = (b.body.filter nodeSignificant).length) →
      Good (visitEachElse st env anc ign keyed size p))
    (motive_10 := fun env anc ign b => In (.ifBlock b) → Good (visitIf st env anc ign b))
    (motive_11 := fun env anc ign p => (∀ ns, p = some ns → Frag c .block ns) →
      Good (visitElse st env anc ign p))
    (motive_12 := fun env anc ign bs => (∀ br ∈ bs, Frag c .block br.body) →
      Good (visitBranches st env anc ign bs))
    (motive_13 := fun env anc ign br => Frag c .block br.body → Good (visitBranch st env anc ign br))
    (motive_14 := fun env anc ign e => In (.element e) → Good (visitElement st env anc ign e))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    env anc ign pend ns
  -- visitNode
  · intros; rename_i ih h; exact ih h
  · intros; rename_i ih h; exact ih h
  · intros; rename_i ih h; exact ih h
  · intros; rename_i ih h; exact ih h
  · intros; rename_i ih h; exact ih h
  · intros; rename_i ih h; exact ih h
  · intro t env anc ign h1 h2 h3 h4 h5 h6 _ v hv
    cases t <;> simp_all [visitNode]
  -- visitElement
  · intro env anc ign form name nsp attrs children ending sp
    intros; rename_i ih h
    have hf := step h (.element _)
    simp only [visitElement]
    exact gcons hf rfl (ih (self hf))
  -- visitBranch
  · intro env anc ign test body sp
    intros; rename_i ih h
    simp only [visitBranch]
    exact gcons h (.inl rfl) (ih (self h))
  -- visitIf
  · intro env anc ign branches alternate sp ih1 ih2 h
    simp only [visitIf]
    exact gapp (ih1 (fun br hbr => step h (.ifBranch hbr)))
      (ih2 (fun ns hn => step h (.ifElse hn)))
  -- visitEach
  · intro env anc ign expr ctx idx key body fallback sp
    intros; rename_i ih1 ih2 h
    have hf := step h (.eachBody _)
    simp only [visitEach]
    exact gapp (gcons hf rfl (ih1 (self hf)))
      (ih2 (fun ns hn => ⟨_, step h (.eachElse hn), rfl, rfl⟩))
  -- visitAwait
  · intro env anc ign expr pending th ca sp
    intros; rename_i ih1 ih2 ih3 h
    simp only [visitAwait]
    exact gapp (gapp (ih1 (fun ns hn => step h (.pending hn)))
      (ih2 (fun cl hn => step h (.thenClause hn)) (by simp [Matches])))
      (ih3 (fun cl hn => step h (.catchClause hn)) (by simp [Matches]))
  -- visitKey
  · intro env anc ign expr body sp
    intros; rename_i ih h
    have hf := step h (.key _)
    simp only [visitKey]
    exact gcons hf (by simp [Matches]) (ih (self hf))
  -- visitSnippet
  · intro env anc ign name tps params body sp
    intros; rename_i ih h
    have hf := step h (.snippet _)
    simp only [visitSnippet]
    exact gcons hf (by simp [Matches]) (ih (self hf))
  -- visitNodes
  · intro env anc ign pend _; simpa only [visitNodes] using gnil
  · intro env anc ign pend ns cm ih ⟨o, ns', h, hs⟩
    simp only [visitNodes]
    exact ih ⟨o, ns', h, fun n hn => hs n (List.mem_cons_of_mem _ hn)⟩
  · intro env anc ign pend ns t ih ⟨o, ns', h, hs⟩
    simp only [visitNodes]
    exact ih ⟨o, ns', h, fun n hn => hs n (List.mem_cons_of_mem _ hn)⟩
  · intro env anc ign pend n ns h1 h2 ih1 ih2 ⟨o, ns', h, hs⟩
    have hg : Good (visitNode st env anc (ign ++ pend) n ++ visitNodes st env anc ign [] ns) :=
      gapp (ih1 ⟨o, ns', h, hs n List.mem_cons_self⟩)
        (ih2 ⟨o, ns', h, fun n hn => hs n (List.mem_cons_of_mem _ hn)⟩)
    cases n with
    | comment cm => exact (h1 cm rfl).elim
    | text t => exact (h2 t rfl).elim
    | _ => simpa only [visitNodes] using hg
  -- visitBranches
  · intro env anc ign _; simpa only [visitBranches] using gnil
  · intro env anc ign br brs ih1 ih2 h
    simp only [visitBranches]
    exact gapp (ih1 (h br List.mem_cons_self))
      (ih2 (fun b hb => h b (List.mem_cons_of_mem _ hb)))
  -- visitPending
  · intro env anc ign _; simpa only [visitPending] using gnil
  · intro env anc ign body
    intros; rename_i ih h
    have hf := h body rfl
    simp only [visitPending]
    exact gcons hf (by simp [Matches]) (ih (self hf))
  -- visitEachElse
  · intro env anc ign keyed size _; simpa only [visitEachElse] using gnil
  · intro env anc ign keyed size body
    intros; rename_i ih h
    obtain ⟨b, hf, hk, hs⟩ := h body rfl
    simp only [visitEachElse]
    exact gcons hf (by rw [hk, hs]; rfl) (ih (self hf))
  -- visitElse
  · intro env anc ign _; simpa only [visitElse] using gnil
  · intro env anc ign body
    intros; rename_i ih h
    have hf := h body rfl
    simp only [visitElse]
    exact gcons hf (by simp [Matches]) (ih (self hf))
  -- visitClause
  · intro env anc ign form kind _ _; simpa only [visitClause] using gnil
  · intro env anc ign form kind pat body inOpen sp
    intros; rename_i ih h hk
    have hf := h _ rfl
    simp only [visitClause]
    exact gcons hf hk (ih (self hf))

/-- **The fragments that the rules see are the fragments of the template, with what they belong
    to** (sec-fragments): for every relation between nodes and kinds that does not distinguish the
    clauses of if, await, key and snippet blocks, a visited fragment satisfies it exactly when a
    fragment of the template does. -/
theorem frag_iff (st : JsStatic) (c : Component) (P : List Node → FragKind → Prop)
    (hP : ∀ ns k k', Matches .block k → Matches .block k' → P ns k → P ns k') :
    (∃ v ∈ fragVisits st c, P v.nodes v.kind) ↔
      ∃ o ns k, Frag c o ns ∧ Matches o k ∧ P ns k := by
  constructor
  · rintro ⟨v, hv, h⟩
    simp only [fragVisits, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨.root, _, _, .root, rfl, h⟩
    · obtain ⟨o, h1, h2⟩ := frag_of_visitNodes st c _ _ _ _ _
        ⟨.root, _, .root, fun _ hn => hn⟩ v hv
      exact ⟨o, _, _, h1, h2, h⟩
  · rintro ⟨o, ns, k, hf, hk, h⟩
    obtain ⟨v, hv, rfl, h2, -⟩ := visit_of_frag st hf
    -- the kind of a fragment is determined by its owner, except for the clauses of other blocks
    cases o with
    | block => exact ⟨v, hv, hP _ _ _ hk h2 h⟩
    | _ => exact ⟨v, hv, by rw [show v.kind = k from h2.trans hk.symm]; exact h⟩

/-- An element is a node of a fragment of the template exactly when it occurs in the template
    (`InTemplate`). -/
theorem inTemplate_iff (c : Component) (e : Element) :
    Pkg15Components02.InTemplate c e ↔ ∃ o ns, Frag c o ns ∧ Node.element e ∈ ns := by
  let st : JsStatic := { boundNames := fun _ => [], site := fun _ => ⟨[], .root, false, false⟩ }
  rw [← Pkg15Components02.mem_fragVisits_iff st c e, frag_iff st c (fun ns _ => Node.element e ∈ ns)
    (fun _ _ _ _ _ h => h)]
  constructor
  · rintro ⟨o, ns, k, hf, -, h⟩; exact ⟨o, ns, hf, h⟩
  · rintro ⟨o, ns, hf, h⟩
    obtain ⟨v, -, -, hk, -⟩ := visit_of_frag st hf
    exact ⟨o, ns, _, hf, hk, h⟩

end SvelteStatic.Pkg13Transitions01
