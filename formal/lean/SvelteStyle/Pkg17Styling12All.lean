/-
  Annex D.8 (SvelteStyle), work package 17-styling-12: nested `style` elements in every construct of the template
  (css.nested-style.as-is, css.nested-style.raw-text, css.nested-style.server): snippet blocks, render tags, the
  content of component elements, `{@const}`, `{@html}`, `<svelte:element>` and `<svelte:boundary>`, which
  `lowProg` leaves out.

  `allProg` is the lowering of `SvelteRender/Pkg02Markup08.lean` (with a snippet table) with the content of an
  element named exactly `style` or `script` as one raw text, and with `svelte:head`. `every_sheet`: in every
  instance that a run reaches, boundaries that failed included, each `style` element of the document has the raw
  text of a `style` element of the source, unchanged. `server_every`: so has each one of the server output, at its
  position. `update_sheets` (`Pkg17Styling12Shows.lean`) gives the life cycle for the same programs.
-/
import SvelteStyle.Pkg17Styling12Server
import SvelteRender.Pkg02Markup08Comments
import SvelteRender.Fresh
import SvelteSyntax.Pkg02Markup02Build

namespace SvelteStyle.Pkg17Styling12.All

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteRender.Pkg02Markup08 (localName rawOf scriptKids isRun partsOf snippetsOf allocGroup tagExpr
  MadeS Made MadeL made_shape made_text lm_bind lm_pure lm_lift lm_throw)
open SvelteSyntax.Pkg02Markup02 (fragmentsOf Occurs)

/-! ## The lowering of every construct -/

/-- The nodes that the lowering leaves out: declaration tags, and `svelte:window`, `svelte:document` and
    `svelte:body`, which have no content. -/
def leftOut : Node → Bool
  | .declarationTag _ => true
  | .element e => match e.form with
    | .special .window | .special .document | .special .body => true
    | _ => false
  | _ => false

section
variable (comps : List String) (renderCall : Js → Option (String × List Js × Bool))

mutual
/-- Lower a fragment (sec-instantiatefragment): const tags and snippet blocks, the `svelte:head` elements, then the
    nodes that CleanFragmentNodes gives. -/
def allFrag : Nat → FCtx → PKind → List Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | n + 1, f, parent, nodes =>
    if nodes.any leftOut then throw "unsupported node"
    else do
      let group ← allocGroup (snippetsOf nodes) []
      let decls ← allDecls n (f.resetC (fragNs f.cls f.inh parent nodes)) group nodes
      let heads ← allHeads n nodes
      let body ← allRuns n (f.below (fragNs f.cls f.inh parent nodes)) (fragNs f.cls f.inh parent nodes)
        (cleanN (wctx f (fragNs f.cls f.inh parent nodes)) nodes)
      pure (decls ++ (heads ++ body))

/-- Const tags and snippet blocks (sec-const-tag, sec-snippet-block). -/
def allDecls : Nat → FCtx → List (String × Nat) → List Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | _ + 1, _, _, [] => pure []
  | n + 1, f, group, nd :: rest => do
    let tail ← allDecls n f group rest
    match nd with
    | .constTag t => pure (.constTag t.pattern t.init :: tail)
    | .snippetBlock b => do
      let body ← allFrag n f .rootLike b.body
      register ((group.lookup b.name.name).getD 0)
        { params := paramsOf b.parameters, body := body, group := group }
      pure (.snippet b.name.name ((group.lookup b.name.name).getD 0) :: tail)
    | _ => pure tail

/-- The `svelte:head` elements of a fragment (sec-svelte-head). -/
def allHeads : Nat → List Node → LM (List RNode)
  | 0, _ => throw "lowering bound exhausted"
  | _ + 1, [] => pure []
  | n + 1, nd :: rest => do
    let tail ← allHeads n rest
    match nd with
    | .element e =>
      if e.form = .special .head then do
        let kids ← allFrag n {} .rootLike e.children
        pure (.element .html "svelte:head" [] kids :: tail)
      else pure tail
    | _ => pure tail

/-- Text runs and the other nodes, in order (markup.fragment.order). -/
def allRuns : Nat → FCtx → Ns → List Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | _ + 1, _, _, [] => pure []
  | n + 1, f, fns, nd :: rest =>
    if isRun nd then do
      let tail ← allRuns n f fns (rest.dropWhile isRun)
      pure (.text (partsOf (nd :: rest.takeWhile isRun)) :: tail)
    else do
      let r ← allNode n f fns nd
      let tail ← allRuns n f fns rest
      pure (r ++ tail)

/-- One node that renders in place (sec-instantiatefragment step 2.a). The content of an element with raw text is
    one text with that raw text (css.nested-style.as-is, css.nested-style.raw-text). -/
def allNode : Nat → FCtx → Ns → Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | n + 1, f, fns, nd =>
    match nd with
    | .htmlTag t => pure [.html t.expr]
    | .renderTag t => match renderCall t.expr with
      | some (fn, args, opt) => pure [.render fn args opt]
      | none => throw "unsupported render tag"
    | .ifBlock b => do
      let alt ← allFrag n f .block (b.alternate.getD [])
      b.branches.foldrM (fun br acc => do
        let body ← allFrag n f .block br.body
        pure [RNode.ifb br.test body acc]) alt
    | .eachBlock b => do
      let body ← allFrag n f .block b.body
      let fb ← allFrag n f .block (b.fallback.getD [])
      pure [.each b.expression b.context (b.index.map (·.name)) b.key body fb]
    | .keyBlock b => do
      let body ← allFrag n f .block b.body
      pure [.key b.expression body]
    | .awaitBlock b => do
      let pend ← allFrag n f .block (b.pending.getD [])
      let tb ← allFrag n f .block ((b.thenClause.map (·.body)).getD [])
      let cb ← allFrag n f .block ((b.catchClause.map (·.body)).getD [])
      pure [.await b.expression pend (b.thenClause.bind (·.pattern)) tb (b.catchClause.bind (·.pattern)) cb
        b.catchClause.isSome]
    | .element e => match e.form with
      | .regular =>
        if localName e.name (elemNs e.name fns f.encl) = "noscript" ∨
            (localName e.name (elemNs e.name fns f.encl) = "style" ∧ e.name ≠ "style") then
          throw "unsupported element"
        else do
          liftM (checkBindings e.name e.attributes)
          let attrs ← liftM (lowerAttrs e.attributes)
          if isRaw e.name then
            pure [.element (elemNs e.name fns f.encl) (localName e.name (elemNs e.name fns f.encl)) attrs
              (scriptKids e.children)]
          else do
            let kids ← allFrag n
              (f.inside e.name (elemNs e.name fns f.encl)
                (ofM (Markup.childNs e.name (clsU f.cls e.name e.children))))
              (.regular e.name (clsU f.cls e.name e.children)) e.children
            pure [.element (elemNs e.name fns f.encl) (localName e.name (elemNs e.name fns f.encl)) attrs kids]
      | .component => do
        liftM (checkComp comps e)
        let props ← liftM (compProps e.attributes)
        let group ← allocGroup (snippetsOf e.children) []
        let _ ← allDecls n (f.resetC fns) group e.children
        if passesContent f.preserve e.attributes e.children then do
          let sid ← alloc
          let body ← allFrag n (f.resetC fns) .rootLike
            (e.children.filter (fun nd => match nd with | .snippetBlock _ => false | _ => true))
          register sid { params := none, body := body, group := group }
          pure [.comp e.name props (group.filter (fun g => g.1 != "children") ++ [("children", sid)])]
        else pure [.comp e.name props group]
      | .special .element => match tagExpr e.attributes with
        | none => throw "svelte:element: the tag must be an expression"
        | some tagE => do
          let attrs ← liftM (lowerAttrs (e.attributes.filter (fun a => !isAttrNamed "this" a)))
          let kids ← allFrag n { f.resetC f.seNs with seNs := f.seNs } (.fixed f.seNs) e.children
          pure [.dynamic f.seNs tagE attrs kids]
      | .special .boundary =>
        if !e.attributes.isEmpty then throw "unsupported: attributes of svelte:boundary"
        else do
          let group ← allocGroup (snippetsOf e.children) []
          let _ ← allDecls n (f.resetC fns) group e.children
          let kids ← allFrag n f .block (e.children.filter (fun nd => match nd with
            | .snippetBlock b => b.name.name != "failed" && b.name.name != "pending"
            | _ => true))
          pure [.boundary (group.lookup "failed") kids]
      | _ => throw "unsupported element"
    | _ => throw "unsupported node"
end

/-- Lower the components of a program, with the options of their `<svelte:options>` (sec-annex-d-render-core). -/
def allComps : List (String × Decl) → LM (List (String × CompDef))
  | [] => pure []
  | (name, d) :: rest => do
    let body ← allFrag comps renderCall 100000
      { inh := (runOptions d.2).ns, cls := { seCls := clsOfNs (runOptions d.2).ns },
        seNs := (runOptions d.2).ns, optNs := (runOptions d.2).ns,
        preserve := (runOptions d.2).preserveWhitespace } .rootLike d.2
    let tail ← allComps rest
    pure ((name, { props := d.1, body := body }) :: tail)

end

/-- The program of a list of components (sec-annex-d-render-core), with its snippets. -/
def allProg (renderCall : Js → Option (String × List Js × Bool)) (cs : List (String × Decl)) :
    Except String Prog := do
  let (comps, st) ← (allComps (cs.map (·.1)) renderCall cs).run {}
  pure { snippets := st.snippets, comps := comps }

/-! ## The style elements of the source -/

/-- `Contains l n`: the node `n` is in the fragment `l`, at any depth: also in blocks, snippet blocks, components and
    special elements (source.structure.nested-style). -/
inductive Contains (l : List Node) : Node → Prop
  | here {n : Node} : n ∈ l → Contains l n
  | inside {p n : Node} {k : List Node} : Contains l p → k ∈ fragmentsOf p → n ∈ k → Contains l n

/-- A node in the template of a component is one of those that `nested_content` speaks about. -/
theorem contains_occurs {c : Component} {n : Node} (h : Contains c.fragment n) : ∃ m, Occurs c m n := by
  induction h with
  | here h => exact ⟨_, .template h⟩
  | inside _ hk hn ih => obtain ⟨m, ih⟩ := ih; exact ⟨_, .inside ih hk hn⟩

/-- `RawIn l s`: `s` is the raw text of a `style` element of the fragment `l`, at any depth. -/
def RawIn (l : List Node) (s : String) : Prop :=
  ∃ e, Contains l (.element e) ∧ e.form = .regular ∧ e.name = "style" ∧ s = rawOf e.children

/-- The raw text of every `style` element of a fragment satisfies `A`. -/
def In (A : String → Prop) (l : List Node) : Prop := ∀ s, RawIn l s → A s

variable {A : String → Prop}

theorem in_nil : In A [] := by
  rintro s ⟨e, h, _⟩
  exfalso
  generalize Node.element e = n at h
  induction h with
  | here h => cases h
  | inside _ _ _ ih => exact ih

theorem in_frag {l k : List Node} {p : Node} (h : In A l) (hp : p ∈ l) (hk : k ∈ fragmentsOf p) : In A k := by
  rintro s ⟨e, hc, h1, h2, h3⟩
  refine h s ⟨e, ?_, h1, h2, h3⟩
  generalize Node.element e = n at hc
  induction hc with
  | here hn => exact .inside (.here hp) hk hn
  | inside _ hk' hn ih => exact .inside ih hk' hn

theorem in_getD {l : List Node} {p : Node} {o : Option (List Node)} (h : In A l) (hp : p ∈ l)
    (hk : ∀ k, o = some k → k ∈ fragmentsOf p) : In A (o.getD []) := by
  cases o with
  | none => exact in_nil
  | some k => exact in_frag h hp (hk k rfl)

/-- White space processing keeps the elements and blocks, with their content (sec-cleanfragmentnodes). -/
theorem in_from {a b : List Node} (hf : From a b) (h : In A a) : In A b := by
  rintro s ⟨e, hc, h1, h2, h3⟩
  refine h s ⟨e, ?_, h1, h2, h3⟩
  have key : ∀ n, Contains b n → isTextN n = true ∨ Contains a n := by
    intro n hn
    induction hn with
    | here hn =>
      rcases hf _ hn with ⟨h, _⟩ | ⟨t, _, s, rfl, ht⟩
      · exact .inr (.here h)
      · rw [isTextN_setText]; exact .inl ht
    | inside _ hk hn ih =>
      rcases ih with ih | ih
      · revert ih hk; rename_i p _ _ _; cases p <;> simp [isTextN, fragmentsOf]
      · exact .inr (.inside ih hk hn)
  rcases key _ hc with h | h
  · simp [isTextN] at h
  · exact h

theorem in_sub {a b : List Node} (hs : ∀ x ∈ b, x ∈ a) (h : In A a) : In A b := in_from (From_sub hs) h

/-! ## The style elements of the core language -/

mutual
/-- Every regular element `style` of a node of the core language has one raw text that satisfies `A` as its whole
    content (css.nested-style.as-is). -/
def okN (A : String → Prop) : RNode → Prop
  | .element _ t _ cs => (t = "style" → ∃ ch, cs = scriptKids ch ∧ A (rawOf ch)) ∧ okL A cs
  | .dynamic _ _ _ cs => okL A cs
  | .ifb _ c a => okL A c ∧ okL A a
  | .each _ _ _ _ b f => okL A b ∧ okL A f
  | .key _ b => okL A b
  | .await _ p _ t _ c _ => okL A p ∧ okL A t ∧ okL A c
  | .boundary _ cs => okL A cs
  | _ => True
/-- `okN` for a list of nodes. -/
def okL (A : String → Prop) : List RNode → Prop
  | [] => True
  | x :: xs => okN A x ∧ okL A xs
end

theorem okL_append {a b : List RNode} (h1 : okL A a) (h2 : okL A b) : okL A (a ++ b) := by
  induction a with
  | nil => exact h2
  | cons x a ih => exact ⟨h1.1, ih h1.2⟩

theorem okL_script (ch : List Node) : okL A (scriptKids ch) := by
  unfold scriptKids; split <;> simp [okL, okN]

/-- Every snippet body registered so far satisfies `okL`. -/
def SOk (A : String → Prop) (s : LState) : Prop := ∀ p ∈ s.snippets, okL A p.2.body

/-- A run of the lowering that starts from `SOk` ends with `SOk`, and its result satisfies `Q`. -/
def Runs (A : String → Prop) {α : Type} (m : LM α) (Q : α → Prop) : Prop :=
  ∀ s a s', SOk A s → m s = .ok (a, s') → Q a ∧ SOk A s'

theorem runs_bind {α β : Type} {m : LM α} {k : α → LM β} {Q : α → Prop} {R : β → Prop} (h1 : Runs A m Q)
    (h2 : ∀ a, Q a → Runs A (k a) R) : Runs A (m >>= k) R := by
  intro s b s' hs h
  obtain ⟨a, s1, ha, h⟩ := lm_bind h
  obtain ⟨hq, hs1⟩ := h1 s a s1 hs ha
  exact h2 a hq s1 b s' hs1 h

theorem runs_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Runs A (pure a) Q := by
  intro s b s' hs h'
  obtain ⟨rfl, rfl⟩ := lm_pure h'
  exact ⟨h, hs⟩

theorem runs_throw {α : Type} {e : String} {Q : α → Prop} : Runs A (throw e : LM α) Q :=
  fun _ _ _ _ h => (lm_throw h).elim

theorem runs_lift {α : Type} (x : Except String α) : Runs A (liftM x : LM α) (fun _ => True) := by
  intro s b s' hs h
  obtain ⟨_, rfl⟩ := lm_lift h
  exact ⟨trivial, hs⟩

theorem runs_alloc : Runs A alloc (fun _ => True) := by
  intro s b s' hs h; cases h; exact ⟨trivial, hs⟩

theorem runs_register {sid : Nat} {d : SnipDef} (hd : okL A d.body) : Runs A (register sid d) (fun _ => True) := by
  intro s b s' hs h; cases h
  refine ⟨trivial, fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact hs p hp
  · rw [List.mem_singleton.mp hp]; exact hd

theorem runs_group : ∀ (l : List SnippetBlock) (acc : List (String × Nat)),
    Runs A (allocGroup l acc) (fun _ => True)
  | [], _ => runs_pure trivial
  | _ :: l, _ => runs_bind runs_alloc (fun _ _ => runs_group l _)

theorem runs_foldr {α β : Type} (g : α → β → LM β) (Q : β → Prop) :
    ∀ (l : List α) (b : β), (∀ a ∈ l, ∀ b, Q b → Runs A (g a b) Q) → Q b → Runs A (l.foldrM g b) Q
  | [], _, _, hb => runs_pure hb
  | x :: l, b, hg, hb => by
    rw [List.foldrM_cons]
    exact runs_bind (runs_foldr g Q l b (fun a ha => hg a (List.mem_cons_of_mem _ ha)) hb)
      (fun a ha => hg x List.mem_cons_self a ha)

theorem local_raw {name : String} {ns : Ns} (h : isRaw name = false) (hn : ¬ (localName name ns = "noscript" ∨
    (localName name ns = "style" ∧ name ≠ "style"))) : localName name ns ≠ "style" := by
  intro he
  refine hn (.inr ⟨he, ?_⟩)
  rintro rfl
  revert h; decide

section
variable {comps : List String} {renderCall : Js → Option (String × List Js × Bool)}

/-- **The lowering changes no raw text** (css.nested-style.as-is): every `style` element of its result and of the
    snippet bodies has as its content the raw text of a `style` element of the source. -/
theorem all_ok : ∀ n,
    (∀ f p nodes, In A nodes → Runs A (allFrag comps renderCall n f p nodes) (okL A)) ∧
    (∀ f g nodes, In A nodes → Runs A (allDecls comps renderCall n f g nodes) (okL A)) ∧
    (∀ nodes, In A nodes → Runs A (allHeads comps renderCall n nodes) (okL A)) ∧
    (∀ f fns nodes, In A nodes → Runs A (allRuns comps renderCall n f fns nodes) (okL A)) ∧
    ∀ f fns nd, In A [nd] → Runs A (allNode comps renderCall n f fns nd) (okL A)
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros
    · simp only [allFrag]; exact runs_throw
    · simp only [allDecls]; exact runs_throw
    · simp only [allHeads]; exact runs_throw
    · simp only [allRuns]; exact runs_throw
    · simp only [allNode]; exact runs_throw
  | n + 1 => by
    obtain ⟨hF, hD, hH, hR, hN⟩ := all_ok n
    have tl : ∀ {nd : Node} {rest : List Node}, In A (nd :: rest) → In A rest :=
      fun h => in_sub (fun _ hx => List.mem_cons_of_mem _ hx) h
    refine ⟨fun f p nodes hi => ?_, fun f g nodes hi => ?_, fun nodes hi => ?_, fun f fns nodes hi => ?_,
      fun f fns nd hi => ?_⟩
    · simp only [allFrag]
      split
      · exact runs_throw
      · exact runs_bind (runs_group _ _) (fun _ _ => runs_bind (hD _ _ _ hi) (fun _ h1 =>
          runs_bind (hH _ hi) (fun _ h2 => runs_bind (hR _ _ _ (in_from (cleanN_from _ _) hi)) (fun _ h3 =>
            runs_pure (okL_append h1 (okL_append h2 h3))))))
    · cases nodes with
      | nil => simp only [allDecls]; exact runs_pure trivial
      | cons nd rest =>
        simp only [allDecls]
        refine runs_bind (hD _ _ _ (tl hi)) (fun tail ht => ?_)
        split
        · exact runs_pure ⟨trivial, ht⟩
        · exact runs_bind (hF _ _ _ (in_frag hi List.mem_cons_self (by simp [fragmentsOf]))) (fun body hb =>
            runs_bind (runs_register hb) (fun _ _ => runs_pure ⟨trivial, ht⟩))
        · exact runs_pure ht
    · cases nodes with
      | nil => simp only [allHeads]; exact runs_pure trivial
      | cons nd rest =>
        simp only [allHeads]
        refine runs_bind (hH _ (tl hi)) (fun tail ht => ?_)
        split
        · split
          · exact runs_bind (hF _ _ _ (in_frag hi List.mem_cons_self (by simp [fragmentsOf]))) (fun kids hk =>
              runs_pure ⟨⟨fun h => absurd h (by decide), hk⟩, ht⟩)
          · exact runs_pure ht
        · exact runs_pure ht
    · cases nodes with
      | nil => simp only [allRuns]; exact runs_pure trivial
      | cons nd rest =>
        simp only [allRuns]
        split
        · exact runs_bind (hR _ _ _ (in_sub (fun _ hx => (List.dropWhile_sublist _).subset hx) (tl hi)))
            (fun tail ht => runs_pure ⟨trivial, ht⟩)
        · exact runs_bind (hN _ _ _ (in_sub (by simp) hi)) (fun r h1 => runs_bind (hR _ _ _ (tl hi)) (fun tail h2 =>
            runs_pure (okL_append h1 h2)))
    · have sub : ∀ {k : List Node}, k ∈ fragmentsOf nd → In A k := fun hk => in_frag hi (List.mem_singleton_self _) hk
      cases nd with
      | htmlTag t => simp only [allNode]; exact runs_pure ⟨trivial, trivial⟩
      | renderTag t =>
        simp only [allNode]
        split
        · exact runs_pure ⟨trivial, trivial⟩
        · exact runs_throw
      | ifBlock b =>
        simp only [allNode]
        refine runs_bind (hF _ _ _ (in_getD hi (List.mem_singleton_self _) (by
          intro k hk; simp [fragmentsOf, hk]))) (fun alt ha => runs_foldr _ _ _ _ (fun br hbr acc h1 => ?_) ha)
        exact runs_bind (hF _ _ _ (sub (by
          simp only [fragmentsOf, List.mem_append, List.mem_map]; exact .inl ⟨br, hbr, rfl⟩))) (fun body hb =>
            runs_pure ⟨⟨hb, h1⟩, trivial⟩)
      | eachBlock b =>
        simp only [allNode]
        exact runs_bind (hF _ _ _ (sub (by simp [fragmentsOf]))) (fun _ h1 =>
          runs_bind (hF _ _ _ (in_getD hi (List.mem_singleton_self _) (by intro k hk; simp [fragmentsOf, hk])))
            (fun _ h2 => runs_pure ⟨⟨h1, h2⟩, trivial⟩))
      | keyBlock b =>
        simp only [allNode]
        exact runs_bind (hF _ _ _ (sub (by simp [fragmentsOf]))) (fun _ h1 => runs_pure ⟨h1, trivial⟩)
      | awaitBlock b =>
        simp only [allNode]
        exact runs_bind (hF _ _ _ (in_getD hi (List.mem_singleton_self _) (by
            intro k hk; simp [fragmentsOf, hk]))) (fun _ h1 =>
          runs_bind (hF _ _ _ (in_getD hi (List.mem_singleton_self _) (by
            intro k hk; simp only [fragmentsOf, List.mem_append, hk]; simp))) (fun _ h2 =>
          runs_bind (hF _ _ _ (in_getD hi (List.mem_singleton_self _) (by
            intro k hk; simp only [fragmentsOf, List.mem_append, hk]; simp))) (fun _ h3 =>
            runs_pure ⟨⟨h1, h2, h3⟩, trivial⟩)))
      | element e =>
        have hk : In A e.children := sub (by simp [fragmentsOf])
        have filt : ∀ q : Node → Bool, In A (e.children.filter q) :=
          fun q => in_sub (fun _ hx => (List.mem_filter.mp hx).1) hk
        simp only [allNode]
        split
        · rename_i hform
          split
          · exact runs_throw
          rename_i hok
          refine runs_bind (runs_lift _) (fun _ _ => runs_bind (runs_lift _) (fun attrs _ => ?_))
          split
          · refine runs_pure ⟨⟨fun hs => ⟨e.children, rfl, ?_⟩, okL_script _⟩, trivial⟩
            refine hi _ ⟨e, .here (List.mem_singleton_self _), hform, ?_, rfl⟩
            exact Classical.byContradiction fun hne => hok (.inr ⟨hs, hne⟩)
          · rename_i hr
            exact runs_bind (hF _ _ _ hk) (fun kids h1 =>
              runs_pure ⟨⟨fun hs => absurd hs (local_raw (by simpa using hr) hok), h1⟩, trivial⟩)
        · refine runs_bind (runs_lift _) (fun _ _ => runs_bind (runs_lift _) (fun _ _ =>
            runs_bind (runs_group _ _) (fun _ _ => runs_bind (hD _ _ _ hk) (fun _ _ => ?_))))
          split
          · exact runs_bind runs_alloc (fun _ _ => runs_bind (hF _ _ _ (filt _)) (fun body hb =>
              runs_bind (runs_register hb) (fun _ _ => runs_pure ⟨trivial, trivial⟩)))
          · exact runs_pure ⟨trivial, trivial⟩
        · split
          · exact runs_throw
          · exact runs_bind (runs_lift _) (fun _ _ => runs_bind (hF _ _ _ hk) (fun _ h1 =>
              runs_pure ⟨h1, trivial⟩))
        · split
          · exact runs_throw
          · exact runs_bind (runs_group _ _) (fun _ _ => runs_bind (hD _ _ _ hk) (fun _ _ =>
              runs_bind (hF _ _ _ (filt _)) (fun _ h1 => runs_pure ⟨h1, trivial⟩)))
        · exact runs_throw
      | _ => simp only [allNode]; exact runs_throw

end

/-- Every snippet body and component body of the program satisfies `okL`. -/
def ProgOk (A : String → Prop) (P : Prog) : Prop :=
  (∀ sid d, P.snip sid = some d → okL A d.body) ∧ ∀ name d, P.comp name = some d → okL A d.body

/-- `s` is the raw text of a `style` element of the template of one of the components (css.nested-style.as-is). -/
def SourceText (cs : List (String × Decl)) (s : String) : Prop := ∃ c ∈ cs, RawIn c.2.2 s

theorem allProg_ok {renderCall : Js → Option (String × List Js × Bool)} {cs : List (String × Decl)} {P : Prog}
    (h : allProg renderCall cs = .ok P) : ProgOk (SourceText cs) P := by
  have key : ∀ (l : List (String × Decl)) (names : List String), (∀ c ∈ l, c ∈ cs) →
      Runs (SourceText cs) (allComps names renderCall l) (fun o => ∀ p ∈ o, okL (SourceText cs) p.2.body) := by
    intro l names
    induction l with
    | nil => intro _; exact runs_pure (by simp)
    | cons c l ih =>
      intro hl
      obtain ⟨name, d⟩ := c
      simp only [allComps]
      refine runs_bind ((all_ok 100000).1 _ _ _ (fun s hs => ⟨_, hl _ List.mem_cons_self, hs⟩)) (fun body hb =>
        runs_bind (ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))) (fun tail ht => runs_pure ?_))
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hb
      · exact ht p hp
  unfold allProg at h
  obtain ⟨⟨comps, st⟩, h1, h⟩ := E.bind_ok h
  cases E.pure_ok h
  obtain ⟨hc, hs⟩ := key cs _ (fun _ h => h) {} comps st (by intro p hp; cases hp) h1
  exact ⟨fun sid d hd => hs _ (Pkg02Markup08.lookup_mem hd), fun name d hd => hc _ (Pkg02Markup08.lookup_mem hd)⟩

/-! ## The style elements of an instance -/

section
variable {V : Type} {P : Prog} {C : RCtx V}

mutual
/-- The contents of the `style` elements of an instance that a `style` element of the template made, in tree order;
    an element that `<svelte:element>` made is not one of them, but its content counts. -/
def texts : Inst V → List String
  | .elem _ _ t _ ks => (if t = "style" then [childText (Inst.viewL ks)] else []) ++ textsL ks
  | .ifb _ c | .item _ c | .key _ c | .await _ c | .call _ c | .comp c | .boundary _ c => textsL c
  | .each items _ fb => textsL items ++ textsL fb
  | .dyn _ c => match c with
    | [.elem _ _ _ _ ks] => textsL ks
    | _ => []
  | _ => []
/-- `texts` for a list of instances. -/
def textsL : List (Inst V) → List String
  | [] => []
  | x :: xs => texts x ++ textsL xs
end

mutual
/-- No `<svelte:element>` of an instance made an element named `style`: its content is not raw text. -/
def dynPlain : Inst V → Bool
  | .elem _ _ _ _ ks => dynPlainL ks
  | .ifb _ c | .item _ c | .key _ c | .await _ c | .call _ c | .comp c | .boundary _ c => dynPlainL c
  | .each items _ fb => dynPlainL items && dynPlainL fb
  | .dyn _ c => match c with
    | [.elem _ _ t _ ks] => t != "style" && dynPlainL ks
    | [] => true
    | _ => false
  | _ => true
/-- `dynPlain` for a list of instances. -/
def dynPlainL : List (Inst V) → Bool
  | [] => true
  | x :: xs => dynPlain x && dynPlainL xs
end

theorem textsL_mem {s : String} : ∀ {is : List (Inst V)}, s ∈ textsL is → ∃ x ∈ is, s ∈ texts x
  | [], h => by cases h
  | x :: xs, h => by
    simp only [textsL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, h1, h2⟩ := textsL_mem h; exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩

/-- What the content of a `style` element of the template is in every instance: its raw text
    (css.nested-style.as-is). -/
theorem made_raw {ch : List Node} {ks : List (Inst V)} (h : MadeS P C (scriptKids ch) ks) :
    childText (Inst.viewL ks) = rawOf ch := by
  obtain ⟨s, h⟩ := h
  unfold scriptKids at h
  split at h
  · rename_i he; cases h; rw [he]; rfl
  · cases h with
    | cons h hr =>
      cases hr
      obtain ⟨id, t, rfl, ht⟩ := made_text h
      simp only [textRun] at ht
      cases ht
      simp [Inst.viewL, Inst.view, childText]

mutual
theorem made_ok (hP : ProgOk A P) {sc : Scope V} : ∀ (x : Inst V) (n : RNode), Made P C sc n x → okN A n →
    ∀ s ∈ texts x, A s
  | .text .., _, _, _ => by intro s hs; cases hs
  | .raw .., _, _, _ => by intro s hs; cases hs
  | .none, _, _, _ => by intro s hs; cases hs
  | .elem id ns t d ks, n, h, hn => by
    cases made_shape h with
    | element hk =>
      simp only [okN] at hn
      intro s hs
      simp only [texts, List.mem_append] at hs
      rcases hs with hs | hs
      · split at hs
        · rename_i ht
          obtain ⟨ch, rfl, ha⟩ := hn.1 ht
          rw [List.mem_singleton.mp hs, made_raw hk]; exact ha
        · cases hs
      · exact madeL_ok hP ks _ hk hn.2 s hs
  | .ifb b ks, n, h, hn => by
    cases made_shape h with
    | ifb hk =>
      simp only [okN] at hn
      simp only [texts]
      exact madeL_ok hP ks _ hk (by split <;> simp [hn])
  | .each items on fb, n, h, hn => by
    cases made_shape h with
    | each hi hf =>
      simp only [okN] at hn
      intro s hs
      simp only [texts, List.mem_append] at hs
      rcases hs with hs | hs
      · exact items_ok hP items _ hi hn.1 s hs
      · rcases hf with rfl | hf
        · cases hs
        · exact madeL_ok hP fb _ hf hn.2 s hs
  | .item k c, n, h, hn => by cases made_shape h
  | .key k ks, n, h, hn => by
    cases made_shape h with
    | key hk => simp only [texts]; exact madeL_ok hP ks _ hk (by simpa only [okN] using hn)
  | .await b ks, n, h, hn => by
    cases made_shape h with
    | await hk =>
      simp only [okN] at hn
      simp only [texts]
      rcases hk with hk | hk | hk
      · exact madeL_ok hP ks _ hk hn.1
      · exact madeL_ok hP ks _ hk hn.2.1
      · exact madeL_ok hP ks _ hk hn.2.2
  | .call sid ks, n, h, hn => by
    cases made_shape h with
    | call hd hk => simp only [texts]; exact madeL_ok hP ks _ hk (hP.1 _ _ hd)
  | .comp ks, n, h, hn => by
    cases made_shape h with
    | comp hd hk => simp only [texts]; exact madeL_ok hP ks _ hk (hP.2 _ _ hd)
  | .dyn t [], n, h, hn => by intro s hs; cases hs
  | .dyn t (.elem id ns t' d ks :: []), n, h, hn => by
    cases made_shape h with
    | dynSome hk => simp only [texts]; exact madeL_ok hP ks _ hk (by simpa only [okN] using hn)
  | .dyn t (x :: y :: r), n, h, hn => by cases made_shape h
  | .dyn t [.text ..], n, h, hn => by cases made_shape h
  | .dyn t [.raw ..], n, h, hn => by cases made_shape h
  | .dyn t [.none], n, h, hn => by cases made_shape h
  | .dyn t [.ifb ..], n, h, hn => by cases made_shape h
  | .dyn t [.each ..], n, h, hn => by cases made_shape h
  | .dyn t [.item ..], n, h, hn => by cases made_shape h
  | .dyn t [.key ..], n, h, hn => by cases made_shape h
  | .dyn t [.await ..], n, h, hn => by cases made_shape h
  | .dyn t [.call ..], n, h, hn => by cases made_shape h
  | .dyn t [.comp ..], n, h, hn => by cases made_shape h
  | .dyn t [.dyn ..], n, h, hn => by cases made_shape h
  | .dyn t [.boundary ..], n, h, hn => by cases made_shape h
  | .boundary f ks, n, h, hn => by
    cases made_shape h with
    | boundary hk =>
      simp only [texts]
      rcases hk with hk | ⟨sid, d, hd, hk⟩
      · exact madeL_ok hP ks _ hk (by simpa only [okN] using hn)
      · exact madeL_ok hP ks _ hk (hP.1 _ _ hd)
theorem madeL_ok (hP : ProgOk A P) : ∀ (is : List (Inst V)) (ns : List RNode), MadeS P C ns is → okL A ns →
    ∀ s ∈ textsL is, A s
  | [], _, _, _ => by intro s hs; cases hs
  | x :: xs, _, ⟨_, .cons h hr⟩, hn => by
    intro s hs
    simp only [textsL, List.mem_append] at hs
    simp only [okL] at hn
    rcases hs with hs | hs
    · exact made_ok hP x _ h hn.1 s hs
    · exact madeL_ok hP xs _ ⟨_, hr⟩ hn.2 s hs
theorem items_ok (hP : ProgOk A P) : ∀ (is : List (Inst V)) (body : List RNode),
    (∀ x ∈ is, ∃ k c, x = .item k c ∧ MadeS P C body c) → okL A body → ∀ s ∈ textsL is, A s
  | [], _, _, _ => by intro s hs; cases hs
  | .item k c :: xs, body, h, hn => by
    intro s hs
    simp only [textsL, texts, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨_, _, he, hc⟩ := h _ (List.mem_cons_self ..)
      cases he
      exact madeL_ok hP c body hc hn s hs
    · exact items_ok hP xs body (fun y hy => h y (List.mem_cons_of_mem _ hy)) hn s hs
  | .text .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .raw .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .none :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .elem .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .ifb .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .each .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .key .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .await .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .call .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .comp .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .dyn .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
  | .boundary .. :: _, _, h, _ => by obtain ⟨_, _, he, _⟩ := h _ (List.mem_cons_self ..); cases he
end

/-! ## From the instance to the document -/

mutual
theorem sheets_texts : ∀ x : Inst V, dynPlain x = true → sheetsL (Inst.view x) = texts x
  | .text .., _ => rfl
  | .raw .., _ => rfl
  | .none, _ => rfl
  | .elem _ _ _ _ ks, h => by
    simp only [Inst.view, sheetsL, sheets, texts, List.append_nil,
      sheetsL_texts ks (by simpa only [dynPlain] using h)]
  | .ifb _ c, h | .item _ c, h | .key _ c, h | .await _ c, h | .call _ c, h | .comp c, h | .boundary _ c, h => by
    simp only [Inst.view, texts, sheetsL_texts c (by simpa only [dynPlain] using h)]
  | .each items _ fb, h => by
    simp only [dynPlain, Bool.and_eq_true] at h
    simp only [Inst.view, texts, sheetsL_append, sheetsL_texts items h.1, sheetsL_texts fb h.2]
  | .dyn _ [], _ => rfl
  | .dyn _ (.elem _ _ t _ ks :: []), h => by
    simp only [dynPlain, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [Inst.view, Inst.viewL, sheetsL, sheets, texts, List.append_nil,
      sheetsL_texts ks h.2, ite_eq_right h.1, List.nil_append]
  | .dyn _ (x :: _ :: _), h => by cases x <;> cases h
  | .dyn _ [.text ..], h => by simp [dynPlain] at h
  | .dyn _ [.raw ..], h => by simp [dynPlain] at h
  | .dyn _ [.none], h => by simp [dynPlain] at h
  | .dyn _ [.ifb ..], h => by simp [dynPlain] at h
  | .dyn _ [.each ..], h => by simp [dynPlain] at h
  | .dyn _ [.item ..], h => by simp [dynPlain] at h
  | .dyn _ [.key ..], h => by simp [dynPlain] at h
  | .dyn _ [.await ..], h => by simp [dynPlain] at h
  | .dyn _ [.call ..], h => by simp [dynPlain] at h
  | .dyn _ [.comp ..], h => by simp [dynPlain] at h
  | .dyn _ [.dyn ..], h => by simp [dynPlain] at h
  | .dyn _ [.boundary ..], h => by simp [dynPlain] at h
/-- The `style` elements of the DOM of an instance are those of the instance. -/
theorem sheetsL_texts : ∀ is : List (Inst V), dynPlainL is = true → sheetsL (Inst.viewL is) = textsL is
  | [], _ => rfl
  | x :: xs, h => by
    simp only [dynPlainL, Bool.and_eq_true] at h
    simp only [Inst.viewL, textsL, sheetsL_append, sheets_texts x h.1, sheetsL_texts xs h.2]
end

theorem childText_append (a b : List (Tree V)) : childText (a ++ b) = childText a ++ childText b := by
  induction a with
  | nil => simp [childText]
  | cons t a ih => cases t <;> simp [childText, ih, String.append_assoc]

theorem childText_strip : ∀ ts : List (Tree V), childText (Tree.stripL ts) = childText ts
  | [] => rfl
  | t :: ts => by
    simp only [Tree.stripL, childText_append, childText_strip ts]
    cases t with
    | text s => simp [Tree.strip, childText]
    | raw s => simp [Tree.strip, childText]
    | elem ns t d cs => simp only [Tree.strip]; split <;> simp [childText]

mutual
theorem strip_sub {s : String} : ∀ t : Tree V, s ∈ sheetsL (Tree.strip t) → s ∈ sheets t
  | .text _, h => by simp [Tree.strip, sheetsL, sheets] at h
  | .raw _, h => by simp [Tree.strip, sheetsL, sheets] at h
  | .elem ns t d cs, h => by
    simp only [Tree.strip] at h
    split at h
    · cases h
    · simp only [sheetsL, sheets, List.append_nil, List.mem_append, childText_strip] at h ⊢
      exact h.imp id (stripL_sub cs)
/-- The special elements are not in the body; the rest of a document has no other `style` elements. -/
theorem stripL_sub {s : String} : ∀ ts : List (Tree V), s ∈ sheetsL (Tree.stripL ts) → s ∈ sheetsL ts
  | [], h => h
  | t :: ts, h => by
    simp only [Tree.stripL, sheetsL_append, sheetsL, List.mem_append] at h ⊢
    exact h.imp (strip_sub t) (stripL_sub ts)
end

mutual
theorem specials_sub {s : String} {x : String × EData V × List (Tree V)} : ∀ t : Tree V, x ∈ Tree.specials t →
    s ∈ sheetsL x.2.2 → s ∈ sheets t
  | .text _, h, _ => by simp [Tree.specials] at h
  | .raw _, h, _ => by simp [Tree.specials] at h
  | .elem ns t d cs, h, hs => by
    simp only [Tree.specials, List.mem_append] at h
    simp only [sheets, List.mem_append]
    rcases h with h | h
    · split at h
      · rw [List.mem_singleton.mp h] at hs; exact .inr hs
      · cases h
    · exact .inr (specialsL_sub cs h hs)
theorem specialsL_sub {s : String} {x : String × EData V × List (Tree V)} : ∀ ts : List (Tree V),
    x ∈ Tree.specialsL ts → s ∈ sheetsL x.2.2 → s ∈ sheetsL ts
  | [], h, _ => by cases h
  | t :: ts, h, hs => by
    simp only [Tree.specialsL, List.mem_append] at h
    simp only [sheetsL, List.mem_append]
    exact h.imp (fun h => specials_sub t h hs) (fun h => specialsL_sub ts h hs)
end

theorem sheetsL_flatMap {β : Type} {s : String} {g : β → List (Tree V)} : ∀ {l : List β},
    s ∈ sheetsL (l.flatMap g) → ∃ x ∈ l, s ∈ sheetsL (g x)
  | [], h => by cases h
  | x :: l, h => by
    simp only [List.flatMap_cons, sheetsL_append, List.mem_append] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, h1, h2⟩ := sheetsL_flatMap h; exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩

/-- Every `style` element of the head and of the body of a page is one of the DOM of the instance. -/
theorem page_sub {ts : List (Tree V)} {s : String} (h : s ∈ inHead ts ++ inBody ts) : s ∈ sheetsL ts := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨x, h1, h2⟩ := sheetsL_flatMap h
    exact specialsL_sub ts (List.mem_filter.mp h1).1 (stripL_sub _ h2)
  · exact stripL_sub ts h

/-! ## The theorems -/

theorem reach_made {n : Nat} {p : List Nat} {ns : List RNode} {g : Nat} {is : List (Inst V)}
    (h : Reach P C n p ns g is) : MadeS P C ns is := by
  cases h with
  | mount h => exact Pkg02Markup08.mount_s h
  | update _ _ h => exact Pkg02Markup08.update_s h

/-- **No construct of the template changes the content of a `style` element** (css.nested-style.as-is,
    css.nested-style.raw-text): for every program with snippets, render tags, content of components,
    `<svelte:element>` and boundaries, in every instance that a run reaches (a mount and any updates, also after a
    boundary has failed), the content of each `style` element that the template made is the raw text of a `style`
    element of the source: nothing in it is evaluated, trimmed, scoped, added or removed. -/
theorem every_text {renderCall : Js → Option (String × List Js × Bool)} {cs : List (String × Decl)}
    (h : allProg renderCall cs = .ok P) {name : String} {d : CompDef} (hd : P.comp name = some d) {n : Nat}
    {p : List Nat} {g : Nat} {is : List (Inst V)} (hr : Reach P C n p d.body g is) :
    ∀ s ∈ textsL is, SourceText cs s :=
  have hP := allProg_ok h
  madeL_ok hP is d.body (reach_made hr) (hP.2 _ _ hd)

/-- `every_text` for the document: the head and the body have no other `style` elements, if no `<svelte:element>` makes
    one (its content is not raw text). -/
theorem every_sheet {renderCall : Js → Option (String × List Js × Bool)} {cs : List (String × Decl)}
    (h : allProg renderCall cs = .ok P) {name : String} {d : CompDef} (hd : P.comp name = some d) {n : Nat}
    {p : List Nat} {g : Nat} {is : List (Inst V)} (hr : Reach P C n p d.body g is) (hs : dynPlainL is = true) :
    ∀ s ∈ inHead (Inst.viewL is) ++ inBody (Inst.viewL is), SourceText cs s := by
  intro s hm
  have := page_sub hm
  rw [sheetsL_texts is hs] at this
  exact every_text h hd hr s this

end

/-- **The server output of every construct** (css.nested-style.server): when the client mounts the program in the
    server context and no boundary fails, server rendering succeeds, its body and its head are the DOM of the client
    without markers, their `style` elements have the contents of those of the client, in order, and each content is
    the raw text of a `style` element of the source. `written_list` gives the HTML text. -/
theorem server_every {V L L' : Type} {P : Prog} (S : SvelteSSR.SCtx V) (hL : S.Lawful)
    (hA : SvelteSSR.progAdm P) (M : SvelteSSR.Markers) {renderCall : Js → Option (String × List Js × Bool)}
    {cs : List (String × Decl)} (h : allProg renderCall cs = .ok P) (fuel : Nat) {name : String} {d : CompDef}
    (hd : P.comp name = some d) (sc : Scope V) {is : List (Inst V)}
    (hm : mount P S.srv 0 fuel [] sc d.body = .ok is) (hh : Inst.healthyL is = true) (hs : dynPlainL is = true) :
    ∃ body head : List (SvelteSSR.DNode L),
      SvelteSSR.ssrTree P S M fuel sc d.body = .ok (body, head) ∧
      (SvelteSSR.normList body : List (SvelteSSR.DNode L')) =
        SvelteSSR.normList (SvelteSSR.domOfL (Tree.stripL (Inst.viewL is))) ∧
      (SvelteSSR.normList head : List (SvelteSSR.DNode L')) =
        SvelteSSR.normList (SvelteSSR.domOfL (headL (Inst.viewL is))) ∧
      dSheetsL head = (inHead (Inst.viewL is)).map String.toList ∧
      dSheetsL body = (inBody (Inst.viewL is)).map String.toList ∧
      ∀ s ∈ inHead (Inst.viewL is) ++ inBody (Inst.viewL is), SourceText cs s := by
  obtain ⟨ts, h1, h2, h3, h4⟩ := SvelteSSR.ssr_render (L := L) (L' := L') P S hL hA M 0 fuel [] sc d.body is hm
    (hA.2 _ _ hd) hh
  have hv := mount_view P S.srv 0 fuel [] sc d.body
  rw [hm, h1] at hv
  cases hv
  refine ⟨_, _, h2, h3, h4, ?_, ?_, every_sheet h hd (.mount hm) hs⟩
  · rw [← dSheetsL_norm (L' := L'), h4, dSheetsL_norm, dSheetsL_dom]; rfl
  · rw [← dSheetsL_norm (L' := L'), h3, dSheetsL_norm, dSheetsL_dom]; rfl

end SvelteStyle.Pkg17Styling12.All
