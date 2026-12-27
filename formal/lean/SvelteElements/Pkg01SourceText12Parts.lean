/-
  Annex D.12 (SvelteElements), package "01-source-text-12": the options of each component of a run
  (options.namespace, options.preserve-whitespace, options.preserve-comments).

  `render_shows` and `server_shows` give the relation `SFrag` between a source and what it shows. This file says
  what follows from it for one component, with its own `<svelte:options>`, whatever the options of the other
  components of the run are:

  * `root_dyn`, `part_dyn`: a `svelte:element` at the top level creates its element in the resolved namespace of its
    component, also in a block (`block_ctx`) and in a child component (`comp_ctx`);
  * `block_unaffected`: the namespace of the fragment of a block with a regular element does not depend on the option;
  * `src_exact`: a component that resolves to preserved white space shows exactly its nodes; `preserve_kid` and
    `block_ctx` pass this on to its elements and blocks;
  * `comment_in`: every comment of a fragment is shown;
  * `part_shows`, `head_shows`: the same relation for any fragment, in particular for the content of `svelte:head`.
-/
import SvelteElements.Pkg01SourceText12Server

namespace SvelteElements.Pkg01SourceText12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt SvelteRender.Rows
open SvelteElements.Pkg22CustomRenderers03
open SvelteSSR (Str DNode)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (cfg : Cfg V) (co : CompileRun) (W : Known)

/-! ## Each node of a fragment -/

/-- What a fragment shows contains what each of its nodes shows, as consecutive tokens. -/
theorem node_shown : ∀ {f : FCtx} {fns : Ns} {sc : EScope V} {ns : List Node} {es : List (Tok V)},
    SNodes cfg co W f fns sc ns es → ∀ n ∈ ns, ∃ l a r, SOne cfg co W f fns sc n a ∧ es = l ++ (a ++ r)
  | _, _, _, _, _, .nil _ _ _, _, hn => by cases hn
  | _, _, _, _, _, .cons _ _ _ _ _ a b h1 h2, n, hn => by
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨[], a, b, h1, rfl⟩
    · obtain ⟨l, x, r, h, e⟩ := node_shown h2 n hn
      exact ⟨a ++ l, x, r, h, by rw [e, List.append_assoc]⟩
  | _, _, _, _, _, .free _ _ _ _ c es _ h1, n, hn => by
    obtain ⟨l, x, r, h, e⟩ := node_shown h1 n hn
    exact ⟨.ch c :: l, x, r, h, by rw [e]; rfl⟩

/-- The nodes of a fragment that is not the content of a `pre` or `textarea` element. -/
theorem part_nodes {q : Part V} {es : List (Tok V)} (hq : q.f.parentPre = false) (h : SFrag cfg co W q es) :
    ∃ sc, fragSc cfg (q.f.resetC (partNs q)) q.sc q.body = .ok sc ∧
      SNodes cfg co W (q.f.below (partNs q)) (partNs q) sc q.body es := by
  cases h with
  | mk _ sc es h1 _ h2 =>
    simp only [hq, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]
    exact ⟨sc, h1, h2⟩

/-! ## `svelte:element` -/

/-- What a `svelte:element` shows, whose static namespace is `n`: nothing when the tag is falsy, and otherwise one
    element in the namespace `n` with the name of the tag. -/
def DynIn (sc : EScope V) (e : Element) (n : Ns) (a : List (Tok V)) : Prop :=
  ∃ v, dynTag cfg sc e.attributes = .ok v ∧
    ((cfg.C.truthy v = false ∧ a = []) ∨
      ∃ t items k, cfg.C.truthy v = true ∧ cfg.C.string? v = some t ∧
        a = .open_ (qn n t.toList) items :: (k ++ [.close]))

theorem dyn_shown {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} {a : List (Tok V)}
    (hf : e.form = .special .element) (he : f.encl = false) (h : SOne cfg co W f fns sc (.element e) a) :
    DynIn cfg sc e f.optNs a := by
  cases h with
  | hidden _ _ _ _ h =>
    simp only [proj, inPlace, Lower.rendersInPlace, hf] at h
    cases h
  | elem _ _ _ _ _ _ h => rw [hf] at h; cases h
  | dyn _ _ _ _ v t items k _ h1 h2 h3 h4 =>
    exact ⟨v, h1, .inr ⟨t, items, k, h2, h3, by rw [h4 he]⟩⟩
  | dynNone _ _ _ _ v _ h1 h2 => exact ⟨v, h1, .inl ⟨h2, rfl⟩⟩
  | parts _ _ _ _ _ _ h => simp only [isBlk, hf] at h; cases h

/-- **A `svelte:element` of a fragment without an enclosing regular element is created in the namespace of the option
    of its component** (options.namespace). -/
theorem part_dyn {q : Part V} {es : List (Tok V)} (hq : q.f.parentPre = false) (he : q.f.encl = false)
    (h : SFrag cfg co W q es) {e : Element} (hm : .element e ∈ q.body) (hf : e.form = .special .element) :
    ∃ sc l a r, fragSc cfg (q.f.resetC (partNs q)) q.sc q.body = .ok sc ∧ es = l ++ (a ++ r) ∧
      DynIn cfg sc e q.f.optNs a := by
  obtain ⟨sc, h1, h2⟩ := part_nodes cfg co W hq h
  obtain ⟨l, a, r, h3, h4⟩ := node_shown cfg co W h2 _ hm
  exact ⟨sc, l, a, r, h1, h4, dyn_shown cfg co W (f := q.f.below (partNs q)) hf he h3⟩

/-- **A `svelte:element` at the top level of a template is created in the namespace of the option**
    (options.namespace), given by the compile option or by the `<svelte:options>` of this component, whatever the
    options of the other components are. -/
theorem root_dyn {src : List Node} {sc : EScope V} {es : List (Tok V)} (h : SFrag cfg co W (rootQ co src sc) es)
    {e : Element} (hm : .element e ∈ src) (hf : e.form = .special .element) :
    ∃ sc' l a r, fragSc cfg ((rootCtxCo co src).resetC (partNs (rootQ co src sc))) sc src = .ok sc' ∧
      es = l ++ (a ++ r) ∧ DynIn cfg sc' e (resolveRun co src).ns a :=
  part_dyn cfg co W (q := rootQ co src sc) rfl rfl h hm hf

/-! ## The contexts of blocks and components -/

/-- The nodes whose content belongs to the same component and the same enclosing element: blocks and boundaries. -/
def isBlock : Node → Bool
  | .ifBlock _ | .eachBlock _ | .keyBlock _ | .awaitBlock _ => true
  | .element e => e.form == .special .boundary
  | _ => false

/-- **The fragments of a block have the context of the block**: the same resolved options and the same enclosing
    element. -/
theorem block_ctx {f : FCtx} {fns : Ns} {sc : EScope V} {nd : Node} {ps : List (Part V)} (hb : isBlock nd = true)
    (h : planO cfg co f fns sc nd = .ok ps) : ∀ q ∈ ps, q.f = f ∧ q.par = .block := by
  obtain ⟨ps0, h0, he0⟩ := E.bind_ok h
  clear h
  have h := h0
  have he := E.pure_ok he0
  clear h0 he0
  have one : ∀ (k : KS V) (s : EScope V) (b : List Node), ∀ q ∈ [(⟨k, f, .block, s, b⟩ : Part V)],
      q.f = f ∧ q.par = .block := by
    intro k s b q hq
    rw [List.mem_singleton] at hq; subst hq; exact ⟨rfl, rfl⟩
  have clause : ∀ (i : Nat) (c : AwaitClause) (w : V) (l : List (Part V)),
      clausePart cfg f sc i c w = .ok l → ∀ q ∈ l, q.f = f ∧ q.par = .block := by
    intro i c w l h
    obtain ⟨bs, _, h⟩ := E.bind_ok h
    cases E.pure_ok h
    exact one _ _ _
  cases nd with
  | element e =>
    have hf : e.form = .special .boundary := by
      simp only [isBlock] at hb
      revert hb
      cases e.form with
      | special k => cases k <;> intro hb <;> first | rfl | cases hb
      | _ => intro hb; cases hb
    simp only [plan, hf] at h
    cases E.pure_ok h
    simp only [hf] at he
    subst he
    exact one _ _ _
  | ifBlock b =>
    dsimp only at he; subst he
    obtain ⟨r, _, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact one _ _ _
  | keyBlock b =>
    dsimp only at he; subst he
    obtain ⟨r, _, h⟩ := E.bind_ok h
    cases E.pure_ok h; exact one _ _ _
  | eachBlock b =>
    dsimp only at he; subst he
    simp only [plan] at h
    obtain ⟨v, _, h⟩ := E.bind_ok h
    obtain ⟨xs, _, h⟩ := E.bind_ok h
    split at h
    · cases E.pure_ok h; exact one _ _ _
    · obtain ⟨scs, _, h⟩ := E.bind_ok h
      obtain ⟨ks, _, h⟩ := E.bind_ok h
      split at h
      · cases h
      · cases E.pure_ok h
        intro q hq
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
        exact ⟨rfl, rfl⟩
  | awaitBlock b =>
    dsimp only at he; subst he
    simp only [plan] at h
    obtain ⟨v, _, h⟩ := E.bind_ok h
    obtain ⟨st, _, h⟩ := E.bind_ok h
    split at h
    · cases E.pure_ok h; exact one _ _ _
    · split at h
      · exact clause _ _ _ _ h
      · cases E.pure_ok h; intro q hq; cases hq
    · split at h
      · exact clause _ _ _ _ h
      · cases h
  | _ => cases hb

/-- **The content of a component is a root fragment with the options of its own source** (options.namespace,
    options.preserve-whitespace): `root_dyn`, `root_undetermined`, `regular_unaffected` and `src_exact` hold for it. -/
theorem comp_ctx {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} {ps : List (Part V)} (hf : e.form = .component)
    (h : planO cfg co f fns sc (.element e) = .ok ps) :
    ∃ c s, cfg.comps.lookup e.name = some c ∧ ps = [rootQ co c.body s] := by
  obtain ⟨ps0, h0, he0⟩ := E.bind_ok h
  clear h
  have h := h0
  have he := E.pure_ok he0
  clear h0 he0
  simp only [plan, hf] at h
  split at h
  · cases h
  · rename_i c hc
    obtain ⟨vs, _, h⟩ := E.bind_ok h
    obtain ⟨s, _, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [hf, show (ElementForm.component == ElementForm.component) = true from rfl, ite_true,
      List.map_cons, List.map_nil] at he
    exact ⟨c, s, hc, he.symm⟩

/-- **The fragment of a block with a regular element is not affected by the option** (options.namespace): neither by the
    namespace that it inherits nor by the one of a `svelte:element`, unless the inference meets a
    `svelte:element`. -/
theorem block_unaffected (k : KS V) (f f' : FCtx) (hc : f.cls = { f'.cls with seCls := f.cls.seCls }) (sc : EScope V)
    (ns : List Node) (e : Element) (he : .element e ∈ ns) (hr : e.form = .regular)
    (hf : ∀ n ∈ ns, seFree 100000 n = true) :
    partNs (⟨k, f, .block, sc, ns⟩ : Part V) = partNs ⟨k, f', .block, sc, ns⟩ := by
  have hm : ns.map (nnodeOf f.cls 100000) = ns.map (nnodeOf f'.cls 100000) := by
    apply List.map_congr_left
    intro n hn
    rw [hc]
    exact nnode_free f'.cls f.cls.seCls 100000 n (hf n hn) (by decide)
  have hin : ∃ nm c, Markup.NNode.elem nm c ∈ ns.map (nnodeOf f'.cls 100000) :=
    ⟨_, _, List.mem_map.mpr ⟨_, he, by simp only [nnodeOf, hr]; rfl⟩⟩
  show ofM (Markup.inferNs (toM f.inh) .block (ns.map (nnodeOf f.cls 100000))) =
    ofM (Markup.inferNs (toM f'.inh) .block (ns.map (nnodeOf f'.cls 100000)))
  simp only [Markup.inferNs]
  rw [hm, top_elem _ (toM f'.inh) _ hin]

/-! ## White space -/

/-- **A component whose resolved option preserves white space shows exactly its nodes** (options.preserve-whitespace),
    whatever the options of the other components are: the tokens are those of its nodes, in order, and each text gives
    its characters. -/
theorem src_exact {src : List Node} (hp : (resolveRun co src).preserveWhitespace = true) {sc : EScope V}
    {es : List (Tok V)} (h : SFrag cfg co W (rootQ co src sc) es) :
    ∃ (sc' : EScope V) (ps : List (Node × List (Tok V))), ps.map (·.1) = src ∧ es = ps.flatMap (·.2) ∧
      (∀ p ∈ ps, SOne cfg co W ((rootCtxCo co src).below (partNs (rootQ co src sc))) (partNs (rootQ co src sc)) sc' p.1 p.2) ∧
      ∀ t a, (.text t, a) ∈ ps → a = chs t.data.toList := by
  obtain ⟨sc', ps, _, h1, h2, h3⟩ := frag_exact cfg co W (q := rootQ co src sc) hp h
  exact ⟨sc', ps, h1, h2, h3, fun t a hm => text_shown cfg co W hp (h3 _ hm)⟩

/-- The content of an element of such a fragment preserves white space too. -/
theorem preserve_kid {f : FCtx} (hp : f.preserve = true) (fns : Ns) (sc : EScope V) (e : Element) :
    (kidPart f fns sc e).f.preserve = true := by
  simp [kidPart, FCtx.inside, hp]

/-! ## Comments -/

theorem mem_dropNl {es : List (Tok V)} {t : Tok V} (ht : ∀ c, t ≠ .ch c) (h : t ∈ es) : t ∈ dropNl es := by
  unfold dropNl
  split
  · exact (List.mem_cons.mp h).resolve_left (ht _)
  · exact (List.mem_cons.mp ((List.mem_cons.mp h).resolve_left (ht _))).resolve_left (ht _)
  · exact h

/-- **With `preserveComments` every comment of a fragment is shown** (options.preserve-comments). -/
theorem comment_in (hc : cfg.preserveComments = true) {q : Part V} {es : List (Tok V)} (h : SFrag cfg co W q es)
    {c : Comment} (hm : .comment c ∈ q.body) : .comment c.data.toList ∈ es := by
  cases h with
  | mk _ sc es _ _ h2 =>
    obtain ⟨l, a, r, h3, h4⟩ := node_shown cfg co W h2 _ hm
    have : Tok.comment c.data.toList ∈ es := by
      rw [h4, comment_shown cfg co W hc h3]; simp
    split
    · exact mem_dropNl (fun _ h => by cases h) this
    · exact this

/-! ## Any fragment, and `svelte:head` -/

/-- **`render_shows` for any fragment** whose context and scope come from a component with known options. -/
theorem part_shows {n : Nat} (hw : ∀ p ∈ cfg.comps, SrcOK co W p.2.body) {q : Part V} (hq : GP W q)
    {ts : List (T V Unit)} :
    (evF cfg co mkTree n q = .ok ts → SFrag cfg co W q (toksL ts)) ∧
    (evF cfg co mkChk n q = .ok ts → evF cfg co mkHtml n q = .ok ts ∧ SFrag cfg co W q (toksL ts)) := by
  have h1 : evF cfg co mkTree n q = .ok ts → SFrag cfg co W q (toksL ts) := fun h =>
    (shows_all cfg co W hw n).1 q ts hq ((ev_mono cfg co tree_id n).1 _ _ h)
  exact ⟨h1, fun h => ⟨(ev_mono cfg co html_extends n).1 _ _ h, h1 ((ev_mono cfg co tree_extends n).1 _ _ h)⟩⟩

/-- The content of a `svelte:head` element of a fragment, which is added to the head of the document. -/
def headPart (f : FCtx) (sc : EScope V) (e : Element) : Part V := ⟨.br 0, f, .block, sc, e.children⟩

/-- `f` for the `svelte:head` elements at the top level of a list of nodes. -/
def eachHead {α : Type} (f : Element → R V (List α)) : List Node → R V (List α)
  | [] => pure []
  | .element e :: ns =>
    if e.form == .special .head then do
      let a ← f e
      let b ← eachHead f ns
      pure (a ++ b)
    else eachHead f ns
  | _ :: ns => eachHead f ns

/-- What the `svelte:head` elements at the top level of a component render, in order. -/
def renderHead (mk : Creator) (n : Nat) (src : List Node) (sc : EScope V) : R V (List (T V Unit)) := do
  let q := rootQ co src sc
  let sc' ← fragSc cfg (q.f.resetC (partNs q)) sc src
  eachHead (fun e => evF cfg co mk n (headPart (q.f.below (partNs q)) sc' e)) src

/-- The `svelte:head` elements at the top level of a list of nodes. -/
def headsOf (ns : List Node) : List Element := ns.filterMap fun
  | .element e => if e.form == .special .head then some e else none
  | _ => none

/-- **The content of `svelte:head` shows what its source shows** (options.preserve-comments,
    options.preserve-whitespace, options.namespace): the nodes that a component adds to the head of the document are,
    in order, those of its `svelte:head` elements, each related to its source by `SFrag`. So `comment_in`,
    `no_comments` and `frag_exact` hold for them. -/
theorem head_shows {mk : Creator} (hk : Extends mk mkId) {n : Nat} {src : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (hw : AllOK cfg co W src) (hs : GS W sc) (h : renderHead cfg co mk n src sc = .ok ts) :
    ∃ (sc' : EScope V) (ps : List (Element × List (Tok V))),
      fragSc cfg ((rootCtxCo co src).resetC (partNs (rootQ co src sc))) sc src = .ok sc' ∧
      ps.map (·.1) = headsOf src ∧ toksL ts = ps.flatMap (·.2) ∧
      ∀ p ∈ ps, SFrag cfg co W (headPart ((rootCtxCo co src).below (partNs (rootQ co src sc))) sc' p.1) p.2 := by
  obtain ⟨sc', h1, h⟩ := E.bind_ok h
  have hg := good_root co W hw.1
  have hs' : GS W sc' := gs_frag cfg W (good_reset W hg _) hs h1
  refine ⟨sc', ?_⟩
  have go : ∀ (ns : List Node) (ts : List (T V Unit)),
      eachHead (fun e => evF cfg co mk n (headPart ((rootCtxCo co src).below (partNs (rootQ co src sc))) sc' e)) ns = .ok ts →
      ∃ ps : List (Element × List (Tok V)), ps.map (·.1) = headsOf ns ∧ toksL ts = ps.flatMap (·.2) ∧
        ∀ p ∈ ps, SFrag cfg co W (headPart ((rootCtxCo co src).below (partNs (rootQ co src sc))) sc' p.1) p.2 := by
    intro ns
    induction ns with
    | nil => intro ts h; cases E.pure_ok h; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
    | cons nd ns ih =>
      intro ts h
      have skip : headsOf (nd :: ns) = headsOf ns →
          eachHead (fun e => evF cfg co mk n (headPart ((rootCtxCo co src).below (partNs (rootQ co src sc))) sc' e)) ns = .ok ts →
          ∃ ps : List (Element × List (Tok V)), ps.map (·.1) = headsOf (nd :: ns) ∧ toksL ts = ps.flatMap (·.2) ∧
            ∀ p ∈ ps, SFrag cfg co W (headPart ((rootCtxCo co src).below (partNs (rootQ co src sc))) sc' p.1) p.2 := by
        intro e h; rw [e]; exact ih ts h
      cases nd with
      | element e =>
        simp only [eachHead] at h
        by_cases hf : (e.form == ElementForm.special .head) = true
        · simp only [hf, ite_true] at h
          obtain ⟨a, h2, h⟩ := E.bind_ok h
          obtain ⟨b, h3, h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨ps, h4, h5, h6⟩ := ih b h3
          refine ⟨(e, toksL a) :: ps, ?_, ?_, ?_⟩
          · simp [headsOf, hf] at h4 ⊢; exact h4
          · rw [toksL_append, h5]; rfl
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact (shows_all cfg co W hw.2 n).1 _ _ ⟨good_below W hg _, hs'⟩ ((ev_mono cfg co hk n).1 _ _ h2)
            · exact h6 p hp
        · simp only [hf, Bool.false_eq_true, ite_false] at h
          exact skip (by simp [headsOf, hf]) h
      | _ => exact skip (by simp [headsOf]) h
  obtain ⟨ps, h2, h3, h4⟩ := go src ts h
  exact ⟨ps, h1, h2, h3, h4⟩

end SvelteElements.Pkg01SourceText12
