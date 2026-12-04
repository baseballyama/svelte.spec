/-
  Annex D.6 (SvelteRender), rows 10, 14, 15 and 16 of the coverage table
  (sec-annex-d-render-rows-1016-head): the hoisting of `svelte:head` as a theorem about the lowering
  that `render` uses.

  `render_head` (`SvelteRender/LinkHead.lean`) connects the head model to `render` through a hand
  translation (`compBody`) that places the `svelte:head` elements of a component first, so the
  hoisting (svelte-head.hoisted) is an input there. This file proves it of the lowering of the
  subcommand `render` (`lowerFragU`, `SvelteRender/UnifyLower.lean`) for every fragment of every
  template: the lowering of a fragment is its declarations, then the pseudo-elements of its special
  elements (`svelte:window`, `svelte:document`, `svelte:body`, `svelte:head`) in source order, then
  the lowering of the nodes that CleanFragmentNodes keeps (sec-cleanfragmentnodes), which are the
  nodes in place: no `svelte:head` element and every component element of the fragment, in order.
  So in the DOM that `render` gives for the lowered fragment, the content of the fragment's own
  `svelte:head` elements comes, in `document.head` order (`headL`, svelte-head.client.insert),
  before the head content of every node in place, in particular of every component that the
  template renders, wherever the `svelte:head` element is in the source (`render_lowered_hoist`,
  svelte-head.hoisted), and the special elements are not in place (`stripL`,
  sec-cleanfragmentnodes step 1). The order is by construction of `lowerFragU`, which places the
  pseudo-elements before the nodes in place (`lowerFragU_split`); the content comes from the
  facts that CleanFragmentNodes keeps no `svelte:head` element and keeps every component element,
  and that the pseudo-elements render nothing in place. That every `svelte:head` element of the
  fragment gives a pseudo-element with its content is `render_lowered_heads`
  (`SvelteRender/Rows1016HeadAll.lean`). The order among the `svelte:head` content of several
  components (svelte-head.client.order) is not a per-fragment fact and is not proved here.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-rows-1016-head).
-/
import SvelteRender.UnifyLower
import SvelteRender.LinkHead

namespace SvelteRender.Unify

open SvelteCore SvelteRender.Lower SvelteRender.BindEventsExt

/-! ## The lowering -/

theorem sbind_ok {α β : Type} {x : LM α} {g : α → LM β} {s : LState} {b : β} {s' : LState}
    (h : (x >>= g) s = .ok (b, s')) : ∃ a s1, x s = .ok (a, s1) ∧ g a s1 = .ok (b, s') := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p =>
    obtain ⟨a, s1⟩ := p
    rw [hx] at h
    exact ⟨a, s1, rfl, h⟩

theorem spure_ok {α : Type} {a b : α} {s s' : LState} (h : (pure a : LM α) s = .ok (b, s')) :
    a = b ∧ s = s' := by
  simp only [pure, StateT.pure, Except.pure] at h
  cases h; exact ⟨rfl, rfl⟩

/-- Whether a node of the core language is a declaration (sec-annex-d-render-core): a const tag
    or a snippet block, which render nothing in place (sec-const-tag, sec-snippet-block). -/
def IsDecl : RNode → Prop
  | .constTag _ _ => True
  | .snippet _ _ => True
  | _ => False

/-- Whether a node of the core language is the pseudo-element of a special element that is not in
    place (sec-cleanfragmentnodes step 1): `svelte:window`, `svelte:document`, `svelte:body` or
    `svelte:head` (sec-svelte-window, sec-svelte-document, sec-svelte-body, sec-svelte-head). -/
def IsSpecialEl : RNode → Prop
  | .element .html t _ _ => isSpecialTag t = true
  | _ => False

/-- Whether a node of the template is a `svelte:head` element (sec-svelte-head). -/
def IsHeadNode : Node → Prop
  | .element e => e.form = .special .head
  | _ => False

section
variable (comps : List String) (renderCall : Js → Option (String × List Js × Bool))

/-- **The shape of the lowering of a fragment** (sec-instantiatefragment step 1,
    sec-cleanfragmentnodes): the declarations, then the pseudo-elements of the special elements of
    the fragment (`lowerSpecialsU`, in source order), then the lowering of the nodes that
    CleanFragmentNodes keeps. -/
theorem lowerFragU_split (n : Nat) (f : FCtx) (parent : PKind) (nodes : List Node)
    (s : LState) (out : List RNode) (s' : LState)
    (h : lowerFragU comps renderCall (n + 1) f parent nodes s = .ok (out, s')) :
    ∃ group decls specials body s1 s2 s3,
      lowerDeclsU comps renderCall n (f.resetC (fragNs f.cls f.inh parent nodes)) group nodes s1 =
        .ok (decls, s2) ∧
      lowerSpecialsU comps renderCall n f nodes s2 = .ok (specials, s3) ∧
      lowerRunsU comps renderCall n (f.below (fragNs f.cls f.inh parent nodes)) (fragNs f.cls f.inh parent nodes)
          (cleanN (wctx f (fragNs f.cls f.inh parent nodes)) nodes) s3 = .ok (body, s') ∧
      out = decls ++ specials ++ body := by
  simp only [lowerFragU] at h
  obtain ⟨group, s1, _, h1⟩ := sbind_ok h
  obtain ⟨decls, s2, hd, h2⟩ := sbind_ok h1
  obtain ⟨specials, s3, hs, h3⟩ := sbind_ok h2
  obtain ⟨body, s4, hb, h4⟩ := sbind_ok h3
  obtain ⟨he, rfl⟩ := spure_ok h4
  exact ⟨group, decls, specials, body, s1, s2, s3, hd, hs, hb, he.symm⟩

/-- The lowering of the declarations of a fragment gives only declarations (sec-const-tag,
    sec-snippet-block). -/
theorem lowerDeclsU_decl : ∀ (n : Nat) (f : FCtx) (group : List (String × Nat)) (nodes : List Node)
    (s : LState) (out : List RNode) (s' : LState),
    lowerDeclsU comps renderCall n f group nodes s = .ok (out, s') → ∀ d ∈ out, IsDecl d
  | 0, _, _, _, _, _, _, h => by simp [lowerDeclsU, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h; cases h
  | _ + 1, _, _, [], _, out, _, h => by
    simp only [lowerDeclsU] at h
    obtain ⟨rfl, _⟩ := spure_ok h
    simp
  | n + 1, f, group, nd :: rest, s, out, s', h => by
    simp only [lowerDeclsU] at h
    obtain ⟨tail, s1, ht, h1⟩ := sbind_ok h
    have ih := lowerDeclsU_decl n f group rest s tail s1 ht
    split at h1
    · obtain ⟨rfl, _⟩ := spure_ok h1
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · trivial
      · exact ih d hd
    · obtain ⟨body, s2, _, h2⟩ := sbind_ok h1
      obtain ⟨u, s3, _, h3⟩ := sbind_ok h2
      obtain ⟨rfl, _⟩ := spure_ok h3
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · trivial
      · exact ih d hd
    · obtain ⟨rfl, _⟩ := spure_ok h1
      exact ih

/-- The lowering of the special elements of a fragment gives only their pseudo-elements, which are
    not in place (sec-cleanfragmentnodes step 1). -/
theorem lowerSpecialsU_special : ∀ (n : Nat) (f : FCtx) (nodes : List Node)
    (s : LState) (out : List RNode) (s' : LState),
    lowerSpecialsU comps renderCall n f nodes s = .ok (out, s') → ∀ d ∈ out, IsSpecialEl d
  | 0, _, _, _, _, _, h => by simp [lowerSpecialsU, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h; cases h
  | _ + 1, _, [], _, out, _, h => by
    simp only [lowerSpecialsU] at h
    obtain ⟨rfl, _⟩ := spure_ok h
    simp
  | n + 1, f, nd :: rest, s, out, s', h => by
    simp only [lowerSpecialsU] at h
    obtain ⟨tail, s1, ht, h1⟩ := sbind_ok h
    have ih := lowerSpecialsU_special n f rest s tail s1 ht
    have hcons : ∀ (t : String) (a : List RAttr) (kids : List RNode), isSpecialTag t = true →
        out = .element .html t a kids :: tail → ∀ d ∈ out, IsSpecialEl d := by
      intro t a kids htag hout d hd
      subst hout
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact htag
      · exact ih d hd
    cases nd with
    | element e =>
      simp only at h1
      generalize e.form = fm at h1
      cases fm with
      | special k =>
        cases k <;> simp only at h1 <;>
        first
        | (obtain ⟨rfl, _⟩ := spure_ok h1; exact ih)
        | (obtain ⟨kids, s2, _, h2⟩ := sbind_ok h1
           obtain ⟨titles, s3, _, h3⟩ := sbind_ok h2
           obtain ⟨rfl, _⟩ := spure_ok h3
           exact hcons _ _ _ (by simp [isSpecialTag, specialTags]) rfl)
        | (obtain ⟨a, s2, _, h2⟩ := sbind_ok h1
           obtain ⟨rfl, _⟩ := spure_ok h2
           exact hcons _ _ _ (by simp [isSpecialTag, specialTags]) rfl)
      | _ => obtain ⟨rfl, _⟩ := spure_ok h1; exact ih
    | _ => obtain ⟨rfl, _⟩ := spure_ok h1; exact ih

/-! ## The nodes that CleanFragmentNodes keeps -/

/-- CleanFragmentNodes keeps no `svelte:head` element (sec-cleanfragmentnodes step 1: it does not
    render in place). -/
theorem cleanN_no_head (c : Markup.WCtx) (nodes : List Node) :
    ∀ nd ∈ cleanN c nodes, ¬ IsHeadNode nd := by
  intro nd hnd hh
  have hnt : isTextN nd = false := by
    cases nd with
    | element e => rfl
    | _ => exact absurd hh (by simp [IsHeadNode])
  have h1 : nd ∈ (cleanN c nodes).filter (fun n => !isTextN n) := List.mem_filter.mpr ⟨hnd, by simp [hnt]⟩
  rw [cleanN_others] at h1
  obtain ⟨h2, _⟩ := List.mem_filter.mp h1
  obtain ⟨_, h3⟩ := List.mem_filter.mp h2
  cases nd with
  | element e =>
    simp only [IsHeadNode] at hh
    simp [proj, inPlace, Lower.rendersInPlace, hh] at h3
  | _ => exact hh.elim

/-- CleanFragmentNodes keeps every component element of the fragment (sec-cleanfragmentnodes
    step 1: it renders in place). -/
theorem cleanN_keeps_comp (c : Markup.WCtx) (nodes : List Node) (e : Element) (he : Node.element e ∈ nodes)
    (hc : e.form = .component) : Node.element e ∈ cleanN c nodes := by
  have h1 : Node.element e ∈ (step1N c nodes).filter (fun n => !isTextN n) := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
    simp only [proj, inPlace, Lower.rendersInPlace, hc]
    rfl
  rw [← cleanN_others] at h1
  exact (List.mem_filter.mp h1).1

end

/-! ## In `render` -/

section render
variable {V : Type} (P : Prog) (C : RCtx V)

theorem rList_decls (call : Scope V → List RNode → R V (List (Tree V))) (sc : Scope V) :
    ∀ ds : List RNode, (∀ d ∈ ds, IsDecl d) → rList P C call sc ds = .ok []
  | [], _ => rfl
  | d :: ds, h => by
    have hd := h d (by simp)
    have ih := rList_decls call sc ds (fun x hx => h x (by simp [hx]))
    cases d <;> simp only [IsDecl] at hd <;>
      simp [rList, rNode, ih, bind, Except.bind, pure, Except.pure]

theorem rList_specials (call : Scope V → List RNode → R V (List (Tree V))) (sc : Scope V) :
    ∀ (ds : List RNode) (ts : List (Tree V)), (∀ d ∈ ds, IsSpecialEl d) → rList P C call sc ds = .ok ts →
      Tree.stripL ts = []
  | [], ts, _, h => by simp [rList, pure, Except.pure] at h; subst h; rfl
  | d :: ds, ts, hs, h => by
    have hd := hs d (by simp)
    simp only [rList, bind, Except.bind] at h
    cases hn : rNode P C call sc d with
    | error e => rw [hn] at h; cases h
    | ok a =>
      rw [hn] at h
      cases hl : rList P C call sc ds with
      | error e => rw [hl] at h; cases h
      | ok b =>
        rw [hl] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        have ih := rList_specials call sc ds b (fun x hx => hs x (by simp [hx])) hl
        match d, hd with
        | .element .html t as cs, hd =>
          simp only [IsSpecialEl] at hd
          simp only [rNode, bind, Except.bind] at hn
          split at hn
          · cases hn
          · split at hn
            · cases hn
            · split at hn
              · cases hn
              · simp only [pure, Except.pure, Except.ok.injEq] at hn
                subst hn
                simp [Tree.stripL, Tree.strip, hd, ih]

/-- **`svelte:head` is hoisted by the lowering** (svelte-head.hoisted, svelte-head.client.insert,
    sec-cleanfragmentnodes step 1, sec-instantiatefragment): for every
    fragment of every template that the lowering of the subcommand `render` (`lowerFragU`) accepts,
    and every evaluation in which `render` of the lowered fragment succeeds, the DOM is the DOM of
    the pseudo-elements of the fragment's special elements (`tsS`), which are not in place, followed
    by the DOM of the lowering of the nodes that CleanFragmentNodes keeps (`tsB`), which include
    every component element of the fragment and no `svelte:head` element; so the head content of
    the DOM in document order is what the special pseudo-elements render first, then the head
    content of the nodes in place, whatever the place of the `svelte:head` elements in the source.
    The order follows from the construction of `lowerFragU`; that the pseudo-elements carry the
    content of every `svelte:head` element of the fragment is `render_lowered_heads`. -/
theorem render_lowered_hoist (comps : List String) (renderCall : Js → Option (String × List Js × Bool))
    (n m : Nat) (f : FCtx) (parent : PKind) (nodes : List Node) (s : LState) (out : List RNode)
    (s' : LState) (sc : Scope V) (ts : List (Tree V))
    (hl : lowerFragU comps renderCall (n + 1) f parent nodes s = .ok (out, s'))
    (hr : render P C (m + 1) sc out = .ok ts) :
    ∃ specials body tsS tsB s2 s3 sc',
      lowerSpecialsU comps renderCall n f nodes s2 = .ok (specials, s3) ∧
      lowerRunsU comps renderCall n (f.below (fragNs f.cls f.inh parent nodes)) (fragNs f.cls f.inh parent nodes)
          (cleanN (wctx f (fragNs f.cls f.inh parent nodes)) nodes) s3 = .ok (body, s') ∧
      fragScope C sc out = .ok sc' ∧
      rList P C (render P C m) sc' specials = .ok tsS ∧
      rList P C (render P C m) sc' body = .ok tsB ∧
      ts = tsS ++ tsB ∧ Tree.stripL tsS = [] ∧ headL ts = headL tsS ++ headL tsB ∧
      (∀ nd ∈ cleanN (wctx f (fragNs f.cls f.inh parent nodes)) nodes, ¬ IsHeadNode nd) ∧
      (∀ e, Node.element e ∈ nodes → e.form = .component →
        Node.element e ∈ cleanN (wctx f (fragNs f.cls f.inh parent nodes)) nodes) := by
  obtain ⟨group, decls, specials, body, s1, s2, s3, hd, hs, hb, rfl⟩ :=
    lowerFragU_split comps renderCall n f parent nodes s out s' hl
  simp only [render, bind, Except.bind] at hr
  cases hf : fragScope C sc (decls ++ specials ++ body) with
  | error e => rw [hf] at hr; cases hr
  | ok sc' =>
    rw [hf] at hr
    simp only at hr
    rw [SvelteRender.Link.rList_append P C (render P C m) sc',
      SvelteRender.Link.rList_append P C (render P C m) sc'] at hr
    have hdec := rList_decls P C (render P C m) sc' decls (lowerDeclsU_decl comps renderCall n _ group nodes s1 decls s2 hd)
    rw [hdec] at hr
    simp only [bind, Except.bind, pure, Except.pure] at hr
    cases hS : rList P C (render P C m) sc' specials with
    | error e => rw [hS] at hr; cases hr
    | ok tsS =>
      rw [hS] at hr
      cases hB : rList P C (render P C m) sc' body with
      | error e => rw [hB] at hr; cases hr
      | ok tsB =>
        rw [hB] at hr
        simp only [Except.ok.injEq] at hr
        subst hr
        refine ⟨specials, body, tsS, tsB, s2, s3, sc', hs, hb, rfl, hS, hB, rfl, ?_, ?_, ?_,
          fun e he hc => cleanN_keeps_comp _ _ e he hc⟩
        · exact rList_specials P C (render P C m) sc' specials tsS
            (lowerSpecialsU_special comps renderCall n f nodes s2 specials s3 hs) hS
        · simp [SvelteRender.Link.headL_append]
        · exact cleanN_no_head _ _

end render

end SvelteRender.Unify
