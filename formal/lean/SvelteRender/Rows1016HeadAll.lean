/-
  Annex D.6 (SvelteRender), row 16 of the coverage table (sec-annex-d-render-rows-1016-head): the
  head content of the DOM of a lowered fragment is exactly the content of its own `svelte:head`
  elements, in source order, followed by the head content of its nodes in place.

  `render_lowered_hoist` (`SvelteRender/Rows1016Head.lean`) proves that whatever the special
  pseudo-elements of a fragment render comes first in `headL`. This file proves completeness: the
  `svelte:head` pseudo-elements that `lowerSpecialsU` produces correspond one to one, in source
  order, to the `svelte:head` elements of the fragment, each with the lowering of the children of
  its element (the `title` elements after the other content), and the other special
  pseudo-elements (`svelte:window`, `svelte:document`, `svelte:body`) have no content
  (`lowerSpecialsU_heads`). So the head content of the DOM is, for each `svelte:head` element of
  the fragment in source order, the DOM of its lowered children and the head content nested in
  it, then the head content of the nodes in place (`render_lowered_heads`, svelte-head.hoisted,
  svelte-head.client.insert).

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-rows-1016-head).
-/
import SvelteRender.Rows1016Head

namespace SvelteRender.Unify

open SvelteCore SvelteRender.Lower SvelteRender.BindEventsExt

/-! ## The `svelte:head` elements of a fragment and their pseudo-elements -/

/-- The `svelte:head` elements among the nodes of a fragment, in source order (sec-svelte-head). -/
def headEls : List Node → List Element
  | [] => []
  | nd :: rest => match nd with
    | .element e => match e.form with
      | .special .head => e :: headEls rest
      | _ => headEls rest
    | _ => headEls rest

/-- Two lists related pointwise, in order, with the same length (used to state that the
    `svelte:head` elements of a fragment and their pseudo-elements correspond one to one,
    sec-svelte-head). -/
inductive HeadPairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : HeadPairs R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → HeadPairs R as bs →
      HeadPairs R (a :: as) (b :: bs)

/-- Whether a node of the core language is the pseudo-element of a `svelte:head` element
    (sec-svelte-head, svelte-head.client.insert). -/
def isHeadR : RNode → Bool
  | .element _ t _ _ => t == "svelte:head"
  | _ => false

/-- The context in which `lowerSpecialsU` lowers the children of a `svelte:head` element
    (sec-svelteelementnamespace step 3: the `namespace` option). -/
def headCtx (f : FCtx) : FCtx :=
  { cls := { seCls := clsOfNs f.optNs }, optNs := f.optNs, seNs := f.optNs, preserve := f.preserve }

/-- The pseudo-element `d` is the lowering of the `svelte:head` element `e`: its content is the
    lowering of the children of `e` that are not `title` elements, followed by the lowering of its
    `title` elements (sec-cleanfragmentnodes step 1, sec-svelte-head). -/
def HeadLow (comps : List String) (renderCall : Js → Option (String × List Js × Bool)) (f : FCtx)
    (e : Element) (d : RNode) : Prop :=
  ∃ k kids titles s1 s2 s3,
    lowerFragU comps renderCall k (headCtx f) (.fixed .html) (e.children.filter (fun c => !isTitleNode c)) s1 =
      .ok (kids, s2) ∧
    lowerRunsU comps renderCall k (headCtx f) .html (e.children.filter isTitleNode) s2 = .ok (titles, s3) ∧
    d = .element .html "svelte:head" [] (kids ++ titles)

section
variable (comps : List String) (renderCall : Js → Option (String × List Js × Bool))

/-- **The `svelte:head` pseudo-elements of a fragment are the lowerings of its `svelte:head`
    elements, one each, in source order** (sec-instantiatefragment step 1, sec-svelte-head,
    sec-cleanfragmentnodes step 1): and the other special pseudo-elements have no content. -/
theorem lowerSpecialsU_heads : ∀ (n : Nat) (f : FCtx) (nodes : List Node) (s : LState)
    (out : List RNode) (s' : LState),
    lowerSpecialsU comps renderCall n f nodes s = .ok (out, s') →
    HeadPairs (HeadLow comps renderCall f) (headEls nodes) (out.filter isHeadR) ∧
      ∀ d ∈ out, isHeadR d = false → ∃ t a, d = .element .html t a []
  | 0, _, _, _, _, _, h => by
    simp [lowerSpecialsU, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h; cases h
  | _ + 1, _, [], _, out, _, h => by
    simp only [lowerSpecialsU] at h
    obtain ⟨rfl, _⟩ := spure_ok h
    exact ⟨.nil, by simp⟩
  | n + 1, f, nd :: rest, s, out, s', h => by
    simp only [lowerSpecialsU] at h
    obtain ⟨tail, s1, ht, h1⟩ := sbind_ok h
    obtain ⟨ih1, ih2⟩ := lowerSpecialsU_heads n f rest s tail s1 ht
    have hother : ∀ (t : String) (a : List RAttr), t ≠ "svelte:head" →
        out = .element .html t a [] :: tail →
        HeadPairs (HeadLow comps renderCall f) (headEls rest) (out.filter isHeadR) ∧
          ∀ d ∈ out, isHeadR d = false → ∃ t a, d = .element .html t a [] := by
      intro t a ht' hout
      subst hout
      have hf : isHeadR (.element .html t a []) = false := by simp [isHeadR, ht']
      refine ⟨by rw [List.filter_cons, hf]; exact ih1, fun d hd hdf => ?_⟩
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact ⟨t, a, rfl⟩
      · exact ih2 d hd hdf
    cases nd with
    | element e =>
      simp only at h1
      cases hfm : e.form with
      | special k =>
        rw [hfm] at h1
        cases k with
        | head =>
          simp only at h1
          obtain ⟨kids, s2, hk, h2⟩ := sbind_ok h1
          obtain ⟨titles, s3, htt, h3⟩ := sbind_ok h2
          obtain ⟨rfl, _⟩ := spure_ok h3
          have hh : headEls (Node.element e :: rest) = e :: headEls rest := by
            simp [headEls, hfm]
          rw [hh]
          refine ⟨?_, fun d hd hdf => ?_⟩
          · rw [List.filter_cons]
            simp only [isHeadR, beq_self_eq_true, ↓reduceIte]
            exact HeadPairs.cons ⟨n, kids, titles, s1, s2, s3, hk, htt, rfl⟩ ih1
          · simp only [List.mem_cons] at hd
            rcases hd with rfl | hd
            · simp [isHeadR] at hdf
            · exact ih2 d hd hdf
        | window =>
          simp only at h1
          obtain ⟨a, s2, _, h2⟩ := sbind_ok h1
          obtain ⟨rfl, _⟩ := spure_ok h2
          have hh : headEls (Node.element e :: rest) = headEls rest := by simp [headEls, hfm]
          rw [hh]; exact hother _ _ (by decide) rfl
        | document =>
          simp only at h1
          obtain ⟨a, s2, _, h2⟩ := sbind_ok h1
          obtain ⟨rfl, _⟩ := spure_ok h2
          have hh : headEls (Node.element e :: rest) = headEls rest := by simp [headEls, hfm]
          rw [hh]; exact hother _ _ (by decide) rfl
        | body =>
          simp only at h1
          obtain ⟨a, s2, _, h2⟩ := sbind_ok h1
          obtain ⟨rfl, _⟩ := spure_ok h2
          have hh : headEls (Node.element e :: rest) = headEls rest := by simp [headEls, hfm]
          rw [hh]; exact hother _ _ (by decide) rfl
        | _ =>
          simp only at h1
          obtain ⟨rfl, _⟩ := spure_ok h1
          have hh : headEls (Node.element e :: rest) = headEls rest := by simp [headEls, hfm]
          rw [hh]; exact ⟨ih1, ih2⟩
      | _ =>
        rw [hfm] at h1
        simp only at h1
        obtain ⟨rfl, _⟩ := spure_ok h1
        have hh : headEls (Node.element e :: rest) = headEls rest := by simp [headEls, hfm]
        rw [hh]; exact ⟨ih1, ih2⟩
    | _ =>
      simp only at h1
      obtain ⟨rfl, _⟩ := spure_ok h1
      exact ⟨ih1, ih2⟩

end

/-! ## In `render` -/

section render
variable {V : Type} (P : Prog) (C : RCtx V)

/-- The head content of the DOM of one special pseudo-element (svelte-head.client.insert): its
    content if it is `svelte:head`, then the head content nested in it. -/
theorem headL_special (ns : Ns) (t : String) (d : EData V) (kids : List (Tree V)) (ht : isSpecialTag t = true) :
    headL [Tree.elem ns t d kids] = (if t = "svelte:head" then Tree.stripL kids else []) ++ headL kids := by
  by_cases h : t = "svelte:head"
  · subst h
    simp [headL, Tree.specialsL, Tree.specials, ht]
  · have hb : (t == "svelte:head") = false := by simp [h]
    simp [headL, Tree.specialsL, Tree.specials, ht, hb, h]

/-- **The head content of the DOM of special pseudo-elements** (svelte-head.client.insert): it is
    the DOM of the content of each `svelte:head` pseudo-element, in order, with the head content
    nested in it, when the other pseudo-elements have no content. -/
theorem rList_heads_of (call : Scope V → List RNode → R V (List (Tree V))) (sc : Scope V) :
    ∀ (ds : List RNode) (ts : List (Tree V)), (∀ d ∈ ds, IsSpecialEl d) →
      (∀ d ∈ ds, isHeadR d = false → ∃ t a, d = .element .html t a []) →
      rList P C call sc ds = .ok ts →
      ∃ kss : List (List (Tree V)),
        HeadPairs (fun d ks => ∃ a cs sc2, d = .element .html "svelte:head" a cs ∧
          fragScope C sc cs = .ok sc2 ∧ rList P C call sc2 cs = .ok ks) (ds.filter isHeadR) kss ∧
        headL ts = kss.flatMap (fun ks => Tree.stripL ks ++ headL ks)
  | [], ts, _, _, h => by
    simp [rList, pure, Except.pure] at h; subst h
    exact ⟨[], .nil, by simp [headL, Tree.specialsL]⟩
  | d :: ds, ts, hs, hn, h => by
    have hd := hs d (by simp)
    simp only [rList, bind, Except.bind] at h
    cases hnd : rNode P C call sc d with
    | error e => rw [hnd] at h; cases h
    | ok a =>
      rw [hnd] at h
      cases hl : rList P C call sc ds with
      | error e => rw [hl] at h; cases h
      | ok b =>
        rw [hl] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨kss, hk, hh⟩ := rList_heads_of call sc ds b (fun x hx => hs x (by simp [hx]))
          (fun x hx => hn x (by simp [hx])) hl
        match d, hd, hnd with
        | .element .html t as cs, hd, hnd =>
          simp only [IsSpecialEl] at hd
          simp only [rNode, bind, Except.bind] at hnd
          split at hnd
          · cases hnd
          · rename_i dd hdd
            split at hnd
            · cases hnd
            · rename_i sc2 hsc
              split at hnd
              · cases hnd
              · rename_i kids hkids
                simp only [pure, Except.pure, Except.ok.injEq] at hnd
                subst hnd
                rw [SvelteRender.Link.headL_append, headL_special _ _ _ _ hd, hh]
                by_cases ht : t = "svelte:head"
                · subst ht
                  refine ⟨kids :: kss, ?_, by simp⟩
                  rw [List.filter_cons]
                  simp only [isHeadR, beq_self_eq_true, ↓reduceIte]
                  exact HeadPairs.cons ⟨as, cs, sc2, rfl, hsc, hkids⟩ hk
                · have hf : isHeadR (RNode.element .html t as cs) = false := by simp [isHeadR, ht]
                  obtain ⟨t', a', heq⟩ := hn _ (by simp) hf
                  cases heq
                  have hk0 : kids = [] := by
                    simp [rList, pure, Except.pure] at hkids; exact hkids
                  subst hk0
                  refine ⟨kss, by rw [List.filter_cons, hf]; exact hk, ?_⟩
                  simp [ht, headL, Tree.specialsL]

/-- **The head content of a lowered fragment** (svelte-head.hoisted, svelte-head.client.insert,
    sec-cleanfragmentnodes step 1, sec-instantiatefragment, sec-svelte-head): for every fragment
    that the lowering of the subcommand `render` accepts and every evaluation in which `render` of
    the lowered fragment succeeds, the head content of the DOM in document order is, for each
    `svelte:head` element of the fragment in source order (`headEls`), the DOM of the lowering of
    its children (`HeadLow`) with the head content nested in it, followed by the head content of
    the DOM of the nodes that CleanFragmentNodes keeps in place, which include every component
    element of the fragment and no `svelte:head` element. No `svelte:head` element is dropped and
    none is duplicated. -/
theorem render_lowered_heads (comps : List String) (renderCall : Js → Option (String × List Js × Bool))
    (n m : Nat) (f : FCtx) (parent : PKind) (nodes : List Node) (s : LState) (out : List RNode)
    (s' : LState) (sc : Scope V) (ts : List (Tree V))
    (hl : lowerFragU comps renderCall (n + 1) f parent nodes s = .ok (out, s'))
    (hr : render P C (m + 1) sc out = .ok ts) :
    ∃ specials body tsB s2 s3 sc' kss,
      lowerSpecialsU comps renderCall n f nodes s2 = .ok (specials, s3) ∧
      HeadPairs (HeadLow comps renderCall f) (headEls nodes) (specials.filter isHeadR) ∧
      fragScope C sc out = .ok sc' ∧
      HeadPairs (fun d ks => ∃ a cs sc2, d = .element .html "svelte:head" a cs ∧
        fragScope C sc' cs = .ok sc2 ∧ rList P C (render P C m) sc2 cs = .ok ks) (specials.filter isHeadR) kss ∧
      lowerRunsU comps renderCall n (f.below (fragNs f.cls f.inh parent nodes)) (fragNs f.cls f.inh parent nodes)
          (cleanN (wctx f (fragNs f.cls f.inh parent nodes)) nodes) s3 = .ok (body, s') ∧
      rList P C (render P C m) sc' body = .ok tsB ∧
      headL ts = kss.flatMap (fun ks => Tree.stripL ks ++ headL ks) ++ headL tsB ∧
      (∀ nd ∈ cleanN (wctx f (fragNs f.cls f.inh parent nodes)) nodes, ¬ IsHeadNode nd) ∧
      (∀ e, Node.element e ∈ nodes → e.form = .component →
        Node.element e ∈ cleanN (wctx f (fragNs f.cls f.inh parent nodes)) nodes) := by
  obtain ⟨specials, body, tsS, tsB, s2, s3, sc', hs, hb, hsc, hS, hB, _, _, hhead, hno, hcomp⟩ :=
    render_lowered_hoist P C comps renderCall n m f parent nodes s out s' sc ts hl hr
  obtain ⟨hlow, hshape⟩ := lowerSpecialsU_heads comps renderCall n f nodes s2 specials s3 hs
  obtain ⟨kss, hk, hh⟩ := rList_heads_of P C (render P C m) sc' specials tsS
    (lowerSpecialsU_special comps renderCall n f nodes s2 specials s3 hs) hshape hS
  exact ⟨specials, body, tsB, s2, s3, sc', kss, hs, hlow, hsc, hk, hb, hB, by rw [hhead, hh], hno, hcomp⟩

end render

end SvelteRender.Unify
