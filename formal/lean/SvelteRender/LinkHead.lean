/-
  Annex D.6 (SvelteRender), the head content and the title in `render` (sec-annex-d-render-link):
  the small model of the order of head content of `SvelteRender/ComponentsMisc.lean` (`instHeads`,
  `headAfter`, `lastTitle`) connected to `render`.

  `trHE` and `compBody` translate a template of the head model (`HNode`) to the core language of
  `render` by hand (sec-annex-d-render-core): a component element becomes a component whose template
  has its `svelte:head` elements first, as pseudo-elements (they are not in place,
  sec-cleanfragmentnodes step 1), then its other nodes; another node becomes an element. The
  placement is the one of `Lower.lowerFrag` (`decls ++ specials ++ body`), but no theorem proves
  that the translation is the lowering of a Svelte template. The hoisting of svelte-head.hoisted is
  therefore an input of the translation, as it is of `instHeads`: what `render_head` proves is that
  `render` keeps the document order of the head content through nested components, and that it
  equals the order of the InstantiateHead calls of the small model. `headL`
  (sec-annex-d-render-events) collects the content of the `svelte:head` pseudo-elements of the DOM
  in document order, which is what `document.head` holds after the mount
  (svelte-head.client.insert). `render_head` proves that for every program that defines the
  components of the translation and every evaluation, `render` succeeds and that content is the
  content of `document.head` that the instantiation order of the small model gives
  (`headAfter [] (instHeads h)`, svelte-head.hoisted, svelte-head.client.order); and `render_title`
  that the title of the document after the mount, the text of the last title element of that
  content, is `lastTitle` (svelte-head.title.client-several).

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-link).
-/
import SvelteRender.Semantics
import SvelteRender.Events
import SvelteRender.ComponentsMisc
import SvelteRender.IntegRender

namespace SvelteRender.Link

open SvelteCore SvelteRender.Comp SvelteRender.Integ

variable {V : Type}

/-- The element of an item of head content (sec-svelte-head-title: a title element with its text;
    another element, here `meta`, with a text that identifies it). -/
def itemNode : HItem → RNode
  | .title s => .element .html "title" [] [.text [.text s]]
  | .other s => .element .html "meta" [] [.text [.text s]]

/-- The DOM of an item of head content. (sec-svelte-head-title) -/
def itemTree : HItem → Tree V
  | .title s => .elem .html "title" ⟨[], none, none, []⟩ [.text s]
  | .other s => .elem .html "meta" ⟨[], none, none, []⟩ [.text s]

/-- The pseudo-element of a `svelte:head` element with its content (sec-annex-d-render-core,
    svelte-head.client.insert). -/
def headEl (is : List HItem) : RNode := .element .html "svelte:head" [] (is.map itemNode)

section trans
variable (nm : Path → String)

mutual
/-- The children of an element: the nodes of the head model, without `svelte:head` elements (which
    may not be there, `svelte_meta_invalid_placement`, and which the head model ignores there).
    (sec-instantiatefragment) -/
def trHE : Path → Nat → List HNode → List RNode
  | _, _, [] => []
  | p, i, .head _ :: ns => trHE p (i + 1) ns
  | p, i, .comp _ :: ns => .comp (nm (p ++ [i])) [] [] :: trHE p (i + 1) ns
  | p, i, .node cs :: ns => .element .html "div" [] (trHE (p ++ [i]) 0 cs) :: trHE p (i + 1) ns
end

/-- The template of a component of the head model at `p`: its `svelte:head` elements first, then
    its other nodes (sec-annex-d-render-core: the pseudo-elements of the special elements are placed
    before the other nodes of their fragment; sec-svelte-head-order). -/
def compBody (p : Path) (body : List HNode) : List RNode :=
  (ownHeadsL body).map headEl ++ trHE nm p 0 body

mutual
/-- `P` defines the component of every component element of the head model at `p`, with the
    template `compBody` (component.name.capitalized). (sec-instantiatecomponent) -/
def HOK (P : Prog) : Path → HNode → Prop
  | p, .comp body => P.comp (nm p) = some ⟨[], compBody nm p body⟩ ∧ HOKL P p 0 body
  | _, .head _ => True
  | p, .node cs => HOKL P p 0 cs

/-- `HOK` for the nodes of a fragment from position `i`. (sec-instantiatecomponent) -/
def HOKL (P : Prog) : Path → Nat → List HNode → Prop
  | _, _, [] => True
  | p, i, n :: ns => HOK P (p ++ [i]) n ∧ HOKL P p (i + 1) ns
end

end trans

mutual
/-- The nesting of component elements of a head template: the recursion bound of `render`.
    (sec-instantiatecomponent) -/
def depthH : HNode → Nat
  | .comp body => depthHL body + 1
  | .head _ => 0
  | .node cs => depthHL cs
/-- The largest `depthH` of a list. (sec-instantiatecomponent) -/
def depthHL : List HNode → Nat
  | [] => 0
  | n :: ns => max (depthH n) (depthHL ns)
end

/-- The text of the last title element of a forest of head content (svelte-head.title.client-several:
    `document.title` is that of the title element instantiated last). -/
def lastTitleT : List (Tree V) → Option String
  | [] => none
  | .elem _ "title" _ [.text s] :: ts => match lastTitleT ts with
    | some t => some t
    | none => some s
  | _ :: ts => lastTitleT ts

theorem lastTitleT_items : ∀ is : List HItem, lastTitleT (is.map (itemTree (V := V))) = lastTitle is
  | [] => rfl
  | .title s :: is => by
    simp only [List.map_cons, itemTree, lastTitleT, lastTitle]
    rw [lastTitleT_items is]
    cases lastTitle is <;> rfl
  | .other s :: is => by simp [itemTree, lastTitleT, lastTitle, lastTitleT_items is]

section proofs
variable (P : Prog) (C : RCtx V) (nm : Path → String)

theorem fragScope_items (sc : Scope V) (is : List HItem) : fragScope C sc (is.map itemNode) = .ok sc :=
  fragScope_noDecl C sc _ (by intro n hn; simp only [List.mem_map] at hn; obtain ⟨i, _, rfl⟩ := hn
                              cases i <;> simp [itemNode, NoDecl])

theorem rNode_item (call : Scope V → List RNode → R V (List (Tree V))) (sc : Scope V) (i : HItem) :
    rNode P C call sc (itemNode i) = .ok [itemTree i] := by
  cases i <;> simp [itemNode, itemTree, rNode, rList, attrsOf, fragScope, constBinds, snippetBinds,
    textRun, classState, styleState, bind, Except.bind, pure, Except.pure]

theorem rList_items (call : Scope V → List RNode → R V (List (Tree V))) (sc : Scope V) :
    ∀ is : List HItem, rList P C call sc (is.map itemNode) = .ok (is.map itemTree)
  | [] => rfl
  | i :: is => by
    simp only [List.map_cons, rList, rNode_item, rList_items call sc is, bind, Except.bind, pure,
      Except.pure, List.singleton_append]

theorem specials_items : ∀ is : List HItem, Tree.specialsL (is.map (itemTree (V := V))) = []
  | [] => rfl
  | i :: is => by
    cases i <;> simp [itemTree, Tree.specialsL, Tree.specials, isSpecialTag, specialTags,
      specials_items is]

theorem stripL_items : ∀ is : List HItem, Tree.stripL (is.map (itemTree (V := V))) = is.map itemTree
  | [] => rfl
  | i :: is => by
    cases i <;> simp [itemTree, Tree.stripL, Tree.strip, isSpecialTag, specialTags, stripL_items is]

theorem headL_append (a b : List (Tree V)) : headL (a ++ b) = headL a ++ headL b := by
  simp [headL, specialsL_append, List.filter_append, List.flatMap_append]

/-- The DOM of a `svelte:head` element: its pseudo-element, whose content is in `headL`
    (svelte-head.client.insert). -/
theorem rList_heads (call : Scope V → List RNode → R V (List (Tree V))) (sc : Scope V) :
    ∀ hs : List (List HItem), ∃ ts, rList P C call sc (hs.map headEl) = .ok ts ∧
      headL ts = hs.flatten.map itemTree
  | [] => ⟨[], rfl, rfl⟩
  | is :: hs => by
    obtain ⟨ts, h1, h2⟩ := rList_heads call sc hs
    refine ⟨[.elem .html "svelte:head" ⟨[], none, none, []⟩ (is.map itemTree)] ++ ts, ?_, ?_⟩
    · simp only [List.map_cons, rList, headEl, rNode, attrsOf, fragScope_items, rList_items, h1,
        bind, Except.bind, pure, Except.pure, classState, styleState, List.foldlM]
    · rw [headL_append, h2]
      simp [headL, Tree.specialsL, Tree.specials, isSpecialTag, specialTags, specials_items,
        stripL_items]

theorem rList_append (call : Scope V → List RNode → R V (List (Tree V))) (sc : Scope V) :
    ∀ xs ys : List RNode, rList P C call sc (xs ++ ys) =
      (do let a ← rList P C call sc xs; let b ← rList P C call sc ys; pure (a ++ b))
  | [], ys => by
    simp only [List.nil_append, rList, bind, Except.bind, pure, Except.pure]
    cases rList P C call sc ys <;> rfl
  | x :: xs, ys => by
    simp only [List.cons_append, rList, rList_append call sc xs ys, bind, Except.bind, pure,
      Except.pure]
    cases rNode P C call sc x <;> cases rList P C call sc xs <;> cases rList P C call sc ys <;>
      simp [List.append_assoc]

theorem noDecl_trHE : ∀ (p : Path) (i : Nat) (ns : List HNode), ∀ n ∈ trHE nm p i ns, NoDecl n
  | _, _, [], n, h => by simp [trHE] at h
  | p, i, .head _ :: ns, n, h => noDecl_trHE p (i + 1) ns n (by simpa [trHE] using h)
  | p, i, .comp _ :: ns, n, h => by
    simp only [trHE, List.mem_cons] at h
    rcases h with rfl | h
    · simp [NoDecl]
    · exact noDecl_trHE p (i + 1) ns n h
  | p, i, .node _ :: ns, n, h => by
    simp only [trHE, List.mem_cons] at h
    rcases h with rfl | h
    · simp [NoDecl]
    · exact noDecl_trHE p (i + 1) ns n h

theorem noDecl_compBody (p : Path) (body : List HNode) : ∀ n ∈ compBody nm p body, NoDecl n := by
  intro n hn
  simp only [compBody, List.mem_append, List.mem_map] at hn
  rcases hn with ⟨is, _, rfl⟩ | hn
  · simp [headEl, NoDecl]
  · exact noDecl_trHE nm p 0 body n hn

theorem depthHL_le : ∀ {ns : List HNode} {n : HNode}, n ∈ ns → depthH n ≤ depthHL ns
  | [], _, h => by cases h
  | m :: ms, n, h => by
    simp only [List.mem_cons] at h
    simp only [depthHL]
    rcases h with rfl | h
    · omega
    · have := depthHL_le h; omega

mutual
/-- The DOM of a component element of the head model, and of the children of an element: its head
    content is that of the instantiation order of the small model (sec-svelte-head-order). -/
theorem rComp (p : Path) (body : List HNode) (m : Nat) (sc : Scope V)
    (hP : HOK nm P p (.comp body)) (hd : depthH (.comp body) ≤ m) :
    ∃ ts, rNode P C (render P C m) sc (.comp (nm p) [] []) = .ok ts ∧
      headL ts = (instHeads (.comp body)).flatten.map itemTree := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [depthH] at hd; omega⟩
  have hd' : depthHL body ≤ m' := by simp [depthH] at hd; omega
  obtain ⟨hc, hb⟩ := hP
  obtain ⟨a, ha, hha⟩ := rList_heads P C (render P C m') [] (ownHeadsL body)
  obtain ⟨b, hbb, hhb⟩ := rListE p 0 body m' [] hb hd'
  refine ⟨a ++ b, ?_, ?_⟩
  · have hs : propScope C sc ⟨[], compBody nm p body⟩ [] [] = .ok [] := rfl
    have hf : fragScope C [] (compBody nm p body) = .ok [] :=
      fragScope_noDecl C [] _ (noDecl_compBody nm p body)
    have hra : rList P C (render P C m') [] (compBody nm p body) = .ok (a ++ b) := by
      unfold compBody
      rw [rList_append, ha, hbb]; rfl
    simp only [rNode, List.mapM_nil, hc, hs, render, hf, hra, bind, Except.bind, pure, Except.pure]
  · rw [headL_append, hha, hhb]
    simp [instHeads, List.flatten_append]

theorem rListE (p : Path) (i : Nat) (ns : List HNode) (m : Nat) (sc : Scope V)
    (hP : HOKL nm P p i ns) (hd : depthHL ns ≤ m) :
    ∃ ts, rList P C (render P C m) sc (trHE nm p i ns) = .ok ts ∧
      headL ts = (instHeadsL ns).flatten.map itemTree := by
  match ns, hP with
  | [], _ => exact ⟨[], by simp [trHE, rList, pure, Except.pure], by simp [headL, instHeadsL, Tree.specialsL]⟩
  | .head is :: ns, ⟨_, hr⟩ =>
    have := rListE p (i + 1) ns m sc hr (by simp [depthHL] at hd; omega)
    simpa [trHE, instHeadsL, instHeads] using this
  | .comp body :: ns, ⟨h1, hr⟩ =>
    obtain ⟨a, ha, hha⟩ := rComp (p ++ [i]) body m sc h1 (by simp [depthHL] at hd; omega)
    obtain ⟨b, hb, hhb⟩ := rListE p (i + 1) ns m sc hr (by simp [depthHL] at hd; omega)
    refine ⟨a ++ b, by simp [trHE, rList, ha, hb, bind, Except.bind, pure, Except.pure], ?_⟩
    rw [headL_append, hha, hhb]
    simp [instHeadsL, List.flatten_append]
  | .node cs :: ns, ⟨h1, hr⟩ =>
    obtain ⟨a, ha, hha⟩ := rListE (p ++ [i]) 0 cs m sc h1 (by simp [depthHL, depthH] at hd; omega)
    obtain ⟨b, hb, hhb⟩ := rListE p (i + 1) ns m sc hr (by simp [depthHL] at hd; omega)
    refine ⟨[.elem .html "div" ⟨[], none, none, []⟩ a] ++ b, ?_, ?_⟩
    · have hf : fragScope C sc (trHE nm (p ++ [i]) 0 cs) = .ok sc :=
        fragScope_noDecl C sc _ (noDecl_trHE nm _ 0 cs)
      simp [trHE, rList, rNode, attrsOf, hf, ha, hb, bind, Except.bind, pure, Except.pure,
        classState, styleState]
    · rw [headL_append, hhb]
      have : headL [Tree.elem Ns.html "div" ⟨[], none, none, []⟩ a] = headL a := by
        simp [headL, Tree.specialsL, Tree.specials, isSpecialTag, specialTags]
      rw [this, hha]
      simp [instHeadsL, instHeads, List.flatten_append]
end

/-- **Head content in `render`** (svelte-head.client.insert, svelte-head.hoisted,
    svelte-head.client.order, sec-instantiatehead): for every program that defines the components
    of the translation of a component of the head model, every evaluation and every recursion
    bound above its nesting, `render` succeeds, and the content of the `svelte:head` elements of its
    DOM, in document order, is the content of `document.head` after the InstantiateHead calls of the
    instantiation, in their order (`headAfter [] (instHeads h)`): the component's own head content
    first, then that of the nodes of its template in document order, wherever its `svelte:head` is
    in the source. -/
theorem render_head (p : Path) (body : List HNode) (n : Nat) (sc : Scope V)
    (hP : HOK nm P p (.comp body)) (hd : depthH (.comp body) < n) :
    ∃ ts, render P C n sc [.comp (nm p) [] []] = .ok ts ∧
      headL ts = (headAfter [] (instHeads (.comp body))).map itemTree := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ts, h1, h2⟩ := rComp P C nm p body n' sc hP (by omega)
  refine ⟨ts ++ [], ?_, by rw [headAfter_eq, List.nil_append, List.append_nil, h2]⟩
  have hf : fragScope C sc [RNode.comp (nm p) [] []] = .ok sc :=
    fragScope_noDecl C sc _ (by simp [NoDecl])
  simp only [render, hf, rList, h1, bind, Except.bind, pure, Except.pure]

/-- **The title in `render`** (svelte-head.title.client-several, sec-svelte-head-title): the text of
    the last title element of the head content of the DOM that `render` gives, which is
    `document.title` after the mount, is the title of the title element instantiated last in the
    small model (`lastTitle`). -/
theorem render_title (p : Path) (body : List HNode) (n : Nat) (sc : Scope V)
    (hP : HOK nm P p (.comp body)) (hd : depthH (.comp body) < n) :
    ∃ ts, render P C n sc [.comp (nm p) [] []] = .ok ts ∧
      lastTitleT (headL ts) = lastTitle (headAfter [] (instHeads (.comp body))) := by
  obtain ⟨ts, h1, h2⟩ := render_head P C nm p body n sc hP hd
  exact ⟨ts, h1, by rw [h2, lastTitleT_items]⟩

end proofs

end SvelteRender.Link
