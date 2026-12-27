/-
  Annex D.7 (SvelteSSR), package 10-template-tags-13: from the source to the DOM. The theorems of
  `Pkg10TemplateTags13Lower.lean` are about the lowering of a fragment, those of `Pkg10TemplateTags13Reqs.lean` about
  the runs of a template. Here they are put together: what the DOM has, after a mount and any updates, for an HTML tag
  of the abstract syntax (html-tag.namespace, html-tag.only-child).
-/
import SvelteSSR.Pkg10TemplateTags13Lower
import SvelteSSR.Pkg10TemplateTags13Reqs

namespace SvelteSSR.Pkg10TemplateTags13

open SvelteCore SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteRender (Ns normTag)

set_option autoImplicit false

variable {V : Type} (J : JS V) (P : Parser) (K : Cfg)

/-- **An HTML tag that is not sole, from the source to the DOM** (html-tag.only-child, html-tag.namespace,
    html-tag.siblings). `nodes` is any fragment that is instantiated somewhere in the component `ts`, and `t` an HTML
    tag that white space processing keeps in it. After a mount and any updates, the DOM has the nodes `G` of the
    String of the last value of `t`, parsed in the container of the namespace of the fragment, between the nodes of
    the parts of the template before and after the tag. -/
theorem fragment_dom (L : Laws J P) (S : Stable J) (m : Nat) (f : FCtx) (ign : Bool) (parent : PKind)
    (nodes : List Node) {sub : List T} (hl : lowerF K (m + 1) f ign parent nodes = .ok sub) {a b : List Node}
    {t : HtmlTag} (hc : cleanN (wctx f (fragNs f.cls f.inh parent nodes)) nodes = a ++ .htmlTag t :: b)
    (ts : List T) (ρ0 : Env V) (ρs : List (Env V)) (h : ∀ ρ ∈ ρ0 :: ρs, Evals J P ρ ts)
    (ha : Active J ((ρ0 :: ρs).getLast (by simp)) sub ts) :
    ∃ xs w ta tb A G B v s, run J P ts ρ0 (ρs.map .set) = .ok (xs, w) ∧
      (∃ i, sub = ta ++ .html ⟨t.expr, i⟩ (container (fragNs f.cls f.inh parent nodes)) :: tb) ∧
      Below (A ++ G ++ B) (stripL (domL xs)) ∧
      viewL J P ((ρ0 :: ρs).getLast (by simp)) ta = .ok A ∧ viewL J P ((ρ0 :: ρs).getLast (by simp)) tb = .ok B ∧
      ((ρ0 :: ρs).getLast (by simp)) t.expr = .ok v ∧ (J.nullish v = false → J.toStr v = .ok s) ∧
      (J.nullish v = true → G = []) ∧ G = P (container (fragNs f.cls f.inh parent nodes)) s := by
  obtain ⟨ta, tb, rfl⟩ := lower_tag K m f ign parent nodes hl hc
  obtain ⟨xs, w, A, s, B, v, h1, h2, h3, h4, h5, h6, h7⟩ := inserted_nodes J P L S ts ρ0 ρs h _ _ ta tb ha
  exact ⟨xs, w, ta, tb, A, _, B, v, s, h1, ⟨_, rfl⟩, h2, h3, h4, h5, h6, h7, rfl⟩

/-- **html-tag.namespace, on the DOM**: in any fragment in the SVG or MathML namespace `n` that is instantiated
    somewhere in the component, after a mount and any updates, the elements that an HTML tag inserted are elements of
    `n`, except those of a start tag that leaves foreign content. -/
theorem fragment_namespace (L : Laws J P) (S : Stable J) (hP : Foreign P) (m : Nat) (f : FCtx) (ign : Bool)
    (parent : PKind) (nodes : List Node) {sub : List T} (hl : lowerF K (m + 1) f ign parent nodes = .ok sub)
    {n : Ns} (hn : n ≠ .html) (hns : fragNs f.cls f.inh parent nodes = n) {a b : List Node} {t : HtmlTag}
    (hc : cleanN (wctx f n) nodes = a ++ .htmlTag t :: b)
    (ts : List T) (ρ0 : Env V) (ρs : List (Env V)) (h : ∀ ρ ∈ ρ0 :: ρs, Evals J P ρ ts)
    (ha : Active J ((ρ0 :: ρs).getLast (by simp)) sub ts) :
    ∃ xs w A G B v s, run J P ts ρ0 (ρs.map .set) = .ok (xs, w) ∧ Below (A ++ G ++ B) (stripL (domL xs)) ∧
      ((ρ0 :: ρs).getLast (by simp)) t.expr = .ok v ∧ (J.nullish v = false → J.toStr v = .ok s) ∧
      G = P (container n) s ∧ ∀ ns nm as ks, F.elem ns nm as ks ∈ G → nm ∉ breakout → ns = n := by
  subst hns
  obtain ⟨xs, w, ta, tb, A, G, B, v, s, h1, -, h2, -, -, h5, h6, -, rfl⟩ :=
    fragment_dom J P K L S m f ign parent nodes hl hc ts ρ0 ρs h ha
  refine ⟨xs, w, A, _, B, v, s, h1, h2, h5, h6, rfl, fun ns nm as ks hm hb => ?_⟩
  have := hP _ s (by revert hn; cases fragNs f.cls f.inh parent nodes <;> simp [container])
    (by cases fragNs f.cls f.inh parent nodes <;> simp [container, integration]) _ _ _ _ hm hb
  rw [this]; cases fragNs f.cls f.inh parent nodes <;> rfl

/-- **A sole HTML tag, from the source to the DOM** (html-tag.only-child, html-tag.namespace): `e` is a regular element
    of which white space processing leaves only the tag `t`, whose expression is not asynchronous. After a
    mount and any updates, the children of the element are exactly the nodes of the String of the last value, parsed
    with the element as the context. If the element is an SVG or MathML element and no integration point, the elements
    among them are elements of its namespace, except those of a start tag that leaves foreign content. -/
theorem sole_dom (L : Laws J P) (S : Stable J) (rec : LowerF) (f : FCtx) (fns : Ns) (ign : Bool) (src : List Node)
    (e : Element) (hf : e.form = .regular) {sub : List T}
    (hl : lowerItem K rec f fns ign src (.node (.element e)) = .ok sub) {t : HtmlTag}
    (hc : contentOf f fns e = [.htmlTag t]) (hs : K.facts.async t.expr = false)
    (ts : List T) (ρ0 : Env V) (ρs : List (Env V)) (h : ∀ ρ ∈ ρ0 :: ρs, Evals J P ρ ts)
    (ha : Active J ((ρ0 :: ρs).getLast (by simp)) sub ts) :
    ∃ xs w ens tag as G v s, run J P ts ρ0 (ρs.map .set) = .ok (xs, w) ∧ ens = elemNs e.name fns f.encl ∧
      tag = normTag ens e.name ∧ Below [.elem ens tag as G] (stripL (domL xs)) ∧
      ((ρ0 :: ρs).getLast (by simp)) t.expr = .ok v ∧ (J.nullish v = false → J.toStr v = .ok s) ∧
      (J.nullish v = true → G = []) ∧ G = P ⟨ens, tag⟩ s ∧
      (Foreign P → ens ≠ .html → e.name ∉ integration →
        ∀ ns nm as ks, F.elem ns nm as ks ∈ G → nm ∉ breakout → ns = ens) := by
  obtain ⟨ens, tag, as, he, htag, h'⟩ := lower_element K rec f fns ign src e hf hl
  rcases h' with ⟨t', h1, -, rfl⟩ | ⟨h1, -⟩
  · rw [hc] at h1
    cases h1
    obtain ⟨xs, w, s, v, h2, h3, h4, h5, h6⟩ := sole_nodes J P L S ts ρ0 ρs h _ _ _ _ ha
    refine ⟨xs, w, ens, tag, as, _, v, s, h2, he, htag, h3, h4, h5, h6, rfl, ?_⟩
    intro hP hn hi ns nm as ks hm hb
    refine hP _ s hn ?_ _ _ _ _ hm hb
    have : tag = e.name := by
      rw [htag]; unfold normTag; rw [ite_eq_right]; clear htag he; cases ens; exact absurd rfl hn; all_goals decide
    rw [this]; exact hi
  · exact absurd ⟨t, hc, hs⟩ h1

/-- **The content of a component with the `namespace` option** (html-tag.namespace): a root fragment without elements and
    blocks at its top level has the namespace that it inherits, that of the option. -/
theorem root_content (c : ClsCtx) (n : Ns) (nodes : List Node)
    (h : ∀ m ∈ nodes, (∃ t, m = .htmlTag t) ∨ (∃ t, m = .expressionTag t)) :
    fragNs c n .rootLike nodes = n := by
  have e : nodes.map (nnodeOf c 100000) = List.replicate nodes.length .other := by
    refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    rcases h m hm with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> rfl
  have hw : ∀ k : Nat, ((List.replicate k Markup.NNode.other).flatMap Markup.leavesOf).foldl Markup.walkLeaf .keep =
      .keep := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, Markup.leavesOf, Markup.walkLeaf] using ih
  have ht : ∀ k : Nat, Markup.inferTop (toM n) none (List.replicate k .other) = toM n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, Markup.inferTop] using ih
  simp only [fragNs, Markup.inferNs, Markup.walk, e, hw, ht]
  cases n <;> rfl

end SvelteSSR.Pkg10TemplateTags13
