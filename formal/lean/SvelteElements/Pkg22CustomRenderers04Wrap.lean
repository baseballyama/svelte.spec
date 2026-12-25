/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-04": the elements of a whole tree, the wrapper of
  a component with custom property attributes, and updates.

  * `elems_from`: where every element of the tree comes from, and the renderer that is current there
    (renderer.attr.custom-properties, renderer.css.scoping-class);
  * `scoping_class` (renderer.css.scoping-class);
  * `wrap_component`, `wrap_fragment`, `wrap_name`, `wrap_decls`, `wrap_text`, `inside_svg`, `wrap_in_element`
    (renderer.attr.custom-properties, renderer.attr.custom-properties-wrapper);
  * `wrap_dom`, `wrap_as_dom` (renderer.attr.custom-properties-dom-content);
  * `string_calls`, `element_update`, `wrap_update`: the calls of an update.
-/
import SvelteElements.Pkg22CustomRenderers04Calls
import SvelteStyle.FullRuntime

namespace SvelteElements.Pkg22CustomRenderers04

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Prog Rd place Store Rec)
open SvelteRender.BindEventsExt.Markup (oget ohas oset merge lastOf)
open SvelteElements.Pkg22CustomRenderers03
open SvelteRender.Pkg14ElementDirectives03 (ValidName tokenSet attrTokens)
open SvelteRender.Pkg14ElementDirectives04 (dirValue Decl absent)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (x : CfgX V)

/-! ## Where the elements come from -/

mutual
/-- The elements and crossings of a tree in content of `r`, each with the renderer that is current at its
    place. -/
def relT (r : Rd) : Tr V → List (Rd × String × List (String × V))
  | .elem n as cs => (r, n, as) :: relL (under r n) cs
  | _ => []
/-- `relT` for a list. -/
def relL (r : Rd) : List (Tr V) → List (Rd × String × List (String × V))
  | [] => []
  | t :: ts => relT r t ++ relL r ts
end

theorem relL_append (r : Rd) (a b : List (Tr V)) : relL r (a ++ b) = relL r a ++ relL r b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [relL, ih]

mutual
theorem rel_stripT : ∀ (t : T V Nat) (r : Rd), relL r (stripT t) = (rdsT r t).map fun e => (e.1, e.2.name, e.2.items)
  | .text _ _ _, _ => rfl
  | .comment _ _ m _, _ => by cases m <;> rfl
  | .elem _ _ n as cs, r => by simp [stripT, relL, relT, rdsT, rel_stripL cs]
theorem rel_stripL : ∀ (ts : List (T V Nat)) (r : Rd), relL r (stripL ts) = (rdsL r ts).map fun e => (e.1, e.2.name, e.2.items)
  | [], _ => rfl
  | t :: ts, r => by simp [stripL, relL_append, rdsL, rel_stripT t, rel_stripL ts]
end

/-- **What an element of a tree is**, where the renderer `r` is current: a regular element or a
    `svelte:element` that is written in a component with the renderer `r`, with the items of its start tag
    and the scoping class that this component gives it; the wrapper of a component element that is written
    in a component with the renderer `r`; or a crossing. -/
inductive Origin (r : Rd) : String → List (String × V) → Prop where
  | elem (o : Own) (e : Element) (sc : EScope V) (items : List (String × V)) : o.rd = r → e.form = .regular →
      itemsX x false (o.scope e) sc e.attributes = .ok items → Origin r (elN e.name) items
  | dyn (o : Own) (e : Element) (sc : EScope V) (v : V) (t : String) (items : List (String × V)) : o.rd = r →
      e.form = .special .element → dynTag x.base sc e.attributes = .ok v → x.base.C.string? v = some t →
      itemsX x true (o.scope e) sc (e.attributes.filter notThis) = .ok items → Origin r (elN t) items
  | wrapper (o : Own) (e : Element) (fns : Ns) (sc : EScope V) (vs : List (String × Option String)) : o.rd = r →
      isComp e = true → customs e.attributes ≠ [] → customVals x sc (customs e.attributes) = .ok vs →
      Origin r (elN (wrapName x fns)) [("style", ofOpt x.base (styleText (wrapDecls x fns vs)))]
  | crossing (g : Rd) : g ≠ r → Origin r (crN g) []

mutual
theorem frag_from : ∀ {r : Rd} {o : Own} {q : Part V} {es : List (Tr V)}, XFrag x r o q es → o.rd = r →
    ∀ e ∈ relL r es, Origin x e.1 e.2.1 e.2.2
  | _, _, _, _, .mk _ _ _ _ _ _ h, hr => nodes_from h hr
theorem nodes_from : ∀ {r : Rd} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {ns : List Node} {es : List (Tr V)},
    XNodes x r o f fns sc ns es → o.rd = r → ∀ e ∈ relL r es, Origin x e.1 e.2.1 e.2.2
  | _, _, _, _, _, _, _, .nil _ _ _ _ _, _, e, he => by cases he
  | _, _, _, _, _, _, _, .run _ _ _ _ _ _ _ _ _ _ _ h, hr, e, he => nodes_from h hr e he
  | _, _, _, _, _, _, _, .comment _ _ _ _ _ _ _ _ _ h, hr, e, he => nodes_from h hr e he
  | _, _, _, _, _, _, _, .elem r o _ _ sc e' _ items a b hf hi h1 h2, hr, e, he => by
    have ih1 := frag_from h1 hr
    have ih2 := nodes_from h2 hr
    simp only [relL, relT, List.cons_append, List.mem_cons, List.mem_append, under, cross_elN, Option.getD_none] at he
    rcases he with rfl | he | he
    · exact .elem o e' sc items hr hf hi
    · exact ih1 e he
    · exact ih2 e he
  | _, _, _, _, _, _, _, .dyn r o _ _ sc e' _ v t items a b hf hv _ ht hi h1 h2, hr, e, he => by
    have ih1 := frag_from h1 hr
    have ih2 := nodes_from h2 hr
    simp only [relL, relT, List.cons_append, List.mem_cons, List.mem_append, under, cross_elN, Option.getD_none] at he
    rcases he with rfl | he | he
    · exact .dyn o e' sc v t items hr hf hv ht hi
    · exact ih1 e he
    · exact ih2 e he
  | _, _, _, _, _, _, _, .dynNone _ _ _ _ _ _ _ _ _ _ _ _ h, hr, e, he => nodes_from h hr e he
  | _, _, _, _, _, _, _, .parts r o _ fns sc n _ ps a w b _ _ h1 hw h2, hr, e, he => by
    have ih1 := parts_from h1 hr
    have ih2 := nodes_from h2 hr
    rw [relL_append] at he
    rcases List.mem_append.mp he with he | he
    · rcases hw with ⟨_, rfl⟩ | ⟨e', vs, _, g2, g3, g4, rfl⟩
      · exact ih1 e he
      · simp only [relL, relT, List.append_nil, List.mem_cons, under, cross_elN, Option.getD_none] at he
        rcases he with rfl | he
        · exact .wrapper o e' fns sc vs hr g2 g3 g4
        · exact ih1 e he
    · exact ih2 e he
theorem parts_from : ∀ {r : Rd} {o : Own} {n : Node} {qs : List (Part V)} {es : List (Tr V)}, XParts x r o n qs es →
    o.rd = r → ∀ e ∈ relL r es, Origin x e.1 e.2.1 e.2.2
  | _, _, _, _, _, .nil _ _ _, _, e, he => by cases he
  | _, _, _, _, _, .cons r o n q _ a w b h1 hc h2, hr, e, he => by
    have ih1 := frag_from h1 rfl
    have ih2 := parts_from h2 hr
    rw [relL_append] at he
    rcases List.mem_append.mp he with he | he
    · rcases hc with ⟨g1, rfl⟩ | ⟨g1, _, rfl⟩
      · rw [← g1] at he; exact ih1 e he
      · simp only [relL, relT, List.append_nil, List.mem_cons, under, cross_crN, Option.getD_some] at he
        rcases he with rfl | he
        · exact .crossing _ g1
        · exact ih1 e he
    · exact ih2 e he
end

/-- **Every element of the tree of a mounted component**, on every side of every crossing
    (renderer.attr.custom-properties, renderer.attr.custom-properties-dom-content,
    renderer.css.scoping-class): where the renderer `r'` is current, it is an element of the template of a
    component with the renderer `r'`, with its items, or the wrapper of a component element in such a
    template, or a crossing. -/
theorem elems_from {n : Nat} {r : Rd} {o : Own} {root : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (h : evRootX x n r o root sc = .ok ts) : ∀ e ∈ relL r (stripL ts), Origin x e.1 e.2.1 e.2.2 := by
  obtain ⟨a, h1, hc⟩ := rootX_exact x h
  intro e he
  rcases hc with ⟨g1, hs⟩ | ⟨g1, _, hs⟩ <;> rw [hs] at he
  · rw [← g1] at he; exact frag_from x h1 rfl e he
  · simp only [relL, relT, List.append_nil, List.mem_cons, under, cross_crN, Option.getD_some] at he
    rcases he with rfl | he
    · exact .crossing _ g1
    · exact frag_from x h1 rfl e he

/-- **The renderer of every attribute call** (renderer.attr.custom-properties, renderer.css.scoping-class): a call
    for the element `y` in a mount or an update to the tree of a component is made on the renderer `r'` that
    is current at the place of `y`, and `y` is an element of a component with the renderer `r'`, the wrapper
    of a component element in the template of one, or a crossing. -/
theorem attr_from {n : Nat} {r : Rd} {o : Own} {root : List Node} {sc : EScope V} {ts : List (T V Unit)}
    (h : evRootX x n r o root sc = .ok ts) (p len : Nat) (lay : List (T V Nat)) {r' : Rd} {y : Nat} {a : AOp V}
    (hc : (r', AOp.call y a) ∈ rcL x r p lay ts len) :
    ∃ e, (r', e) ∈ rdsL r (updL x.base p lay ts len).lay ∧ e.x = y ∧ Origin x r' e.name e.items := by
  obtain ⟨e, h1, h2⟩ := attr_rcL x ts r p lay len r' y a hc
  refine ⟨e, h1, h2, ?_⟩
  have := elems_from x h (r', e.name, e.items) (by
    rw [← erase_updL x.base ts p lay len, stripL_erase, rel_stripL]
    exact List.mem_map_of_mem (f := fun e => (e.1, e.2.name, e.2.items)) h1)
  exact this

/-! ## The scoping class -/

/-- **The scoping class is in the class of exactly the elements that the style sheet may match**
    (renderer.css.scoping-class): for an element `e` of a component `c` whose scoping class is `hash`,
    whatever the renderer of the component is, the `class` attribute is the String `s`, whose tokens
    contain `hash` exactly when PruneStyleSheet marks `e` as scoped, unless the author writes `hash`
    as a class. The marks are those of a DOM component with the same template and style sheet:
    `scopeOf` does not get the renderer. -/
theorem scoping_class (L : Law x) (gx : Js → SvelteStyle.GExpr) (m : Nat) (c : Component) (hash : String)
    {dyn : Bool} {e : Element} {sc : EScope V} {its : List AttrItem} {items : List (String × V)}
    (h : itemsX x dyn (scopeOf gx m hash c e) sc its = .ok items)
    (hv : ∀ n ∈ Pkg14ElementDirectives03.classNames its, ValidName n) (hh : ValidName hash)
    (hn : hash ∉ Pkg14ElementDirectives03.classNames its) :
    ∃ b ds s, Pkg14ElementDirectives03.startTag x.cls x.base.C dyn (vals sc) (its.filter isClassItem) = .ok (b, ds) ∧
      want x.base items "class" = s.map x.base.C.ofString ∧
      (e.span.start ∈ (marksOf gx m c).els → hash ∈ attrTokens s) ∧
      (hash ∉ attrTokens b → hash ∈ attrTokens s → e.span.start ∈ (marksOf gx m c).els) := by
  by_cases hm : e.span.start ∈ (marksOf gx m c).els
  · have hs : scopeOf gx m hash c e = some hash := by simp [scopeOf, hm]
    rw [hs] at h
    obtain ⟨b, ds, s, h1, h2, _⟩ := class_value x L h hv (by rintro n ⟨⟩; exact hh)
    obtain ⟨t, h3, h4⟩ := class_scoped x L h hv hh hn
    refine ⟨b, ds, s, h1, h2, fun _ => ?_, fun _ _ => hm⟩
    rw [h2] at h3
    cases s with
    | none => cases h3
    | some s =>
      have : some (x.base.C.ofString s) = some (x.base.C.ofString t) := h3
      have e2 := congrArg (fun o => o.bind x.base.C.string?) this
      simp only [Option.bind_some, L.str.string] at e2
      cases e2; exact h4
  · have hs : scopeOf gx m hash c e = none := by simp [scopeOf, hm]
    rw [hs] at h
    obtain ⟨b, ds, s, h1, h2, h3⟩ := class_unscoped x L h hv
    exact ⟨b, ds, s, h1, h2, fun h => absurd h hm, fun hb hs => absurd ((h3 _ hs).resolve_left hb) hn⟩

/-! ## The wrapper -/

/-- **What an element that renders a component gives in content of the renderer `r`** (component.dynamic.nullish,
    sec-custom-renderer-component-instantiation): nothing when it is a dynamic component without a
    component now; otherwise the content of the root fragment of the component that is rendered now (`shown`),
    in place, or in a crossing when the renderer of the component is another one. -/
def Renders (r : Rd) (sc : EScope V) (e : Element) (w : List (Tr V)) : Prop :=
  (shown x sc e = .ok none ∧ w = []) ∨ ∃ k m c q a, shown x sc e = .ok (some (k, m)) ∧
    x.base.comps.lookup m = some c ∧ q.body = c.body ∧ q.f = rootCtx (x.comp m).ns ∧ q.par = .rootLike ∧
    XFrag x (x.comp m).rd (x.comp m) q a ∧ Crossed r (x.comp m).rd a w

theorem parts_renders {r : Rd} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} (hf : isComp e = true)
    {ps : List (Part V)} (h : planX x f fns sc (.element e) = .ok ps) {w : List (Tr V)}
    (h3 : XParts x r o (.element e) ps w) : Renders x r sc e w := by
  rcases planX_comp x hf h with ⟨h1, rfl⟩ | ⟨k, m, c, q, h1, hm, rfl, hk, hb, hq, hp⟩
  · cases h3; exact .inl ⟨h1, rfl⟩
  · cases h3 with
    | cons _ _ _ _ _ a' w' b' g1 g2 g3 =>
      cases g3
      rw [ownOf_shown x hf h1 hk] at g1 g2
      exact .inr ⟨k, m, c, q, a', h1, hm, hb, hq, hp, g1, by simpa using g2⟩

/-- The content of an element that renders a component, with or without a wrapper. -/
theorem comp_inv {r : Rd} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} {ns : List Node}
    {es : List (Tr V)} (h : XNodes x r o f fns sc (.element e :: ns) es) (hf : isComp e = true) :
    ∃ a w b, Renders x r sc e a ∧ Wrap x fns sc (.element e) a w ∧ es = w ++ b ∧ XNodes x r o f fns sc ns b := by
  have hn : ∀ {k}, e.form = k → k ≠ .component → k ≠ .special .component → False := by
    rintro k rfl h1 h2; rcases isComp_iff.mp hf with h | h
    · exact h1 h
    · exact h2 h
  cases h with
  | run _ _ _ _ _ _ _ _ _ h1 => cases h1
  | elem _ _ _ _ _ _ _ _ _ _ h1 => exact (hn h1 (by decide) (by decide)).elim
  | dyn _ _ _ _ _ _ _ _ _ _ _ _ h1 => exact (hn h1 (by decide) (by decide)).elim
  | dynNone _ _ _ _ _ _ _ _ _ h1 => exact (hn h1 (by decide) (by decide)).elim
  | parts _ _ _ _ _ _ _ ps a w b _ h2 h3 h4 h5 => exact ⟨a, w, b, parts_renders x hf h2 h3, h4, rfl, h5⟩

/-- **A component with custom property attributes is in one wrapper** (renderer.attr.custom-properties,
    renderer.attr.custom-properties-dom-content): in the content of a fragment of the component `o` where
    the renderer `r` is current, a component element, static or dynamic, or a `svelte:component`, with custom
    property attributes gives exactly one node: an element with the name `wrapName` and the item `style` of
    the declarations `wrapDecls`, whose children `w` are the content of the component that is rendered now, in
    place or, when the renderer of the component is another one, in a crossing (`Renders`). -/
theorem wrap_component {r : Rd} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} {ns : List Node}
    {es : List (Tr V)} (h : XNodes x r o f fns sc (.element e :: ns) es) (hf : isComp e = true)
    (hc : customs e.attributes ≠ []) :
    ∃ vs w b, customVals x sc (customs e.attributes) = .ok vs ∧ Renders x r sc e w ∧
      es = .elem (elN (wrapName x fns)) [("style", ofOpt x.base (styleText (wrapDecls x fns vs)))] w :: b ∧
      XNodes x r o f fns sc ns b := by
  obtain ⟨a, w, b, h1, h2, rfl, h3⟩ := comp_inv x h hf
  rcases h2 with ⟨k1, _⟩ | ⟨e', vs, k0, _, _, k4, rfl⟩
  · exact absurd (k1 e rfl hf) hc
  · cases k0; exact ⟨vs, a, b, k4, h1, rfl, h3⟩

/-- A component without custom property attributes has no wrapper (sec-component-custom-properties). -/
theorem wrap_absent {r : Rd} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} {ns : List Node}
    {es : List (Tr V)} (h : XNodes x r o f fns sc (.element e :: ns) es) (hf : isComp e = true)
    (hc : customs e.attributes = []) :
    ∃ w b, Renders x r sc e w ∧ es = w ++ b ∧ XNodes x r o f fns sc ns b := by
  obtain ⟨a, w, b, h1, h2, rfl, h3⟩ := comp_inv x h hf
  rcases h2 with ⟨_, rfl⟩ | ⟨e', vs, k0, _, k3, _, _⟩
  · exact ⟨w, b, h1, rfl, h3⟩
  · cases k0; exact absurd hc k3

/-- The content of a list of nodes splits at any node that is not a text. -/
theorem nodes_split {r : Rd} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {nd : Node} (hr : isRun nd = false)
    (b : List Node) : ∀ (m : Nat) (a : List Node), a.length ≤ m → ∀ (es : List (Tr V)),
      XNodes x r o f fns sc (a ++ nd :: b) es → ∃ c d, es = c ++ d ∧ XNodes x r o f fns sc (nd :: b) d := by
  have hdrop : ∀ a : List Node, (a ++ nd :: b).dropWhile isRun = a.dropWhile isRun ++ nd :: b := by
    intro a
    induction a with
    | nil => simp [hr]
    | cons u a iha => by_cases hu : isRun u = true <;> simp [hu, iha]
  intro m
  induction m with
  | zero =>
    intro a ha es h
    obtain rfl : a = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[], es, rfl, h⟩
  | succ m ih =>
    intro a ha es h
    cases a with
    | nil => exact ⟨[], es, rfl, h⟩
    | cons u a =>
      have hl : a.length ≤ m := by simp at ha; omega
      rw [List.cons_append] at h
      cases h with
      | run _ _ _ _ _ _ _ s es' hu _ h3 =>
        rw [← List.cons_append, hdrop, List.dropWhile_cons_of_pos hu] at h3
        obtain ⟨c, d, h4, h5⟩ := ih _ (Nat.le_trans (List.dropWhile_sublist (l := a) isRun).length_le hl) _ h3
        exact ⟨.text s :: c, d, by rw [h4]; rfl, h5⟩
      | comment _ _ _ _ _ c' _ es' _ h2 =>
        obtain ⟨c, d, h4, h5⟩ := ih _ hl _ h2; exact ⟨_ :: c, d, by rw [h4]; rfl, h5⟩
      | elem _ _ _ _ _ _ _ _ _ es' _ _ _ h2 =>
        obtain ⟨c, d, h4, h5⟩ := ih _ hl _ h2; exact ⟨_ :: c, d, by rw [h4]; rfl, h5⟩
      | dyn _ _ _ _ _ _ _ _ _ _ _ es' _ _ _ _ _ _ h2 =>
        obtain ⟨c, d, h4, h5⟩ := ih _ hl _ h2; exact ⟨_ :: c, d, by rw [h4]; rfl, h5⟩
      | dynNone _ _ _ _ _ _ _ _ _ _ _ _ h2 => exact ih _ hl _ h2
      | parts _ _ _ _ _ _ _ _ _ w es' _ _ _ _ h2 =>
        obtain ⟨c, d, h4, h5⟩ := ih _ hl _ h2; exact ⟨w ++ c, d, by rw [h4, List.append_assoc], h5⟩

theorem comp_sg {e : Element} (hf : isComp e = true) : sg x.base.preserveComments (.element e) = true := by
  rcases isComp_iff.mp hf with h | h <;> simp [sg, inPlace, Lower.rendersInPlace, h] <;> rfl

/-- **The wrapper of every component element of a fragment** (renderer.attr.custom-properties,
    renderer.attr.custom-properties-wrapper): in the content of a fragment, the wrapper is a node of the
    fragment itself, so its renderer is the one that is current in the fragment, and its name and
    `display: contents` depend on the namespace of the fragment (sec-fragment-namespace, `fragNs`), which
    is that of a DOM component. -/
theorem wrap_fragment {r : Rd} {o : Own} {q : Part V} {es : List (Tr V)} (h : XFrag x r o q es) {e : Element}
    (he : .element e ∈ q.body) (hf : isComp e = true) (hc : customs e.attributes ≠ []) :
    ∃ sc vs w, fragSc x.base (q.f.resetC (fragNs q.f.cls q.f.inh q.par q.body)) q.sc q.body = .ok sc ∧
      customVals x sc (customs e.attributes) = .ok vs ∧ Renders x r sc e w ∧
      .elem (elN (wrapName x (fragNs q.f.cls q.f.inh q.par q.body)))
        [("style", ofOpt x.base (styleText (wrapDecls x (fragNs q.f.cls q.f.inh q.par q.body) vs)))] w ∈ es := by
  cases h with
  | mk _ _ _ sc _ h0 h =>
    have hg := comp_sg x hf
    obtain ⟨a, b, hab⟩ := List.append_of_mem (clean_keeps x.base (f := q.f)
      (fns := fragNs q.f.cls q.f.inh q.par q.body) he hg)
    rw [hab] at h
    obtain ⟨c, d, rfl, h2⟩ := nodes_split x rfl b a.length a (Nat.le_refl _) _ h
    obtain ⟨vs, w, b', h3, h4, rfl, _⟩ := wrap_component x h2 hf hc
    exact ⟨sc, vs, w, h0, h3, h4, List.mem_append_right _ List.mem_cons_self⟩

/-- **The name of the wrapper** (renderer.attr.custom-properties-wrapper): where the renderer `r` is current,
    the wrapper in an HTML or MathML position is created with `createElement("svelte-css-wrapper")` of `r`
    (by `mount_rc` the calls of the mount are `ckL`). -/
theorem wrap_name {fns : Ns} (h : fns ≠ .svg) (r : Rd) (as : List (String × V)) (w b : List (Tr V)) :
    ckL r (.elem (elN (wrapName x fns)) as w :: b) =
      (r, .element (elN "svelte-css-wrapper")) :: (ckL r w ++ ckL r b) := by
  have : wrapName x fns = "svelte-css-wrapper" := by cases fns <;> first | rfl | exact absurd rfl h
  simp [ckL, ckT, under, cross_elN, this]

/-- **The namespace of a position inside elements named like SVG ones** (renderer.attr.custom-properties-wrapper):
    the content of `foreignObject` is in the HTML namespace, whatever surrounds the element, so the wrapper in it
    is `svelte-css-wrapper`. -/
theorem foreign_html (f : FCtx) (fns : Ns) (cs body : List Node) :
    fragNs (f.inside "foreignObject" (elemNs "foreignObject" fns f.encl)
        (ofM (Markup.childNs "foreignObject" (clsU f.cls "foreignObject" cs)))).cls
      (f.inside "foreignObject" (elemNs "foreignObject" fns f.encl)
        (ofM (Markup.childNs "foreignObject" (clsU f.cls "foreignObject" cs)))).inh
      (.regular "foreignObject" (clsU f.cls "foreignObject" cs)) body = .html := by
  rfl

/-- **The namespace of the content of any element** (renderer.attr.custom-properties-wrapper, sec-childnamespace):
    it is SVG only inside an element that is an SVG element (by its name, `a` and `title` by their place) and
    is not `foreignObject`. -/
theorem inside_svg (f f' : FCtx) (name : String) (cs body : List Node) :
    fragNs f'.cls f'.inh (.regular name (clsU f.cls name cs)) body = .svg ↔
      name ≠ "foreignObject" ∧ isSvgEl f.cls name cs = true := by
  by_cases hn : name = "foreignObject"
  · subst hn; simp [fragNs, Markup.childNs, ofM]
  · by_cases hs : isSvgEl f.cls name cs = true
    · simp [fragNs, Markup.childNs, clsU, hn, hs, ofM]
    · by_cases hm : Markup.mathNames.contains name = true <;>
        simp only [fragNs, Markup.childNs, clsU, hn, hs, hm, beq_iff_eq, ite_true, ite_false, Bool.false_eq_true,
          ofM, and_false, reduceCtorEq]

/-- **An element whose name is not an SVG element name** (renderer.attr.custom-properties-wrapper): its content is
    not in the SVG namespace, whatever surrounds the element, also an element named `svg`. -/
theorem other_not_svg (c : ClsCtx) (inh : Ns) {name : String} (cs body : List Node) (h1 : name ∉ Markup.svgNames)
    (h2 : name ≠ "a") (h3 : name ≠ "title") : fragNs c inh (.regular name (clsU c name cs)) body ≠ .svg := by
  intro h
  have := ((inside_svg { cls := c, inh } { cls := c, inh } name cs body).mp h).2
  simp [isSvgEl, svgByAnc, h1, h2, h3] at this

/-- **The namespace of a fragment without elements** (renderer.attr.custom-properties-wrapper,
    sec-inferfragmentnamespace), such as a root fragment or the content of a block with only components: the one
    around it; for the root it is that of the `namespace` option (`rootP`). -/
theorem only_components (c : ClsCtx) (inh : Ns) {body : List Node}
    (h : ∀ n ∈ body, ∃ e : Element, n = .element e ∧ isComp e = true) :
    fragNs c inh .rootLike body = inh ∧ fragNs c inh .block body = inh := by
  have ho : ∀ n ∈ body, nnodeOf c 100000 n = .other := by
    intro n hn
    obtain ⟨e, rfl, he⟩ := h n hn
    rcases isComp_iff.mp he with he | he <;> simp only [nnodeOf, he]
  have hl : body.map (nnodeOf c 100000) = List.replicate body.length .other := by
    rw [List.eq_replicate_iff]
    exact ⟨by simp, fun b hb => by obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hb; exact ho n hn⟩
  have hw : ∀ n : Nat, Markup.walk (List.replicate n .other) = .keep := by
    intro n
    unfold Markup.walk
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.flatMap_cons, List.foldl_append]; exact ih
  have ht : ∀ n : Nat, Markup.inferTop (toM inh) none (List.replicate n .other) = toM inh := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; exact ih
  have hi : ofM (toM inh) = inh := by cases inh <;> rfl
  constructor
  · simp only [fragNs, Markup.inferNs, hl, hw, ht, hi]
  · simp only [fragNs, Markup.inferNs, hl, ht, hi]

/-! ### The declarations -/

theorem mem_customs {its : List AttrItem} {n : String} {a : AVal} : (n, a) ∈ customs its ↔
    ∃ t, AttrItem.attribute t ∈ its ∧ t.name = n ∧ n.startsWith "--" = true ∧ Lower.avalOf t.value = a := by
  induction its with
  | nil => simp [customs]
  | cons i its ih =>
    cases i with
    | «attribute» t =>
      by_cases ht : t.name.startsWith "--" = true
      · simp only [customs, ht, ite_true, List.mem_cons, ih, AttrItem.attribute.injEq, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨u, h1, h2⟩)
          · exact ⟨t, .inl rfl, rfl, ht, rfl⟩
          · exact ⟨u, .inr h1, h2⟩
        · rintro ⟨u, rfl | h1, h2, h3, h4⟩
          · exact .inl ⟨h2.symm, h4.symm⟩
          · exact .inr ⟨u, h1, h2, h3, h4⟩
      · simp only [customs, ht, Bool.false_eq_true, ite_false, ih, List.mem_cons, AttrItem.attribute.injEq]
        constructor
        · rintro ⟨u, h1, h2⟩; exact ⟨u, .inr h1, h2⟩
        · rintro ⟨u, rfl | h1, h2, h3, h4⟩
          · rw [← h2] at h3; exact absurd h3 (by simp [ht])
          · exact ⟨u, h1, h2, h3, h4⟩
    | _ => simp [customs, ih]

theorem customVals_names {sc : EScope V} : ∀ {cs : List (String × AVal)} {vs : List (String × Option String)},
    customVals x sc cs = .ok vs → vs.map (·.1) = cs.map (·.1)
  | [], vs, h => by cases h; rfl
  | (n, a) :: cs, vs, h => by
    obtain ⟨v, _, h⟩ := E.bind_ok h
    obtain ⟨r, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp [customVals_names h2]

theorem customVals_mem {sc : EScope V} : ∀ {cs : List (String × AVal)} {vs : List (String × Option String)},
    customVals x sc cs = .ok vs → ∀ n v, (n, v) ∈ vs ↔ ∃ a, (n, a) ∈ cs ∧ dirValue x.base.C (vals sc) a = .ok v ∧ (n, v) ∈ vs
  | [], vs, h, n, v => by cases h; simp
  | (m, a) :: cs, vs, h, n, v => by
    obtain ⟨w, h1, h⟩ := E.bind_ok h
    obtain ⟨r, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with he | hr
      · cases he; exact ⟨a, List.mem_cons_self, h1, hm⟩
      · obtain ⟨b, h3, h4, _⟩ := (customVals_mem h2 n v).mp hr
        exact ⟨b, List.mem_cons_of_mem _ h3, h4, hm⟩
    · rintro ⟨_, _, _, hm⟩; exact hm

theorem customVals_all {sc : EScope V} : ∀ {cs : List (String × AVal)} {vs : List (String × Option String)},
    customVals x sc cs = .ok vs → ∀ n a, (n, a) ∈ cs → ∃ v, dirValue x.base.C (vals sc) a = .ok v ∧ (n, v) ∈ vs
  | [], _, _, _, _, h => by cases h
  | (m, b) :: cs, vs, h, n, a, hm => by
    obtain ⟨w, h1, h⟩ := E.bind_ok h
    obtain ⟨r, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    rcases List.mem_cons.mp hm with he | hr
    · cases he; exact ⟨w, h1, List.mem_cons_self⟩
    · obtain ⟨v, h3, h4⟩ := customVals_all h2 n a hr; exact ⟨v, h3, List.mem_cons_of_mem _ h4⟩

/-- The value of a custom property (css.custom-property.nullish): none when the value of the attribute is
    null, undefined or the empty String, and otherwise its String. -/
theorem custom_value {sc : EScope V} {a : AVal} {w : V} (hw : attrValue x.base.C (vals sc) a = .ok w)
    {v : Option String} (h : dirValue x.base.C (vals sc) a = .ok v) :
    (v = none ↔ x.base.C.nullish w = true ∨ x.base.C.string? w = some "") ∧
      ∀ s, v = some s → x.base.C.text w = .ok s := by
  unfold dirValue at h
  rw [hw] at h
  simp only [bind, Except.bind] at h
  by_cases ha : absent x.base.C w = true
  · rw [ite_eq_left ha] at h
    cases h
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, by rintro s ⟨⟩⟩
    simpa [absent] using ha
  · rw [ite_eq_right ha] at h
    obtain ⟨s, h1, h⟩ := E.bind_ok h
    cases E.pure_ok h
    refine ⟨⟨by rintro ⟨⟩, fun h0 => absurd (by simpa [absent] using h0) ha⟩, by rintro s ⟨⟩; exact h1⟩

/-- **The declarations of the wrapper** (renderer.attr.custom-properties,
    renderer.attr.custom-properties-wrapper): in an HTML or MathML position the first one is `display: contents`;
    the others are exactly one `name: value` for each custom property attribute whose value is not null,
    undefined or the empty String (`custom_value`), without a priority. In an SVG position whether there is
    `display: contents` is the choice of the implementation. The names are distinct (attr.duplicate). -/
theorem wrap_decls {fns : Ns} {sc : EScope V} {its : List AttrItem} {vs : List (String × Option String)}
    (h : customVals x sc (customs its) = .ok vs) (hn : ((customs its).map (·.1)).Nodup) :
    (fns ≠ .svg → (wrapDecls x fns vs).head? = some ("display", "contents", false)) ∧
    (∀ d ∈ wrapDecls x fns vs, d = ("display", "contents", false) ∨ d ∈ customDecls vs) ∧
    (∀ n s i, (n, s, i) ∈ customDecls vs ↔ i = false ∧ ∃ t, AttrItem.attribute t ∈ its ∧ t.name = n ∧
      n.startsWith "--" = true ∧ dirValue x.base.C (vals sc) (Lower.avalOf t.value) = .ok (some s)) ∧
    ((customDecls vs).map (·.1)).Nodup ∧ (customDecls vs).Sublist (wrapDecls x fns vs) := by
  have hnd : (vs.map (·.1)).Nodup := by rw [customVals_names x h]; exact hn
  have hcd : ∀ n s i, (n, s, i) ∈ customDecls vs ↔ i = false ∧ (n, some s) ∈ vs := by
    intro n s i
    unfold customDecls
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨m, v⟩, h1, h2⟩
      cases v with
      | none => cases h2
      | some v => cases h2; exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h1⟩; exact ⟨_, h1, rfl⟩
  refine ⟨fun hf => ?_, fun d hd => ?_, fun n s i => ?_, ?_, List.sublist_append_right _ _⟩
  · unfold wrapDecls
    have : (fns == .svg) = false := by cases fns <;> first | rfl | exact absurd rfl hf
    rw [this]; rfl
  · unfold wrapDecls at hd
    rcases List.mem_append.mp hd with hd | hd
    · split at hd
      · cases hd
      · simp only [List.mem_singleton] at hd; exact .inl hd
    · exact .inr hd
  · rw [hcd]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hm
      obtain ⟨a, h1, h2, _⟩ := (customVals_mem x h n (some s)).mp hm
      obtain ⟨t, g1, g2, g3, rfl⟩ := mem_customs.mp h1
      exact ⟨t, g1, g2, g3, h2⟩
    · rintro ⟨t, g1, g2, g3, g4⟩
      obtain ⟨v, h1, h2⟩ := customVals_all x h n _ (mem_customs.mpr ⟨t, g1, g2, g3, rfl⟩)
      rw [g4] at h1; cases h1; exact h2
  · have : ((customDecls vs).map (·.1)).Sublist (vs.map (·.1)) := by
      unfold customDecls
      clear h hnd hcd
      induction vs with
      | nil => exact .refl _
      | cons p vs ih =>
        obtain ⟨n, v⟩ := p
        cases v with
        | none => exact ih.cons _
        | some v => exact ih.cons_cons _
    exact hnd.sublist this

theorem declText_cons (d : Decl) (ds : List Decl) : ∃ rest, declText (d :: ds) =
    d.1 ++ ": " ++ d.2.1 ++ (if d.2.2 then " !important;" else ";") ++ rest := by
  cases ds with
  | nil => exact ⟨"", by simp [declText, String.intercalate_singleton]⟩
  | cons e ds => exact ⟨" " ++ declText (e :: ds), by
      simp only [declText, List.map_cons, String.intercalate_cons_cons, String.append_assoc]⟩

/-- **The `style` String of the wrapper begins with the declaration `display: contents`** in an HTML or MathML
    position (renderer.attr.custom-properties-wrapper). -/
theorem wrap_text {fns : Ns} (hf : fns ≠ .svg) (vs : List (String × Option String)) :
    ∃ rest, styleText (wrapDecls x fns vs) = some ("display: contents;" ++ rest) := by
  have : (fns == .svg) = false := by cases fns <;> first | rfl | exact absurd rfl hf
  have hw : wrapDecls x fns vs = ("display", "contents", false) :: customDecls vs := by
    unfold wrapDecls; rw [this]; rfl
  obtain ⟨rest, h⟩ := declText_cons ("display", "contents", false) (customDecls vs)
  refine ⟨rest, ?_⟩
  unfold styleText
  rw [hw, h]
  rfl

/-- **The wrapper in an element with another name, or in `foreignObject`** (renderer.attr.custom-properties-wrapper):
    in content of the renderer `r`, an element `p`, inside any element, whose name is `foreignObject`, or neither
    an SVG element name nor `a` or `title`: a component with custom property attributes in it gives an element
    `svelte-css-wrapper` among the children of `p`, whose `style` begins with `display: contents`. -/
theorem wrap_in_element {r : Rd} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {p : Element} {ns : List Node}
    {es : List (Tr V)} (h : XNodes x r o f fns sc (.element p :: ns) es) (hp : p.form = .regular)
    (hn : p.name = "foreignObject" ∨ (p.name ∉ Markup.svgNames ∧ p.name ≠ "a" ∧ p.name ≠ "title"))
    {e : Element} (he : .element e ∈ p.children) (hf : isComp e = true) (hc : customs e.attributes ≠ []) :
    ∃ items kids b rest w, es = .elem (elN p.name) items kids :: b ∧
      .elem (elN "svelte-css-wrapper") [("style", x.base.C.ofString ("display: contents;" ++ rest))] w ∈ kids := by
  cases h with
  | run _ _ _ _ _ _ _ _ _ h1 => cases h1
  | dyn _ _ _ _ _ _ _ _ _ _ _ _ h1 => rw [hp] at h1; cases h1
  | dynNone _ _ _ _ _ _ _ _ _ h1 => rw [hp] at h1; cases h1
  | parts _ _ _ _ _ _ _ _ _ _ _ hb => exact absurd hp (blkX_form hb).1
  | elem _ _ _ _ _ _ _ items a b _ _ h2 h3 =>
    obtain ⟨sc', vs, w, _, _, _, hm⟩ := wrap_fragment x h2 he hf hc
    dsimp only at hm
    generalize hq : fragNs _ _ _ _ = q at hm
    have hs : q ≠ .svg := by
      intro hs
      rw [hs, inside_svg f] at hq
      rcases hn with hn | ⟨h1, h2, h3⟩
      · exact hq.1 hn
      · have := hq.2; simp [isSvgEl, svgByAnc, h1, h2, h3] at this
    obtain ⟨rest, ht⟩ := wrap_text x hs vs
    have hw : wrapName x q = "svelte-css-wrapper" := by cases q <;> first | rfl | exact absurd rfl hs
    rw [hw, ht] at hm
    exact ⟨items, a, b, rest, w, rfl, hm⟩

/-! ### DOM content -/

/-- **A custom renderer component in DOM content** (renderer.attr.custom-properties-dom-content): when the
    current renderer is the DOM and the component has the custom renderer `g`, the wrapper is a node that the
    DOM creates, its only child is the crossing, which the DOM creates too, and the content of the
    component is created by `g` in this crossing. -/
theorem wrap_dom {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} {ns : List Node}
    {es : List (Tr V)} (h : XNodes x .dom o f fns sc (.element e :: ns) es) (hf : isComp e = true)
    (hc : customs e.attributes ≠ []) {k : KS V} {m : String} (hm : shown x sc e = .ok (some (k, m)))
    (hg : (x.comp m).rd ≠ .dom) :
    ∃ vs c q a b, customVals x sc (customs e.attributes) = .ok vs ∧
      x.base.comps.lookup m = some c ∧ q.body = c.body ∧ XFrag x (x.comp m).rd (x.comp m) q a ∧
      es = .elem (elN (wrapName x fns)) [("style", ofOpt x.base (styleText (wrapDecls x fns vs)))]
        [.elem (crN (x.comp m).rd) [] a] :: b ∧
      ckL .dom es = (.dom, .element (elN (wrapName x fns))) :: (.dom, .element (crN (x.comp m).rd)) ::
        (ckL (x.comp m).rd a ++ ckL .dom b) := by
  obtain ⟨vs, w, b, h1, h2, rfl, _⟩ := wrap_component x h hf hc
  rcases h2 with ⟨h2, _⟩ | ⟨k', m', c, q, a, h2, g1, g2, _, _, g3, g4⟩
  · rw [hm] at h2; cases h2
  · rw [hm] at h2; cases h2
    rcases g4 with ⟨g, _⟩ | ⟨_, _, rfl⟩
    · exact absurd g hg
    · exact ⟨vs, c, q, a, b, h1, g1, g2, g3, rfl, by simp [ckL, ckT, under, cross_elN, cross_crN]⟩

/-- The namespace of a position for the model of the DOM wrapper (`SvelteStyle/FullRuntime.lean`). -/
def cpNs : Ns → SvelteStyle.CpNs
  | .html => .html
  | .svg => .svg
  | .mathml => .mathml

theorem styleGet_custom (m : String) : ∀ (vs : List (String × Option String)), (∀ n, (n, some "") ∉ vs) →
    (vs.map (·.1)).Nodup → ∀ prev, (m ∈ vs.map (·.1) → prev = none) →
    SvelteStyle.cpExpected vs prev m =
      (SvelteStyle.styleGet ((customDecls vs).map fun d => (d.1, d.2.1)) m).or prev
  | [], _, _, prev, _ => by simp [SvelteStyle.cpExpected, customDecls, SvelteStyle.styleGet]
  | (n, v) :: vs, he, hd, prev, hp => by
    simp only [List.map_cons, List.nodup_cons] at hd
    have ih := fun prev h => styleGet_custom m vs (fun n h => he n (List.mem_cons_of_mem _ h)) hd.2 prev h
    simp only [SvelteStyle.cpExpected, List.foldl_cons] at ih ⊢
    by_cases hm : m = n
    · subst hm
      rw [ih _ (fun h => absurd h hd.1)]
      have hp : prev = none := hp (by simp)
      subst hp
      have h0 : SvelteStyle.styleGet ((customDecls vs).map fun d => (d.1, d.2.1)) m = none := by
        have : m ∉ (customDecls vs).map (·.1) := by
          intro h
          obtain ⟨d, h1, h2⟩ := List.mem_map.mp h
          unfold customDecls at h1
          obtain ⟨⟨a, w⟩, h3, h4⟩ := List.mem_filterMap.mp h1
          cases w with
          | none => cases h4
          | some w => cases h4; dsimp only at h2; subst h2; exact hd.1 (List.mem_map_of_mem (f := (·.1)) h3)
        generalize customDecls vs = l at this
        induction l with
        | nil => rfl
        | cons d l ihl =>
          simp only [List.map_cons, List.mem_cons, not_or] at this
          simp only [List.map_cons, SvelteStyle.styleGet, Ne.symm this.1, ite_false]
          exact ihl this.2
      cases v with
      | none => simp [customDecls]
      | some v =>
        have hv : v ≠ "" := by rintro rfl; exact he m List.mem_cons_self
        rw [h0]
        simp [hv, customDecls, SvelteStyle.styleGet]
    · simp only [hm, ite_false]
      rw [ih prev fun h => hp (by simp [h])]
      cases v with
      | none => simp [customDecls]
      | some v => simp [customDecls, SvelteStyle.styleGet, Ne.symm hm]

/-- **The wrapper is that of a DOM component** (renderer.attr.custom-properties-dom-content,
    css.custom-property.wrapper): with the name `g` and without `display: contents` in SVG positions, as
    the DOM has them, the wrapper has the tag of the DOM wrapper `w` (`SvelteStyle.wrapperOf`), and each
    property has the value that the render effect of the DOM wrapper gives it
    (`SvelteStyle.applyCustomProps`). An object whose String is empty is left out (`he`), and the custom
    property names are not `display`, because they start with `--`. -/
theorem wrap_as_dom (hs : x.svgName = "g" ∧ x.svgDisplay = false) {α : Type} (attrs : List (String × α)) {fns : Ns}
    {w : SvelteStyle.Wrapper} (hw : SvelteStyle.wrapperOf (cpNs fns) attrs = some w)
    {vs : List (String × Option String)} (he : ∀ n, (n, some "") ∉ vs) (hn : (vs.map (·.1)).Nodup)
    (hd : "display" ∉ vs.map (·.1)) (m : String) :
    w.tag = wrapName x fns ∧ SvelteStyle.styleGet (SvelteStyle.applyCustomProps w.style vs) m =
      SvelteStyle.styleGet ((wrapDecls x fns vs).map fun d => (d.1, d.2.1)) m := by
  unfold SvelteStyle.wrapperOf at hw
  split at hw
  · rw [SvelteStyle.applyCustomProps_get]
    have key : ∀ (st : List (String × String)), (m ∈ vs.map (·.1) → SvelteStyle.styleGet st m = none) →
        SvelteStyle.cpExpected vs (SvelteStyle.styleGet st m) m =
          (SvelteStyle.styleGet ((customDecls vs).map fun d => (d.1, d.2.1)) m).or (SvelteStyle.styleGet st m) :=
      fun st h => styleGet_custom m vs he hn _ h
    have html : ∀ (h : w.style = [("display", "contents")]) (h' : wrapDecls x fns vs = ("display", "contents", false) :: customDecls vs),
        SvelteStyle.cpExpected vs (SvelteStyle.styleGet w.style m) m =
          SvelteStyle.styleGet ((wrapDecls x fns vs).map fun d => (d.1, d.2.1)) m := by
      intro h h'
      rw [h, h', key]
      · simp only [List.map_cons, SvelteStyle.styleGet]
        by_cases hm : "display" = m
        · subst hm
          have : SvelteStyle.styleGet ((customDecls vs).map fun d => (d.1, d.2.1)) "display" = none := by
            have hc : "display" ∉ (customDecls vs).map (·.1) := by
              intro h
              obtain ⟨d, h1, h2⟩ := List.mem_map.mp h
              unfold customDecls at h1
              obtain ⟨⟨a, w⟩, h3, h4⟩ := List.mem_filterMap.mp h1
              cases w with
              | none => cases h4
              | some w => cases h4; dsimp only at h2; subst h2; exact hd (List.mem_map_of_mem (f := (·.1)) h3)
            generalize customDecls vs = l at hc
            induction l with
            | nil => rfl
            | cons d l ihl =>
              simp only [List.map_cons, List.mem_cons, not_or] at hc
              simp only [List.map_cons, SvelteStyle.styleGet, Ne.symm hc.1, ite_false]
              exact ihl hc.2
          rw [this]; simp
        · simp [hm]
      · intro hmem
        simp only [SvelteStyle.styleGet]
        rw [ite_eq_right]
        rintro rfl; exact hd hmem
    cases fns with
    | svg =>
      cases hw
      refine ⟨hs.1.symm, ?_⟩
      show SvelteStyle.cpExpected vs (SvelteStyle.styleGet ([] : List (String × String)) m) m = _
      rw [key [] (fun _ => rfl)]
      have : wrapDecls x .svg vs = customDecls vs := by unfold wrapDecls; rw [hs.2]; rfl
      rw [this]; simp [SvelteStyle.styleGet]
    | html => cases hw; exact ⟨rfl, html rfl rfl⟩
    | mathml => cases hw; exact ⟨rfl, html rfl rfl⟩
  · cases hw

/-! ## Updates -/

/-- An update of a mounted component `o`: the mounted trees `lay` are those of its template in a scope, and
    `ts` its trees in another scope. -/
structure UpdateX (r : Rd) (o : Own) (root : List Node) (st : Store Nat V) (p len : Nat) (rc : Rec Nat V)
    (pre : List Nat) (lay : List (T V Nat)) (ts : List (T V Unit)) : Prop where
  mounted : Mounted x.base st p rc pre lay len
  old : ∃ n sc, evRootX x n r o root sc = .ok (eraseL lay)
  new : ∃ n sc, evRootX x n r o root sc = .ok ts

theorem level_els {cfg : Cfg V} {lay lay' : List (T V Nat)} {ts ts' : List (T V Unit)} (h : Level cfg lay ts lay' ts') :
    ∀ e ∈ elsL lay', e ∈ elsL lay := by
  induction h with
  | here => exact fun _ h => h
  | under ho _ _ _ ih => exact fun e he => (els_mem ho).2 e (ih e he)

theorem els_unique : ∀ {l : List (El V)}, (l.map (·.x)).Nodup → ∀ {a b : El V}, a ∈ l → b ∈ l → a.x = b.x → a = b
  | [], _, _, _, h, _, _ => by cases h
  | c :: l, hd, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (List.mem_map.mpr ⟨b, h2, hab.symm⟩) hd.1
    · subst h2; exact absurd (List.mem_map.mpr ⟨a, h1, hab⟩) hd.1
    · exact els_unique hd.2 h1 h2 hab

/-- **The calls for a String attribute** (renderer.attr.class, renderer.attr.style,
    renderer.attr.custom-properties): for an element `e` of the new tree whose attribute `k` is the String
    `s`, or absent (`s = none`), and was `s0`: if `s` is a String other than `s0`, `setAttribute` is called
    with it; every `setAttribute` call for `k` has the whole String `s`; and if `s` is absent and `s0` was
    not, `removeAttribute` is called and `setAttribute` is not. -/
theorem string_calls (L : Law x) (hs : SameOK x.base) {st : Store Nat V} {p len : Nat} {rc : Rec Nat V}
    {pre : List Nat} {lay : List (T V Nat)} (h : Mounted x.base st p rc pre lay len) (ts : List (T V Unit))
    (hw : WfL ts) {e : El V} (he : e ∈ elsL (updL x.base p lay ts len).lay) {k : String} {s0 s : Option String}
    (h0 : want x.base (before lay e.x) k = s0.map x.base.C.ofString)
    (h1 : want x.base e.items k = s.map x.base.C.ofString) :
    (∀ t, s = some t → s0 ≠ some t → Call.setAttr e.x k (x.base.C.ofString t) ∈ (updL x.base p lay ts len).calls) ∧
    (∀ v, Call.setAttr e.x k v ∈ (updL x.base p lay ts len).calls → ∃ t, s = some t ∧ v = x.base.C.ofString t) ∧
    (s = none → s0 ≠ none → Call.remAttr e.x k ∈ (updL x.base p lay ts len).calls) := by
  have inj : ∀ a b, x.base.C.ofString a = x.base.C.ofString b → a = b := by
    intro a b hab
    have := congrArg x.base.C.string? hab
    rw [L.str.string, L.str.string] at this
    exact Option.some.inj this
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · rintro t rfl hne
    have hget : oget e.items k = some (x.base.C.ofString t) := by
      unfold want at h1
      cases hg : oget e.items k with
      | none => rw [hg] at h1; cases h1
      | some v =>
        rw [hg] at h1
        simp only [Option.filter, Option.map_some] at h1
        split at h1
        · cases h1; rfl
        · cases h1
    refine changed_set x.base hs h ts he hget (L.str.nullish t) fun hq => hne ?_
    rw [h0] at hq
    cases s0 with
    | none => cases hq
    | some t0 => rw [inj t0 t (Option.some.inj hq)]
  · have hnn := nullish_never_set x.base h ts hv
    cases s with
    | none =>
      exfalso
      cases hq : want x.base (before lay e.x) k with
      | some v0 => exact (nullish_removed x.base h ts hw he hq h1).2 v hv
      | none =>
        obtain ⟨e', h2, h3, h4, h5, _⟩ := (set_iff x.base h ts e.x k v).mp hv
        have hnd := els_nodup _ (updL_pos x.base ts p lay len h.nodup h.below).2.1
        have : e' = e := els_unique hnd h2 he h3
        subst this
        have hk : Keyed e'.items := keyed_new ts hw he
        rw [want, oget_of_mem hk h4] at h1
        simp [Option.filter, h5] at h1
    | some t =>
      obtain ⟨e', h2, h3, h4, h5, _⟩ := (set_iff x.base h ts e.x k v).mp hv
      have hnd := els_nodup _ (updL_pos x.base ts p lay len h.nodup h.below).2.1
      have : e' = e := els_unique hnd h2 he h3
      subst this
      have hk : Keyed e'.items := keyed_new ts hw he
      rw [want, oget_of_mem hk h4] at h1
      simp only [Option.filter, h5, Bool.not_false, ite_true, Option.map_some] at h1
      exact ⟨t, rfl, Option.some.inj h1⟩
  · rintro rfl hne
    cases s0 with
    | none => exact absurd rfl hne
    | some t0 => exact (nullish_removed x.base h ts hw he h0 h1).1
where
  keyed_new (ts : List (T V Unit)) (hw : WfL ts) {p len : Nat} {lay : List (T V Nat)} {e : El V}
      (he : e ∈ elsL (updL x.base p lay ts len).lay) : Keyed e.items := by
    have hw' : WfL (updL x.base p lay ts len).lay := by
      apply wfL_iff
      intro n as hm
      rw [← entL_erase, erase_updL] at hm
      exact nullish_removed.wf_ent ts hw n as hm
    exact nullish_removed.wf_ent _ hw' _ _ (elsL_ent _ e he)

section upd
variable {r : Rd} {o : Own} {root : List Node} {st : Store Nat V} {p len : Nat} {rc : Rec Nat V} {pre : List Nat}
  {lay lay' : List (T V Nat)} {ts ts' : List (T V Unit)}

/-- **An element whose place and name stay the same is the same node** (renderer.attr.class, renderer.attr.style,
    renderer.attr.custom-properties): at any depth, in blocks and on every side of every crossing (`Level`),
    the mounted element is kept, with the new items. -/
theorem element_kept (K : KeyLaw x.base) (h : UpdateX x r o root st p len rc pre lay ts)
    (hl : Level x.base lay ts lay' ts') {k0 k : List (KS V)} {y : Nat} {a : String} {as0 as : List (String × V)}
    {cs0 : List (T V Nat)} {cs : List (T V Unit)} (ho : T.elem k0 y a as0 cs0 ∈ lay')
    (ht : T.elem k () a as cs ∈ ts') (hk : keyEq x.base k0 k = true) :
    ⟨y, k, a, as⟩ ∈ elsL (updL x.base p lay ts len).lay ∧ before lay y = as0 := by
  obtain ⟨n, sc, h0⟩ := h.old
  obtain ⟨n', sc', h1⟩ := h.new
  obtain ⟨a1, a2, _⟩ := evX_nice x h0
  obtain ⟨b1, b2, _⟩ := evX_nice x h1
  refine ⟨?_, before_mem h.mounted.nodup (level_els hl _ (els_mem ho).1)⟩
  obtain ⟨p', l, _, _, h3, _, _, h6, h7⟩ := level_upd x.base K hl p len h.mounted.nodup h.mounted.below
    (pair_erase x.base _ a1) (sepL_erase x.base _ a2) b1 b2
  have hc : compat x.base (.elem k0 y a as0 cs0) (.elem k () a as cs) = true := by simp [compat, T.keyOf, hk]
  obtain ⟨ts₁, ts₂, rfl⟩ := List.append_of_mem ht
  obtain ⟨av', l', _, g2, g3, _, g5⟩ := split_upd x.base p' (.elem k () a as cs) ts₁ ts₂ lay' l
  have hin : T.elem k0 y a as0 cs0 ∈ av' := g3 _ ho fun s hs => by
    cases hq : compat x.base (.elem k0 y a as0 cs0) s with
    | false => rfl
    | true =>
      have := (List.pairwise_append.mp h7).2.2 s hs _ List.mem_cons_self
      unfold Apart at this
      rw [key_trans x.base K _ _ _ (key_symm x.base K _ _ (compat_pl x.base hq)) (compat_pl x.base hc)] at this
      cases this
  have hp : (pick x.base (.elem k () a as cs) av').1 = some (.elem k0 y a as0 cs0) := by
    rcases pick_spec x.base (.elem k () a as cs) av' with ⟨_, _, h⟩ | ⟨u, o, w, h, h', hco, _⟩
    · rw [h _ hin] at hc; cases hc
    · rw [h']
      have hm : o ∈ lay' := g2 o (h ▸ List.mem_append_right _ List.mem_cons_self)
      exact congrArg some (pair_eq x.base K h6 hm ho
        (key_trans x.base K _ _ _ (compat_pl x.base hco) (key_symm x.base K _ _ (compat_pl x.base hc))))
  rw [hp] at g5
  simp only [updT] at g5
  exact h3 _ (els_mem g5).1

/-- **An update of a String attribute at any depth** (renderer.attr.class, renderer.attr.style,
    renderer.attr.custom-properties): when the attribute `k` of the element at a place was `s0` and is now `s`,
    the element is the same node, `setAttribute` is called with `s` if it is another String, and
    `removeAttribute` if there is no String any more. -/
theorem element_update (L : Law x) (hs : SameOK x.base) (K : KeyLaw x.base)
    (h : UpdateX x r o root st p len rc pre lay ts) (hl : Level x.base lay ts lay' ts') {k0 k : List (KS V)} {y : Nat}
    {a : String} {as0 as : List (String × V)} {cs0 : List (T V Nat)} {cs : List (T V Unit)}
    (ho : T.elem k0 y a as0 cs0 ∈ lay') (ht : T.elem k () a as cs ∈ ts') (hk : keyEq x.base k0 k = true)
    {j : String} {s0 s : Option String} (h0 : want x.base as0 j = s0.map x.base.C.ofString)
    (h1 : want x.base as j = s.map x.base.C.ofString) :
    ⟨y, k, a, as⟩ ∈ elsL (updL x.base p lay ts len).lay ∧
    (∀ t, s = some t → s0 ≠ some t → Call.setAttr y j (x.base.C.ofString t) ∈ (updL x.base p lay ts len).calls) ∧
    (∀ v, Call.setAttr y j v ∈ (updL x.base p lay ts len).calls → ∃ t, s = some t ∧ v = x.base.C.ofString t) ∧
    (s = none → s0 ≠ none → Call.remAttr y j ∈ (updL x.base p lay ts len).calls) := by
  obtain ⟨g1, g2⟩ := element_kept x K h hl ho ht hk
  obtain ⟨n, sc, hn⟩ := h.new
  exact ⟨g1, string_calls x L hs h.mounted ts (evX_nice x hn).2.2 g1 (by rw [g2]; exact h0) h1⟩

/-! ### The wrapper in an update -/

/-- A node with the steps `ks` at the start of its key. -/
def preK (ks : List (KS V)) (t : T V Unit) : T V Unit := ks.foldr T.pre t

theorem preK_elem (ks k : List (KS V)) (n : String) (as : List (String × V)) (cs : List (T V Unit)) :
    preK ks (.elem k () n as cs) = .elem (ks ++ k) () n as cs := by
  induction ks with
  | nil => rfl
  | cons s ks ih =>
    unfold preK at ih ⊢
    rw [List.foldr_cons, ih]; rfl

theorem keyEq_append {a b : List (KS V)} (h : keyEq x.base a b = true) (c : KS V) (hc : ksEq x.base c c = true) :
    keyEq x.base (a ++ [c]) (b ++ [c]) = true := by
  induction a generalizing b with
  | nil => cases b with
    | nil => simp [keyEq, hc]
    | cons _ _ => simp [keyEq] at h
  | cons s a ih => cases b with
    | nil => simp [keyEq] at h
    | cons u b =>
      simp only [keyEq, List.cons_append, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2⟩

/-- **The place of the wrapper** (renderer.attr.custom-properties): there is a position `j`, the same for every
    scope, such that in the tree of its fragment the wrapper of a component element with custom property
    attributes has the key `j`. -/
theorem wrap_place {e : Element} (hf : isComp e = true) (hc : customs e.attributes ≠ []) (a b : List Node) :
    ∃ j, ∀ (n : Nat) (f : FCtx) (fns : Ns) (sc : EScope V) (ts : List (T V Unit)),
      evRunsX x n o f fns sc 0 (a ++ .element e :: b) = .ok ts →
      ∃ vs kids, customVals x sc (customs e.attributes) = .ok vs ∧
        T.elem [.pos j] () (elN (wrapName x fns)) [("style", ofOpt x.base (styleText (wrapDecls x fns vs)))] kids ∈ ts := by
  obtain ⟨j, hj⟩ := place_splitX x o a.length a (Nat.le_refl _) (.element e) b rfl
  refine ⟨j, fun n f fns sc ts he => ?_⟩
  obtain ⟨n', A, c, B, h1, rfl⟩ := hj n f fns sc 0 ts he
  rw [Nat.zero_add]
  cases n' with
  | zero => cases h1
  | succ n' =>
    replace h1 : (do
        let ps ← planX x f fns sc (.element e)
        let ts ← evParts (fun q => do
          let ts ← evFragX x n' (ownOf x o (.element e) q) q
          crossed x o.rd (ownOf x o (.element e) q).rd ts) ps
        wrapN x fns sc (.element e) (ts ++ [marker x.base])) = Except.ok c := by
      rcases isComp_iff.mp hf with hf | hf <;> simp only [evNodeX, hf] at h1 <;> exact h1
    obtain ⟨ps, _, h1⟩ := E.bind_ok h1
    obtain ⟨ts', _, h1⟩ := E.bind_ok h1
    rcases wrap_inv x h1 with ⟨g, _⟩ | ⟨e', vs, g0, _, _, g4, rfl⟩
    · exact absurd (g e rfl hf) hc
    · cases g0
      exact ⟨vs, _, g4, List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem (f := T.pre (.pos j)) List.mem_cons_self))⟩

/-- **The wrapper in an update** (renderer.attr.custom-properties): a fragment that contains a component element
    with custom property attributes, anywhere in the mounted component, in an update from the scope `s0` to
    `s1`. The nodes of the fragment are among the children lists `lay'` and `ts'` at the same place, under
    the keys `P0` and `P1` of the blocks around it. With the declarations `d0` before and `d1` now, the wrapper
    is the same element, and `setAttribute` is called with the new `style` String if it is another one, and
    never with another String. -/
theorem wrap_update (L : Law x) (hs : SameOK x.base) (K : KeyLaw x.base)
    (h : UpdateX x r o root st p len rc pre lay ts) (hl : Level x.base lay ts lay' ts') {o' : Own} {n0 n1 : Nat}
    {f : FCtx} {par : PKind} {k0 k1 : KS V} {body : List Node} {s0 s1 : EScope V} {c0 c1 : List (T V Unit)}
    (h0 : evFragX x n0 o' ⟨k0, f, par, s0, body⟩ = .ok c0) (h1 : evFragX x n1 o' ⟨k1, f, par, s1, body⟩ = .ok c1)
    {P0 P1 : List (KS V)} (hP : keyEq x.base P0 P1 = true) (hc0 : ∀ t ∈ c0, preK P0 t ∈ eraseL lay')
    (hc1 : ∀ t ∈ c1, preK P1 t ∈ ts') {e : Element} (he : .element e ∈ body) (hf : isComp e = true)
    (hc : customs e.attributes ≠ []) :
    ∃ sc0 sc1 vs0 vs1 y k, customVals x sc0 (customs e.attributes) = .ok vs0 ∧
      customVals x sc1 (customs e.attributes) = .ok vs1 ∧
      (∃ k' cs, T.elem k' y (elN (wrapName x (fragNs f.cls f.inh par body)))
        [("style", ofOpt x.base (styleText (wrapDecls x (fragNs f.cls f.inh par body) vs0)))] cs ∈ lay') ∧
      ⟨y, k, elN (wrapName x (fragNs f.cls f.inh par body)),
        [("style", ofOpt x.base (styleText (wrapDecls x (fragNs f.cls f.inh par body) vs1)))]⟩ ∈
          elsL (updL x.base p lay ts len).lay ∧
      (∀ t, styleText (wrapDecls x (fragNs f.cls f.inh par body) vs1) = some t →
        styleText (wrapDecls x (fragNs f.cls f.inh par body) vs0) ≠ some t →
        Call.setAttr y "style" (x.base.C.ofString t) ∈ (updL x.base p lay ts len).calls) ∧
      (∀ v, Call.setAttr y "style" v ∈ (updL x.base p lay ts len).calls →
        ∃ t, styleText (wrapDecls x (fragNs f.cls f.inh par body) vs1) = some t ∧ v = x.base.C.ofString t) ∧
      (styleText (wrapDecls x (fragNs f.cls f.inh par body) vs1) = none →
        styleText (wrapDecls x (fragNs f.cls f.inh par body) vs0) ≠ none →
        Call.remAttr y "style" ∈ (updL x.base p lay ts len).calls) := by
  have hg := comp_sg x hf
  obtain ⟨a, b, hab⟩ := List.append_of_mem (clean_keeps x.base (f := f) (fns := fragNs f.cls f.inh par body) he hg)
  obtain ⟨j, hj⟩ := wrap_place (o := o') x hf hc a b
  cases n0 with
  | zero => cases h0
  | succ n0 =>
    cases n1 with
    | zero => cases h1
    | succ n1 =>
      simp only [evFragX, hab] at h0 h1
      obtain ⟨sc0, _, h0⟩ := E.bind_ok h0
      obtain ⟨sc1, _, h1⟩ := E.bind_ok h1
      obtain ⟨vs0, cs0, i0, j0⟩ := hj _ _ _ _ _ h0
      obtain ⟨vs1, cs1, i1, j1⟩ := hj _ _ _ _ _ h1
      have m0 := hc0 _ j0
      have m1 := hc1 _ j1
      rw [preK_elem] at m0 m1
      obtain ⟨y, cs0', hy⟩ := dyn_fragment.unerase _ m0
      have hw : ∀ s : Option String, want x.base [("style", ofOpt x.base s)] "style" = s.map x.base.C.ofString :=
        fun s => want_opt x L (by simp [oget])
      obtain ⟨g1, g2⟩ := element_update x L hs K h hl hy m1
        (keyEq_append x hP _ (by simp [ksEq])) (hw _) (hw _)
      exact ⟨sc0, sc1, vs0, vs1, y, _, i0, i1, ⟨_, _, hy⟩, g1, g2⟩

end upd

end SvelteElements.Pkg22CustomRenderers04
