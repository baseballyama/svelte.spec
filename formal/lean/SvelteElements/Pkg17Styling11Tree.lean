/-
  Annex D.8 (SvelteStyle), package "17-styling-11": the wrapper in the tree of a fragment.

  * `dom_ev`: the DOM view of the tree is the tree that package 22-custom-renderers-04 evaluates;
  * `comp_part`: the props of a component have no custom property attribute (css.custom-property.not-prop);
  * `comp_node`, `wrapper_node`, `wrapper_fragment`, `no_wrapper` (css.custom-property.wrapper);
  * `inside_mathml`, `root_svg`, `wrapper_name`: the namespace of a position
    (css.custom-property.svg, css.custom-property.mathml).
-/
import SvelteElements.Pkg17Styling11

namespace SvelteElements.Pkg17Styling11

open SvelteCore SvelteRender SvelteRender.BindEventsExt
open SvelteRender.Unify hiding compProps
open SvelteElements (Rd)
open SvelteElements.Pkg22CustomRenderers03 SvelteElements.Pkg22CustomRenderers04

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (x : CfgX V)

/-- The program is rendered by the DOM (sec-component-custom-properties-client): no component has a custom
    renderer, and the wrapper in an SVG position is a `g` element without `display`. -/
structure DomProg : Prop where
  comp : ∀ m, (x.comp m).rd = .dom
  snip : ∀ i, (x.snip i).rd = .dom
  svg : x.svgName = "g" ∧ x.svgDisplay = false

/-! ## The DOM view is the tree of package 22-custom-renderers-04 -/

theorem domL_append (a b : List (NT V)) : domL x (a ++ b) = domL x a ++ domL x b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [domL, ih]

theorem domT_pre (s : KS V) (t : NT V) : domT x (t.pre s) = (domT x t).pre s := by
  cases t <;> simp [NT.pre, domT, T.pre]

theorem domL_pre (s : KS V) (a : List (NT V)) : domL x (a.map (NT.pre s)) = (domL x a).map (T.pre s) := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [domL, ih, domT_pre]

theorem domL_mem {t : NT V} {ts : List (NT V)} (h : t ∈ ts) : domT x t ∈ domL x ts := by
  induction ts with
  | nil => cases h
  | cons u ts ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem map_bind {α β γ : Type} (a : R V α) (f : α → R V β) (g : β → γ) :
    (a >>= f).map g = a >>= fun v => (f v).map g := by cases a <;> rfl

theorem bind_same {α β : Type} {a : R V α} {f g : α → R V β} (h : ∀ v, f v = g v) : a >>= f = a >>= g := by
  rw [funext h]

theorem bind_map {α β γ : Type} (a : R V α) (g : α → β) (f : β → R V γ) : (a.map g) >>= f = a >>= fun v => f (g v) := by
  cases a <;> rfl

theorem map_pure' {α β : Type} (a : α) (g : α → β) : ((pure a : R V α)).map g = pure (g a) := rfl

theorem own_dom (P : DomProg x) {o : Own} (ho : o.rd = .dom) (nd : Node) (q : Part V) :
    (ownOf x o nd q).rd = .dom := by
  unfold ownOf
  split
  · split
    · split
      · rename_i v _
        cases x.nameOf v with
        | none => exact ho
        | some m => exact P.comp m
      · exact P.comp _
    · exact ho
  · split
    · exact P.snip _
    · exact ho
  · exact ho

theorem parts_dom {ev : Part V → R V (List (NT V))} {ev' : Part V → R V (List (T V Unit))}
    (h : ∀ q, (ev q).map (domL x) = ev' q) : ∀ qs, (evPartsN ev qs).map (domL x) = evParts ev' qs
  | [] => rfl
  | q :: qs => by
    simp only [evPartsN, evParts, map_bind, map_pure', ← h q, ← parts_dom h qs, bind_map, domL_append, domL_pre]

theorem wrap_domL (fns : Ns) (sc : EScope V) (nd : Node) (kids : List (NT V)) :
    (wrapT x fns sc nd kids).map (domL x) = wrapN x fns sc nd (domL x kids) := by
  cases nd with
  | element e =>
    simp only [wrapT, wrapN, wrapX]
    split
    · cases customs e.attributes with
      | nil => rfl
      | cons c cs => simp only [map_bind, map_pure', domL, domT]
    · rfl
  | _ => rfl

theorem dom_all (P : DomProg x) : ∀ n : Nat,
    (∀ (o : Own) (q : Part V), o.rd = .dom → (evFragN x n o q).map (domL x) = evFragX x n o q) ∧
    (∀ (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) (i : Nat) (ns : List Node), o.rd = .dom →
      (evRunsN x n o f fns sc i ns).map (domL x) = evRunsX x n o f fns sc i ns) ∧
    (∀ (o : Own) (f : FCtx) (fns : Ns) (sc : EScope V) (nd : Node), o.rd = .dom →
      (evNodeN x n o f fns sc nd).map (domL x) = evNodeX x n o f fns sc nd) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨fun o q ho => ?_, fun o f fns sc i ns ho => ?_, fun o f fns sc nd ho => ?_⟩
    · simp only [evFragN, evFragX, map_bind]
      exact bind_same fun sc => ih2 _ _ _ _ _ _ ho
    · cases ns with
      | nil => rfl
      | cons nd rest =>
        simp only [evRunsN, evRunsX]
        split
        · simp only [map_bind, map_pure', domL, domT, ← ih2 o f fns sc _ _ ho, bind_map]
        · simp only [map_bind, map_pure', ← ih2 o f fns sc _ _ ho, ← ih3 o f fns sc _ ho, bind_map, domL_append, domL_pre]
    · have hblk : (planX x f fns sc nd >>= fun ps =>
          evPartsN (fun q => evFragN x n (ownOf x o nd q) q) ps >>= fun ts =>
            wrapT x fns sc nd (ts ++ [markerN x])).map (domL x) =
          (planX x f fns sc nd >>= fun ps =>
            evParts (fun q => evFragX x n (ownOf x o nd q) q >>= fun ts => crossed x o.rd (ownOf x o nd q).rd ts) ps >>= fun ts =>
              wrapN x fns sc nd (ts ++ [marker x.base])) := by
        rw [map_bind]
        refine bind_same fun ps => ?_
        rw [map_bind, ← parts_dom x (ev := fun q => evFragN x n (ownOf x o nd q) q), bind_map]
        · refine bind_same fun ts => ?_
          rw [wrap_domL, domL_append]; rfl
        · intro q
          rw [ih1 _ _ (own_dom x P ho nd q), own_dom x P ho nd q, ho]
          have : ∀ ts : List (T V Unit), crossed x .dom .dom ts = pure ts := fun _ => rfl
          simp only [this]
          cases evFragX x n (ownOf x o nd q) q <;> rfl
      cases nd with
      | comment c => rfl
      | element e =>
        have reg : (itemsX x false (o.scope e) sc e.attributes >>= fun items =>
              evFragN x n o ⟨.br 0, f.inside e.name (elemNs e.name fns f.encl) (ofM (Markup.childNs e.name
                (clsU f.cls e.name e.children))), .regular e.name (clsU f.cls e.name e.children), sc, e.children⟩ >>= fun kids =>
              (pure [NT.elem [] (elemNs e.name fns f.encl) e.name items kids] : R V (List (NT V)))).map (domL x) =
            (itemsX x false (o.scope e) sc e.attributes >>= fun items =>
              evFragX x n o ⟨.br 0, f.inside e.name (elemNs e.name fns f.encl) (ofM (Markup.childNs e.name
                (clsU f.cls e.name e.children))), .regular e.name (clsU f.cls e.name e.children), sc, e.children⟩ >>= fun kids =>
              pure [T.elem [] () (elN e.name) items kids]) := by
          simp only [map_bind, map_pure', domL, domT, ← ih1 o _ ho, bind_map]
        cases hf : e.form with
        | special k =>
          cases k with
          | element =>
            simp only [evNodeN, evNodeX, hf]
            rw [map_bind]
            refine bind_same fun v => ?_
            cases x.base.C.truthy v with
            | false => rfl
            | true =>
              simp only [ite_true]
              cases x.base.C.string? v with
              | none => rfl
              | some t => simp only [map_bind, map_pure', domL, domT, ← ih1 o _ ho, bind_map]; rfl
          | _ => simp only [evNodeN, evNodeX, hf]; exact hblk
        | regular => simp only [evNodeN, evNodeX, hf]; exact reg
        | _ => simp only [evNodeN, evNodeX, hf]; exact hblk
      | _ => exact hblk

/-- **The DOM view of the tree of a fragment is the tree that the custom renderer model evaluates for the DOM**
    (sec-component-custom-properties-client): the theorems of package 22-custom-renderers-04 on updates are
    about the trees of this package. -/
theorem dom_ev (P : DomProg x) {n : Nat} {o : Own} (ho : o.rd = .dom) {q : Part V} {ts : List (NT V)}
    (h : evFragN x n o q = .ok ts) : evFragX x n o q = .ok (domL x ts) := by
  rw [← (dom_all x P n).1 o q ho, h]; rfl

/-- The same for a mounted component (sec-component-custom-properties-client). -/
theorem dom_root (P : DomProg x) {n : Nat} {o : Own} (ho : o.rd = .dom) {root : List Node} {sc : EScope V}
    {ts : List (NT V)} (h : evFragN x n o (rootP o root sc) = .ok ts) : evRootX x n .dom o root sc = .ok (domL x ts) := by
  show (evFragX x n o (rootP o root sc) >>= fun ts => crossed x .dom o.rd ts) = _
  rw [dom_ev x P ho h, ho]; rfl

/-! ## The props -/

/-- The attributes of an element that are props (component.props.attribute-value): those that are no custom
    property attribute and not the `this` of `svelte:component`. -/
def isProp (e : Element) (it : AttrItem) : Bool := !isCustom it && (e.form == .component || notThis it)

theorem compProps_names (cfg : Cfg V) {sc : EScope V} : ∀ {its : List AttrItem} {vs : List (String × V)},
    compProps cfg sc its = .ok vs → ∀ p ∈ vs, ∃ a, AttrItem.attribute a ∈ its ∧ a.name = p.1
  | [], vs, h, p, hp => by cases h; cases hp
  | .attribute a :: its, vs, h, p, hp => by
    obtain ⟨v, r, h2, rfl⟩ : ∃ v r, compProps cfg sc its = .ok r ∧ vs = (a.name, v) :: r := by
      simp only [compProps] at h
      split at h
      all_goals
        obtain ⟨v, _, h⟩ := E.bind_ok h
        obtain ⟨r, h2, h⟩ := E.bind_ok h
        cases E.pure_ok h
        exact ⟨v, r, h2, rfl⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨b, h3, h4⟩ := compProps_names cfg h2 p hp
      exact ⟨b, List.mem_cons_of_mem _ h3, h4⟩
  | .spread _ _ :: _, _, h, _, _ => by cases h
  | .directive _ :: _, _, h, _, _ => by cases h
  | .attach _ _ :: _, _, h, _, _ => by cases h

theorem compScope_lookup (cfg : Cfg V) (vs : List (String × V)) (sn : EScope V) (n : String) :
    ∀ {ps : List (String × Option Js)} {s : EScope V}, compScope cfg vs sn ps = .ok s → ∀ d, ps.lookup n = some d →
      ∃ b, propBind cfg vs sn n d = .ok b ∧ s.lookup n = some b
  | [], _, _, _, h => by cases h
  | (m, d') :: ps, s, h, d, hl => by
    simp only [compScope] at h
    obtain ⟨b, h1, h⟩ := E.bind_ok h
    obtain ⟨r, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [List.lookup] at hl ⊢
    by_cases hn : (n == m) = true
    · rw [hn] at hl ⊢
      cases hl
      have := eq_of_beq hn; subst this
      exact ⟨b, h1, rfl⟩
    · simp only [Bool.not_eq_true] at hn
      rw [hn] at hl ⊢
      exact compScope_lookup cfg vs sn n h2 d hl

theorem lookup_none {α : Type} {n : String} : ∀ {l : List (String × α)}, (∀ p ∈ l, p.1 ≠ n) → l.lookup n = none
  | [], _ => rfl
  | (m, a) :: l, h => by
    have : (n == m) = false := by simpa using Ne.symm (h _ List.mem_cons_self)
    simp only [List.lookup, this]
    exact lookup_none fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- **A custom property attribute is not a prop** (css.custom-property.not-prop): an element that renders the
    component `m` renders the root fragment `q` of `m`, in the namespace of `m`. The props `vs` that it passes are
    the values of the attributes that are no custom property attribute, and none has a name that starts with
    `--`. A prop with such a name that `m` declares has the value that it has without any attribute
    (`propBind … []`): its default value. -/
theorem comp_part {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} (hf : isComp e = true)
    {ps : List (Part V)} (h : planX x f fns sc (.element e) = .ok ps) :
    (shown x sc e = .ok none ∧ ps = []) ∨ ∃ k m c q vs, shown x sc e = .ok (some (k, m)) ∧
      x.base.comps.lookup m = some c ∧ ps = [q] ∧ q.key = k ∧ q.body = c.body ∧ q.f = rootCtx (x.comp m).ns ∧
      q.par = .rootLike ∧ compProps x.base sc (e.attributes.filter (isProp e)) = .ok vs ∧
      (∀ p ∈ vs, p.1.startsWith "--" = false) ∧
      compScope x.base vs (compSnips f fns sc e) c.props = .ok q.sc ∧
      ∀ n d, n.startsWith "--" = true → c.props.lookup n = some d →
        ∃ b, propBind x.base [] (compSnips f fns sc e) n d = .ok b ∧ q.sc.lookup n = some b := by
  simp only [planX, hf, ite_true] at h
  obtain ⟨s, h1, h⟩ := E.bind_ok h
  cases s with
  | none => cases E.pure_ok h; exact .inl ⟨h1, rfl⟩
  | some s =>
    obtain ⟨k, m⟩ := s
    obtain ⟨qs, h2, h⟩ := E.bind_ok h
    cases E.pure_ok h
    simp only [plan, (isComp_asComp m e).1, (isComp_asComp m e).2] at h2
    split at h2
    · cases h2
    · rename_i c hc
      obtain ⟨vs, h3, h2⟩ := E.bind_ok h2
      obtain ⟨s, h4, h2⟩ := E.bind_ok h2
      cases E.pure_ok h2
      have hn : ∀ p ∈ vs, p.1.startsWith "--" = false := by
        intro p hp
        obtain ⟨a, h5, h6⟩ := compProps_names x.base h3 p hp
        have := (List.mem_filter.mp h5).2
        simp only [isCustom, Bool.and_eq_true, Bool.not_eq_true'] at this
        rw [← h6]; exact this.1
      refine .inr ⟨k, m, c, _, vs, h1, hc, rfl, rfl, rfl, rfl, rfl, h3, hn, h4, fun n d hs hl => ?_⟩
      obtain ⟨b, h5, h6⟩ := compScope_lookup x.base vs _ n h4 d hl
      refine ⟨b, ?_, h6⟩
      have : vs.lookup n = none := lookup_none fun p hp he => by
        have := hn p hp; rw [he, hs] at this; cases this
      unfold propBind at h5 ⊢
      rw [this] at h5
      exact h5

/-! ## The wrapper -/

/-- **What an element that renders a component renders now** (sec-component-instance-creation): nothing when it is
    a dynamic component without a component; otherwise `a`, the tree of the root fragment of the component `m`
    that it renders (`shown`), under the key of the instance, in the scope that `m` gets from the values `vs` of the
    attributes that are props and from the snippets in the content of the element. `f` and `fns` are the context and
    the namespace of the fragment that contains the element. -/
def Content (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) (kids : List (NT V)) : Prop :=
  (shown x sc e = .ok none ∧ kids = []) ∨ ∃ k m c q n a vs, shown x sc e = .ok (some (k, m)) ∧
    x.base.comps.lookup m = some c ∧ q.body = c.body ∧ q.f = rootCtx (x.comp m).ns ∧ q.par = .rootLike ∧
    compProps x.base sc (e.attributes.filter (isProp e)) = .ok vs ∧
    compScope x.base vs (compSnips f fns sc e) c.props = .ok q.sc ∧
    evFragN x n (x.comp m) q = .ok a ∧ kids = a.map (NT.pre k)

/-- The tree of an element that renders a component (css.custom-property.wrapper): the wrapper of `wrapT` around
    its content. -/
theorem comp_node {n : Nat} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} (hf : isComp e = true)
    {ts : List (NT V)} (h : evNodeN x n o f fns sc (.element e) = .ok ts) :
    ∃ kids, Content x f fns sc e kids ∧ wrapT x fns sc (.element e) (kids ++ [markerN x]) = .ok ts := by
  cases n with
  | zero => cases h
  | succ n =>
    replace h : (planX x f fns sc (.element e) >>= fun ps =>
        evPartsN (fun q => evFragN x n (ownOf x o (.element e) q) q) ps >>= fun ts =>
          wrapT x fns sc (.element e) (ts ++ [markerN x])) = Except.ok ts := by
      rcases isComp_iff.mp hf with hf | hf <;> simp only [evNodeN, hf] at h <;> exact h
    obtain ⟨ps, h1, h⟩ := E.bind_ok h
    obtain ⟨kids, h2, h⟩ := E.bind_ok h
    refine ⟨kids, ?_, h⟩
    rcases comp_part x hf h1 with ⟨h3, rfl⟩ | ⟨k, m, c, q, _, h3, h4, rfl, h5, h6, h7, h8, h9, _, h10, _⟩
    · cases h2; exact .inl ⟨h3, rfl⟩
    · obtain ⟨a, g1, h2⟩ := E.bind_ok h2
      obtain ⟨b, g2, h2⟩ := E.bind_ok h2
      cases E.pure_ok g2
      cases E.pure_ok h2
      dsimp only at g1
      rw [ownOf_shown x hf h3 h5] at g1
      exact .inr ⟨k, m, c, q, n, a, _, h3, h4, h6, h7, h8, h9, h10, g1, by simp [h5]⟩

/-- **The wrapper** (css.custom-property.wrapper, css.custom-property.svg, css.custom-property.mathml): an element
    that renders a component (a component element, static or dynamic, or `svelte:component`; `svelte:self` is one
    by `selfL`) and has a custom property attribute gives exactly one node: the wrapper in the namespace `fns` of
    its fragment, with the values `vs` of these attributes, around the content of the component. -/
theorem wrapper_node {n : Nat} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} (hf : isComp e = true)
    (hc : customs e.attributes ≠ []) {ts : List (NT V)} (h : evNodeN x n o f fns sc (.element e) = .ok ts) :
    ∃ vs kids, customVals x sc (customs e.attributes) = .ok vs ∧ Content x f fns sc e kids ∧
      ts = [.wrapper [] fns vs (kids ++ [markerN x])] := by
  obtain ⟨kids, h1, h2⟩ := comp_node x hf h
  simp only [wrapT, hf, ite_true] at h2
  split at h2
  · rename_i h3; exact absurd h3 hc
  · rename_i c cs h3
    obtain ⟨vs, h4, h2⟩ := E.bind_ok h2
    cases E.pure_ok h2
    exact ⟨vs, kids, by rw [h3]; exact h4, h1, rfl⟩

/-- **A component without a custom property attribute has no wrapper** (css.custom-property.wrapper): the element
    gives the content of the component itself. -/
theorem no_wrapper {n : Nat} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} (hf : isComp e = true)
    (hc : ∀ a, AttrItem.attribute a ∈ e.attributes → a.name.startsWith "--" = false) {ts : List (NT V)}
    (h : evNodeN x n o f fns sc (.element e) = .ok ts) :
    ∃ kids, Content x f fns sc e kids ∧ ts = kids ++ [markerN x] := by
  obtain ⟨kids, h1, h2⟩ := comp_node x hf h
  have h3 : customs e.attributes = [] := by
    cases hq : customs e.attributes with
    | nil => rfl
    | cons p l =>
      obtain ⟨t, g1, g2, g3, _⟩ := (mem_customs (n := p.1) (a := p.2) (its := e.attributes)).mp (by rw [hq]; exact List.mem_cons_self)
      have := hc t g1
      rw [g2, g3] at this; cases this
  simp only [wrapT, hf, ite_true, h3] at h2
  cases E.pure_ok h2
  exact ⟨kids, h1, rfl⟩

/-- The tree of a list of nodes splits at any node that is not a text, and the place `j` of this node does not
    depend on the scope (sec-instantiatefragment). -/
theorem runs_split (o : Own) {nd : Node} (hr : isRun nd = false) (b : List Node) :
    ∀ (m : Nat) (a : List Node), a.length ≤ m → ∃ j, ∀ {n : Nat} {f : FCtx} {fns : Ns} {sc : EScope V} {i : Nat}
      {ts : List (NT V)}, evRunsN x n o f fns sc i (a ++ nd :: b) = .ok ts →
      ∃ n' A c B, evNodeN x n' o f fns sc nd = .ok c ∧ ts = A ++ (c.map (NT.pre (.pos (i + j))) ++ B) := by
  have hdrop : ∀ a : List Node, (a ++ nd :: b).dropWhile isRun = a.dropWhile isRun ++ nd :: b := by
    intro a
    induction a with
    | nil => simp [hr]
    | cons u a iha => by_cases hu : isRun u = true <;> simp [hu, iha]
  have base : ∃ j, ∀ {n : Nat} {f : FCtx} {fns : Ns} {sc : EScope V} {i : Nat} {ts : List (NT V)},
      evRunsN x n o f fns sc i (nd :: b) = .ok ts →
      ∃ n' A c B, evNodeN x n' o f fns sc nd = .ok c ∧ ts = A ++ (c.map (NT.pre (.pos (i + j))) ++ B) := by
    refine ⟨0, fun {n f fns sc i ts} h => ?_⟩
    cases n with
    | zero => cases h
    | succ n =>
      simp only [evRunsN, hr, Bool.false_eq_true, ite_false] at h
      obtain ⟨c, h1, h⟩ := E.bind_ok h
      obtain ⟨tl, _, h⟩ := E.bind_ok h
      cases E.pure_ok h
      exact ⟨n, [], c, tl, h1, rfl⟩
  intro m
  induction m with
  | zero =>
    intro a ha
    obtain rfl : a = [] := List.length_eq_zero_iff.mp (by omega)
    exact base
  | succ m ih =>
    intro a ha
    cases a with
    | nil => exact base
    | cons u a =>
      have hl : a.length ≤ m := by simp at ha; omega
      by_cases hu : isRun u = true
      · obtain ⟨j, hj⟩ := ih _ (Nat.le_trans (List.dropWhile_sublist (l := a) isRun).length_le hl)
        refine ⟨j + 1, fun {n f fns sc i ts} h => ?_⟩
        cases n with
        | zero => cases h
        | succ n =>
          simp only [List.cons_append, evRunsN, hu, ite_true] at h
          obtain ⟨s, _, h⟩ := E.bind_ok h
          obtain ⟨tl, h2, h⟩ := E.bind_ok h
          cases E.pure_ok h
          rw [List.dropWhile_cons_of_pos hu, hdrop] at h2
          obtain ⟨n', A, c, B, h3, rfl⟩ := hj h2
          exact ⟨n', _ :: A, c, B, h3, by rw [show i + (j + 1) = i + 1 + j by omega]; rfl⟩
      · obtain ⟨j, hj⟩ := ih _ hl
        refine ⟨j + 1, fun {n f fns sc i ts} h => ?_⟩
        cases n with
        | zero => cases h
        | succ n =>
          simp only [List.cons_append, evRunsN, hu, Bool.false_eq_true, ite_false] at h
          obtain ⟨d, _, h⟩ := E.bind_ok h
          obtain ⟨tl, h2, h⟩ := E.bind_ok h
          cases E.pure_ok h
          obtain ⟨n', A, c, B, h3, rfl⟩ := hj h2
          exact ⟨n', _ ++ A, c, B, h3, by rw [List.append_assoc, show i + (j + 1) = i + 1 + j by omega]⟩

/-- The namespace of the content of a part (sec-fragment-namespace). -/
def partNs (q : Part V) : Ns := fragNs q.f.cls q.f.inh q.par q.body

/-- **The place of a wrapper** (css.custom-property.wrapper, css.custom-property.dynamic-component): for an element of
    a fragment that renders a component and has a custom property attribute there is a place `j`, the same in every
    scope `s`, at which the tree of the fragment has one wrapper, in the namespace of the fragment, with the values
    of the attributes in the scope of the fragment and with the content that the component has in it. -/
theorem wrapper_place (o : Own) {f : FCtx} {par : PKind} {body : List Node} {e : Element} (he : .element e ∈ body)
    (hf : isComp e = true) (hc : customs e.attributes ≠ []) :
    ∃ j, ∀ {n : Nat} {k : KS V} {s : EScope V} {ts : List (NT V)}, evFragN x n o ⟨k, f, par, s, body⟩ = .ok ts →
      ∃ sc vs kids A B, fragSc x.base (f.resetC (fragNs f.cls f.inh par body)) s body = .ok sc ∧
        customVals x sc (customs e.attributes) = .ok vs ∧
        Content x (f.below (fragNs f.cls f.inh par body)) (fragNs f.cls f.inh par body) sc e kids ∧
        ts = A ++ .wrapper [.pos j] (fragNs f.cls f.inh par body) vs (kids ++ [markerN x]) :: B := by
  obtain ⟨a, b, hab⟩ := List.append_of_mem (clean_keeps x.base (f := f)
    (fns := fragNs f.cls f.inh par body) he (comp_sg x hf))
  obtain ⟨j, hj⟩ := runs_split x o (nd := .element e) rfl b a.length a (Nat.le_refl _)
  refine ⟨j, fun {n k s ts} h => ?_⟩
  cases n with
  | zero => cases h
  | succ n =>
    simp only [evFragN] at h
    obtain ⟨sc, h1, h⟩ := E.bind_ok h
    rw [hab] at h
    obtain ⟨n', A, c, B, h2, rfl⟩ := hj h
    obtain ⟨vs, kids, h3, h4, rfl⟩ := wrapper_node x hf hc h2
    exact ⟨sc, vs, kids, A, B, h1, h3, h4, by rw [Nat.zero_add]; rfl⟩

/-- **The wrapper of every component of a fragment** (css.custom-property.wrapper, css.custom-property.svg,
    css.custom-property.mathml): in the tree of any fragment (the template of a component, the content of an
    element, block, snippet or component), an element that renders a component and has a custom property
    attribute gives one wrapper, in the namespace of this fragment, with the values of the attributes in the
    scope of the fragment and with the content of the component inside. -/
theorem wrapper_fragment {n : Nat} {o : Own} {q : Part V} {ts : List (NT V)} (h : evFragN x n o q = .ok ts)
    {e : Element} (he : .element e ∈ q.body) (hf : isComp e = true) (hc : customs e.attributes ≠ []) :
    ∃ sc vs kids j A B, fragSc x.base (q.f.resetC (partNs q)) q.sc q.body = .ok sc ∧
      customVals x sc (customs e.attributes) = .ok vs ∧ Content x (q.f.below (partNs q)) (partNs q) sc e kids ∧
      ts = A ++ .wrapper [.pos j] (partNs q) vs (kids ++ [markerN x]) :: B := by
  obtain ⟨j, hj⟩ := wrapper_place x o (f := q.f) (par := q.par) he hf hc
  obtain ⟨sc, vs, kids, A, B, h1⟩ := hj h
  exact ⟨sc, vs, kids, j, A, B, h1⟩

/-- **The content of a regular element** (sec-component-custom-properties-client): the children of the element in the tree
    are the tree of its content, a fragment whose namespace is that of `partNs`, so that `wrapper_fragment`,
    `wrapper_mounted` and `wrapper_update` apply to the components in it. -/
theorem elem_inside {n : Nat} {o : Own} {f : FCtx} {fns : Ns} {sc : EScope V} {e : Element} (hf : e.form = .regular)
    {ts : List (NT V)} (h : evNodeN x (n + 1) o f fns sc (.element e) = .ok ts) :
    ∃ items kids, evFragN x n o ⟨.br 0, f.inside e.name (elemNs e.name fns f.encl)
        (ofM (Markup.childNs e.name (clsU f.cls e.name e.children))), .regular e.name (clsU f.cls e.name e.children),
        sc, e.children⟩ = .ok kids ∧ ts = [.elem [] (elemNs e.name fns f.encl) e.name items kids] := by
  simp only [evNodeN, hf] at h
  obtain ⟨items, _, h⟩ := E.bind_ok h
  obtain ⟨kids, h1, h⟩ := E.bind_ok h
  cases E.pure_ok h
  exact ⟨items, kids, h1, rfl⟩

/-! ## The namespace of a position -/

/-- **MathML content** (css.custom-property.mathml, sec-childnamespace): the content of a regular element is in the
    MathML namespace exactly when the element is a MathML element and no SVG element. -/
theorem inside_mathml (f f' : FCtx) (name : String) (cs body : List Node) :
    fragNs f'.cls f'.inh (.regular name (clsU f.cls name cs)) body = .mathml ↔
      name ∈ Markup.mathNames ∧ isSvgEl f.cls name cs = false := by
  by_cases hn : name = "foreignObject"
  · subst hn
    have h1 : "foreignObject" ∉ Markup.mathNames := by decide +kernel
    simp [fragNs, Markup.childNs, ofM, h1]
  · by_cases hs : isSvgEl f.cls name cs = true
    · simp [fragNs, Markup.childNs, clsU, hn, hs, ofM]
    · by_cases hm : name ∈ Markup.mathNames
      · simp [fragNs, Markup.childNs, clsU, hn, hs, hm, ofM]
      · simp [fragNs, Markup.childNs, clsU, hn, hs, hm, ofM]

theorem walk_svg : ∀ (ls : List Markup.Leaf) (s : Markup.WSt), (∀ l ∈ ls, l = .elem .svg ∨ l = .other) →
    (s = .keep ∨ s = .ns .svg) →
    ls.foldl Markup.walkLeaf s = if Markup.Leaf.elem .svg ∈ ls ∨ s = .ns .svg then .ns .svg else .keep
  | [], s, _, hs => by rcases hs with rfl | rfl <;> simp
  | l :: ls, s, h, hs => by
    have ht := fun l hl => h l (List.mem_cons_of_mem _ hl)
    rw [List.foldl_cons]
    rcases h l List.mem_cons_self with rfl | rfl <;> rcases hs with rfl | rfl
    · rw [show Markup.walkLeaf .keep (.elem .svg) = .ns .svg from rfl, walk_svg ls _ ht (.inr rfl)]; simp
    · rw [show Markup.walkLeaf (.ns .svg) (.elem .svg) = .ns .svg from rfl, walk_svg ls _ ht (.inr rfl)]; simp
    · rw [show Markup.walkLeaf .keep .other = .keep from rfl, walk_svg ls _ ht (.inl rfl)]; simp
    · rw [show Markup.walkLeaf (.ns .svg) .other = .ns .svg from rfl, walk_svg ls _ ht (.inr rfl)]; simp

/-- **A component root whose regular elements are SVG elements** (css.custom-property.svg,
    sec-inferfragmentnamespace): a fragment of components and at least one regular element, all of which are SVG
    elements, is an SVG position, whatever is around it. -/
theorem root_svg (c : ClsCtx) (inh : Ns) {body : List Node}
    (h : ∀ nd ∈ body, ∃ e : Element, nd = .element e ∧
      (isComp e = true ∨ (e.form = .regular ∧ isSvgEl c e.name e.children = true)))
    (hs : ∃ e : Element, .element e ∈ body ∧ e.form = .regular) : fragNs c inh .rootLike body = .svg := by
  have hl : ∀ l ∈ (body.map (nnodeOf c 100000)).flatMap Markup.leavesOf, l = .elem .svg ∨ l = .other := by
    intro l hl
    obtain ⟨m, h1, h2⟩ := List.mem_flatMap.mp hl
    obtain ⟨nd, h3, rfl⟩ := List.mem_map.mp h1
    obtain ⟨e, rfl, h4 | ⟨h4, h5⟩⟩ := h nd h3
    · rcases isComp_iff.mp h4 with h4 | h4 <;> simp only [nnodeOf, h4, Markup.leavesOf, List.mem_singleton] at h2 <;>
        exact .inr h2
    · simp only [nnodeOf, h4, Markup.leavesOf, List.mem_singleton, clsU, h5, ite_true] at h2
      exact .inl h2
  have hm : Markup.Leaf.elem .svg ∈ (body.map (nnodeOf c 100000)).flatMap Markup.leavesOf := by
    obtain ⟨e, h1, h2⟩ := hs
    obtain ⟨e', h3, h4⟩ := h _ h1
    cases h3
    refine List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem h1, ?_⟩
    rcases h4 with h4 | ⟨_, h5⟩
    · rcases isComp_iff.mp h4 with h4 | h4 <;> rw [h4] at h2 <;> cases h2
    · simp [nnodeOf, h2, clsU, h5, Markup.leavesOf]
  have hw : Markup.walk (body.map (nnodeOf c 100000)) = .ns .svg := by
    unfold Markup.walk
    rw [walk_svg _ _ hl (.inl rfl)]
    simp only [hm, true_or, ite_true]
  simp only [fragNs, Markup.inferNs, hw, ofM]

/-- **Content without a regular element is in the namespace around it** (css.custom-property.svg,
    css.custom-property.mathml, sec-inferfragmentnamespace): the content of a block, a snippet or a component, and a
    component root, in which the walk reaches no element (only components, texts and other nodes) is a position of
    the namespace `inh` of the enclosing fragment, or of the `namespace` option. -/
theorem same_ns (c : ClsCtx) (inh : Ns) {body : List Node} {par : PKind} (hp : par = .rootLike ∨ par = .block)
    (h : ∀ k, Markup.Leaf.elem k ∉ (body.map (nnodeOf c 100000)).flatMap Markup.leavesOf) :
    fragNs c inh par body = inh := by
  have hi : ofM (toM inh) = inh := by cases inh <;> rfl
  have ht : ∀ l : List Markup.NNode, (∀ k, Markup.Leaf.elem k ∉ l.flatMap Markup.leavesOf) →
      Markup.inferTop (toM inh) none l = toM inh := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro h
      have h' := ih fun k hk => h k (by rw [List.flatMap_cons]; exact List.mem_append_right _ hk)
      cases a with
      | elem n k => exact absurd (by simp [Markup.leavesOf]) (h k)
      | _ => simpa [Markup.inferTop] using h'
  have hw : ∀ (ls : List Markup.Leaf) (s : Markup.WSt), (∀ k, Markup.Leaf.elem k ∉ ls) → (∀ n, s ≠ .ns n) →
      ∀ n, ls.foldl Markup.walkLeaf s ≠ .ns n := by
    intro ls
    induction ls with
    | nil => intro s _ hs; exact hs
    | cons a ls ih =>
      intro s h hs
      rw [List.foldl_cons]
      refine ih _ (fun k hk => h k (List.mem_cons_of_mem _ hk)) fun n hn => ?_
      cases a with
      | elem k => exact h k List.mem_cons_self
      | other => cases s <;> simp [Markup.walkLeaf] at hn hs
      | text t => cases s <;> simp [Markup.walkLeaf] at hn hs <;> split at hn <;> cases hn
  rcases hp with rfl | rfl
  · simp only [fragNs, Markup.inferNs]
    split
    · rename_i n hn; exact absurd hn (hw _ .keep h (fun _ h => by cases h) n)
    · rw [ht _ h, hi]
  · simp only [fragNs, Markup.inferNs]
    rw [ht _ h, hi]

/-- **SVG, and only SVG, has a `g` wrapper** (css.custom-property.svg, css.custom-property.wrapper,
    css.custom-property.mathml): the name and the initial inline style of the wrapper in the namespace `ns`, and
    the DOM view and the server output of it have this name. -/
theorem wrapper_name (P : DomProg x) (ns : Ns) (vs : List (String × Option String)) (kids : List (NT V)) :
    (ns = .svg → wrapTag ns = "g" ∧ initStyle ns = []) ∧
    (ns ≠ .svg → wrapTag ns = "svelte-css-wrapper" ∧ initStyle ns = [("display", "contents")]) ∧
    (∃ as, domT x (.wrapper [] ns vs kids) = .elem [] () (elN (wrapTag ns)) as (domL x kids)) ∧
    ∃ as, srvT x (.wrapper [] ns vs kids) = [.element ns (wrapTag ns).toList as [] (srvL x kids)] := by
  refine ⟨?_, ?_, ⟨[("style", ofOpt x.base (styleText (wrapDecls x ns vs)))], ?_⟩, ⟨_, rfl⟩⟩
  · rintro rfl; exact ⟨rfl, rfl⟩
  · intro h; cases ns <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl h
  · cases ns <;> simp only [domT, wrapName, wrapTag, P.svg.1] <;> rfl

/-! ## svelte:self -/

theorem selfL_mem (m : String) {e : Element} : ∀ {ns : List Node} {n : Nat}, ns.length < n → .element e ∈ ns →
    ∃ k, selfN m (k + 1) (.element e) ∈ selfL m n ns
  | [], _, _, h => by cases h
  | nd :: ns, 0, h, _ => by simp at h
  | nd :: ns, 1, h, _ => by simp at h
  | nd :: ns, n + 2, h, he => by
    simp only [List.length_cons] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨n, List.mem_cons_self⟩
    · obtain ⟨k, h1⟩ := selfL_mem m (n := n + 1) (by omega) he
      exact ⟨k, List.mem_cons_of_mem _ h1⟩

/-- **`svelte:self` is an element that renders a component** (css.custom-property.wrapper): in the template of
    the component `m` it is replaced by a component element for `m`, with the same custom property attributes, so
    `wrapper_fragment` applies to it. -/
theorem self_comp (m : String) {e : Element} (hf : e.form = .special .self) {ns : List Node} {n : Nat}
    (hn : ns.length < n) (he : .element e ∈ ns) :
    ∃ e' : Element, .element e' ∈ selfL m n ns ∧ isComp e' = true ∧ e'.name = selfName m ∧ e'.attributes = e.attributes := by
  obtain ⟨k, h⟩ := selfL_mem m hn he
  have h0 : (e.form == ElementForm.special .self) = true := by rw [hf]; rfl
  simp only [selfN, h0, ite_true] at h
  exact ⟨_, h, rfl, rfl, rfl⟩

end SvelteElements.Pkg17Styling11
