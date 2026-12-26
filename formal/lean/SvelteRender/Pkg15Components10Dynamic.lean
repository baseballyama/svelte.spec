/-
  Annex D.6 (SvelteRender), work package 15-components-10: the requirements on dynamic component elements.

  All theorems speak about any page that `run` reaches: any program, any initial values, any list of events. `At n v args cands P.tmpl [] tree gs qs us`
  places the element `n` with the component name expression `v`, the arguments `args` and the components `cands` in the content that is shown;
  `us` are the units of its slot and `gs` the conditions under which its enclosing blocks stay.

  * `dynamic_switch` (component.dynamic.switch): the value changes to another component;
  * `dynamic_same` (component.dynamic.same): the value is the same component after each event;
  * `dynamic_resume` (component.bind.this.dynamic-resume): the value changes back to a component whose unit is still being removed.
-/
import SvelteRender.Pkg15Components10Pages

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg15Components10

open Lean.Grind
open SvelteRender.MotionU SvelteRender.MotionU.Live SvelteRender.MotionU.Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The runs that PauseTransitions requests for the content `ns` and the removal `q`: one outro for each manager of TransitionsOf the content
    (sec-transitionsof) whose directive has an outro, as element, manager, direction (`false`: outro) and removal. -/
def outrosOf (S : UState F) (ns : List INode) (q : Nat) : List Sig := (tOfL S true ns).flatMap (outSig q (tags S))

/-- Which outros these are, without the recursion of the machine: `Holds ns b m` says that `m` is a manager of an element of the
    content `ns` that no unit that is being removed encloses, and that a scoping block of the content encloses the element iff `b`. The directive has an
    outro, and it is global or directly in the content. -/
theorem mem_outrosOf (S : UState F) (ns : List INode) (q : Nat) (x : Sig) : x ∈ outrosOf S ns q ↔
    ∃ m b y, Pkg13Transitions02.Holds ns b m ∧ S.mgr? m = some y ∧ (y.dir.global = true ∨ b = false) ∧ y.dir.isOut = true ∧
      x = (y.el, some m, false, some q) := by
  unfold outrosOf
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, hx⟩
    obtain ⟨b, y, h, hy, hd⟩ := (Pkg13Transitions02.mem_tOfL S ns true m).mp hm
    unfold outSig at hx
    rw [tag_of hy] at hx
    simp only [Option.map_some] at hx
    split at hx
    · rename_i ho; exact ⟨m, b, y, h, hy, hd.imp (fun h => h) (fun h => h.2), ho, List.mem_singleton.mp hx⟩
    · cases hx
  · rintro ⟨m, b, y, h, hy, hd, ho, rfl⟩
    refine ⟨m, (Pkg13Transitions02.mem_tOfL S ns true m).mpr ⟨b, y, h, hy, hd.imp (fun h => h) (fun h => ⟨rfl, h⟩)⟩, ?_⟩
    unfold outSig
    rw [tag_of hy]
    simp [ho]

variable {n : Nat} {v : Ref} {args : List Ref} {cands : List (List CNode)}

/-- The unit `k` of a slot is shown with its instance `iid` and the content `kids`, which is that of the component `k` with the
    current values of the props `args`. -/
structure Shows (n : Nat) (args : List Ref) (cands : List (List CNode)) (qs : List Nat) (p : Page F) (us : List IUnit) (k : Val) (iid : Nat)
    (kids : List INode) : Prop where
  /-- the unit is shown, and it is the only one that is -/
  on : ∃ g, .mk k .on g [.el iid [] kids] ∈ us
  only : ∀ u ∈ us, u.st = .on → u.key = k
  /-- the instance is in the document, and its teardown has not run -/
  here : iid ∈ p.S.els ∧ iid ∉ tds p.S
  /-- the elements, blocks and texts are those of the component with the props -/
  content : CfA (Disp p) (some p.S.var) (argsAt qs args) cands (k.headD 0) kids

theorem shows_of {P : Prog F} {p : Page F} (o : Ok P p) {gs qs us} (a : At n v args cands P.tmpl [] p.S.tree gs qs us)
    {k : Val} {g : Option Nat} {kids : List INode} (hu : .mk k .on g kids ∈ us) :
    ∃ iid ks, kids = [.el iid [] ks] ∧ Shows n args cands qs p us k iid ks := by
  obtain ⟨u1, h⟩ := at_cf a (ok_disp o)
  obtain ⟨tk, iid, ks, ek, -, c⟩ := h _ hu
  have ek : kids = [.el iid [] ks] := ek
  subst ek
  have els := o.fit.doc.els
  have hm : iid ∈ p.S.els := (els.mem iid).mpr (List.mem_map.mpr ⟨(iid, none), at_it a (mem_itU hu (by simp [itL])), rfl⟩)
  have hv := truthy_keyOf (u1.only _ rfl _ hu rfl)
  refine ⟨iid, ks, rfl, ⟨g, hu⟩, fun u hu' hs => ?_, ⟨hm, List.count_eq_zero.mp ?_⟩, c⟩
  · have := truthy_keyOf (u1.only _ rfl u hu' hs); rw [← this.2]; exact hv.2
  · have := (els.mem iid).mp hm
    rw [els.td iid (els.bd iid this), ite_eq_left this]

/-- Every unit of `k` waits for the removal `q`. -/
def Only (n : Nat) (v : Ref) (args : List Ref) (cands : List (List CNode)) (P : Prog F) (gs : List Guard) (qs : List Nat) (k : Val) (q : Nat)
    (S : UState F) : Prop :=
  ∃ us, At n v args cands P.tmpl [] S.tree gs qs us ∧ ∀ u ∈ us, u.key = k → u.st = .leaving q

theorem only_step {P : Prog F} {gs qs k q} {p : Page F} {e : Event F} (o : Ok P p) (h : Only n v args cands P gs qs k q p.S)
    (hg : ∀ g ∈ gs, g.holds (step P p e).S.var) (hv : (step P p e).S.var (v.at qs) ≠ k) : Only n v args cands P gs qs k q (step P p e).S := by
  obtain ⟨us, a, h⟩ := h
  obtain ⟨us', a', hk⟩ := mv_keys (ctx_noThrow P) (step_mv P p e) o.fit a hg
  refine ⟨us', a', fun u hu ek => ?_⟩
  rcases hk u hu with h1 | ⟨u0, h0, e1, e2⟩
  · rw [ek] at h1; exact absurd (truthy_keyOf h1).2 hv
  · have := h u0 h0 (by rw [← e1]; exact ek)
    exact (e2 (by rw [this]; simp)).trans this

/-- When the removal is over, the element has no unit of `k`. -/
theorem only_gone {P : Prog F} {gs qs k q} {p : Page F} (o : Ok P p) (h : Only n v args cands P gs qs k q p.S) (hl : liveb p.S q = true)
    (hp : ¬ Playing p.S q) : ∃ us, At n v args cands P.tmpl [] p.S.tree gs qs us ∧ k ∉ us.map IUnit.key := by
  obtain ⟨us, a, h⟩ := h
  refine ⟨us, a, fun hk => hp ?_⟩
  obtain ⟨⟨k', st, g, kids⟩, hu, ek⟩ := List.mem_map.mp hk
  have := h _ hu ek
  have : st = .leaving q := this
  subst this
  rw [playing_iff o.fit o.hn hl, o.fit.pend q]
  exact at_rems a (ownR_sub_rems _ q (own_leaving hu))

/-- **component.dynamic.switch.** On a page that shows the component `k` of a dynamic component element, with the content `old`, an event
    `e` gives the component name expression another value, and the blocks around the element stay. Then

    * if the value is a component without a unit, exactly one instance of the element is created, at once. It is in the document and
      shown, and its content is that of the new component with the same props (`argsAt qs args`);
    * the unit of `k` is removed as a removable unit: the runs that report to its removal `q` are exactly the outros of
      TransitionsOf its content (`outrosOf`, `mem_outrosOf`);
    * after any further events that keep the blocks around the element and do not select `k` again, all elements that `k` showed, those
      in nested blocks included, are in the document while one of these outros has not finished. When all have finished, none of them is, the
      teardown of each has run exactly once, and the element has no unit of `k` any more. No outro counts as finished because it was aborted
      (`Playing`, `Hn`). `outros_unit` reads the outros from the template of the component. -/
theorem dynamic_switch (P : Prog F) (hd : P.Distinct) (init : List (Nat × Val)) (intro : Bool) (es : List (Event F)) (e : Event F)
    {gs qs us} {k : Val} {g : Option Nat} {old : List INode}
    (ha : At n v args cands P.tmpl [] (run P init intro es).S.tree gs qs us) (hu : .mk k .on g old ∈ us)
    (hg : ∀ g ∈ gs, g.holds (run P init intro (es ++ [e])).S.var) (hv : (run P init intro (es ++ [e])).S.var (v.at qs) ≠ k) :
    let p := run P init intro es
    let p' := run P init intro (es ++ [e])
    let k' := p'.S.var (v.at qs)
    (truthy k' = true → k' ∉ us.map IUnit.key → ∃ us' iid kids, At n v args cands P.tmpl [] p'.S.tree gs qs us' ∧
      created p.S p'.S n = [iid] ∧ Shows n args cands qs p' us' k' iid kids) ∧
    ∃ q, runsTo p'.S q = outrosOf p.S old q ∧
      ∀ es', Along P p' es' (fun E => (∀ g ∈ gs, g.holds E) ∧ E (v.at qs) ≠ k) →
        let p'' := run P init intro (es ++ e :: es')
        (Playing p''.S q → ∀ i ∈ liveL old, i ∈ p''.S.els ∧ i ∉ tds p''.S) ∧
        (¬ Playing p''.S q → (∀ i ∈ liveL old, i ∉ p''.S.els ∧ (tds p''.S).count i = 1) ∧
          ∃ us'', At n v args cands P.tmpl [] p''.S.tree gs qs us'' ∧ k ∉ us''.map IUnit.key) := by
  have o := run_ok P init intro es
  have o' := run_ok P init intro (es ++ [e])
  have ep : run P init intro (es ++ [e]) = step P (run P init intro es) e := by rw [run_append]; rfl
  have m := step_mv P (run P init intro es) e
  rw [← ep] at m
  refine ⟨fun tk hn => ?_, ?_⟩
  · obtain ⟨us', iid, kids, a', h1, one⟩ := mv_new (ctx_noThrow P) hd m o.fit ha hg tk hn
    obtain ⟨iid', ks, ek, sh⟩ := shows_of o' a' h1
    cases ek
    exact ⟨us', iid, kids, a', created_one one, sh⟩
  · obtain ⟨q, -, hr, st, on⟩ := mv_switch (ctx_noThrow P) m o.fit ha hg hu hv
    refine ⟨q, hr, fun es' al => ?_⟩
    have e2 : run P init intro (es ++ e :: es') = es'.foldl (step P) (run P init intro (es ++ [e])) := by
      rw [show es ++ e :: es' = (es ++ [e]) ++ es' by simp, run_append]
    have o2 := run_ok P init intro (es ++ e :: es')
    have st2 : Stage n v args cands P.tmpl gs qs k q (liveL old) (run P init intro (es ++ e :: es')).S := by
      rw [e2]; exact stage_pages o' st al
    have on2 : Only n v args cands P gs qs k q (run P init intro (es ++ e :: es')).S := by
      rw [e2]
      exact along_ind (I := fun p => Only n v args cands P gs qs k q p.S) (fun p e o h g => only_step o h g.1 g.2) es' _ o' on al
    have d := stage_doc o2 st2
    exact ⟨d.1, fun hp => ⟨d.2 hp, only_gone o2 on2 st2.1 hp⟩⟩

theorem noNew_refl (n : Nat) (S : UState F) : NoNew n S S :=
  fun i x hi hx => by rw [List.getElem?_eq_none hi] at hx; cases hx

/-- The instance of a component that the element keeps. -/
def Kept (n : Nat) (v : Ref) (args : List Ref) (cands : List (List CNode)) (P : Prog F) (gs : List Guard) (qs : List Nat) (S0 : UState F) (k : Val)
    (kids0 : List INode) (S : UState F) : Prop :=
  ∃ us st g kids, At n v args cands P.tmpl [] S.tree gs qs us ∧ .mk k st g kids ∈ us ∧ own kids = own kids0 ∧ NoNew n S0 S ∧ S0.info <+: S.info

theorem kept_step {P : Prog F} (hd : P.Distinct) {gs qs S0 k kids0} {S S' : UState F} (m : Mv P.ctx P.tmpl S S') (f : Fit P.tmpl S)
    (h : Kept n v args cands P gs qs S0 k kids0 S) (hg : ∀ g ∈ gs, g.holds S'.var) (hv : S'.var (v.at qs) = k) :
    Kept n v args cands P gs qs S0 k kids0 S' := by
  obtain ⟨us, st, g, kids, a, hu, ho, nn, ip⟩ := h
  obtain ⟨us', g', kids', a', hu', ho', nn'⟩ := mv_same (ctx_noThrow P) hd m f a hg hu hv
  have ip' := mv_info (ctx_noThrow P) m f
  exact ⟨us', .on, g', kids', a', hu', ho'.trans ho, noNew_trans nn nn' ip', ip.trans ip'⟩

theorem kept_pages {P : Prog F} (hd : P.Distinct) {gs qs S0 k kids0} {p : Page F} (o : Ok P p) (h : Kept n v args cands P gs qs S0 k kids0 p.S)
    {es : List (Event F)} (al : Along P p es (fun E => (∀ g ∈ gs, g.holds E) ∧ E (v.at qs) = k)) :
    Kept n v args cands P gs qs S0 k kids0 (es.foldl (step P) p).S :=
  along_ind (I := fun p => Kept n v args cands P gs qs S0 k kids0 p.S)
    (fun p e o h g => kept_step hd (step_mv P p e) o.fit h g.1 g.2) es p o h al

/-- The unit that is kept is shown when the value is its component. -/
theorem kept_shows {P : Prog F} {gs qs S0 k iid ks0} {p : Page F} (o : Ok P p) (h : Kept n v args cands P gs qs S0 k [.el iid [] ks0] p.S)
    (hv : p.S.var (v.at qs) = k) :
    ∃ us kids, At n v args cands P.tmpl [] p.S.tree gs qs us ∧ own kids = own ks0 ∧ created S0 p.S n = [] ∧ Shows n args cands qs p us k iid kids := by
  obtain ⟨us, st, g, kids, a, hu, ho, nn, -⟩ := h
  have hcf := at_cf a o.fit.cf
  have tk : truthy k = true := (hcf.2 _ hu).1
  obtain ⟨u, hu', ek, es⟩ := hcf.1.sel _ rfl k (by simp only [hv, keyOf_eq tk])
  have := unit_eq hcf.1.nd hu' hu ek
  subst this
  have es : st = .on := es
  subst es
  obtain ⟨iid', ks, e, sh⟩ := shows_of o a hu
  subst e
  simp only [own, List.append_nil, List.cons.injEq] at ho
  obtain ⟨rfl, ho⟩ := ho
  exact ⟨us, ks, a, ho, created_none nn, sh⟩

/-- **component.dynamic.same.** On a page that shows the instance `iid` of the component `k` of a dynamic component element, after any events
    that evaluate the component name expression to `k` again and keep the blocks around the element, the same instance is shown: no
    instance of the element was created, the instance is in the document and was never destroyed, and its elements outside of nested
    blocks are the same ones, in the same order (`own`). Its props continue to update in place: the content shows the current values of the arguments
    (`Shows.content`). -/
theorem dynamic_same (P : Prog F) (hd : P.Distinct) (init : List (Nat × Val)) (intro : Bool) (es es' : List (Event F))
    {gs qs us} {k : Val} {g : Option Nat} {iid : Nat} {ks : List INode}
    (ha : At n v args cands P.tmpl [] (run P init intro es).S.tree gs qs us) (hu : .mk k .on g [.el iid [] ks] ∈ us)
    (hk : Along P (run P init intro es) es' (fun E => (∀ g ∈ gs, g.holds E) ∧ E (v.at qs) = k)) :
    let p := run P init intro es
    let p' := run P init intro (es ++ es')
    ∃ us' ks', At n v args cands P.tmpl [] p'.S.tree gs qs us' ∧ own ks' = own ks ∧ created p.S p'.S n = [] ∧
      Shows n args cands qs p' us' k iid ks' := by
  have o := run_ok P init intro es
  have o' := run_ok P init intro (es ++ es')
  have h0 : Kept n v args cands P gs qs (run P init intro es).S k [.el iid [] ks] (run P init intro es).S :=
    ⟨us, .on, g, _, ha, hu, rfl, noNew_refl n _, List.prefix_refl _⟩
  have hv0 : (run P init intro es).S.var (v.at qs) = k := (truthy_keyOf ((at_cf ha o.fit.cf).1.only _ rfl _ hu rfl)).2
  have h1 := along_ind (P := P) (I := fun p => Kept n v args cands P gs qs (run P init intro es).S k [.el iid [] ks] p.S ∧ p.S.var (v.at qs) = k)
    (fun p e o h g => ⟨kept_step hd (step_mv P p e) o.fit h.1 g.1 g.2, g.2⟩) es' _ o ⟨h0, hv0⟩ hk
  rw [← run_append] at h1
  exact kept_shows o' h1.1 h1.2

/-- **component.bind.this.dynamic-resume.** On a page where the unit of the component `k` with the instance `iid` is still being
    removed, the element shows the instance `x` of another component, and the `bind:this` of the element holds `x`. An event `e` gives the
    component name expression the value `k` again. Then, after this event and any events that keep the value and the blocks around the element,

    * the unit of `k` is shown again with the same instance `iid`, and no instance of the element was created;
    * the binding holds `x` while an outro of the unit of `x` has not finished (`q` is its removal, whose runs are the outros of
      TransitionsOf its content), and null when all have finished, although the instance `iid` is shown. -/
theorem dynamic_resume (P : Prog F) (hd : P.Distinct) (init : List (Nat × Val)) (intro : Bool) (es : List (Event F)) (e : Event F)
    {gs qs us} {k k2 : Val} {q1 : Nat} {g1 g2 : Option Nat} {iid x : Nat} {ks ks2 : List INode}
    (ha : At n v args cands P.tmpl [] (run P init intro es).S.tree gs qs us)
    (hu : .mk k (.leaving q1) g1 [.el iid [] ks] ∈ us) (hx : .mk k2 .on g2 [.el x [] ks2] ∈ us) (hb : (run P init intro es).binds n = some x)
    (hg : ∀ g ∈ gs, g.holds (run P init intro (es ++ [e])).S.var) (hv : (run P init intro (es ++ [e])).S.var (v.at qs) = k) :
    ∃ q, runsTo (run P init intro (es ++ [e])).S q = outrosOf (run P init intro es).S [.el x [] ks2] q ∧
      ∀ es', Along P (run P init intro (es ++ [e])) es' (fun E => (∀ g ∈ gs, g.holds E) ∧ E (v.at qs) = k) →
        let p' := run P init intro (es ++ e :: es')
        (∃ us' ks', At n v args cands P.tmpl [] p'.S.tree gs qs us' ∧ own ks' = own ks ∧ created (run P init intro es).S p'.S n = [] ∧
          Shows n args cands qs p' us' k iid ks') ∧
        (Playing p'.S q → p'.binds n = some x) ∧ (¬ Playing p'.S q → p'.binds n = none) := by
  have o := run_ok P init intro es
  have o' := run_ok P init intro (es ++ [e])
  have ep : run P init intro (es ++ [e]) = step P (run P init intro es) e := by rw [run_append]; rfl
  have m := step_mv P (run P init intro es) e
  have hcf := at_cf ha o.fit.cf
  have hne : k2 ≠ k := by
    intro h; subst h
    have := unit_eq hcf.1.nd hu hx rfl
    cases this
  have h0 : Kept n v args cands P gs qs (run P init intro es).S k [.el iid [] ks] (run P init intro es).S :=
    ⟨us, _, g1, _, ha, hu, rfl, noNew_refl n _, List.prefix_refl _⟩
  have hxl : x < (run P init intro es).S.info.length :=
    o.fit.doc.els.bd x ((o.fit.doc.els.mem x).mp (o.binds n x hb))
  -- the binding holds `x` while `x` is in the document
  have hB : ∀ (p : Page F) (e : Event F), Ok P p → (Kept n v args cands P gs qs (run P init intro es).S k [.el iid [] ks] p.S ∧
      p.binds n = if x ∈ p.S.els then some x else none) → ((∀ g ∈ gs, g.holds (step P p e).S.var) ∧ (step P p e).S.var (v.at qs) = k) →
      (Kept n v args cands P gs qs (run P init intro es).S k [.el iid [] ks] (step P p e).S ∧
        (step P p e).binds n = if x ∈ (step P p e).S.els then some x else none) := by
    intro p e o ⟨h1, h2⟩ g
    refine ⟨kept_step hd (step_mv P p e) o.fit h1 g.1 g.2, ?_⟩
    obtain ⟨us1, st1, g3, kids1, a1, hu1, -, -, ip⟩ := h1
    obtain ⟨-, -, -, -, -, -, nn⟩ := mv_same (ctx_noThrow P) hd (step_mv P p e) o.fit a1 g.1 hu1 g.2
    rw [step_binds o e nn, h2]
    by_cases hm : x ∈ p.S.els
    · rw [ite_eq_left hm]
      by_cases hm' : x ∈ (step P p e).S.els
      · rw [ite_eq_left hm']; simp [Option.filter, hm']
      · rw [ite_eq_right hm']; simp [Option.filter, hm']
    · rw [ite_eq_right hm]
      have := (mv_gone (ctx_noThrow P) (step_mv P p e) o.fit (L := [x])
        (fun i hi => by rw [List.mem_singleton] at hi; subst hi; exact Nat.lt_of_lt_of_le hxl ip.length_le)
        (fun i hi => by rw [List.mem_singleton] at hi; subst hi; exact hm)).2.2 x (by simp)
      rw [ite_eq_right this]; rfl
  rw [ep] at hg hv o' ⊢
  obtain ⟨h1, b1⟩ := hB _ e o ⟨h0, by rw [hb, ite_eq_left (o.binds n x hb)]⟩ ⟨hg, hv⟩
  obtain ⟨q, -, hr, st, -⟩ := mv_switch (ctx_noThrow P) m o.fit ha hg hx (by rw [hv]; exact fun h => hne h.symm)
  refine ⟨q, hr, fun es' al => ?_⟩
  have e2 : run P init intro (es ++ e :: es') = es'.foldl (step P) (step P (run P init intro es) e) := by rw [run_append]; rfl
  have o2 := run_ok P init intro (es ++ e :: es')
  have h2 := along_ind (P := P) (I := fun p => (Kept n v args cands P gs qs (run P init intro es).S k [.el iid [] ks] p.S ∧
      p.binds n = if x ∈ p.S.els then some x else none) ∧ p.S.var (v.at qs) = k)
    (fun p e o h g => ⟨hB p e o h.1 g, g.2⟩) es' _ o' ⟨⟨h1, b1⟩, hv⟩ al
  have s2 := stage_doc (P := P) (p := run P init intro (es ++ e :: es')) o2 (by
    rw [e2]
    exact stage_pages o' st (fun pre e' hp => ⟨(al pre e' hp).1, by rw [(al pre e' hp).2]; exact fun h => hne h.symm⟩))
  rw [← e2] at h2
  dsimp only
  refine ⟨kept_shows o2 h2.1.1 h2.2, fun hp => ?_, fun hp => ?_⟩
  · rw [h2.1.2, ite_eq_left (s2.1 hp x (by simp [liveL])).1]
  · rw [h2.1.2, ite_eq_right (s2.2 hp x (by simp [liveL])).1]

end SvelteRender.Pkg15Components10
