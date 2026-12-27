/-
  Annex D.8 (SvelteStyle), package "17-styling-11": the wrapper in an update.

  * `effect_first`, `effect_next`, `effect_history`: the inline style of a wrapper follows the current values
    (css.custom-property.dynamic);
  * `lays_sub`, `kept_sub`: a node that is kept in an update has the new children;
  * `wrapper_update` (css.custom-property.dynamic, css.custom-property.dynamic-component): the store after an update
    has the same wrapper element, with the new values and the content of the component that is rendered now.
-/
import SvelteElements.Pkg17Styling11Tree

namespace SvelteElements.Pkg17Styling11

open SvelteCore SvelteRender SvelteRender.BindEventsExt
open SvelteRender.Unify hiding compProps
open SvelteElements (Rd Store Rec getAttr)
open SvelteElements.Pkg22CustomRenderers03 SvelteElements.Pkg22CustomRenderers04
open SvelteStyle (styleGet applyCustomProps cpExpected)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} (x : CfgX V)

/-! ## The inline style -/

/-- The inline style `st` of a wrapper in the namespace `ns` shows the values `vs` (css.custom-property.dynamic): every
    property has the value that it has in `display: contents` (not in SVG) followed by the custom properties that
    have a value, and no other property has one. -/
def Follows (ns : Ns) (vs : List (String × Option String)) (st : List (String × String)) : Prop :=
  ∀ m, styleGet st m = styleGet (initStyle ns ++ liveDecls vs) m

theorem get_none {m : String} : ∀ {l : List (String × String)}, m ∉ l.map (·.1) → styleGet l m = none
  | [], _ => rfl
  | (k, v) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [styleGet, Ne.symm h.1, ite_false]
    exact get_none h.2

theorem live_names {m : String} {vs : List (String × Option String)} (h : m ∉ vs.map (·.1)) :
    m ∉ (liveDecls vs).map (·.1) := by
  intro hm
  obtain ⟨p, h1, rfl⟩ := List.mem_map.mp hm
  obtain ⟨d, h2, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h1).1
  obtain ⟨⟨n, v⟩, h3, h4⟩ := List.mem_filterMap.mp h2
  cases v with
  | none => cases h4
  | some v => cases h4; exact h (List.mem_map_of_mem (f := (·.1)) h3)

theorem live_cons (n : String) (v : Option String) (vs : List (String × Option String)) :
    liveDecls ((n, v) :: vs) = (match v with
      | none => []
      | some w => if w = "" then [] else [(n, w)]) ++ liveDecls vs := by
  cases v with
  | none => rfl
  | some w => by_cases hw : w = "" <;> simp [liveDecls, customDecls, hw]

/-- What a run of the effect gives a property (css.custom-property.nullish): for the name of an attribute, the value of
    this attribute, or none; any other property keeps its value. -/
theorem expected_live (m : String) : ∀ (vs : List (String × Option String)) (prev : Option String),
    (vs.map (·.1)).Nodup →
    cpExpected vs prev m = if m ∈ vs.map (·.1) then styleGet (liveDecls vs) m else prev
  | [], prev, _ => by simp [cpExpected]
  | (n, v) :: vs, prev, hd => by
    simp only [List.map_cons, List.nodup_cons] at hd
    have ih := fun prev => expected_live m vs prev hd.2
    simp only [cpExpected, List.foldl_cons] at ih ⊢
    rw [ih, live_cons, SvelteStyle.styleGet_append]
    by_cases hm : m = n
    · subst hm
      simp only [hd.1, ite_false, ite_true, List.map_cons, List.mem_cons, true_or]
      cases v with
      | none => simp only [styleGet]; exact (get_none (live_names hd.1)).symm
      | some w =>
        by_cases hw : w = ""
        · simp only [hw, ite_true, styleGet]; exact (get_none (live_names hd.1)).symm
        · simp [hw, styleGet]
    · have h0 : styleGet (match v with
          | none => []
          | some w => if w = "" then [] else [(n, w)]) m = none := by
        cases v with
        | none => rfl
        | some w => by_cases hw : w = "" <;> simp [hw, styleGet, Ne.symm hm]
      simp only [hm, ite_false, List.map_cons, List.mem_cons, false_or]
      rw [h0]

/-- The names of custom property attributes (sec-component-custom-properties): they start with `--`, and they are
    distinct (attr.duplicate). -/
structure Names (vs : List (String × Option String)) : Prop where
  dash : ∀ n ∈ vs.map (·.1), n.startsWith "--" = true
  nodup : (vs.map (·.1)).Nodup

/-- The values of the custom property attributes of an element have such names (attr.duplicate,
    sec-component-custom-properties). -/
theorem names_of {sc : EScope V} {its : List AttrItem} {vs : List (String × Option String)}
    (h : customVals x sc (customs its) = .ok vs) (hn : ((customs its).map (·.1)).Nodup) : Names vs := by
  have e := customVals_names x h
  refine ⟨fun n hm => ?_, by rw [e]; exact hn⟩
  rw [e] at hm
  obtain ⟨p, h1, rfl⟩ := List.mem_map.mp hm
  obtain ⟨_, _, _, h2, _⟩ := (mem_customs (n := p.1) (a := p.2)).mp h1
  exact h2

theorem init_none {m : String} (h : m.startsWith "--" = true) (ns : Ns) : styleGet (initStyle ns) m = none := by
  have : m ≠ "display" := by
    rintro rfl
    have : "display".startsWith "--" = false := by decide +kernel
    rw [this] at h; cases h
  cases ns <;> simp [initStyle, styleGet, Ne.symm this]

/-- **The first run of the effect** (css.custom-property.wrapper, css.custom-property.svg, css.custom-property.mathml):
    the inline style of a new wrapper has `display: contents`, except in SVG, and the custom properties. -/
theorem effect_first (ns : Ns) {vs : List (String × Option String)} (hv : Names vs) :
    Follows ns vs (effect none vs (initStyle ns)) := by
  intro m
  simp only [effect, reduceCtorEq, ite_false]
  rw [SvelteStyle.applyCustomProps_get, expected_live m vs _ hv.nodup, SvelteStyle.styleGet_append]
  split
  · rename_i h; rw [init_none (hv.dash m h)]
  · rename_i h; rw [get_none (live_names h)]; cases styleGet (initStyle ns) m <;> rfl

/-- **A change of the values** (css.custom-property.dynamic, css.custom-property.nullish): when the inline style shows the
    values `vs0` and the values are now `vs1`, it shows `vs1` after the effect: a property with another value has the
    new one, and one whose value is null, undefined or the empty String now is gone. -/
theorem effect_next (ns : Ns) {vs0 vs1 : List (String × Option String)} (hv : Names vs1)
    (he : vs0.map (·.1) = vs1.map (·.1)) {st : List (String × String)} (h : Follows ns vs0 st) :
    Follows ns vs1 (effect (some vs0) vs1 st) := by
  unfold effect
  split
  · rename_i hq; cases hq; exact h
  · intro m
    rw [SvelteStyle.applyCustomProps_get, expected_live m vs1 _ hv.nodup, SvelteStyle.styleGet_append]
    split
    · rename_i hm; rw [init_none (hv.dash m hm)]
    · rename_i hm
      rw [h m, SvelteStyle.styleGet_append, get_none (live_names hm), get_none (live_names (he ▸ hm))]

/-- **Any number of changes** (css.custom-property.dynamic): after the values `vss` and then `vs`, the inline style of the
    wrapper shows `vs`, whatever the values before were. -/
theorem effect_history (ns : Ns) (names : List String) (hd : ∀ n ∈ names, n.startsWith "--" = true) (hn : names.Nodup)
    (vss : List (List (String × Option String))) (vs : List (String × Option String))
    (h : ∀ v ∈ vss ++ [vs], v.map (·.1) = names) :
    (styleAfter ns (vss ++ [vs])).1 = some vs ∧ Follows ns vs (styleAfter ns (vss ++ [vs])).2 := by
  have key : ∀ (vss : List (List (String × Option String))) (old : Option (List (String × Option String)))
      (st : List (String × String)), (∀ v ∈ vss ++ [vs], v.map (·.1) = names) →
      ((old = none ∧ st = initStyle ns) ∨ ∃ v0, old = some v0 ∧ v0.map (·.1) = names ∧ Follows ns v0 st) →
      ((vss ++ [vs]).foldl (fun (p : Option (List (String × Option String)) × List (String × String)) vs =>
        (some vs, effect p.1 vs p.2)) (old, st)).1 = some vs ∧
      Follows ns vs ((vss ++ [vs]).foldl (fun (p : Option (List (String × Option String)) × List (String × String)) vs =>
        (some vs, effect p.1 vs p.2)) (old, st)).2 := by
    have one : ∀ (v : List (String × Option String)) (old : Option (List (String × Option String)))
        (st : List (String × String)), v.map (·.1) = names →
        ((old = none ∧ st = initStyle ns) ∨ ∃ v0, old = some v0 ∧ v0.map (·.1) = names ∧ Follows ns v0 st) →
        Follows ns v (effect old v st) := by
      intro v old st hv hs
      have hq : Names v := ⟨by rw [hv]; exact hd, by rw [hv]; exact hn⟩
      rcases hs with ⟨rfl, rfl⟩ | ⟨v0, rfl, h0, h1⟩
      · exact effect_first ns hq
      · exact effect_next ns hq (h0.trans hv.symm) h1
    intro vss
    induction vss with
    | nil => intro old st hv hs; exact ⟨rfl, one vs old st (hv vs (by simp)) hs⟩
    | cons v vss ih =>
      intro old st hv hs
      rw [List.cons_append, List.foldl_cons]
      exact ih _ _ (fun w hw => hv w (List.mem_cons_of_mem _ hw))
        (.inr ⟨v, rfl, hv v List.mem_cons_self, one v old st (hv v List.mem_cons_self) hs⟩)
  exact key vss none (initStyle ns) h (.inl ⟨rfl, rfl⟩)

/-! ## A kept node and its children -/

/-- A node is somewhere in mounted trees (sec-component-custom-properties-client). -/
inductive Sub (t : T V Nat) : List (T V Nat) → Prop where
  | here {ts : List (T V Nat)} : t ∈ ts → Sub t ts
  | under {ts : List (T V Nat)} {k : List (KS V)} {y : Nat} {n : String} {as : List (String × V)} {cs : List (T V Nat)} :
      T.elem k y n as cs ∈ ts → Sub t cs → Sub t ts

/-- What the store has for a node of the mounted trees (sec-component-custom-properties-client). -/
theorem lays_sub {st : Store Nat V} {k : List (KS V)} {y : Nat} {n : String} {as : List (String × V)}
    {cs : List (T V Nat)} {ts : List (T V Nat)} (h : Sub (.elem k y n as cs) ts) : ∀ {p : Nat}, LaysL x.base st p ts →
    (∃ p' as0, st y = some ⟨.element n as0, cs.map T.at, some p'⟩ ∧ ∀ j, getAttr j as0 = want x.base as j) ∧
      LaysL x.base st y cs := by
  have mem : ∀ {ts : List (T V Nat)} {p : Nat} {t : T V Nat}, LaysL x.base st p ts → t ∈ ts → Lays x.base st p t := by
    intro ts
    induction ts with
    | nil => intro _ _ _ h; cases h
    | cons u ts ih =>
      intro p t hl ht
      simp only [LaysL] at hl
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hl.1
      · exact ih hl.2 ht
  induction h with
  | here h =>
    intro p hl
    have := mem hl h
    simp only [Lays] at this
    obtain ⟨⟨as0, h1, h2⟩, h3⟩ := this
    exact ⟨⟨p, as0, h1, h2⟩, h3⟩
  | under h _ ih =>
    intro p hl
    have := mem hl h
    simp only [Lays] at this
    exact ih this.2

/-- The update of a node with a mounted node at its place (`level_upd` of package 22-custom-renderers-03, with the
    whole node): the mounted element is kept, with the update of its children. -/
theorem pick_kept (K : KeyLaw x.base) (p len : Nat) {lay : List (T V Nat)} {ts : List (T V Unit)}
    (h3 : lay.Pairwise (Apart x.base)) (h5 : ts.Pairwise (Apart x.base)) {k0 k : List (KS V)} {y : Nat} {n : String}
    {as0 as : List (String × V)} {cs0 : List (T V Nat)} {cs : List (T V Unit)} (ho : T.elem k0 y n as0 cs0 ∈ lay)
    (ht : T.elem k () n as cs ∈ ts) (hk : keyEq x.base k0 k = true) :
    ∃ l, len ≤ l ∧ T.elem k y n as (updL x.base y cs0 cs l).lay ∈ (updL x.base p lay ts len).lay := by
  obtain ⟨ts₁, ts₂, rfl⟩ := List.append_of_mem ht
  have hc : compat x.base (.elem k0 y n as0 cs0) (.elem k () n as cs) = true := by simp [compat, T.keyOf, hk]
  obtain ⟨av', l, g1, g2, g3, _, g5⟩ := split_upd x.base p (.elem k () n as cs) ts₁ ts₂ lay len
  have hin : T.elem k0 y n as0 cs0 ∈ av' := g3 _ ho fun s hs => by
    cases hq : compat x.base (.elem k0 y n as0 cs0) s with
    | false => rfl
    | true =>
      have := (List.pairwise_append.mp h5).2.2 s hs _ List.mem_cons_self
      unfold Apart at this
      rw [key_trans x.base K _ _ _ (key_symm x.base K _ _ (compat_pl x.base hq)) (compat_pl x.base hc)] at this
      cases this
  have hp : (pick x.base (.elem k () n as cs) av').1 = some (.elem k0 y n as0 cs0) := by
    rcases pick_spec x.base (.elem k () n as cs) av' with ⟨_, _, h⟩ | ⟨a, o, b, h, h', hco, _⟩
    · rw [h _ hin] at hc; cases hc
    · rw [h']
      have hm : o ∈ lay := g2 o (h ▸ List.mem_append_right _ List.mem_cons_self)
      exact congrArg some (pair_eq x.base K h3 hm ho
        (key_trans x.base K _ _ _ (compat_pl x.base hco) (key_symm x.base K _ _ (compat_pl x.base hc))))
  rw [hp] at g5
  simp only [updT] at g5
  exact ⟨l, g1, g5⟩

/-- **A kept element has the new children** (css.custom-property.dynamic-component): at any depth, an element of the new
    trees whose place and name are those of a mounted element is this node, with the new items, and its children
    are the new ones. -/
theorem kept_sub (K : KeyLaw x.base) {lay lay' : List (T V Nat)} {ts ts' : List (T V Unit)}
    (h : Level x.base lay ts lay' ts') {k0 k : List (KS V)} {y : Nat} {n : String} {as0 as : List (String × V)}
    {cs0 : List (T V Nat)} {cs : List (T V Unit)} (ho : T.elem k0 y n as0 cs0 ∈ lay') (ht : T.elem k () n as cs ∈ ts')
    (hk : keyEq x.base k0 k = true) :
    ∀ (p len : Nat), lay.Pairwise (Apart x.base) → SepL x.base lay → ts.Pairwise (Apart x.base) → SepL x.base ts →
      ∃ cs', Sub (.elem k y n as cs') (updL x.base p lay ts len).lay ∧ eraseL cs' = cs := by
  induction h with
  | here lay ts =>
    intro p len h3 _ h5 _
    obtain ⟨l, _, h⟩ := pick_kept x K p len h3 h5 ho ht hk
    exact ⟨_, .here h, erase_updL x.base cs y cs0 l⟩
  | under ho' ht' hk' _ ih =>
    intro p len h3 h4 h5 h6
    obtain ⟨l, _, h⟩ := pick_kept x K p len h3 h5 ho' ht' hk'
    obtain ⟨hb1, hb2⟩ := sep_mem x.base h4 ho'
    obtain ⟨hd1, hd2⟩ := sep_mem x.base h6 ht'
    obtain ⟨cs', h7, h8⟩ := ih ho ht _ l hb1 hb2 hd1 hd2
    exact ⟨cs', .under h h7, h8⟩

/-! ## The wrapper in an update -/

section upd
variable {o : Own} {root : List Node} {st : Store Nat V} {p len : Nat} {rc : Rec Nat V} {pre : List Nat}
  {lay lay' : List (T V Nat)} {ts ts' : List (T V Unit)}

theorem preK_dom (P : List (KS V)) (k : List (KS V)) (n : String) (as : List (String × V)) (cs : List (T V Unit)) :
    preK P (.elem k () n as cs) = .elem (P ++ k) () n as cs := preK_elem P k n as cs

/-- **The wrapper in an update of a mounted component** (css.custom-property.dynamic,
    css.custom-property.dynamic-component). The trees `lay` of a component are mounted in the store `st`, and the
    state changes, so that its trees are `ts`. A fragment `body`, anywhere in it (`Level`), contains an element `e`
    that renders a component and has a custom property attribute; the scope of the fragment was `s0` and is
    `s1`. After the calls of the update, in the store `st'`:

    * the wrapper of `e` is the element `y` that it was before, also when `e` renders another component now, or
      none (`Content` in the scope `sc1`, in which `shown` gives the component);
    * the children of `y` are the content `kids1` of the component that is rendered now, and a marker;
    * the `style` attribute of `y` has the declarations of the values `vs1` of the attributes in the scope now, and
      `y` has no other attribute;
    * the inline style of `y` as an object (CSSOM), if it had the values `vs0` of the attributes in the scope before, has the
      values `vs1` of the attributes in the scope now, after the effect of the wrapper. -/
theorem wrapper_update (P : DomProg x) (hs : SameOK x.base) (K : KeyLaw x.base)
    (h : UpdateX x .dom o root st p len rc pre lay ts) (hl : Level x.base lay ts lay' ts') {o' : Own} {n0 n1 : Nat} {f : FCtx} {par : PKind} {k0 k1 : KS V} {body : List Node} {s0 s1 : EScope V}
    {c0 c1 : List (NT V)} (h0 : evFragN x n0 o' ⟨k0, f, par, s0, body⟩ = .ok c0)
    (h1 : evFragN x n1 o' ⟨k1, f, par, s1, body⟩ = .ok c1) {P0 P1 : List (KS V)} (hP : keyEq x.base P0 P1 = true)
    (hc0 : ∀ t ∈ c0, preK P0 (domT x t) ∈ eraseL lay') (hc1 : ∀ t ∈ c1, preK P1 (domT x t) ∈ ts') {e : Element}
    (he : .element e ∈ body) (hf : isComp e = true) (hc : customs e.attributes ≠ [])
    (hn : ((customs e.attributes).map (·.1)).Nodup) :
    ∃ sc0 sc1 vs0 vs1 kids0 kids1 j y st' cs0' cs1',
      customVals x sc0 (customs e.attributes) = .ok vs0 ∧ customVals x sc1 (customs e.attributes) = .ok vs1 ∧
      Content x (f.below (fragNs f.cls f.inh par body)) (fragNs f.cls f.inh par body) sc0 e kids0 ∧
      Content x (f.below (fragNs f.cls f.inh par body)) (fragNs f.cls f.inh par body) sc1 e kids1 ∧
      fragSc x.base (f.resetC (fragNs f.cls f.inh par body)) s1 body = .ok sc1 ∧
      .wrapper [.pos j] (fragNs f.cls f.inh par body) vs0 (kids0 ++ [markerN x]) ∈ c0 ∧
      .wrapper [.pos j] (fragNs f.cls f.inh par body) vs1 (kids1 ++ [markerN x]) ∈ c1 ∧
      (∃ k as, T.elem k y (elN (wrapTag (fragNs f.cls f.inh par body))) as cs0' ∈ lay') ∧
      eraseL cs0' = domL x (kids0 ++ [markerN x]) ∧
      run (updL x.base p lay ts len).calls st len = some (st', (updL x.base p lay ts len).len) ∧
      (∃ as p', st' y = some ⟨.element (elN (wrapTag (fragNs f.cls f.inh par body))) as, cs1'.map T.at, some p'⟩ ∧
        ∀ i, getAttr i as = want x.base [("style", ofOpt x.base (styleText (wrapDecls x (fragNs f.cls f.inh par body) vs1)))] i) ∧
      LaysL x.base st' y cs1' ∧ eraseL cs1' = domL x (kids1 ++ [markerN x]) ∧
      ∀ sty, Follows (fragNs f.cls f.inh par body) vs0 sty →
        Follows (fragNs f.cls f.inh par body) vs1 (effect (some vs0) vs1 sty) := by
  obtain ⟨j, hj⟩ := wrapper_place x o' (f := f) (par := par) he hf hc
  obtain ⟨sc0, vs0, kids0, A0, B0, _, a2, a3, a4⟩ := hj h0
  obtain ⟨sc1, vs1, kids1, A1, B1, b1, b2, b3, b4⟩ := hj h1
  have m0 : NT.wrapper [.pos j] (fragNs f.cls f.inh par body) vs0 (kids0 ++ [markerN x]) ∈ c0 := by rw [a4]; simp
  have m1 : NT.wrapper [.pos j] (fragNs f.cls f.inh par body) vs1 (kids1 ++ [markerN x]) ∈ c1 := by rw [b4]; simp
  have g0 := hc0 _ m0
  have g1 := hc1 _ m1
  have hw : wrapName x (fragNs f.cls f.inh par body) = wrapTag (fragNs f.cls f.inh par body) := by
    cases fragNs f.cls f.inh par body <;> first | exact P.svg.1 | rfl
  simp only [domT, preK_dom, hw] at g0 g1
  obtain ⟨y, cs0', e1, e2⟩ := unerase _ g0
  obtain ⟨n, sc, q0⟩ := h.old
  obtain ⟨n', sc', q1⟩ := h.new
  obtain ⟨u1, u2, _⟩ := evX_nice x q0
  obtain ⟨w1, w2, w3⟩ := evX_nice x q1
  obtain ⟨cs1', r1, r2⟩ := kept_sub x K hl e1 g1 (keyEq_append x hP _ (by simp [ksEq])) p len
    (pair_erase x.base _ u1) (sepL_erase x.base _ u2) w1 w2
  obtain ⟨st', t1, t2⟩ := step_ref x.base hs h.mounted ts w3
  obtain ⟨⟨p', as0, t3, t5⟩, t4⟩ := lays_sub x r1 t2.lays
  refine ⟨sc0, sc1, vs0, vs1, kids0, kids1, j, y, st', cs0', cs1', a2, b2, a3, b3, b1, m0, m1, ⟨_, _, e1⟩, e2, t1,
    ⟨as0, p', t3, t5⟩, t4, r2, fun sty hs => ?_⟩
  exact effect_next _ (names_of x b2 hn) ((customVals_names x a2).trans (customVals_names x b2).symm) hs
where
  unerase {k : List (KS V)} {n : String} {as : List (String × V)} {cs : List (T V Unit)} :
      ∀ (l : List (T V Nat)), T.elem k () n as cs ∈ eraseL l → ∃ x cs', T.elem k x n as cs' ∈ l ∧ eraseL cs' = cs
    | [], h => by simp [eraseL] at h
    | t :: l, h => by
      simp only [eraseL, List.mem_cons] at h
      rcases h with h | h
      · cases t with
        | elem k' x n' as' cs' =>
          simp only [erase, T.elem.injEq] at h
          obtain ⟨rfl, _, rfl, rfl, rfl⟩ := h
          exact ⟨x, cs', List.mem_cons_self, rfl⟩
        | _ => simp [erase] at h
      · obtain ⟨x, cs', h, h2⟩ := unerase l h
        exact ⟨x, cs', List.mem_cons_of_mem _ h, h2⟩

/-- **The wrapper in the DOM** (css.custom-property.wrapper, css.custom-property.svg, css.custom-property.mathml): in
    every store `st` that has the trees `lay` of a component, so after its mount and after each update (`update_again`),
    let `body` be a fragment whose trees `c0` are in `lay` or are children of an element at any depth in it (`l`). An
    element `e` of it that renders a component and has a custom property attribute has an element `y` in the store: a
    `g` element in an SVG position and a `svelte-css-wrapper` element elsewhere, whose only attribute is the `style`
    with `display: contents` (not in SVG) and the custom properties, and whose children are the content of the
    component and a marker. The inline style that the first run of the effect gives it shows these values. -/
theorem wrapper_mounted (P : DomProg x) (h : Mounted x.base st p rc pre lay len) {l : List (T V Nat)}
    (hl : ∀ t ∈ l, Sub t lay) {o' : Own} {n0 : Nat} {f : FCtx} {par : PKind} {k0 : KS V} {body : List Node}
    {s0 : EScope V} {c0 : List (NT V)} (h0 : evFragN x n0 o' ⟨k0, f, par, s0, body⟩ = .ok c0) {P0 : List (KS V)}
    (hc0 : ∀ t ∈ c0, preK P0 (domT x t) ∈ eraseL l) {e : Element} (he : .element e ∈ body) (hf : isComp e = true)
    (hc : customs e.attributes ≠ []) (hn : ((customs e.attributes).map (·.1)).Nodup) :
    ∃ sc vs kids y as p' cs, fragSc x.base (f.resetC (fragNs f.cls f.inh par body)) s0 body = .ok sc ∧
      customVals x sc (customs e.attributes) = .ok vs ∧
      Content x (f.below (fragNs f.cls f.inh par body)) (fragNs f.cls f.inh par body) sc e kids ∧
      st y = some ⟨.element (elN (wrapTag (fragNs f.cls f.inh par body))) as, cs.map T.at, some p'⟩ ∧
      (∀ i, getAttr i as = want x.base [("style", ofOpt x.base (styleText (wrapDecls x (fragNs f.cls f.inh par body) vs)))] i) ∧
      LaysL x.base st y cs ∧ eraseL cs = domL x (kids ++ [markerN x]) ∧
      Follows (fragNs f.cls f.inh par body) vs (effect none vs (initStyle (fragNs f.cls f.inh par body))) := by
  obtain ⟨j, hj⟩ := wrapper_place x o' (f := f) (par := par) he hf hc
  obtain ⟨sc, vs, kids, A, B, a1, a2, a3, a4⟩ := hj h0
  have g0 := hc0 _ (show NT.wrapper [.pos j] (fragNs f.cls f.inh par body) vs (kids ++ [markerN x]) ∈ c0 by rw [a4]; simp)
  have hw : wrapName x (fragNs f.cls f.inh par body) = wrapTag (fragNs f.cls f.inh par body) := by
    cases fragNs f.cls f.inh par body <;> first | exact P.svg.1 | rfl
  simp only [domT, preK_dom, hw] at g0
  obtain ⟨y, cs, e1, e2⟩ := wrapper_update.unerase l g0
  obtain ⟨⟨p', as, t3, t5⟩, t4⟩ := lays_sub x (hl _ e1) h.lays
  exact ⟨sc, vs, kids, y, as, p', cs, a1, a2, a3, t3, t5, t4, e2, effect_first _ (names_of x a2 hn)⟩

/-- **Any number of updates** (css.custom-property.dynamic, css.custom-property.dynamic-component): after an update the
    new trees are mounted in the new store, so that `wrapper_update` applies to the next one, to the trees of any
    other scope. The first update is one from the state after the mount, for which `lay` is empty. -/
theorem update_again (P : DomProg x) (ho : o.rd = .dom) (hs : SameOK x.base)
    (h : Mounted x.base st p rc pre lay len) {n n' : Nat} {s1 s2 : EScope V} {d1 d2 : List (NT V)}
    (h1 : evFragN x n o (rootP o root s1) = .ok d1) (h2 : evFragN x n' o (rootP o root s2) = .ok d2) :
    ∃ st', run (updL x.base p lay (domL x d1) len).calls st len =
        some (st', (updL x.base p lay (domL x d1) len).len) ∧
      UpdateX x .dom o root st' p (updL x.base p lay (domL x d1) len).len rc pre
        (updL x.base p lay (domL x d1) len).lay (domL x d2) := by
  have r1 := dom_root x P ho h1
  obtain ⟨st', t1, t2⟩ := step_ref x.base hs h (domL x d1) (evX_nice x r1).2.2
  exact ⟨st', t1, t2, ⟨n, s1, by rw [erase_updL]; exact r1⟩, ⟨n', s2, dom_root x P ho h2⟩⟩

end upd

end SvelteElements.Pkg17Styling11
