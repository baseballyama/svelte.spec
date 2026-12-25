/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": what the hosted component sees of the
  props record that connectedCallback makes (sec-host-connected step 11):

  * `rest_sees`, `dollar_props_sees`, `dollar_rest_sees`, `identifier_sees` (ce.lifecycle.reserved):
    a rest element or an identifier of `$props()`, `$$props` and `$$restProps`, in every reachable
    state; `created_keys`: which props those are when the instance is created;
  * `children_passed`, `children_rendered`, `children_kept`, `children_truthy_kept`,
    `children_not_provided` (ce.slot.children).
-/
import SvelteElements.Pkg19CustomElements06Reqs

set_option linter.unusedSectionVars false

namespace SvelteElements.Pkg19CustomElements06

open Lean.Grind
open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteElements.Pkg19CustomElements03
open SvelteRender.Comp (CMap Tmpl Ev)

variable {K W F V : Type} [DecidableEq K] [Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
  [Std.IsLinearOrder F] [OrderedRing F] [DecidableEq F] [DecidableLT F]
  {C : Hosted K W F V} {O : Oracle V} {el : Nat} {outer : List (Option (CMap K W))}

/-! ## ce.lifecycle.reserved -/

theorem getAttr_map_val (n : String) : ∀ ps : List (String × HV V),
    getAttr n (ps.map fun p => (p.1, Entry.val p.2)) = (getAttr n ps).map Entry.val
  | [] => rfl
  | (a, v) :: ps => by
    simp only [List.map_cons, getAttr]
    split
    · rfl
    · exact getAttr_map_val n ps

/-- The entries of the props record of an instance under the names that are not reserved are the
    props of the instance. -/
theorem record_get {x : EHost K W F V} (hx : Inv C el outer x) {i : Inst (HV V)}
    (hi : x.p.h.inst = some i) (n : String) (hn : n ∉ reserved) :
    getAttr n x.record = (getAttr n i.props).map .val := by
  cases hl : x.live with
  | none => rw [(hx.hnone hl).1] at hi; cases hi
  | some l =>
    obtain ⟨j, sl, a, _, c, _⟩ := hx.hsome l hl
    rw [hi] at a; cases a
    unfold EHost.record
    rw [hl, hi]
    dsimp only
    rw [c]
    unfold recordOf
    simp only [reserved, List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hn
    simp only [List.foldl_cons, List.foldl_nil]
    rw [getAttr_setAttr_ne _ hn.2.2, getAttr_setAttr_ne _ hn.2.1, getAttr_setAttr_ne _ hn.1,
      getAttr_map_val]

theorem mem_names {W' : Type} (n : String) : ∀ r : List (String × W'), n ∈ r.map (·.1) ↔ (getAttr n r).isSome = true
  | [] => by simp [getAttr]
  | (a, v) :: r => by
    simp only [List.map_cons, List.mem_cons, getAttr]
    by_cases h : a = n
    · simp [h]
    · simp only [h, ↓reduceIte, ← mem_names n r]
      constructor
      · rintro (e | e)
        · exact absurd e.symm h
        · exact e
      · exact .inr

/-- What an object that hides `names`, among them the reserved names, shows of the props record:
    exactly the props of the instance under the other names, with their values. -/
theorem sees {x : EHost K W F V} (hx : Inv C el outer x) {i : Inst (HV V)}
    (hi : x.p.h.inst = some i) (names : List String) (hr : ∀ n ∈ reserved, n ∈ names) (n : String) :
    (n ∈ seeKeys names x.record ↔ n ∉ names ∧ (getAttr n i.props).isSome = true) ∧
      seeGet names x.record n = if n ∈ names then none else (getAttr n i.props).map .val := by
  by_cases h : n ∈ names
  · simp [seeKeys, seeGet, h]
  · have hn : n ∉ reserved := fun e => h (hr n e)
    have e := record_get hx hi n hn
    refine ⟨?_, ?_⟩
    · unfold seeKeys
      rw [List.mem_filter, mem_names, e]
      simp [h]
    · unfold seeGet
      simp [h, e]

/-- ce.lifecycle.reserved: in every reachable state with an instance, the object of a rest element of
    `$props()` next to the props `named` has exactly the props of the instance that are neither
    declared next to it nor reserved, with their values: never the slots, the host or the
    component events, whatever name is read. -/
theorem rest_sees {x : EHost K W F V} (hr : Reached C O el outer x) {i : Inst (HV V)}
    (hi : x.p.h.inst = some i) (named : List String) (n : String) :
    (n ∈ seeKeys (restHides named) x.record ↔ n ∉ named ∧ n ∉ reserved ∧ (getAttr n i.props).isSome = true) ∧
      (∀ e, seeGet (restHides named) x.record n = some e → ∃ v, e = .val v ∧ getAttr n i.props = some v) := by
  have hx := inv_reached hr
  obtain ⟨a, b⟩ := sees hx hi (restHides named) (fun n h => List.mem_append_right _ h) n
  refine ⟨by rw [a]; simp [restHides, and_assoc], ?_⟩
  intro e he
  rw [b] at he
  split at he
  · cases he
  · obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.mp he
    exact ⟨v, h2.symm, h1⟩

/-- ce.lifecycle.reserved for `let props = $props()`. -/
theorem identifier_sees {x : EHost K W F V} (hr : Reached C O el outer x) {i : Inst (HV V)}
    (hi : x.p.h.inst = some i) (n : String) :
    n ∈ seeKeys (restHides []) x.record ↔ n ∉ reserved ∧ (getAttr n i.props).isSome = true := by
  rw [(rest_sees hr hi [] n).1]; simp

/-- ce.lifecycle.reserved for legacy mode: `$$props` has exactly the props of the instance without
    `children` and without the reserved entries. -/
theorem dollar_props_sees {x : EHost K W F V} (hr : Reached C O el outer x) {i : Inst (HV V)}
    (hi : x.p.h.inst = some i) (n : String) :
    (n ∈ seeKeys dollarHides x.record ↔ n ≠ "children" ∧ n ∉ reserved ∧ (getAttr n i.props).isSome = true) ∧
      (∀ e, seeGet dollarHides x.record n = some e → ∃ v, e = .val v ∧ getAttr n i.props = some v) := by
  have hx := inv_reached hr
  obtain ⟨a, b⟩ := sees hx hi dollarHides (fun n h => List.mem_cons_of_mem _ h) n
  refine ⟨by rw [a]; simp [dollarHides, and_assoc], ?_⟩
  intro e he
  rw [b] at he
  split at he
  · cases he
  · obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.mp he
    exact ⟨v, h2.symm, h1⟩

/-- ce.lifecycle.reserved for `$$restProps` with the declared props `named`. -/
theorem dollar_rest_sees {x : EHost K W F V} (hr : Reached C O el outer x) {i : Inst (HV V)}
    (hi : x.p.h.inst = some i) (named : List String) (n : String) :
    (n ∈ seeKeys (dollarRestHides named) x.record ↔
        n ∉ named ∧ n ≠ "children" ∧ n ∉ reserved ∧ (getAttr n i.props).isSome = true) ∧
      (∀ e, seeGet (dollarRestHides named) x.record n = some e → ∃ v, e = .val v ∧ getAttr n i.props = some v) := by
  have hx := inv_reached hr
  obtain ⟨a, b⟩ := sees hx hi (dollarRestHides named)
    (fun n h => List.mem_append_right _ (List.mem_cons_of_mem _ h)) n
  refine ⟨by rw [a]; simp [dollarRestHides, dollarHides, and_assoc], ?_⟩
  intro e he
  rw [b] at he
  split at he
  · cases he
  · obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.mp he
    exact ⟨v, h2.symm, h1⟩

/-! ### The props of a new instance -/

theorem initialDataL_keys (P : PComp V) (O : Oracle V) {n : String} {as : List (String × String)}
    {ds ds' : List (String × V)} (h : initialDataL P O as ds = .ok ds') :
    (getAttr n ds').isSome = true ↔ (getAttr n ds).isSome = true ∨ ∃ a ∈ as, propNameL P.low P.defs a.1 = n := by
  cases hd : getAttr n ds with
  | some v => rw [initialDataL_keeps P O n v as ds ds' h hd]; simp
  | none =>
    have := initialDataL_first P O n as ds ds' h hd
    split at this
    · rename_i p hp
      obtain ⟨v, _, hv⟩ := this
      rw [hv]
      have h1 := List.mem_of_find?_eq_some hp
      have h2 := List.find?_some hp
      simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, false_or, true_iff]
      exact ⟨p, h1, by simpa using h2⟩
    · rename_i hp
      rw [this]
      simp only [Option.isSome_none, Bool.false_eq_true, false_or, false_iff, _root_.not_exists, _root_.not_and]
      intro a ha e
      have := List.find?_eq_none.mp hp a ha
      exact this (by simpa using e)

theorem adopt_keys (O : Oracle V) (n : String) : ∀ (ds : List PropDef) (h : Host V),
    (getAttr n (adopt O ds h).data).isSome = true ↔ (getAttr n h.data).isSome = true ∨
      ((∃ d ∈ ds, d.name = n) ∧ ∃ v, getAttr n h.own = some v ∧ O.isUndefined v = false)
  | [], h => by simp [adopt]
  | d :: ds, h => by
    by_cases hd : (getAttr n h.data).isSome = true
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hd
      simp [(adopt_keeps O n (d :: ds) h v hv).1, hv]
    · have hn : getAttr n h.data = none := by simpa using hd
      by_cases e : d.name = n
      · subst e
        unfold adopt
        rw [hn]
        cases ho : getAttr d.name h.own with
        | none =>
          dsimp only
          rw [adopt_keys O _ ds h, hn, ho]; simp
        | some v =>
          dsimp only
          cases hu : O.isUndefined v with
          | true =>
            simp only [↓reduceIte]
            rw [adopt_keys O _ ds h, hn, ho]; simp [hu]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [(adopt_keeps O d.name ds { h with data := setAttr d.name v h.data, own := remAttr d.name h.own } v
              (getAttr_setAttr_same _ _ _)).1]
            simp [hu]
      · have key : ∀ h' : Host V, getAttr n h'.data = none → getAttr n h'.own = getAttr n h.own →
            ((getAttr n (adopt O ds h').data).isSome = true ↔ (getAttr n h.data).isSome = true ∨
              ((∃ d' ∈ d :: ds, d'.name = n) ∧ ∃ v, getAttr n h.own = some v ∧ O.isUndefined v = false)) := by
          intro h' h1 h2
          rw [adopt_keys O n ds h', h1, h2, hn]
          simp [e]
        unfold adopt
        split
        · rename_i v _ _
          split
          · exact key h hn rfl
          · exact key _ ((getAttr_setAttr_ne _ (Ne.symm e) _).trans hn) (getAttr_remAttr_ne (Ne.symm e) _)
        · exact key h hn rfl

/-- The props record that a creation gives the instance: the props `r`, as made of the stored data
    `d` (sec-host-connected steps 8 to 11). -/
theorem create_props {x y : EHost K W F V} (hc : x.p.h.connected = true)
    (hi : x.p.h.inst = none) (h : createE C O x = .ok y) {i : Inst (HV V)} (hy : y.p.h.inst = some i) :
    ∃ hd, dataStep C O (withData x.p (slotsStep C x).2) = .ok hd ∧
      y.p.bound = boundAt C.P hd.data ∧
      initRecord C.P (liftO O) y.p.bound hd.data = .ok i.props ∧
      i = Inst.mk' (instComp C.P y.p.bound) (liftO O) x.p.h.nextGen i.props ∧
      reflectL (instComp C.P y.p.bound) (liftO O) (cur (instComp C.P y.p.bound) (liftO O) i) C.P.defs
        x.p.h.attrs hd.data = .ok (y.p.h.attrs, y.p.h.data) := by
  obtain ⟨hd, ms, mo, p, h1, _, hp, rfl⟩ := create_made hc hi h (by rw [hy]; rfl)
  have hev : ∀ (t : Target) (g : Nat) (v : EHost K W F V), (insertAt t g v).p = v.p := by
    intro t g v; cases t <;> rfl
  rw [hev] at hy ⊢
  obtain ⟨ds, r, h', a1, a2, a3, a4, a5, _, _, _, a8⟩ :=
    Pkg19CustomElements04.create_any C.P (liftO O) (withData x.p (slotsStep C x).2) p hi hc hp
  have e : h' = hd := by
    unfold dataStep at h1
    obtain ⟨ds', b1, b2⟩ := except_bind_ok h1
    rw [show initialDataL C.P (liftO O) (withData x.p (slotsStep C x).2).h.attrs
      (withData x.p (slotsStep C x).2).h.data = .ok ds from a1] at b1
    cases b1
    simp only [pure, Except.pure, Except.ok.injEq] at b2
    rw [a2, b2]
  subst e
  have hy' : some (Inst.mk' (instComp C.P p.bound) (liftO O) x.p.h.nextGen r) = some i := a5.symm.trans hy
  cases hy'
  exact ⟨h', h1, a3, a4, rfl, a8⟩

/-- When step 7 stores the slot snippet (sec-host-connected step 7.a, ce.slot.children): the host has
    a child node for the default slot, the template has a default `slot` element, and no truthy
    `children` value is stored. -/
def Provided (C : Hosted K W F V) (x : EHost K W F V) : Prop :=
  "default" ∈ (slotEls C.body).map SlotEl.name ∧ (∃ c ∈ lights x.kids, c.slotName = "default") ∧
    ∀ v, getAttr "children" x.p.h.data = some v → (childrenOf C.truthy v).truthy = false

theorem childrenOf_slot {t : V → Bool} {v : HV V} (h : childrenOf t v = .slotSnippet) : ∃ n, v = .slot n := by
  cases v with
  | js v => cases h
  | slot n => exact ⟨n, rfl⟩

/-- Step 7: the slot snippet is stored under `children` when it is provided; else [[Data]] keeps what
    it has, or its slot snippet again. -/
theorem slotsStep_data {x : EHost K W F V} :
    (Provided C x → (slotsStep C x).2 = setAttr "children" (.slot "default") x.p.h.data) ∧
      (¬ Provided C x → (∀ n, getAttr "children" x.p.h.data = some (.slot n) → n = "default") →
        ∀ m, getAttr m (slotsStep C x).2 = getAttr m x.p.h.data) := by
  have e := slot_children (slotEls C.body) (lights x.kids)
    ((getAttr "children" x.p.h.data).map (childrenOf C.truthy))
  have hp : Provided C x ↔ "default" ∈ (slotEls C.body).map SlotEl.name ∧
      (∃ c ∈ lights x.kids, c.slotName = "default") ∧
      (((getAttr "children" x.p.h.data).map (childrenOf C.truthy)).map ChildrenVal.truthy).getD false = false := by
    unfold Provided
    cases getAttr "children" x.p.h.data <;> simp
  constructor
  · intro h
    rw [ite_eq_left (hp.mp h)] at e
    unfold slotsStep
    dsimp only
    rw [ite_eq_left e]
  · intro h hs m
    rw [ite_eq_right (fun q => h (hp.mpr q))] at e
    unfold slotsStep
    dsimp only
    split
    · rename_i hsl
      rw [e] at hsl
      obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.mp hsl
      obtain ⟨n, rfl⟩ := childrenOf_slot h2
      have := hs n h1
      subst this
      by_cases hm : m = "children"
      · subst hm; rw [getAttr_setAttr_same, h1]
      · rw [getAttr_setAttr_ne _ hm]
    · rfl

/-- ce.lifecycle.reserved: the names of the props that a new instance has, which are the ones that
    the objects of `rest_sees`, `identifier_sees`, `dollar_props_sees` and `dollar_rest_sees` show
    besides the names they hide: those of the attributes of the element (ce.lifecycle.attributes),
    those of the stored prop values, those of own properties set before the upgrade
    (ce.lifecycle.upgrade), and `children` when the slot snippet is provided. -/
theorem created_keys {x y : EHost K W F V} (hc : x.p.h.connected = true)
    (hi : x.p.h.inst = none) (h : createE C O x = .ok y) {i : Inst (HV V)} (hy : y.p.h.inst = some i)
    (hs : ∀ n, getAttr "children" x.p.h.data = some (.slot n) → n = "default") (n : String) :
    (getAttr n i.props).isSome = true ↔
      (∃ a ∈ x.p.h.attrs, propNameL C.P.low C.P.defs a.1 = n) ∨ (getAttr n x.p.h.data).isSome = true ∨
        ((∃ d ∈ C.P.defs, d.name = n) ∧ ∃ v, getAttr n x.p.h.own = some v ∧ (liftO O).isUndefined v = false) ∨
        (n = "children" ∧ Provided C x) := by
  obtain ⟨hd, h1, _, h3, _⟩ := create_props hc hi h hy
  rw [(initRecord_spec C.P (liftO O) n _ _ _ h3).2]
  unfold dataStep at h1
  obtain ⟨ds, b1, b2⟩ := except_bind_ok h1
  simp only [pure, Except.pure, Except.ok.injEq] at b2
  subst b2
  rw [adopt_keys, initialDataL_keys C.P (liftO O) b1]
  have hdata : (getAttr n (slotsStep C x).2).isSome = true ↔ (getAttr n x.p.h.data).isSome = true ∨
      (n = "children" ∧ Provided C x) := by
    obtain ⟨g1, g2⟩ := slotsStep_data (C := C) (x := x)
    by_cases hp : Provided C x
    · rw [g1 hp]
      by_cases hn : n = "children"
      · subst hn; rw [getAttr_setAttr_same]; simp [hp]
      · rw [getAttr_setAttr_ne _ hn]; simp [hn]
    · rw [g2 hp hs]; simp [hp]
  show (((getAttr n (slotsStep C x).2).isSome = true ∨ _) ∨ _) ↔ _
  rw [hdata]
  constructor
  · rintro (((a | a) | a) | a)
    · exact .inr (.inl a)
    · exact .inr (.inr (.inr a))
    · exact .inl a
    · exact .inr (.inr (.inl a))
  · rintro (a | a | a | a)
    · exact .inl (.inr a)
    · exact .inl (.inl (.inl a))
    · exact .inr a
    · exact .inl (.inl (.inr a))

/-! ## ce.slot.children -/

/-- A slot snippet that [[Data]] has after step 7 is the `children` prop of the new instance and stays
    stored. -/
theorem slot_reaches {x y : EHost K W F V} (hc : x.p.h.connected = true)
    (hi : x.p.h.inst = none) (h : createE C O x = .ok y) {i : Inst (HV V)} (hy : y.p.h.inst = some i)
    (hd : getAttr "children" (slotsStep C x).2 = some (.slot "default")) :
    getAttr "children" i.props = some (.slot "default") ∧
      cur (instComp C.P y.p.bound) (liftO O) i "children" = .slot "default" ∧
      getAttr "children" i.shown = some (.slot "default") ∧
      getAttr "children" y.p.h.data = some (.slot "default") := by
  obtain ⟨hd', h1, _, h3, h4, h5⟩ := create_props hc hi h hy
  unfold dataStep at h1
  obtain ⟨ds, b1, b2⟩ := except_bind_ok h1
  simp only [pure, Except.pure, Except.ok.injEq] at b2
  have e1 : getAttr "children" hd'.data = some (.slot "default") := by
    rw [← b2]
    exact (adopt_keeps (liftO O) "children" C.P.defs _ _
      (initialDataL_keeps C.P (liftO O) "children" _ _ _ _ b1 hd)).1
  have e2 := (initRecord_spec C.P (liftO O) "children" _ _ _ h3).1 (.slot "default") rfl e1
  have e3 : cur (instComp C.P y.p.bound) (liftO O) i "children" = .slot "default" := by
    rw [h4, cur_mk']; exact instGet_some _ _ _ _ _ e2 rfl
  refine ⟨e2, e3, ?_, ?_⟩
  · have hs := shown_mk' (instComp C.P y.p.bound) (liftO O) x.p.h.nextGen i.props "children"
    rw [← h4] at hs
    by_cases hdc : "children" ∈ (instComp C.P y.p.bound).declared
    · rw [hs.1 hdc]; exact congrArg some (instGet_some _ _ _ _ _ e2 rfl)
    · rw [hs.2 hdc]; exact e2
  · rcases reflectL_data_or _ _ _ "children" _ _ _ _ _ h5 with r | r
    · rw [r, e1]
    · rw [r, e3]

/-- ce.slot.children: when the instance is created while the host has a child node for the default
    slot, the template has a default `slot` element and no truthy `children` value is stored, the
    instance has the slot snippet as its `children` prop, instead of a falsy stored value, a declared
    `children` prop has it as its value, and it is stored for later creations. -/
theorem children_passed {x y : EHost K W F V} (hc : x.p.h.connected = true)
    (hi : x.p.h.inst = none) (h : createE C O x = .ok y) {i : Inst (HV V)} (hy : y.p.h.inst = some i)
    (hp : Provided C x) :
    getAttr "children" i.props = some (.slot "default") ∧
      cur (instComp C.P y.p.bound) (liftO O) i "children" = .slot "default" ∧
      getAttr "children" y.p.h.data = some (.slot "default") := by
  have := slot_reaches hc hi h hy
    (by rw [slotsStep_data.1 hp]; exact getAttr_setAttr_same _ _ _)
  exact ⟨this.1, this.2.1, this.2.2.2⟩

/-- ce.slot.children, later connections: once a slot snippet is stored, an instance created on a later
    connection has it as its `children` prop, whatever child nodes the host has then, and it stays
    stored. -/
theorem children_kept {x y : EHost K W F V} (hc : x.p.h.connected = true)
    (hi : x.p.h.inst = none) (h : createE C O x = .ok y) {i : Inst (HV V)} (hy : y.p.h.inst = some i)
    (hs : getAttr "children" x.p.h.data = some (.slot "default")) :
    getAttr "children" i.props = some (.slot "default") ∧
      cur (instComp C.P y.p.bound) (liftO O) i "children" = .slot "default" ∧
      getAttr "children" y.p.h.data = some (.slot "default") := by
  have hn : ¬ Provided C x := by
    intro ⟨_, _, h3⟩
    have := h3 _ hs; cases this
  have := slot_reaches hc hi h hy
    (by rw [slotsStep_data.2 hn (fun n e => by rw [hs] at e; cases e; rfl)]; exact hs)
  exact ⟨this.1, this.2.1, this.2.2.2⟩

/-- ce.slot.children: `{@render children?.()}` in the template of an instance that has the slot
    snippet renders an empty native `slot` element without a name, with and without a shadow
    root. -/
theorem children_rendered {x y : EHost K W F V} (hc : x.p.h.connected = true)
    (hi : x.p.h.inst = none) (h : createE C O x = .ok y) {i : Inst (HV V)} (hy : y.p.h.inst = some i)
    (hp : Provided C x ∨ getAttr "children" x.p.h.data = some (.slot "default")) (shadow : Bool)
    (sl : List (String × SlotVal)) :
    itemOut C shadow sl i.shown .children = [.slot none []] ∧
      (Item.children ∈ C.body → SlotOut.slot none [] ∈ y.rendered C) := by
  have hd : getAttr "children" (slotsStep C x).2 = some (.slot "default") := by
    by_cases hp' : Provided C x
    · rw [slotsStep_data.1 hp']; exact getAttr_setAttr_same _ _ _
    · have hs := hp.resolve_left hp'
      rw [slotsStep_data.2 hp' (fun n e => by rw [hs] at e; cases e; rfl)]; exact hs
  have hsh := (slot_reaches hc hi h hy hd).2.2.1
  have e : ∀ (b : Bool) sl, itemOut C b sl i.shown .children = [.slot none []] := by
    intro b sl
    show ((getAttr "children" i.shown).map (renderVal C.snip)).getD [] = _
    rw [hsh]; rfl
  refine ⟨e _ _, fun hm => ?_⟩
  unfold EHost.rendered
  rw [hy]
  exact List.mem_flatMap.mpr ⟨_, hm, by rw [e]; simp⟩

/-- ce.slot.children, the other direction: when the conditions do not hold and nothing else gives a
    `children` prop (no stored value, no attribute of that prop name, no own property from before the
    upgrade), the instance has no `children` prop. So without a child node for the default slot, or
    without a default `slot` element in the template, no snippet is passed. -/
theorem children_not_provided {x y : EHost K W F V} (hc : x.p.h.connected = true)
    (hi : x.p.h.inst = none) (h : createE C O x = .ok y) {i : Inst (HV V)} (hy : y.p.h.inst = some i)
    (hp : ¬ Provided C x) (hs : getAttr "children" x.p.h.data = none)
    (ha : ∀ a ∈ x.p.h.attrs, propNameL C.P.low C.P.defs a.1 ≠ "children")
    (ho : getAttr "children" x.p.h.own = none) : getAttr "children" i.props = none := by
  have := created_keys hc hi h hy (fun n e => by rw [hs] at e; cases e) "children"
  rw [hs, ho] at this
  cases hg : getAttr "children" i.props with
  | none => rfl
  | some v =>
    rw [hg] at this
    rcases this.mp rfl with ⟨a, h1, h2⟩ | h1 | ⟨_, v, h1, _⟩ | ⟨_, h1⟩
    · exact absurd h2 (ha a h1)
    · cases h1
    · cases h1
    · exact absurd h1 hp

/-- ce.slot.children: a truthy `children` value that is stored is passed as it is, whatever child nodes
    the host has. -/
theorem children_truthy_kept {x y : EHost K W F V} (hc : x.p.h.connected = true)
    (hi : x.p.h.inst = none) (h : createE C O x = .ok y) {i : Inst (HV V)} (hy : y.p.h.inst = some i)
    {v : V} (hs : getAttr "children" x.p.h.data = some (.js v)) (ht : C.truthy v = true)
    (hu : O.isUndefined v = false) : getAttr "children" i.props = some (.js v) := by
  obtain ⟨hd', h1, _, h3, _⟩ := create_props hc hi h hy
  have hn : ¬ Provided C x := by
    intro ⟨_, _, q⟩
    have := q _ hs
    rw [show (childrenOf C.truthy (.js v)).truthy = C.truthy v from rfl, ht] at this; cases this
  unfold dataStep at h1
  obtain ⟨ds, b1, b2⟩ := except_bind_ok h1
  simp only [pure, Except.pure, Except.ok.injEq] at b2
  have e1 : getAttr "children" hd'.data = some (.js v) := by
    rw [← b2]
    refine (adopt_keeps (liftO O) "children" C.P.defs _ _
      (initialDataL_keeps C.P (liftO O) "children" _ _ _ _ b1 ?_)).1
    exact (slotsStep_data.2 hn (fun n e => by rw [hs] at e; cases e) "children").trans hs
  exact (initRecord_spec C.P (liftO O) "children" _ _ _ h3).1 _ hu e1

end SvelteElements.Pkg19CustomElements06
