/-
  Annex D.12 (SvelteElements), package "19-custom-elements-04": instances of a custom element host
  under one operation: the evaluation of the deriveds of the declared props, a write to the props
  record, a local assignment, and a flush with its reflect effect. The programs are in
  `Pkg19CustomElements04Inv.lean`.
-/
import SvelteElements.Pkg19CustomElements04

namespace SvelteElements.Pkg19CustomElements04

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Pkg19CustomElements03

variable {V : Type}

/-- The equality of the derived of a prop (IsStrictlyEqual, SafeEquals in legacy mode) is
    transitive (sec-strictequals, sec-safeequals). It is not reflexive (NaN). -/
def SameTrans (O : Oracle V) : Prop :=
  ∀ a b c, O.sameValue a b = true → O.sameValue b c = true → O.sameValue a c = true

/-- The same value, or values that the equality of the derived does not distinguish. -/
def Same (O : Oracle V) (a b : V) : Prop := a = b ∨ O.sameValue a b = true

theorem Same.trans {O : Oracle V} (T : SameTrans O) {a b c : V} (h1 : Same O a b)
    (h2 : Same O b c) : Same O a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact .inr h1
    · exact .inr (T _ _ _ h1 h2)

/-! ## The invariant of an instance -/

/-- What holds of an instance between two operations: the derived of every declared prop holds a
    value (`cached`); while the reflect effect has nothing to do, the derived of a reflected prop holds
    the value that the DOM shows (`held`); while no undeclared entry of the props record has changed,
    the DOM shows the undeclared entries of the record (`rest`) (sec-createreflecteffect step 1,
    sec-flush). -/
structure InstOk (C : CE.Comp V) (O : Oracle V) (i : Inst V) : Prop where
  cached : ∀ n ∈ C.declared, ∃ c, getAttr n i.cache = some c
  held : i.changed = false → ∀ n ∈ C.declared, C.reflectsName n = true →
    ∀ c, getAttr n i.cache = some c → ∃ w, getAttr n i.shown = some w ∧ Same O w c
  rest : i.restChanged = false → ∀ n, n ∉ C.declared →
    Agree O ((getAttr n i.shown).getD O.undefined) ((getAttr n i.props).getD O.undefined)

/-- Nothing is pending for the instance: every derived is up to date, neither the reflect effect nor
    the effects that show the undeclared props have to run, and the DOM shows the value of every
    declared prop. -/
structure Clean (C : CE.Comp V) (O : Oracle V) (i : Inst V) : Prop where
  fresh : ∀ n ∈ C.declared, i.stale.contains n = false
  changed : i.changed = false
  rest : i.restChanged = false
  shown : ∀ n ∈ C.declared, getAttr n i.shown = some (cur C O i n)

theorem evalProp_cache_ne (C : CE.Comp V) (O : Oracle V) (i : Inst V) (n m : String) (h : m ≠ n) :
    getAttr m (evalProp C O i n).cache = getAttr m i.cache ∧
      (evalProp C O i n).stale.contains m = i.stale.contains m := by
  unfold evalProp
  split
  · refine ⟨getAttr_setAttr_ne _ h _, ?_⟩
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_filter]
    simp [h]
  · exact ⟨rfl, rfl⟩

theorem ok_evalProp (C : CE.Comp V) (O : Oracle V) (T : SameTrans O) (i : Inst V) (n : String)
    (h : InstOk C O i) : InstOk C O (evalProp C O i n) := by
  obtain ⟨p1, p2, _, p4⟩ := evalProp_props C O i n
  refine ⟨fun m hm => ?_, fun hc m hm hr c hmc => ?_, fun hr m hm => ?_⟩
  · by_cases e : m = n
    · subst e
      unfold evalProp
      split
      · exact ⟨_, getAttr_setAttr_same _ _ _⟩
      · exact h.cached m hm
    · rw [(evalProp_cache_ne C O i n m e).1]; exact h.cached m hm
  · rw [p2]
    by_cases e : m = n
    · subst e
      unfold evalProp at hc hmc
      split at hc
      · rename_i hs
        simp only [hs, ↓reduceIte] at hmc
        rw [getAttr_setAttr_same] at hmc
        cases hmc
        obtain ⟨o, ho⟩ := h.cached m hm
        rw [ho] at hc
        simp only [hr, Bool.and_true, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at hc
        obtain ⟨w, hw, hs'⟩ := h.held hc.1 m hm hr o ho
        exact ⟨w, hw, hs'.trans T (.inr hc.2)⟩
      · rename_i hs
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hmc
        exact h.held hc m hm hr c hmc
    · rw [(evalProp_cache_ne C O i n m e).1] at hmc
      refine h.held ?_ m hm hr c hmc
      cases hx : i.changed with
      | false => rfl
      | true => rw [evalProp_changed C O i n hx] at hc; cases hc
  · rw [p4] at hr; rw [p1, p2]; exact h.rest hr m hm

theorem ok_evalAll (C : CE.Comp V) (O : Oracle V) (T : SameTrans O) :
    ∀ (ns : List String) (i : Inst V), InstOk C O i → InstOk C O (evalAll C O i ns)
  | [], _, h => h
  | n :: ns, i, h => ok_evalAll C O T ns _ (ok_evalProp C O T i n h)

theorem clean_evalProp (C : CE.Comp V) (O : Oracle V) (i : Inst V) (n : String)
    (hn : n ∈ C.declared) (h : Clean C O i) : evalProp C O i n = i := by
  unfold evalProp
  rw [h.fresh n hn]
  simp

theorem evalAll_fresh (C : CE.Comp V) (O : Oracle V) :
    ∀ (ns : List String) (i : Inst V) (m : String),
      (m ∈ ns ∨ i.stale.contains m = false) → (evalAll C O i ns).stale.contains m = false
  | [], _, _, h => h.elim (fun h => by simp at h) id
  | n :: ns, i, m, h => by
    refine evalAll_fresh C O ns _ m ?_
    by_cases e : m = n
    · subst e; exact .inr (evalProp_fresh C O i m)
    · rw [(evalProp_cache_ne C O i n m e).2]
      rcases h with h | h
      · exact .inl (List.mem_of_ne_of_mem e h)
      · exact .inr h

theorem cache_eq_cur (C : CE.Comp V) (O : Oracle V) (i : Inst V) (n : String) (c : V)
    (hf : i.stale.contains n = false) (hc : getAttr n i.cache = some c) : cur C O i n = c := by
  unfold cur; rw [hf, hc]; rfl

/-! ## When the reflect effect runs -/

/-- The value of a reflected declared prop that is out of date is not equal to the one its derived
    holds: the evaluation is a change, and the reflect effect runs (sec-createreflecteffect step 1). -/
theorem due_of_stale (C : CE.Comp V) (O : Oracle V) (n : String) (hr : C.reflectsName n = true)
    (c : V) : ∀ (ns : List String) (i : Inst V), n ∈ ns → i.stale.contains n = true →
      getAttr n i.cache = some c → O.sameValue c (instGet C O i.props n) = false →
      (evalAll C O i ns).changed = true
  | [], _, h, _, _, _ => by simp at h
  | m :: ns, i, h, hs, hc, hv => by
    by_cases e : n = m
    · subst e
      refine evalAll_changed C O ns _ ?_
      unfold evalProp
      rw [ite_eq_left hs]
      simp [hc, hv, hr]
    · obtain ⟨e1, e2⟩ := evalProp_cache_ne C O i m n e
      exact due_of_stale C O n hr c ns (evalProp C O i m) (List.mem_of_ne_of_mem e h) (e2.trans hs)
        (e1.trans hc) (by rw [(evalProp_props C O i m).1]; exact hv)

/-- When every reflected prop that is out of date evaluates to a value equal to the one its derived
    holds, the reflect effect does not run (sec-createreflecteffect step 1). -/
theorem not_due (C : CE.Comp V) (O : Oracle V) :
    ∀ (ns : List String) (i : Inst V), i.changed = false →
      (∀ m, i.stale.contains m = true → C.reflectsName m = true →
        ∃ c, getAttr m i.cache = some c ∧ O.sameValue c (instGet C O i.props m) = true) →
      (evalAll C O i ns).changed = false
  | [], _, h, _ => h
  | n :: ns, i, h, hs => by
    refine not_due C O ns (evalProp C O i n) ?_ fun m hm hr => ?_
    · unfold evalProp
      split
      · rename_i hn
        cases hr : C.reflectsName n with
        | false => simp [h]
        | true =>
          obtain ⟨c, hc, hv⟩ := hs n hn hr
          simp [h, hc, hv]
      · exact h
    · by_cases e : m = n
      · subst e; rw [evalProp_fresh] at hm; cases hm
      · obtain ⟨e1, e2⟩ := evalProp_cache_ne C O i n m e
        rw [e2] at hm
        obtain ⟨c, hc, hv⟩ := hs m hm hr
        exact ⟨c, e1.trans hc, by rw [(evalProp_props C O i n).1]; exact hv⟩

/-! ## A flush -/

/-- The instance after a flush (sec-flush): nothing is pending for it, its props record, its
    generation and the values of its props are those before. -/
theorem flush_inst (C : CE.Comp V) (O : Oracle V) (T : SameTrans O) (h h' : Host V) (i : Inst V)
    (hi : h.inst = some i) (hok : InstOk C O i) (hf : CE.flush C O h = .ok h') :
    ∃ i', h'.inst = some i' ∧ i'.props = i.props ∧ i'.gen = i.gen ∧
      (∀ n, cur C O i' n = cur C O i n) ∧ i'.shown = snapshot C O i ∧ Clean C O i' ∧ InstOk C O i' := by
  obtain ⟨_, ⟨i', z1, z2, z3, z4, z5⟩, _⟩ := flush_reflects C O h h' i hi hf
  refine ⟨i', z1, z2, z4, z5, z3, ?_⟩
  obtain ⟨_, _, _, _, _⟩ := evalAll_spec C O C.declared i
  -- the instance that the flush leaves
  have key : i'.changed = false ∧ i'.restChanged = false ∧
      (∀ n ∈ C.declared, i'.stale.contains n = false) ∧
      ∀ n ∈ C.declared, ∃ c, getAttr n i'.cache = some c := by
    have hk := ok_evalAll C O T C.declared i hok
    unfold CE.flush at hf
    rw [hi] at hf
    simp only at hf
    split at hf
    · have hr := reflect_inst_eq C O _ h' _ rfl hf
      rw [z1] at hr
      cases hr
      refine ⟨rfl, ?_, fun n hn => ?_, fun n hn => ?_⟩
      · exact (evalAll_spec C O _ _).2.2.2.1
      · exact evalAll_fresh C O _ _ n (.inr (evalAll_fresh C O C.declared i n (.inl hn)))
      · have : ∀ (ns : List String) (j : Inst V), (∃ c, getAttr n j.cache = some c) →
            ∃ c, getAttr n (evalAll C O j ns).cache = some c := by
          intro ns
          induction ns with
          | nil => exact fun _ h => h
          | cons m ns ih =>
            intro j hj
            refine ih _ ?_
            by_cases e : n = m
            · subst e
              unfold evalProp
              split
              · exact ⟨_, getAttr_setAttr_same _ _ _⟩
              · exact hj
            · rw [(evalProp_cache_ne C O j m n e).1]; exact hj
        exact this _ _ (hk.cached n hn)
    · rename_i hd
      simp only [pure, Except.pure, Except.ok.injEq] at hf
      rw [← hf] at z1
      cases z1
      exact ⟨by simpa using hd, rfl, fun n hn => evalAll_fresh C O C.declared i n (.inl hn),
        hk.cached⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  have hsh : ∀ n ∈ C.declared, getAttr n i'.shown = some (cur C O i' n) := fun n hn => by
    rw [z3, z5]; exact snapshot_declared C O i n hn
  refine ⟨⟨k3, k1, k2, hsh⟩, ⟨k4, fun _ n hn _ c hc => ⟨_, hsh n hn, .inl ?_⟩, fun _ n hn => ?_⟩⟩
  · exact cache_eq_cur C O i' n c (k3 n hn) hc
  · rw [z3, z2, snapshot_undeclared C O i n hn]
    cases hr : i.restChanged with
    | true => exact .inl rfl
    | false => exact hok.rest hr n hn

/-- A flush that runs the reflect effect writes the attribute of every reflected declared prop and
    stores its value (sec-createreflecteffect step b); any other flush leaves the attributes and
    [[Data]] as they are. -/
theorem flush_attrs (C : CE.Comp V) (O : Oracle V) (h h' : Host V) (i : Inst V)
    (hi : h.inst = some i) (hf : CE.flush C O h = .ok h') :
    ((evalAll C O i C.declared).changed = true →
      ((C.defs.filter C.reflects).map PropDef.observed).Nodup →
      ((C.defs.filter C.reflects).map PropDef.name).Nodup →
      ∀ d ∈ C.defs, C.reflects d = true → toAttr O d (cur C O i d.name) = .ok (getAttr d.observed h'.attrs) ∧
        getAttr d.name h'.data = some (cur C O i d.name)) ∧
    ((evalAll C O i C.declared).changed = false → h'.attrs = h.attrs ∧ h'.data = h.data) := by
  obtain ⟨_, _, h1, h2⟩ := flush_reflects C O h h' i hi hf
  refine ⟨fun hc hn1 hn2 d hd hr => ?_, h2⟩
  obtain ⟨a, a1, a2, a3⟩ := reflect_sound C O _ h' _ rfl (h1 hc) hn1 hn2 d hd hr
  have e : cur C O { evalAll C O i C.declared with
      shown := snapshot C O (evalAll C O i C.declared), restChanged := false } d.name =
      cur C O i d.name := (evalAll_spec C O C.declared i).2.2.2.2 d.name
  rw [e] at a1 a3
  exact ⟨by rw [a2]; exact a1, a3⟩

/-! ## Writes -/

/-- SetInstanceProp (sec-setinstanceprop) on an instance with bound props, in full. -/
theorem writeB_inst (P : PComp V) (O : Oracle V) (x : PHost V) (i : Inst V) (n : String) (v : V) :
    (writeB P O x i n v).h.inst = some { i with
      props := setAttr n v i.props
      stale := if !O.safeEq ((getAttr n i.props).getD O.undefined) v && P.isDeclared n
        then n :: i.stale else i.stale
      restChanged := i.restChanged ||
        (!O.safeEq ((getAttr n i.props).getD O.undefined) v && !P.isDeclared n)
      changed := i.changed || (!O.safeEq ((getAttr n i.props).getD O.undefined) v &&
        x.bound.contains n && P.toComp.reflectsName n) } := by
  have hd : (instComp P x.bound).isDeclared n = P.isDeclared n := rfl
  have hr : (instComp P x.bound).reflectsName n = P.toComp.reflectsName n := rfl
  have w1 := (writeProp_spec (instComp P x.bound) O x.h i n v).1
  rw [hd] at w1
  unfold writeB
  dsimp only
  rw [hr]
  split
  · rename_i hc
    show ((writeProp (instComp P x.bound) O x.h i n v).inst).map _ = _
    rw [w1, hc]
    simp
  · rename_i hc
    have hc' : (!O.safeEq ((getAttr n i.props).getD O.undefined) v && x.bound.contains n &&
        P.toComp.reflectsName n) = false := by simpa using hc
    show (writeProp (instComp P x.bound) O x.h i n v).inst = _
    rw [w1, hc']
    simp

theorem ok_writeB (P : PComp V) (O : Oracle V) (L : SafeLaws O) (x : PHost V) (i : Inst V)
    (n : String) (v : V) (h : InstOk (instComp P x.bound) O i) :
    ∀ i', (writeB P O x i n v).h.inst = some i' → InstOk (instComp P x.bound) O i' := by
  intro i' hi'
  rw [writeB_inst] at hi'
  cases hi'
  refine ⟨h.cached, fun hc m hm hr c hmc => ?_, fun hr m hm => ?_⟩
  · exact h.held ((Bool.or_eq_false_iff.mp hc).1) m hm hr c hmc
  · obtain ⟨r1, r2⟩ := Bool.or_eq_false_iff.mp hr
    have h1 := h.rest r1 m hm
    by_cases e : m = n
    · subst e
      have hdn : P.isDeclared m = false := by
        rw [Bool.eq_false_iff]; exact fun h => hm ((isDeclared_iff P.toComp m).mp h)
      simp only [hdn, Bool.not_false, Bool.and_true, Bool.not_eq_eq_eq_not] at r2
      show Agree O _ ((getAttr m (setAttr m v i.props)).getD O.undefined)
      rw [getAttr_setAttr_same]
      exact h1.trans L (.inr r2)
    · show Agree O _ ((getAttr m (setAttr n v i.props)).getD O.undefined)
      rw [getAttr_setAttr_ne _ e]; exact h1

/-- A write of a value SafeEquals to the one of the record leaves an instance for which nothing is
    pending so (sec-setinstanceprop, ce.attr.change-same). -/
theorem clean_writeB (P : PComp V) (O : Oracle V) (x : PHost V) (i : Inst V) (n : String) (v : V)
    (hok : InstOk (instComp P x.bound) O i) (h : Clean (instComp P x.bound) O i)
    (hq : O.safeEq ((getAttr n i.props).getD O.undefined) v = true) :
    ∀ i', (writeB P O x i n v).h.inst = some i' → Clean (instComp P x.bound) O i' ∧
      ∀ m ∈ P.declared, cur (instComp P x.bound) O i' m = cur (instComp P x.bound) O i m := by
  intro i' hi'
  rw [writeB_inst, hq] at hi'
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
    Option.some.injEq] at hi'
  subst hi'
  have hcur : ∀ m ∈ P.declared, cur (instComp P x.bound) O { i with props := setAttr n v i.props } m =
      cur (instComp P x.bound) O i m := by
    intro m hm
    obtain ⟨c, hc⟩ := hok.cached m hm
    rw [cache_eq_cur _ O i m c (h.fresh m hm) hc]
    exact cache_eq_cur _ O { i with props := setAttr n v i.props } m c (h.fresh m hm) hc
  exact ⟨⟨h.fresh, h.changed, h.rest, fun m hm => by rw [hcur m hm]; exact h.shown m hm⟩, hcur⟩

theorem ok_assignProp (C : CE.Comp V) (O : Oracle V) (T : SameTrans O) (i : Inst V) (n : String)
    (v : V) (h : InstOk C O i) : InstOk C O (assignProp C O i n v) := by
  have he := ok_evalProp C O T i n h
  have key : ∀ j : Inst V, InstOk C O j → InstOk C O { j with
      cache := setAttr n v j.cache, stale := j.stale.filter (· != n),
      changed := j.changed || C.reflectsName n } := by
    intro j hj
    refine ⟨fun m hm => ?_, fun hc m hm hr c hmc => ?_, hj.rest⟩
    · show ∃ c, getAttr m (setAttr n v j.cache) = some c
      by_cases e : m = n
      · subst e; exact ⟨_, getAttr_setAttr_same _ _ _⟩
      · rw [getAttr_setAttr_ne _ e]; exact hj.cached m hm
    · obtain ⟨c1, c2⟩ := Bool.or_eq_false_iff.mp hc
      have e : m ≠ n := by rintro rfl; rw [hr] at c2; cases c2
      have hmc' : getAttr m (setAttr n v j.cache) = some c := hmc
      rw [getAttr_setAttr_ne _ e] at hmc'
      exact hj.held c1 m hm hr c hmc'
  unfold assignProp
  dsimp only
  split <;> split <;> first | exact he | exact key _ he

/-- An assignment of a value equal to the one of the prop leaves an instance for which nothing is
    pending as it is (sec-assignderived step 3). -/
theorem assign_same_clean (C : CE.Comp V) (O : Oracle V) (i : Inst V) (n : String) (v : V)
    (hn : n ∈ C.declared) (h : Clean C O i) (hs : assignSame C O i n v = true) :
    assignProp C O i n v = i := by
  unfold assignSame at hs
  unfold assignProp
  dsimp only
  rw [clean_evalProp C O i n hn h] at hs ⊢
  split at hs
  · rename_i ov hc; simp [hc, hs]
  · cases hs

/-- A new instance after its first reflect effect (sec-host-connected steps 11 to 15): nothing is
    pending for it but the first flush of its own effects. -/
theorem clean_new (C : CE.Comp V) (O : Oracle V) (g : Nat) (r : List (String × V)) :
    InstOk C O (Inst.mk' C O g r) ∧ Clean C O (Inst.mk' C O g r) := by
  have hc : ∀ (l : List String) n, n ∈ l →
      getAttr n (l.map fun m => (m, instGet C O r m)) = some (instGet C O r n) := by
    intro l
    induction l with
    | nil => intro n h; simp at h
    | cons m l ih =>
      intro n h
      simp only [List.map_cons, getAttr]
      by_cases e : m = n
      · subst e; simp
      · simp only [e, ↓reduceIte]; exact ih n (List.mem_of_ne_of_mem (Ne.symm e) h)
  have hs : ∀ n ∈ C.declared, getAttr n (Inst.mk' C O g r).shown = some (cur C O (Inst.mk' C O g r) n) :=
    fun n hn => by rw [(shown_mk' C O g r n).1 hn, cur_mk']
  refine ⟨⟨fun n hn => ⟨_, hc _ n hn⟩, fun _ n hn _ c h => ⟨_, hs n hn, .inl ?_⟩, fun _ n hn => .inl ?_⟩,
    ⟨fun _ _ => rfl, rfl, rfl, hs⟩⟩
  · exact cache_eq_cur C O _ n c rfl h
  · rw [(shown_mk' C O g r n).2 hn]; rfl

end SvelteElements.Pkg19CustomElements04
