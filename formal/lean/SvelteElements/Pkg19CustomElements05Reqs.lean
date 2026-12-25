/-
  Annex D.12 (SvelteElements), package "19-custom-elements-05": the requirements on the object of an
  instance (ce.compile.accessors, ce.compile.accessor-sync, ce.compile.accessor-fallback,
  ce.compile.accessor-legacy-undefined) and on the element (ce.prop.set-sync, ce.class.exports), in
  every state that a program reaches, also one that changes what the fallback expressions read
  (`ReachF`).
-/
import SvelteElements.Pkg19CustomElements05Fallback

namespace SvelteElements.Pkg19CustomElements05

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Pkg19CustomElements03 SvelteElements.Pkg19CustomElements04

variable {V : Type}

/-! ## The own properties of the object -/

theorem defMember_ne (o : Obj) (n : String) :
    ∀ m : Member, (match m with | .get k _ | .set k _ => k ≠ n) → getAttr n (defMember o m) = getAttr n o
  | .get _ _, h => getAttr_setAttr_ne _ (Ne.symm h) _
  | .set _ _, h => getAttr_setAttr_ne _ (Ne.symm h) _

theorem props_members (n : String) : ∀ (ns : List String) (o : Obj),
    (n ∈ ns → getAttr n ((ns.flatMap propMembers).foldl defMember o) =
        some ⟨some (.prop n), some (.prop n), true⟩) ∧
      (n ∉ ns → getAttr n ((ns.flatMap propMembers).foldl defMember o) = getAttr n o)
  | [], o => ⟨fun h => by simp at h, fun _ => rfl⟩
  | m :: ns, o => by
    have e : ((m :: ns).flatMap propMembers).foldl defMember o =
        (ns.flatMap propMembers).foldl defMember (defMember (defMember o (.get m (.prop m))) (.set m (.prop m))) := by
      simp [propMembers]
    rw [e]
    obtain ⟨h1, h2⟩ := props_members n ns
      (defMember (defMember o (.get m (.prop m))) (.set m (.prop m)))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hn : n ∈ ns
      · exact h1 hn
      · have hm : n = m := by simpa [hn] using h
        subst hm
        rw [h2 hn]
        simp only [defMember, getAttr_setAttr_same, Option.bind_some]
    · simp only [List.mem_cons, not_or] at h
      rw [h2 h.2, defMember_ne _ _ (.set m _) (Ne.symm h.1), defMember_ne _ _ (.get m _) (Ne.symm h.1)]

theorem export_members (n : String) : ∀ (es : List (String × Export V)) (o : Obj),
    ((∃ e ∈ es, e.1 = n) → ∃ s, getAttr n ((es.flatMap exportMembers).foldl defMember o) =
        some ⟨some (.export n), s, true⟩) ∧
      ((∀ e ∈ es, e.1 ≠ n) → getAttr n ((es.flatMap exportMembers).foldl defMember o) = getAttr n o)
  | [], o => ⟨fun ⟨_, h, _⟩ => by simp at h, fun _ => rfl⟩
  | e :: es, o => by
    have hs : ((e :: es).flatMap exportMembers).foldl defMember o =
        (es.flatMap exportMembers).foldl defMember ((exportMembers e).foldl defMember o) := by
      rw [List.flatMap_cons, List.foldl_append]
    rw [hs]
    obtain ⟨h1, h2⟩ := export_members n es ((exportMembers e).foldl defMember o)
    have hsame : e.1 = n → ∃ s, getAttr n ((exportMembers e).foldl defMember o) =
        some ⟨some (.export n), s, true⟩ := by
      rintro rfl
      unfold exportMembers
      split <;> simp [defMember, getAttr_setAttr_same]
    have hne : e.1 ≠ n → getAttr n ((exportMembers e).foldl defMember o) = getAttr n o := by
      intro h
      unfold exportMembers
      split <;> simp only [List.foldl_cons, List.foldl_nil] <;>
        (try rw [defMember_ne _ _ (.set e.1 _) h]) <;> exact defMember_ne _ _ (.get e.1 _) h
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hn : ∃ x ∈ es, x.1 = n
      · exact h1 hn
      · have hn' : ∀ x ∈ es, x.1 ≠ n := fun x hx hxn => hn ⟨x, hx, hxn⟩
        rw [h2 hn']
        obtain ⟨x, hx, hxn⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hsame hxn
        · exact absurd hxn (hn' x hx)
    · rw [h2 fun x hx => h x (List.mem_cons_of_mem _ hx)]
      exact hne (h e (List.mem_cons_self ..))

/-- ce.compile.accessors: the object of an instance has, for each declared prop, an own accessor
    property with the name of the prop, enumerable, with a getter and a setter, whatever the exports
    of the component are. -/
theorem returned_prop (K : EComp V) (ha : K.hasAccessors = true) (n : String) (hn : n ∈ K.declared) :
    getAttr n (returned K) = some ⟨some (.prop n), some (.prop n), true⟩ := by
  unfold returned
  rw [List.foldl_append, ha]
  exact (props_members n K.declared _).1 hn

/-- ce.compile.accessors, last part: the object of an instance of a component that has no accessors has
    no property with the name of a declared prop, unless the component exports that name. -/
theorem returned_ordinary (K : EComp V) (ha : K.hasAccessors = false) (n : String)
    (he : ∀ e ∈ K.exports, e.1 ≠ n) : getAttr n (returned K) = none := by
  unfold returned
  rw [ha]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
  exact (export_members n K.exports []).2 he

theorem returned_export (K : EComp V) (n : String) (he : ∃ e ∈ K.exports, e.1 = n)
    (hn : n ∉ K.declared) : ∃ s, getAttr n (returned K) = some ⟨some (.export n), s, true⟩ := by
  unfold returned
  rw [List.foldl_append]
  obtain ⟨s, h⟩ := (export_members n K.exports []).1 he
  refine ⟨s, ?_⟩
  split
  · rw [(props_members n K.declared _).2 hn]; exact h
  · exact h

theorem getObj_prop (K : EComp V) (O : Oracle V) (ha : K.hasAccessors = true) (z : ESt V) (i : Inst V)
    (hi : z.x.h.inst = some i) (n : String) (hn : n ∈ K.declared) :
    getObj K O z n = valOf K O z.x.bound i n := by
  unfold getObj
  rw [hi, returned_prop K ha n hn]
  rfl

theorem setObj_prop (K : EComp V) (O : Oracle V) (ha : K.hasAccessors = true) (z : ESt V)
    (n : String) (hn : n ∈ K.declared) (v : V) : setObj K O z n v = accessE K O z n v := by
  unfold setObj
  rw [returned_prop K ha n hn]
  rfl

/-! ## Assignments -/

/-- `u` is the assigned value `w`, or a value that the equality of the prop does not distinguish from it
    (sec-assignderived step 3, sec-setinstanceprop): `0` for `-0`. -/
def Reads (O : Oracle V) (u w : V) : Prop := u = w ∨ O.sameValue w u = true ∨ O.safeEq u w = true

/-- The value that an assignment of `v` to the declared prop `n` gives to it (sec-writepropreference):
    `v`, or a state proxy of it for a prop with `$bindable()` that is not bound. -/
def assigned (P : PComp V) (bound : List String) (n : String) (v : V) : V :=
  if bound.contains n then v else localV P n v

theorem cur_writeB_ne (P : PComp V) (O : Oracle V) (x : PHost V) (i : Inst V) (n m : String) (v : V)
    (e : m ≠ n) (i' : Inst V) (h : (writeB P O x i n v).h.inst = some i') :
    cur (instComp P x.bound) O i' m = cur (instComp P x.bound) O i m := by
  obtain ⟨_, _, _, _, _, _, j, w1, w2, _, _, w5, w6, w7⟩ := writeB_spec P O x i n v
  rw [w1] at h; cases h
  have hs : i'.stale.contains m = i.stale.contains m := by
    cases hq : O.safeEq ((getAttr n i.props).getD O.undefined) v with
    | true => rw [(w7 hq).2.1]
    | false =>
      cases hdn : P.isDeclared n with
      | true => rw [(w6 hq).2.1 hdn]; simp [e]
      | false => rw [((w6 hq).2.2 hdn).2]
  unfold cur
  rw [hs, w5, w2, instGet_ne _ O _ _ _ _ e]

/-- The last run of an effect is one of the runs `new` when it is not the one before. -/
theorem lastRun_append (new log : List (Run V)) (k g : Nat) (h : k ∉ new.map (·.eff)) :
    lastRun (new.reverse ++ log) k g = lastRun log k g := by
  unfold lastRun
  rw [List.find?_append, List.find?_eq_none.mpr]
  · rfl
  · intro r hr
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro hk
    exact absurd (List.mem_map.mpr ⟨r, List.mem_reverse.mp hr, hk⟩) h

/-- What ce.compile.accessor-sync requires of the state `z'` in which the assignment `n = v` of the
    prop returns, for the state `z` before it and its instance `i`. -/
structure Synced (K : EComp V) (O : Oracle V) (z z' : ESt V) (i : Inst V) (n : String) (v : V) :
    Prop where
  /-- the assigned value (for undefined in runes mode the fallback, `accV`) is the value of the prop -/
  value : ∀ i', z'.x.h.inst = some i' →
    Reads O (valOf K O z'.x.bound i' n) (assigned K.toPComp z.x.bound n (accV K.toPComp O n v))
  /-- the other props have the values they had -/
  others : ∀ i', z'.x.h.inst = some i' → ∀ m, m ≠ n →
    valOf K O z'.x.bound i' m = valOf K O z.x.bound i m
  /-- it is the same instance -/
  same : ∃ i', z'.x.h.inst = some i' ∧ i'.gen = i.gen
  /-- no flush is pending -/
  idle : Task.flush ∉ z'.x.h.queue
  /-- the DOM shows the current value of every declared prop -/
  dom : ∀ i', z'.x.h.inst = some i' → ∀ m ∈ K.declared,
    getAttr m i'.shown = some (valOf K O z'.x.bound i' m)
  /-- every effect has run and saw the current value of every prop that it reads -/
  effects : ∀ i', z'.x.h.inst = some i' → UpToDate K O z' i'
  /-- the effects ran during the assignment: at most once each, and each one that had not run yet or
      whose last run saw another value of a prop it reads -/
  runs : ∃ new : List (Run V), z'.log = new.reverse ++ z.log ∧ (new.map (·.eff)).Nodup ∧
    ∀ k e, K.effects[k]? = some e →
      (lastRun z.log k i.gen = none ∨ ∃ r d sv w, lastRun z.log k i.gen = some r ∧ d ∈ K.deps e ∧
        getAttr d r.saw = some (sv, w) ∧
        ∀ i', z'.x.h.inst = some i' → ¬ Same O w (valOf K O z'.x.bound i' d)) →
      k ∈ new.map (·.eff)

/-- The setter of the accessor of a declared prop, from any state that satisfies the invariant. -/
theorem access_synced (K : EComp V) (O : Oracle V) (E : EqLaws O) (ha : K.hasAccessors = true)
    (z z' : ESt V) (hz : EInv K O z) (i : Inst V) (hi : z.x.h.inst = some i) (n : String)
    (hn : n ∈ K.declared) (v : V) (h : setObj K O z n v = .ok z') : Synced K O z z' i n v := by
  rw [setObj_prop K O ha z n hn] at h
  unfold accessE at h
  rw [hi] at h
  dsimp only at h
  generalize hw : accV K.toPComp O n v = w at h
  have hp := writeRef_pre K O E z hz.toPre i hi n w
  obtain ⟨s1, s2, _, s4, _, _, s7⟩ := flushSyncE_spec K O E _ z' hp h
  -- the instance that the assignment leaves
  have hj : ∃ j, (writeRef K.toPComp O z.x i n w).h.inst = some j ∧ j.gen = i.gen ∧
      (∀ m, m ≠ n → cur (instComp K.toPComp z.x.bound) O j m = cur (instComp K.toPComp z.x.bound) O i m) ∧
      (z.x.bound.contains n = true → j.props = setAttr n w i.props) ∧
      (z.x.bound.contains n = false → cur (instComp K.toPComp z.x.bound) O j n = localV K.toPComp n w ∨
        O.sameValue (localV K.toPComp n w) (cur (instComp K.toPComp z.x.bound) O j n) = true) := by
    unfold writeRef
    split
    · rename_i hb
      obtain ⟨j, e1, e2, _, e4⟩ := writeB_cache K.toPComp O z.x i n w
      exact ⟨j, e1, e2, fun m hm => cur_writeB_ne _ O z.x i n m w hm j e1, fun _ => e4,
        fun hb' => by rw [hb] at hb'; cases hb'⟩
    · rename_i hb
      exact ⟨_, rfl, (assignProp_props _ O i n _).2.2, fun m hm => cur_assignProp_ne _ O i n m _ hm,
        fun hb' => absurd hb' hb, fun _ => cur_assignProp _ O i n _⟩
  obtain ⟨j, j1, j2, j3, j4, j5⟩ := hj
  have hbd : (writeRef K.toPComp O z.x i n w).bound = z.x.bound := by
    unfold writeRef; split
    · exact (writeB_spec K.toPComp O z.x i n w).1
    · rfl
  have s2' : z'.x.bound = z.x.bound := s2.trans hbd
  obtain ⟨i', t1, t2, t3, t4, t5, t6, new, t7, t8, _⟩ := s7 j j1
  have t4' : ∀ m, valOf K O z'.x.bound i' m = cur (instComp K.toPComp z.x.bound) O j m := by
    intro m; rw [t4 m]
    show cur (instComp K.toPComp (writeRef K.toPComp O z.x i n w).bound) O j m = _
    rw [hbd]
  refine ⟨fun k hk => ?_, fun k hk m hm => ?_, ⟨i', t1, t2.trans j2⟩, s4, fun k hk => ?_, fun k hk => ?_,
    ⟨new, t7, t8, fun k e he hc => ?_⟩⟩
  · rw [t1] at hk; cases hk
    unfold assigned
    rw [hw]
    cases hb : z.x.bound.contains n with
    | true =>
      have hs := (s1.sync i' t1 n (by rw [s2']; exact hb)).2
      rw [s2', instGet_accV K.toPComp O z.x.bound i'.props n v hb
        (by rw [t3, j4 hb, hw]; exact getAttr_setAttr_same _ _ _), hw] at hs
      simp only [↓reduceIte]
      unfold valOf; rw [s2']
      exact hs.elim .inl fun h => .inr (.inr h)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [t4' n]
      exact (j5 hb).elim .inl fun h => .inr (.inl h)
  · rw [t1] at hk; cases hk
    rw [t4' m]; exact j3 m hm
  · rw [t1] at hk; cases hk; exact t5
  · rw [t1] at hk; cases hk; exact t6
  · by_cases hk : k ∈ new.map (·.eff)
    · exact hk
    · exfalso
      obtain ⟨r', u1, u2⟩ := t6 k e he
      rw [t2, j2, t7] at u1
      have u1' : lastRun z.log k i.gen = some r' := (lastRun_append new z.log k i.gen hk).symm.trans u1
      rcases hc with hc | ⟨r, d, sv, w', c1, c2, c3, c4⟩
      · rw [hc] at u1'; cases u1'
      · rw [c1] at u1'; cases u1'
        obtain ⟨sv', v', u3, u4⟩ := u2 d c2
        rw [c3] at u3; cases u3
        exact c4 i' t1 u4

/-! ## ce.compile.accessors and the accessors of a mounted or hosted instance -/

/-- ce.compile.accessors: in every state that a program reaches, with a host or after `mount` or
    `hydrate`, in runes and in legacy mode, the object of an instance of a custom element component has
    an own enumerable accessor property for each declared prop, and its getter returns the current
    value of the prop: the value that the DOM shows when no flush is pending, and at once the value
    that the component assigns to the prop. -/
theorem accessors (O : Oracle V) (E : EqLaws O) (K : EComp V) (z : ESt V) (hr : ReachF O K z)
    (ha : K.hasAccessors = true) (i : Inst V) (hi : z.x.h.inst = some i) (n : String)
    (hn : n ∈ K.declared) :
    (∃ d, getAttr n (returned K) = some d ∧ d.enumerable = true ∧ d.get.isSome = true ∧
      d.set.isSome = true) ∧
    getObj K O z n = valOf K O z.x.bound i n ∧
    (Task.flush ∉ z.x.h.queue → getAttr n i.shown = some (getObj K O z n)) ∧
    ∀ v, (O.isUndefined v = false ∨ z.x.bound.contains n = false) →
      Reads O (getObj K O (assignE K O z n v) n) (assigned K.toPComp z.x.bound n v) := by
  have hz := reachF_inv O E K z hr
  have hg := getObj_prop K O ha z i hi n hn
  have hd := (isDeclared_iff K.toComp n).mpr hn
  refine ⟨⟨_, returned_prop K ha n hn, rfl, rfl, rfl⟩, hg, fun hq => ?_, fun v hv => ?_⟩
  · rw [hg]; exact (hz.clean i hi hq).shown n hn
  · have hx : (assignE K O z n v).x = assignP K.toPComp O z.x n v := by
      unfold assignE; rw [hi]; dsimp only; rw [hd]; rfl
    obtain ⟨b, j, a1, _, _, a4, a5⟩ := assignP_spec K.toPComp O z.x i hi n hd v
    have hj : (assignE K O z n v).x.h.inst = some j := by rw [hx]; exact a1
    rw [getObj_prop K O ha _ j hj n hn, hx, b]
    unfold assigned
    cases hb : z.x.bound.contains n with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (a5 hb).2.elim .inl fun h => .inr (.inl h)
    | true =>
      simp only [↓reduceIte]
      have h1 := (sync_assign K.toPComp O E.safe z.x n v hz.sync j a1 n (by rw [b]; exact hb)).2
      have hv' : O.isUndefined v = false := hv.elim id fun h => by rw [hb] at h; cases h
      rw [b, (a4 hb).1, instGet_some _ O _ n v (getAttr_setAttr_same _ _ _) hv'] at h1
      exact h1.elim .inl fun h => .inr (.inr h)

/-- ce.compile.accessors: "in runes mode this holds although components that are not custom element
    components have no such accessors". A custom element component has them in both modes; the object of
    an instance of a runes component that is not one has no property for a declared prop (unless the
    component exports that name), and reading it gives undefined. -/
theorem accessors_custom_only (O : Oracle V) (K : EComp V) :
    (K.custom = true → K.hasAccessors = true) ∧
      (K.custom = false → K.runes = true → ∀ n, (∀ e ∈ K.exports, e.1 ≠ n) →
        getAttr n (returned K) = none ∧ ∀ z, getObj K O z n = O.undefined) := by
  refine ⟨fun h => by simp [EComp.hasAccessors, h], fun h hr n hn => ?_⟩
  have hp := returned_ordinary K (by simp [EComp.hasAccessors, h, hr]) n hn
  refine ⟨hp, fun z => ?_⟩
  unfold getObj
  rw [hp]
  split <;> simp_all

/-- ce.compile.accessors: the accessors of the object that `mount` or `hydrate` returns for plain props
    read the values passed, and the fallback for an absent or undefined one. -/
theorem mount_get (O : Oracle V) (K : EComp V) (ha : K.hasAccessors = true)
    (props : List (String × V)) (z : ESt V) (h : mountE K.bare O false props = .ok z) (n : String)
    (hn : n ∈ K.declared) : getObj K.bare O z n = instGet K.toComp O props n := by
  obtain ⟨_, _, hb, i, r, hi, hr, _, _, hv⟩ := mountE_spec K.bare O rfl false props z h
  rw [getObj_prop K.bare O ha z i hi n hn, (hv n).1]
  simp only [Bool.false_eq_true, ↓reduceIte] at hb
  rw [hb] at hr ⊢
  simp only [initRecord, pure, Except.pure, Except.ok.injEq] at hr
  subst hr
  unfold instGet instComp
  simp only [List.contains_nil, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- ce.compile.accessors, the current value after a change by the parent (SetInstanceProp, or a write
    to a state proxy passed as the props): the getter reads the new value at once, before the flush, the
    fallback for undefined in runes mode, and a value that was assigned locally before is discarded
    (props.reassign.parent-wins). -/
theorem accessor_parent (O : Oracle V) (K : EComp V) (ha : K.hasAccessors = true) (z : ESt V)
    (i : Inst V) (hi : z.x.h.inst = some i) (n : String) (hn : n ∈ K.declared) (v : V)
    (hv : O.safeEq ((getAttr n i.props).getD O.undefined) v = false) :
    getObj K O (recordE K O z n v) n =
      if O.isUndefined v then ((instComp K.toPComp z.x.bound).fallback n).getD v else v := by
  obtain ⟨b, _, _, _, _, _, j, w1, w2, _, _, _, w6, _⟩ := writeB_spec K.toPComp O z.x i n v
  have hx : (recordE K O z n v).x = writeB K.toPComp O z.x i n v := by unfold recordE; rw [hi]
  have hj : (recordE K O z n v).x.h.inst = some j := by rw [hx]; exact w1
  rw [getObj_prop K O ha _ j hj n hn, hx, b]
  unfold valOf cur
  rw [(w6 hv).2.1 ((isDeclared_iff K.toComp n).mpr hn), w2]
  simp [instGet, getAttr_setAttr_same]

/-- ce.compile.accessor-sync: in every state that a program reaches, setting the accessor of a declared
    prop on the object of an instance updates the prop and performs Flush(): when the assignment
    returns (`Synced`), the prop has the value, the DOM shows the value of every declared prop, no
    flush is pending, and every effect has seen the current values of the props it reads, having run
    during the assignment, once, if it had to. -/
theorem accessor_sync (O : Oracle V) (E : EqLaws O) (K : EComp V) (z z' : ESt V) (hr : ReachF O K z)
    (ha : K.hasAccessors = true) (i : Inst V) (hi : z.x.h.inst = some i) (n : String)
    (hn : n ∈ K.declared) (v : V) (h : setObj K O z n v = .ok z') : Synced K O z z' i n v :=
  access_synced K O E ha z z' (reachF_inv O E K z hr) i hi n hn v h

/-- The assignment of an accessor of a mounted instance does not throw (`h` of `accessor_sync`). -/
theorem accessor_ok (O : Oracle V) (K : EComp V) (z : ESt V) (n : String) (v : V)
    (hn : n ∈ K.declared) (ha : K.hasAccessors = true) : ∃ z', setObj K.bare O z n v = .ok z' := by
  rw [setObj_prop K.bare O ha z n hn]
  have hf : ∀ y : ESt V, ∃ y', flushE K.bare O y = .ok y' := by
    intro y
    have h1 : ∃ x, flushP K.bare.toPComp O y.x = .ok x := by
      unfold flushP CE.flush
      cases hi : y.x.h.inst with
      | none => exact ⟨_, rfl⟩
      | some i =>
        dsimp only
        split
        · unfold reflect
          simp only [instComp, EComp.bare, reflectL]
          exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    obtain ⟨x, hx⟩ := h1
    unfold flushE
    rw [hx]
    cases hi : y.x.h.inst with
    | none => exact ⟨_, rfl⟩
    | some i => exact ⟨_, rfl⟩
  unfold accessE
  split
  · exact ⟨_, rfl⟩
  · exact hf _

/-- What the theorems on undefined use of StrictEquals and SafeEquals, and of MaybeProxy: they do not
    mix undefined with another value, and undefined is not proxied. -/
structure UndefLaws (O : Oracle V) (P : PComp V) : Prop where
  same : ∀ a b, O.sameValue a b = true → O.isUndefined a = O.isUndefined b
  proxy : ∀ v, O.isUndefined v = true → O.isUndefined (P.proxy v) = true

theorem reads_undefined {O : Oracle V} (E : EqLaws O) {P : PComp V} (U : UndefLaws O P) (b : List String)
    {u v : V} {n : String} (h : Reads O u (assigned P b n v)) (hv : O.isUndefined v = true) :
    O.isUndefined u = true := by
  have hw : O.isUndefined (assigned P b n v) = true := by
    unfold assigned localV
    split
    · exact hv
    · split
      · exact U.proxy v hv
      · exact hv
  rcases h with rfl | h | h
  · exact hw
  · rw [← U.same _ _ h]; exact hw
  · rw [E.safe.undef _ _ h]; exact hw

/-- ce.compile.accessor-fallback: in runes mode, setting an accessor to undefined gives the prop its
    fallback value (undefined without one), in every state that a program reaches. It is the value that
    the fallback expression has at that time: `K` is the component after the changes of `ReachF`, so
    an earlier value of the expression, or the expression evaluated in another way, does not do. It is
    the same value (not a new object) that the prop of an instance has when the parent passes
    undefined, or nothing. When the assignment returns the getter reads it and the DOM shows it. -/
theorem accessor_fallback (O : Oracle V) (E : EqLaws O) (K : EComp V) (U : UndefLaws O K.toPComp)
    (z z' : ESt V) (hr : ReachF O K z) (ha : K.hasAccessors = true) (hm : K.runes = true)
    (i : Inst V) (hi : z.x.h.inst = some i) (n : String) (hn : n ∈ K.declared) (v : V)
    (hv : O.isUndefined v = true) (h : setObj K O z n v = .ok z') :
    (∀ f, K.fallback n = some f →
      Reads O (getObj K O z' n) (assigned K.toPComp z.x.bound n f) ∧
      ∀ props z0, (∀ w, getAttr n props = some w → O.isUndefined w = true) →
        mountE K.bare O false props = .ok z0 → getObj K.bare O z0 n = f) ∧
    (K.fallback n = none → O.isUndefined (getObj K O z' n) = true) ∧
    ∃ i', z'.x.h.inst = some i' ∧ getAttr n i'.shown = some (getObj K O z' n) := by
  have hs := accessor_sync O E K z z' hr ha i hi n hn v h
  obtain ⟨i', h1, _⟩ := hs.same
  have hg := getObj_prop K O ha z' i' h1 n hn
  have hval := hs.value i' h1
  rw [← hg] at hval
  refine ⟨fun f hf => ⟨?_, fun props z0 hp h0 => ?_⟩, fun hf => ?_, i', h1, ?_⟩
  · have : accV K.toPComp O n v = f := by simp [accV, hm, accValue, hv, hf]
    rw [this] at hval; exact hval
  · rw [mount_get O K ha props z0 h0 n hn]
    unfold instGet
    cases hq : getAttr n props with
    | none => simp [hf]
    | some w => simp [hf, hp w hq]
  · have : accV K.toPComp O n v = v := by simp [accV, hm, accValue, hv, hf]
    rw [this] at hval
    exact reads_undefined E U _ hval hv
  · rw [hg]; exact hs.dom i' h1 n hn

/-- ce.compile.accessor-legacy-undefined: in legacy mode, setting an accessor to undefined makes the
    prop undefined, in every state that a program reaches and whatever the initializer of the
    `export let` declaration is: the getter reads undefined and the DOM shows it, never the value of
    the initializer. -/
theorem accessor_legacy_undefined (O : Oracle V) (E : EqLaws O) (K : EComp V)
    (U : UndefLaws O K.toPComp) (z z' : ESt V) (hr : ReachF O K z) (ha : K.hasAccessors = true)
    (hm : K.runes = false) (i : Inst V) (hi : z.x.h.inst = some i) (n : String)
    (hn : n ∈ K.declared) (v : V) (hv : O.isUndefined v = true) (h : setObj K O z n v = .ok z') :
    O.isUndefined (getObj K O z' n) = true ∧
      (∃ i', z'.x.h.inst = some i' ∧ getAttr n i'.shown = some (getObj K O z' n)) ∧
      ∀ f, K.fallback n = some f → O.isUndefined f = false → getObj K O z' n ≠ f := by
  have hs := accessor_sync O E K z z' hr ha i hi n hn v h
  obtain ⟨i', h1, _⟩ := hs.same
  have hg := getObj_prop K O ha z' i' h1 n hn
  have hval := hs.value i' h1
  have : accV K.toPComp O n v = v := by simp [accV, hm]
  rw [← hg, this] at hval
  have hu := reads_undefined E U _ hval hv
  refine ⟨hu, ⟨i', h1, by rw [hg]; exact hs.dom i' h1 n hn⟩, fun f _ hf e => ?_⟩
  rw [e, hf] at hu; cases hu

/-! ## The property of an element -/

theorem elemGet_prop (K : EComp V) (O : Oracle V) (hc : K.custom = true) (z : ESt V)
    (hz : EInv K O z) (i : Inst V) (hi : z.x.h.inst = some i) (n : String)
    (hd : (defOf K.defs n).isSome = true) (hn : n ∈ K.declared) :
    elemGet K O z n = getObj K O z n := by
  obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨m1, m2⟩ := defOf_some_mem hd'
  have ho : getAttr n z.x.h.own = none := by rw [← m2]; exact hz.own d m1
  unfold elemGet
  rw [ho, proto_prop K n hd]
  dsimp only [Option.bind_some]
  unfold hostGet
  rw [hi, returned_prop K ((accessors_custom_only O K).1 hc) n hn]
  rfl

/-- HostPropSet of a declared prop of an instance goes through the accessor of the object of the
    instance (sec-hostpropset step 6): it is the assignment `obj[n] = w` of the converted value `w`, in
    the state in which `w` is stored. -/
theorem elemSet_accessor (K : EComp V) (O : Oracle V) (hc : K.custom = true) (z : ESt V)
    (hz : EInv K O z) (i : Inst V) (hi : z.x.h.inst = some i) (n : String)
    (hd : (defOf K.defs n).isSome = true) (hn : n ∈ K.declared) (v : V) :
    elemSet K O z n v = setObj K O { z with x := { z.x with h := { z.x.h with
      data := setAttr n (coerce O (defOf K.defs n) v) z.x.h.data } } } n (coerce O (defOf K.defs n) v) := by
  obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨m1, m2⟩ := defOf_some_mem hd'
  have ho : getAttr n z.x.h.own = none := by rw [← m2]; exact hz.own d m1
  unfold elemSet
  rw [ho, proto_prop K n hd]
  dsimp only
  unfold hostSet
  dsimp only
  rw [hi, returned_prop K ((accessors_custom_only O K).1 hc) n hn]
  rfl

/-- ce.prop.set-sync: in every state that a program reaches from a new element of a custom element
    class, also one that changes what the fallback expressions read (`ReachF`), setting the property of a declared prop while an instance exists updates the prop synchronously, through the
    accessor of the instance. With `w` the value that ConvertHostValue gives for `v`: when the
    assignment returns the state is the one that ce.compile.accessor-sync requires for `w` (`Synced`:
    value, DOM, effects); the property of the element reads the value of the prop; and in runes mode
    undefined selects the fallback (`w` is undefined for an undefined `v` unless the type of the prop
    is `"Boolean"`, ce.prop.set-boolean). -/
theorem set_sync (O : Oracle V) (E : EqLaws O) (K : EComp V) (hc : K.custom = true)
    (z z' : ESt V) (hr : ReachF O K z) (i : Inst V)
    (hi : z.x.h.inst = some i) (n : String) (d : PropDef) (hd : defOf K.defs n = some d)
    (hn : n ∈ K.declared) (v : V) (h : elemSet K O z n v = .ok z') :
    Synced K O z z' i n (coerce O (some d) v) ∧
      (∃ i', z'.x.h.inst = some i' ∧ elemGet K O z' n = valOf K O z'.x.bound i' n ∧
        getAttr n i'.shown = some (elemGet K O z' n)) ∧
      (d.type ≠ some .boolean → coerce O (some d) v = v) ∧
      (K.runes = true → O.isUndefined (coerce O (some d) v) = true → ∀ f, K.fallback n = some f →
        Reads O (elemGet K O z' n) (assigned K.toPComp z.x.bound n f)) := by
  have hz := reachF_inv O E K z hr
  have hd' : (defOf K.defs n).isSome = true := by rw [hd]; rfl
  have ha := (accessors_custom_only O K).1 hc
  have hz' := elemSet_inv K O E z z' hz n v h
  rw [elemSet_accessor K O hc z hz i hi n hd' hn v, hd] at h
  have hs := access_synced K O E ha _ z' (Pre.data hz (setAttr n (coerce O (some d) v) z.x.h.data)) i hi n hn _ h
  have hs' : Synced K O z z' i n (coerce O (some d) v) :=
    ⟨hs.value, hs.others, hs.same, hs.idle, hs.dom, hs.effects, hs.runs⟩
  obtain ⟨i', h1, _⟩ := hs.same
  have hg : elemGet K O z' n = valOf K O z'.x.bound i' n := by
    rw [elemGet_prop K O hc z' hz' i' h1 n hd' hn, getObj_prop K O ha z' i' h1 n hn]
  refine ⟨hs', ⟨i', h1, hg, by rw [hg]; exact hs.dom i' h1 n hn⟩, fun ht => ?_, fun hm hv f hf => ?_⟩
  · unfold coerce; simp [ht]
  · have hval := hs'.value i' h1
    have : accV K.toPComp O n (coerce O (some d) v) = f := by simp [accV, hm, accValue, hv, hf]
    rw [this] at hval
    rw [hg]; exact hval

end SvelteElements.Pkg19CustomElements05
