/-
  Annex D.12 (SvelteElements), package "19-custom-elements-04": the creation of an instance from any
  host (sec-host-connected steps 4 to 15), also of an element that has own properties from before its
  upgrade (step 9) and of one with a child for the default slot (step 7.a). `Reach` is what the
  operations and such creations make of an element, any number of times; `reach_get` is ce.prop.get
  for it. `same_value_pending` is ce.reflect.same-value while other changes are pending.
-/
import SvelteElements.Pkg19CustomElements04Life

namespace SvelteElements.Pkg19CustomElements04

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Pkg19CustomElements03

variable {V : Type}

/-! ## The creation from any host -/

/-- `create_full` without the hypothesis on own properties: `h'` is the host after steps 8 and 9. -/
theorem create_any (P : PComp V) (O : Oracle V) (x y : PHost V) (hi : x.h.inst = none)
    (hc : x.h.connected = true) (h : createP P O x = .ok y) :
    ∃ ds r h', initialDataL P O x.h.attrs x.h.data = .ok ds ∧
      h' = adopt O P.defs { x.h with data := ds } ∧ y.bound = boundAt P h'.data ∧
      initRecord P O y.bound h'.data = .ok r ∧
      y.h.inst = some (Inst.mk' (instComp P y.bound) O x.h.nextGen r) ∧
      y.h.nextGen = x.h.nextGen + 1 ∧ y.h.own = h'.own ∧ Task.flush ∈ y.h.queue ∧
      reflectL (instComp P y.bound) O
        (cur (instComp P y.bound) O (Inst.mk' (instComp P y.bound) O x.h.nextGen r))
        P.defs x.h.attrs h'.data = .ok (y.h.attrs, y.h.data) := by
  have hcond : (x.h.connected && x.h.inst.isNone) = true := by simp [hc, hi]
  unfold createP at h
  simp only [hcond, ↓reduceIte] at h
  obtain ⟨ds, hds, h⟩ := except_bind_ok h
  obtain ⟨r, hr, h⟩ := except_bind_ok h
  obtain ⟨h2, hrf, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨f1, _, _, _, f5⟩ := adopt_frame O P.defs { x.h with data := ds }
  generalize hh : adopt O P.defs { x.h with data := ds } = h' at hr hrf f1 f5 ⊢
  rw [f5] at hrf
  obtain ⟨_, _, q3, _, _⟩ := reflect_inst _ O _ h2 hrf
  obtain ⟨s1, s2, s3, s4, _, s6⟩ := schedule_frame h2
  have hinst := reflect_inst_eq _ O _ h2 _ rfl hrf
  have hcl := (clean_new (instComp P (boundAt P h'.data)) O x.h.nextGen r).2
  rw [clean_evalAll _ O _ _ (fun n hn => ?_) hcl] at hinst
  · have hown := reflect_frame _ O _ h2 hrf
    refine ⟨ds, r, h', hds, hh.symm, rfl, hr, ?_, s6.trans q3, s3.trans hown, flush_mem_schedule _, ?_⟩
    · rw [s4, hinst]; rfl
    · unfold reflect at hrf
      simp only at hrf
      obtain ⟨⟨as, dd⟩, h3, h4⟩ := except_bind_ok hrf
      simp only [pure, Except.pure, Except.ok.injEq] at h4
      show reflectL _ O _ P.defs x.h.attrs h'.data = .ok ((schedule h2).attrs, (schedule h2).data)
      rw [s1, s2, ← h4, ← f1]
      exact h3
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
    exact reflectsName_declared (C := P.toComp)
      (reflectsName_of (List.mem_filter.mp hd).1 (List.mem_filter.mp hd).2)

/-- A value stored after steps 8 and 9 is the one that the instance is created with. -/
theorem created_with (P : PComp V) (O : Oracle V) (y : PHost V) (g : Nat)
    (data r : List (String × V)) (hb : y.bound = boundAt P data)
    (hr : initRecord P O y.bound data = .ok r)
    (hin : y.h.inst = some (Inst.mk' (instComp P y.bound) O g r)) (n : String) (v : V)
    (hs : getAttr n data = some v) : CreatedWith P O y n v := by
  -- a host without own properties, with this data, that `create_given` covers
  have hbd : ∀ m, y.bound.contains m = true → P.isDeclared m = true := by
    intro m hm
    rw [hb, List.contains_iff_mem] at hm
    exact (isDeclared_iff P.toComp m).mpr (List.mem_filter.mp hm).1
  have hval : instGet (instComp P y.bound) O r n = given P O n v ∧
      (P.isDeclared n = false ∨ O.isUndefined v = false → getAttr n r = some v) := by
    unfold given
    cases hv : O.isUndefined v with
    | false =>
      have hr := (initRecord_spec P O n _ _ r hr).1 v hv hs
      exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; exact instGet_some _ O _ _ _ hr hv,
        fun _ => hr⟩
    | true =>
      simp only [↓reduceIte]
      rcases initRecord_undefined P O n v hv _ _ r hr hs with ⟨h1, h2, f, h3, h4⟩ | ⟨h1, h2⟩
      · have hb : y.bound.contains n = true := List.contains_iff_mem.mpr h1
        refine ⟨?_, fun h => ?_⟩
        · unfold instGet
          rw [h4, h3]
          simp only [instComp, h2, hb, Bool.not_false, Bool.true_and, ↓reduceIte, Option.getD_none,
            Option.getD_some, ite_self]
        · rcases h with h | h
          · rw [hbd n hb] at h; cases h
          · cases h
      · refine ⟨?_, fun _ => h2⟩
        unfold instGet
        rw [h2]
        simp only [hv, ↓reduceIte]
        have : (instComp P y.bound).fallback n = P.fallback n := by
          simp only [instComp]
          split
          · rename_i hb
            rcases h1 with h1 | h1
            · exact absurd (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hb).2) h1
            · exact h1.symm
          · rfl
        rw [this]
  refine ⟨_, hin, fun hd => ⟨by rw [cur_mk']; exact hval.1, ?_⟩, fun hd => ⟨hval.2 (.inl hd), ?_⟩,
    fun hv => hval.2 (.inr hv)⟩
  · rw [(shown_mk' (instComp P y.bound) O _ r n).1 ((isDeclared_iff P.toComp n).mp hd), hval.1]
  · have hn : n ∉ (instComp P y.bound).declared := fun h => by
      rw [(isDeclared_iff P.toComp n).mpr h] at hd; cases hd
    rw [(shown_mk' (instComp P y.bound) O _ r n).2 hn]; exact hval.2 (.inl hd)

/-- ce.reflect.initial for any host, also with own properties from before an upgrade: after the
    creation, the attribute of every reflected declared prop is its current value, converted. -/
theorem created_reflects (P : PComp V) (O : Oracle V) (D : Distinct P) (x y : PHost V)
    (hi : x.h.inst = none) (hc : x.h.connected = true) (h : createP P O x = .ok y) (d : PropDef)
    (hd : d ∈ P.defs) (hr : P.reflects d = true) :
    Reflected P O y d (getPropP P O y d.name) := by
  obtain ⟨_, _, _, _, _, _, _, a4, _, _, _, a9⟩ := create_any P O x y hi hc h
  obtain ⟨a, b1, b2, b3⟩ := reflectL_spec _ O _ P.defs _ _ _ _ a9 D.attrs D.names d hd hr
  rw [← getPropP_inst P O y _ a4 d.name (defOf_mem hd) (reflects_declared hr)] at b1 b3
  exact ⟨rfl, b3, by rw [b2]; exact (toAttr_iff O d _ _).mp b1⟩

/-- ce.lifecycle.reconnect, "as for the first connection", whatever happened to the element before and
    since the destruction of its last instance: a creation depends on the attributes, the stored
    values, the own properties, the pending microtasks and the number of the next instance only.
    Nothing of a destroyed instance is in them. -/
theorem create_from_stored (P : PComp V) (O : Oracle V) (x : PHost V) (hi : x.h.inst = none)
    (hc : x.h.connected = true) :
    createP P O x = createP P O
      ⟨{ (unconnected x x.h.nextGen).h with connected := true, queue := x.h.queue }, []⟩ := by
  obtain ⟨⟨_, _, _, inst, conn, _, _⟩, b⟩ := x
  cases hi; cases hc
  exact create_bound_free P O _ b [] rfl rfl

/-! ## The stores of a creation -/

theorem stored_slot (truthy : V → Bool) (snip : Option V) (x : PHost V) (log : Log V)
    (hs : Stored x log) : Stored (slotChildren truthy snip x) (slotStores truthy snip log ++ log) := by
  unfold slotChildren slotStores
  cases snip with
  | none => exact hs
  | some f =>
    dsimp only
    rw [hs "children"]
    split
    · exact hs
    · exact stored_cons _ _ _ _ _ hs

theorem slot_frame (truthy : V → Bool) (snip : Option V) (x : PHost V) :
    (slotChildren truthy snip x).h.attrs = x.h.attrs ∧ (slotChildren truthy snip x).h.own = x.h.own ∧
    (slotChildren truthy snip x).h.inst = x.h.inst ∧
    (slotChildren truthy snip x).h.connected = x.h.connected ∧
    (slotChildren truthy snip x).h.nextGen = x.h.nextGen := by
  unfold slotChildren
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Step 9 stores what its log says. The own properties change during the step only for names that
    then have a stored value (`ho`). -/
theorem stored_own (O : Oracle V) (own : List (String × V)) :
    ∀ (ds : List PropDef) (h : Host V) (log : Log V), (∀ n, getAttr n h.data = lastStored log n) →
      (∀ n, getAttr n h.data = none → getAttr n h.own = getAttr n own) →
      ∀ n, getAttr n (adopt O ds h).data = lastStored (ownStores O own ds log) n
  | [], _, _, hs, _ => hs
  | d :: ds, h, log, hs, ho => by
    unfold adopt ownStores
    rw [← hs d.name]
    cases hd : getAttr d.name h.data with
    | some w => exact stored_own O own ds h log hs ho
    | none =>
      rw [← ho d.name hd]
      cases hw : getAttr d.name h.own with
      | none => exact stored_own O own ds h log hs ho
      | some v =>
        dsimp only
        split
        · exact stored_own O own ds h log hs ho
        · refine stored_own O own ds _ _ (stored_cons _ _ _ _ _ hs) fun n hn => ?_
          have hne : n ≠ d.name := by
            rintro rfl
            rw [getAttr_setAttr_same] at hn; cases hn
          rw [getAttr_setAttr_ne _ hne] at hn
          exact (getAttr_remAttr_ne hne _).trans (ho n hn)

/-- No own property of the element shadows the accessor of a prop. -/
def NoOwn (P : PComp V) (x : PHost V) : Prop := ∀ d ∈ P.defs, getAttr d.name x.h.own = none

/-- The full creation stores what its log says, and creates an instance for which nothing but its
    first flush is pending. -/
theorem createL_ok (P : PComp V) (O : Oracle V) (truthy : V → Bool) (snip : Option V)
    (z z' : LHost V) (hs : Stored z.1 z.2) (hi : z.1.h.inst = none) (hc : z.1.h.connected = true)
    (h : createL P O truthy snip z = .ok z') :
    createP P O (slotChildren truthy snip z.1) = .ok z'.1 ∧ Stored z'.1 z'.2 ∧
      (NoOwn P z'.1 → Inv P O z'.1) := by
  obtain ⟨x, log⟩ := z
  dsimp only at hs hi hc ⊢
  unfold createL at h
  simp only [hi, hc, Option.isNone_none, Bool.and_self, ↓reduceIte] at h
  obtain ⟨y, hy, h⟩ := except_bind_ok h
  obtain ⟨log1, hl, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨e1, e2, e3, e4, _⟩ := slot_frame truthy snip x
  obtain ⟨ds, r, h', a1, a2, _, _, a5, a6, _, _, a9⟩ :=
    create_any P O _ y (e3.trans hi) (e4.trans hc) hy
  obtain ⟨log2, b1, b2⟩ := stored_initial P O _ _ ds _ (stored_slot truthy snip x log hs) a1
  rw [e1, hl] at b1
  cases b1
  have b3 : ∀ n, getAttr n h'.data = lastStored (ownStores O x.h.own P.defs log1) n := by
    rw [a2, ← e2]
    exact stored_own O _ P.defs _ log1 b2 fun _ _ => rfl
  refine ⟨hy, ?_, fun ho => ?_⟩
  · dsimp only
    rw [a5]
    exact stored_reflect P y.bound O _ _ _ _ _ _ b3 a9
  · obtain ⟨n1, n2⟩ := clean_new (instComp P y.bound) O (slotChildren truthy snip x).h.nextGen r
    refine ⟨fun i hi => ?_, fun i hi _ => ?_, ho⟩
    · dsimp only at hi
      rw [a5] at hi; cases hi
      exact ⟨n1, by dsimp only; rw [a6]; exact Nat.lt_succ_self _⟩
    · dsimp only at hi
      rw [a5] at hi; cases hi; exact n2

/-- ce.prop.set-before, ce.lifecycle.upgrade: a property `n` set to `w` (not undefined) before the
    element was upgraded, with no other value stored for it when the attributes have been read
    (`hds`), is the prop that the instance is created with. -/
theorem created_with_own (P : PComp V) (O : Oracle V) (hn : (P.defs.map PropDef.name).Nodup)
    (x y : PHost V) (hi : x.h.inst = none) (hc : x.h.connected = true)
    (h : createP P O x = .ok y) (d : PropDef) (hd : d ∈ P.defs) (w : V)
    (hw : getAttr d.name x.h.own = some w) (hu : O.isUndefined w = false)
    (hds : getAttr d.name x.h.data = none)
    (ha : ∀ p ∈ x.h.attrs, propNameL P.low P.defs p.1 ≠ d.name) :
    CreatedWith P O y d.name w ∧ getAttr d.name y.h.own = none := by
  obtain ⟨ds, r, h', a1, a2, a3, a4, a5, _, a7, _, _⟩ := create_any P O x y hi hc h
  have h1 := initialDataL_first P O d.name _ _ _ a1 hds
  have h2 : x.h.attrs.find? (fun p => propNameL P.low P.defs p.1 == d.name) = none := by
    rw [List.find?_eq_none]
    intro p hp hq
    exact ha p hp (beq_iff_eq.mp hq)
  rw [h2] at h1
  obtain ⟨t1, t2⟩ := adopt_takes O d.name w hu P.defs { x.h with data := ds } hn ⟨d, hd, rfl⟩ h1 hw
  rw [← a2] at t1 t2
  exact ⟨created_with P O y _ _ r a3 a4 a5 d.name w t1, (congrArg (getAttr d.name) a7).trans t2⟩

/-! ## Elements with creations of every kind -/

/-- The steps that an element can take while own properties shadow its accessors: what HTML does at an
    upgrade (attributeChangedCallback, connectedCallback) and a disconnection. -/
def LStep.isCallback : LStep V → Bool
  | .op (.attr _ _) | .op .connect | .op .disconnect => true
  | _ => false

/-- The elements that programs make, with their logs: a new element, or one with own properties `own`
    that is upgraded (`new`); any step of a program (`step`), as long as no own property shadows an
    accessor or there is no instance and the step is a callback; and a creation in full, with or
    without a default slot (`create`). -/
inductive Reach (P : PComp V) (O : Oracle V) (truthy : V → Bool) : LHost V → Prop where
  | new (own : List (String × V)) :
      Reach P O truthy (⟨{ (Host.new : Host V) with own := own }, []⟩, [])
  | step (z : LHost V) (y : PHost V) (log : Log V) (s : LStep V) : Reach P O truthy z →
      NoOwn P z.1 ∨ (z.1.h.inst = none ∧ s.isCallback = true) →
      stepQ P O z.1 s = .ok y → stepL P O z s = .ok (y, log) → Reach P O truthy (y, log)
  | create (z z' : LHost V) (snip : Option V) (ts : List Task) : Reach P O truthy z →
      z.1.h.queue = .create :: ts → z.1.h.connected = true → z.1.h.inst = none →
      createL P O truthy snip (withQueue z.1 ts, z.2) = .ok z' → Reach P O truthy z'

theorem reach_ok (P : PComp V) (O : Oracle V) (E : EqLaws O) (truthy : V → Bool) (z : LHost V)
    (h : Reach P O truthy z) : Stored z.1 z.2 ∧ (NoOwn P z.1 → Inv P O z.1) := by
  induction h with
  | new own => exact ⟨fun _ => rfl, fun h => ⟨fun _ h => (by cases h), fun _ h => (by cases h), h⟩⟩
  | step z y log s _ ho hq hl ih =>
    obtain ⟨x, log0⟩ := z
    dsimp only at ih ho hq ⊢
    rcases ho with ho | ⟨hi, hs⟩
    · have hx := ih.2 ho
      obtain ⟨log', b1, b2⟩ := stored_step P O E x y log0 s ih.1 hx hq
      rw [hl] at b1; cases b1
      exact ⟨b2, fun _ => inv_step P O E x y s hq hx⟩
    · -- the step is a callback: give the host no own property, which changes nothing else
      have key : Stored y log ∧ y.h.inst = none := by
        cases s with
        | micro => cases hs
        | op s =>
          cases s with
          | attr n s =>
            obtain ⟨new, b1, b2⟩ := stored_attr P O x y log0 n s ih.1 hq
            unfold stepL at hl
            have hq' : stepP P O x (.attr n s) = .ok y := hq
            simp only [hq', b1, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq, true_and] at hl
            rw [← hl]
            refine ⟨b2, ?_⟩
            simp only [stepQ, stepP] at hq
            unfold changeAttr at hq
            dsimp only at hq
            split at hq
            · simp only [pure, Except.pure, Except.ok.injEq] at hq; rw [← hq]; exact hi
            · split at hq
              · unfold attrChanged at hq
                obtain ⟨v, _, hq⟩ := except_bind_ok hq
                simp only [hi, pure, Except.pure, Except.ok.injEq] at hq
                rw [← hq]
              · simp only [pure, Except.pure, Except.ok.injEq] at hq; rw [← hq]; exact hi
          | connect =>
            unfold stepL at hl
            simp only [stepP, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at hl
            rw [← hl.1, ← hl.2]
            constructor
            · intro m
              unfold connectP connect
              dsimp only
              split <;> exact ih.1 m
            · unfold connectP connect
              dsimp only
              split <;> exact hi
          | disconnect =>
            unfold stepL at hl
            simp only [stepP, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at hl
            rw [← hl.1, ← hl.2]
            exact ⟨ih.1, hi⟩
          | _ => cases hs
      exact ⟨key.1, fun h => ⟨fun i e => (by rw [key.2] at e; cases e),
        fun i e => (by rw [key.2] at e; cases e), h⟩⟩
  | create z z' snip ts _ hq hc hi hl ih =>
    exact (createL_ok P O truthy snip (withQueue z.1 ts, z.2) z' ih.1 hi hc hl).2

/-- ce.prop.get for every element of `Reach`: `prop_get`, also for an element upgraded with own
    properties and for creations with a default slot, whose `children` value is stored
    (sec-host-connected steps 7.a and 9). `NoOwn` holds from the creation on when the creation has
    taken every own property (`created_with_own`), or when there was none. -/
theorem reach_get (P : PComp V) (O : Oracle V) (E : EqLaws O) (truthy : V → Bool) (z : LHost V)
    (h : Reach P O truthy z) (ho : NoOwn P z.1) (n : String) (hr : (defOf P.defs n).isSome = true) :
    (∀ i, z.1.h.inst = some i → P.isDeclared n = true →
      getPropP P O z.1 n = cur (instComp P z.1.bound) O i n ∧
      (Task.flush ∉ z.1.h.queue → getAttr n i.shown = some (getPropP P O z.1 n))) ∧
    (z.1.h.inst = none ∨ P.isDeclared n = false →
      getPropP P O z.1 n = (lastStored z.2 n).getD O.undefined) ∧
    getPropP P O z.1 n = required P O z n := by
  obtain ⟨hs, hx⟩ := reach_ok P O E truthy z h
  replace hx := hx ho
  have key : ∀ i, z.1.h.inst = some i → P.isDeclared n = true →
      getPropP P O z.1 n = cur (instComp P z.1.bound) O i n := fun i hi hd =>
    getPropP_inst P O z.1 i hi n hr hd
  have key2 : z.1.h.inst = none ∨ P.isDeclared n = false →
      getPropP P O z.1 n = (lastStored z.2 n).getD O.undefined := by
    intro hn
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hr
    have hd' : defOf (instComp P z.1.bound).defs n = some d := hd
    rw [← hs n]
    unfold getPropP getProp
    simp only [hd']
    cases hi : z.1.h.inst with
    | none => rfl
    | some i =>
      have h3 : (instComp P z.1.bound).isDeclared n = false := hn.resolve_left (by rw [hi]; simp)
      simp only [h3, Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun i hi hd => ⟨key i hi hd, fun hq => ?_⟩, key2, ?_⟩
  · rw [key i hi hd]
    exact (hx.clean i hi hq).shown n ((isDeclared_iff P.toComp n).mp hd)
  · unfold required
    cases hi : z.1.h.inst with
    | none => exact key2 (.inl hi)
    | some i =>
      dsimp only
      cases hd : P.isDeclared n with
      | true => exact key i hi hd
      | false => exact key2 (.inr hd)

/-- ce.prop.set-before and ce.lifecycle.reconnect for every element of `Reach`: a creation gives the
    instance the last stored value of every name, except that a slot snippet replaces a falsy value
    of `children` (ce.slot.children). -/
theorem reach_created (P : PComp V) (O : Oracle V) (E : EqLaws O) (truthy : V → Bool)
    (z z' : LHost V) (h : Reach P O truthy z) (snip : Option V) (ts : List Task)
    (hc : z.1.h.connected = true) (hi : z.1.h.inst = none)
    (hl : createL P O truthy snip (withQueue z.1 ts, z.2) = .ok z') (n : String) (v : V)
    (hs : lastStored z.2 n = some v) :
    (n ≠ "children" ∨ snip = none ∨ truthy v = true → CreatedWith P O z'.1 n v) ∧
    ∀ f, n = "children" → snip = some f → truthy v = false → CreatedWith P O z'.1 n f := by
  have hst := (reach_ok P O E truthy z h).1
  have hcr := (createL_ok P O truthy snip (withQueue z.1 ts, z.2) z' hst hi hc hl).1
  dsimp only at hcr
  obtain ⟨_, _, e3, e4, _⟩ := slot_frame truthy snip (withQueue z.1 ts)
  obtain ⟨ds, r, h', a1, a2, a3, a4, a5, _⟩ := create_any P O _ z'.1 (e3.trans hi) (e4.trans hc) hcr
  have go : ∀ w, getAttr n (slotChildren truthy snip (withQueue z.1 ts)).h.data = some w →
      CreatedWith P O z'.1 n w := fun w hw => by
    refine created_with P O z'.1 _ _ r a3 a4 a5 n w ?_
    rw [a2]
    exact (adopt_keeps O n P.defs { (slotChildren truthy snip (withQueue z.1 ts)).h with data := ds } w
      (initialDataL_keeps P O n w _ _ ds a1 hw)).1
  have hd : getAttr n z.1.h.data = some v := (hst n).trans hs
  constructor
  · intro hn
    refine go v ?_
    unfold slotChildren
    cases snip with
    | none => exact hd
    | some f =>
      dsimp only
      split
      · exact hd
      · rename_i ht
        have hne : n ≠ "children" := by
          rintro rfl
          rcases hn with hn | hn | hn
          · exact hn rfl
          · cases hn
          · apply ht
            show (getAttr "children" z.1.h.data).elim false truthy = true
            rw [hd]; exact hn
        exact (getAttr_setAttr_ne _ hne _).trans hd
  · rintro f rfl rfl ht
    refine go f ?_
    unfold slotChildren
    dsimp only
    have : (getAttr "children" (withQueue z.1 ts).h.data).elim false truthy = false := by
      show (getAttr "children" z.1.h.data).elim false truthy = false
      rw [hd]; exact ht
    rw [this]
    exact getAttr_setAttr_same _ _ _

/-! ## An attribute with the same value while other changes are pending -/

/-- When the reflect effect is not due, every out-of-date derived of a reflected prop has a value
    equal to the one it holds. -/
theorem not_due_same (P : PComp V) (O : Oracle V) (b : List String) (i : Inst V)
    (hok : InstOk (instComp P b) O i) (h : due P O b i = false) :
    i.changed = false ∧ ∀ m, i.stale.contains m = true → P.reflectsName m = true →
      ∃ c, getAttr m i.cache = some c ∧ O.sameValue c (instGet (instComp P b) O i.props m) = true := by
  unfold due at h
  constructor
  · cases hc : i.changed with
    | false => rfl
    | true => rw [evalAll_changed _ O _ i hc] at h; cases h
  · intro m hm hr
    have hmem := reflectsName_declared hr
    obtain ⟨c, hc⟩ := hok.cached m hmem
    refine ⟨c, hc, ?_⟩
    cases hs : O.sameValue c (instGet (instComp P b) O i.props m) with
    | true => rfl
    | false => rw [due_of_stale (instComp P b) O m hr c P.declared i hmem hm hc hs] at h; cases h

/-- SafeEquals does not distinguish more than the equality of the derived does, for a value that is
    equal to another one: `a` is not NaN when it equals `b` (sec-safeequals, sec-strictequals). -/
def MixLaw (O : Oracle V) : Prop :=
  ∀ a b c, O.sameValue a b = true → O.safeEq b c = true → O.sameValue a c = true

/-- ce.reflect.same-value over every program `ss`, with anything pending: when no reflected prop has
    changed since the reflect effect last ran (`hdue`: other props can have), and the attribute of a
    reflected declared prop is set to `s` without changing the prop (the converted value `v` is
    SafeEquals to the entry of the props record; or StrictEquals to the value of a prop whose
    assignments do not write the record), then the next flush leaves the attribute as it was set, and
    every other one. With `effect_writes` (a run of the effect writes every reflected prop) and
    `attrs_before_flush`, this is all that can happen to the attribute. -/
theorem same_value_pending (P : PComp V) (O : Oracle V) (E : EqLaws O) (L : DefinedLaws O)
    (M : MixLaw O) (ss : List (LStep V)) (x x1 y : PHost V)
    (hrun : runQ P O PHost.new ss = .ok x) (i : Inst V) (hi : x.h.inst = some i)
    (hdue : due P O x.bound i = false) (d : PropDef) (name s : String)
    (hd : AttrOf P.low P.defs (lower name) d) (hr : P.reflects d = true) (v : V)
    (hv : toProp O (some d) (some s) = .ok v)
    (hc : O.safeEq ((getAttr d.name i.props).getD O.undefined) v = true ∨
      (x.bound.contains d.name = false ∧ O.sameValue (getPropP P O x d.name) v = true))
    (h : changeAttr P O x name (some s) = .ok x1) (hf : Flushes P O x1 y) :
    getAttr (lower name) y.h.attrs = some s ∧ y.h.attrs = x1.h.attrs := by
  have hx := run_inv P O E ss _ x hrun (Inv.new P O)
  have hrec := defOf_mem hd.mem
  have hdecl := reflects_declared hr
  have hrn := reflectsName_of hd.mem hr
  have hmem := reflectsName_declared hrn
  obtain ⟨o1, _⟩ := hx.inst i hi
  obtain ⟨a1, a2, _, a4⟩ := attr_inst P O x x1 i hi name (some s) d hd (.inl rfl) v hv h
  have hdef := toProp_defined O L _ _ v hv
  obtain ⟨n1, n2⟩ := not_due_same P O x.bound i o1 hdue
  obtain ⟨c, hcc⟩ := o1.cached d.name hmem
  generalize hj : ({ i with
      props := setAttr d.name v i.props
      stale := if !O.safeEq ((getAttr d.name i.props).getD O.undefined) v && P.isDeclared d.name
        then d.name :: i.stale else i.stale
      restChanged := i.restChanged ||
        (!O.safeEq ((getAttr d.name i.props).getD O.undefined) v && !P.isDeclared d.name)
      changed := i.changed || (!O.safeEq ((getAttr d.name i.props).getD O.undefined) v &&
        x.bound.contains d.name && P.toComp.reflectsName d.name) } : Inst V) = j at a4
  have hpr : getAttr d.name j.props = some v := by rw [← hj]; exact getAttr_setAttr_same _ _ _
  -- the derived of the prop holds a value equal to `v` whenever it is out of date afterwards
  have hself : j.stale.contains d.name = true → O.sameValue c v = true := by
    intro hst
    cases hold : i.stale.contains d.name with
    | true =>
      obtain ⟨c', e1, e2⟩ := n2 d.name hold hrn
      rw [hcc] at e1; cases e1
      rcases hc with hc | ⟨_, hc⟩
      · -- the record held a value SafeEquals to `v`, so not undefined
        have hu : O.isUndefined ((getAttr d.name i.props).getD O.undefined) = false :=
          (E.safe.undef _ _ hc).trans hdef
        cases hg : getAttr d.name i.props with
        | none => rw [hg] at hu; simp only [Option.getD_none, E.safe.undefined] at hu; cases hu
        | some w =>
          rw [hg] at hu hc
          rw [instGet_some _ O _ _ w hg hu] at e2
          exact M _ _ _ e2 hc
      · rw [getPropP_inst P O x i hi d.name hrec hdecl] at hc
        unfold cur at hc
        rw [hold] at hc
        exact E.same _ _ _ e2 hc
    | false =>
      rcases hc with hc | ⟨_, hc⟩
      · rw [← hj] at hst
        simp only [hc, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hst
        rw [hold] at hst; cases hst
      · rw [getPropP_inst P O x i hi d.name hrec hdecl, cache_eq_cur _ O i d.name c hold hcc] at hc
        exact hc
  have hdue' : due P O x1.bound j = false := by
    rw [a1]
    refine not_due _ O P.declared j ?_ fun m hm hrm => ?_
    · rw [← hj]
      simp only [n1, Bool.false_or]
      rcases hc with hc | ⟨hc, _⟩ <;> rw [hc] <;> simp
    · by_cases e : m = d.name
      · subst e
        exact ⟨c, by rw [← hj]; exact hcc, by
          rw [instGet_some _ O _ _ v hpr hdef]; exact hself hm⟩
      · have hm' : i.stale.contains m = true := by
          rw [← hj] at hm
          dsimp only at hm
          split at hm
          · simpa [e] using hm
          · exact hm
        obtain ⟨c', e1, e2⟩ := n2 m hm' hrm
        refine ⟨c', by rw [← hj]; exact e1, ?_⟩
        rw [← e2, ← hj]
        unfold instGet
        rw [getAttr_setAttr_ne _ e]
  have h1 := ((due_withQueue hf j a4).2 hdue').1
  exact ⟨by rw [h1, a2]; exact getAttr_putAttr_same _ _ _, h1⟩

end SvelteElements.Pkg19CustomElements04
