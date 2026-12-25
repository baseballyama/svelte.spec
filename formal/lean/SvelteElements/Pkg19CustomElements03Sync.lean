/-
  Annex D.12 (SvelteElements), package "19-custom-elements-03": a bound prop of an instance
  (ce.prop.record) reads what the props record holds for it, in every state that a program reaches
  from a new element. With it, ce.prop.set-boolean, ce.prop.set-no-conversion and ce.prop.record are
  stated without the hypothesis that the props record held another value before.
-/
import SvelteElements.Pkg19CustomElements03Settle

namespace SvelteElements.Pkg19CustomElements03

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext

variable {V : Type}

/-! ## SafeEquals -/

/-- What the theorems use of SafeEquals (sec-safeequals): it is transitive, and a value SafeEquals to
    undefined is undefined. It is not reflexive (an object is not SafeEquals to itself). -/
structure SafeLaws (O : Oracle V) : Prop where
  trans : ∀ a b c, O.safeEq a b = true → O.safeEq b c = true → O.safeEq a c = true
  undef : ∀ a b, O.safeEq a b = true → O.isUndefined a = O.isUndefined b
  undefined : O.isUndefined O.undefined = true

/-- The same value, or values that SafeEquals does not distinguish (`0` and `-0`). -/
def Agree (O : Oracle V) (a b : V) : Prop := a = b ∨ O.safeEq a b = true

theorem Agree.trans {O : Oracle V} (L : SafeLaws O) {a b c : V} (h1 : Agree O a b)
    (h2 : Agree O b c) : Agree O a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact .inr h1
    · exact .inr (L.trans _ _ _ h1 h2)

/-- A write of a value SafeEquals to the one of the record does not change what is read from the
    record (sec-setinstanceprop, sec-propvalue). -/
theorem instGet_write (C : CE.Comp V) (O : Oracle V) (L : SafeLaws O) (r : List (String × V))
    (n : String) (v : V) (h : O.safeEq ((getAttr n r).getD O.undefined) v = true) :
    Agree O (instGet C O r n) (instGet C O (setAttr n v r) n) := by
  have hu := L.undef _ _ h
  unfold instGet
  rw [getAttr_setAttr_same]
  cases hg : getAttr n r with
  | none =>
    rw [hg] at h hu
    simp only [Option.getD_none] at h hu
    rw [L.undefined] at hu
    simp only [← hu, ↓reduceIte]
    cases C.fallback n with
    | none => exact .inr h
    | some f => exact .inl rfl
  | some o =>
    rw [hg] at h hu
    simp only [Option.getD_some] at h hu
    simp only [← hu]
    split
    · cases C.fallback n with
      | none => exact .inr h
      | some f => exact .inl rfl
    · exact .inr h

/-! ## The invariant -/

/-- Every bound prop of the instance is a declared prop and reads the value of the props record (with
    the fallback for undefined, sec-propvalue). -/
def InSync (P : PComp V) (O : Oracle V) (x : PHost V) : Prop :=
  ∀ i, x.h.inst = some i → ∀ n, x.bound.contains n = true → P.isDeclared n = true ∧
    Agree O (cur (instComp P x.bound) O i n) (instGet (instComp P x.bound) O i.props n)

theorem InSync.congr {P : PComp V} {O : Oracle V} {x y : PHost V} (hx : InSync P O x)
    (hi : y.h.inst = x.h.inst) (hb : y.bound = x.bound) : InSync P O y := by
  intro i h n hn
  rw [hi] at h; rw [hb] at hn ⊢
  exact hx i h n hn

theorem instGet_ne (C : CE.Comp V) (O : Oracle V) (r : List (String × V)) (n m : String) (v : V)
    (h : m ≠ n) : instGet C O (setAttr n v r) m = instGet C O r m := by
  unfold instGet; rw [getAttr_setAttr_ne _ h]

theorem sync_writeB (P : PComp V) (O : Oracle V) (L : SafeLaws O) (x : PHost V) (i : Inst V)
    (hi : x.h.inst = some i) (n : String) (v : V) (hx : InSync P O x) :
    InSync P O (writeB P O x i n v) := by
  obtain ⟨b, _, _, _, _, _, i', w1, w2, _, _, w5, w6, w7⟩ := writeB_spec P O x i n v
  intro j hj m hm
  rw [w1] at hj; cases hj
  rw [b] at hm ⊢
  obtain ⟨hd, ha⟩ := hx i hi m hm
  refine ⟨hd, ?_⟩
  by_cases e : m = n
  · subst e
    cases hq : O.safeEq ((getAttr m i.props).getD O.undefined) v with
    | false =>
      left
      unfold cur
      rw [(w6 hq).2.1 hd]
      simp
    | true =>
      obtain ⟨_, s, _⟩ := w7 hq
      unfold cur at ha ⊢
      rw [s, w5]
      cases hs : i.stale.contains m with
      | true => exact .inl rfl
      | false =>
        rw [hs] at ha
        simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢
        cases hc : getAttr m i.cache with
        | none => exact .inl rfl
        | some c =>
          rw [hc] at ha
          rw [w2]
          exact Agree.trans L ha (instGet_write _ O L i.props m v hq)
  · have hs : i'.stale.contains m = i.stale.contains m := by
      cases hq : O.safeEq ((getAttr n i.props).getD O.undefined) v with
      | true => rw [(w7 hq).2.1]
      | false =>
        cases hdn : P.isDeclared n with
        | true =>
          rw [(w6 hq).2.1 hdn]
          simp [e]
        | false => rw [((w6 hq).2.2 hdn).2]
    have h1 : instGet (instComp P x.bound) O i'.props m = instGet (instComp P x.bound) O i.props m := by
      rw [w2]; exact instGet_ne _ O _ _ _ _ e
    have h2 : cur (instComp P x.bound) O i' m = cur (instComp P x.bound) O i m := by
      unfold cur; rw [hs, w5, h1]
    rw [h1, h2]; exact ha

/-- A local assignment changes the value of no other prop (props.reassign.local). -/
theorem cur_assignProp_ne (C : CE.Comp V) (O : Oracle V) (i : Inst V) (n m : String) (v : V)
    (h : m ≠ n) : cur C O (assignProp C O i n v) m = cur C O i m := by
  rw [← cur_evalProp C O i n m]
  have key : ∀ j : Inst V, ∀ ch : Bool,
      cur C O { j with cache := setAttr n v j.cache, stale := j.stale.filter (· != n), changed := ch } m
        = cur C O j m := by
    intro j ch
    have hs : (j.stale.filter (· != n)).contains m = j.stale.contains m := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_filter]
      simp [h]
    unfold cur
    simp only [hs, getAttr_setAttr_ne _ h]
  unfold assignProp
  dsimp only
  split <;> split <;> first | rfl | exact key _ _

theorem sync_local (P : PComp V) (O : Oracle V) (x y : PHost V) (i : Inst V)
    (hi : x.h.inst = some i) (n : String) (v : V) (hn : x.bound.contains n = false)
    (hy : y.h.inst = some (assignProp (instComp P x.bound) O i n v)) (hb : y.bound = x.bound)
    (hx : InSync P O x) : InSync P O y := by
  intro j hj m hm
  rw [hy] at hj; cases hj
  rw [hb] at hm ⊢
  have e : m ≠ n := by rintro rfl; rw [hn] at hm; cases hm
  rw [cur_assignProp_ne _ O i n m v e, (assignProp_props _ O i n v).1]
  exact hx i hi m hm

theorem sync_flush (P : PComp V) (O : Oracle V) (x y : PHost V) (h0 : Host V)
    (hi0 : h0.inst = x.h.inst) (hf : CE.flush (instComp P x.bound) O h0 = .ok y.h)
    (hb : y.bound = x.bound) (hx : InSync P O x) : InSync P O y := by
  intro j hj m hm
  cases hi : h0.inst with
  | none =>
    unfold CE.flush at hf
    rw [hi] at hf
    simp only [pure, Except.pure, Except.ok.injEq] at hf
    rw [← hf, hi] at hj; cases hj
  | some i =>
    obtain ⟨_, ⟨k, z1, z2, _, _, z5⟩, _⟩ := flush_reflects _ O _ _ i hi hf
    rw [hj] at z1; cases z1
    rw [hb] at hm ⊢
    rw [z2, z5]
    exact hx i (hi0.symm.trans hi) m hm

theorem sync_create (P : PComp V) (O : Oracle V) (x y : PHost V) (h : createP P O x = .ok y)
    (hx : InSync P O x) : InSync P O y := by
  by_cases hc : (x.h.connected && x.h.inst.isNone) = true
  · have h1 := (Bool.and_eq_true _ _).mp hc
    have hi : x.h.inst = none := by simpa using h1.2
    obtain ⟨_, _, i', _, _, _, c4, c5, _, _, _, _, c8, _⟩ := createP_spec P O x y hi h1.1 h
    intro j hj m hm
    rw [create_bound P O x y hi h1.1 h j hj m] at hm
    have hd := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hm).1).1
    rw [c4] at hj; cases hj
    exact ⟨hd, .inl (by rw [c8, c5])⟩
  · unfold createP at h
    simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact hx

theorem sync_task (P : PComp V) (O : Oracle V) (x y : PHost V) (t : Task)
    (h : runTaskP P O x t = .ok y) (hx : InSync P O x) : InSync P O y := by
  cases t with
  | create => exact sync_create P O x y h hx
  | destroy =>
    simp only [runTaskP, pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold destroy
    split
    · intro i hi; cases hi
    · exact hx
  | flush =>
    unfold runTaskP flushP at h
    obtain ⟨h', hf, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact sync_flush P O x _ x.h rfl hf rfl hx

theorem sync_drain (P : PComp V) (O : Oracle V) :
    ∀ (k : Nat) (x y : PHost V), drainP P O k x = .ok y → InSync P O x → InSync P O y
  | 0, x, y, h, hx => by
    simp only [drainP, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact hx
  | k + 1, x, y, h, hx => by
    unfold drainP at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact hx
    · obtain ⟨z, h1, h2⟩ := except_bind_ok h
      exact sync_drain P O k z y h2 (sync_task P O _ z _ h1 (hx.congr rfl rfl))

theorem sync_flushSync (P : PComp V) (O : Oracle V) (x y : PHost V)
    (h : flushSyncP P O x = .ok y) (hx : InSync P O x) : InSync P O y := by
  unfold flushSyncP at h
  obtain ⟨h', hf, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  unfold flushSync at hf
  refine sync_flush P O x _ _ ?_ hf rfl hx
  rfl

theorem sync_attr (P : PComp V) (O : Oracle V) (L : SafeLaws O) (x y : PHost V) (name : String)
    (s : Option String) (h : changeAttr P O x name s = .ok y) (hx : InSync P O x) :
    InSync P O y := by
  unfold changeAttr at h
  dsimp only at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact hx
  · split at h
    · unfold attrChanged at h
      obtain ⟨v, _, h⟩ := except_bind_ok h
      dsimp only at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        rw [← h]; exact hx.congr rfl rfl
      · rename_i i hi
        simp only [pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        refine sync_writeB P O L _ i ?_ _ v ?_
        · exact hi
        · exact hx.congr rfl rfl
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact hx.congr rfl rfl

theorem sync_setProp (P : PComp V) (O : Oracle V) (L : SafeLaws O) (x y : PHost V) (name : String)
    (v : V) (h : setPropP P O x name v = .ok y) (hx : InSync P O x) : InSync P O y := by
  unfold setPropP at h
  split at h
  · rename_i d _
    dsimp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact hx.congr rfl rfl
    · rename_i i hi
      split at h
      · refine sync_flushSync P O _ y h ?_
        unfold writeRef
        split
        · refine sync_writeB P O L _ i ?_ _ _ ?_
          · exact hi
          · exact hx.congr rfl rfl
        · rename_i hb
          exact sync_local P O x _ i hi name (localV P name _) (by simpa using hb) rfl rfl hx
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        refine sync_writeB P O L _ i ?_ _ _ ?_
        · exact hi
        · exact hx.congr rfl rfl
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact hx.congr rfl rfl

theorem sync_assign (P : PComp V) (O : Oracle V) (L : SafeLaws O) (x : PHost V) (name : String)
    (v : V) (hx : InSync P O x) : InSync P O (assignP P O x name v) := by
  unfold assignP
  split
  · exact hx
  · rename_i i hi
    split
    · exact sync_writeB P O L x i hi name v hx
    · rename_i hb
      refine sync_local P O x _ i hi name (localV P name v) (by simpa using hb) ?_ rfl hx
      unfold selfAssign
      rw [hi]
      simp only
      split
      · rfl
      · exact schedule_inst _

theorem sync_step (P : PComp V) (O : Oracle V) (L : SafeLaws O) (x y : PHost V) (s : PStep V)
    (h : stepP P O x s = .ok y) (hx : InSync P O x) : InSync P O y := by
  cases s with
  | attr n s => exact sync_attr P O L x y n s h hx
  | setProp n v => exact sync_setProp P O L x y n v h hx
  | assign n v =>
    simp only [stepP, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact sync_assign P O L x n v hx
  | read n =>
    simp only [stepP, pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold readPropP readProp
    split
    · rename_i d i _ hi
      split
      · intro j hj m hm
        cases hj
        show _ ∧ Agree O (cur (instComp P x.bound) O (evalProp (instComp P x.bound) O i n) m)
          (instGet (instComp P x.bound) O (evalProp (instComp P x.bound) O i n).props m)
        rw [cur_evalProp, (evalProp_props _ O i n).1]
        exact hx i hi m hm
      · exact hx
    · exact hx
  | connect =>
    simp only [stepP, pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold connectP connect
    dsimp only
    split <;> exact hx.congr rfl rfl
  | disconnect =>
    simp only [stepP, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hx.congr rfl rfl
  | settle => exact sync_drain P O _ x y h hx
  | flush => exact sync_flushSync P O x y h hx

theorem sync_run (P : PComp V) (O : Oracle V) (L : SafeLaws O) :
    ∀ (ss : List (PStep V)) (x y : PHost V), runP P O x ss = .ok y → InSync P O x → InSync P O y
  | [], x, y, h, hx => by
    simp only [runP, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact hx
  | s :: ss, x, y, h, hx => by
    unfold runP at h
    obtain ⟨z, h1, h2⟩ := except_bind_ok h
    exact sync_run P O L ss z y h2 (sync_step P O L x z s h1 hx)

/-- ce.prop.record: after any program on a new element, a bound prop reads the value that the props
    record holds for it (its fallback or undefined when that is undefined). -/
theorem bound_reads_record (P : PComp V) (O : Oracle V) (L : SafeLaws O) (ss : List (PStep V))
    (x : PHost V) (hr : runP P O PHost.new ss = .ok x) : InSync P O x :=
  sync_run P O L ss _ x hr fun _ h => by cases h

/-! ## The requirements, in every state that a program reaches -/

/-- ce.prop.record: after any program, an assignment of the component to a bound prop writes the
    record, and the prop reads the assigned value (a value SafeEquals to it when the record held
    one); undefined reads as the fallback in runes mode. -/
theorem assign_bound (P : PComp V) (O : Oracle V) (L : SafeLaws O) (ss : List (PStep V))
    (x : PHost V) (hr : runP P O PHost.new ss = .ok x) (i : Inst V) (hi : x.h.inst = some i)
    (n : String) (hb : x.bound.contains n = true) (v : V) :
    ∃ i', (assignP P O x n v).h.inst = some i' ∧ i'.props = setAttr n v i.props ∧
      Agree O (cur (instComp P x.bound) O i' n) (instGet (instComp P x.bound) O (setAttr n v i.props) n) ∧
      (O.isUndefined v = false → Agree O (cur (instComp P x.bound) O i' n) v) := by
  have hs := bound_reads_record P O L ss x hr
  have hd := (hs i hi n hb).1
  obtain ⟨b, i', a1, _, _, a4, _⟩ := assignP_spec P O x i hi n hd v
  have h1 := (sync_assign P O L x n v hs i' a1 n (by rw [b]; exact hb)).2
  rw [b, (a4 hb).1] at h1
  refine ⟨i', a1, (a4 hb).1, h1, fun hv => ?_⟩
  rw [instGet_some _ O _ n v (getAttr_setAttr_same _ _ _) hv] at h1
  exact h1

/-- ce.prop.set-boolean, ce.prop.set-no-conversion: after any program, setting the property of a
    bound prop writes the converted value to the props record, and the property of the element, which
    is what the DOM shows, reads that value. -/
theorem setProp_bound (P : PComp V) (O : Oracle V) (L : SafeLaws O) (ss : List (PStep V))
    (x x' : PHost V) (hr : runP P O PHost.new ss = .ok x) (i : Inst V) (hi : x.h.inst = some i)
    (d : PropDef) (name : String) (hd : defOf P.defs name = some d)
    (hb : x.bound.contains name = true) (v : V) (h : setPropP P O x name v = .ok x') :
    ∃ i', x'.h.inst = some i' ∧
      i'.props = setAttr name (accV P O name (coerce O (some d) v)) i.props ∧
      getAttr name i'.shown = some (getPropP P O x' name) ∧
      Agree O (getPropP P O x' name) (accV P O name (coerce O (some d) v)) := by
  have hs := bound_reads_record P O L ss x hr
  have hdecl := (hs i hi name hb).1
  obtain ⟨b, _, _, s4⟩ := setProp_passes P O x x' d name v hd h
  obtain ⟨_, i', a2, _, a4, a5, _, a7, _⟩ := s4 i hi hdecl
  obtain ⟨p, _⟩ := a7 hb
  have h1 := (sync_setProp P O L x x' name v h hs i' a2 name (by rw [b]; exact hb)).2
  rw [b, instGet_accV P O x.bound i'.props name _ hb (by rw [p]; exact getAttr_setAttr_same _ _ _),
    ← a4] at h1
  exact ⟨i', a2, p, a5, h1⟩

/-- ce.prop.set-boolean, for every state that a program reaches from a new element: setting the
    property of a prop of type `"Boolean"` to a value `v` that is not a Boolean stores `B`, true if
    `v` is neither undefined nor null and false otherwise. With an instance, a declared prop, bound
    or not, is `B` when the assignment returns: the property of the element reads it and the DOM
    shows it; for a bound prop, and for a prop that is not declared, the props record holds it. -/
theorem boolean_prop_passes (P : PComp V) (O : Oracle V) (L : SafeLaws O) (B : BoolLaws O)
    (hp : ∀ b, P.proxy (O.bool b) = O.bool b)
    (ss : List (PStep V)) (x x' : PHost V) (hr : runP P O PHost.new ss = .ok x) (d : PropDef)
    (name : String) (v : V) (hd : defOf P.defs name = some d) (ht : d.type = some .boolean)
    (hv : O.asBool v = none) (h : setPropP P O x name v = .ok x') :
    getAttr name x'.h.data = some (O.bool (!O.isNullish v)) ∧
    ∀ i, x.h.inst = some i → ∃ i', x'.h.inst = some i' ∧
      (P.isDeclared name = true → getPropP P O x' name = O.bool (!O.isNullish v) ∧
        getAttr name i'.shown = some (O.bool (!O.isNullish v))) ∧
      (P.isDeclared name = false ∨ x.bound.contains name = true →
        getAttr name i'.props = some (O.bool (!O.isNullish v))) := by
  obtain ⟨b1, b2, b3, _⟩ := boolean_prop_set P O B hp x x' d name v hd ht hv h
  obtain ⟨_, _, s3, s4⟩ := setProp_passes P O x x' d name v hd h
  have hacc : accV P O name (coerce O (some d) v) = O.bool (!O.isNullish v) := by
    rw [coerce_boolean O d ht v hv]; unfold accV accValue; simp [B.defined]
  have hs := bound_reads_record P O L ss x hr
  cases hi : x.h.inst with
  | none => exact ⟨(b1 hi).2, fun i h => by cases h⟩
  | some i =>
    cases hdecl : P.isDeclared name with
    | false =>
      obtain ⟨_, i', a2, _⟩ := s3 i hi hdecl
      obtain ⟨p1, p2⟩ := b2 i hi hdecl
      exact ⟨p1, fun _ _ => ⟨i', a2, fun h => (by cases h), fun _ => p2 i' a2⟩⟩
    | true =>
      cases hb : x.bound.contains name with
      | false =>
        obtain ⟨p1, p2, i', p3, p4⟩ := b3 i hi hdecl hb
        exact ⟨p1, fun _ _ => ⟨i', p3, fun _ => ⟨p2, p4⟩, fun h => by simp at h⟩⟩
      | true =>
        obtain ⟨i', a, p, sh, ag⟩ := setProp_bound P O L ss x x' hr i hi d name hd hb v h
        rw [hacc] at p ag
        have hg : getPropP P O x' name = O.bool (!O.isNullish v) :=
          ag.elim id (B.safe _ _)
        obtain ⟨_, _, _, _, _, _, a6, _⟩ := s4 i hi hdecl
        rw [coerce_boolean O d ht v hv, hg] at a6
        rw [hg] at sh
        exact ⟨a6.elim id id, fun _ _ => ⟨i', a, fun _ => ⟨hg, sh⟩,
          fun _ => by rw [p]; exact getAttr_setAttr_same _ _ _⟩⟩

/-- ce.prop.set-no-conversion, for every state that a program reaches from a new element, a declared
    prop of another type or without type, and a value `v` other than undefined: when the assignment
    returns, the property of the element and the DOM have `v` itself, or a value that the prop held
    and that the equality of the prop does not distinguish from `v` (StrictEquals for a local prop,
    SafeEquals for a bound one). The exception is WritePropReference step 3 (bindable.assign.proxy): a
    prop with `$bindable()` that is not bound has MaybeProxy(v) (`localV`), a state proxy when `v` is an
    array or a plain object. -/
theorem other_prop_passes (P : PComp V) (O : Oracle V) (L : SafeLaws O) (ss : List (PStep V))
    (x x' : PHost V) (hr : runP P O PHost.new ss = .ok x) (i : Inst V) (hi : x.h.inst = some i)
    (d : PropDef) (name : String) (v : V) (hd : defOf P.defs name = some d)
    (ht : d.type ≠ some .boolean) (hdecl : P.isDeclared name = true) (hv : O.isUndefined v = false)
    (h : setPropP P O x name v = .ok x') :
    ∃ i' w, x'.h.inst = some i' ∧ getPropP P O x' name = w ∧ getAttr name i'.shown = some w ∧
      (x.bound.contains name = true → w = v ∨ O.safeEq w v = true) ∧
      (x.bound.contains name = false → w = localV P name v ∨ O.sameValue (localV P name v) w = true) ∧
      ((P.runes = false ∨ name ∉ P.bindable) → localV P name v = v) := by
  obtain ⟨q1, _, _, q4⟩ := other_prop_set P O x x' d name v hd ht h
  obtain ⟨i', a, sh, _, _, lo⟩ := q4 i hi hdecl
  refine ⟨i', _, a, rfl, sh, fun hb => ?_, fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨_, _, _, _, ag⟩ := setProp_bound P O L ss x x' hr i hi d name hd hb v h
    rw [coerce_other O d ht v, q1 hv] at ag
    exact ag
  · rw [q1 hv] at lo; exact lo hb
  · unfold localV
    rcases hb with hb | hb <;> simp [hb]

end SvelteElements.Pkg19CustomElements03
