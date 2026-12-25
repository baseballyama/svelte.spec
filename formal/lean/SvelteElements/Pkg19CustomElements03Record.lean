/-
  Annex D.12 (SvelteElements), package "19-custom-elements-03": the props record of an instance
  under assignments (ce.prop.record), over every program from the creation of the instance, and the
  theorems of `Pkg19CustomElements03Proofs.lean` carried from a connection to the end of the
  microtasks that it queues (ce.attr.change-before, ce.lifecycle.attributes).
-/
import SvelteElements.Pkg19CustomElements03Proofs

namespace SvelteElements.Pkg19CustomElements03

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext

variable {V : Type}

/-! ## One assignment -/

/-- ce.prop.record, for the state `x`: what an assignment of the hosted component to a declared prop
    does. For a bound prop the props record gets the value, which the prop then reads (when it
    differs, SafeEquals, from the one there; undefined reads as the fallback in runes mode); for
    another prop the record is unchanged and the prop reads the assigned value (`localV`; or a value StrictEquals
    to it that it held). The DOM changes at the next flush in both cases. -/
theorem assignP_spec (P : PComp V) (O : Oracle V) (x : PHost V) (i : Inst V)
    (hi : x.h.inst = some i) (n : String) (hdecl : P.isDeclared n = true) (v : V) :
    (assignP P O x n v).bound = x.bound ∧
    ∃ i', (assignP P O x n v).h.inst = some i' ∧ i'.gen = i.gen ∧ i'.shown = i.shown ∧
      (x.bound.contains n = true → i'.props = setAttr n v i.props ∧
        (O.safeEq ((getAttr n i.props).getD O.undefined) v = false → O.isUndefined v = false →
          cur (instComp P x.bound) O i' n = v)) ∧
      (x.bound.contains n = false → i'.props = i.props ∧
        (cur (instComp P x.bound) O i' n = localV P n v ∨
          O.sameValue (localV P n v) (cur (instComp P x.bound) O i' n) = true)) := by
  unfold assignP
  simp only [hi]
  cases hb : x.bound.contains n with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨b, _, _, _, _, _, i', w1, w2, w3, w4, _, w6, _⟩ := writeB_spec P O x i n v
    refine ⟨b, i', w1, w4, w3, fun _ => ⟨w2, fun hq hu => ?_⟩, fun h => by cases h⟩
    obtain ⟨_, q2, _⟩ := w6 hq
    unfold cur
    rw [q2 hdecl]
    simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    exact instGet_some _ _ _ _ _ (by rw [w2]; exact getAttr_setAttr_same _ _ _) hu
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨p1, p2, p3⟩ := assignProp_props (instComp P x.bound) O i n (localV P n v)
    have hinst : (selfAssign (instComp P x.bound) O x.h n (localV P n v)).inst =
        some (assignProp (instComp P x.bound) O i n (localV P n v)) := by
      unfold selfAssign
      rw [hi]
      simp only
      split
      · rfl
      · exact schedule_inst _
    exact ⟨trivial, _, hinst, p3, p2, fun h => (by cases h), fun _ => ⟨p1, cur_assignProp _ O i n _⟩⟩

/-- ce.prop.record: the props that are bound in a new instance are the bindable declared props (every
    declared prop in legacy mode) for which its props record has a property. -/
theorem create_bound (P : PComp V) (O : Oracle V) (x x' : PHost V) (hi : x.h.inst = none)
    (hc : x.h.connected = true) (h : createP P O x = .ok x') (i : Inst V)
    (hi' : x'.h.inst = some i) (n : String) :
    x'.bound.contains n = (P.canBind n && (getAttr n i.props).isSome) := by
  obtain ⟨ds, r, i', _, c2, c3, c4, c5, _⟩ := createP_spec P O x x' hi hc h
  rw [hi'] at c4; cases c4
  rw [c5, (initRecord_spec P O n _ _ r c3).2, c2, Bool.eq_iff_iff, List.contains_iff_mem]
  unfold boundAt
  rw [List.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : P.canBind n = true := ((Bool.and_eq_true _ _).mp h).1
    exact (isDeclared_iff P.toComp n).mp ((Bool.and_eq_true _ _).mp h1).1

/-! ## Programs -/

/-- `y` comes from `x` by operations that keep the instance (with its bound props and the names of
    its props record), destroy it, or create one with a new generation
    (sec-custom-element-lifecycle). -/
structure Life (x y : PHost V) : Prop where
  gens : x.h.nextGen ≤ y.h.nextGen
  inst : ∀ i', y.h.inst = some i' →
    (∃ i, x.h.inst = some i ∧ i'.gen = i.gen ∧ y.bound = x.bound ∧
      ∀ n, (getAttr n i.props).isSome = true → (getAttr n i'.props).isSome = true) ∨
    x.h.nextGen ≤ i'.gen

theorem Life.refl (x : PHost V) : Life x x :=
  ⟨Nat.le_refl _, fun i hi => .inl ⟨i, hi, rfl, rfl, fun _ h => h⟩⟩

theorem Life.trans {x y z : PHost V} (h1 : Life x y) (h2 : Life y z) : Life x z := by
  refine ⟨Nat.le_trans h1.gens h2.gens, fun i'' hi'' => ?_⟩
  rcases h2.inst i'' hi'' with ⟨i', hi', g, b, p⟩ | h
  · rcases h1.inst i' hi' with ⟨i, hi, g', b', p'⟩ | h
    · exact .inl ⟨i, hi, g.trans g', b.trans b', fun n h => p n (p' n h)⟩
    · exact .inr (by rw [g]; exact h)
  · exact .inr (Nat.le_trans h1.gens h)

/-- An operation that keeps the instance. -/
theorem Life.keep {x y : PHost V} (hg : y.h.nextGen = x.h.nextGen) (hb : y.bound = x.bound)
    (h : ∀ i', y.h.inst = some i' → ∃ i, x.h.inst = some i ∧ i'.gen = i.gen ∧
      ∀ n, (getAttr n i.props).isSome = true → (getAttr n i'.props).isSome = true) : Life x y :=
  ⟨Nat.le_of_eq hg.symm, fun i' hi' => by
    obtain ⟨i, a, b, c⟩ := h i' hi'
    exact .inl ⟨i, a, b, hb, c⟩⟩

theorem isSome_setAttr {W : Type} (k n : String) (v : W) (l : List (String × W))
    (h : (getAttr n l).isSome = true) : (getAttr n (setAttr k v l)).isSome = true := by
  by_cases e : n = k
  · subst e; rw [getAttr_setAttr_same]; rfl
  · rw [getAttr_setAttr_ne _ e]; exact h

theorem life_writeB (P : PComp V) (O : Oracle V) (x : PHost V) (i : Inst V)
    (hi : x.h.inst = some i) (n : String) (v : V) : Life x (writeB P O x i n v) := by
  obtain ⟨b, _, _, _, _, b5, i', w1, w2, _, w4, _⟩ := writeB_spec P O x i n v
  refine Life.keep b5 b fun j hj => ?_
  rw [w1] at hj; cases hj
  exact ⟨i, hi, w4, fun m hm => by rw [w2]; exact isSome_setAttr _ _ _ _ hm⟩

theorem life_flush (P : PComp V) (O : Oracle V) (x x' : PHost V) (h0 : Host V)
    (hg : h0.nextGen = x.h.nextGen) (hi0 : h0.inst = x.h.inst)
    (hf : CE.flush (instComp P x.bound) O h0 = .ok x'.h) (hb : x'.bound = x.bound) : Life x x' := by
  have hn : x'.h.nextGen = h0.nextGen := by
    unfold CE.flush at hf
    split at hf
    · simp only [pure, Except.pure, Except.ok.injEq] at hf; rw [← hf]
    · dsimp only at hf
      split at hf
      · exact (reflect_inst _ O _ _ hf).2.2.1
      · simp only [pure, Except.pure, Except.ok.injEq] at hf; rw [← hf]
  refine Life.keep (hn.trans hg) hb fun i' hi' => ?_
  cases hi : h0.inst with
  | none =>
    unfold CE.flush at hf
    rw [hi] at hf
    simp only [pure, Except.pure, Except.ok.injEq] at hf
    rw [← hf, hi] at hi'; cases hi'
  | some i =>
    obtain ⟨_, ⟨j, z1, z2, _, z4, _⟩, _⟩ := flush_reflects _ O _ _ i hi hf
    rw [hi'] at z1; cases z1
    exact ⟨i, hi0.symm.trans hi, z4, fun n hn => by rw [z2]; exact hn⟩

theorem life_create (P : PComp V) (O : Oracle V) (x x' : PHost V) (h : createP P O x = .ok x') :
    Life x x' := by
  by_cases hc : (x.h.connected && x.h.inst.isNone) = true
  · have h1 := (Bool.and_eq_true _ _).mp hc
    have hi : x.h.inst = none := by simpa using h1.2
    obtain ⟨_, _, i', _, _, _, c4, _, c6, c7, _⟩ := createP_spec P O x x' hi h1.1 h
    refine ⟨by rw [c7]; exact Nat.le_succ _, fun j hj => ?_⟩
    rw [c4] at hj; cases hj
    exact .inr (Nat.le_of_eq c6.symm)
  · unfold createP at h
    simp only [hc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact Life.refl x

theorem life_queue (x : PHost V) (q : List Task) : Life x { x with h := { x.h with queue := q } } :=
  Life.keep rfl rfl fun i hi => ⟨i, hi, rfl, fun _ h => h⟩

theorem life_task (P : PComp V) (O : Oracle V) (x x' : PHost V) (t : Task)
    (h : runTaskP P O x t = .ok x') : Life x x' := by
  cases t with
  | create => exact life_create P O x x' h
  | destroy =>
    simp only [runTaskP, pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold destroy
    split
    · exact Life.keep rfl rfl fun i hi => by cases hi
    · exact Life.refl x
  | flush =>
    unfold runTaskP flushP at h
    obtain ⟨h', hf, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact life_flush P O x _ x.h rfl rfl hf rfl

theorem life_drain (P : PComp V) (O : Oracle V) :
    ∀ (k : Nat) (x x' : PHost V), drainP P O k x = .ok x' → Life x x'
  | 0, x, x', h => by
    simp only [drainP, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact Life.refl x
  | k + 1, x, x', h => by
    unfold drainP at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact Life.refl x
    · obtain ⟨y, h1, h2⟩ := except_bind_ok h
      exact ((life_queue x _).trans (life_task P O _ y _ h1)).trans (life_drain P O k y x' h2)

theorem life_attr (P : PComp V) (O : Oracle V) (x x' : PHost V) (name : String) (s : Option String)
    (h : changeAttr P O x name s = .ok x') : Life x x' := by
  unfold changeAttr at h
  dsimp only at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact Life.refl x
  · split at h
    · have hv := h
      unfold attrChanged at hv
      obtain ⟨v, hv, _⟩ := except_bind_ok hv
      obtain ⟨y, r1, _, r3, _, _, _, r7, r8, r9⟩ := attrChanged_ok P O _ _ _ v hv
      rw [h] at r1; cases r1
      refine Life.keep r7 r3 fun i' hi' => ?_
      rcases hx : x.h.inst with _ | i
      · rw [(r8 hx).1] at hi'; cases hi'
      · obtain ⟨j, w1, _, w3, w4, _⟩ := r9 i hx
        rw [hi'] at w1; cases w1
        exact ⟨i, rfl, w3, fun n hn => by rw [w4]; exact isSome_setAttr _ _ _ _ hn⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact Life.keep rfl rfl fun i hi => ⟨i, hi, rfl, fun _ h => h⟩

theorem life_setProp (P : PComp V) (O : Oracle V) (x x' : PHost V) (name : String) (v : V)
    (h : setPropP P O x name v = .ok x') : Life x x' := by
  unfold setPropP at h
  split at h
  · rename_i d hd
    dsimp only at h
    have h0 : Life x { x with h := { x.h with data := setAttr name (coerce O (some d) v) x.h.data } } :=
      Life.keep rfl rfl fun i hi => ⟨i, hi, rfl, fun _ h => h⟩
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact h0
    · rename_i i hi
      split at h
      · refine h0.trans ?_
        have h1 : Life { x with h := { x.h with data := setAttr name (coerce O (some d) v) x.h.data } }
            (writeRef P O { x with h := { x.h with data := setAttr name (coerce O (some d) v) x.h.data } }
              i name (accV P O name (coerce O (some d) v))) := by
          unfold writeRef
          split
          · exact life_writeB P O
              { x with h := { x.h with data := setAttr name (coerce O (some d) v) x.h.data } } i hi _ _
          · obtain ⟨p1, _, p3⟩ := assignProp_props (instComp P x.bound) O i name
              (localV P name (accV P O name (coerce O (some d) v)))
            refine Life.keep rfl rfl fun j hj => ?_
            cases hj
            exact ⟨i, hi, p3, fun n hn => by rw [p1]; exact hn⟩
        refine h1.trans ?_
        unfold flushSyncP at h
        obtain ⟨h', hf, h⟩ := except_bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        unfold flushSync at hf
        refine life_flush P O _ _ _ ?_ ?_ hf rfl <;> rfl
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        exact h0.trans (life_writeB P O
          { x with h := { x.h with data := setAttr name (coerce O (some d) v) x.h.data } } i hi _ _)
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact Life.keep rfl rfl fun i hi => ⟨i, hi, rfl, fun _ h => h⟩

theorem life_step (P : PComp V) (O : Oracle V) (x x' : PHost V) (s : PStep V)
    (h : stepP P O x s = .ok x') : Life x x' := by
  cases s with
  | attr n s => exact life_attr P O x x' n s h
  | setProp n v => exact life_setProp P O x x' n v h
  | assign n v =>
    simp only [stepP, pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold assignP
    split
    · exact Life.refl x
    · rename_i i hi
      split
      · exact life_writeB P O x i hi n v
      · obtain ⟨p1, _, p3⟩ := assignProp_props (instComp P x.bound) O i n (localV P n v)
        have e : (selfAssign (instComp P x.bound) O x.h n (localV P n v)).inst =
              some (assignProp (instComp P x.bound) O i n (localV P n v)) ∧
            (selfAssign (instComp P x.bound) O x.h n (localV P n v)).nextGen = x.h.nextGen := by
          unfold selfAssign
          rw [hi]
          simp only
          split
          · exact ⟨rfl, rfl⟩
          · obtain ⟨_, _, _, s4, _, s6⟩ := schedule_frame
              { x.h with inst := some (assignProp (instComp P x.bound) O i n (localV P n v)) }
            exact ⟨s4, s6⟩
        refine Life.keep e.2 rfl fun j hj => ?_
        rw [e.1] at hj; cases hj
        exact ⟨i, hi, p3, fun m hm => by rw [p1]; exact hm⟩
  | read n =>
    simp only [stepP, pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold readPropP readProp
    split
    · rename_i d i _ hi
      split
      · obtain ⟨p1, _, p3, _⟩ := evalProp_props (instComp P x.bound) O i n
        refine Life.keep rfl rfl fun j hj => ?_
        cases hj
        exact ⟨i, hi, p3, fun m hm => by rw [p1]; exact hm⟩
      · exact Life.refl x
    · exact Life.refl x
  | connect =>
    simp only [stepP, pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold connectP connect
    dsimp only
    split <;> exact Life.keep rfl rfl fun i hi => ⟨i, hi, rfl, fun _ h => h⟩
  | disconnect =>
    simp only [stepP, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact Life.keep rfl rfl fun i hi => ⟨i, hi, rfl, fun _ h => h⟩
  | settle => exact life_drain P O _ x x' h
  | flush =>
    unfold stepP flushSyncP at h
    obtain ⟨h', hf, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold flushSync at hf
    refine life_flush P O _ _ _ ?_ ?_ hf rfl <;> rfl

theorem life_run (P : PComp V) (O : Oracle V) :
    ∀ (ss : List (PStep V)) (x x' : PHost V), runP P O x ss = .ok x' → Life x x'
  | [], x, x', h => by
    simp only [runP, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact Life.refl x
  | s :: ss, x, x', h => by
    unfold runP at h
    obtain ⟨y, h1, h2⟩ := except_bind_ok h
    exact (life_step P O x y s h1).trans (life_run P O ss y x' h2)

/-- ce.prop.record. Let an instance be created (`i1`), and let `x` be the state after any program
    `ss` (attributes, property writes, assignments, connections, microtasks, flushes) in which that
    instance still exists (`i`, of the same generation). For a declared prop `n` that is bindable
    (every declared prop in legacy mode) and for which the props record had a property when the
    instance was created, an assignment of the component, and the accessor of the instance through a
    write of the element's property, write the props record. For every other declared prop they
    leave the whole props record as it is, and the prop reads the assigned value (`localV`: as a
    state proxy when it is an array or a plain object and the prop has `$bindable()`,
    bindable.assign.proxy): a local assignment (props.reassign.local). -/
theorem prop_record (P : PComp V) (O : Oracle V) (x0 x1 x : PHost V) (i1 i : Inst V)
    (h0 : x0.h.inst = none) (hc : x0.h.connected = true) (h1 : createP P O x0 = .ok x1)
    (hi1 : x1.h.inst = some i1) (ss : List (PStep V)) (hr : runP P O x1 ss = .ok x)
    (hi : x.h.inst = some i) (hg : i.gen = i1.gen) (n : String) (hdecl : P.isDeclared n = true)
    (v : V) :
    let w := match defOf P.defs n with | some d => accV P O n (coerce O (some d) v) | none => v
    (((P.runes = false ∨ n ∈ P.bindable) ∧ (getAttr n i1.props).isSome = true) →
      (∃ i', (assignP P O x n v).h.inst = some i' ∧ i'.props = setAttr n v i.props) ∧
      ∀ x', (defOf P.defs n).isSome = true → setPropP P O x n v = .ok x' →
        ∃ i', x'.h.inst = some i' ∧ i'.props = setAttr n w i.props) ∧
    (¬ ((P.runes = false ∨ n ∈ P.bindable) ∧ (getAttr n i1.props).isSome = true) →
      (∃ i', (assignP P O x n v).h.inst = some i' ∧ i'.props = i.props ∧
        (cur (instComp P x.bound) O i' n = localV P n v ∨
          O.sameValue (localV P n v) (cur (instComp P x.bound) O i' n) = true)) ∧
      ∀ x', (defOf P.defs n).isSome = true → setPropP P O x n v = .ok x' →
        ∃ i', x'.h.inst = some i' ∧ i'.props = i.props ∧
          (getPropP P O x' n = localV P n w ∨
            O.sameValue (localV P n w) (getPropP P O x' n) = true)) := by
  obtain ⟨_, _, j, _, _, _, c4, _, c6, c7, _⟩ := createP_spec P O x0 x1 h0 hc h1
  rw [hi1] at c4; cases c4
  have hb1 := create_bound P O x0 x1 h0 hc h1 i1 hi1 n
  have hb : x.bound = x1.bound := by
    rcases (life_run P O ss x1 x hr).inst i hi with ⟨_, _, _, hb, _⟩ | h
    · exact hb
    · rw [hg, c6, c7] at h; exact absurd h (Nat.not_succ_le_self _)
  have hiff : x.bound.contains n = true ↔
      ((P.runes = false ∨ n ∈ P.bindable) ∧ (getAttr n i1.props).isSome = true) := by
    rw [hb, hb1]
    simp [PComp.canBind, hdecl]
  obtain ⟨_, i', a1, _, _, a4, a5⟩ := assignP_spec P O x i hi n hdecl v
  intro w
  refine ⟨fun hB => ?_, fun hB => ?_⟩
  · have hB := hiff.mpr hB
    refine ⟨⟨i', a1, (a4 hB).1⟩, fun x' hd hs => ?_⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨_, _, _, s4⟩ := setProp_passes P O x x' d n v hd hs
    obtain ⟨_, k, k1, _, _, _, _, k6, _⟩ := s4 i hi hdecl
    refine ⟨k, k1, ?_⟩
    simp only [w, hd]
    exact (k6 hB).1
  · have hB : x.bound.contains n = false := by
      rw [Bool.eq_false_iff]; exact fun h => hB (hiff.mp h)
    refine ⟨⟨i', a1, a5 hB⟩, fun x' hd hs => ?_⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨_, _, _, s4⟩ := setProp_passes P O x x' d n v hd hs
    obtain ⟨_, k, k1, _, _, _, _, _, k7⟩ := s4 i hi hdecl
    refine ⟨k, k1, ?_⟩
    simp only [w, hd]
    exact k7 hB

/-! ## Property writes of Boolean props -/

/-- What `boolean_prop_set` uses of StrictEquals and SafeEquals (sec-strictequals, sec-safeequals): a
    value equal to a Boolean is that Boolean; a Boolean is not undefined. -/
structure BoolLaws (O : Oracle V) : Prop where
  strict : ∀ b c, O.sameValue (O.bool b) c = true → c = O.bool b
  safe : ∀ b c, O.safeEq c (O.bool b) = true → c = O.bool b
  defined : ∀ b, O.isUndefined (O.bool b) = false
  undef : O.isUndefined O.undefined = true

/-- ce.prop.set-boolean: setting the property of a prop of type `"Boolean"` to a value `v` that is
    not a Boolean passes `B`, true if `v` is neither undefined nor null and false otherwise. Without
    an instance `B` is stored, and it is the prop of the instance created next (`create_stored`).
    With an instance and a prop that is not declared, `B` is stored and written to the props record.
    With a declared prop, the prop of the instance is `B` when the assignment returns: the property
    of the element reads it, the DOM shows it, and `B` is stored; for a bound prop (ce.prop.record)
    `B` is in the props record in every case, and the rest is stated when the record did not hold
    `B` before (`boolean_prop_passes` removes this condition). `hp`: MaybeProxy keeps Booleans. -/
theorem boolean_prop_set (P : PComp V) (O : Oracle V) (L : BoolLaws O)
    (hp : ∀ b, P.proxy (O.bool b) = O.bool b) (x x' : PHost V) (d : PropDef)
    (name : String) (v : V) (hd : defOf P.defs name = some d) (ht : d.type = some .boolean)
    (hv : O.asBool v = none) (h : setPropP P O x name v = .ok x') :
    (x.h.inst = none →
      x'.h.inst = none ∧ getAttr name x'.h.data = some (O.bool (!O.isNullish v))) ∧
    (∀ i, x.h.inst = some i → P.isDeclared name = false →
      Passed x' name (O.bool (!O.isNullish v))) ∧
    (∀ i, x.h.inst = some i → P.isDeclared name = true → x.bound.contains name = false →
      getAttr name x'.h.data = some (O.bool (!O.isNullish v)) ∧
        getPropP P O x' name = O.bool (!O.isNullish v) ∧
        ∃ i', x'.h.inst = some i' ∧ getAttr name i'.shown = some (O.bool (!O.isNullish v))) ∧
    (∀ i, x.h.inst = some i → P.isDeclared name = true → x.bound.contains name = true →
      (∃ i', x'.h.inst = some i' ∧ getAttr name i'.props = some (O.bool (!O.isNullish v)) ∧
        getAttr name i'.shown = some (getPropP P O x' name)) ∧
      (getAttr name i.props ≠ some (O.bool (!O.isNullish v)) →
        getAttr name x'.h.data = some (O.bool (!O.isNullish v)) ∧
          getPropP P O x' name = O.bool (!O.isNullish v))) := by
  obtain ⟨_, s2, s3, s4⟩ := setProp_passes P O x x' d name v hd h
  rw [coerce_boolean O d ht v hv] at s2 s3 s4
  have hacc : accV P O name (O.bool (!O.isNullish v)) = O.bool (!O.isNullish v) := by
    unfold accV accValue; simp [L.defined]
  have hloc : localV P name (O.bool (!O.isNullish v)) = O.bool (!O.isNullish v) := by
    unfold localV; split <;> simp [hp]
  refine ⟨fun hi => ⟨(s2 hi).1, (s2 hi).2.1⟩, fun i hi hdecl => ?_, fun i hi hdecl hb => ?_,
    fun i hi hdecl hb => ?_⟩
  · obtain ⟨a1, i', a2, _, _, a5, _⟩ := s3 i hi hdecl
    refine ⟨a1, fun j hj => ?_⟩
    rw [a2] at hj; cases hj; rw [a5]; exact getAttr_setAttr_same _ _ _
  · obtain ⟨_, i', a2, _, _, a5, a6, _, a8⟩ := s4 i hi hdecl
    have h1 : getPropP P O x' name = O.bool (!O.isNullish v) := by
      have := (a8 hb).2
      rw [hacc, hloc] at this
      rcases this with h | h
      · exact h
      · exact L.strict _ _ h
    rw [h1] at a5 a6
    exact ⟨a6.elim id id, h1, i', a2, a5⟩
  · obtain ⟨_, i', a2, _, _, a5, a6, a7, _⟩ := s4 i hi hdecl
    obtain ⟨b1, b2⟩ := a7 hb
    rw [hacc] at b1 b2
    refine ⟨⟨i', a2, by rw [b1]; exact getAttr_setAttr_same _ _ _, a5⟩, fun hne => ?_⟩
    have h1 : getPropP P O x' name = O.bool (!O.isNullish v) := by
      cases hq : O.safeEq ((getAttr name i.props).getD O.undefined) (O.bool (!O.isNullish v)) with
      | false => exact b2 hq
      | true =>
        have h2 := L.safe _ _ hq
        cases hg : getAttr name i.props with
        | none =>
          rw [hg] at h2
          simp only [Option.getD_none] at h2
          have h3 := L.defined (!O.isNullish v)
          rw [← h2, L.undef] at h3; cases h3
        | some c =>
          rw [hg] at h2 hne
          simp only [Option.getD_some] at h2
          exact absurd (congrArg some h2) hne
    rw [h1] at a6
    exact ⟨a6.elim id id, h1⟩

end SvelteElements.Pkg19CustomElements03
