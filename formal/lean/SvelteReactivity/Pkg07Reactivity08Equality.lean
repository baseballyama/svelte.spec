/-
  Annex D.1, package 07-reactivity-08: the requirements reactivity.equality.strict and reactivity.equality.nan, on the
  machine of `Pkg05DerivedEffects02Machine.lean`, whose sources and deriveds compare JavaScript values with StrictEquals
  (`jsEq`). This module adds assignments to a variable declared with `$state.raw`, next to those to a `$state` variable,
  and histories with both.

  The theorems hold for every program and every history (`VReach`): any functions of deriveds and effects, event handlers,
  flushes, disconnections and assignments. What the declarations compare with is not a definition of this module: the
  theorems speak about the state after a write, and about the runs that follow it.

  Clause references: sec-reactivity-equality, sec-strictequals, sec-internalset, sec-setderivedvalue, sec-createsource,
  sec-createderived, sec-assignderived, sec-createstateproxy.
-/
import SvelteReactivity.Pkg05DerivedEffects02Writes

namespace SvelteReactivity.Pkg07Reactivity08.Equality

open SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02

abbrev St := Pkg05DerivedEffects02.St
abbrev Graph := Pkg05DerivedEffects02.Graph
abbrev Op := Pkg05DerivedEffects02.Op
abbrev Inv {P : Type} [DecidableEq P] := Pkg05DerivedEffects02.Inv (P := P)
abbrev flush {P : Type} [DecidableEq P] := Pkg05DerivedEffects02.flush (P := P)
abbrev upd {P : Type} [DecidableEq P] := Pkg05DerivedEffects02.upd (P := P)

variable {P : Type}

/-- The value that an assignment `x = v` stores, and the state after creating it: `v` itself for a variable declared with
  `$state.raw`, and CreateStateProxy(v) (sec-createstateproxy) for one declared with `$state`. -/
def stored (raw : Bool) (v : JV P) (st : St P) : St P × JV P :=
  if raw then (st, v) else ((proxify v st {}).1, (proxify v st {}).2.1)

/-- An assignment `x = v` to the state variable of source `i` by code that is not the function of a derived: Set
  (sec-internalset), whose equality is that of the store of the machine. -/
def assignVar [DecidableEq P] (N : Ora P) (raw : Bool) (i : Nat) (v : JV P) (st : St P) : St P :=
  writeSrc N .none i (stored raw v st).2 (stored raw v st).1

/-- An operation of a history: one of the machine, or an event handler that performs `x = v`. -/
inductive VOp (P : Type) where
  | base (o : Op P)
  | assign (raw : Bool) (i : Nat) (v : JV P)

variable [DecidableEq P]

/-- Performs an operation. -/
def VOp.run (g : Graph P) (w : W P) : VOp P → W P
  | .base o => (o.run g w).1
  | .assign raw i v => { w with st := assignVar g.N raw i v w.st }

/-- Performs the operations of a history in order. -/
def runV (g : Graph P) (w : W P) (ops : List (VOp P)) : W P := ops.foldl (VOp.run g) w

/-- The states of the histories of a program. -/
def VReach (g : Graph P) (w : W P) : Prop := ∃ vals ops, w = runV g (W.init vals) ops

/-- The object that `v` is, if it is one, exists. -/
def Exists (st : St P) (v : JV P) : Prop := ∀ a, v = .obj a → a < st.heap.length

/-! ### The operations keep the invariant -/

theorem stored_quiet (raw : Bool) (v : JV P) (st : St P) : Quiet st.nsrc st (stored raw v st).1 := by
  unfold stored; split
  · exact Quiet.refl _ _
  · exact (proxify_quiet v st {} (Nat.le_refl _)).1

theorem assign_grows (N : Ora P) (raw : Bool) (i : Nat) (v : JV P) (st : St P) (hi : Inv N st) :
    Grows st (assignVar N raw i v st) ∧ Inv N (assignVar N raw i v st) := by
  have hq := stored_quiet raw v st
  obtain ⟨h1, h2⟩ := setS_grows N i (stored raw v st).2 (stored raw v st).1 (hq.inv hi)
  exact ⟨(hq.eval (k := 0)).toGrows.trans h1, h2⟩

theorem vop_ok (g : Graph P) (o : VOp P) {w : W P} (hw : WInv g.N w) : WInv g.N (o.run g w) ∧ Later w (o.run g w) := by
  cases o with
  | base o => exact op_ok g o hw
  | assign raw i v =>
    obtain ⟨a, b⟩ := assign_grows g.N raw i v w.st hw.st
    exact Later.ofSt hw a b

theorem runV_ok (g : Graph P) : ∀ (ops : List (VOp P)) {w : W P}, WInv g.N w → WInv g.N (runV g w ops) ∧ Later w (runV g w ops)
  | [], w, hw => ⟨hw, Later.refl w⟩
  | o :: ops, w, hw => by
    obtain ⟨a, b⟩ := vop_ok g o hw
    obtain ⟨c, d⟩ := runV_ok g ops a
    exact ⟨c, b.trans d⟩

theorem VReach.inv {g : Graph P} {w : W P} (h : VReach g w) : WInv g.N w := by
  obtain ⟨vals, ops, rfl⟩ := h
  exact (runV_ok g ops (init_winv g.N vals)).1

/-! ### What is stored -/

omit [DecidableEq P] in
theorem proxify_run (v : JV P) (st : St P) (r r' : Run P) :
    (proxify v st r).1 = (proxify v st r').1 ∧ (proxify v st r).2.1 = (proxify v st r').2.1 := by
  unfold proxify; split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- An assignment to a `$state` variable is the assignment of the machine, in an event handler and in the function of an
  effect. -/
theorem assignVar_state (N : Ora P) (up : Nat → St P → St P) {m : Mode} (hm : m.isDer = false) (i : Nat) (v : JV P) (st : St P)
    (r : Run P) : (Pkg05DerivedEffects02.step N up m (.set i v) st r).st = assignVar N false i v st := by
  obtain ⟨h1, h2⟩ := proxify_run v st r {}
  have h0 : (Mode.none).isDer = false := rfl
  simp [Pkg05DerivedEffects02.step, rejects, hm, assignVar, stored, writeSrc, h0, h1, h2]

omit [DecidableEq P] in
/-- Whether an assignment creates a state proxy: a `$state` variable is assigned a plain object. -/
theorem stored_cases (raw : Bool) (v : JV P) (st : St P) :
    stored raw v st = (st, v) ∨ (raw = false ∧ (∃ a ps, v = .obj a ∧ st.heap[a]? = some (.plain ps)) ∧
      (stored raw v st).2 = .obj st.heap.length) := by
  cases raw with
  | true => exact .inl rfl
  | false =>
    unfold stored proxify
    simp only [Bool.false_eq_true, ite_false]
    split
    · next a =>
      split
      · next ps h => exact .inr ⟨trivial, ⟨a, ps, rfl, h⟩, rfl⟩
      · exact .inl rfl
    · exact .inl rfl

/-! ### reactivity.equality.strict: a write of the same value -/

/-- **Writing a value that is `===` to the current value does nothing** (reactivity.equality.strict): for a variable of
  `$state` and of `$state.raw`, if the value to store is strictly equal to the value of the source, the state is the same: no
  value, no version, no status of a reaction. The hypothesis `he` says that an object held by the variable exists. -/
theorem same_write (N : Ora P) (raw : Bool) (i : Nat) (v : JV P) (st : St P) (he : Exists st (st.d.sval i))
    (h : jsEq N.toPrimOracle (stored raw v st).2 (st.d.sval i) = true) : assignVar N raw i v st = st := by
  rcases stored_cases raw v st with hs | ⟨-, -, hs⟩
  · rw [hs] at h
    simp only [assignVar, hs, writeSrc, Mode.isDer, Bool.false_eq_true, ite_false, XM.setS, XM.XGraph.srcEquals, store]
    simp only at h
    rw [h]; rfl
  · rw [hs] at h
    cases hv : st.d.sval i with
    | obj b =>
      rw [hv] at h
      have := he b hv
      simp only [jsEq, decide_eq_true_eq] at h; omega
    | undef => rw [hv] at h; cases h
    | prim p => rw [hv] at h; cases h

/-- **So it schedules nothing and runs nothing again**: whatever operations follow, their effect is the one that they have
  without the write, for every value, every number of runs of every effect and of evaluations of every derived. -/
theorem same_write_unobservable (g : Graph P) (w : W P) (raw : Bool) (i : Nat) (v : JV P) (he : Exists w.st (w.st.d.sval i))
    (h : jsEq g.N.toPrimOracle (stored raw v w.st).2 (w.st.d.sval i) = true) (ops : List (VOp P)) :
    runV g w (.assign raw i v :: ops) = runV g w ops := by
  show runV g { w with st := assignVar g.N raw i v w.st } ops = _
  rw [same_write g.N raw i v w.st he h]

/-- In particular, if no effect has anything to do, a flush after the write runs nothing. -/
theorem same_write_flush (g : Graph P) (w : W P) (hs : Settled g w) (raw : Bool) (i : Nat) (v : JV P)
    (he : Exists w.st (w.st.d.sval i)) (h : jsEq g.N.toPrimOracle (stored raw v w.st).2 (w.st.d.sval i) = true) (n : Nat) :
    runV g w [.assign raw i v, .base (.flush n)] = w := by
  rw [same_write_unobservable g w raw i v he h]
  exact flush_settled g w hs n

/-- The same for an assignment to a derived: when the assigned value is strictly equal to the value of the derived, brought up
  to date, only that update happens. -/
theorem same_override (g : Graph P) (d : Nat) (v w : JV P) (st : St P)
    (hv : (upd g d { st with asn := fset st.asn d (st.asn d + 1) }).d.dval d = some (.ok w))
    (h : jsEq g.N.toPrimOracle v w = true) : assignSt g d v st = upd g d { st with asn := fset st.asn d (st.asn d + 1) } := by
  have h' : (store g.N).strictEq v w = true := h
  simp only [assignSt, XM.assignStep]
  rw [show (Pkg05DerivedEffects02.upd g d { st with asn := fset st.asn d (st.asn d + 1) }).d.dval d = some (.ok w) from hv]
  simp only [h', ite_true]

/-! ### A write of another value -/

/-- **Writing a value that is not `===` to the current value is a change**, for `$state` and `$state.raw` (reactivity.equality.strict,
  sec-internalset): the source holds the value, with a new version; every effect that depends on it runs in the next flush;
  and a derived that was up to date and depends on it is evaluated by its next read. With `same_write` this makes
  StrictEquals, and no other relation, the equality of these sources. -/
theorem other_write (g : Graph P) {w : W P} (hw : WInv g.N w) (raw : Bool) (i : Nat) (hi : i < w.st.nsrc) (v : JV P)
    (h : jsEq g.N.toPrimOracle (stored raw v w.st).2 (w.st.d.sval i) = false) :
    let w1 := (VOp.assign raw i v).run g w
    w1.st.d.sval i = (stored raw v w.st).2 ∧ w.st.d.sver i < w1.st.d.sver i ∧
    (∀ e n, e < g.nEff → (∃ dp ∈ w.edeps e, dp.sig = .src i) → w.eruns e < (flush g (n + 1) w1).eruns e) ∧
    (∀ d, XM.fresh w.st.d (.der d) → (∃ dp ∈ w.st.d.deps d, dp.sig = .src i) →
      w.st.d.runs d < (readSt g d w1.st).d.runs d) := by
  intro w1
  obtain ⟨hw1, hl⟩ : WInv g.N w1 ∧ Later w w1 := vop_ok g (.assign raw i v) hw
  have hq := stored_quiet raw v w.st
  have hd1 : w1.st.d = { (stored raw v w.st).1.d with
      sval := fset (stored raw v w.st).1.d.sval i (stored raw v w.st).2,
      sver := fset (stored raw v w.st).1.d.sver i ((stored raw v w.st).1.d.wv + 1), wv := (stored raw v w.st).1.d.wv + 1 } := by
    show (assignVar g.N raw i v w.st).d = _
    have hs := hq.sval i hi
    simp [assignVar, writeSrc, Mode.isDer, XM.setS, XM.XGraph.srcEquals, store, hs, h]
  have hver : w.st.d.sver i < w1.st.d.sver i := by
    rw [hd1]; simp only [fset_same, hq.wv]; have := hw.st.sverLe i; omega
  refine ⟨by rw [hd1]; simp, hver, fun e n he hdep => ?_, fun d hf hdep => ?_⟩
  · obtain ⟨dp, hd, hs⟩ := hdep
    have h1 : w.eruns e < (round g w1).eruns e :=
      visits_run g e i (List.range g.nEff) (w := w1) hw1 (List.mem_range.mpr he)
        ⟨dp, hd, hs, by
          have := (hw.recs e dp hd).1; rw [hs] at this; simp only [XM.DS.curVer] at this
          exact Nat.lt_of_le_of_lt this hver⟩
    simp only [flush, Pkg05DerivedEffects02.flush]
    split
    · exact h1
    · have h2 := (flush_ok g n (visits_ok g (List.range g.nEff) hw1).1).2.eff e
      have h3 : (round g w1).eruns e ≤ (Pkg05DerivedEffects02.flush g n (round g w1)).eruns e := by
        rcases h2 with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact Nat.le_of_eq h2.symm
        · exact Nat.le_of_lt h2
      omega
  · obtain ⟨dp, hd, hs⟩ := hdep
    obtain ⟨hE, _, hf', _⟩ := read_ok g d hw1.st
    refine (changed_reruns (hl.st.trans hE.toGrows) hf hf' ⟨dp, hd, ?_⟩).1
    have := hE.toGrows.ver (.src i)
    rw [hs]; simp only [XM.DS.curVer] at this ⊢; omega

omit [DecidableEq P] in
/-- A state variable that is assigned a plain object always changes: the value is a new state proxy
  (state.proxy, reactivity.equality.object-identity), while `$state.raw` compares the object itself. -/
theorem plain_object_changes (N : Ora P) (i a : Nat) (ps : List (String × JV P)) (st : St P) (he : Exists st (st.d.sval i))
    (h : st.heap[a]? = some (.plain ps)) : jsEq N.toPrimOracle (stored false (.obj a) st).2 (st.d.sval i) = false := by
  rcases stored_cases false (.obj a) st with hs | ⟨-, -, hs⟩
  · simp [stored, proxify, h] at hs
    have := congrArg List.length (congrArg Pkg05DerivedEffects02.St.heap hs.1)
    simp at this
  · rw [hs]
    cases hv : st.d.sval i with
    | obj b => have := he b hv; simp only [jsEq, decide_eq_false_iff_not]; omega
    | _ => rfl

/-! ### Deriveds -/

/-- **The equality of a derived** (reactivity.equality.strict): for a derived declared with `$derived(e)` and one declared with
  `$derived.by(f)`, whatever the function is, an evaluation that gives a value strictly equal to the value of the derived keeps the
  value and the version, and then no effect that depends on this derived alone runs again; an evaluation that
  gives any other value, or throws, stores it with a new version, and then every such effect runs again. -/
theorem derived_equality (g : Graph P) {w : W P} (hw : WInv g.N w) (j e : Nat) (hran : w.eran e = true)
    (hne : w.edeps e ≠ []) (hdep : ∀ dp ∈ w.edeps e, dp.sig = .der j ∧ dp.ver = w.st.d.dver j)
    (hrun : (upd g j w.st).d.runs j ≠ w.st.d.runs j) :
    ∃ res, (upd g j w.st).last j = some res ∧
      (((upd g j w.st).d.dver j = w.st.d.dver j ∧ (upd g j w.st).d.dval j = w.st.d.dval j ∧ (Pkg05DerivedEffects02.visit g w e).eruns e = w.eruns e) ↔
        ∃ old new, w.st.d.dval j = some (.ok old) ∧ res = .ok new ∧ jsEq g.N.toPrimOracle new old = true) ∧
      ((Pkg05DerivedEffects02.visit g w e).eruns e ≠ w.eruns e ↔
        ¬ ∃ old new, w.st.d.dval j = some (.ok old) ∧ res = .ok new ∧ jsEq g.N.toPrimOracle new old = true) := by
  have hr : 0 < w.st.rd j := by
    obtain ⟨dp, l, hl⟩ := List.exists_cons_of_ne_nil hne
    have hm : dp ∈ w.edeps e := by rw [hl]; exact List.mem_cons_self ..
    exact (hw.recs e dp hm).2 j (hdep dp hm).1
  obtain ⟨v1, v2, v3⟩ := version_iff g hw.st j (.inl hr)
  have v4 := effect_reruns_iff g hw e j hran hne hdep
  obtain ⟨res, hres⟩ : ∃ res, (upd g j w.st).last j = some res := by
    by_cases hs : Pkg05DerivedEffects02.Same g j w.st
    · rcases hs with h | ⟨res, h, -⟩
      · exact absurd h hrun
      · exact ⟨res, h⟩
    · obtain ⟨res, h, -⟩ := v3 hs; exact ⟨res, h⟩
  have key : Pkg05DerivedEffects02.Same g j w.st ↔
      ∃ old new, w.st.d.dval j = some (.ok old) ∧ res = .ok new ∧ jsEq g.N.toPrimOracle new old = true := by
    constructor
    · rintro (h | ⟨res', h1, h2⟩)
      · exact absurd h hrun
      · rw [hres] at h1; cases h1
        unfold same at h2
        split at h2
        · next old new h3 => exact ⟨old, new, h3, rfl, h2⟩
        · cases h2
    · rintro ⟨old, new, h1, h2, h3⟩
      exact .inr ⟨res, hres, by rw [h1, h2]; exact h3⟩
  exact ⟨res, hres, ⟨fun h => key.mp (v4.mp h.2.2), fun h => ⟨v1.mpr (key.mpr h), v2 (key.mpr h), v4.mpr (key.mpr h)⟩⟩,
    by rw [Ne, v4, key]⟩

/-! ### reactivity.equality.nan -/

/-- **`NaN` over `NaN` is a change** (reactivity.equality.nan). `nan` is a primitive for which IsStrictlyEqual(`nan`, `nan`) is false
  (ECMA-262: `NaN`). When the source of a variable of `$state` or `$state.raw` holds it and it is written again, the source has a
  new version, every effect that depends on it runs in the next flush, and every up-to-date derived that depends on it is evaluated
  by its next read. -/
theorem nan_write (g : Graph P) {w : W P} (hw : WInv g.N w) (raw : Bool) (i : Nat) (hi : i < w.st.nsrc) (nan : P)
    (hnan : g.N.strictEq nan nan = false) (hv : w.st.d.sval i = .prim nan) :
    let w1 := (VOp.assign raw i (.prim nan)).run g w
    w1.st.d.sval i = .prim nan ∧ w.st.d.sver i < w1.st.d.sver i ∧
    (∀ e n, e < g.nEff → (∃ dp ∈ w.edeps e, dp.sig = .src i) → w.eruns e < (flush g (n + 1) w1).eruns e) ∧
    (∀ d, XM.fresh w.st.d (.der d) → (∃ dp ∈ w.st.d.deps d, dp.sig = .src i) →
      w.st.d.runs d < (readSt g d w1.st).d.runs d) := by
  have hs : (stored raw (.prim nan) w.st).2 = .prim nan := by cases raw <;> rfl
  have := other_write g hw raw i hi (.prim nan) (by rw [hs, hv]; exact hnan)
  rw [hs] at this; exact this

/-- The same in a derived: a derived that holds `NaN` and is evaluated to `NaN` changes, and an effect that depends on it alone runs
  again. -/
theorem nan_derived (g : Graph P) {w : W P} (hw : WInv g.N w) (j e : Nat) (nan : P) (hnan : g.N.strictEq nan nan = false)
    (hran : w.eran e = true) (hne : w.edeps e ≠ []) (hdep : ∀ dp ∈ w.edeps e, dp.sig = .der j ∧ dp.ver = w.st.d.dver j)
    (hrun : (upd g j w.st).d.runs j ≠ w.st.d.runs j) (hv : w.st.d.dval j = some (.ok (.prim nan)))
    (hl : (upd g j w.st).last j = some (.ok (.prim nan))) : (Pkg05DerivedEffects02.visit g w e).eruns e ≠ w.eruns e := by
  obtain ⟨res, h1, -, h2⟩ := derived_equality g hw j e hran hne hdep hrun
  rw [h2]
  rintro ⟨old, new, h3, h4, h5⟩
  rw [hl] at h1; cases h1; cases h4
  rw [hv] at h3; cases h3
  exact absurd h5 (by simp [jsEq, hnan])

end SvelteReactivity.Pkg07Reactivity08.Equality
