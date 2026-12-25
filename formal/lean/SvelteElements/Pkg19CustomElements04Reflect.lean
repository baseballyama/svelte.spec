/-
  Annex D.12 (SvelteElements), package "19-custom-elements-04": reflection over programs
  (sec-custom-element-reflection): when the reflect effect runs (`Runs`: at the creation of the
  instance, and at a flush that finds a reflected prop changed), what it writes (`effect_writes`,
  `reflect_boolean`, `reflect_json`, `reflect_plain`), and, for each operation, whether the next
  flush runs it (ce.reflect.initial, ce.reflect.update, ce.reflect.same-value).
-/
import SvelteElements.Pkg19CustomElements04Inv

namespace SvelteElements.Pkg19CustomElements04

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Pkg19CustomElements03

variable {V : Type}

/-- The reflected props have distinct names and distinct attributes. The names are the keys of an
    object; when two reflected props have the same attribute, the last one written stays, in an order
    that is implementation-defined (sec-custom-element-reflection). -/
structure Distinct (P : PComp V) : Prop where
  attrs : ((P.defs.filter P.reflects).map PropDef.observed).Nodup
  names : ((P.defs.filter P.reflects).map PropDef.name).Nodup

/-- The host with another queue of microtasks. -/
def withQueue (x : PHost V) (q : List Task) : PHost V := { x with h := { x.h with queue := q } }

/-- `y` is the host `x` after a flush, whatever started it (`step_flushes`): the microtask flush
    or `flushSync()` (sec-flush, batch.microtask). -/
def Flushes (P : PComp V) (O : Oracle V) (x y : PHost V) : Prop :=
  ∃ q, flushP P O (withQueue x q) = .ok y

/-- The reflect effect runs between `x` and `y`: `y` is the host after the microtask that creates
    the instance, or after a flush that finds the value of a reflected prop changed
    (sec-createreflecteffect step 1). -/
inductive Runs (P : PComp V) (O : Oracle V) (x y : PHost V) : Prop where
  | create (q : List Task) : x.h.inst = none → x.h.connected = true →
      createP P O (withQueue x q) = .ok y → Runs P O x y
  | flush (q : List Task) (i : Inst V) : x.h.inst = some i → due P O x.bound i = true →
      flushP P O (withQueue x q) = .ok y → Runs P O x y

/-! ## Flushes in programs -/

/-- `flushSync()`, the microtask flush alone, and the end of the microtasks when only a flush is
    pending are flushes. -/
theorem step_flushes (P : PComp V) (O : Oracle V) (x y : PHost V) :
    (stepQ P O x (.op .flush) = .ok y → Flushes P O x y) ∧
    (∀ ts, x.h.queue = .flush :: ts → stepQ P O x .micro = .ok y → Flushes P O x y) ∧
    (x.h.queue = [.flush] → stepQ P O x (.op .settle) = .ok y → Flushes P O x y) := by
  refine ⟨fun h => ⟨_, flushSyncP_ok h⟩, fun ts hq h => ⟨ts, ?_⟩, fun hq h => ⟨[], ?_⟩⟩
  · unfold stepQ microP at h
    dsimp only at h
    rw [hq] at h
    exact h
  · unfold stepQ stepP settleP at h
    dsimp only at h
    rw [hq] at h
    simp only [List.length_singleton, drainP, hq, runTaskP] at h
    obtain ⟨z, h1, h2⟩ := except_bind_ok h
    have hz : z.h.queue = [] := (flush_frame _ O _ _ (flushP_ok h1).1).2.2.2.1
    rw [hz] at h2
    simp only [pure, Except.pure, Except.ok.injEq] at h2
    rw [← h2]; exact h1

theorem runQ_append (P : PComp V) (O : Oracle V) (s : LStep V) :
    ∀ (ss : List (LStep V)) (x y z : PHost V), runQ P O x ss = .ok y → stepQ P O y s = .ok z →
      runQ P O x (ss ++ [s]) = .ok z
  | [], x, y, z, h1, h2 => by
    simp only [runQ, pure, Except.pure, Except.ok.injEq] at h1
    subst h1
    simp only [List.nil_append, runQ, h2, bind, Except.bind, pure, Except.pure]
  | t :: ss, x, y, z, h1, h2 => by
    unfold runQ at h1
    obtain ⟨w, h3, h4⟩ := except_bind_ok h1
    simp only [List.cons_append, runQ, h3, bind, Except.bind]
    exact runQ_append P O s ss w y z h4 h2

/-! ## The value of a prop -/

/-- The property of a declared prop with a record reads the prop of the instance
    (sec-hostpropget step 2). -/
theorem getPropP_inst (P : PComp V) (O : Oracle V) (x : PHost V) (i : Inst V)
    (hi : x.h.inst = some i) (n : String) (hr : (defOf P.defs n).isSome = true)
    (hd : P.isDeclared n = true) : getPropP P O x n = cur (instComp P x.bound) O i n := by
  obtain ⟨d, hdf⟩ := Option.isSome_iff_exists.mp hr
  have hdf' : defOf (instComp P x.bound).defs n = some d := hdf
  have hd' : (instComp P x.bound).isDeclared n = true := hd
  unfold getPropP getProp
  simp only [hdf', hi, hd', ↓reduceIte]

theorem defOf_mem {defs : List PropDef} {d : PropDef} (h : d ∈ defs) :
    (defOf defs d.name).isSome = true := by
  unfold defOf
  rw [List.find?_isSome]
  exact ⟨d, h, by simp⟩

/-- ConvertHostValue toAttribute with the attribute write is the relation `WrittenAs`
    (sec-converthostvalue, ce.reflect.boolean, ce.reflect.json, ce.reflect.plain,
    ce.reflect.remove). -/
theorem toAttr_iff (O : Oracle V) (d : PropDef) (v : V) (a : Option String) :
    toAttr O d v = .ok a ↔ WrittenAs O d.type v a := by
  constructor
  · intro h
    unfold toAttr at h
    split at h
    · rename_i ht
      rw [ht]
      cases hb : O.asBool v with
      | some b =>
        cases b with
        | true =>
          simp only [hb, Option.getD_some, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
          rw [← h]; exact .booleanTrue hb
        | false =>
          simp only [hb, Option.getD_some, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
            Except.ok.injEq] at h
          rw [← h]; exact .booleanFalse hb
      | none =>
        cases hn : O.isNullish v with
        | true =>
          simp only [hb, hn, Option.getD_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure,
            Except.pure, Except.ok.injEq] at h
          rw [← h]; exact .booleanNullish hb hn
        | false =>
          simp only [hb, hn, Option.getD_none, Bool.not_false, ↓reduceIte, pure,
            Except.pure, Except.ok.injEq] at h
          rw [← h]; exact .booleanOther hb hn
    all_goals
      cases hn : O.isNullish v with
      | true =>
        simp only [hn, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        refine .nullish ?_ hn
        simp_all
      | false =>
        simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
        first
          | (rename_i ht; rw [ht]; exact .json (by simp) hn h)
          | (cases hs : O.toString v with
             | error e => rw [hs] at h; cases h
             | ok s =>
               rw [hs] at h
               simp only [Except.map, Except.ok.injEq] at h
               rw [← h]
               refine .plain ?_ hn hs
               cases ht : d.type with
               | none => simp
               | some t => cases t <;> simp_all)
  · intro h
    unfold toAttr
    generalize d.type = t at h ⊢
    cases h with
    | booleanTrue h1 => simp [h1, pure, Except.pure]
    | booleanOther h1 h2 => simp [h1, h2, pure, Except.pure]
    | booleanFalse h1 => simp [h1, pure, Except.pure]
    | booleanNullish h1 h2 => simp [h1, h2, pure, Except.pure]
    | json h1 h2 h3 => rcases h1 with rfl | rfl <;> simp [h2, h3]
    | plain h1 h2 h3 => rcases h1 with rfl | rfl | rfl <;> simp [h2, h3, Except.map]
    | nullish h1 h2 =>
      cases t with
      | none => simp [h2, pure, Except.pure]
      | some t => cases t <;> first | exact absurd rfl h1 | simp [h2, pure, Except.pure]

/-! ## What the reflect effect writes -/

theorem due_withQueue {P : PComp V} {O : Oracle V} {x y : PHost V} (h : Flushes P O x y)
    (i : Inst V) (hi : x.h.inst = some i) :
    (due P O x.bound i = true → Runs P O x y) ∧
      (due P O x.bound i = false → y.h.attrs = x.h.attrs ∧ y.h.data = x.h.data) := by
  obtain ⟨q, hf⟩ := h
  refine ⟨fun hd => .flush q i hi hd hf, fun hd => ?_⟩
  obtain ⟨h1, _⟩ := flushP_ok hf
  exact (flush_attrs _ O (withQueue x q).h _ i hi h1).2 hd

/-- A flush does not change what the property of a declared prop reads (sec-flush). -/
theorem flushes_value (P : PComp V) (O : Oracle V) (x y : PHost V) (h : Flushes P O x y)
    (i : Inst V) (hi : x.h.inst = some i) (n : String) (hr : (defOf P.defs n).isSome = true)
    (hd : P.isDeclared n = true) :
    getPropP P O y n = getPropP P O x n ∧
      ∃ j, y.h.inst = some j ∧ getAttr n j.shown = some (getPropP P O x n) := by
  obtain ⟨q, hf⟩ := h
  obtain ⟨h1, h2⟩ := flushP_ok hf
  obtain ⟨_, ⟨j, z1, _, z3, _, z5⟩, _⟩ := flush_reflects _ O (withQueue x q).h _ i hi h1
  rw [getPropP_inst P O y j z1 n hr hd, getPropP_inst P O x i hi n hr hd, h2]
  exact ⟨z5 n, j, z1, by
    rw [z3]; exact snapshot_declared _ O i n ((isDeclared_iff P.toComp n).mp hd)⟩

/-- ce.reflect.initial, ce.reflect.update, sec-createreflecteffect: whenever the reflect effect runs,
    the attribute of every reflected declared prop is the value of the prop in the instance,
    converted (`WrittenAs`), and [[Data]] holds that value unconverted. -/
theorem effect_writes (P : PComp V) (O : Oracle V) (D : Distinct P) (x y : PHost V)
    (ho : ∀ d ∈ P.defs, getAttr d.name x.h.own = none) (h : Runs P O x y) (d : PropDef)
    (hd : d ∈ P.defs) (hr : P.reflects d = true) :
    Reflected P O y d (getPropP P O y d.name) := by
  have hdecl := reflects_declared hr
  have hrec := defOf_mem hd
  cases h with
  | create q hi hc h =>
    obtain ⟨ds, r, _, _, _, a4, _, _, _, _, a9⟩ := create_full P O (withQueue x q) y hi hc ho h
    obtain ⟨a, b1, b2, b3⟩ := reflectL_spec _ O _ P.defs _ _ _ _ a9 D.attrs D.names d hd hr
    rw [← getPropP_inst P O y _ a4 d.name hrec hdecl] at b1 b3
    exact ⟨rfl, b3, by rw [b2]; exact (toAttr_iff O d _ _).mp b1⟩
  | flush q i hi hdue h =>
    obtain ⟨h1, h2⟩ := flushP_ok h
    obtain ⟨a1, a2⟩ := (flush_attrs _ O (withQueue x q).h _ i hi h1).1 hdue D.attrs D.names d hd hr
    have hv := (flushes_value P O x y ⟨q, h⟩ i hi d.name hrec hdecl).1
    have hcur : cur (instComp P (withQueue x q).bound) O i d.name = getPropP P O y d.name := by
      rw [hv]; exact (getPropP_inst P O x i hi d.name hrec hdecl).symm
    rw [hcur] at a1 a2
    exact ⟨rfl, a2, (toAttr_iff O d _ _).mp a1⟩

/-- ce.reflect.boolean: whenever the reflect effect runs, the attribute of a reflected prop of type
    `"Boolean"` whose value is `v` is present with the empty String when `v` is true, or is not a
    Boolean and is neither undefined nor null; and it is removed when `v` is false, undefined or
    null. (`asBool v` is the Boolean that `v` is.) -/
theorem reflect_boolean (P : PComp V) (O : Oracle V) (D : Distinct P) (x y : PHost V)
    (ho : ∀ d ∈ P.defs, getAttr d.name x.h.own = none) (h : Runs P O x y) (d : PropDef)
    (hd : d ∈ P.defs) (hr : P.reflects d = true) (ht : d.type = some .boolean) :
    let v := getPropP P O y d.name
    ((O.asBool v = some true ∨ (O.asBool v = none ∧ O.isNullish v = false)) →
      getAttr d.observed y.h.attrs = some "") ∧
    ((O.asBool v = some false ∨ (O.asBool v = none ∧ O.isNullish v = true)) →
      getAttr d.observed y.h.attrs = none) := by
  intro v
  have h1 := (effect_writes P O D x y ho h d hd hr).2.2
  rw [ht] at h1
  change WrittenAs O (some .boolean) v _ at h1
  generalize getAttr d.observed y.h.attrs = a at h1 ⊢
  cases h1 <;> constructor <;> intro hv <;> simp_all

/-- ce.reflect.json: whenever the reflect effect runs, the attribute of a reflected prop of type
    `"Array"` or `"Object"` whose value `v` is not undefined or null is JSON.stringify of `v` (no
    attribute when that is undefined, and none for undefined and null, ce.reflect.remove). -/
theorem reflect_json (P : PComp V) (O : Oracle V) (D : Distinct P) (x y : PHost V)
    (ho : ∀ d ∈ P.defs, getAttr d.name x.h.own = none) (h : Runs P O x y) (d : PropDef)
    (hd : d ∈ P.defs) (hr : P.reflects d = true) (ht : d.type = some .array ∨ d.type = some .object) :
    let v := getPropP P O y d.name
    (O.isNullish v = false → O.jsonStringify v = .ok (getAttr d.observed y.h.attrs)) ∧
    (O.isNullish v = true → getAttr d.observed y.h.attrs = none) := by
  intro v
  have h1 := (effect_writes P O D x y ho h d hd hr).2.2
  change WrittenAs O d.type v _ at h1
  generalize getAttr d.observed y.h.attrs = a at h1 ⊢
  rcases ht with ht | ht <;> rw [ht] at h1 <;> cases h1 <;> constructor <;> intro hv <;> simp_all

/-- ce.reflect.plain: whenever the reflect effect runs, the attribute of a reflected prop of type
    `"Number"`, `"String"` or without type whose value `v` is not undefined or null is ToString of `v`
    (none for undefined and null, ce.reflect.remove). -/
theorem reflect_plain (P : PComp V) (O : Oracle V) (D : Distinct P) (x y : PHost V)
    (ho : ∀ d ∈ P.defs, getAttr d.name x.h.own = none) (h : Runs P O x y) (d : PropDef)
    (hd : d ∈ P.defs) (hr : P.reflects d = true)
    (ht : d.type = some .number ∨ d.type = some .string ∨ d.type = none) :
    let v := getPropP P O y d.name
    (O.isNullish v = false →
      ∃ s, O.toString v = .ok s ∧ getAttr d.observed y.h.attrs = some s) ∧
    (O.isNullish v = true → getAttr d.observed y.h.attrs = none) := by
  intro v
  have h1 := (effect_writes P O D x y ho h d hd hr).2.2
  change WrittenAs O d.type v _ at h1
  generalize getAttr d.observed y.h.attrs = a at h1 ⊢
  rcases ht with ht | ht | ht <;> rw [ht] at h1 <;> cases h1 <;> constructor <;> intro hv <;> simp_all

/-! ## When it runs -/

/-- A reflected prop whose value is not the one that the DOM shows (nor equal to it) has changed: the
    next flush runs the reflect effect. -/
theorem changed_due (P : PComp V) (O : Oracle V) (E : EqLaws O) (b : List String) (i : Inst V)
    (hok : InstOk (instComp P b) O i) (d : PropDef) (hd : d ∈ P.defs) (hr : P.reflects d = true)
    (w : V) (hw : getAttr d.name i.shown = some w)
    (hc : ¬ Same O w (cur (instComp P b) O i d.name)) : due P O b i = true := by
  have hrn := reflectsName_of hd hr
  have hdecl := reflectsName_declared hrn
  unfold due
  cases hch : i.changed with
  | true => exact evalAll_changed _ O _ i hch
  | false =>
    obtain ⟨c, hcc⟩ := hok.cached d.name hdecl
    obtain ⟨w', hw', hs⟩ := hok.held hch d.name hdecl hrn c hcc
    rw [hw] at hw'; cases hw'
    cases hst : i.stale.contains d.name with
    | false =>
      rw [cache_eq_cur _ O i _ c hst hcc] at hc
      exact absurd hs hc
    | true =>
      refine due_of_stale (instComp P b) O d.name hrn c P.declared i hdecl hst hcc ?_
      rw [Bool.eq_false_iff]
      intro hv
      refine hc (hs.trans E.same (.inr ?_))
      unfold cur; rw [hst]; exact hv

/-- ce.reflect.update, over every program `ss` on a new element: when the value of a reflected
    declared prop is not the one that the DOM of the instance shows (its value at the creation or at
    the last flush), whatever changed it (assignments of the component, attributes, property
    assignments), the next flush writes the attribute of the prop from its value. -/
theorem changed_prop_reflected (P : PComp V) (O : Oracle V) (E : EqLaws O) (D : Distinct P)
    (ss : List (LStep V)) (x y : PHost V) (hrun : runQ P O PHost.new ss = .ok x) (i : Inst V)
    (hi : x.h.inst = some i) (d : PropDef) (hd : d ∈ P.defs) (hr : P.reflects d = true) (w : V)
    (hw : getAttr d.name i.shown = some w) (hc : ¬ Same O w (getPropP P O x d.name))
    (hf : Flushes P O x y) :
    Runs P O x y ∧ Reflected P O y d (getPropP P O x d.name) := by
  have hx := run_inv P O E ss _ x hrun (Inv.new P O)
  have hrec := defOf_mem hd
  have hdecl := reflects_declared hr
  rw [getPropP_inst P O x i hi _ hrec hdecl] at hc
  have h1 := (due_withQueue hf i hi).1 (changed_due P O E x.bound i (hx.inst i hi).1 d hd hr w hw hc)
  refine ⟨h1, ?_⟩
  rw [← (flushes_value P O x y hf i hi d.name hrec hdecl).1]
  exact effect_writes P O D x y hx.own h1 d hd hr

/-- What a step leaves of the attributes when it does not flush: see `attrs_before_flush`. -/
def AttrsKept (P : PComp V) (x y : PHost V) : PStep V → Prop
  | .attr n s => (∀ a, a ≠ lower n → getAttr a y.h.attrs = getAttr a x.h.attrs) ∧
      getAttr (lower n) y.h.attrs = s
  | .setProp n _ => P.isDeclared n = false ∨ x.h.inst = none → y.h.attrs = x.h.attrs
  | .settle | .flush => True
  | _ => y.h.attrs = x.h.attrs

/-- ce.reflect.update ("it is not updated before the flush"): an operation that is not a flush
    writes no attribute: a change of an attribute by the program changes only that attribute, to what
    the program says; an assignment of the component, an assignment of the property of a prop that is
    not declared (or without an instance), a read, a connection and a disconnection change none. -/
theorem attrs_before_flush (P : PComp V) (O : Oracle V) (x y : PHost V) (s : PStep V)
    (h : stepP P O x s = .ok y) : AttrsKept P x y s := by
  cases s with
  | settle => trivial
  | flush => trivial
  | attr n s =>
    simp only [stepP] at h
    unfold changeAttr at h
    dsimp only at h
    split at h
    · rename_i hn
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hn
      refine ⟨fun _ _ => rfl, ?_⟩
      rw [Option.isNone_iff_eq_none.mp h1, Option.isNone_iff_eq_none.mp h2]
    · have hy : y.h.attrs = putAttr n s x.h.attrs := by
        split at h
        · have hv := h
          unfold attrChanged at hv
          obtain ⟨v, hv, _⟩ := except_bind_ok hv
          obtain ⟨z, r1, _, _, _, _, r6, _⟩ := attrChanged_ok P O _ _ _ v hv
          rw [h] at r1; cases r1
          exact r6
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          rw [← h]
      show (∀ a, a ≠ lower n → getAttr a y.h.attrs = getAttr a x.h.attrs) ∧
        getAttr (lower n) y.h.attrs = s
      rw [hy]
      exact ⟨fun a ha => getAttr_putAttr_ne ha _ _, getAttr_putAttr_same _ _ _⟩
  | setProp n v =>
    intro hn
    simp only [stepP] at h
    unfold setPropP at h
    split at h
    · dsimp only at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h; rw [← h]
      · rename_i i hi
        have hdecl : P.isDeclared n = false := by
          rcases hn with hn | hn
          · exact hn
          · have hi' : x.h.inst = some i := hi
            rw [hn] at hi'; cases hi'
        simp only [hdecl, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        rw [← h, (writeB_spec P O _ i n _).2.1]
    · simp only [pure, Except.pure, Except.ok.injEq] at h; rw [← h]
  | assign n v =>
    simp only [stepP, pure, Except.pure, Except.ok.injEq] at h
    show y.h.attrs = _
    rw [← h]; exact (assign_frame P O x n v).2.1
  | read n =>
    simp only [stepP, pure, Except.pure, Except.ok.injEq] at h
    show y.h.attrs = _
    rw [← h]
    unfold readPropP readProp
    split
    · split <;> rfl
    · rfl
  | connect =>
    simp only [stepP, pure, Except.pure, Except.ok.injEq] at h
    show y.h.attrs = _
    rw [← h]
    unfold connectP connect
    dsimp only
    split <;> rfl
  | disconnect =>
    simp only [stepP, pure, Except.pure, Except.ok.injEq] at h
    show y.h.attrs = _
    rw [← h]; rfl

/-- ce.reflect.update ("because the component assigns to it"), over every program `ss` after which no
    flush is pending: the component assigns `v` to a reflected declared prop. When that is a change
    (for a local prop, `localV P n v` is not StrictEquals to the value of the prop; for a prop whose
    assignments write the props record, ce.prop.record, `v` is not SafeEquals to the entry of the
    record), the attributes and the DOM stay the same until the next flush, which writes the
    attribute of the prop from its new value. -/
theorem assign_reflected (P : PComp V) (O : Oracle V) (E : EqLaws O) (D : Distinct P)
    (ss : List (LStep V)) (x y : PHost V) (hrun : runQ P O PHost.new ss = .ok x)
    (hq : Task.flush ∉ x.h.queue) (i : Inst V) (hi : x.h.inst = some i) (d : PropDef)
    (hd : d ∈ P.defs) (hr : P.reflects d = true) (v : V)
    (hc : if x.bound.contains d.name then O.safeEq ((getAttr d.name i.props).getD O.undefined) v = false
      else O.sameValue (localV P d.name v) (getPropP P O x d.name) = false)
    (hf : Flushes P O (assignP P O x d.name v) y) :
    (assignP P O x d.name v).h.attrs = x.h.attrs ∧
    (∃ j, (assignP P O x d.name v).h.inst = some j ∧ j.shown = i.shown) ∧
    Reflected P O y d (getPropP P O (assignP P O x d.name v) d.name) ∧
    (x.bound.contains d.name = false → getPropP P O y d.name = localV P d.name v) ∧
    (x.bound.contains d.name = true → O.isUndefined v = false → getPropP P O y d.name = v) := by
  have hx := run_inv P O E ss _ x hrun (Inv.new P O)
  have hrec := defOf_mem hd
  have hdecl := reflects_declared hr
  have hrn := reflectsName_of hd hr
  have hmem := reflectsName_declared hrn
  obtain ⟨o1, _⟩ := hx.inst i hi
  have hcl := hx.clean i hi hq
  obtain ⟨b, j, j1, _, j3, j4, j5⟩ := assignP_spec P O x i hi d.name hdecl v
  have hfr := assign_frame P O x d.name v
  have hxa : Inv P O (assignP P O x d.name v) := inv_assign P O E x d.name v hx
  have hval := getPropP_inst P O (assignP P O x d.name v) j j1 d.name hrec hdecl
  -- the assignment is a change
  have hdue : due P O (assignP P O x d.name v).bound j = true ∧
      (x.bound.contains d.name = false →
        cur (instComp P x.bound) O j d.name = localV P d.name v) := by
    have j1' := j1
    unfold assignP at j1'
    simp only [hi] at j1'
    cases hb : x.bound.contains d.name with
    | true =>
      rw [hb] at hc j1'
      simp only [↓reduceIte] at hc j1'
      rw [writeB_inst, hc, hb, hrn] at j1'
      refine ⟨evalAll_changed _ O _ j ?_, fun h => by cases h⟩
      cases j1'
      simp
    | false =>
      rw [hb] at hc j1'
      simp only [Bool.false_eq_true, ↓reduceIte] at hc j1'
      rw [getPropP_inst P O x i hi d.name hrec hdecl] at hc
      have hs : assignSame (instComp P x.bound) O i d.name (localV P d.name v) = false := by
        unfold assignSame
        rw [clean_evalProp (instComp P x.bound) O i d.name hmem hcl]
        obtain ⟨c, hcc⟩ := o1.cached d.name hmem
        rw [cache_eq_cur _ O i d.name c (hcl.fresh _ hmem) hcc] at hc
        rw [hcc]; exact hc
      have hj : j = assignProp (instComp P x.bound) O i d.name (localV P d.name v) := by
        unfold selfAssign at j1'
        simp only [hi, hs, Bool.false_eq_true, ↓reduceIte, schedule_inst, Option.some.injEq] at j1'
        exact j1'.symm
      obtain ⟨n1, n2, _⟩ := assignProp_new (instComp P x.bound) O i d.name _ hs
      refine ⟨evalAll_changed _ O _ j ?_, fun _ => by rw [hj]; exact n1⟩
      rw [hj]; exact n2 hrn
  have h1 := (due_withQueue hf j j1).1 hdue.1
  have h2 := (flushes_value P O _ y hf j j1 d.name hrec hdecl).1
  refine ⟨hfr.2.1, ⟨j, j1, j3⟩, ?_, fun hb => ?_, fun hb hv => ?_⟩
  · rw [← h2]; exact effect_writes P O D _ y hxa.own h1 d hd hr
  · rw [h2, hval, b]; exact hdue.2 hb
  · rw [hb] at hc
    simp only [↓reduceIte] at hc
    rw [h2, hval, b]; exact (j4 hb).2 hc hv

/-- The instance after a change of the attribute of a prop with an instance (sec-host-attribute-changed
    step 4, sec-setinstanceprop), in full. -/
theorem attr_inst (P : PComp V) (O : Oracle V) (x x1 : PHost V) (i : Inst V)
    (hi : x.h.inst = some i) (name : String) (s : Option String) (d : PropDef)
    (hd : AttrOf P.low P.defs (lower name) d)
    (hs : s.isSome = true ∨ (getAttr (lower name) x.h.attrs).isSome = true) (v : V)
    (hv : toProp O (some d) s = .ok v) (h : changeAttr P O x name s = .ok x1) :
    x1.bound = x.bound ∧ x1.h.attrs = putAttr name s x.h.attrs ∧ x1.h.own = x.h.own ∧
    x1.h.inst = some { i with
      props := setAttr d.name v i.props
      stale := if !O.safeEq ((getAttr d.name i.props).getD O.undefined) v && P.isDeclared d.name
        then d.name :: i.stale else i.stale
      restChanged := i.restChanged ||
        (!O.safeEq ((getAttr d.name i.props).getD O.undefined) v && !P.isDeclared d.name)
      changed := i.changed || (!O.safeEq ((getAttr d.name i.props).getD O.undefined) v &&
        x.bound.contains d.name && P.toComp.reflectsName d.name) } := by
  obtain ⟨h1, h2⟩ := attrOf_spec hd
  have hg : (s.isNone && (getAttr (lower name) x.h.attrs).isNone) = false := by
    rcases hs with h | h
    · cases s <;> simp at h ⊢
    · cases h' : getAttr (lower name) x.h.attrs <;> simp [h'] at h ⊢
  have hv' : toProp O (defOf P.defs (propNameL P.low P.defs (lower name))) s = .ok v := by
    rw [h1, hd.record]; exact hv
  unfold changeAttr at h
  simp only [hg, h2, Bool.false_eq_true, ↓reduceIte] at h
  unfold attrChanged at h
  simp only [hv', bind, Except.bind, hi, pure, Except.pure, Except.ok.injEq] at h
  rw [h1] at h
  subst h
  obtain ⟨b, b1, _, b3, _⟩ := writeB_spec P O
    { x with h := { x.h with attrs := putAttr name s x.h.attrs, data := setAttr d.name v x.h.data } } i d.name v
  simp only [hi] at b b1 b3
  exact ⟨b, b1, b3, writeB_inst P O _ i d.name v⟩

/-- ce.reflect.update ("because its observed attribute was set"), over every program `ss` after which
    no flush is pending: the attribute of a reflected declared prop is set to `s` (or removed), and
    its converted value `v` changes the prop: `v` is not SafeEquals to the entry of the props record,
    nor StrictEquals to the value of the prop. Then the attribute is `s` until the next flush, which
    writes the attribute of the prop from its value `v`, converted (`attr_rewritten_types` gives the
    examples of the requirement). The second hypothesis is not needed for a prop whose assignments
    write the props record (ce.prop.record). -/
theorem attr_rewritten (P : PComp V) (O : Oracle V) (E : EqLaws O) (L : DefinedLaws O)
    (D : Distinct P) (ss : List (LStep V)) (x x1 y : PHost V)
    (hrun : runQ P O PHost.new ss = .ok x) (hq : Task.flush ∉ x.h.queue) (i : Inst V)
    (hi : x.h.inst = some i) (d : PropDef) (name : String) (s : Option String)
    (hd : AttrOf P.low P.defs (lower name) d) (hr : P.reflects d = true)
    (hs : s.isSome = true ∨ (getAttr (lower name) x.h.attrs).isSome = true) (v : V)
    (hv : toProp O (some d) s = .ok v)
    (hc1 : O.safeEq ((getAttr d.name i.props).getD O.undefined) v = false)
    (hc2 : x.bound.contains d.name = true ∨ O.sameValue (getPropP P O x d.name) v = false)
    (h : changeAttr P O x name s = .ok x1) (hf : Flushes P O x1 y) :
    getAttr (lower name) x1.h.attrs = s ∧ Reflected P O y d v := by
  have hx := run_inv P O E ss _ x hrun (Inv.new P O)
  have hrec := defOf_mem hd.mem
  have hdecl := reflects_declared hr
  have hrn := reflectsName_of hd.mem hr
  have hmem := reflectsName_declared hrn
  obtain ⟨o1, _⟩ := hx.inst i hi
  have hcl := hx.clean i hi hq
  obtain ⟨a1, a2, a3, a4⟩ := attr_inst P O x x1 i hi name s d hd hs v hv h
  have hdef := toProp_defined O L _ _ v hv
  generalize hj : ({ i with
      props := setAttr d.name v i.props
      stale := if !O.safeEq ((getAttr d.name i.props).getD O.undefined) v && P.isDeclared d.name
        then d.name :: i.stale else i.stale
      restChanged := i.restChanged ||
        (!O.safeEq ((getAttr d.name i.props).getD O.undefined) v && !P.isDeclared d.name)
      changed := i.changed || (!O.safeEq ((getAttr d.name i.props).getD O.undefined) v &&
        x.bound.contains d.name && P.toComp.reflectsName d.name) } : Inst V) = j at a4
  have hst : j.stale.contains d.name = true := by rw [← hj]; simp [hc1, hdecl]
  have hpr : getAttr d.name j.props = some v := by rw [← hj]; exact getAttr_setAttr_same _ _ _
  have hdue : due P O x1.bound j = true := by
    rw [a1]
    cases hb : x.bound.contains d.name with
    | true =>
      refine evalAll_changed _ O _ j ?_
      rw [← hj]; simp only [hc1, hb, hrn]; simp
    | false =>
      have hc3 : O.sameValue (getPropP P O x d.name) v = false := by
        rcases hc2 with h | h
        · rw [hb] at h; cases h
        · exact h
      obtain ⟨c, hcc⟩ := o1.cached d.name hmem
      rw [getPropP_inst P O x i hi d.name hrec hdecl,
        cache_eq_cur _ O i d.name c (hcl.fresh _ hmem) hcc] at hc3
      refine due_of_stale (instComp P x.bound) O d.name hrn c P.declared j hmem hst (by rw [← hj]; exact hcc) ?_
      rw [instGet_some _ O _ _ v hpr hdef]; exact hc3
  have hval : getPropP P O x1 d.name = v := by
    rw [getPropP_inst P O x1 j a4 d.name hrec hdecl]
    unfold cur
    rw [hst]
    exact instGet_some _ O _ _ v hpr hdef
  have h1 := (due_withQueue hf j a4).1 hdue
  refine ⟨by rw [a2]; exact getAttr_putAttr_same _ _ _, ?_⟩
  rw [← hval, ← (flushes_value P O x1 y hf j a4 d.name hrec hdecl).1]
  exact effect_writes P O D x1 y (by rw [a3]; exact hx.own) h1 d hd.mem hr

/-- The attribute that sets a prop is the one that reflection writes, for a configured `attribute` and
    for a name of ASCII characters. (For the name `Äb` they differ: DOM lowercases ASCII letters only
    in the name that reflection writes, sec-createreflecteffect step v.) -/
theorem attr_is_observed (P : PComp V) (hl : LowerLaws P.low) (d : PropDef) (name : String)
    (hd : AttrOf P.low P.defs (lower name) d)
    (ha : d.attr.isSome = true ∨ ∀ c ∈ d.name.toList, c.toNat < 128) : d.observed = lower name := by
  unfold PropDef.observed
  rcases hd.attr with h | ⟨h, h'⟩
  · rw [h]; exact lower_lower name
  · rw [h] at ha ⊢
    rw [← h']
    exact (hl.ascii d.name (ha.resolve_left (by simp))).symm

/-- ce.reflect.update, the examples, for every attribute value `s`: when setting the attribute to `s`
    changes a prop of type `"Boolean"` (which was false or undefined), the next flush replaces `s`
    (`"false"`) by the empty String; when it changes a prop of type `"Number"`, the next flush
    replaces `s` (`"007"`) by ToString of ToNumber of `s` (`"7"`). -/
theorem attr_rewritten_types (P : PComp V) (O : Oracle V) (E : EqLaws O) (L : DefinedLaws O)
    (D : Distinct P) (hl : LowerLaws P.low) (ss : List (LStep V)) (x x1 y : PHost V)
    (hrun : runQ P O PHost.new ss = .ok x) (hq : Task.flush ∉ x.h.queue) (i : Inst V)
    (hi : x.h.inst = some i) (d : PropDef) (name s : String)
    (hd : AttrOf P.low P.defs (lower name) d)
    (ha : d.attr.isSome = true ∨ ∀ c ∈ d.name.toList, c.toNat < 128) (hr : P.reflects d = true)
    (v : V) (hv : toProp O (some d) (some s) = .ok v)
    (hc1 : O.safeEq ((getAttr d.name i.props).getD O.undefined) v = false)
    (hc2 : x.bound.contains d.name = true ∨ O.sameValue (getPropP P O x d.name) v = false)
    (h : changeAttr P O x name (some s) = .ok x1) (hf : Flushes P O x1 y) :
    getAttr (lower name) x1.h.attrs = some s ∧
    (d.type = some .boolean → (∀ b, O.asBool (O.bool b) = some b) →
      getAttr (lower name) y.h.attrs = some "") ∧
    (d.type = some .number → O.isNullish (O.toNumber s) = false →
      ∃ t, O.toString (O.toNumber s) = .ok t ∧ getAttr (lower name) y.h.attrs = some t) := by
  obtain ⟨h1, _, _, h2⟩ := attr_rewritten P O E L D ss x x1 y hrun hq i hi d name (some s) hd hr
    (.inl rfl) v hv hc1 hc2 h hf
  rw [attr_is_observed P hl d name hd ha] at h2
  refine ⟨h1, fun ht hb => ?_, fun ht hn => ?_⟩
  · rw [ht] at h2
    rw [(toProp_boolean O d ht).1 s] at hv
    cases hv
    generalize getAttr (lower name) y.h.attrs = a at h2 ⊢
    have hb' := hb true
    cases h2 <;> simp_all
  · rw [ht] at h2
    rw [(toProp_number O d ht).1 s] at hv
    cases hv
    generalize getAttr (lower name) y.h.attrs = a at h2 ⊢
    cases h2 <;> simp_all

/-- What ce.reflect.same-value uses of the equalities: SafeEquals is symmetric, and for a value that
    ConvertHostValue makes of an attribute (a primitive value, or an object that JSON.parse has just
    created), a value StrictEquals to it is SafeEquals to it (they differ on objects only). -/
structure FreshLaws (O : Oracle V) : Prop where
  symm : ∀ a b, O.safeEq a b = true → O.safeEq b a = true
  fresh : ∀ d s v c, toProp O d s = .ok v → O.sameValue c v = true → O.safeEq c v = true

/-- ce.reflect.same-value, over every program `ss` after which no flush is pending: the attribute of a
    reflected declared prop is set to `s`, and that does not change the prop, because the converted
    value `v` is SafeEquals to the entry of the props record (ce.attr.change-same) or StrictEquals to
    the value of the prop. Then the next flush leaves the attribute as it was set, with every other
    attribute, and the prop keeps its value (or gets one equal to it).
    The second condition has an exception, `hb`: a prop whose assignments write the props record
    (ce.prop.record) is read from the record; when the record holds undefined and the prop has its
    fallback value, an attribute that converts to the fallback changes the record and is rewritten
    (`bound_fallback_rewritten`). -/
theorem same_value_kept (P : PComp V) (O : Oracle V) (E : EqLaws O) (L : DefinedLaws O)
    (F : FreshLaws O) (ss : List (LStep V)) (x x1 y : PHost V)
    (hrun : runQ P O PHost.new ss = .ok x) (hq : Task.flush ∉ x.h.queue) (i : Inst V)
    (hi : x.h.inst = some i) (d : PropDef) (name s : String)
    (hd : AttrOf P.low P.defs (lower name) d) (hr : P.reflects d = true) (v : V)
    (hv : toProp O (some d) (some s) = .ok v)
    (hc : O.safeEq ((getAttr d.name i.props).getD O.undefined) v = true ∨
      O.sameValue (getPropP P O x d.name) v = true)
    (hb : x.bound.contains d.name = true →
      O.safeEq ((getAttr d.name i.props).getD O.undefined) v = true ∨
        O.isUndefined ((getAttr d.name i.props).getD O.undefined) = false)
    (h : changeAttr P O x name (some s) = .ok x1) (hf : Flushes P O x1 y) :
    getAttr (lower name) y.h.attrs = some s ∧ y.h.attrs = x1.h.attrs ∧
      Same O (getPropP P O x d.name) (getPropP P O y d.name) := by
  have hx := run_inv P O E ss _ x hrun (Inv.new P O)
  have hsync := run_sync P O E ss _ x hrun (sync_new P O)
  have hrec := defOf_mem hd.mem
  have hdecl := reflects_declared hr
  have hrn := reflectsName_of hd.mem hr
  have hmem := reflectsName_declared hrn
  obtain ⟨o1, _⟩ := hx.inst i hi
  have hcl := hx.clean i hi hq
  obtain ⟨a1, a2, _, a4⟩ := attr_inst P O x x1 i hi name (some s) d hd (.inl rfl) v hv h
  have hdef := toProp_defined O L _ _ v hv
  obtain ⟨c, hcc⟩ := o1.cached d.name hmem
  have hcur := cache_eq_cur (instComp P x.bound) O i d.name c (hcl.fresh _ hmem) hcc
  have hget := getPropP_inst P O x i hi d.name hrec hdecl
  -- the record holds an equal value, or the prop is local and has an equal value
  have hcase : O.safeEq ((getAttr d.name i.props).getD O.undefined) v = true ∨
      (O.safeEq ((getAttr d.name i.props).getD O.undefined) v = false ∧
        x.bound.contains d.name = false ∧ O.sameValue c v = true) := by
    cases hs : O.safeEq ((getAttr d.name i.props).getD O.undefined) v with
    | true => exact .inl rfl
    | false =>
      right
      rw [hs] at hc hb
      have hc' : O.sameValue c v = true := by
        rw [← hcur, ← hget]; exact hc.resolve_left (by simp)
      refine ⟨rfl, ?_, hc'⟩
      rw [Bool.eq_false_iff]
      intro hbd
      have hu := (hb hbd).resolve_left (by simp)
      have hag := (hsync i hi d.name hbd).2
      rw [hcur] at hag
      cases hg : getAttr d.name i.props with
      | none => rw [hg] at hu; simp only [Option.getD_none, E.safe.undefined] at hu; cases hu
      | some w =>
        rw [hg] at hu hs
        simp only [Option.getD_some] at hu hs
        rw [instGet_some _ O _ _ w hg hu] at hag
        have hcv := F.fresh _ _ v c hv hc'
        have : O.safeEq w v = true := by
          rcases hag with rfl | hag
          · exact hcv
          · exact E.safe.trans _ _ _ (F.symm _ _ hag) hcv
        rw [this] at hs; cases hs
  generalize hj : ({ i with
      props := setAttr d.name v i.props
      stale := if !O.safeEq ((getAttr d.name i.props).getD O.undefined) v && P.isDeclared d.name
        then d.name :: i.stale else i.stale
      restChanged := i.restChanged ||
        (!O.safeEq ((getAttr d.name i.props).getD O.undefined) v && !P.isDeclared d.name)
      changed := i.changed || (!O.safeEq ((getAttr d.name i.props).getD O.undefined) v &&
        x.bound.contains d.name && P.toComp.reflectsName d.name) } : Inst V) = j at a4
  have hpr : getAttr d.name j.props = some v := by rw [← hj]; exact getAttr_setAttr_same _ _ _
  have hdue : due P O x1.bound j = false ∧
      Same O (getPropP P O x d.name) (cur (instComp P x1.bound) O j d.name) := by
    rw [a1, hget, hcur]
    unfold due
    rcases hcase with hs | ⟨hs, hbd, hsv⟩
    · have hst : ∀ m ∈ P.declared, j.stale.contains m = false := by
        intro m hm; rw [← hj]; simp only [hs]; simpa using hcl.fresh m hm
      refine ⟨not_due _ O P.declared j (by rw [← hj]; simp [hs, hcl.changed]) fun m hm hrm => ?_, ?_⟩
      · rw [hst m (reflectsName_declared hrm)] at hm; cases hm
      · exact .inl (cache_eq_cur _ O j d.name c (hst _ hmem) (by rw [← hj]; exact hcc)).symm
    · have hst : j.stale.contains d.name = true := by rw [← hj]; simp [hs, hdecl]
      have hv' : cur (instComp P x.bound) O j d.name = v := by
        unfold cur; rw [hst]; exact instGet_some _ O _ _ v hpr hdef
      refine ⟨not_due _ O P.declared j (by rw [← hj]; simp only [hs, hbd, hcl.changed]; simp)
        fun m hm hrm => ?_, .inr (by rw [hv']; exact hsv)⟩
      by_cases e : m = d.name
      · subst e
        exact ⟨c, by rw [← hj]; exact hcc, by rw [instGet_some _ O _ _ v hpr hdef]; exact hsv⟩
      · rw [← hj] at hm
        have hm' : i.stale.contains m = true := by
          simp only [hs, hdecl] at hm
          simpa [e] using hm
        rw [hcl.fresh m (reflectsName_declared hrm)] at hm'; cases hm'
  have h1 := ((due_withQueue hf j a4).2 hdue.1).1
  refine ⟨?_, h1, ?_⟩
  · rw [h1, a2]; exact getAttr_putAttr_same _ _ _
  · rw [(flushes_value P O x1 y hf j a4 d.name hrec hdecl).1,
      getPropP_inst P O x1 j a4 d.name hrec hdecl]
    exact hdue.2

/-- The exception of ce.reflect.same-value: a reflected declared prop whose assignments write the
    props record (ce.prop.record), whose entry in the record is undefined, so that the prop has its
    fallback value. An attribute that converts to a value `v` (the fallback value, for example)
    changes the record, so the next flush writes the attribute from `v`. -/
theorem bound_fallback_rewritten (P : PComp V) (O : Oracle V) (E : EqLaws O) (L : DefinedLaws O)
    (D : Distinct P) (ss : List (LStep V)) (x x1 y : PHost V)
    (hrun : runQ P O PHost.new ss = .ok x) (hq : Task.flush ∉ x.h.queue) (i : Inst V)
    (hi : x.h.inst = some i) (d : PropDef) (name s : String)
    (hd : AttrOf P.low P.defs (lower name) d) (hr : P.reflects d = true) (v : V)
    (hv : toProp O (some d) (some s) = .ok v) (hb : x.bound.contains d.name = true)
    (hu : O.isUndefined ((getAttr d.name i.props).getD O.undefined) = true)
    (h : changeAttr P O x name (some s) = .ok x1) (hf : Flushes P O x1 y) :
    Reflected P O y d v := by
  refine (attr_rewritten P O E L D ss x x1 y hrun hq i hi d name (some s) hd hr (.inl rfl) v hv ?_
    (.inl hb) h hf).2
  rw [Bool.eq_false_iff]
  intro hs
  have := E.safe.undef _ _ hs
  rw [hu, toProp_defined O L _ _ v hv] at this
  cases this

/-- ce.reflect.update, for the accessor (ce.compile.accessor-sync): setting the property of a reflected
    declared prop of an instance flushes, so when the value of the prop is another one (not equal)
    after the assignment, its attribute is written when the assignment returns. -/
theorem setProp_reflected (P : PComp V) (O : Oracle V) (E : EqLaws O) (D : Distinct P)
    (ss : List (LStep V)) (x y : PHost V) (hrun : runQ P O PHost.new ss = .ok x)
    (hq : Task.flush ∉ x.h.queue) (i : Inst V) (hi : x.h.inst = some i) (d : PropDef)
    (hd : defOf P.defs d.name = some d) (hr : P.reflects d = true) (v : V)
    (h : setPropP P O x d.name v = .ok y)
    (hc : ¬ Same O (getPropP P O x d.name) (getPropP P O y d.name)) :
    Reflected P O y d (getPropP P O y d.name) := by
  have hx := run_inv P O E ss _ x hrun (Inv.new P O)
  obtain ⟨hmem, _⟩ := defOf_some_mem hd
  have hrec := defOf_mem hmem
  have hdecl := reflects_declared hr
  have hdm := (isDeclared_iff P.toComp _).mp hdecl
  obtain ⟨o1, o2⟩ := hx.inst i hi
  have hcl := hx.clean i hi hq
  obtain ⟨x1, z, _, _, b3, _, b5, b6, b7, b8⟩ := setProp_flush P O x y i hi d d.name v hd hdecl h
  obtain ⟨w1, w2, _, _, w5⟩ := ok_writeRef P O E x1 i d.name (accV P O d.name (coerce O (some d) v))
    (by rw [b6]; exact o1) (by rw [b5]; exact o2)
  -- the instance that is flushed shows what `x` shows
  have hz : ∃ j, z.h.inst = some j ∧ j.shown = i.shown := by
    rw [b7]
    show ∃ j, (writeRef P O x1 i d.name (accV P O d.name (coerce O (some d) v))).h.inst = some j ∧ _
    unfold writeRef
    split
    · obtain ⟨_, _, _, _, _, _, j, e1, _, e3, _⟩ :=
        writeB_spec P O x1 i d.name (accV P O d.name (coerce O (some d) v))
      exact ⟨j, e1, e3⟩
    · exact ⟨_, rfl, (assignProp_props _ O i d.name _).2.1⟩
  obtain ⟨j, z1, z2⟩ := hz
  have hok : InstOk (instComp P z.bound) O j := by
    rw [b7] at z1 ⊢; exact (w5 j z1).1
  have hfl : Flushes P O z y := ⟨z.h.queue, b8⟩
  have hv := (flushes_value P O z y hfl j z1 d.name hrec hdecl).1
  rw [hv, getPropP_inst P O z j z1 d.name hrec hdecl] at hc
  have hdue := changed_due P O E z.bound j hok d hmem hr _ (by rw [z2]; exact hcl.shown _ hdm)
    (by rw [← getPropP_inst P O x i hi d.name hrec hdecl]; exact hc)
  refine effect_writes P O D z y ?_ ((due_withQueue hfl j z1).1 hdue) d hmem hr
  intro e he
  rw [b7]
  exact (congrArg (getAttr e.name) (w2.trans b3)).trans (hx.own e he)

end SvelteElements.Pkg19CustomElements04
