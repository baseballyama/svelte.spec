/-
  Annex D (SvelteLegacy): the equality functions of legacy state (sec-legacy-state-runtime):
  SafeEquals (sec-safeequals) and StrictEquals (sec-strictequals) over the runtime oracle of
  SvelteCore, and when LegacyAssign (sec-legacyassign) and LegacyMutate (sec-legacymutate)
  invalidate a binding (InternalSet step 1, sec-internalset).
  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteCore
import SvelteLegacy.Flush

namespace SvelteLegacy

open SvelteCore

section
variable {V H : Type} (O : JsOracle V H)

/-- SafeEquals (sec-safeequals). NaN is the value that is not IsStrictlyEqual to itself. -/
def safeEquals (a b : V) : Bool :=
  if !O.isStrictlyEqual a a then !O.isStrictlyEqual b b
  else if !O.isStrictlyEqual a b then false
  else if O.typeOf a == .object then false
  else true

/-- StrictEquals (sec-strictequals). -/
def strictEquals (a b : V) : Bool := O.isStrictlyEqual a b

/-- The equality function of the source of a legacy state binding or of an implicitly declared
    reactive binding (sec-legacy-state-runtime, legacy.immutable.equality): SafeEquals, or
    StrictEquals in an immutable component (sec-legacy-immutable). -/
def legacyEquals (immutable : Bool) : V → V → Bool :=
  if immutable then strictEquals O else safeEquals O

/-- Whether LegacyAssign of `new` to a binding whose source holds `old` invalidates the binding
    (sec-legacyassign, InternalSet step 1, sec-internalset: `Equals(value, source.[[Value]])`). -/
def assignInvalidates (immutable : Bool) (old new : V) : Bool :=
  !legacyEquals O immutable new old

/-- Whether LegacyMutate of a binding whose source holds `v` invalidates the binding
    (sec-legacymutate step 3: the source is set to its own current value). -/
def mutateInvalidates (immutable : Bool) (v : V) : Bool :=
  assignInvalidates O immutable v v

/-- **Same primitive** (legacy.state.equality). In a component that is not immutable, assigning
    a value that is IsStrictlyEqual to the current one and is not an object does not invalidate
    the binding. -/
theorem assign_same_primitive (old new : V) (hself : O.isStrictlyEqual new new = true)
    (heq : O.isStrictlyEqual new old = true) (hobj : O.typeOf new ≠ .object) :
    assignInvalidates O false old new = false := by
  have hb : (O.typeOf new == JsType.object) = false := by
    cases h : O.typeOf new <;> first | rfl | exact absurd h hobj
  unfold assignInvalidates legacyEquals safeEquals
  simp [hself, heq, hb]

/-- **NaN** (legacy.state.equality). Assigning NaN to a binding that holds NaN does not
    invalidate it. -/
theorem assign_nan (old new : V) (hn : O.isStrictlyEqual new new = false)
    (ho : O.isStrictlyEqual old old = false) : assignInvalidates O false old new = false := by
  unfold assignInvalidates legacyEquals safeEquals
  simp [hn, ho]

/-- **Objects** (legacy.state.equality, legacy.state.self-assignment). In a component that is not
    immutable, assigning an object invalidates the binding, even when it is the object the
    binding already holds (`arr = arr`). -/
theorem assign_object (old new : V) (hself : O.isStrictlyEqual new new = true)
    (hobj : O.typeOf new = .object) : assignInvalidates O false old new = true := by
  unfold assignInvalidates legacyEquals safeEquals
  have hb : (JsType.object == JsType.object) = true := rfl
  cases O.isStrictlyEqual new old <;> simp [hself, hobj, hb]

/-- **Mutations** (legacy.state.mutation, sec-legacymutate). In a component that is not
    immutable, a mutation through a binding invalidates it exactly when the binding holds an
    object (a mutation of a primitive is not possible in JavaScript, but the rule is total). -/
theorem mutate_invalidates_iff (v : V) (hself : O.isStrictlyEqual v v = true) :
    mutateInvalidates O false v = true ↔ O.typeOf v = .object := by
  unfold mutateInvalidates assignInvalidates legacyEquals safeEquals
  by_cases h : O.typeOf v = .object
  · have hb : (JsType.object == JsType.object) = true := rfl
    simp [h, hself, hb]
  · have hb : (O.typeOf v == JsType.object) = false := by
      cases h' : O.typeOf v <;> first | rfl | exact absurd h' h
    simp [h, hb, hself]

/-- **Immutable components** (legacy.immutable.equality). In an immutable component, assigning
    the object a binding already holds, or mutating it, does not invalidate the binding. -/
theorem immutable_same_object (v : V) (hself : O.isStrictlyEqual v v = true) :
    assignInvalidates O true v v = false ∧ mutateInvalidates O true v = false := by
  unfold mutateInvalidates assignInvalidates legacyEquals strictEquals
  simp [hself]

/-- A write that the equality function considers equal leaves the state unchanged: the source
    keeps its value and nothing is invalidated (InternalSet step 1, sec-internalset; for
    SafeEquals this includes writing `-0` over `+0`). -/
theorem write_of_equal (order : List RStmt) (st : RState V) (w : String × V) (eq : V → V → Bool)
    (h : eq w.2 (st.env w.1) = true) : write eq order st w = st := by
  simp [write, h]

end

end SvelteLegacy
