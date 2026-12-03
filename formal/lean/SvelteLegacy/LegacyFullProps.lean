/-
  Annex D (SvelteLegacy, legacy-full): when a parent's change of an object prop runs the
  `beforeUpdate` and `afterUpdate` callbacks of a legacy child (sec-legacy-lifecycle-client,
  legacy.lifecycle.immutable-props, legacy.immutable.props), in the effect machine of
  `LegacyFullLifecycle`.

  The machine compares the values of sources with equality. A legacy source compares with
  SafeEquals, or StrictEquals in an immutable component (sec-legacy-state-runtime), so a write of
  the same object can invalidate it. To run such writes in the machine, the value of a source is
  the pair of its JavaScript value and the number of times it has been invalidated, and `jsSet`
  is InternalSet step 1 (sec-internalset) with the equality of the source: the machine value
  changes exactly when InternalSet invalidates the source (`jsSet_changes_iff`).

  The update signals of a child that is not immutable include every property of its props
  object, read recursively, so the `beforeUpdate` and `afterUpdate` effects record the parent's
  source behind an object prop. In an immutable child they record instead a version that changes
  only when some prop is not StrictEquals to its value at the previous run
  (sec-legacy-lifecycle-client, last paragraph); the model writes that version as a source in the
  same event handler (`verWrite`).

  See spec/93-annex-d-formal/11-legacy.md (sec-annex-d-legacy-full).
-/
import SvelteLegacy.LegacyFullLifecycle
import SvelteLegacy.LegacyFullApi
import SvelteLegacy.State

namespace SvelteLegacy.LegacyFull

open SvelteCore

section
variable {V H S : Type} [DecidableEq V] [DecidableEq S] (O : JsOracle V H)

/-- InternalSet step 1 for a legacy source (sec-internalset, sec-legacy-state-runtime): a write of
    `v` to a source whose machine value is `cur` (the JavaScript value and the number of
    invalidations) keeps it when `v` is Equal to the current value (SafeEquals, or StrictEquals
    in an immutable component, `legacyEquals`), and otherwise stores `v` with one more
    invalidation. -/
def jsSet (immutable : Bool) (cur : V × Nat) (v : V) : V × Nat :=
  if legacyEquals O immutable v cur.1 then cur else (v, cur.2 + 1)

omit [DecidableEq V] in
/-- **The machine sees exactly the invalidations** (sec-internalset step 1). A write of `jsSet`
    changes the machine value of the source exactly when InternalSet invalidates the source. -/
theorem jsSet_changes_iff (immutable : Bool) (cur : V × Nat) (v : V) :
    jsSet O immutable cur v ≠ cur ↔ assignInvalidates O immutable cur.1 v = true := by
  unfold jsSet assignInvalidates
  cases h : legacyEquals O immutable v cur.1
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, iff_true]
    intro e
    have := congrArg Prod.snd e
    simp at this
  · simp

omit [DecidableEq V] in
/-- **A mutation or a new object invalidates a prop source of a parent that is not immutable**
    (legacy.state.equality, sec-safeequals). Writing an object (the same object, for a mutation,
    sec-legacymutate step 3, or another one) to a source of a component that is not immutable
    changes its machine value. -/
theorem jsSet_object_changes (cur : V × Nat) (v : V) (hobj : O.typeOf v = .object)
    (hself : O.isStrictlyEqual v v = true) : jsSet O false cur v ≠ cur := by
  rw [jsSet_changes_iff]
  unfold assignInvalidates legacyEquals safeEquals
  simp only [Bool.false_eq_true, ↓reduceIte, hself, Bool.not_true]
  have hb : (O.typeOf v == JsType.object) = true := by rw [hobj]; rfl
  cases O.isStrictlyEqual v cur.1 <;> simp [hb]

/-- **Not immutable: a mutation or a new object runs the callbacks** (legacy.lifecycle.immutable-props,
    legacy.immutable.props, legacy.props.object-change). Let the parent, which is not immutable,
    write an object `v` to the source `s` behind an object prop of a child that is not immutable
    (a mutation writes the object the source holds, a replacement another object). Every entry of
    the tree that recorded `s`, in particular the `beforeUpdate` and `afterUpdate` effects of the
    child (whose update signals include the props, read recursively), is dirty for the next flush,
    so the callbacks run. -/
theorem mutable_props_run (effs : List (Eff S)) (st : LState S (V × Nat)) (s : S) (cur : V × Nat)
    (henv : st.env s = some cur) (v : V) (hobj : O.typeOf v = .object)
    (hself : O.isStrictlyEqual v v = true) (j : Nat) (hj : j < effs.length) (hdep : s ∈ st.deps j) :
    (external effs [(s, jsSet O false cur v)] st).stale j = true := by
  rw [external_stale_iff effs _ st j hj]
  right
  refine ⟨s, ?_, hdep⟩
  have hne : ¬ (cur = jsSet O false cur v) := fun e => jsSet_object_changes O cur v hobj hself e.symm
  simp [effSigs, henv, hne]

/-- The write of the version that the update callbacks of an immutable child read
    (sec-legacy-lifecycle-client): it changes only when the props changed (`immutableChanged`). -/
def verWrite (changed : Bool) (x : V × Nat) : V × Nat := if changed then (x.1, x.2 + 1) else x

/-- **Immutable: the callbacks see the version only** (legacy.lifecycle.immutable-props). Let the
    event handler write the parent's source `s` (with any value) and then the version `ver` of an
    immutable child, for the props `prev` before and `cur` after. An entry that did not record
    `s` (the `beforeUpdate` and `afterUpdate` effects of the immutable child record the version,
    not the props) is dirty afterwards exactly when it was dirty before or the props changed
    (some prop not StrictEquals to its previous value) and it recorded the version. -/
theorem immutable_props_run (effs : List (Eff S)) (st : LState S (V × Nat)) (s ver : S)
    (hsv : s ≠ ver) (w x : V × Nat) (hx : st.env ver = some x) (keys : List String)
    (prev cur : String → V) (j : Nat) (hj : j < effs.length) (hns : s ∉ st.deps j) :
    (external effs [(s, w), (ver, verWrite (immutableChanged O keys prev cur) x)] st).stale j = true ↔
      st.stale j = true ∨ (immutableChanged O keys prev cur = true ∧ ver ∈ st.deps j) := by
  rw [external_stale_iff effs _ st j hj]
  have hvs : ver ≠ s := Ne.symm hsv
  have key : ∀ env : S → Option (V × Nat), env ver = some x →
      ((∃ t ∈ effSigs env [(ver, verWrite (immutableChanged O keys prev cur) x)], t ∈ st.deps j) ↔
        (immutableChanged O keys prev cur = true ∧ ver ∈ st.deps j)) := by
    intro env he
    cases hc : immutableChanged O keys prev cur
    · simp [effSigs, verWrite, he]
    · have : ¬ (x = (x.1, x.2 + 1)) := by
        intro e; have := congrArg Prod.snd e; simp at this
      simp [effSigs, verWrite, he, this]
  rw [effSigs_cons]
  split
  · rw [key st.env hx]
  · constructor
    · rintro (h | ⟨t, ht, hd⟩)
      · exact Or.inl h
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact absurd hd hns
        · exact Or.inr ((key _ (by simp [hvs, hx])).mp ⟨t, ht, hd⟩)
    · rintro (h | h)
      · exact Or.inl h
      · obtain ⟨t, ht, hd⟩ := (key (fun t => if t = s then some w else st.env t) (by simp [hvs, hx])).mpr h
        exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, hd⟩

/-- **Immutable: a mutation does not run the callbacks** (legacy.lifecycle.immutable-props). When
    the parent mutates an object prop (every prop keeps a value StrictEquals to itself), an entry
    of the immutable child that did not record the parent's source and was clean stays clean. -/
theorem immutable_mutation_no_run (effs : List (Eff S)) (st : LState S (V × Nat)) (s ver : S)
    (hsv : s ≠ ver) (w x : V × Nat) (hx : st.env ver = some x) (keys : List String)
    (prev : String → V) (hrefl : ∀ k ∈ keys, O.isStrictlyEqual (prev k) (prev k) = true)
    (j : Nat) (hj : j < effs.length) (hns : s ∉ st.deps j) (hclean : st.stale j = false) :
    (external effs [(s, w), (ver, verWrite (immutableChanged O keys prev prev) x)] st).stale j =
      false := by
  have hc : immutableChanged O keys prev prev = false := by
    simp only [immutableChanged, List.any_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true]
    intro k hk; simpa using hrefl k hk
  have h := immutable_props_run O effs st s ver hsv w x hx keys prev prev j hj hns
  rw [hc] at h ⊢
  apply Bool.eq_false_iff.mpr
  intro e
  rcases h.mp e with h1 | ⟨h1, _⟩
  · rw [hclean] at h1; exact absurd h1 (by decide)
  · exact absurd h1 (by decide)

/-- **Immutable: a new object runs the callbacks** (legacy.lifecycle.immutable-props). When the
    parent passes, for some prop, a value that is not StrictEquals to the previous one, every
    entry that recorded the version (the `beforeUpdate` and `afterUpdate` effects of the immutable
    child) is dirty for the next flush. -/
theorem immutable_new_object_runs (effs : List (Eff S)) (st : LState S (V × Nat)) (s ver : S)
    (hsv : s ≠ ver) (w x : V × Nat) (hx : st.env ver = some x) (keys : List String)
    (prev : String → V) (k : String) (hk : k ∈ keys) (v : V)
    (hne : O.isStrictlyEqual v (prev k) = false)
    (j : Nat) (hj : j < effs.length) (hns : s ∉ st.deps j) (hdep : ver ∈ st.deps j) :
    (external effs [(s, w), (ver, verWrite (immutableChanged O keys prev
      (fun i => if i = k then v else prev i)) x)] st).stale j = true := by
  have hc : immutableChanged O keys prev (fun i => if i = k then v else prev i) = true := by
    simp only [immutableChanged, List.any_eq_true]
    exact ⟨k, hk, by simp [hne]⟩
  exact (immutable_props_run O effs st s ver hsv w x hx keys prev _ j hj hns).mpr (Or.inr ⟨hc, hdep⟩)

/-- For values that are all objects whose StrictEquals is identity (the objects of the generated
    tests), `jsSet` keeps the source exactly when the component is immutable and the object is the
    one it holds. Used by `svelte-model legacy-props`. -/
theorem jsSet_objects (hobj : ∀ v, O.typeOf v = .object)
    (hid : ∀ a b, O.isStrictlyEqual a b = decide (a = b)) (immutable : Bool) (cur : V × Nat) (v : V) :
    jsSet O immutable cur v = if immutable && decide (v = cur.1) then cur else (v, cur.2 + 1) := by
  unfold jsSet legacyEquals strictEquals safeEquals
  have hb : (O.typeOf v == JsType.object) = true := by rw [hobj]; rfl
  cases immutable <;> simp [hid, hb]

end

end SvelteLegacy.LegacyFull
