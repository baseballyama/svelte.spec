/-
  Annex D (SvelteLegacy): legacy props (sec-legacy-props): CreateLegacyProp
  (sec-createlegacyprop) with its defaults, and the views `$$props` and `$$restProps`
  (sec-legacy-dollar-props) with their local overrides and deletions.
  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteCore

namespace SvelteLegacy

open SvelteCore

section
variable {V H : Type} (O : JsOracle V H)

/-- Whether a value is undefined (ECMA-262 Type(v) is Undefined, sec-createlegacyprop). -/
def isUndefined (v : V) : Bool := decide (O.typeOf v = .undefined)

/-! ## CreateLegacyProp -/

/-- The result of CreateLegacyProp (sec-createlegacyprop) for a prop whose value in the props
    object is `initial` at initialization: the initial value of the prop, the closure variable
    `fallbackValue` of the getter (step 2), how many times the fallback expression was evaluated,
    and the values passed to the parent's setter (step 3.c). The fallback expression is not
    modelled: `fallback` is its value, if the declaration has an initializer (JavaScript is a
    parameter). -/
structure PropInit (V : Type) where
  value : V
  fallbackValue : V
  evaluations : Nat
  setterCalls : List V

/-- Steps 1 to 3 of CreateLegacyProp (sec-createlegacyprop). `hasSetter`: the parent used
    `bind:` on the prop. -/
def createLegacyProp (initial : V) (fallback : Option V) (hasSetter : Bool) : PropInit V :=
  match isUndefined O initial, fallback with
  | true, some fv =>
    { value := fv, fallbackValue := fv, evaluations := 1,
      setterCalls := if hasSetter then [fv] else [] }
  | _, _ => { value := initial, fallbackValue := O.undefined, evaluations := 0, setterCalls := [] }

/-- One read of the prop by the getter of step 4 of CreateLegacyProp, when the parent's value is
    `v`: the value read and the new `fallbackValue` (sec-createlegacyprop). -/
def propGet (fallbackValue v : V) : V × V :=
  if isUndefined O v then (fallbackValue, fallbackValue) else (v, O.undefined)

/-- The values read by the getter for successive values `vs` of the parent
    (sec-createlegacyprop step 4). -/
def propReads : V → List V → List V
  | _, [] => []
  | c, v :: vs => (propGet O c v).1 :: propReads (propGet O c v).2 vs

/-- **Default values** (legacy.props.default). When the parent passes undefined at
    initialization and the declaration has an initializer, the prop has the value of the
    initializer, also when it is read while the parent still passes undefined. -/
theorem prop_default (initial fv : V) (hasSetter : Bool) (hu : isUndefined O initial = true)
    (vs : List V) (hvs : ∀ v ∈ vs, isUndefined O v = true) :
    (createLegacyProp O initial (some fv) hasSetter).value = fv ∧
      propReads O (createLegacyProp O initial (some fv) hasSetter).fallbackValue vs =
        vs.map fun _ => fv := by
  simp only [createLegacyProp, hu]
  refine ⟨by trivial, ?_⟩
  induction vs with
  | nil => rfl
  | cons v t ih =>
    have hv := hvs v (by simp)
    simp only [propReads, propGet, hv, ↓reduceIte, List.map_cons]
    exact congrArg _ (ih (fun w hw => hvs w (by simp [hw])))

/-- **Lazy defaults** (legacy.props.default-lazy). The initializer is evaluated at most once,
    and exactly when the prop is undefined at initialization. -/
theorem prop_default_lazy (initial : V) (fallback : Option V) (hasSetter : Bool) :
    (createLegacyProp O initial fallback hasSetter).evaluations ≤ 1 ∧
      ((createLegacyProp O initial fallback hasSetter).evaluations = 1 ↔
        isUndefined O initial = true ∧ fallback.isSome = true) := by
  unfold createLegacyProp
  cases isUndefined O initial <;> cases fallback <;> simp

/-- **Bound defaults** (legacy.props.bind-default). The parent's binding is written at most
    once at initialization, with the initial value of the prop, and it is written exactly when the
    prop is bound, undefined at initialization, and has an initializer. -/
theorem prop_bind_default (initial : V) (fallback : Option V) (hasSetter : Bool) :
    let p := createLegacyProp O initial fallback hasSetter
    (p.setterCalls = [] ∨ p.setterCalls = [p.value]) ∧
      (p.setterCalls ≠ [] ↔
        hasSetter = true ∧ isUndefined O initial = true ∧ fallback.isSome = true) := by
  unfold createLegacyProp
  cases isUndefined O initial <;> cases fallback <;> cases hasSetter <;> simp

theorem propReads_append (c : V) : ∀ (pre post : List V),
    ∃ c', propReads O c (pre ++ post) = propReads O c pre ++ propReads O c' post := by
  intro pre
  induction pre generalizing c with
  | nil => intro post; exact ⟨c, rfl⟩
  | cons v t ih =>
    intro post
    obtain ⟨c', h⟩ := ih (propGet O c v).2 post
    exact ⟨c', by simp [propReads, h]⟩

theorem propReads_undef_cell : ∀ (vs : List V),
    propReads O O.undefined vs = vs.map fun x => if isUndefined O x then O.undefined else x := by
  intro vs
  induction vs with
  | nil => rfl
  | cons v t ih =>
    cases hv : isUndefined O v with
    | true => simp [propReads, propGet, hv, ih]
    | false => simp [propReads, propGet, hv, ih]

/-- **Defaults are not restored** (legacy.props.default-not-restored). Once the parent has passed
    a value other than undefined, the prop reads undefined (not the default value) whenever the
    parent passes undefined. -/
theorem prop_default_not_restored (c : V) (pre post : List V) (v : V)
    (hv : isUndefined O v = false) :
    ∃ A, propReads O c (pre ++ v :: post) =
      A ++ v :: post.map fun x => if isUndefined O x then O.undefined else x := by
  obtain ⟨c', h⟩ := propReads_append O c pre (v :: post)
  refine ⟨propReads O c pre, ?_⟩
  rw [h]
  simp [propReads, propGet, hv, propReads_undef_cell]

/-! ## $$props and $$restProps -/

/-- The state of one view (`$$props` or `$$restProps`, sec-legacy-dollar-props): the local
    overrides made by assignments (legacy.props.dollar-props-write) and the deleted keys
    (legacy.props.rest-props-delete). -/
structure ViewState (V : Type) where
  overrides : List (String × V)
  deleted : List String

/-- The own keys of a view (sec-legacy-dollar-props): the own keys of the props object
    (`keys`, in their order, component.props.order) without the keys that the view excludes
    (`excluded`: the implementation-reserved keys, and for `$$restProps` also the prop names of
    the declared props and the names of the exports) and the deleted keys. -/
def viewKeys (excluded : String → Bool) (keys : List String) (s : ViewState V) : List String :=
  keys.filter fun k => !excluded k && !s.deleted.contains k

/-- Reading the property `k` of a view: undefined if deleted, else the local override, else the
    parent's current value (`parent k`, sec-legacy-dollar-props). -/
def viewGet (parent : String → V) (s : ViewState V) (k : String) : V :=
  if s.deleted.contains k then O.undefined
  else (s.overrides.lookup k).getD (parent k)

/-- What can happen to a view: an assignment to its property `k` (`$$restProps.k = v`), a
    deletion (`delete $$restProps.k`), or the parent passing a new value for `k` (sec-legacy-dollar-props). -/
inductive ViewOp (V : Type) where
  | write (k : String) (v : V)
  | delete (k : String)
  | parent (k : String) (v : V)

/-- The effect of an operation on the parent's values and on the view
    (legacy.props.dollar-props-write, legacy.props.rest-props-delete, sec-legacy-dollar-props). -/
def viewStep (st : (String → V) × ViewState V) : ViewOp V → (String → V) × ViewState V
  | .write k v => (st.1, { st.2 with overrides := (k, v) :: st.2.overrides.filter (·.1 != k) })
  | .delete k => (st.1, { st.2 with deleted := k :: st.2.deleted })
  | .parent k v =>
    (fun m => if m = k then v else st.1 m,
     { st.2 with overrides := st.2.overrides.filter (·.1 != k) })

/-- **Own keys of a view** (legacy.props.rest-props, legacy.props.dollar-props,
    legacy.props.rest-props-delete). The own keys of `$$restProps` (and of `$$props`) are the own
    keys of the props object that the view neither excludes nor has deleted, in the order of the
    props object, each once if the props object has it once. -/
theorem viewKeys_sublist (excluded : String → Bool) (keys : List String) (s : ViewState V) :
    (viewKeys excluded keys s).Sublist keys ∧
      ∀ k, k ∈ viewKeys excluded keys s ↔ k ∈ keys ∧ excluded k = false ∧ k ∉ s.deleted := by
  refine ⟨List.filter_sublist, fun k => ?_⟩
  simp [viewKeys]

/-- **Exclusions** (legacy.props.dollar-props, legacy.props.rest-props). No excluded key is an
    own key of the view. -/
theorem viewKeys_excluded (excluded : String → Bool) (keys : List String) (s : ViewState V)
    (k : String) (h : excluded k = true) : k ∉ viewKeys excluded keys s := by
  simp [viewKeys, h]

/-- **Local overrides** (legacy.props.dollar-props-write). After an assignment to the property
    `k` of a view that has not deleted `k`, reading `k` yields the assigned value; after the
    parent then passes a new value for `k`, it yields the parent's value. -/
theorem view_write_then_parent (st : (String → V) × ViewState V) (k : String) (v v' : V)
    (hk : st.2.deleted.contains k = false) :
    viewGet O (viewStep st (.write k v)).1 (viewStep st (.write k v)).2 k = v ∧
      viewGet O (viewStep (viewStep st (.write k v)) (.parent k v')).1
        (viewStep (viewStep st (.write k v)) (.parent k v')).2 k = v' := by
  have hk' : k ∉ st.2.deleted := by simpa using hk
  constructor
  · simp [viewStep, viewGet, hk']
  · have hl : ∀ (l : List (String × V)),
        ((l.filter (·.1 != k)).lookup k) = none := by
      intro l
      induction l with
      | nil => rfl
      | cons p t ih =>
        by_cases hp : p.1 = k
        · simp [List.filter, hp, ih]
        · have : (p.1 != k) = true := by simp [hp]
          simp only [List.filter, this, List.lookup]
          have hne : (k == p.1) = false := by simp [Ne.symm hp]
          simp [hne, ih]
    simp only [viewStep, viewGet, hk, Bool.false_eq_true, ↓reduceIte]
    have : ((((k, v) :: st.2.overrides.filter (·.1 != k)).filter (·.1 != k)).lookup k) = none :=
      hl _
    rw [this]
    simp

/-- **Deletion is permanent** (legacy.props.rest-props-delete). After `delete view.k`, whatever
    the parent passes and whatever is assigned to the properties of the view, `k` is not an own
    key of the view and reading it yields undefined. The operations include assignments to `k`
    itself: that the deletion survives them is a choice of the model, which the specification
    does not settle and the reference implementation makes (spec gap reported in
    sec-annex-d-legacy-simplifications). -/
theorem view_delete_permanent (excluded : String → Bool) (keys : List String)
    (st : (String → V) × ViewState V) (k : String) (ops : List (ViewOp V)) :
    let st' := ops.foldl viewStep (viewStep st (.delete k))
    k ∉ viewKeys excluded keys st'.2 ∧ viewGet O st'.1 st'.2 k = O.undefined := by
  have hdel : ∀ (ops : List (ViewOp V)) (st : (String → V) × ViewState V),
      st.2.deleted.contains k = true → (ops.foldl viewStep st).2.deleted.contains k = true := by
    intro ops
    induction ops with
    | nil => intro st h; exact h
    | cons op t ih =>
      intro st h
      simp only [List.foldl_cons]
      apply ih
      have h' : k ∈ st.2.deleted := by simpa using h
      cases op <;> simp [viewStep, h']
  have hd := hdel ops (viewStep st (.delete k)) (by simp [viewStep])
  have hd' : k ∈ (ops.foldl viewStep (viewStep st (.delete k))).2.deleted := by simpa using hd
  constructor
  · simp [viewKeys, hd']
  · simp [viewGet, hd']

end

end SvelteLegacy
