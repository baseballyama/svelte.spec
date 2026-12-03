/-
  Annex D.6 (SvelteRender), bindings and events: the runtime model of bindings (chapter 11) and
  the bindings of special elements (chapter 16).

  * `Accessors S V`: BindingAccessors (sec-bindingaccessors) as a getter and a setter on a state
    `S`; `placeAcc` the accessors of an assignment binding to a place of a store, with the lens laws
    (`place_put_get`, `place_get_put`, `place_put_put`), member bindings with computed keys
    (`member_set_current_key`), and the forwarding of component bindings (`propAcc`,
    `prop_chain`, `props_bound_wins`).
  * `TwoWay V E`: a two-way binding of an element whose observable state is `E`: the value that
    the binding assigns after its event (`read`) and the element after its binding effect
    (`effect`). `step` is one step of a program with one two-way binding: an assignment of the
    state by code followed by a flush, or an edit of the element by the user followed by the
    binding's event and the next flush (or the resynchronisation after the next tick). The laws
    `NoEcho`, `Idem` and `Faithful` give the two-way binding laws `twoWay_sync`, `user_roundtrip`,
    `assign_roundtrip`, `resync_shows_getter`, proved for `bind:value` on text and number inputs,
    `bind:checked`, `bind:open` and `bind:indeterminate`, `bind:textContent`, `bind:group` of
    radio buttons and of checkboxes, and `bind:value` of a single `select`.
  * `RStep` and `rstep`: read-only bindings in the abstract (media, dimensions, `focused`,
    `svelte:window`, `svelte:document`, sec-bind-runtime-read-only), `readOnly_tracks`, which
    restates the definition.
  * `thisRun` and `thisDestroy`: BindThis (sec-bindthis), `this_run_assigns`, `this_move`,
    `this_no_clobber`.
  * Server rendering and hydration of `bind:value` and `bind:checked` on inputs:
    `hydrate_value_eq_mount`, `hydrate_value_user_input`, `hydrate_checked_eq_mount`,
    `hydrate_checked_user_input`.

  JavaScript is not formalized: values are of an arbitrary type `V` with the operations of
  `BOracle`, and the facts of ECMA-262 that the proofs use are hypotheses (`BLaws`), never axioms.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events.
-/
import SvelteRender.BindEventsDispatch

namespace SvelteRender.BindEvents

variable {V : Type}

/-! ## JavaScript values -/

/-- The operations on JavaScript values that the runtime semantics of bindings use
    (sec-bind-form-controls, sec-bind-select, sec-bind-contenteditable): IsStrictlyEqual, "the
    same" (SameValue after unwrapping state proxies), SameValueZero, whether a value is undefined or
    null, ToBoolean, a String value, a Boolean value, `null`, the String that setting the `value`
    property of an input stores (ToString, DOM), ToBoundNumber (`null` for the empty String,
    ToNumber otherwise), a new Array, and the checked property that steps 5.b.i and 5.b.ii of
    BindGroup (sec-bindgroup) give a checkbox for a bound value and a group value: false for a
    falsy bound value (a new empty Array), otherwise ToBoolean of
    Invoke(value, "includes", « group value ») (for an Array, the SameValueZero search; for a
    String, a substring search of ToString of the group value). A new Array is a function of its
    elements here; no definition compares two of them. -/
structure BOracle (V : Type) where
  strictEq : V → V → Bool
  same : V → V → Bool
  sameValueZero : V → V → Bool
  nullish : V → Bool
  toBool : V → Bool
  str : String → V
  bool : Bool → V
  null : V
  domString : V → String
  toBoundNumber : String → V
  arr : List V → V
  includes : V → V → Bool

/-- The facts of ECMA-262 and of the DOM about `BOracle` that the proofs use (hypotheses, not
    axioms; sec-bind-form-controls, sec-bindgroup, sec-bindselectvalue): IsStrictlyEqual of
    Strings and of Booleans (ECMA-262 IsStrictlyEqual), Strings and Booleans are not nullish, the
    `value` property of an input stores a String unchanged, a value strictly equal to a String is
    that String, a nullish value is not strictly equal to a String, ToBoolean of a Boolean,
    IsStrictlyEqual is symmetric, `includes` of a new Array is the SameValueZero search
    (`Array.prototype.includes`), and "the same" (SameValue) and SameValueZero are reflexive.
    The executable's oracle satisfies them (`Cmd.oracle_laws`). -/
structure BLaws (O : BOracle V) : Prop where
  strictEq_str : ∀ a b, O.strictEq (O.str a) (O.str b) = (a == b)
  strictEq_bool : ∀ a b, O.strictEq (O.bool a) (O.bool b) = (a == b)
  nullish_str : ∀ a, O.nullish (O.str a) = false
  nullish_bool : ∀ a, O.nullish (O.bool a) = false
  domString_str : ∀ a, O.domString (O.str a) = a
  domString_of_strictEq : ∀ v a, O.strictEq v (O.str a) = true → O.domString v = a
  nullish_not_str : ∀ v a, O.nullish v = true → O.strictEq v (O.str a) = false
  toBool_bool : ∀ b, O.toBool (O.bool b) = b
  strictEq_symm : ∀ a b, O.strictEq a b = O.strictEq b a
  includes_arr : ∀ l x, O.includes (O.arr l) x = l.any (fun y => O.sameValueZero y x)
  same_refl : ∀ x, O.same x x = true
  sameValueZero_refl : ∀ x, O.sameValueZero x x = true

/-! ## Binding accessors -/

/-- BindingAccessors(directive) (sec-bindingaccessors): [[Get]] and [[Set]] on a state `S`. For an
    assignment binding they evaluate and assign the binding expression; for a function binding
    they call the getter and the setter (bind.runtime.function). -/
structure Accessors (S V : Type) where
  get : S → V
  set : V → S → S

/-- The accessors of an assignment binding to the place `p` of a store `σ : P → V`
    (sec-bindingaccessors steps 2-4, scope.assign.template-runtime). -/
def placeAcc {P : Type} [DecidableEq P] (p : P) : Accessors (P → V) V :=
  ⟨fun σ => σ p, fun v σ => fun q => if q = p then v else σ q⟩

/-- **PutGet** (bind.runtime.update, bind.value.input-event): after the binding's [[Set]] of `v`,
    [[Get]] returns `v`. -/
theorem place_put_get {P : Type} [DecidableEq P] (p : P) (v : V) (σ : P → V) :
    (placeAcc p).get ((placeAcc p).set v σ) = v := by simp [placeAcc]

/-- **GetPut** (bind.property.bidirectional): assigning the current value changes nothing. -/
theorem place_get_put {P : Type} [DecidableEq P] (p : P) (σ : P → V) :
    (placeAcc p).set ((placeAcc p).get σ) σ = σ := by
  funext q; simp only [placeAcc]; split <;> simp_all

/-- **PutPut**: a second [[Set]] overrides the first. -/
theorem place_put_put {P : Type} [DecidableEq P] (p : P) (v w : V) (σ : P → V) :
    (placeAcc p).set v ((placeAcc p).set w σ) = (placeAcc p).set v σ := by
  funext q; simp only [placeAcc]; split <;> rfl

/-- **Other places are unchanged**: the binding's [[Set]] assigns only its place. -/
theorem place_set_other {P : Type} [DecidableEq P] (p q : P) (hq : q ≠ p) (v : V) (σ : P → V) :
    (placeAcc p).set v σ q = σ q := by simp [placeAcc, hq]

/-- The accessors of a member binding `o[k]` whose key `key σ` is evaluated at each access
    (bind.runtime.member). -/
def memberAcc {P : Type} [DecidableEq P] (key : (P → V) → P) : Accessors (P → V) V :=
  ⟨fun σ => σ (key σ), fun v σ => (placeAcc (key σ)).set v σ⟩

/-- **Computed keys are evaluated at each assignment** (bind.runtime.member): the binding's [[Set]]
    assigns the place that the key denotes at the time of the assignment, and [[Get]] then reads
    the same place when the key does not depend on that place. -/
theorem member_set_current_key {P : Type} [DecidableEq P] (key : (P → V) → P) (v : V)
    (σ : P → V) (hk : key ((memberAcc key).set v σ) = key σ) :
    (memberAcc key).set v σ (key σ) = v ∧ (memberAcc key).get ((memberAcc key).set v σ) = v := by
  refine ⟨by simp [memberAcc, placeAcc], ?_⟩
  show ((memberAcc key).set v σ) (key ((memberAcc key).set v σ)) = v
  rw [hk]; simp [memberAcc, placeAcc]

/-- The prop of a child component that a parent binds (sec-component-bindings): an accessor
    property whose getter is the parent's [[Get]] and whose setter is the parent's [[Set]]. -/
def propAcc {S : Type} (parent : Accessors S V) : Accessors S V := ⟨parent.get, parent.set⟩

/-- `n` components, each binding the bound prop it received to the next one
    (sec-component-bindings). -/
def propChain {S : Type} : Nat → Accessors S V → Accessors S V
  | 0, a => a
  | n + 1, a => propChain n (propAcc a)

/-- **Bound props read and assign the parent** (bind.component.get, bind.component.set): through
    any chain of components that bind a bound prop again, a read of the prop by the innermost child
    is the parent's [[Get]], and an assignment is the parent's [[Set]]; so the lens laws of the
    parent's binding hold for the child. `propAcc` is the parent's accessors by definition, so the
    theorem restates it. -/
theorem prop_chain {S : Type} (parent : Accessors S V) (n : Nat) :
    (propChain n parent).get = parent.get ∧ (propChain n parent).set = parent.set := by
  induction n generalizing parent with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ih (propAcc parent)

/-- An entry of the props of a component element: an attribute or a spread property, or a bound
    prop (sec-component-bindings). -/
inductive PropEntry (S V : Type) where
  | value (name : String) (v : V)
  | bound (name : String) (acc : Accessors S V)

/-- The accessors of an entry that binds the prop `name` (sec-component-bindings). -/
def boundOf {S : Type} (name : String) : PropEntry S V → Option (Accessors S V)
  | .bound n a => if n = name then some a else none
  | .value _ _ => none

/-- The value of an entry that gives the prop `name` a value (sec-component-bindings,
    attr.spread.merge). -/
def valueOf {S : Type} (name : String) : PropEntry S V → Option V
  | .value n v => if n = name then some v else none
  | .bound _ _ => none

/-- The value of the prop `name` in the state `s` (sec-component-bindings,
    bind.component.precedence): a bound prop takes precedence over the attributes and spread
    properties of the same name, whatever their order; otherwise the last one wins
    (attr.spread.merge). -/
def propValue {S : Type} (es : List (PropEntry S V)) (name : String) (s : S) : Option V :=
  match es.findSome? (boundOf name) with
  | some a => some (a.get s)
  | none => (es.filterMap (valueOf name)).getLast?

/-- **A bound prop takes precedence over a spread property** (bind.component.precedence): moving a
    spread property of the same name before or after the bound prop does not change the prop.
    `propValue` is defined so that a bound entry wins, so the theorem restates it. -/
theorem props_bound_wins {S : Type} (pre post : List (PropEntry S V)) (name : String)
    (acc : Accessors S V) (v : V) (s : S)
    (hpre : ∀ e ∈ pre, ∀ a, e ≠ .bound name a) :
    propValue (pre ++ .bound name acc :: .value name v :: post) name s = some (acc.get s) ∧
      propValue (pre ++ .value name v :: .bound name acc :: post) name s = some (acc.get s) := by
  have hnone : pre.findSome? (boundOf name) = none := by
    rw [List.findSome?_eq_none_iff]
    intro e he
    cases e with
    | value n w => rfl
    | bound n a =>
      simp only [boundOf]
      split
      · rename_i h
        subst h
        exact absurd rfl (hpre _ he a)
      · rfl
  constructor
  · simp [propValue, List.findSome?_append, hnone, boundOf]
  · simp [propValue, List.findSome?_append, hnone, boundOf, List.findSome?_cons]

/-! ## Two-way bindings -/

/-- A two-way binding of an element whose observable state is `E` (sec-bind-runtime-two-way):
    `read e` is the value that the binding assigns after its event (bind.runtime.update), and
    `effect v e` the element after the binding effect has run with the bound value `v`. -/
structure TwoWay (V E : Type) where
  read : E → V
  effect : V → E → E

/-- **No echo** (bind.value.input-event, bind.property.bidirectional, sec-bind-runtime-two-way):
    after the binding's event, the binding effect leaves the element as the user left it. -/
def TwoWay.NoEcho {E : Type} (B : TwoWay V E) : Prop := ∀ e, B.effect (B.read e) e = e

/-- **Idempotence** (sec-bind-runtime-two-way, bind.runtime.update): the binding effect run twice
    with the same bound value is the binding effect run once. -/
def TwoWay.Idem {E : Type} (B : TwoWay V E) : Prop := ∀ v e, B.effect v (B.effect v e) = B.effect v e

/-- **Faithfulness** up to `eq` (bind.value.initial, bind.checked.initial, bind.content.set): a
    bound value that the element can produce (`read e0`) is
    written to the element so that reading it back gives it again. -/
def TwoWay.Faithful {E : Type} (B : TwoWay V E) (eq : V → V → Bool) : Prop :=
  ∀ e0 e, eq (B.read (B.effect (B.read e0) e)) (B.read e0) = true

/-- One step of a program with one two-way binding with accessors `A` on a state `S`: code
    assigns the state (`assign f`), and the binding effect runs at the next flush; or the user
    edits the element (`user e'`), the binding assigns its value with [[Set]] during the event
    (bind.runtime.update), and the binding effect, or the resynchronisation after the next tick
    (bind.value.resync), brings the element to the value of [[Get]]. -/
inductive Step (S E : Type) where
  | assign (f : S → S)
  | user (e : E)

/-- The state after one step (sec-bind-runtime, sec-bindvalue). -/
def step {S E : Type} (B : TwoWay V E) (A : Accessors S V) : S × E → Step S E → S × E
  | (s, e), .assign f => (f s, B.effect (A.get (f s)) e)
  | (s, _), .user e' => (A.set (B.read e') s, B.effect (A.get (A.set (B.read e') s)) e')

/-- The state when the binding is set up: the binding effect runs (bind.value.initial,
    bind.checked.initial, bind.property.bidirectional); nothing is assigned. -/
def setup {S E : Type} (B : TwoWay V E) (A : Accessors S V) (s : S) (e : E) : S × E :=
  (s, B.effect (A.get s) e)

/-- **The element is synchronized with the bound value** (sec-bind-runtime-two-way): after the
    setup and after every step, the element is a fixed point of the binding effect for the current
    bound value. Since `setup` and `step` end with the binding effect, this follows from `Idem`
    alone. -/
theorem twoWay_sync {S E : Type} (B : TwoWay V E) (A : Accessors S V) (hI : B.Idem)
    (s0 : S) (e0 : E) (steps : List (Step S E)) :
    let r := steps.foldl (step B A) (setup B A s0 e0)
    B.effect (A.get r.1) r.2 = r.2 := by
  have h : ∀ (l : List (Step S E)) (x : S × E), B.effect (A.get x.1) x.2 = x.2 →
      B.effect (A.get (l.foldl (step B A) x).1) (l.foldl (step B A) x).2 = (l.foldl (step B A) x).2 := by
    intro l
    induction l with
    | nil => exact fun x h => h
    | cons st l ih =>
      intro x _
      apply ih
      obtain ⟨s, e⟩ := x
      cases st with
      | assign f => exact hI _ _
      | user e' => exact hI _ _
  exact h steps _ (hI _ _)

/-- **DOM to state to DOM** (bind.runtime.update, bind.value.input-event,
    bind.checked.change-event, bind.value.number-same): for an assignment binding (PutGet), after
    the user edits the element, the bound value is the value of the element, and the element keeps
    what the user did: the binding does not write it back. -/
theorem user_roundtrip {S E : Type} (B : TwoWay V E) (A : Accessors S V) (hN : B.NoEcho)
    (hPG : ∀ v s, A.get (A.set v s) = v) (x : S × E) (e' : E) :
    A.get (step B A x (.user e')).1 = B.read e' ∧ (step B A x (.user e')).2 = e' := by
  obtain ⟨s, e⟩ := x
  simp only [step, hPG]
  exact ⟨trivial, hN e'⟩

/-- **State to DOM to state** (bind.value.initial, bind.checked.initial, bind.property.bidirectional,
    bind.content.set): after code assigns a bound value that the element can produce, the element
    shows it so that the binding would read it back (up to `eq`). -/
theorem assign_roundtrip {S E : Type} (B : TwoWay V E) (A : Accessors S V) (eq : V → V → Bool)
    (hF : B.Faithful eq) (x : S × E) (f : S → S) (e0 : E) (hv : A.get (f x.1) = B.read e0) :
    eq (B.read (step B A x (.assign f)).2) (A.get (step B A x (.assign f)).1) = true := by
  obtain ⟨s, e⟩ := x
  simp only [step] at hv ⊢
  rw [hv]
  exact hF e0 e

/-- **Function bindings and resynchronisation** (bind.runtime.function, bind.value.resync): after
    the user edits the element, the bound value is what the getter returns after the setter was
    called with the element's value, and the element shows that value, also when the setter
    transformed or rejected it. -/
theorem resync_shows_getter {S E : Type} (B : TwoWay V E) (A : Accessors S V) (x : S × E) (e' : E) :
    (step B A x (.user e')).2 = B.effect (A.get (A.set (B.read e') x.1)) e' := by
  obtain ⟨s, e⟩ := x; rfl

/-! ### Instances -/

/-- `bind:value` on a text input or a textarea (sec-bindvalue, bind.value.textarea): the element
    is its value property; the binding assigns it as a String; the binding effect writes the bound
    value, or the empty String for `undefined` and `null`, unless it is strictly equal to the
    value property (step 5.e). -/
def textValue (O : BOracle V) : TwoWay V String :=
  ⟨O.str, fun v e => if O.strictEq v (O.str e) then e else if O.nullish v then "" else O.domString v⟩

/-- `bind:value` on a number-like input (sec-bindvalue, bind.value.number): the binding assigns
    ToBoundNumber of the value property; the binding effect does not write the value property when
    the bound value is ToBoundNumber of it (step 5.c, bind.value.number-same). -/
def numberValue (O : BOracle V) : TwoWay V String :=
  ⟨fun e => O.toBoundNumber e, fun v e =>
    if O.strictEq v (O.toBoundNumber e) then e
    else if O.strictEq v (O.str e) then e else if O.nullish v then "" else O.domString v⟩

/-- `bind:checked` (sec-bindchecked): the element is its checked property; the binding assigns it
    as a Boolean; the binding effect sets it to ToBoolean of the bound value. The same operation
    is `bind:open` on `details` and `bind:indeterminate` on `input`, whose properties are Boolean
    IDL attributes (BindProperty, sec-bindproperty, bind.open, bind.indeterminate). -/
def checked (O : BOracle V) : TwoWay V Bool := ⟨O.bool, fun v _ => O.toBool v⟩

/-- `bind:textContent` and `bind:innerText` (sec-bindcontent): the element is its property; the
    binding assigns it as a String; the binding effect writes the bound value converted to a String
    unless it is strictly equal to the property, and leaves the element unchanged for a nullish
    bound value (whose [[Set]] of the current value is the subject of bind.content.nullish). -/
def content (O : BOracle V) : TwoWay V String :=
  ⟨O.str, fun v e => if O.strictEq (O.str e) v then e else if O.nullish v then e else O.domString v⟩

/-- `bind:group` of radio buttons (sec-bindgroup): the element is the checked properties of the
    members of the binding group, with their group values `gv`; the user checks the member `k`
    (a `change` event assigns its group value); the binding effect checks each member whose group
    value is the same as the bound value (bind.group.radio). -/
def radioGroup (O : BOracle V) (gv : List V) : TwoWay V (Nat × List Bool) :=
  ⟨fun e => (gv[e.1]?).getD O.null, fun v e => (e.1, gv.map (fun g => O.same g v))⟩

/-- `bind:group` of checkboxes (sec-bindgroup): the element is the checked properties of the
    members, with their group values `gv` in document order; a `change` event assigns a new Array
    of the group values of the checked members (bind.group.checkbox, bind.group.order; the group
    values of the generated programs are distinct, so there is nothing to remove for
    bind.group.no-duplicates); the binding effect checks each member whose group value the bound
    Array includes. -/
def checkboxGroup (O : BOracle V) (gv : List V) : TwoWay V (List Bool) :=
  ⟨fun e => O.arr ((gv.zip e).filterMap (fun p => if p.2 then some p.1 else none)),
   fun v _ => gv.map (fun g => O.includes v g)⟩

/-- The index of the first option whose option value is the same as `v` (SelectOptions step 2,
    sec-selectoptions). -/
def firstSame (O : BOracle V) (ov : List V) (v : V) : Option Nat := ov.findIdx? (fun o => O.same o v)

/-- `bind:value` on a single `select` (sec-bindselectvalue) after it has been set up: the element is
    its selected option (none: selectedIndex -1); a `change` event assigns the option value of the
    selected option (bind.select.change-event, for options that are not disabled); the binding
    effect selects the first option whose option value is the same as the bound value, and no
    option when there is none (bind.select.single, bind.select.no-match). -/
def selectSingle (O : BOracle V) (ov : List V) : TwoWay V (Option Nat) :=
  ⟨fun e => match e with
    | some i => (ov[i]?).getD O.null
    | none => (ov.head?).getD O.null,
   fun v _ => firstSame O ov v⟩

/-- **Text inputs** (bind.value.input-event, bind.value.initial, bind.value.resync): the binding
    effect is idempotent and does not echo, and a String bound value is shown as itself. -/
theorem textValue_laws (O : BOracle V) (L : BLaws O) :
    (textValue O).NoEcho ∧ (textValue O).Idem ∧ (textValue O).Faithful O.strictEq := by
  refine ⟨fun e => ?_, fun v e => ?_, fun e0 e => ?_⟩
  · simp [textValue, L.strictEq_str]
  · simp only [textValue]
    by_cases h1 : O.strictEq v (O.str e) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ite_false]
      by_cases h2 : O.nullish v = true
      · simp [h2, L.nullish_not_str v "" h2]
      · simp only [h2, Bool.false_eq_true, ite_false]
        by_cases h3 : O.strictEq v (O.str (O.domString v)) = true
        · simp [h3]
        · simp [h3]
  · simp only [textValue, L.strictEq_str]
    split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; simp
    · simp [L.nullish_str, L.domString_str]

/-- **Number inputs** (bind.value.number, bind.value.number-same): the binding effect is
    idempotent, and does not echo the value property of an input whose ToBoundNumber is strictly
    equal to itself (every value property of a number or range input: the empty String gives
    `null` and a valid floating-point number is not NaN); so `00` typed by the user is not replaced
    by `0`. -/
theorem numberValue_laws (O : BOracle V) :
    (∀ e, O.strictEq (O.toBoundNumber e) (O.toBoundNumber e) = true →
      (numberValue O).effect ((numberValue O).read e) e = e) ∧ (numberValue O).Idem := by
  refine ⟨fun e h => by simp [numberValue, h], fun v e => ?_⟩
  simp only [numberValue]
  by_cases h1 : O.strictEq v (O.toBoundNumber e) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : O.strictEq v (O.str e) = true
    · simp [h1, h2]
    · simp only [h2, Bool.false_eq_true, ite_false]
      split
      · split <;> simp_all
      · split
        · rfl
        · split
          · rfl
          · simp_all

/-- **Checkboxes, `bind:open`, `bind:indeterminate`** (bind.checked.initial,
    bind.checked.change-event, bind.open, bind.indeterminate): the binding effect is idempotent and
    does not echo, and a Boolean bound value is shown as itself. -/
theorem checked_laws (O : BOracle V) (L : BLaws O) :
    (checked O).NoEcho ∧ (checked O).Idem ∧ (checked O).Faithful O.strictEq := by
  refine ⟨fun e => ?_, fun v e => rfl, fun e0 e => ?_⟩
  · simp [checked, L.toBool_bool]
  · simp [checked, L.toBool_bool, L.strictEq_bool]

/-- **Content bindings** (bind.content.set, bind.content.input-event): the binding effect is
    idempotent and does not echo, and a String bound value is shown as itself. -/
theorem content_laws (O : BOracle V) (L : BLaws O) :
    (content O).NoEcho ∧ (content O).Idem ∧ (content O).Faithful O.strictEq := by
  refine ⟨fun e => ?_, fun v e => ?_, fun e0 e => ?_⟩
  · simp [content, L.strictEq_str]
  · simp only [content]
    by_cases h1 : O.strictEq (O.str e) v = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ite_false]
      by_cases h2 : O.nullish v = true
      · simp [h1, h2]
      · simp only [h2, Bool.false_eq_true, ite_false]
        by_cases h3 : O.strictEq (O.str (O.domString v)) v = true
        · simp [h3]
        · simp [h3]
  · simp only [content]
    split
    · rename_i h; exact h
    · simp [L.nullish_str, L.domString_str, L.strictEq_str]

/-- **Radio groups** (bind.group.radio): when the group values are pairwise not the same, the
    binding effect after the user checked the member `k` checks exactly that member (no echo), and
    is idempotent. -/
theorem radioGroup_laws (O : BOracle V) (L : BLaws O) (gv : List V)
    (hd : ∀ i j (hi : i < gv.length) (hj : j < gv.length), O.same gv[i] gv[j] = true → i = j)
    (k : Nat) (hk : k < gv.length) :
    (radioGroup O gv).effect ((radioGroup O gv).read (k, (List.range gv.length).map (· == k)))
      (k, (List.range gv.length).map (· == k)) = (k, (List.range gv.length).map (· == k)) ∧
    (radioGroup O gv).Idem := by
  refine ⟨?_, fun v e => rfl⟩
  simp only [radioGroup, Prod.mk.injEq, true_and]
  rw [List.getElem?_eq_getElem hk, Option.getD_some]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  by_cases hik : i = k
  · subst hik; simp [L.same_refl]
  · have hi : i < gv.length := by simpa using h1
    have : O.same gv[i] gv[k] = false := by
      cases hs : O.same gv[i] gv[k] with
      | false => rfl
      | true => exact absurd (hd i k hi hk hs) hik
    simp [this, hik]

/-- **Checkbox groups** (bind.group.checkbox, bind.group.order): when the group values are
    pairwise distinct (SameValueZero), the binding effect after a `change` event checks exactly
    the members that the user left checked (no echo), and is idempotent. -/
theorem checkboxGroup_laws (O : BOracle V) (L : BLaws O) (gv : List V)
    (hd : ∀ i j (hi : i < gv.length) (hj : j < gv.length),
      O.sameValueZero gv[i] gv[j] = true → i = j)
    (e : List Bool) (he : e.length = gv.length) :
    (checkboxGroup O gv).effect ((checkboxGroup O gv).read e) e = e ∧ (checkboxGroup O gv).Idem := by
  refine ⟨?_, fun v e => rfl⟩
  simp only [checkboxGroup, L.includes_arr]
  apply List.ext_getElem (by simp [he])
  intro i h1 h2
  simp only [List.getElem_map]
  have hi : i < gv.length := by simpa using h1
  -- the Array contains gv[i] exactly when e[i] is true
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hsv⟩
    obtain ⟨p, hp, hpy⟩ := List.mem_filterMap.mp hy
    obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hp
    simp only [List.length_zip, he, Nat.min_self] at hj
    rw [List.getElem_zip] at hjp
    subst hjp
    split at hpy
    · rename_i hej
      simp only [Option.some.injEq] at hpy
      subst hpy
      have := hd j i hj hi hsv
      subst this
      exact hej
    · simp at hpy
  · intro hei
    refine ⟨gv[i], ?_, ?_⟩
    · apply List.mem_filterMap.mpr
      refine ⟨(gv[i], e[i]), ?_, by simp [hei]⟩
      have : (gv.zip e)[i]'(by simp [he, hi]) = (gv[i], e[i]) := by simp
      rw [← this]
      exact List.getElem_mem _
    · exact L.sameValueZero_refl _

/-- **Single selects** (bind.select.single, bind.select.change-event, bind.select.value-identity):
    when the option values are pairwise not the same, the binding effect after a `change` event
    that selected the option `k` selects that option (no echo), and is idempotent. -/
theorem selectSingle_laws (O : BOracle V) (L : BLaws O) (ov : List V)
    (hd : ∀ i j (hi : i < ov.length) (hj : j < ov.length), O.same ov[i] ov[j] = true → i = j)
    (k : Nat) (hk : k < ov.length) :
    (selectSingle O ov).effect ((selectSingle O ov).read (some k)) (some k) = some k ∧
      (selectSingle O ov).Idem := by
  refine ⟨?_, fun v e => rfl⟩
  simp only [selectSingle, firstSame, List.getElem?_eq_getElem hk, Option.getD_some]
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hk, by simp [L.same_refl], fun j hj => ?_⟩
  cases hs : O.same ov[j] ov[k] with
  | false => simp
  | true => have := hd j k (by omega) hk hs; omega

/-! ## Read-only bindings -/

/-- A step of a program with a read-only binding (sec-bind-runtime-read-only): the host changes
    the element property and dispatches one of the binding's events (`event`), changes it without
    such an event (`silent`), or code assigns the bound value (`assign`). -/
inductive RStep (V : Type) where
  | event (p : V)
  | silent (p : V)
  | assign (v : V)

/-- The bound value and the element property after one step of a read-only binding: after an
    event the binding assigns the property (bind.readonly.initial, bind.property.readonly,
    bind.media.event-table, bind.dimensions.element-size, bind.focused,
    svelte-window.bind.inner-width, svelte-document.bind.visibility-state); an assignment of the
    bound value does not change the element (bind.readonly.not-written,
    svelte-window.bind.readonly, svelte-document.bind.readonly). -/
def rstep : V × V → RStep V → V × V
  | (_, _), .event p => (p, p)
  | (s, _), .silent p => (s, p)
  | (_, p), .assign v => (v, p)

/-- **Read-only bindings track the element** (sec-bind-runtime-read-only): after the setup, which
    assigns the property, and after each event of the binding, the bound value is the element
    property; assignments of the bound value never change the element. `rstep` is that requirement,
    so the theorem restates it; no event or binding kind is modelled. -/
theorem readOnly_tracks (p0 : V) :
    (∀ (pre : List (RStep V)) (p : V), (pre ++ [RStep.event p]).foldl rstep (p0, p0) = (p, p)) ∧
    (∀ (x : V × V) (v : V), (rstep x (.assign v)).2 = x.2) := by
  refine ⟨fun pre p => ?_, fun x v => ?_⟩
  · rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize List.foldl rstep (p0, p0) pre = x
    obtain ⟨a, b⟩ := x; rfl
  · obtain ⟨s, e⟩ := x; rfl

/-! ## bind:this -/

/-- The state of the places that `bind:this` directives assign (sec-bindthis): the value at each
    place (an element identity, `none` for `null` and `undefined`). -/
abbrev ThisSt (P : Type) := P → Option Nat

/-- Whether reading the bound value at `p` gives a reference to the element `el` (sec-bindthis
    steps 2.a and 2.b, bind.this.destroy). -/
def refersTo {P : Type} (σ : ThisSt P) (p : P) (el : Nat) : Bool := σ p == some el

/-- Assigns the place `p` (the [[Set]] of BindingAccessors, sec-bindingaccessors, as BindThis
    performs it, sec-bindthis). -/
def assignAt {P : Type} [DecidableEq P] (σ : ThisSt P) (p : P) (v : Option Nat) : ThisSt P :=
  fun q => if q = p then v else σ q

/-- The run of the render effect of BindThis (sec-bindthis step 2.a) for the element `el`, with
    the each parts now designating the place `cur` and before the place `prev`: the element is
    assigned at `cur` unless the bound value already refers to it, and `null` is assigned at `prev`
    if it still refers to the element. -/
def thisRun {P : Type} [DecidableEq P] (el : Nat) (cur : P) (prev : Option P) (σ : ThisSt P) :
    ThisSt P :=
  if refersTo σ cur el then σ else
  let σ1 := assignAt σ cur (some el)
  match prev with
  | some q => if refersTo σ1 q el then assignAt σ1 q none else σ1
  | none => σ1

/-- The teardown of BindThis (sec-bindthis step 2.b): `null` is assigned at the current place only
    if it still refers to the element (bind.this.destroy). -/
def thisDestroy {P : Type} [DecidableEq P] (el : Nat) (cur : P) (σ : ThisSt P) : ThisSt P :=
  if refersTo σ cur el then assignAt σ cur none else σ

/-- **bind:this assigns the element** (bind.this.element, bind.this.each): after the run, the
    place designated by the current each parts refers to the element. -/
theorem this_run_assigns {P : Type} [DecidableEq P] (el : Nat) (cur : P) (prev : Option P)
    (hp : prev ≠ some cur) (σ : ThisSt P) : thisRun el cur prev σ cur = some el := by
  unfold thisRun refersTo
  by_cases h : (σ cur == some el) = true
  · simp only [h, ite_true]; simpa using h
  · simp only [show (σ cur == some el) = false by simpa using h, Bool.false_eq_true, ite_false]
    cases prev with
    | none => simp [assignAt]
    | some q =>
      have hq : q ≠ cur := fun h => hp (by rw [h])
      simp only
      split
      · simp [assignAt, Ne.symm hq]
      · simp [assignAt]

/-- **Moving an element** (bind.this.each): when the each parts of an item change, the element is
    assigned at the new place and the old place no longer refers to it. -/
theorem this_move {P : Type} [DecidableEq P] (el : Nat) (cur q : P) (hq : q ≠ cur) (σ : ThisSt P)
    (hr : refersTo σ cur el = false) :
    thisRun el cur (some q) σ cur = some el ∧ refersTo (thisRun el cur (some q) σ) q el = false := by
  refine ⟨this_run_assigns el cur (some q) (by simp [hq]) σ, ?_⟩
  simp only [thisRun, hr, Bool.false_eq_true, ite_false]
  split
  · simp [refersTo, assignAt]
  · rename_i h; simpa using h

/-- **Destroying an element does not clobber another one** (bind.this.destroy): when another
    element was bound to the same place in the meantime, destroying the first one leaves the
    place to the second; otherwise the place becomes `null`. -/
theorem this_no_clobber {P : Type} [DecidableEq P] (el el' : Nat) (p : P) (hne : el ≠ el')
    (σ : ThisSt P) :
    thisDestroy el p (thisRun el' p none (thisRun el p none σ)) p = some el' ∧
      thisDestroy el p (thisRun el p none σ) p = none := by
  have h1 : thisRun el p none σ p = some el := this_run_assigns el p none (by simp) σ
  have h2 : thisRun el' p none (thisRun el p none σ) p = some el' :=
    this_run_assigns el' p none (by simp) _
  constructor
  · simp only [thisDestroy, refersTo, h2]
    have : (some el' == some el) = false := by simp [Ne.symm hne]
    simp [this, h2]
  · simp [thisDestroy, refersTo, h1, assignAt]

/-! ## Server rendering and hydration of bind:value and bind:checked -/

/-- The `value` attribute that server rendering outputs for `bind:value` on an `input`
    (bind.server.value): none for a nullish value, the String of the value otherwise. -/
def serverValueAttr (O : BOracle V) (v : V) : Option String :=
  if O.nullish v then none else some (O.domString v)

/-- An input as the HTML parser creates it from the server output (sec-bind-server-rendering,
    sec-bind-hydration): its defaultValue (the `value` attribute) and its value property, which is
    the defaultValue unless the user typed `u` before hydration (bind.hydrate.user-input). -/
def parsedInput (O : BOracle V) (v : V) (u : Option String) : String × String :=
  let d := (serverValueAttr O v).getD ""
  (d, u.getD d)

/-- Hydration of `bind:value` on a text input (sec-bindvalue steps 4 and 5, bind.hydrate.user-input):
    the bound value (assigned when the value property differs from the defaultValue, or when the
    bound value is nullish and the value property is not empty) and the value property after the
    binding effect. -/
def hydrateValue (O : BOracle V) (v : V) (u : Option String) : V × String :=
  let (d, cur) := parsedInput O v u
  let s := if d != cur || (O.nullish v && cur != "") then O.str cur else v
  (s, (textValue O).effect s cur)

/-- A client mount of `bind:value` on a text input (sec-bindvalue): the input is created with an
    empty value property, and step 4 of BindValue assigns nothing. -/
def mountValue (O : BOracle V) (v : V) : V × String := (v, (textValue O).effect v "")

/-- **Hydration of bind:value is a mount** (sec-bind-hydration, bind.server.value,
    bind.value.initial): when the user did not type before hydration, the hydrated input has the
    bound value and the value property that a client mount gives. -/
theorem hydrate_value_eq_mount (O : BOracle V) (L : BLaws O) (v : V) :
    hydrateValue O v none = mountValue O v := by
  simp only [hydrateValue, parsedInput, serverValueAttr, mountValue, textValue, Option.getD_none]
  by_cases hn : O.nullish v = true
  · simp [hn, L.nullish_not_str v _ hn]
  · simp only [hn, Bool.false_eq_true, ite_false, Option.getD_some, bne_self_eq_false,
      Bool.false_and, Bool.or_false, Prod.mk.injEq, true_and]
    by_cases h1 : O.strictEq v (O.str (O.domString v)) = true
    · by_cases h2 : O.strictEq v (O.str "") = true
      · simp [h2, L.domString_of_strictEq v "" h2]
      · simp [h1, h2]
    · by_cases h2 : O.strictEq v (O.str "") = true
      · have := L.domString_of_strictEq v "" h2
        rw [this] at h1; exact absurd h2 h1
      · simp [h1, h2]

/-- **Hydration keeps what the user typed** (bind.hydrate.user-input): when the user typed `u`
    before hydration, different from the server-rendered value, the input keeps it and the binding
    assigns it. -/
theorem hydrate_value_user_input (O : BOracle V) (L : BLaws O) (v : V) (u : String)
    (hu : u ≠ ((serverValueAttr O v).getD "")) :
    hydrateValue O v (some u) = (O.str u, u) := by
  simp only [hydrateValue, parsedInput, Option.getD_some]
  have : ((serverValueAttr O v).getD "" != u) = true := by
    simp only [bne_iff_ne, ne_eq]; exact fun h => hu h.symm
  simp [this, textValue, L.strictEq_str]

/-- Hydration of `bind:checked` (sec-bindchecked steps 3 and 4, bind.server.checked,
    bind.hydrate.user-input): the server renders `checked` when the value is truthy; the checked
    property is the defaultChecked unless the user toggled it (`t`); the binding assigns the
    checked property when it differs from the defaultChecked or the bound value is nullish; the
    binding effect sets ToBoolean of the bound value. -/
def hydrateChecked (O : BOracle V) (v : V) (t : Bool) : V × Bool :=
  let d := O.toBool v
  let cur := if t then !d else d
  let s := if d != cur || O.nullish v then O.bool cur else v
  (s, O.toBool s)

/-- A client mount of `bind:checked`: the input is created unchecked; a nullish bound value is
    assigned the checked property (bind.checked.nullish). -/
def mountChecked (O : BOracle V) (v : V) : V × Bool :=
  let s := if O.nullish v then O.bool false else v
  (s, O.toBool s)

/-- **Hydration of bind:checked is a mount** (sec-bind-hydration, bind.server.checked,
    bind.checked.nullish): without user input, for a bound value whose ToBoolean is false when it
    is nullish, the hydrated checkbox has the bound value and the checked property that a client
    mount gives. -/
theorem hydrate_checked_eq_mount (O : BOracle V) (v : V)
    (hnull : O.nullish v = true → O.toBool v = false) :
    hydrateChecked O v false = mountChecked O v := by
  simp only [hydrateChecked, mountChecked, Bool.false_eq_true, ite_false, bne_self_eq_false,
    Bool.false_or]
  by_cases hn : O.nullish v = true
  · simp [hn, hnull hn]
  · simp [hn]

/-- **Hydration keeps a toggled checkbox** (bind.hydrate.user-input): when the user toggled the
    checkbox before hydration, it keeps its checked property and the binding assigns it. -/
theorem hydrate_checked_user_input (O : BOracle V) (L : BLaws O) (v : V) :
    hydrateChecked O v true = (O.bool (!O.toBool v), !O.toBool v) := by
  simp [hydrateChecked, L.toBool_bool]

end SvelteRender.BindEvents
