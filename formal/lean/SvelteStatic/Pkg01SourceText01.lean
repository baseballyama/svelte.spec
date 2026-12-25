/-
  Annex D.3 (SvelteStatic), package 01-source-text-01: mode determination
  (sec-mode-determination, options.runes, options.combine.runes-false-wins).

  * The `runes` option: `resolveRunes` is step 4 of ResolveComponentOptions with the call of a
    function value and the list of the calls made; `compileMode` resolves the option and then
    determines the mode. `check-mode` runs it.
  * The mode: `componentMode` is `determineMode`, the mode of every check of SvelteStatic, with the
    names of class expressions as references (sec-freerunereference); `componentMode_eq` says when
    the two agree and `className_rejected` that the component is rejected otherwise.
  * `Ready` relates the inputs: the syntax trees describe every JavaScript fragment of the
    component. `modeInputOk` decides it, and `check-mode` evaluates it on every input.
  * `mode_iff` characterizes the mode of a component by the syntax trees of its scripts and
    template: an `await` expression that no function contains (`AwaitIn`), or a rune name in an
    evaluated position (`Occ`) that no scope declares and that is no store subscription
    candidate. The theorems for the single requirements follow.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-mode).
-/
import SvelteStatic.Pkg01SourceText01Strip
import SvelteStatic.Pkg01SourceText01Names
import SvelteStatic.UnifiedFull

namespace SvelteStatic.Pkg01SourceText01

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-! ## The `runes` option -/

/-- The value of an item of a start tag that is an attribute named `runes` (options.element.boolean). -/
def runesValue : AttrItem → Option AttrValue
  | .attribute a => if a.name == "runes" then some a.value else none
  | _ => none

/-- The value of the `runes` attribute of the `<svelte:options>` element of a component, if it has
    one (mode.option-function-element, options.combine.runes-false-wins). -/
def runesAttribute (c : Component) : Option AttrValue :=
  c.options.head?.bind (fun e => e.attributes.findSome? runesValue)

/-- StaticOptionValue of the value of a `runes` attribute when it is a Boolean
    (sec-staticoptionvalue); any other value is an error (options.element.boolean). -/
def staticBool (syn : JsSyntax) : AttrValue → Option Bool
  | .boolean => some true
  | v => match v.singleExpression?.map (fun e => syn.shape e) with
    | some (.literal (.boolean b)) => some b
    | _ => none

/-- The argument of a call of a function option: an object whose only property is `filename`
    (mode.option-function, sec-evaluatefunctionoption). -/
structure CallArg where
  filename : String
deriving Repr, BEq, DecidableEq, Lean.ToJson, Lean.FromJson

/-- The value of the `runes` compile option (options.runes): absent, a Boolean, or a function, which
    is an oracle: for an argument it gives a Boolean or `undefined`, or throws. A value or result
    of another kind is implementation-defined (sec-validatecompileoptions). -/
inductive RunesOption where
  | absent
  | value (b : Bool)
  | function (f : CallArg → Except String (Option Bool))

/-- Step 4 of ResolveComponentOptions (sec-resolvecomponentoptions): the effective `runes` option,
    and the calls of the compile option that are made (options.runes, mode.option-function,
    mode.option-function-element). -/
def resolveRunes (syn : JsSyntax) (c : Component) (opt : RunesOption) (filename : String) :
    List CallArg × Except String (Option Bool) :=
  match runesAttribute c with
  | some v => ([], .ok (staticBool syn v))
  | none => match opt with
    | .absent => ([], .ok none)
    | .value b => ([], .ok (some b))
    | .function f => ([⟨filename⟩], f ⟨filename⟩)

/-! ## The mode -/

/-- The references that mode determination reads (DetermineComponentMode step 7,
    sec-freerunereference): the identifier references of the component and the names of its class
    expressions that start with `$`. -/
def modeRefs (syn : JsSyntax) (st : JsStatic) (c : Component) : List RefOcc :=
  refOccs syn st c ++ classRefOccs syn st c

/-- Steps 2 to 8 of DetermineComponentMode (sec-determinecomponentmode), from the effective option,
    whether a script or the template contains a top-level `await`, and whether each reference is
    a free rune reference. -/
def modeFrom (syn : JsSyntax) (st : JsStatic) (c : Component) (option : Option Bool)
    (await : Bool) (rs : List RefOcc) : SvelteStatic.Mode :=
  match option with
  | some true => .runes
  | some false => .legacy
  | none => if await || rs.any (·.isFreeRune syn st c) then .runes else .legacy

/-- DetermineComponentMode (sec-determinecomponentmode), with the names of class expressions as
    references (the last sentence of sec-freerunereference). -/
def componentMode (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    SvelteStatic.Mode :=
  modeFrom syn st c (effectiveRunes syn o c) (hasTopLevelAwait syn st c) (modeRefs syn st c)

/-- The mode in which a component is compiled with a value of the `runes` compile option, with the
    calls of that option (sec-resolvecomponentoptions step 4, then
    sec-determinecomponentmode). An exception of the function ends the compilation. -/
def compileMode (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (opt : RunesOption) (filename : String) : List CallArg × Except String SvelteStatic.Mode :=
  let r := resolveRunes syn c opt filename
  (r.1, r.2.map (fun b => componentMode syn st { o with runes := b } c))

theorem effectiveRunes_eq (syn : JsSyntax) (o : CheckOptions) (c : Component) :
    effectiveRunes syn o c = match runesAttribute c with
      | some v => (staticBool syn v).or o.runes
      | none => o.runes := by
  have h : ∀ a : Option AttrValue, (match a with
      | some AttrValue.boolean => some true
      | some v => match v.singleExpression?.map (fun e => syn.shape e) with
        | some (.literal (.boolean b)) => some b
        | _ => o.runes
      | none => o.runes) = match a with
      | some v => (staticBool syn v).or o.runes
      | none => o.runes := by
    intro a
    cases a with
    | none => rfl
    | some v =>
      cases v with
      | boolean => rfl
      | _ =>
        simp only [staticBool]
        split <;> rfl
  exact h (runesAttribute c)

/-! ## The option decides -/

/-- `<svelte:options>` of the component sets `runes` to `b` (sec-svelteoptionsrecord): it has an
    attribute named `runes`, the first of that name, whose static value is the Boolean `b`. -/
def ElementRunes (syn : JsSyntax) (c : Component) (b : Bool) : Prop :=
  ∃ e es pre a post, c.options = e :: es ∧ e.attributes = pre ++ .attribute a :: post ∧
    a.name = "runes" ∧ (∀ a', .attribute a' ∈ pre → a'.name ≠ "runes") ∧
    staticBool syn a.value = some b

/-- `<svelte:options>` of the component has a `runes` attribute (mode.option-function-element). -/
def HasRunesAttribute (c : Component) : Prop :=
  ∃ e es a, c.options = e :: es ∧ .attribute a ∈ e.attributes ∧ a.name = "runes"

theorem runesAttribute_some {c : Component} (h : HasRunesAttribute c) :
    ∃ v, runesAttribute c = some v := by
  obtain ⟨e, es, a, hc, ha, hn⟩ := h
  unfold runesAttribute
  simp only [hc, List.head?_cons, Option.bind_some]
  rw [← Option.isSome_iff_exists, List.findSome?_isSome_iff]
  exact ⟨_, ha, by simp [runesValue, hn]⟩

theorem runesAttribute_none {c : Component} (h : ¬HasRunesAttribute c) : runesAttribute c = none := by
  unfold runesAttribute
  cases hc : c.options with
  | nil => rfl
  | cons e es =>
    simp only [List.head?_cons, Option.bind_some]
    rw [List.findSome?_eq_none_iff]
    intro it hit
    cases it with
    | «attribute» a =>
      by_cases hn : a.name = "runes"
      · exact absurd ⟨e, es, a, hc, hit, hn⟩ h
      · simp [runesValue, hn]
    | _ => rfl

theorem runesAttribute_value {syn : JsSyntax} {c : Component} {b : Bool} (h : ElementRunes syn c b) :
    ∃ v, runesAttribute c = some v ∧ staticBool syn v = some b := by
  obtain ⟨e, es, pre, a, post, hc, ha, hn, hpre, hv⟩ := h
  refine ⟨a.value, ?_, hv⟩
  unfold runesAttribute
  simp only [hc, List.head?_cons, Option.bind_some, ha]
  rw [List.findSome?_append]
  have : pre.findSome? runesValue = none := by
    rw [List.findSome?_eq_none_iff]
    intro it hit
    cases it with
    | «attribute» a' => simp [runesValue, hpre a' hit]
    | _ => rfl
  rw [this]
  simp [runesValue, hn]

theorem componentMode_option {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    {b : Bool} (h : effectiveRunes syn o c = some b) :
    componentMode syn st o c = if b then .runes else .legacy := by
  unfold componentMode modeFrom
  rw [h]
  cases b <;> rfl

/-- **`<svelte:options runes>` decides the mode** (options.combine.runes-false-wins,
    mode.option-true, mode.option-false, mode.option-function-element): when the element sets
    `runes` to `b`, the mode is runes mode for `true` and legacy mode for `false`, whatever the
    value of the compile option (`opt`: absent, `true`, `false` or any function, also one that
    throws), the file name, the other options and the content of the component; the compile
    option is not called. -/
theorem element_wins (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) (b : Bool)
    (h : ElementRunes syn c b) (opt : RunesOption) (filename : String) :
    compileMode syn st o c opt filename = ([], .ok (if b then .runes else .legacy)) := by
  obtain ⟨v, hv, hb⟩ := runesAttribute_value h
  unfold compileMode resolveRunes
  simp only [hv, hb, Except.map]
  rw [componentMode_option (b := b) (by simp [effectiveRunes_eq, hv, hb])]

/-- **A function is not called when the element has the attribute** (mode.option-function-element):
    with a `runes` attribute on `<svelte:options>`, whatever its value, no call of the compile
    option is made, and the outcome is the same for every value of the option. -/
theorem function_not_called (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (h : HasRunesAttribute c) (opt : RunesOption) (filename : String) :
    (compileMode syn st o c opt filename).1 = [] ∧
      ∀ opt' filename', compileMode syn st o c opt filename = compileMode syn st o c opt' filename' := by
  obtain ⟨v, hv⟩ := runesAttribute_some h
  unfold compileMode resolveRunes
  simp [hv]

/-- **A function is called with the file name, and its result is the option** (mode.option-function,
    options.runes): without a `runes` attribute, a function value of the compile option is called
    exactly once, with `{ filename }`; when it throws, the compilation throws; when it returns
    `r`, the component is compiled in the mode that the option value `r` gives: runes mode for
    `true`, legacy mode for `false`, and for `undefined` the mode without the option. -/
theorem function_called (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (h : ¬HasRunesAttribute c) (f : CallArg → Except String (Option Bool)) (filename : String) :
    (compileMode syn st o c (.function f) filename).1 = [⟨filename⟩] ∧
    (∀ e, f ⟨filename⟩ = .error e →
      (compileMode syn st o c (.function f) filename).2 = .error e) ∧
    (∀ b, f ⟨filename⟩ = .ok (some b) →
      (compileMode syn st o c (.function f) filename).2 = .ok (if b then .runes else .legacy)) ∧
    (f ⟨filename⟩ = .ok none →
      (compileMode syn st o c (.function f) filename).2 =
        (compileMode syn st o c .absent filename).2) := by
  have hn := runesAttribute_none h
  unfold compileMode resolveRunes
  simp only [hn]
  refine ⟨trivial, fun e he => by rw [he]; rfl, fun b hb => ?_, fun he => by rw [he]⟩
  rw [hb]
  simp only [Except.map]
  rw [componentMode_option (b := b) (by rw [effectiveRunes_eq, hn])]

/-- **The Boolean values of the compile option** (options.runes, mode.option-true,
    mode.option-false): without a `runes` attribute, `true` gives runes mode and `false` legacy
    mode, whatever the content of the component. -/
theorem value_decides (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (h : ¬HasRunesAttribute c) (b : Bool) (filename : String) :
    compileMode syn st o c (.value b) filename = ([], .ok (if b then .runes else .legacy)) := by
  have hn := runesAttribute_none h
  unfold compileMode resolveRunes
  simp only [hn, Except.map]
  rw [componentMode_option (b := b) (by rw [effectiveRunes_eq, hn])]

end SvelteStatic.Pkg01SourceText01
