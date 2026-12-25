/-
  Annex D (SvelteStatic, SvelteLegacy), package 91-annex-b-legacy-03: the options `immutable` and
  `accessors` of a component, from the attributes of `<svelte:options>` and the compile options
  (legacy.immutable.svelte-options, legacy.accessors.svelte-options, options.combine.element-wins),
  and the props and the exports of an instance (legacy.props.runes-invalid,
  sec-legacy-props-declarations, sec-instanceexports).

  `view` computes from the abstract syntax and the options of a component what the runtime needs:
  whether it is immutable, whether it has accessors, its props and its exports. `run` is the
  runtime part: the variables of the instance are versioned sources (`SvelteLegacy.LegacyFull.jsSet`,
  which uses `legacyEquals`: StrictEquals or SafeEquals), and the instance exports object has a
  property for each export and, with accessors, for each prop. The subcommand `legacy-options`
  runs both.

  * `attribute_as_option`: with the attribute `n` whose value is the Boolean `b`, the component
    behaves, for all values and all operations, as the component without the attribute and with the
    compile option `n` set to `b`, whatever the compile option was.
  * `same_object_immutable`, `same_object_mutable`, `accessor_write`,
    `no_accessor_key`: what the two options change.
  * `runes_specifier_is_export`, `runes_no_props`: an export specifier in runes mode.
-/
import SvelteStatic.Pkg91AnnexBLegacy03
import SvelteLegacy.Pkg91AnnexBLegacy05

namespace SvelteStatic.Pkg91AnnexBLegacy03

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg01SourceText01
open SvelteLegacy (legacyEquals)
open SvelteLegacy.LegacyFull (jsSet)
open SvelteLegacy.Pkg91AnnexBLegacy05 (Val)

/-! ## The two options -/

/-- The value of the attribute `n` of the `<svelte:options>` element, if it has one
    (sec-svelte-options). -/
def optionAttribute (c : Component) (n : String) : Option AttrValue :=
  c.options.head?.bind (fun e => e.attributes.findSome? (fun
    | .attribute a => if a.name == n then some a.value else none
    | _ => none))

/-- The Boolean option `n` (options.combine.element-wins): the value of the attribute if the element
    has it (`staticBool`: no value is `true`; a value that is no Boolean is an error,
    options.element.boolean), and otherwise whether the compile option is `true`. -/
def effectiveBool (syn : JsSyntax) (co : OptValue) (c : Component) (n : String) : Bool :=
  match optionAttribute c n with
  | some v => (staticBool syn v).getD false
  | none => match co.get n with
    | .bool b => b
    | _ => false

/-- Whether the component is immutable (sec-legacy-immutable): by its option, or in runes mode. -/
def effectiveImmutable (u : UInput) (c : Component) : Bool :=
  (u.ctx c).runes || effectiveBool (u.ctx c).syn u.compileOptions c "immutable"

/-- Whether `compatibility.componentApi` is 4 (sec-legacy-component-api-option). -/
def componentApi4 (co : OptValue) : Bool :=
  match (co.get "compatibility").get "componentApi" with
  | .number t => t == "4"
  | _ => false

/-- Whether the component has accessors (sec-legacy-accessors): a custom element, or
    `compatibility.componentApi: 4`, or by its option in legacy mode (legacy.accessors.runes). -/
def effectiveAccessors (u : UInput) (c : Component) : Bool :=
  (u.ctx c).isCustomElement || componentApi4 u.compileOptions ||
    (!(u.ctx c).runes && effectiveBool (u.ctx c).syn u.compileOptions c "accessors")

/-! ## Props and exports -/

/-- The `let` or `var` binding of the instance script with the name `n`
    (sec-legacy-props-declarations item 2). -/
def variableNamed (c : Component) (n : String) : Option Binding :=
  (declaredInstanceBindings c).find? (fun b => b.name == n && (b.form == .let_ || b.form == .var_))

/-- The props of a legacy component as pairs (prop name, local name)
    (sec-legacy-props-declarations items 1 and 2). In runes mode an export declares no prop. -/
def propPairs (x : Ctx) : List (String × String) :=
  if x.runes then [] else x.instItems.flatMap (fun it => match it with
    | .variableDecl k _ true _ =>
      if k == .const_ then [] else (itemBindings .instance it).map (fun b => (b.name, b.name))
    | .exportNamed specs none _ => (specs.filter (fun s => !s.typeOnly &&
        (variableNamed x.c s.localName).isSome)).map (fun s => (s.exported, s.localName))
    | _ => [])

/-- The exports of an instance as pairs (exported name, local name): InstanceExports
    (sec-instanceexports), and in legacy mode the exports of sec-legacy-props-declarations item 3. -/
def exportPairs (x : Ctx) : List (String × String) :=
  x.instItems.flatMap (fun it => match it with
    | .functionDecl n _ _ true _ => [(n.name, n.name)]
    | .classDecl n true _ => [(n.name, n.name)]
    | .variableDecl .const_ _ true _ => (itemBindings .instance it).map (fun b => (b.name, b.name))
    | .exportNamed specs none _ => (specs.filter (fun s => !s.typeOnly &&
        (x.runes || (variableNamed x.c s.localName).isNone))).map (fun s => (s.exported, s.localName))
    | _ => [])

/-- The variables whose changes the template shows: in legacy mode every top-level `let` or `var`
    variable of the instance script (sec-legacy-state), in runes mode the state variables
    (sec-state-variables). -/
def reactiveNames (x : Ctx) : List String :=
  ((declaredInstanceBindings x.c).filter (fun b => (b.form == .let_ || b.form == .var_) &&
    (!x.runes || bindingRune x.syn x.c b == some .state ||
      bindingRune x.syn x.c b == some .stateRaw))).map (·.name)

/-- What the runtime of this module reads of a component. -/
structure View where
  immutable : Bool
  accessors : Bool
  props : List (String × String)
  exports : List (String × String)
  reactive : List String
deriving DecidableEq, Repr

/-- The view of a component (sec-legacy-immutable, sec-legacy-accessors,
    sec-legacy-props-declarations, sec-instanceexports). -/
def view (u : UInput) (c : Component) : View :=
  { immutable := effectiveImmutable u c, accessors := effectiveAccessors u c,
    props := propPairs (u.ctx c), exports := exportPairs (u.ctx c), reactive := reactiveNames (u.ctx c) }

/-! ## The runtime -/

/-- An instance: the field `n` of each object, the source of each variable (its value and its
    version, `jsSet`), the text that the template shows for each variable, and the version of the
    source at that time (sec-legacy-state-runtime, sec-flush). -/
structure Live where
  heap : Nat → Int
  src : String → Val × Nat
  shown : String → Int
  seen : String → Nat

/-- The text of a variable: a number, or the field `n` of an object. -/
def textOf (h : Nat → Int) : Val → Int
  | .num n => n
  | .ref r => h r
  | _ => 0

/-- Flush (sec-flush): the text of a reactive variable is evaluated again when its source was
    invalidated. -/
def flush (v : View) (s : Live) : Live :=
  let stale (l : String) := v.reactive.contains l && s.seen l != (s.src l).2
  { s with shown := fun l => if stale l then textOf s.heap (s.src l).1 else s.shown l,
           seen := fun l => if stale l then (s.src l).2 else s.seen l }

/-- The creation of an instance: a prop takes the value that the parent passes under its prop name
    (legacy.props.declare), every other variable has the value of its initializer. -/
def create (v : View) (heap : Nat → Int) (init : String → Val) (parent : List (String × Val)) : Live :=
  let value (l : String) := ((v.props.find? (fun p => p.2 == l)).bind (fun p => parent.lookup p.1)).getD
    (init l)
  { heap, src := fun l => (value l, 0), shown := fun l => textOf heap (value l), seen := fun _ => 0 }

/-- A write of a variable of the instance: the source is set, with the equality of the component
    (InternalSet step 1, legacy.immutable.equality). -/
def setVar (v : View) (s : Live) (l : String) (x : Val) : Live :=
  { s with src := fun j => if j = l then
      jsSet SvelteLegacy.Pkg91AnnexBLegacy05.O v.immutable (s.src l) x else s.src j }

/-- What happens to an instance: the component assigns a number to a variable, the component
    assigns the field `n` of the object of a variable and then the same object to the variable
    (`l.n = k; l = l`), or the owner of the instance assigns a property of the instance exports
    object. -/
inductive Op where
  | assign (l : String) (k : Int)
  | sameObject (l : String) (k : Int)
  | write (key : String) (k : Int)
deriving Repr

/-- The local name of an accessor of the instance exports object (legacy.accessors.option). -/
def accessorOf (v : View) (key : String) : Option String :=
  if v.accessors then (v.props.find? (fun p => p.1 == key)).map (·.2) else none

/-- One operation and the flush after it. -/
def step (v : View) (s : Live) : Op → Live
  | .assign l k => flush v (setVar v s l (.num k))
  | .sameObject l k => match (s.src l).1 with
    | .ref r => flush v (setVar v { s with heap := fun j => if j = r then k else s.heap j } l (.ref r))
    | _ => s
  | .write key k => match accessorOf v key with
    | some l => flush v (setVar v s l (.num k))
    | none => s

/-- The instance after a sequence of operations. -/
def run (v : View) (heap : Nat → Int) (init : String → Val) (parent : List (String × Val))
    (ops : List Op) : Live := ops.foldl (step v) (create v heap init parent)

/-- The property names of the instance exports object (sec-component-instance-exports,
    legacy.props.exports): the exports, and with accessors the props. -/
def instanceKeys (v : View) : List String :=
  v.exports.map (·.1) ++ if v.accessors then v.props.map (·.1) else []

/-- A read of the property `key` of the instance exports object: the current value of its variable
    (source.interface.instance-export-value, legacy.accessors.option). -/
def readKey (v : View) (s : Live) (key : String) : Option Val :=
  match v.exports.find? (fun p => p.1 == key) with
  | some p => some (s.src p.2).1
  | none => (accessorOf v key).map (fun l => (s.src l).1)

/-! ## The attribute and the compile option -/

/-- The component without the attribute `n` of `<svelte:options>`. -/
def withoutAttribute (c : Component) (n : String) : Component :=
  { c with options := c.options.map (fun e => { e with attributes := e.attributes.filter (fun
      | .attribute a => a.name != n
      | _ => true) }) }

/-- The compile options with the option `n` set to `b`. -/
def withOption (co : OptValue) (n : String) (b : Bool) : OptValue :=
  match co with
  | .object ps => .object (⟨n, .bool b⟩ :: ps)
  | _ => .object [⟨n, .bool b⟩]

theorem get_withOption (co : OptValue) (n : String) (b : Bool) :
    (withOption co n b).get n = .bool b := by
  cases co <;> simp [withOption, OptValue.get]

theorem get_withOption_ne (co : OptValue) {n m : String} (b : Bool) (h : m ≠ n) :
    (withOption co n b).get m = co.get m := by
  have : (n == m) = false := by simpa using Ne.symm h
  cases co <;> simp [withOption, OptValue.get, this]

/-- Leaving out elements that a search does not find does not change its result. -/
theorem findSome_filter {α β : Type} (p : α → Bool) (f : α → Option β)
    (h : ∀ a, p a = true ∨ f a = none) : ∀ l : List α, (l.filter p).findSome? f = l.findSome? f
  | [] => rfl
  | a :: l => by
    have ih := findSome_filter p f h l
    rw [List.filter_cons]
    split
    · rw [List.findSome?_cons, List.findSome?_cons, ih]
    · rename_i hp
      rw [List.findSome?_cons, (h a).resolve_left hp, ih]

theorem optionAttribute_without (c : Component) {n m : String} (h : m ≠ n) :
    optionAttribute (withoutAttribute c n) m = optionAttribute c m := by
  unfold optionAttribute withoutAttribute
  cases c.options with
  | nil => rfl
  | cons e l =>
    simp only [List.map_cons, List.head?_cons, Option.bind_some]
    refine findSome_filter _ _ (fun it => ?_) _
    cases it with
    | «attribute» a =>
      by_cases ha : a.name = n
      · refine .inr ?_
        have : (a.name == m) = false := by rw [ha]; simpa using Ne.symm h
        simp [this]
      · exact .inl (by simpa using ha)
    | _ => exact .inl rfl

theorem optionAttribute_removed (c : Component) (n : String) :
    optionAttribute (withoutAttribute c n) n = none := by
  unfold optionAttribute withoutAttribute
  cases c.options with
  | nil => rfl
  | cons e l =>
    simp only [List.map_cons, List.head?_cons, Option.bind_some, List.findSome?_eq_none_iff,
      List.mem_filter]
    rintro it ⟨_, h⟩
    cases it with
    | «attribute» a =>
      have : (a.name == n) = false := by simpa using h
      simp [this]
    | _ => rfl

theorem effectiveRunes_attribute (syn : JsSyntax) (o : CheckOptions) (c : Component) :
    effectiveRunes syn o c = match optionAttribute c "runes" with
      | some AttrValue.boolean => some true
      | some v => match v.singleExpression?.map (fun e => syn.shape e) with
        | some (.literal (.boolean b)) => some b
        | _ => o.runes
      | none => o.runes := rfl

/-- The input with the option `n` set to `b`. -/
def setOption (u : UInput) (n : String) (b : Bool) : UInput :=
  { u with compileOptions := withOption u.compileOptions n b }

theorem ofCompile_with (co : OptValue) {n : String} (b : Bool)
    (h1 : n ≠ "runes") (h2 : n ≠ "customElement") (h3 : n ≠ "experimental") :
    CheckOptions.ofCompile (withOption co n b) = CheckOptions.ofCompile co := by
  unfold CheckOptions.ofCompile
  rw [get_withOption_ne _ _ (Ne.symm h1), get_withOption_ne _ _ (Ne.symm h2),
    get_withOption_ne _ _ (Ne.symm h3)]

theorem mode_without (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) {n : String}
    (h : n ≠ "runes") : determineMode syn st o (withoutAttribute c n) = determineMode syn st o c := by
  have he : effectiveRunes syn o (withoutAttribute c n) = effectiveRunes syn o c := by
    rw [effectiveRunes_attribute, effectiveRunes_attribute, optionAttribute_without c (Ne.symm h)]
  unfold determineMode
  rw [he]
  rfl

theorem customElement_without (x y : Ctx) {n : String} (h : n ≠ "customElement")
    (hc : y.c = withoutAttribute x.c n) (hs : y.syn = x.syn) (ho : y.opts = x.opts) :
    y.isCustomElement = x.isCustomElement := by
  unfold Ctx.isCustomElement
  rw [hc, hs, ho]
  congr 1
  unfold withoutAttribute
  rw [List.any_map]
  congr 1
  funext e
  simp only [Function.comp, List.any_filter]
  congr 1
  funext it
  cases it with
  | «attribute» a =>
    by_cases ha : a.name = n
    · have : (a.name == "customElement") = false := by rw [ha]; simpa using h
      simp [this]
    · simp [ha]
  | _ => simp

theorem runes_set (u : UInput) (c : Component) {n : String} (b : Bool)
    (h1 : n ≠ "runes") (h2 : n ≠ "customElement") (h3 : n ≠ "experimental") :
    ((setOption u n b).ctx (withoutAttribute c n)).runes = (u.ctx c).runes := by
  unfold Ctx.runes UInput.ctx mkCtx setOption
  dsimp only
  rw [ofCompile_with _ _ h1 h2 h3, mode_without _ _ _ _ h1]

theorem effectiveBool_set (syn : JsSyntax) (co : OptValue) (c : Component) (n : String) (b : Bool)
    {v : AttrValue} (hv : optionAttribute c n = some v) (hb : staticBool syn v = some b) :
    effectiveBool syn (withOption co n b) (withoutAttribute c n) n = effectiveBool syn co c n := by
  unfold effectiveBool
  rw [optionAttribute_removed, hv, get_withOption]
  simp [hb]

theorem effectiveBool_other (syn : JsSyntax) (co : OptValue) (c : Component) {n m : String} (b : Bool)
    (h : m ≠ n) : effectiveBool syn (withOption co n b) (withoutAttribute c n) m =
      effectiveBool syn co c m := by
  unfold effectiveBool
  rw [optionAttribute_without c h, get_withOption_ne _ _ h]

/-- **The attribute takes precedence and has the effect of the option**
    (legacy.immutable.svelte-options, legacy.accessors.svelte-options, options.combine.element-wins): the
    view of a component whose `<svelte:options>` has the attribute `immutable` or `accessors` with
    the Boolean value `b` is that of the component without the attribute and with the compile
    option set to `b`, whatever the compile option was. -/
theorem view_attribute (u : UInput) (c : Component) (n : String) (b : Bool)
    (hn : n = "immutable" ∨ n = "accessors") {v : AttrValue} (hv : optionAttribute c n = some v)
    (hb : staticBool (uSyn u.groups u.syntax) v = some b) :
    view u c = view (setOption u n b) (withoutAttribute c n) := by
  have h1 : n ≠ "runes" := by rcases hn with rfl | rfl <;> decide
  have h2 : n ≠ "customElement" := by rcases hn with rfl | rfl <;> decide
  have h3 : n ≠ "experimental" := by rcases hn with rfl | rfl <;> decide
  have h4 : n ≠ "compatibility" := by rcases hn with rfl | rfl <;> decide
  have hr := runes_set u c b h1 h2 h3
  have hb' : ∀ m, effectiveBool (uSyn u.groups u.syntax) (withOption u.compileOptions n b)
      (withoutAttribute c n) m = effectiveBool (uSyn u.groups u.syntax) u.compileOptions c m := by
    intro m
    by_cases hm : m = n
    · subst hm; exact effectiveBool_set _ _ _ _ _ hv hb
    · exact effectiveBool_other _ _ _ _ hm
  have hce : ((setOption u n b).ctx (withoutAttribute c n)).isCustomElement =
      (u.ctx c).isCustomElement :=
    customElement_without _ _ h2 rfl rfl (ofCompile_with _ _ h1 h2 h3)
  have hapi : componentApi4 (setOption u n b).compileOptions = componentApi4 u.compileOptions := by
    unfold componentApi4 setOption
    dsimp only
    rw [get_withOption_ne _ _ (Ne.symm h4)]
  have hi := hb' "immutable"
  have ha := hb' "accessors"
  unfold view
  congr 1
  · unfold effectiveImmutable
    rw [hr]
    exact congrArg _ hi.symm
  · unfold effectiveAccessors
    rw [hr, hce, hapi]
    exact congrArg (fun q => _ || (_ && q)) ha.symm
  · unfold propPairs
    rw [hr]; rfl
  · unfold exportPairs
    rw [hr]; rfl
  · unfold reactiveNames
    rw [hr]; rfl

/-- **`view_attribute` for the behavior of the instance** (legacy.immutable.svelte-options,
    legacy.accessors.svelte-options): for all initial values, all props of the parent and all
    sequences of operations, the attribute `n` with the value `b` gives the same instance, the same
    DOM and the same properties of the instance exports object as the compile option `n: b`
    without the attribute. -/
theorem attribute_as_option (u : UInput) (c : Component) (n : String) (b : Bool)
    (hn : n = "immutable" ∨ n = "accessors") {v : AttrValue} (hv : optionAttribute c n = some v)
    (hb : staticBool (uSyn u.groups u.syntax) v = some b) (heap : Nat → Int) (init : String → Val)
    (parent : List (String × Val)) (ops : List Op) :
    let w := view (setOption u n b) (withoutAttribute c n)
    run (view u c) heap init parent ops = run w heap init parent ops ∧
      instanceKeys (view u c) = instanceKeys w ∧
      ∀ key, readKey (view u c) (run (view u c) heap init parent ops) key =
        readKey w (run w heap init parent ops) key := by
  intro w
  have h : view u c = w := view_attribute u c n b hn hv hb
  rw [h]
  exact ⟨rfl, rfl, fun _ => rfl⟩

/-! ## What the options change -/

/-- The template shows the current state of the sources: the state after a flush. -/
def Settled (v : View) (s : Live) : Prop := ∀ l ∈ v.reactive, s.seen l = (s.src l).2

theorem flush_settled (v : View) (s : Live) : Settled v (flush v s) := by
  intro l hl
  unfold flush
  by_cases h : s.seen l = (s.src l).2 <;> simp [hl, h]

theorem step_settled (v : View) (s : Live) (o : Op) (h : Settled v s) : Settled v (step v s o) := by
  unfold step
  repeat' split
  all_goals first | exact flush_settled v _ | exact h

/-- After its creation and after every operation, an instance is settled. -/
theorem run_settled (v : View) (heap : Nat → Int) (init : String → Val) (parent : List (String × Val))
    (ops : List Op) : Settled v (run v heap init parent ops) := by
  unfold run
  have h : ∀ (ops : List Op) (s : Live), Settled v s → Settled v (ops.foldl (step v) s) := by
    intro ops
    induction ops with
    | nil => intro s h; exact h
    | cons o t ih => intro s h; exact ih _ (step_settled v s o h)
  exact h ops _ (fun _ _ => rfl)

/-- **Immutable: assigning the same object does not invalidate the variable**
    (legacy.immutable.svelte-options, legacy.immutable.equality): the field of the object has the new
    value, and the DOM shows the old one. -/
theorem same_object_immutable (v : View) (hi : v.immutable = true) (s : Live) (l : String) (k : Int)
    (r : Nat) (hs : Settled v s) (hr : (s.src l).1 = .ref r) :
    (step v s (.sameObject l k)).heap r = k ∧ (step v s (.sameObject l k)).shown = s.shown := by
  have hj : jsSet SvelteLegacy.Pkg91AnnexBLegacy05.O true (s.src l) (.ref r) = s.src l := by
    unfold jsSet legacyEquals SvelteLegacy.strictEquals SvelteLegacy.Pkg91AnnexBLegacy05.O
    simp [hr]
  unfold step
  simp only [hr]
  unfold flush setVar
  simp only [hi, hj, ↓reduceIte, true_and]
  funext j
  have hsrc : (if j = l then s.src l else s.src j) = s.src j := by split <;> simp_all
  by_cases hm : j ∈ v.reactive
  · simp [hsrc, hs j hm]
  · simp [hm]

/-- **Not immutable: assigning the same object invalidates the variable**
    (legacy.immutable.svelte-options, legacy.state.equality): the DOM shows the new value of the
    field. -/
theorem same_object_mutable (v : View) (hi : v.immutable = false) (s : Live) (l : String) (k : Int)
    (r : Nat) (hs : Settled v s) (hl : l ∈ v.reactive) (hr : (s.src l).1 = .ref r) :
    (step v s (.sameObject l k)).shown l = k := by
  have hj : jsSet SvelteLegacy.Pkg91AnnexBLegacy05.O false (s.src l) (.ref r) =
      (.ref r, (s.src l).2 + 1) := by
    unfold jsSet legacyEquals SvelteLegacy.safeEquals SvelteLegacy.Pkg91AnnexBLegacy05.O
    have : (JsType.object == JsType.object) = true := rfl
    simp [hr, SvelteLegacy.Pkg91AnnexBLegacy05.valTypeOf, this]
  unfold step
  simp only [hr]
  unfold flush setVar
  simp only [hi, hj, ↓reduceIte]
  simp [hl, hs l hl, textOf]

/-- The template shows the number that each reactive variable holds (sec-flush). -/
def Shows (v : View) (s : Live) : Prop :=
  ∀ l ∈ v.reactive, ∀ n, (s.src l).1 = .num n → s.shown l = n

theorem jsSet_cases (i : Bool) (cur : Val × Nat) (x : Val) :
    jsSet SvelteLegacy.Pkg91AnnexBLegacy05.O i cur x = cur ∨
      jsSet SvelteLegacy.Pkg91AnnexBLegacy05.O i cur x = (x, cur.2 + 1) := by
  unfold jsSet; split
  · exact .inl rfl
  · exact .inr rfl

theorem set_shows (v : View) (s : Live) (l : String) (x : Val) (hs : Settled v s) (hn : Shows v s) :
    Shows v (flush v (setVar v s l x)) := by
  intro j hj n h
  unfold flush setVar at h ⊢
  simp only at h ⊢
  by_cases hjl : j = l
  · subst hjl
    simp only [↓reduceIte] at h ⊢
    rcases jsSet_cases v.immutable (s.src j) x with hc | hc
    · rw [hc] at h ⊢
      simp [hs j hj, hn j hj n h]
    · rw [hc] at h ⊢
      simp only at h
      simp [hj, hs j hj, h, textOf]
  · simp only [hjl, ↓reduceIte] at h ⊢
    simp [hs j hj, hn j hj n h]

theorem step_shows (v : View) (s : Live) (o : Op) (hs : Settled v s) (hn : Shows v s) :
    Shows v (step v s o) := by
  cases o with
  | assign l k => exact set_shows v s l _ hs hn
  | sameObject l k =>
    show Shows v (match (s.src l).1 with
      | .ref r => flush v (setVar v { s with heap := fun j => if j = r then k else s.heap j } l (.ref r))
      | _ => s)
    split
    · exact set_shows v { s with heap := _ } l _ hs hn
    · exact hn
  | write key k =>
    show Shows v (match accessorOf v key with
      | some l => flush v (setVar v s l (.num k))
      | none => s)
    split
    · exact set_shows v s _ _ hs hn
    · exact hn

/-- After its creation and after every operation, an instance shows the numbers of its variables. -/
theorem run_shows (v : View) (heap : Nat → Int) (init : String → Val) (parent : List (String × Val))
    (ops : List Op) : Shows v (run v heap init parent ops) := by
  unfold run
  have h : ∀ (ops : List Op) (s : Live), Settled v s → Shows v s → Shows v (ops.foldl (step v) s) := by
    intro ops
    induction ops with
    | nil => intro s _ h; exact h
    | cons o t ih => intro s hs h; exact ih _ (step_settled v s o hs) (step_shows v s o hs h)
  refine h ops _ (fun _ _ => rfl) ?_
  intro l _ n hl
  unfold create at hl ⊢
  simp only at hl ⊢
  rw [hl]; rfl

/-- The props of a view have distinct prop names (ECMA-262, early errors of ModuleItemList: exported
    names are distinct) and distinct variables. -/
def Distinct (l : List (String × String)) : Prop := (l.map (·.1)).Nodup

theorem find_key {l : List (String × String)} {p : String × String} (h : Distinct l) (hp : p ∈ l) :
    l.find? (fun q => q.1 == p.1) = some p := by
  induction l with
  | nil => cases hp
  | cons a l ih =>
    unfold Distinct at h ih
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have : (a.1 == p.1) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun he => h.1 _ hp he.symm
      rw [List.find?_cons, this]
      exact ih h.2 hp

/-- **With accessors, a prop is a property of the instance exports object that writes it**
    (legacy.accessors.svelte-options, legacy.accessors.option): after `instance.key = k` the
    variable of the prop holds `k` and the DOM shows it. -/
theorem accessor_write (v : View) (ha : v.accessors = true) (hd : Distinct v.props) (s : Live)
    {key l : String} (hp : (key, l) ∈ v.props) (k : Int) (hs : Settled v s) (hl : l ∈ v.reactive)
    (hn : Shows v s) :
    key ∈ instanceKeys v ∧ ((step v s (.write key k)).src l).1 = .num k ∧
      (step v s (.write key k)).shown l = k := by
  have hacc : accessorOf v key = some l := by
    unfold accessorOf
    rw [ha]
    have := find_key hd hp
    simp only at this
    simp [this]
  refine ⟨?_, ?_⟩
  · unfold instanceKeys
    rw [ha]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hp, rfl⟩)
  · unfold step
    simp only [hacc]
    unfold flush setVar
    simp only [↓reduceIte]
    unfold jsSet
    split
    · rename_i he
      have hv : (s.src l).1 = .num k := by
        have hnum : ∀ i : Bool, legacyEquals SvelteLegacy.Pkg91AnnexBLegacy05.O i (.num k)
            (s.src l).1 = true → (s.src l).1 = .num k := by
          intro i h
          cases i <;>
            simp only [legacyEquals, SvelteLegacy.safeEquals, SvelteLegacy.strictEquals,
              SvelteLegacy.Pkg91AnnexBLegacy05.O, Bool.false_eq_true, ↓reduceIte] at h
          · by_cases hq : (s.src l).1 = .num k
            · exact hq
            · simp [Ne.symm hq] at h
          · exact (of_decide_eq_true h).symm
        exact hnum _ he
      refine ⟨hv, ?_⟩
      simp [hs l hl, hn l hl k hv]
    · simp [hl, hs l hl, textOf]

/-- **Without accessors a prop is no property of the instance exports object**
    (legacy.accessors.svelte-options, legacy.props.exports), and assigning a property of that name
    changes nothing in the component. -/
theorem no_accessor_key (v : View) (ha : v.accessors = false) (key : String)
    (he : key ∉ v.exports.map (·.1)) (s : Live) (k : Int) :
    key ∉ instanceKeys v ∧ readKey v s key = none ∧ step v s (.write key k) = s := by
  have hf : v.exports.find? (fun p => p.1 == key) = none := by
    rw [List.find?_eq_none]
    intro p hp h
    exact he (List.mem_map.mpr ⟨p, hp, by simpa using h⟩)
  unfold instanceKeys readKey step accessorOf
  simp only [ha, hf]
  simpa using he

/-- **The four attributes in a legacy component** (legacy.immutable.svelte-options,
    legacy.accessors.svelte-options): `immutable` makes the component immutable and
    `immutable={false}` makes it not immutable; `accessors` gives it accessors and
    `accessors={false}` takes them away, except from a custom element and under
    `compatibility.componentApi: 4` (sec-legacy-accessors). No compile option `immutable` or
    `accessors` changes this. -/
theorem legacy_attribute (u : UInput) (c : Component) (hm : modeOf u c = .legacy) {v : AttrValue}
    {b : Bool} (hb : staticBool (uSyn u.groups u.syntax) v = some b) :
    (optionAttribute c "immutable" = some v → (view u c).immutable = b) ∧
    (optionAttribute c "accessors" = some v → (view u c).accessors =
      ((u.ctx c).isCustomElement || componentApi4 u.compileOptions || b)) := by
  have hr := (legacy_iff u c).mpr hm
  constructor
  · intro hv
    show effectiveImmutable u c = b
    unfold effectiveImmutable effectiveBool
    rw [hr, hv]
    show (false || (staticBool (uSyn u.groups u.syntax) v).getD false) = b
    rw [hb]; rfl
  · intro hv
    show effectiveAccessors u c = _
    unfold effectiveAccessors effectiveBool
    rw [hr, hv]
    show (_ || (!false && (staticBool (uSyn u.groups u.syntax) v).getD false)) = _
    rw [hb]; rfl

/-! ## Export specifiers in runes mode -/

/-- **In runes mode an export declares no prop** (legacy.props.runes-invalid). -/
theorem runes_no_props (u : UInput) (c : Component) (hm : modeOf u c = .runes) :
    (view u c).props = [] := by
  show propPairs (u.ctx c) = []
  unfold propPairs
  rw [(runes_iff u c).mpr hm]
  rfl

/-- An export specifier `l as n` of the instance script that is not type-only. -/
def HasSpecifier (c : Component) (l n : String) : Prop :=
  ∃ specs code, .exportNamed specs none code ∈ itemsOf (instanceScript c) ∧
    ∃ s ∈ specs, s.localName = l ∧ s.exported = n ∧ s.typeOnly = false

/-- **In runes mode an export specifier of a `let` binding is an export** (legacy.props.runes-invalid):
    the instance exports object has the property, a value that the parent passes under that name
    does not change the variable, and after every sequence of operations the property reads the
    current value of the variable. -/
theorem runes_specifier_is_export (u : UInput) (c : Component) (hm : modeOf u c = .runes)
    {l n : String} (hs : HasSpecifier c l n) (hd : Distinct (view u c).exports) (heap : Nat → Int)
    (init : String → Val) (parent : List (String × Val)) (ops : List Op) :
    n ∈ instanceKeys (view u c) ∧
      run (view u c) heap init parent ops = run (view u c) heap init [] ops ∧
      readKey (view u c) (run (view u c) heap init parent []) n = some (init l) ∧
      readKey (view u c) (run (view u c) heap init parent ops) n =
        some ((run (view u c) heap init parent ops).src l).1 := by
  have hp := runes_no_props u c hm
  have hmem : (n, l) ∈ (view u c).exports := by
    obtain ⟨specs, code, hi, s, hs, rfl, rfl, ht⟩ := hs
    show _ ∈ exportPairs (u.ctx c)
    unfold exportPairs
    refine List.mem_flatMap.mpr ⟨_, hi, ?_⟩
    refine List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, ?_⟩, rfl⟩
    rw [(runes_iff u c).mpr hm, ht]
    rfl
  have hk := find_key hd hmem
  simp only at hk
  have hread : ∀ s, readKey (view u c) s n = some (s.src l).1 := by
    intro s
    unfold readKey
    rw [hk]
  refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_, hmem, rfl⟩), ?_, ?_, hread _⟩
  · unfold run create
    rw [hp]
    rfl
  · rw [hread]
    unfold run create
    rw [hp]
    rfl

end SvelteStatic.Pkg91AnnexBLegacy03
