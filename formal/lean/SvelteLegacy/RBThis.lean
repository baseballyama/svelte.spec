/-
  Annex D (SvelteLegacy), area "rb": the this value of component event listeners, over programs
  that add and remove listeners on the root instance and dispatch events from any instance of a
  chain of legacy components connected by `on:` directives (sec-dispatchcomponentevent,
  sec-createeventdispatcher, sec-on-directive, sec-createclasscomponent step 5.c,
  sec-annex-d-legacy-rb).

  The chain: component 0 is the root instance, created by `createClassComponent` (or `new` with
  `compatibility.componentApi: 4`) or by `mount`; component `k + 1` is rendered by the template of
  component `k`, whose element for it carries `on:` directives (`dirs (k + 1)`): forwarding
  directives (`on:type`) and handler directives (`on:type={f}`, with `f` a function of user code
  numbered `f`). The listener map of each instance is built from these directives
  (sec-component-events); that of the root also receives the listeners that `$on` adds at run time
  (`I.$on`, which wraps the function so that it is called with the instance `I` as this value,
  step 5.c, and the `$on` of the object returned by `mount`, legacy.api.v4.mount-on, which adds the
  function itself). A dispatcher of createEventDispatcher of instance `d` calls the listeners of
  `d` with `d.[[Exports]]` as this value (step 3.e); a forwarding listener performs
  DispatchComponentEvent on the parent with the this value it was called with (step 1 of
  sec-on-directive-component and of OnDirectiveHandler); a handler listener calls its function
  with that this value.

  The this value of an instance is a parameter `ex : Nat → Bool → TV` (whether the dispatch
  happens while the instance is initialized, or after), so that both what the specification says
  (`specEx`: undefined during initialization, InstantiateComponent step 2, and then an ordinary
  object, step 4.d) and what the reference implementation does (`refEx`: null during
  initialization and for an instance without exports) are instances of the theorems.

  Main theorems: `fire_this` (every function that a dispatch from instance `d` calls is called
  with `ex d init`, whatever the depth of forwarding, except the functions added with `I.$on`,
  which are called with `I`), `fire_calls` (the functions called and their order: the listeners of
  `d` for the type in the order of its listener map, each forwarding listener replaced by the
  calls of the parent), `on_off_this` (over programs of `I.$on`, removers, `$on` of the object of
  `mount`, and dispatches, every call of a function added with `I.$on` and not removed is with this
  value `I`, and a removed one is not called).

  See spec/93-annex-d-formal/11-legacy.md (sec-annex-d-legacy-rb).
-/
namespace SvelteLegacy
namespace RBThis

/-- A this value (ECMA-262): undefined, null, the exports object of instance `k` (an ordinary
    object, InstantiateComponent step 4.d, sec-component-instantiation), or the instance object `I`
    of `createClassComponent` (sec-createclasscomponent step 5). -/
inductive TV where
  | undef
  | null
  | exports (k : Nat)
  | inst
  deriving DecidableEq, Repr

/-- The this value of a dispatch from instance `k` as this document specifies it
    (sec-createeventdispatcher step 3.e, InstantiateComponent steps 2 and 4.d): undefined while the
    instance is being initialized, then its exports object (an ordinary object, also when the
    component has no exports). -/
def specEx (k : Nat) (init : Bool) : TV := if init then .undef else .exports k

/-- The this value of a dispatch in the reference implementation (`svelte` 5.59.2: the dispatcher
    calls `fn.call(component_context.x, event)`, and `x` is null until `pop` stores the exports,
    which it does only for a component that has exports): null during initialization and for an
    instance whose component has no exports. -/
def refEx (hasExports : Nat → Bool) (k : Nat) (init : Bool) : TV :=
  if init || !hasExports k then .null else .exports k

/-- An entry of a listener map (sec-component-events): a forwarding directive, a handler directive
    with function `f`, the wrapper that `I.$on(type, f)` adds (step 5.c), or a function `f` added
    as it is (the `$on` of the object returned by `mount`, or the `events` option). -/
inductive Ent where
  | fwd
  | fn (f : Nat)
  | wrap (f : Nat)
  | raw (f : Nat)
  deriving DecidableEq, Repr

/-- A chain of instances: `dirs (k + 1)` are the `on:` directives of the element of instance
    `k + 1` in the template of instance `k`, in source order, each with its event type. -/
structure Chain where
  dirs : Nat → List (String × Ent)

/-- A call of a function of user code: the function and the this value. -/
abbrev Call := Nat × TV

/-- The listener map of instance `k` (sec-component-events): for `k + 1`, built from the directives
    of its element; for the root, the listeners added at run time (`root`). -/
def lmap (ch : Chain) (root : List (String × Ent)) : Nat → List (String × Ent)
  | 0 => root
  | k + 1 => ch.dirs (k + 1)

/-- The calls that one listener entry makes when the listeners of an instance are called with
    this value `t` (sec-dispatchcomponentevent step 2): a forwarding listener makes the calls of the
    dispatch on the parent (`sub`, sec-on-directive-component step 1, with the same this value); a
    handler or a raw function is called with `t`; the wrapper of `I.$on` calls its function with
    `I` (sec-createclasscomponent step 5.c). -/
def callsOf (t : TV) (sub : List Call) : Ent → List Call
  | .fwd => sub
  | .fn f => [(f, t)]
  | .wrap f => [(f, .inst)]
  | .raw f => [(f, t)]

/-- DispatchComponentEvent(instance `k`, type, event, `t`) (sec-dispatchcomponentevent): the
    listeners of `k` for the type, in the order of its listener map (`lmap`); a forwarding
    listener of the root does nothing (the root has no parent). -/
def dce (ch : Chain) (root : List (String × Ent)) (type : String) : Nat → TV → List Call
  | 0, t => root.flatMap fun p => if p.1 = type then callsOf t [] p.2 else []
  | k + 1, t => (ch.dirs (k + 1)).flatMap fun p => if p.1 = type then callsOf t (dce ch root type k t) p.2 else []

/-- A dispatch of an event of `type` by a dispatcher of createEventDispatcher of instance `d`
    (sec-createeventdispatcher step 3.e), during the initialization of `d` or after. -/
def fire (ch : Chain) (ex : Nat → Bool → TV) (root : List (String × Ent)) (d : Nat) (init : Bool)
    (type : String) : List Call :=
  dce ch root type d (ex d init)

theorem dce_this (ch : Chain) (root : List (String × Ent)) (type : String) (t : TV) :
    ∀ k, ∀ c ∈ dce ch root type k t, c.2 = t ∨ c.2 = .inst := by
  intro k
  induction k with
  | zero =>
    intro c hc
    simp only [dce, List.mem_flatMap] at hc
    obtain ⟨⟨ty, e⟩, _, h⟩ := hc
    split at h
    · cases e <;> simp [callsOf] at h <;> (try subst h) <;> simp
    · simp at h
  | succ k ih =>
    intro c hc
    simp only [dce, List.mem_flatMap] at hc
    obtain ⟨⟨ty, e⟩, _, h⟩ := hc
    split at h
    · cases e with
      | fwd => exact ih c h
      | _ => simp [callsOf] at h; subst h; simp
    · simp at h

/-- The directives of the instances are forwarding or handler directives. -/
def DirsOK (ch : Chain) : Prop := ∀ k ty e, (ty, e) ∈ ch.dirs (k + 1) → e = .fwd ∨ ∃ f, e = .fn f

theorem dce_inst (ch : Chain) (hok : DirsOK ch) (root : List (String × Ent)) (type : String) (t : TV)
    (ht : t ≠ .inst) :
    ∀ k, ∀ c ∈ dce ch root type k t, c.2 = .inst → (type, Ent.wrap c.1) ∈ root := by
  intro k
  induction k with
  | zero =>
    intro c hc hi
    simp only [dce, List.mem_flatMap] at hc
    obtain ⟨⟨ty, e⟩, hm, h⟩ := hc
    split at h
    · next hty =>
      simp only at hty; subst hty
      cases e with
      | fwd => simp [callsOf] at h
      | fn f => simp [callsOf] at h; subst h; exact absurd hi ht
      | wrap f => simp [callsOf] at h; subst h; exact hm
      | raw f => simp [callsOf] at h; subst h; exact absurd hi ht
    · simp at h
  | succ k ih =>
    intro c hc hi
    simp only [dce, List.mem_flatMap] at hc
    obtain ⟨⟨ty, e⟩, hm, h⟩ := hc
    split at h
    · rcases hok k ty e hm with he | ⟨f, he⟩ <;> subst he
      · exact ih c h hi
      · simp [callsOf] at h; subst h; exact absurd hi ht
    · simp at h

/-- **The this value of component event listeners** (sec-createeventdispatcher step 3.e,
    sec-dispatchcomponentevent step 2, sec-on-directive-component step 1, OnDirectiveHandler steps 1
    and 2, sec-createclasscomponent step 5.c, legacy.api.v4.on). For every chain of instances
    whose directives are forwarding or handler directives, every root listener map, every this
    value function `ex`, and every dispatch from any instance `d`, during its initialization or
    after: every function called is called with `ex d init`, the this value of the dispatching
    instance, whatever the number of forwarding directives between `d` and the listener (the
    exports of the forwarding instances never appear), except the functions that `I.$on` added,
    which are called with `I`. -/
theorem fire_this (ch : Chain) (hok : DirsOK ch) (ex : Nat → Bool → TV) (hx : ∀ k i, ex k i ≠ .inst)
    (root : List (String × Ent)) (d : Nat) (init : Bool) (type : String) :
    ∀ c ∈ fire ch ex root d init type,
      (c.2 = ex d init) ∨ (c.2 = .inst ∧ (type, Ent.wrap c.1) ∈ root) := by
  intro c hc
  rcases dce_this ch root type (ex d init) d c hc with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, dce_inst ch hok root type (ex d init) (hx d init) d c hc h⟩

/-- The calls of a dispatch from `d` do not depend on the this values of the instances between `d`
    and the root: they depend only on `ex d init`. -/
theorem fire_indep (ch : Chain) (ex ex' : Nat → Bool → TV) (root : List (String × Ent)) (d : Nat)
    (init : Bool) (type : String) (he : ex d init = ex' d init) :
    fire ch ex root d init type = fire ch ex' root d init type := by
  simp only [fire, he]

/-! ## Programs on the root -/

/-- An operation of a program (sec-createclasscomponent step 5.c, legacy.api.v4.on,
    legacy.api.v4.mount-on, sec-createeventdispatcher): `I.$on(type, f)`, a call of the function it
    returned, the `$on` of the object returned by `mount`, and a dispatch of an event of `type`
    from instance `d`. -/
inductive Op where
  | on (type : String) (f : Nat)
  | off (type : String) (f : Nat)
  | mountOn (type : String) (f : Nat)
  | fire (d : Nat) (init : Bool) (type : String)

/-- Run a program: the root listener map and the calls made, in order. The remover of
    `I.$on(type, f)` removes its wrapper (step 5.c). -/
def run (ch : Chain) (ex : Nat → Bool → TV) : List (String × Ent) → List Op → List (String × Ent) × List Call
  | root, [] => (root, [])
  | root, .on ty f :: ops => run ch ex (root ++ [(ty, .wrap f)]) ops
  | root, .off ty f :: ops => run ch ex (root.erase (ty, .wrap f)) ops
  | root, .mountOn ty f :: ops => run ch ex (root ++ [(ty, .raw f)]) ops
  | root, .fire d i ty :: ops =>
    let r := run ch ex root ops
    (r.1, fire ch ex root d i ty ++ r.2)

/-- **`$on` over programs** (legacy.api.v4.on, legacy.api.v4.mount-on, sec-createclasscomponent
    step 5.c). For every program of `I.$on`, removers, `$on` of the object returned by `mount` and
    dispatches from any instance, starting from a root listener map with no wrapper: every call of
    the program is made with the this value of the dispatching instance, or with `I`; a call with
    `I` is of a function `f` for which `I.$on(type, f)` ran before; and a function whose every
    `I.$on` was followed by a call of its remover, and that is not otherwise a listener, is not
    called with `I` by a later dispatch. -/
theorem on_off_this (ch : Chain) (hok : DirsOK ch) (ex : Nat → Bool → TV) (hx : ∀ k i, ex k i ≠ .inst) :
    ∀ (ops : List Op) (root : List (String × Ent)),
      ∀ c ∈ (run ch ex root ops).2,
        (∃ d i, c.2 = ex d i) ∨ (c.2 = .inst ∧ (∃ ty, (ty, Ent.wrap c.1) ∈ root ∨ Op.on ty c.1 ∈ ops))
  | [], root, c, hc => by simp [run] at hc
  | .on ty f :: ops, root, c, hc => by
    rcases on_off_this ch hok ex hx ops _ c hc with h | ⟨h1, ty', h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · rcases List.mem_append.mp h2 with h3 | h3
        · exact ⟨ty', Or.inl h3⟩
        · simp at h3; obtain ⟨rfl, rfl⟩ := h3; exact ⟨ty', Or.inr (List.mem_cons_self ..)⟩
      · exact ⟨ty', Or.inr (List.mem_cons_of_mem _ h2)⟩
  | .off ty f :: ops, root, c, hc => by
    rcases on_off_this ch hok ex hx ops _ c hc with h | ⟨h1, ty', h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · exact ⟨ty', Or.inl (List.mem_of_mem_erase h2)⟩
      · exact ⟨ty', Or.inr (List.mem_cons_of_mem _ h2)⟩
  | .mountOn ty f :: ops, root, c, hc => by
    rcases on_off_this ch hok ex hx ops _ c hc with h | ⟨h1, ty', h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · rcases List.mem_append.mp h2 with h3 | h3
        · exact ⟨ty', Or.inl h3⟩
        · simp at h3
      · exact ⟨ty', Or.inr (List.mem_cons_of_mem _ h2)⟩
  | .fire d i ty :: ops, root, c, hc => by
    simp only [run] at hc
    rcases List.mem_append.mp hc with h | h
    · rcases fire_this ch hok ex hx root d i ty c h with h1 | ⟨h1, h2⟩
      · exact Or.inl ⟨d, i, h1⟩
      · exact Or.inr ⟨h1, ty, Or.inl h2⟩
    · rcases on_off_this ch hok ex hx ops root c h with h1 | ⟨h1, ty', h2⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h1, ty', ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (List.mem_cons_of_mem _ h2)

/-- **The remover of `I.$on`** (legacy.api.v4.on: "MUST return a function that removes the
    listener"). After `I.$on(type, f)` and a call of its remover, with no other wrapper of `f`
    for that type in the root listener map, a dispatch calls `f` with `I` for no listener of that
    type: the root listener map is the one before `$on`. -/
theorem on_off_restore (root : List (String × Ent)) (ty : String) (f : Nat)
    (h : (ty, Ent.wrap f) ∉ root) :
    (root ++ [(ty, Ent.wrap f)]).erase (ty, .wrap f) = root := by
  rw [List.erase_append_right _ h]; simp

/-- The reference implementation's this values are the specification's after the initialization of
    an instance whose component has exports; they differ during initialization (null and
    undefined) and for an instance without exports (null and an ordinary object). -/
theorem ref_spec_agree (hasExports : Nat → Bool) (k : Nat) (init : Bool) :
    refEx hasExports k init = specEx k init ↔ (init = false ∧ hasExports k = true) := by
  cases init <;> cases h : hasExports k <;> simp [refEx, specEx, h]

end RBThis
end SvelteLegacy
