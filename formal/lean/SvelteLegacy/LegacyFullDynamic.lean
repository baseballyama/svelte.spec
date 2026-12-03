/-
  Annex D (SvelteLegacy, legacy-full): `svelte:component` and `svelte:self`
  (sec-legacy-dynamic-components): the block of a `svelte:component` element over the successive
  values of its component expression (sec-legacy-svelte-component-runtime), static component
  elements of legacy components (legacy.svelte-component.static-elements), and recursive
  rendering through `svelte:self` with its placement rule (sec-legacy-svelte-self).
  See spec/93-annex-d-formal/11-legacy.md (sec-annex-d-legacy-full).
-/

namespace SvelteLegacy.LegacyFull

/-! ## svelte:component -/

/-- What the block of a `svelte:component` element does to instances
    (sec-legacy-svelte-component-runtime): create instance `n` of component `c`, or destroy it. -/
inductive DynAct (V : Type) where
  | create (c : V) (n : Nat)
  | destroy (c : V) (n : Nat)
deriving Repr

/-- The state of the block of a `svelte:component` element (sec-legacy-svelte-component-runtime):
    the value of the component expression that it last used, the instance it shows (component
    and instance number), the number of instances created so far, and what it did, in order. -/
structure DynState (V : Type) where
  value : V
  alive : Option (V × Nat)
  count : Nat
  log : List (DynAct V)

section
/- `toBoolean` and `sameValue` are ToBoolean and SameValue of ECMA-262, given by the runtime
   oracle (`JsOracle.toBoolean`, `JsOracle.sameValue`, sec-annex-d-core-javascript). -/
variable {V : Type} (toBoolean : V → Bool) (sameValue : V → V → Bool)

/-- The first run of the block (sec-legacy-svelte-component-runtime step 1): an instance of the
    value if it is truthy (ToBoolean), nothing otherwise (legacy.svelte-component.falsy). -/
def dynInit (v : V) : DynState V :=
  if toBoolean v then { value := v, alive := some (v, 0), count := 1, log := [.create v 0] }
  else { value := v, alive := none, count := 0, log := [] }

/-- A later run of the block with the value `v` of the component expression
    (sec-legacy-svelte-component-runtime): nothing if `v` is the value it last used (SameValue);
    otherwise it creates an instance of `v` if `v` is truthy (step 1), and then destroys the
    previous instance, if any (step 2). -/
def dynStep (st : DynState V) (v : V) : DynState V :=
  if sameValue v st.value then st
  else
    let created : List (DynAct V) := if toBoolean v then [.create v st.count] else []
    let destroyed : List (DynAct V) := match st.alive with
      | some (c, n) => [.destroy c n]
      | none => []
    { value := v
      alive := if toBoolean v then some (v, st.count) else none
      count := if toBoolean v then st.count + 1 else st.count
      log := st.log ++ created ++ destroyed }

/-- The block over the successive values of the component expression. -/
def dynRun (v0 : V) (vs : List V) : DynState V := vs.foldl (dynStep toBoolean sameValue) (dynInit toBoolean v0)

/-- The instance numbers that a log creates, in order. -/
def createdIds : List (DynAct V) → List Nat
  | [] => []
  | .create _ n :: t => n :: createdIds t
  | .destroy _ _ :: t => createdIds t

/-- The instance numbers that a log destroys, in order. -/
def destroyedIds : List (DynAct V) → List Nat
  | [] => []
  | .create _ _ :: t => destroyedIds t
  | .destroy _ n :: t => n :: destroyedIds t

theorem createdIds_append (a b : List (DynAct V)) : createdIds (a ++ b) = createdIds a ++ createdIds b := by
  induction a with
  | nil => rfl
  | cons x t ih => cases x <;> simp [createdIds, ih]

theorem destroyedIds_append (a b : List (DynAct V)) :
    destroyedIds (a ++ b) = destroyedIds a ++ destroyedIds b := by
  induction a with
  | nil => rfl
  | cons x t ih => cases x <;> simp [destroyedIds, ih]

/-- **Same component** (legacy.svelte-component.switch). Assigning the value that the block last
    used (SameValue) does nothing: the instance is not re-created. -/
theorem dyn_same (st : DynState V) (v : V) (h : sameValue v st.value = true) :
    dynStep toBoolean sameValue st v = st := by
  simp [dynStep, h]

/-- **Switch** (legacy.svelte-component.switch). When the value changes to another truthy value
    while an instance is shown, the block creates an instance of the new value and then destroys
    the previous instance, in this order, and shows the new instance. -/
theorem dyn_switch (st : DynState V) (v c : V) (n : Nat) (hne : sameValue v st.value = false)
    (ht : toBoolean v = true) (ha : st.alive = some (c, n)) :
    (dynStep toBoolean sameValue st v).log = st.log ++ [.create v st.count, .destroy c n] ∧
      (dynStep toBoolean sameValue st v).alive = some (v, st.count) := by
  simp [dynStep, hne, ht, ha]

/-- **Falsy values** (legacy.svelte-component.falsy). When the value changes to a falsy value,
    the block destroys the instance it showed, if any, creates none, and shows nothing. -/
theorem dyn_falsy (st : DynState V) (v : V) (hne : sameValue v st.value = false)
    (hf : toBoolean v = false) :
    (dynStep toBoolean sameValue st v).alive = none ∧
      (dynStep toBoolean sameValue st v).log = st.log ++ (match st.alive with
        | some (c, n) => [DynAct.destroy c n]
        | none => []) := by
  simp [dynStep, hne, hf]

/-- The invariant of the block: the instances that it destroyed, followed by the one it shows,
    are exactly the instances it created, in order, numbered from 0; the instance it shows is
    of the value it last used, and it shows one exactly when that value is truthy. -/
def DynInv (st : DynState V) : Prop :=
  destroyedIds st.log ++ (st.alive.map Prod.snd).toList = createdIds st.log ∧
  createdIds st.log = List.range st.count ∧
  (∀ c n, st.alive = some (c, n) → c = st.value) ∧
  (st.alive.isSome = toBoolean st.value)

theorem dynInit_inv (v : V) : DynInv toBoolean (dynInit toBoolean v) := by
  unfold dynInit DynInv
  cases h : toBoolean v <;> simp [createdIds, destroyedIds, h]

theorem dynStep_inv (st : DynState V) (v : V) (h : DynInv toBoolean st) : DynInv toBoolean (dynStep toBoolean sameValue st v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold dynStep
  by_cases hs : sameValue v st.value = true
  · simp only [hs, ↓reduceIte]; exact ⟨h1, h2, h3, h4⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [createdIds_append, createdIds_append, destroyedIds_append, destroyedIds_append, ← h1]
      cases ht : toBoolean v <;> cases ha : st.alive with
      | none => simp [createdIds, destroyedIds]
      | some p => obtain ⟨c, n⟩ := p; simp [createdIds, destroyedIds]
    · rw [createdIds_append, createdIds_append, h2]
      cases ht : toBoolean v
      · cases st.alive <;> simp [createdIds]
      · cases ha : st.alive with
        | none => simp [createdIds, List.range_succ]
        | some p => obtain ⟨c, n⟩ := p; simp [createdIds, List.range_succ]
    · intro c n hc
      cases ht : toBoolean v <;> simp [ht] at hc
      exact hc.1.symm
    · cases ht : toBoolean v <;> simp

/-- **At most one instance** (legacy.svelte-component.render, legacy.svelte-component.switch,
    legacy.svelte-component.falsy). For every sequence of values of the component expression
    and every oracle: every instance that the block
    destroys was created by it and is destroyed once, instances are destroyed in the order they
    were created, the only instance created and not destroyed is the one shown, it is an
    instance of the value last used, and one is shown exactly when that value is truthy. -/
theorem dyn_invariant (v0 : V) (vs : List V) : DynInv toBoolean (dynRun toBoolean sameValue v0 vs) := by
  unfold dynRun
  have := dynInit_inv toBoolean v0
  generalize dynInit toBoolean v0 = st at this
  induction vs generalizing st with
  | nil => exact this
  | cons v vs ih => exact ih _ (dynStep_inv toBoolean sameValue st v this)

/-- The server output of a `svelte:component` element (sec-legacy-svelte-component-runtime): the
    value is read once and, if it is truthy, an instance of it is rendered
    (legacy.svelte-component.falsy). -/
def dynServer (v : V) : Option V := if toBoolean v then some v else none

/-- **Server and client agree** (legacy.svelte-component.render, legacy.svelte-component.falsy).
    The server renders an instance of exactly the component that the first run of the block
    creates. This compares two transcriptions of the same rule (ToBoolean of the value) and holds
    by case analysis on it; it is a consistency check, not a derived property. -/
theorem dyn_server_init (v : V) : dynServer toBoolean v = ((dynInit toBoolean v).alive.map Prod.fst) := by
  unfold dynServer dynInit; cases h : toBoolean v <;> simp

/-- A component element of a legacy component whose name is a variable
    (legacy.svelte-component.static-elements): the instance created with the value of the
    variable when the element is instantiated; later values are ignored. -/
def staticRun (v0 : V) (_vs : List V) : DynState V := dynInit toBoolean v0

/-- **Static component elements** (legacy.svelte-component.static-elements). Whatever is assigned
    to the variable later, the element keeps the instance created first. This holds by
    definition of `staticRun` (a transcription of the requirement, checked by the generated
    tests, not a derived property). -/
theorem static_ignores (v0 : V) (vs : List V) : staticRun toBoolean v0 vs = dynInit toBoolean v0 := rfl

end

/-! ## svelte:self -/

/-- A small template language for recursive legacy components with one numeric prop `n`
    (sec-legacy-svelte-self): text, `{n}`, elements, `{#if n > k}`, `{#each}` over `k` items,
    `{#key}` blocks, and `<svelte:self n={n - d} />`. -/
inductive SNode where
  | text (s : String)
  | showN
  | elem (tag : String) (children : List SNode)
  | ifGt (k : Int) (yes no : List SNode)
  | each (k : Nat) (body : List SNode)
  | key (body : List SNode)
  | self (d : Int)
deriving Repr, Inhabited

mutual
/-- Whether every `svelte:self` element of a node has an if block or an each block among its
    ancestors (`guarded`: one has been seen) (legacy.svelte-self.early.placement; snippet blocks
    and component elements are not in the language). A key block or an element does not guard. -/
def placementOkN (guarded : Bool) : SNode → Bool
  | .text _ => true
  | .showN => true
  | .elem _ cs => placementOkL guarded cs
  | .ifGt _ y n => placementOkL true y && placementOkL true n
  | .each _ b => placementOkL true b
  | .key b => placementOkL guarded b
  | .self _ => guarded
/-- The same for a list of nodes. -/
def placementOkL (guarded : Bool) : List SNode → Bool
  | [] => true
  | c :: cs => placementOkN guarded c && placementOkL guarded cs
end

/-- The repetition of a string. -/
def strRep (s : String) : Nat → String
  | 0 => ""
  | k + 1 => s ++ strRep s k

mutual
/-- The HTML that a node renders when the prop is `n`, with the template `tpl` of the component
    for `svelte:self` (legacy.svelte-self.render: `svelte:self` instantiates the component that
    contains it with the props of its attributes), or `none` when the recursion needs more than
    `fuel` nested instances. An each block over 0 items renders nothing and does not
    instantiate its body (sec-each-block), so a `svelte:self` in it is not rendered. -/
def renderN (tpl : List SNode) : Nat → Int → SNode → Option String
  | _, _, .text s => some s
  | _, n, .showN => some (toString n)
  | f, n, .elem t cs => (renderL tpl f n cs).map fun s => "<" ++ t ++ ">" ++ s ++ "</" ++ t ++ ">"
  | f, n, .ifGt k y no => if n > k then renderL tpl f n y else renderL tpl f n no
  | _, _, .each 0 _ => some ""
  | f, n, .each (k + 1) b => (renderL tpl f n b).map fun s => strRep s (k + 1)
  | f, n, .key b => renderL tpl f n b
  | 0, _, .self _ => none
  | f + 1, n, .self d => renderL tpl f (n - d) tpl
/-- The same for a list of nodes. -/
def renderL (tpl : List SNode) : Nat → Int → List SNode → Option String
  | _, _, [] => some ""
  | f, n, c :: cs => match renderN tpl f n c, renderL tpl f n cs with
    | some a, some b => some (a ++ b)
    | _, _ => none
end

/-- The HTML of the component with template `tpl` and prop `n`. -/
def renderSelf (tpl : List SNode) (fuel : Nat) (n : Int) : Option String := renderL tpl fuel n tpl

/-- **svelte:self renders the component** (legacy.svelte-self.render). -/
theorem self_unfold (tpl : List SNode) (f : Nat) (n d : Int) :
    renderN tpl (f + 1) n (.self d) = renderSelf tpl f (n - d) := by
  rw [renderN]; rfl

/-- **An empty each block renders nothing** (sec-each-block): whatever its body contains,
    including `svelte:self` elements and whatever the bound on nested instances. -/
theorem each_empty (tpl : List SNode) (f : Nat) (n : Int) (b : List SNode) :
    renderN tpl f n (.each 0 b) = some "" := by
  rw [renderN]

mutual
/-- Whether a node contains a `svelte:self` element that no if block or each block encloses. -/
def unguardedN : SNode → Bool
  | .text _ => false
  | .showN => false
  | .elem _ cs => unguardedL cs
  | .ifGt _ _ _ => false
  | .each _ _ => false
  | .key b => unguardedL b
  | .self _ => true
/-- The same for a list of nodes. -/
def unguardedL : List SNode → Bool
  | [] => false
  | c :: cs => unguardedN c || unguardedL cs
end

mutual
theorem placementOk_trueN : ∀ c : SNode, placementOkN true c = true
  | .text _ => rfl
  | .showN => rfl
  | .elem _ cs => by simp only [placementOkN]; exact placementOk_trueL cs
  | .ifGt _ y n => by simp only [placementOkN, placementOk_trueL y, placementOk_trueL n, Bool.and_self]
  | .each _ b => by simp only [placementOkN]; exact placementOk_trueL b
  | .key b => by simp only [placementOkN]; exact placementOk_trueL b
  | .self _ => rfl
theorem placementOk_trueL : ∀ cs : List SNode, placementOkL true cs = true
  | [] => rfl
  | c :: cs => by simp only [placementOkL, placementOk_trueN c, placementOk_trueL cs, Bool.and_self]
end

mutual
theorem placement_unguardedN : ∀ c : SNode, placementOkN false c = !unguardedN c
  | .text _ => rfl
  | .showN => rfl
  | .elem _ cs => by simp only [placementOkN, unguardedN]; exact placement_unguardedL cs
  | .ifGt _ y n => by simp only [placementOkN, unguardedN, placementOk_trueL, Bool.and_self, Bool.not_false]
  | .each _ b => by simp only [placementOkN, unguardedN, placementOk_trueL, Bool.not_false]
  | .key b => by simp only [placementOkN, unguardedN]; exact placement_unguardedL b
  | .self _ => rfl
theorem placement_unguardedL : ∀ cs : List SNode, placementOkL false cs = !unguardedL cs
  | [] => rfl
  | c :: cs => by
    simp only [placementOkL, unguardedL, placement_unguardedN c, placement_unguardedL cs,
      Bool.not_or]
end

/-- The placement rule of `svelte:self` (legacy.svelte-self.early.placement) for a template. -/
def placementOk (tpl : List SNode) : Bool := placementOkL false tpl

mutual
theorem unguarded_noneN (tpl : List SNode) (f : Nat) (H : ∀ g m, f = g + 1 → renderL tpl g m tpl = none) :
    ∀ (n : Int) (c : SNode), unguardedN c = true → renderN tpl f n c = none
  | _, .text _, h => by simp [unguardedN] at h
  | _, .showN, h => by simp [unguardedN] at h
  | n, .elem _ cs, h => by
    simp only [unguardedN] at h
    rw [renderN, unguarded_noneL tpl f H n cs h]; rfl
  | _, .ifGt _ _ _, h => by simp [unguardedN] at h
  | _, .each _ _, h => by simp [unguardedN] at h
  | n, .key b, h => by
    simp only [unguardedN] at h
    rw [renderN, unguarded_noneL tpl f H n b h]
  | n, .self d, _ => by
    cases f with
    | zero => rw [renderN]
    | succ g => rw [renderN]; exact H g (n - d) rfl
theorem unguarded_noneL (tpl : List SNode) (f : Nat) (H : ∀ g m, f = g + 1 → renderL tpl g m tpl = none) :
    ∀ (n : Int) (cs : List SNode), unguardedL cs = true → renderL tpl f n cs = none
  | _, [], h => by simp [unguardedL] at h
  | n, c :: cs, h => by
    simp only [unguardedL, Bool.or_eq_true] at h
    rw [renderL]
    rcases h with h | h
    · rw [unguarded_noneN tpl f H n c h]
    · rw [unguarded_noneL tpl f H n cs h]; cases renderN tpl f n c <;> rfl
end

/-- **Unguarded svelte:self never terminates** (legacy.svelte-self.early.placement). If a
    `svelte:self` element has no if block or each block among its ancestors (the placement that
    the early error rejects, `placementOk` false), then rendering the component does not
    terminate: for every prop value and every bound on the number of nested instances, the
    recursion exceeds the bound. -/
theorem unguarded_diverges (tpl : List SNode) (h : placementOk tpl = false) :
    ∀ (fuel : Nat) (n : Int), renderSelf tpl fuel n = none := by
  have hu : unguardedL tpl = true := by
    unfold placementOk at h; rw [placement_unguardedL] at h; simpa using h
  intro fuel
  induction fuel with
  | zero => intro n; exact unguarded_noneL tpl 0 (fun g m h => absurd h (by omega)) n tpl hu
  | succ g ih =>
    intro n
    exact unguarded_noneL tpl (g + 1) (fun g' m h => by
      cases h; exact ih m) n tpl hu

mutual
/-- Whether every `svelte:self` element of a node decreases the prop by at least 1 and is
    rendered only when `n ≥ 1` (`pos`: an enclosing `{#if n > k}` with `k ≥ 0` has been entered
    through its first branch). -/
def wellGuardedN (pos : Bool) : SNode → Bool
  | .text _ => true
  | .showN => true
  | .elem _ cs => wellGuardedL pos cs
  | .ifGt k y no => wellGuardedL (pos || decide (0 ≤ k)) y && wellGuardedL pos no
  | .each _ b => wellGuardedL pos b
  | .key b => wellGuardedL pos b
  | .self d => pos && decide (1 ≤ d)
/-- The same for a list of nodes. -/
def wellGuardedL (pos : Bool) : List SNode → Bool
  | [] => true
  | c :: cs => wellGuardedN pos c && wellGuardedL pos cs
end

mutual
theorem guarded_someN (tpl : List SNode) (f : Nat)
    (H : ∀ g m, f = g + 1 → m.toNat ≤ g → (renderL tpl g m tpl).isSome) :
    ∀ (pos : Bool) (n : Int) (c : SNode), (pos = true → 1 ≤ n) → wellGuardedN pos c = true →
      n.toNat ≤ f → (renderN tpl f n c).isSome
  | _, _, .text _, _, _, _ => by rw [renderN]; rfl
  | _, _, .showN, _, _, _ => by rw [renderN]; rfl
  | pos, n, .elem _ cs, hp, hw, hf => by
    simp only [wellGuardedN] at hw
    rw [renderN]
    have := guarded_someL tpl f H pos n cs hp hw hf
    cases h : renderL tpl f n cs <;> simp_all
  | pos, n, .ifGt k y no, hp, hw, hf => by
    simp only [wellGuardedN, Bool.and_eq_true] at hw
    rw [renderN]
    split
    · rename_i hk
      apply guarded_someL tpl f H _ n y _ hw.1 hf
      intro h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact hp h
      · omega
    · exact guarded_someL tpl f H pos n no hp hw.2 hf
  | pos, n, .each k b, hp, hw, hf => by
    simp only [wellGuardedN] at hw
    cases k with
    | zero => rw [renderN]; rfl
    | succ k =>
      rw [renderN]
      have := guarded_someL tpl f H pos n b hp hw hf
      cases h : renderL tpl f n b <;> simp_all
  | pos, n, .key b, hp, hw, hf => by
    simp only [wellGuardedN] at hw
    rw [renderN]
    exact guarded_someL tpl f H pos n b hp hw hf
  | pos, n, .self d, hp, hw, hf => by
    simp only [wellGuardedN, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hn := hp hw.1
    cases f with
    | zero => omega
    | succ g =>
      rw [renderN]
      exact H g (n - d) rfl (by omega)
theorem guarded_someL (tpl : List SNode) (f : Nat)
    (H : ∀ g m, f = g + 1 → m.toNat ≤ g → (renderL tpl g m tpl).isSome) :
    ∀ (pos : Bool) (n : Int) (cs : List SNode), (pos = true → 1 ≤ n) → wellGuardedL pos cs = true →
      n.toNat ≤ f → (renderL tpl f n cs).isSome
  | _, _, [], _, _, _ => by rw [renderL]; rfl
  | pos, n, c :: cs, hp, hw, hf => by
    simp only [wellGuardedL, Bool.and_eq_true] at hw
    rw [renderL]
    have h1 := guarded_someN tpl f H pos n c hp hw.1 hf
    have h2 := guarded_someL tpl f H pos n cs hp hw.2 hf
    cases e1 : renderN tpl f n c <;> cases e2 : renderL tpl f n cs <;> simp_all
end

/-- **Guarded recursion terminates** (legacy.svelte-self.render). If every `svelte:self` element
    passes `n - d` with `d ≥ 1` and is rendered only inside the first branch of an
    `{#if n > k}` block with `k ≥ 0`, then the component renders for the prop `n` with at most
    `n` nested instances. -/
theorem guarded_terminates (tpl : List SNode) (h : wellGuardedL false tpl = true) :
    ∀ (fuel : Nat) (n : Int), n.toNat ≤ fuel → (renderSelf tpl fuel n).isSome := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    exact guarded_someL tpl 0 (fun g m h => absurd h (by omega)) false n tpl (by simp) h hn
  | succ g ih =>
    intro n hn
    exact guarded_someL tpl (g + 1) (fun g' m h hm => by cases h; exact ih m hm) false n tpl
      (by simp) h hn

end SvelteLegacy.LegacyFull
