/-
  Annex D.6 (SvelteRender), bindings and events: actions (`use:`), attachments (`{@attach}`) and
  their order (chapter 14).

  * `attachRun`: ApplyAttachment (sec-applyattachment) as a machine over the successive values of
    the attachment expression, re-runs of the attachment's own effect, and the destruction of the
    host element; `attach_same`, `attach_change`, `attach_to_falsy`, `attach_balanced`.
  * `actionRun`: ApplyAction (sec-applyaction) over the successive values of the parameter
    expression and the destruction of the host element; `action_called_once`,
    `action_first_update`, `action_update_iff`, `action_destroy_last`.
  * `ETree`: effect trees whose `user` effects may have children; `ETree.pre` is tree order (an
    effect runs before the effects it creates, sec-effect-ordering) and `ETree.post` the order of
    the teardowns of DestroyEffect (children first, sec-destroyeffect); `teardown_example` shows
    that the two differ in general, and `pre_eq_post_of_flat` that they agree when no `user`
    effect has children.
  * `DTree`: elements with their `use:` directives and attach tags, `svelte:element`, and
    components with their `$effect`s; `DTree.effects` is the effect tree that
    sec-element-directive-application-order describes (a definition, not derived from
    InstantiateRegularElement); `applyOrder` is the order of its `user` effects and `destroyOrder`
    the order of their teardowns; `order_example` is the example of
    sec-element-directive-application-order, `destroy_order_eq` that teardowns run in the order of
    application (the `user` effects of directives create no effects here), `children_first` that
    the directives of the content run before those of the element (use.order.tree), and
    `svelte_element_first` the exception of use.order.svelte-element.

  JavaScript is not formalized: attachments, actions and parameters are values of an arbitrary type
  `V` whose IsStrictlyEqual, ToBoolean and SafeEquals are parameters. See
  spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events.
-/
import SvelteRender.BindEventsBindings

namespace SvelteRender.BindEvents

variable {V : Type}

/-! ## Attachments -/

/-- An observable call of the lifecycle of a directive (sec-applyattachment, sec-applyaction): the
    attachment or action called with the host element, an `update` call with a value, a cleanup
    function or `destroy` called. -/
inductive Life (V : Type) where
  | call (f : V)
  | update (v : V)
  | cleanup (f : V)
  deriving DecidableEq

/-- An event of ApplyAttachment (sec-applyattachment): the block effect re-evaluates the attachment
    expression to a value (`value`), the attachment's user effect re-runs because a signal that the
    attachment read changed (`rerun`, attach.tracking), or the host element is destroyed
    (`destroy`). -/
inductive AEv (V : Type) where
  | value (f : V)
  | rerun
  | destroy

/-- The state of ApplyAttachment: `current` and the attachment applied by the child effect, if
    any (sec-applyattachment steps 1-3). -/
structure ASt (V : Type) where
  current : Option V
  active : Option V

/-- The operations of ApplyAttachment on values: IsStrictlyEqual, ToBoolean, and whether an
    attachment returns a function (its cleanup, attach.cleanup, attach.return.ignored). -/
structure AOracle (V : Type) where
  strictEq : V → V → Bool
  truthy : V → Bool
  returnsFn : V → Bool

/-- The cleanup of the active attachment, if it returned a function (the teardown of the child
    effect of ApplyAttachment, sec-applyattachment, attach.cleanup, attach.return.ignored). -/
def cleanupOf (A : AOracle V) : Option V → List (Life V)
  | some f => if A.returnsFn f then [.cleanup f] else []
  | none => []

/-- One event of ApplyAttachment: step 3 of sec-applyattachment for a value (nothing when it is
    strictly equal to `current`; otherwise the child effect is destroyed, running the cleanup, and
    a truthy value is called with the element in a new child effect), the re-run of the user effect
    (its teardown, then the attachment again), and the destruction of the element (the teardown). -/
def attachStep (A : AOracle V) (st : ASt V) : AEv V → ASt V × List (Life V)
  | .value f =>
    if st.current.any (A.strictEq f) then (st, []) else
    (⟨some f, if A.truthy f then some f else none⟩,
      cleanupOf A st.active ++ (if A.truthy f then [.call f] else []))
  | .rerun => match st.active with
    | some f => (st, cleanupOf A (some f) ++ [.call f])
    | none => (st, [])
  | .destroy => (⟨st.current, none⟩, cleanupOf A st.active)

/-- A run of ApplyAttachment (sec-applyattachment) from its creation: the observable calls of each
    event. -/
def attachRun (A : AOracle V) : ASt V → List (AEv V) → List (Life V)
  | _, [] => []
  | st, e :: es => (attachStep A st e).2 ++ attachRun A (attachStep A st e).1 es

/-- **The same function is not applied again** (attach.same): a value strictly equal to the
    current one neither cleans up nor calls the attachment. -/
theorem attach_same (A : AOracle V) (st : ASt V) (f g : V) (hc : st.current = some g)
    (he : A.strictEq f g = true) : attachStep A st (.value f) = (st, []) := by
  simp [attachStep, hc, he]

/-- **A new function replaces the old one** (attach.change, attach.cleanup): for a value that is
    not strictly equal to the current one, the cleanup of the active attachment runs first, then a
    truthy value is called with the element. -/
theorem attach_change (A : AOracle V) (st : ASt V) (f : V)
    (hne : st.current.any (A.strictEq f) = false) (ht : A.truthy f = true) :
    (attachStep A st (.value f)).2 = cleanupOf A st.active ++ [.call f] ∧
      (attachStep A st (.value f)).1.active = some f := by
  simp [attachStep, hne, ht]

/-- **A falsy value removes the attachment** (attach.to-falsy, attach.falsy): the cleanup of the
    active attachment runs and nothing is called. -/
theorem attach_to_falsy (A : AOracle V) (st : ASt V) (f : V)
    (hne : st.current.any (A.strictEq f) = false) (ht : A.truthy f = false) :
    (attachStep A st (.value f)).2 = cleanupOf A st.active ∧
      (attachStep A st (.value f)).1.active = none := by
  simp [attachStep, hne, ht]

/-- The number of calls of the attachment in a list of lifecycle calls (sec-applyattachment). -/
def calls (l : List (Life V)) : Nat := (l.filter (fun x => match x with | .call _ => true | _ => false)).length
/-- The number of cleanups in a list of lifecycle calls (sec-applyattachment, attach.cleanup). -/
def cleanups (l : List (Life V)) : Nat :=
  (l.filter (fun x => match x with | .cleanup _ => true | _ => false)).length

theorem calls_append (a b : List (Life V)) : calls (a ++ b) = calls a + calls b := by
  simp [calls, List.filter_append]

theorem cleanups_append (a b : List (Life V)) : cleanups (a ++ b) = cleanups a + cleanups b := by
  simp [cleanups, List.filter_append]

/-- **Every call is cleaned up** (attach.cleanup, attach.change, attach.tracking): when every
    attachment returns a cleanup function, a run that ends with the destruction of the element has
    as many cleanups as calls (counting the attachment that was active at the start). That the
    calls and cleanups alternate is `attach_alternates`. -/
theorem attach_balanced (A : AOracle V) (hr : ∀ f, A.returnsFn f = true) :
    ∀ (es : List (AEv V)) (st : ASt V),
      calls (attachRun A st (es ++ [.destroy])) + (if st.active.isSome then 1 else 0) =
        cleanups (attachRun A st (es ++ [.destroy])) := by
  have hcl : ∀ o : Option V, cleanups (cleanupOf A o) = (if o.isSome then 1 else 0) ∧
      calls (cleanupOf A o) = 0 := by
    intro o; cases o <;> simp [cleanupOf, hr, cleanups, calls]
  intro es
  induction es with
  | nil =>
    intro st
    obtain ⟨h1, h2⟩ := hcl st.active
    simp only [List.nil_append, attachRun, attachStep, List.append_nil, h1, h2, Nat.zero_add]
  | cons e es ih =>
    intro st
    have hrun : attachRun A st ((e :: es) ++ [.destroy]) =
        (attachStep A st e).2 ++ attachRun A (attachStep A st e).1 (es ++ [.destroy]) := rfl
    rw [hrun, calls_append, cleanups_append]
    have := ih (attachStep A st e).1
    cases e with
    | value f =>
      simp only [attachStep] at this ⊢
      split
      · rename_i hc
        simp only [hc, ite_true] at this
        simp only [calls, cleanups, List.filter_nil, List.length_nil, Nat.zero_add]
        exact this
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ite_false] at this
        simp only [calls_append, cleanups_append]
        obtain ⟨h1, h2⟩ := hcl st.active
        rw [h1, h2]
        cases ht : A.truthy f
        · simp only [ht, Bool.false_eq_true, ite_false, Option.isSome_none] at this ⊢
          simp only [calls, cleanups, List.filter_nil, List.length_nil] at this ⊢
          omega
        · simp only [ht, ite_true, Option.isSome_some] at this ⊢
          simp only [calls, cleanups, List.filter_cons, List.filter_nil, ite_true,
            List.length_cons, List.length_nil, Bool.false_eq_true, ite_false] at this ⊢
          omega
    | rerun =>
      simp only [attachStep] at this ⊢
      cases hf : st.active with
      | some f =>
        simp only [hf] at this ⊢
        simp only [calls_append, cleanups_append, cleanupOf, hr, ite_true]
        simp only [calls, cleanups, List.filter_cons, List.filter_nil, ite_true,
          List.length_cons, List.length_nil, Bool.false_eq_true, ite_false, Option.isSome_some] at this ⊢
        omega
      | none =>
        simp only [hf] at this ⊢
        simp only [calls, cleanups, List.filter_nil, List.length_nil, Nat.zero_add] at this ⊢
        exact this
    | destroy =>
      simp only [attachStep] at this ⊢
      obtain ⟨h1, h2⟩ := hcl st.active
      rw [h1, h2]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero] at this
      omega

/-- The number of open calls (0 or 1) after a list of lifecycle calls that starts with `k` open
    calls, when every call comes after the cleanup of the previous one and every cleanup after a
    call (sec-applyattachment, attach.change, attach.cleanup); `none` when they do not alternate.
    `update` entries are skipped. -/
def alt : Nat → List (Life V) → Option Nat
  | k, [] => some k
  | k, .call _ :: l => if k = 0 then alt 1 l else none
  | k, .cleanup _ :: l => if k = 1 then alt 0 l else none
  | k, .update _ :: l => alt k l

theorem alt_append : ∀ (k : Nat) (a b : List (Life V)), alt k (a ++ b) = (alt k a).bind (fun k' => alt k' b)
  | k, [], b => by simp [alt]
  | k, .call _ :: a, b => by
    simp only [List.cons_append, alt]; split
    · exact alt_append 1 a b
    · rfl
  | k, .cleanup _ :: a, b => by
    simp only [List.cons_append, alt]; split
    · exact alt_append 0 a b
    · rfl
  | k, .update _ :: a, b => by simp only [List.cons_append, alt]; exact alt_append k a b

/-- Whether an attachment is active (the child effect of ApplyAttachment, sec-applyattachment),
    as a number of open calls. -/
def openOf (st : ASt V) : Nat := if st.active.isSome then 1 else 0

theorem alt_step (A : AOracle V) (hr : ∀ f, A.returnsFn f = true) (st : ASt V) (e : AEv V) :
    alt (openOf st) (attachStep A st e).2 = some (openOf (attachStep A st e).1) := by
  have hcl : ∀ (o : Option V) (rest : List (Life V)),
      alt (if o.isSome then 1 else 0) (cleanupOf A o ++ rest) = alt 0 rest := by
    intro o rest; cases o <;> simp [cleanupOf, hr, alt]
  cases e with
  | value f =>
    simp only [attachStep]
    split
    · simp [alt]
    · simp only [openOf]
      rw [hcl]
      cases A.truthy f <;> simp [alt]
  | rerun =>
    simp only [attachStep]
    cases h : st.active with
    | some f => simp [openOf, h, cleanupOf, hr, alt]
    | none => simp [openOf, h, alt]
  | destroy =>
    simp only [attachStep, openOf]
    have := hcl st.active []
    simp only [List.append_nil] at this
    rw [this]; simp [alt]

/-- **Calls and cleanups alternate** (attach.change, attach.cleanup, attach.tracking,
    attach.to-falsy): when every attachment returns a cleanup function, the lifecycle calls of a run
    alternate between a call and its cleanup (a new function, a re-run or the destruction of the
    element first cleans up the active one), and after the destruction of the element nothing is
    left to clean up. -/
theorem attach_alternates (A : AOracle V) (hr : ∀ f, A.returnsFn f = true) :
    ∀ (es : List (AEv V)) (st : ASt V),
      alt (openOf st) (attachRun A st (es ++ [.destroy])) = some 0 := by
  intro es
  induction es with
  | nil =>
    intro st
    simp only [List.nil_append, attachRun, List.append_nil]
    rw [alt_step A hr st .destroy]
    simp [attachStep, openOf]
  | cons e es ih =>
    intro st
    simp only [List.cons_append, attachRun]
    rw [alt_append, alt_step A hr st e]
    exact ih _

/-! ## Actions -/

/-- The operations of ApplyAction on values: ToBoolean of the returned object's `update` and
    `destroy` properties, and SafeEquals (sec-safeequals). -/
structure UOracle (V : Type) where
  hasUpdate : Bool
  hasDestroy : Bool
  safeEq : V → V → Bool

/-- The `update` calls and the final `destroy` of an action after it was called with `p0`, for
    the successive re-evaluations `ps` of its parameter expression (sec-applyaction step 1.c): a
    re-evaluation calls `update` when the action returned a truthy `update` and either no `update`
    call happened yet or the value is not SafeEquals to the value of the previous `update` call
    (use.update, use.update.comparison). -/
def actionUpdates (U : UOracle V) : Option V → List V → List (Life V)
  | _, [] => []
  | prev, p :: ps =>
    if U.hasUpdate && (prev.all (fun q => !U.safeEq q p)) then .update p :: actionUpdates U (some p) ps
    else actionUpdates U prev ps

/-- A run of ApplyAction (sec-applyaction): the call with the parameter `p0`, the `update` calls, and `destroy` when
    the element is destroyed (use.call, use.update, use.destroy). -/
def actionRun (U : UOracle V) (p0 : V) (ps : List V) : List (Life V) :=
  .call p0 :: (actionUpdates U none ps ++ (if U.hasDestroy then [.cleanup p0] else []))

theorem actionUpdates_no_call (U : UOracle V) : ∀ (prev : Option V) (ps : List V),
    ∀ x ∈ actionUpdates U prev ps, ∃ v, x = .update v
  | _, [] => by simp [actionUpdates]
  | prev, p :: ps => by
    simp only [actionUpdates]
    split
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact ⟨p, h⟩
      · exact actionUpdates_no_call U _ ps x h
    · exact actionUpdates_no_call U prev ps

/-- **The action is called once** (use.call, use.untracked, use.not-reapplied): whatever the
    re-evaluations of the parameter expression, a run calls the action exactly once, first. -/
theorem action_called_once (U : UOracle V) (p0 : V) (ps : List V) :
    (actionRun U p0 ps).head? = some (.call p0) ∧
      ∀ x ∈ (actionRun U p0 ps).tail, ∀ f, x ≠ .call f := by
  refine ⟨rfl, fun x hx f => ?_⟩
  simp only [actionRun, List.tail_cons, List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨v, rfl⟩ := actionUpdates_no_call U none ps x hx
    simp
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rw [hx]; simp
    · simp at hx

/-- **The first re-evaluation calls update** (use.update.comparison): before the first `update`
    call, a re-evaluation calls `update`, even when the value equals the value the action was
    called with; and `update` is never called on mount (it is not among the calls before the first
    re-evaluation). -/
theorem action_first_update (U : UOracle V) (hu : U.hasUpdate = true) (p : V) (ps : List V) :
    actionUpdates U none (p :: ps) = .update p :: actionUpdates U (some p) ps := by
  simp [actionUpdates, hu]

/-- **update is called when the value changes** (use.update.comparison, use.update.absent): after
    an `update` call with `q`, a re-evaluation to `p` calls `update` exactly when the action
    returned a truthy `update` and `p` is not SafeEquals to `q`. -/
theorem action_update_iff (U : UOracle V) (q p : V) (ps : List V) :
    actionUpdates U (some q) (p :: ps) =
      if U.hasUpdate = true ∧ U.safeEq q p = false then .update p :: actionUpdates U (some p) ps
      else actionUpdates U (some q) ps := by
  simp only [actionUpdates, Option.all_some]
  by_cases h : U.hasUpdate = true ∧ U.safeEq q p = false
  · simp only [h, and_self, ite_true]; simp
  · simp only [h, ite_false]
    have : (U.hasUpdate && !U.safeEq q p) = false := by
      cases hU : U.hasUpdate <;> cases hs : U.safeEq q p <;> simp_all
    simp [this]

/-- **destroy comes last, once** (use.destroy): `destroy` is called at most once, after the call
    and every `update` call. -/
theorem action_destroy_last (U : UOracle V) (p0 : V) (ps : List V) :
    ∀ x ∈ (actionRun U p0 ps).dropLast, x ≠ .cleanup p0 := by
  intro x hx
  simp only [actionRun] at hx
  have hsub : ∀ y ∈ (Life.call p0 :: actionUpdates U none ps), y ≠ .cleanup p0 := by
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · rw [h]; simp
    · obtain ⟨v, rfl⟩ := actionUpdates_no_call U none ps y h; simp
  split at hx
  · rw [← List.cons_append, List.dropLast_concat] at hx
    exact hsub x hx
  · rw [List.append_nil] at hx
    exact hsub x (List.dropLast_subset _ hx)

/-! ## Order of actions and attachments -/

/-- The template that sec-element-directive-ordering is about: an element with its `use:`
    directives and attach tags in source order (`dirs`), whether it is a `svelte:element`, and its
    content; a component with its content and the top-level `$effect`s of its script; or an
    `$effect.pre` of the root component. -/
inductive DTree where
  | el (dirs : List String) (dynamic : Bool) (children : List DTree)
  | comp (children : List DTree) (effects : List String)

/-- An effect tree (sec-effect-ordering, sec-createeffect): a block or render effect, whose function
    is not observed here (`node`), or a `user` effect (the effect of an action, an attachment or an
    `$effect`) with the observable function `name`; each with its children in the order of
    creation ([[Children]]). -/
inductive ETree where
  | node (children : List ETree)
  | user (name : String) (children : List ETree)

/-- A `user` effect that creates no effect (sec-createeffect, sec-effect-ordering). -/
def ETree.leaf (name : String) : ETree := .user name []

mutual
/-- The effects of a template node, as a subtree of the effect tree, as
    sec-element-directive-application-order describes it: the `user` effects that ApplyAction and
    ApplyAttachment create for an element are created after its content (the effects of its
    content come first in tree order), except for `svelte:element`, which applies them before it
    creates its content (use.order.svelte-element); a component's top-level `$effect`s follow the
    effects of its template (they are deferred until the component has been initialized,
    sec-instantiatecomponent). The actions, attachments and `$effect`s of the templates create no
    effects of their own. -/
def DTree.effects : DTree → ETree
  | .el dirs false cs => .node (DTree.effectsL cs ++ dirs.map .leaf)
  | .el dirs true cs => .node (dirs.map .leaf ++ DTree.effectsL cs)
  | .comp cs effs => .node (DTree.effectsL cs ++ effs.map .leaf)
/-- `effects` for a fragment (sec-element-directive-application-order). -/
def DTree.effectsL : List DTree → List ETree
  | [] => []
  | t :: ts => t.effects :: DTree.effectsL ts
end

mutual
/-- The `user` effects of an effect tree in tree order, which is the order in which a flush runs
    them: an effect before the effects it creates, and siblings in the order of creation
    (sec-effect-ordering, sec-traverseeffecttree, reactivity.effect.user-after-mount). -/
def ETree.pre : ETree → List String
  | .node cs => ETree.preL cs
  | .user n cs => n :: ETree.preL cs
/-- `pre` for a forest (sec-effect-ordering). -/
def ETree.preL : List ETree → List String
  | [] => []
  | t :: ts => t.pre ++ ETree.preL ts
end

mutual
/-- The teardowns of an effect tree when it is destroyed: DestroyEffect destroys the children of
    an effect, in order, before running its own teardown (sec-destroyeffect steps 2 and 5,
    sec-destroyeffectchildren, reactivity.effect.teardown-on-destroy); the teardowns of the
    effects of actions and attachments call `destroy` and the cleanups (sec-applyaction step 1.d,
    sec-applyattachment). -/
def ETree.post : ETree → List String
  | .node cs => ETree.postL cs
  | .user n cs => ETree.postL cs ++ [n]
/-- `post` for a forest (sec-destroyeffectchildren). -/
def ETree.postL : List ETree → List String
  | [] => []
  | t :: ts => t.post ++ ETree.postL ts
end

mutual
/-- Whether no `user` effect of the tree has children (sec-effect-ordering). -/
def ETree.flat : ETree → Bool
  | .node cs => ETree.flatL cs
  | .user _ cs => cs.isEmpty
/-- `flat` for a forest (sec-effect-ordering). -/
def ETree.flatL : List ETree → Bool
  | [] => true
  | t :: ts => t.flat && ETree.flatL ts
end

/-- The order in which the actions and attachments of a template run on mount, with the
    `$effect`s of its components (sec-element-directive-application-order). -/
def applyOrder (t : DTree) : List String := t.effects.pre

/-- The order in which their teardowns run when the template is destroyed
    (sec-element-directive-destruction-order, sec-destroyeffect). -/
def destroyOrder (t : DTree) : List String := t.effects.post

/-- **Teardowns are not tree order in general** (sec-destroyeffect): a `user` effect that created
    an effect runs before it but is torn down after it. -/
theorem teardown_example :
    (ETree.user "a" [.leaf "b"]).pre = ["a", "b"] ∧ (ETree.user "a" [.leaf "b"]).post = ["b", "a"] :=
  ⟨rfl, rfl⟩

mutual
/-- When no `user` effect has children, the teardowns run in tree order. -/
theorem pre_eq_post_of_flat : ∀ t : ETree, t.flat = true → t.pre = t.post
  | .node cs, h => by
    simp only [ETree.pre, ETree.post, ETree.flat] at h ⊢; exact preL_eq_postL_of_flat cs h
  | .user n cs, h => by
    simp only [ETree.flat, List.isEmpty_iff] at h; subst h; rfl
/-- `pre_eq_post_of_flat` for a forest. -/
theorem preL_eq_postL_of_flat : ∀ ts : List ETree, ETree.flatL ts = true →
    ETree.preL ts = ETree.postL ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [ETree.flatL, Bool.and_eq_true] at h
    simp only [ETree.preL, ETree.postL, pre_eq_post_of_flat t h.1, preL_eq_postL_of_flat ts h.2]
end

theorem flatL_append (a b : List ETree) :
    ETree.flatL (a ++ b) = (ETree.flatL a && ETree.flatL b) := by
  induction a with
  | nil => simp [ETree.flatL]
  | cons t ts ih => simp [ETree.flatL, ih, Bool.and_assoc]

theorem flatL_leaves (l : List String) : ETree.flatL (l.map ETree.leaf) = true := by
  induction l with
  | nil => rfl
  | cons n l ih => simp [ETree.flatL, ETree.flat, ETree.leaf, ih]

mutual
/-- The effect tree of a template has no `user` effect with children. -/
theorem effects_flat : ∀ t : DTree, t.effects.flat = true
  | .el dirs false cs => by
    simp only [DTree.effects, ETree.flat, flatL_append, effectsL_flat cs, flatL_leaves, Bool.and_self]
  | .el dirs true cs => by
    simp only [DTree.effects, ETree.flat, flatL_append, effectsL_flat cs, flatL_leaves, Bool.and_self]
  | .comp cs effs => by
    simp only [DTree.effects, ETree.flat, flatL_append, effectsL_flat cs, flatL_leaves, Bool.and_self]
/-- `effects_flat` for a fragment. -/
theorem effectsL_flat : ∀ ts : List DTree, ETree.flatL (DTree.effectsL ts) = true
  | [] => rfl
  | t :: ts => by simp only [DTree.effectsL, ETree.flatL, effects_flat t, effectsL_flat ts, Bool.and_self]
end

/-- **Teardowns run in the order of application** (use.order.destroy): the `destroy` functions of
    actions and the cleanups of attachments run in the same relative order as the actions and
    attachments were applied. DestroyEffect tears children down before their parent, which is not
    tree order in general (`teardown_example`), but the `user` effects of a template create no
    effects (`effects_flat`). (The element is removed from the document before, by step 1 of
    DestroyEffect.) -/
theorem destroy_order_eq (t : DTree) : destroyOrder t = applyOrder t := by
  simp only [destroyOrder, applyOrder]; exact (pre_eq_post_of_flat _ (effects_flat t)).symm

theorem preL_append (a b : List ETree) : ETree.preL (a ++ b) = ETree.preL a ++ ETree.preL b := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp [ETree.preL, ih, List.append_assoc]

theorem preL_leaves (l : List String) : ETree.preL (l.map .leaf) = l := by
  induction l with
  | nil => rfl
  | cons n l ih => simp [ETree.preL, ETree.pre, ETree.leaf, ih]

/-- **The content first** (use.order.element, use.order.tree): the actions and attachments of the
    elements inside an element other than `svelte:element`, and the `$effect`s of the components
    inside it, run before those of the element, which run in source order. -/
theorem children_first (dirs : List String) (cs : List DTree) :
    applyOrder (.el dirs false cs) = (cs.flatMap applyOrder) ++ dirs := by
  simp only [applyOrder, DTree.effects, ETree.pre, preL_append, preL_leaves]
  congr 1
  induction cs with
  | nil => rfl
  | cons t ts ih => simp [DTree.effectsL, ETree.preL, ih, applyOrder]

/-- **svelte:element first** (use.order.svelte-element): the actions and attachments of an
    element rendered by `svelte:element` run before those of the elements inside it. -/
theorem svelte_element_first (dirs : List String) (cs : List DTree) :
    applyOrder (.el dirs true cs) = dirs ++ (cs.flatMap applyOrder) := by
  simp only [applyOrder, DTree.effects, ETree.pre, preL_append, preL_leaves]
  congr 1
  induction cs with
  | nil => rfl
  | cons t ts ih => simp [DTree.effectsL, ETree.preL, ih, applyOrder]

/-- **The example of the specification** (sec-element-directive-application-order): for
    `<div use:a><span {@attach b}></span><Child /></div>` in a component with `$effect(e)`, where
    `Child` has `$effect(c)`, the functions run in the order `b`, `c`, `a`, `e` (after the
    `$effect.pre`, which runs while the script runs, reactivity.effect.pre-during-init). -/
theorem order_example :
    applyOrder (.comp [.el ["a"] false [.el ["b"] false [], .comp [] ["c"]]] ["e"]) =
      ["b", "c", "a", "e"] := rfl

end SvelteRender.BindEvents
