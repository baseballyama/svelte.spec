/-
  Annex D.1, state extension, internal methods (sec-annex-d-lean-state-int): the development
  diagnostics of sec-state-dev-ownership and sec-state-dev-equality on the memory of the state extension.

  * **Ownership** (sec-state-dev-ownership): a mutation of a property reached from a prop, followed
    by the check of the development mode, has the run of the mutation (same result or exception,
    same reads, same writes, same values of the sources); its memory differs only by one warning
    `ownership_invalid_mutation`, exactly when the prop is declared by name, is neither bound nor
    unset, the instance has a parent, every object along the path is a state proxy, and the
    warning is not ignored (`own_mutation_exec`, `own_mutation_warns`). The decision uses the prop
    name and not the local name (`own_renamed`), never warns for a rest property, a bound prop or a
    value that is not a proxy (`own_rest`, `own_bound`, `own_not_proxy`), and never in production
    mode or on the server (`own_production`). The same for `ownership_invalid_binding`.
  * **Proxy equality** (sec-state-dev-equality): the equality operators of development mode return
    the value of StrictEquals and change nothing but the warnings (`dev_eq_value`); comparing a proxy
    with its target warns (`dev_eq_target`), and comparing values that are not proxies never warns
    (`dev_eq_plain`).

  `ownWarns` is the conjunction of the conditions of the requirements and `devStrictEq` is the
  warning rule itself, so `own_rest`, `own_bound`, `own_production`, `own_production_exec`,
  `own_mutation_exec`, `own_binding_exec`, `own_renamed`, `dev_eq_value` and `dev_eq_plain` restate
  these definitions and are not counted as formalization; the decision is over a description of the
  mutation (`OwnCtx`), not derived from a component.

  Clause references: sec-state-dev-ownership, sec-state-dev-equality,
  sec-unwrap, sec-stateproxyset.
-/
import SvelteReactivity.StateIntClone

namespace SvelteReactivity.StateExt

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P]

/-! ### Ownership -/

/-- What the check of sec-state-dev-ownership knows about a mutation or a binding: the mode, whether
  the code runs on the client, whether the prop is a rest property of the `$props()` pattern, the
  prop name `prop` and the local name `localName` of the declaration, whether each prop is bound or
  unset (the props object has a setter for it, or it is not passed), whether the instance has a
  parent component (not one of `mount` or `hydrate`), the values along the member path (starting
  with the value of the prop), and whether a `svelte-ignore` comment names the code. -/
structure OwnCtx (P : Type) where
  dev : Bool
  client : Bool
  rest : Bool
  prop : PKey
  localName : PKey
  boundOrUnset : PKey → Bool
  hasParent : Bool
  path : List (XJ P)
  ignored : Bool

/-- Whether every object along the path is a state proxy (state.dev.ownership-mutation). -/
def allProxies : List (XJ P) → Bool
  | [] => true
  | .prx _ :: l => allProxies l
  | _ :: _ => false

/-- Whether the check warns (state.dev.ownership-mutation, state.dev.ownership-binding). -/
def ownWarns (o : OwnCtx P) : Bool :=
  o.dev && o.client && !o.rest && !o.boundOrUnset o.prop && o.hasParent && allProxies o.path &&
    !o.ignored

/-- A mutation `prop.a.b = v` of the property `k` of the proxy `i`, in development mode: StateProxySet
  then the check (sec-state-dev-ownership). -/
def ownMutation (E : Env P) (o : OwnCtx P) (i : Nat) (k : PKey) (v : XJ P) : M P Unit :=
  M.bind (proxySet E i k v) (fun _ => if ownWarns o then warn "ownership_invalid_mutation" else M.pure ())

/-- **The ownership check changes nothing but the warnings (sec-state-dev-ownership and sec-state-dev-equality,
  state.dev.ownership-mutation).** On every run, the checked mutation has the reads, writes and
  values of the sources of the mutation; if the mutation throws, the same exception and memory; if
  it completes, the memory gets exactly one warning `ownership_invalid_mutation` when `ownWarns`,
  and none otherwise. -/
theorem own_mutation_exec (E : Env P) (o : OwnCtx P) (i : Nat) (k : PKey) (v : XJ P)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    (ownMutation E o i k v h).exec eq σ =
      match (proxySet E i k v h).exec eq σ with
      | (.ok _ h', acts, σ') =>
        (.ok () (if ownWarns o then { h' with warns := h'.warns ++ ["ownership_invalid_mutation"] }
          else h'), acts, σ')
      | (.err e h', acts, σ') => (.err e h', acts, σ') := by
  unfold ownMutation M.bind
  rw [Prg.exec_bind]
  generalize (proxySet E i k v h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  cases res with
  | err e h1 => simp [Prg.exec]
  | ok u h1 =>
    cases hw : ownWarns o <;> simp [Prg.exec, warn, M.pure, hw]

/-- The warnings of a checked mutation that completes (state.dev.ownership-mutation): those of the
  mutation, then `ownership_invalid_mutation` exactly when `ownWarns`. -/
theorem own_mutation_warns (E : Env P) (o : OwnCtx P) (i : Nat) (k : PKey) (v : XJ P)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h h' : H P) (u : Unit)
    (hok : ((proxySet E i k v h).exec eq σ).1 = .ok u h') :
    ∃ h'', ((ownMutation E o i k v h).exec eq σ).1 = .ok () h'' ∧
      h''.warns = h'.warns ++ (if ownWarns o then ["ownership_invalid_mutation"] else []) := by
  rw [own_mutation_exec]
  revert hok
  generalize (proxySet E i k v h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  intro hok
  simp only at hok
  subst hok
  refine ⟨_, rfl, ?_⟩
  cases ownWarns o <;> simp

/-- **A renamed prop (state.dev.ownership-mutation).** The decision depends on the prop name, not on
  the local name of the declaration: `{ object: renamed }` is checked as `object`. (The reference
  implementation looks up the local name, sec-state-dev-ownership NOTE.) -/
theorem own_renamed (o : OwnCtx P) (l : PKey) : ownWarns { o with localName := l } = ownWarns o := rfl

/-- **Rest properties (state.dev.ownership-rest).** A mutation through a rest property never warns. -/
theorem own_rest (o : OwnCtx P) (h : o.rest = true) : ownWarns o = false := by
  simp [ownWarns, h]

/-- **A bound prop (state.dev.ownership-mutation-bound).** A prop passed with `bind:` (or not passed)
  never warns. -/
theorem own_bound (o : OwnCtx P) (h : o.boundOrUnset o.prop = true) : ownWarns o = false := by
  simp [ownWarns, h]

/-- **A value that is not a proxy (state.dev.ownership-mutation-bound).** If an object along the path
  is not a state proxy (for example an instance of a class with state fields), no warning. -/
theorem own_not_proxy (o : OwnCtx P) (x : XJ P) (hx : ∀ j, x ≠ .prx j) (hm : x ∈ o.path) :
    ownWarns o = false := by
  have : allProxies o.path = false := by
    generalize o.path = l at hm
    induction l with
    | nil => cases hm
    | cons y l ih =>
      rcases List.mem_cons.mp hm with rfl | hm'
      · cases x with
        | prx j => exact absurd rfl (hx j)
        | _ => rfl
      · have := ih hm'
        cases y with
        | prx j => simpa [allProxies] using this
        | _ => rfl
  simp [ownWarns, this]

/-- **Production mode and the server (state.dev.production).** No ownership warning. -/
theorem own_production (o : OwnCtx P) (h : o.dev = false ∨ o.client = false) : ownWarns o = false := by
  rcases h with h | h <;> simp [ownWarns, h]

/-- **A mutation in production mode has the run of the mutation (state.dev.production).** -/
theorem own_production_exec (E : Env P) (o : OwnCtx P) (hd : o.dev = false) (i : Nat) (k : PKey)
    (v : XJ P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    (ownMutation E o i k v h).exec eq σ = (proxySet E i k v h).exec eq σ := by
  rw [own_mutation_exec, own_production o (Or.inl hd)]
  generalize (proxySet E i k v h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  cases res <;> simp

/-- The check of a binding `bind:k={prop}` to a child (state.dev.ownership-binding): the binding,
  then the warning `ownership_invalid_binding` exactly when `ownWarns` (whose path is the value of
  the prop). -/
def ownBinding {α : Type} (o : OwnCtx P) (bind : M P α) : M P α :=
  M.bind bind (fun a => M.bind (if ownWarns o then warn "ownership_invalid_binding" else M.pure ())
    (fun _ => M.pure a))

/-- **The binding check changes nothing but the warnings (state.dev.ownership-binding).** -/
theorem own_binding_exec {α : Type} (o : OwnCtx P) (bind : M P α) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) :
    (ownBinding o bind h).exec eq σ =
      match (bind h).exec eq σ with
      | (.ok a h', acts, σ') =>
        (.ok a (if ownWarns o then { h' with warns := h'.warns ++ ["ownership_invalid_binding"] }
          else h'), acts, σ')
      | (.err e h', acts, σ') => (.err e h', acts, σ') := by
  unfold ownBinding M.bind
  rw [Prg.exec_bind]
  generalize (bind h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  cases res with
  | err e h1 => simp [Prg.exec]
  | ok u h1 =>
    cases hw : ownWarns o <;> simp [Prg.exec, warn, M.pure, hw]

/-! ### Proxy equality -/

/-- `a === b` in development mode (state.dev.equality-operator): StrictEquals, and the warning
  `state_proxy_equality_mismatch` when it differs from StrictEquals of the unwrapped values. -/
def devStrictEq (E : Env P) (a b : XJ P) : M P Bool := fun h =>
  let r := xjEq E.O a b
  if r ≠ xjEq E.O (unwrap E h a) (unwrap E h b) then
    .ret (.ok r { h with warns := h.warns ++ ["state_proxy_equality_mismatch"] })
  else .ret (.ok r h)

/-- **The value is unchanged (state.dev.equality-operator).** On every memory, the equality of
  development mode returns StrictEquals, performs no read or write of a source, and adds at most the
  warning `state_proxy_equality_mismatch`, exactly when StrictEquals of the unwrapped values
  differs. -/
theorem dev_eq_value (E : Env P) (a b : XJ P) (h : H P) :
    devStrictEq E a b h = .ret (.ok (xjEq E.O a b)
      (if xjEq E.O a b ≠ xjEq E.O (unwrap E h a) (unwrap E h b) then
        { h with warns := h.warns ++ ["state_proxy_equality_mismatch"] } else h)) := by
  unfold devStrictEq
  dsimp only
  by_cases hc : xjEq E.O a b = xjEq E.O (unwrap E h a) (unwrap E h b) <;> simp [hc]

/-- **A proxy and its target (state.dev.equality-operator, state.proxy.identity).** Comparing a state
  proxy with the object it was created from (an object of the runtime, or an object of the program
  that is not a Proxy reaching a state proxy) is false and warns. -/
theorem dev_eq_target (E : Env P) (h : H P) (i : Nat) (r : PR P) (hr : prxAt h i = some r)
    (ht : (∃ j, r.target = .ho j) ∨ (∃ a, r.target = .ext a ∧ proxyOf E (.ext a) = none)) :
    devStrictEq E (.prx i) r.target h =
      .ret (.ok false { h with warns := h.warns ++ ["state_proxy_equality_mismatch"] }) := by
  have hx : xjEq E.O (.prx i) r.target = false := by
    rcases ht with ⟨j, hj⟩ | ⟨a, hj, _⟩ <;> rw [hj] <;> rfl
  have hy : xjEq E.O r.target r.target = true := by
    rcases ht with ⟨j, hj⟩ | ⟨a, hj, _⟩ <;> rw [hj] <;> simp [xjEq]
  have hu2 : unwrap E h r.target = r.target := by
    rcases ht with ⟨j, hj⟩ | ⟨a, hj, hp⟩
    · rw [hj]; rfl
    · rw [hj]; unfold unwrap; rw [hp]
  have hu1 : unwrap E h (.prx i) = r.target := by simp [unwrap, proxyOf, hr]
  simp [devStrictEq, hx, hu1, hu2, hy]

/-- **Values that are not state proxies (state.dev.equality-operator).** Comparing two values for
  which IsStateProxy is false never warns. -/
theorem dev_eq_plain (E : Env P) (a b : XJ P) (ha : proxyOf E a = none) (hb : proxyOf E b = none)
    (h : H P) : devStrictEq E a b h = .ret (.ok (xjEq E.O a b) h) := by
  have ua : unwrap E h a = a := by unfold unwrap; rw [ha]
  have ub : unwrap E h b = b := by unfold unwrap; rw [hb]
  simp [devStrictEq, ua, ub]

end SvelteReactivity.StateExt
