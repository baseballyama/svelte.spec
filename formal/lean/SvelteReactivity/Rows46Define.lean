/-
  Annex D.1, chapters 04 and 06 on the machine (sec-annex-d-lean-rows-04-06): `Object.defineProperty`
  of a new key re-runs the reactions that enumerate the keys.

  `pdefine_fixed` (`StateExtMore.lean`) restates the descriptors that StateProxyDefineOwnProperty
  rejects. This file proves what state.proxy.define-value requires of an accepted descriptor: defining
  a key that the proxy and its target do not have increments [[Version]] (step 8 of
  sec-stateproxydefineownproperty), so, on the machine, every live reaction that read the keys of the
  proxy (StateProxyOwnKeys reads [[Version]] with Get, `pownKeys_tracked`, Theorem D) is scheduled
  by a definition at the top level (Theorem W, `define_new_reruns`).

  Only one case of state.proxy.define-value is proved: a new key that is not an index (for an index
  step 8 also performs step 10.a of StateProxySet, the update of `length`), with a primitive value,
  at the top level. Not proved: redefining an existing key, an index key, that the value is stored as
  a state proxy (step 7), and that an accessor of the target is replaced without calling its setter.

  Clause references: sec-stateproxydefineownproperty, sec-stateproxyownkeys, sec-createpropertysource,
  sec-set, sec-internalset, sec-markreactions, state.proxy.define-value, state.proxy.ownkeys.
-/
import SvelteReactivity.Rows46Track

namespace SvelteReactivity.StateExt.Rows46

open SvelteReactivity SvelteReactivity.StateExt

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- An incremented [[Version]] is never StrictEquals to the value it was computed from
  (sec-stateproxyset step 10.b, sec-internalset step 1). -/
theorem svEq_bumpV (O : POracle P) (h : H P) (s : Nat) (v : SV P) :
    svEq O (bumpV (M.resolve h s v)) v = false := by
  cases v with
  | ver n => simp [M.resolve, bumpV, svEq]
  | unset => cases hr : M.resolve h s .unset <;> simp [bumpV, svEq]
  | js x => simp [M.resolve, bumpV, svEq]
  | missing => simp [M.resolve, bumpV, svEq]
  | mem m => simp [M.resolve, bumpV, svEq]

/-- An incremented value is never the value itself (sec-stateproxyset step 10.b). -/
theorem bumpV_ne (x : SV P) : bumpV x ≠ x := by
  cases x <;> simp [bumpV]

/-- Incrementing [[Version]] changes it (sec-stateproxyset step 10.b, sec-internalset step 1): the
  Set is performed, and StrictEquals does not find the new value equal to the old. -/
theorem bump_changes (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h1 : H P) (ver : Nat)
    (O : POracle P) (hEq : ∀ v w, eq ver v w = svEq O v w) (hlt : ver < h1.nsrc) {γ : Type}
    (g : Res P Unit → Prg (SV P) γ) :
    Prg.Changes eq ver σ (((M.peekS ver h1).bind (fun r => match r with
      | .ok a h' => M.setS ver (bumpV a) h'
      | .err e h' => .ret (.err e h'))).bind g) := by
  simp only [M.peekS, M.setS, Prg.bind, Prg.Changes]
  split
  · simp only [Prg.bind, Prg.Changes]
    left
    exact ⟨trivial, by rw [hEq]; exact svEq_bumpV O h1 ver (σ ver)⟩
  · rename_i hc
    exact absurd ⟨hlt, fun ⟨_, h2⟩ => bumpV_ne _ h2.symm⟩ hc

/-- **A definition of a new key increments [[Version]] (state.proxy.define-value, step 8 of
  sec-stateproxydefineownproperty).** Outside any reaction, `Object.defineProperty(p, k, { value })`
  with a primitive value, for a key that is not an index and that neither the proxy nor its target has,
  performs a Set of the [[Version]] of the proxy that changes its value, whatever the values of the
  sources (and whatever the invariant check of ECMA-262 10.5.6 then does), when [[Version]] exists and
  its [[Equals]] is StrictEquals. -/
theorem pdefine_new_changes (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (i : Nat) (r : PR P)
    (k : PKey) (p : P) (hr : prxAt h i = some r) (hs : srcOf r.sources k = none)
    (hk : ∀ n, k ≠ .idx n) (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hrx : h.rx = none)
    (ht : tGop E h.objs r.target k = none) (hlt : r.version < h.nsrc)
    (hEq : ∀ v w, eq r.version v w = svEq E.O v w) :
    (pdefine E i k ⟨some (.prim p), none, none, none, false⟩ h).Changes eq r.version σ := by
  have hr' : h.prx[i]? = some r := hr
  have hext : ∀ r' : PR P, extendLen E r' k = M.pure () := by
    intro r'
    cases k with
    | idx n => exact absurd rfl (hk n)
    | str x => simp [extendLen]; rfl
    | sym x => simp [extendLen]; rfl
  simp only [pdefine, hr, M.bind_eq, M.bind, checkMutation_ok h r.version (Or.inl hrx), Prg.bind, M.getH, hnl, ite_false, hs, ht,
    Option.isSome_none, Bool.false_eq_true, or_self, reduceCtorEq, createProp, ownAs, inReaction, hrx, M.newSrc, addSource,
    prxAt, hr', M.pure, proxify, proxifyO, isStateProxy, kindOf, Option.isSome, Bool.not_false, ↓reduceIte, hext, bumpVersion,
    M.peekS, M.setS, Prg.Changes, M.pure_app, M.pureStd_app, Prg.bind_ret, Bool.and_false, Bool.false_and]
  have hl : (lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] })[i]? =
      some { r with sources := r.sources ++ [(k, h.nsrc)] } := lset_self _ _ _ r hr'
  split
  · simp only [Prg.bind, Prg.Changes]
    right
    simp only [hl, M.bind, M.pure, Prg.bind]
    exact bump_changes eq _ _ r.version E.O hEq (by show r.version < h.nsrc + 1; omega) _
  · simp only [Prg.bind, hl, M.bind, M.pure]
    exact bump_changes eq _ _ r.version E.O hEq (by show r.version < h.nsrc + 1; omega) _

/-- **Defining a new key re-runs the reactions that enumerate the keys (state.proxy.define-value,
  state.proxy.ownkeys).** In every state of the extended system, `Object.defineProperty(p, k,
  { value })` at the top level, for a key that is not an index and that neither the proxy nor its
  target has, schedules every live effect not held by a batch that depends on the [[Version]] of the
  proxy, as every reaction that read the keys of the proxy with StateProxyOwnKeys does
  (`pownKeys_tracked`, Theorem D). -/
theorem define_new_reruns (E : Env P) {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std)
    {st : St (SV P)} (hx : SReach g st) {h : H P} (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P)
    (k : PKey) (p : P) (hr : prxAt h i = some r) (hs : srcOf r.sources k = none)
    (hk : ∀ n, k ≠ .idx n) (hnl : ¬ (r.isArray = true ∧ k = PKey.length))
    (ht : tGop E h.objs r.target k = none) (hlt : r.version < h.nsrc)
    (hEq : ∀ v w, g.srcEquals r.version v w = svEq E.O v w)
    (e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src r.version) :
    e ∈ (topRun g (top (pdefine E i k ⟨some (.prim p), none, none, none, false⟩)) st).sched :=
  top_write_schedules hgr hrm hx hm _ r.version e he hl hh hd
    (pdefine_new_changes E g.srcEquals st.src.val (endRun h) i r k p hr hs hk hnl rfl ht hlt hEq)

/-- **The same in every state that programs reach with teardowns.** The [[Version]] of every proxy
  of the memory exists (Theorem F'), so only the key matters. -/
theorem treach_define_new_reruns {E : Env P} {n0 : Nat} {g : Graph (SV P)}
    (hg : SvelteReactivity.StateExt.TD.TGraph E n0 g) (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)}
    (hreach : SvelteReactivity.StateExt.TD.TReach E n0 g st) {h : H P} (hm : st.src.val cell = .mem h)
    (i : Nat) (r : PR P) (k : PKey) (p : P) (hr : prxAt h i = some r) (hs : srcOf r.sources k = none)
    (hk : ∀ n, k ≠ .idx n) (hnl : ¬ (r.isArray = true ∧ k = PKey.length))
    (ht : tGop E h.objs r.target k = none) (hEq : ∀ v w, g.srcEquals r.version v w = svEq E.O v w)
    (e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src r.version) :
    e ∈ (topRun g (top (pdefine E i k ⟨some (.prim p), none, none, none, false⟩)) st).sched := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := SvelteReactivity.StateExt.TD.treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have hlt := (hw.srcs _ (allSrcs_mem (show h.prx[i]? = some r from hr)).1).2
  exact define_new_reruns E hgr hrm (SvelteReactivity.StateExt.TD.treach_sreach hreach) hm i r k p hr hs hk hnl ht
    hlt hEq e he hl hh hd
