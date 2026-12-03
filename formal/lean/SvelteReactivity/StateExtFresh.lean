/-
  Annex D.1, state extension (sec-annex-d-lean-state-ext): the sources that CreateSource will create
  are fresh, and every internal method of a state proxy keeps them fresh.

  CreateSource (sec-createsource) numbers the new source with the next source `nsrc` and records its
  initial value in the memory; the machine has not written it (`~unset~`). `Fresh h σ` says that
  this holds of every number from `nsrc` on, for the memory `h` and the values `σ` of the sources
  of the machine: the machine has not written them, no initial value is recorded for them, and they
  are not owned sources of the running reaction (sec-reactivity-owned-sources). `FreshOp m` says
  that every run of the operation `m` on such a memory ends with a memory that is still fresh. It is
  proved here for CreateSource, CreatePropertySource, CreateStateProxy, CheckMutation and all the
  internal methods of state proxies (Get, Set with `length`, Has, GetOwnProperty,
  DefineOwnProperty, Delete, OwnPropertyKeys, SetPrototypeOf), the operations of the language on
  values (`[[Get]]`, `in`, `Object.keys`), `untrack` and Snapshot, provided that the user functions
  they call (getters, setters, `toJSON`, ToPrimitive: `Env`) do (`EnvFresh`).

  With it, the hypotheses about the next source of `pget_missing` and `pset_inherited_creates` are
  consequences of `Fresh` (`pget_missing_fresh`, `pset_inherited_creates_fresh`), which the machine
  keeps (`StateExtReach.lean`).

  Clause references: sec-createsource, sec-createpropertysource, sec-createstateproxy,
  sec-reactivity-owned-sources, sec-internalset, sec-checkmutation, sec-stateproxyget,
  sec-stateproxyset, sec-stateproxyhas, sec-stateproxygetownproperty,
  sec-stateproxydefineownproperty, sec-stateproxydelete, sec-stateproxyownkeys,
  sec-stateproxysetprototypeof, sec-untrack, sec-snapshot, sec-snapshot-clone.
-/
import SvelteReactivity.StateExtMore

namespace SvelteReactivity.StateExt

open M (getS peekS setS newSrc getH setH)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- The sources from the next source on are fresh (sec-createsource): the machine has never written
  them (`~unset~`), the memory records no initial value for them, and none is an owned source of
  the running reaction (sec-reactivity-owned-sources). -/
structure Fresh (h : H P) (σ : Nat → SV P) : Prop where
  unset : ∀ s, h.nsrc ≤ s → σ s = .unset
  inits : ∀ q ∈ h.inits, q.1 < h.nsrc
  owned : ∀ s ∈ h.owned, s < h.nsrc
  pos : 0 < h.nsrc

/-- In a fresh memory, the next source has not been written by the machine, has no initial value
  and is not owned (the hypotheses of `pget_missing` and `pset_inherited_creates`). -/
theorem Fresh.next {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) :
    σ h.nsrc = .unset ∧ (∀ q ∈ h.inits, q.1 ≠ h.nsrc) ∧ h.nsrc ∉ h.owned :=
  ⟨hf.unset _ (Nat.le_refl _), fun q hq => Nat.ne_of_lt (hf.inits q hq),
    fun ho => Nat.lt_irrefl _ (hf.owned _ ho)⟩

/-- Every run of the operation, from a fresh memory and any values of the sources, ends with a fresh
  memory (CreateSource keeps numbering sources that nobody has written, sec-createsource). -/
def FreshOp {α : Type} (m : M P α) : Prop :=
  ∀ (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P), Fresh h σ →
    Fresh ((m h).exec eq σ).1.mem ((m h).exec eq σ).2.2

/-- The user functions that the internal methods call (getters, setters, `toJSON`, ToPrimitive of
  an object, `Env`) keep the memory fresh. A hypothesis about the program, never an axiom (sec-createsource). -/
structure EnvFresh (E : Env P) : Prop where
  fns : ∀ f t args, FreshOp (E.fns f t args)
  toPrim : ∀ v, FreshOp (E.toPrim v)

namespace FreshOp

theorem app {α : Type} {m : M P α} (hm : FreshOp m) {eq : Nat → SV P → SV P → Bool}
    {σ : Nat → SV P} {h : H P} (hf : Fresh h σ) :
    Fresh ((m h).exec eq σ).1.mem ((m h).exec eq σ).2.2 := hm eq σ h hf

theorem pure {α : Type} (a : α) : FreshOp (M.pure a : M P α) := fun _ _ _ hf => hf
theorem pure' {α : Type} (a : α) : FreshOp (Pure.pure a : M P α) := fun _ _ _ hf => hf
theorem throw {α : Type} (e : Err) : FreshOp (M.throw e : M P α) := fun _ _ _ hf => hf
theorem getH : FreshOp (M.getH : M P (H P)) := fun _ _ _ hf => hf

theorem getS (s : Nat) : FreshOp (M.getS s : M P (SV P)) := by
  intro eq σ h hf
  unfold M.getS
  split <;> simpa [Prg.exec, Res.mem] using hf

theorem peekS (s : Nat) : FreshOp (M.peekS s : M P (SV P)) := by
  intro eq σ h hf
  simpa [M.peekS, Prg.exec, Res.mem] using hf

/-- InternalSet writes only sources that exist (below the next source). -/
theorem setS (s : Nat) (v : SV P) : FreshOp (M.setS s v : M P Unit) := by
  intro eq σ h hf
  simp only [M.setS, Prg.exec]
  split
  · rename_i hc
    simp only [Prg.exec, Res.mem]
    refine ⟨fun t ht => ?_, hf.inits, hf.owned, hf.pos⟩
    have hts : t ≠ s := by have := hc.1; omega
    split
    · exact hf.unset t ht
    · rw [fset_ne _ _ hts]; exact hf.unset t ht
  · simpa [Prg.exec, Res.mem] using hf

/-- CreateSource (sec-createsource): the new source is the next one, and the next source moves on. -/
theorem newSrc (v : SV P) (own : Bool) : FreshOp (M.newSrc v own : M P Nat) := by
  intro eq σ h hf
  simp only [M.newSrc, Prg.exec, Res.mem]
  refine ⟨fun t ht => hf.unset t (by simp only at ht; omega), fun q hq => ?_, fun s hs => ?_,
    Nat.succ_pos _⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact Nat.lt_succ_of_lt (hf.inits q hq)
    · simp at hq; subst hq; exact Nat.lt_succ_self _
  · split at hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact Nat.lt_succ_of_lt (hf.owned s hs)
      · simp at hs; subst hs; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hf.owned s hs)

theorem bind {α β : Type} {m : M P α} {f : α → M P β} (hm : FreshOp m) (hf : ∀ a, FreshOp (f a)) :
    FreshOp (M.bind m f) := by
  intro eq σ h hfr
  have h1 := hm eq σ h hfr
  unfold M.bind
  rw [Prg.exec_bind]
  revert h1
  generalize (m h).exec eq σ = r
  obtain ⟨res, acts, σ1⟩ := r
  intro h1
  cases res with
  | ok a h' => exact hf a eq σ1 h' h1
  | err e h' => simpa [Prg.exec, Res.mem] using h1

theorem bind' {α β : Type} {m : M P α} {f : α → M P β} (hm : FreshOp m) (hf : ∀ a, FreshOp (f a)) :
    FreshOp (m >>= f) := bind hm hf

/-- An operation that only changes parts of the memory other than the next source, the initial
  values and the owned sources, and writes no source. -/
theorem keep {α : Type} {m : M P α}
    (hm : ∀ eq σ h, ((m h).exec eq σ).2.2 = σ ∧ ((m h).exec eq σ).1.mem.nsrc = h.nsrc ∧
      ((m h).exec eq σ).1.mem.inits = h.inits ∧ ((m h).exec eq σ).1.mem.owned = h.owned) :
    FreshOp m := by
  intro eq σ h hf
  obtain ⟨h1, h2, h3, h4⟩ := hm eq σ h
  refine ⟨fun s hs => ?_, fun q hq => ?_, fun s hs => ?_, ?_⟩
  · rw [h1]; rw [h2] at hs; exact hf.unset s hs
  · rw [h2]; rw [h3] at hq; exact hf.inits q hq
  · rw [h2]; rw [h4] at hs; exact hf.owned s hs
  · rw [h2]; exact hf.pos

theorem bindR {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, FreshOp (f a)) (hm : FreshOp m) :
    FreshOp (M.bind m f) := bind hm hf

theorem bindR' {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, FreshOp (f a)) (hm : FreshOp m) :
    FreshOp (m >>= f) := bind hm hf

end FreshOp


/-- Closes `FreshOp` of a primitive or of an operation with a hypothesis. -/
syntax "fresh_leaf" : tactic
macro_rules
  | `(tactic| fresh_leaf) => `(tactic| first
      | with_reducible exact FreshOp.pure _
      | with_reducible exact FreshOp.pure' _
      | with_reducible exact FreshOp.throw _
      | with_reducible exact FreshOp.getH
      | with_reducible exact FreshOp.getS _
      | with_reducible exact FreshOp.peekS _
      | with_reducible exact FreshOp.setS _ _
      | with_reducible exact FreshOp.newSrc _ _
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*])

/-- Proves `FreshOp` of a composite operation from the lemmas given: sequencing, branches, and the
  primitives. -/
syntax "fresh_auto" : tactic
macro_rules
  | `(tactic| fresh_auto) => `(tactic| repeat' (first
      | with_reducible exact FreshOp.pure _
      | with_reducible exact FreshOp.pure' _
      | with_reducible exact FreshOp.throw _
      | with_reducible exact FreshOp.getH
      | with_reducible exact FreshOp.getS _
      | with_reducible exact FreshOp.peekS _
      | with_reducible exact FreshOp.setS _ _
      | with_reducible exact FreshOp.newSrc _ _
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*]
      | (with_reducible apply FreshOp.bindR; intro _)
      | (with_reducible apply FreshOp.bindR'; intro _)
      | split))

/-- The same for a goal about the run of an operation from a fresh memory, after the branches on
  that memory. -/
syntax "fresh_here" : tactic
macro_rules
  | `(tactic| fresh_here) => `(tactic| repeat' (first
      | (refine FreshOp.app ?_ ‹Fresh _ _›; fresh_auto; done)
      | split))

section ops
variable (E : Env P)

theorem fresh_addSource (i : Nat) (k : PKey) (s : Nat) : FreshOp (addSource i k s : M P Unit) :=
  FreshOp.keep (fun eq σ h => by rw [addSource_eq]; unfold addSrcH; split <;> simp [Prg.exec, Res.mem])

/-- CreatePropertySource (sec-createpropertysource). -/
theorem fresh_createProp (i : Nat) (k : PKey) (v : SV P) : FreshOp (createProp i k v : M P Nat) := by
  intro eq σ h hf
  simp only [createProp]
  refine FreshOp.app ?_ hf
  have := @fresh_addSource P _
  fresh_auto

/-- CheckMutation (sec-checkmutation) changes nothing. -/
theorem fresh_checkMutation (s : Nat) : FreshOp (checkMutation s : M P Unit) :=
  FreshOp.keep (fun eq σ h => by
    unfold checkMutation; split <;> (try split) <;> (try split) <;> simp [Prg.exec, Res.mem])

theorem fresh_setPrx {α : Type} (F : H P → List (PR P)) (k : H P → M P α) (hk : ∀ h, FreshOp (k h)) :
    FreshOp (M.bind M.getH (fun h => M.bind (M.setH { h with prx := F h }) (fun _ => k h))) := by
  intro eq σ h hf
  simp only [M.bind, M.getH, M.setH, Prg.bind]
  exact (hk h).app (h := { h with prx := F h }) ⟨hf.unset, hf.inits, hf.owned, hf.pos⟩

theorem fresh_setPrx_pure {α : Type} (F : H P → List (PR P)) (G : H P → α) :
    FreshOp (M.bind M.getH (fun h => M.bind (M.setH { h with prx := F h }) (fun _ => pure (G h)))) :=
  fresh_setPrx F (fun h => pure (G h)) (fun _ => FreshOp.pure' _)

/-- Steps 6 and 7 of CreateStateProxy (sec-createstateproxy). -/
theorem fresh_mkProxyO (own : Bool) (t : XJ P) (arr : Bool) : FreshOp (mkProxyO E own t arr) := by
  simp only [mkProxyO, M.bind_eq]
  have := @fresh_setPrx_pure P _
  fresh_auto

/-- CreateStateProxy (sec-createstateproxy). -/
theorem fresh_proxifyO (own : Bool) (v : XJ P) : FreshOp (proxifyO E own v) := by
  intro eq σ h hf
  unfold proxifyO
  by_cases hp : isStateProxy E v = true
  · simp only [hp, ↓reduceIte]; exact (FreshOp.pure _).app hf
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    cases hk : kindOf E h.objs v with
    | none => exact (FreshOp.pure _).app hf
    | some k =>
      cases k with
      | plain => exact (fresh_mkProxyO E _ _ _).app hf
      | array => exact (fresh_mkProxyO E _ _ _).app hf
      | _ => exact (FreshOp.pure _).app hf

theorem fresh_proxify (v : XJ P) : FreshOp (proxify E v) := fun eq σ h hf =>
  (fresh_proxifyO E (inReaction h) v).app hf

variable {E} (hE : EnvFresh E)
include hE

/-- OrdinaryGet with a receiver: a getter is a user function. -/
theorem fresh_tGet (t : XJ P) (k : PKey) (recv : XJ P) : FreshOp (tGet E t k recv) := by
  intro eq σ h hf
  have hc : ∀ d : Option (Desc P), FreshOp (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact FreshOp.pure _
    · exact FreshOp.pure _
    · exact FreshOp.pure _
    · exact hE.fns _ _ _
  simp only [tGet]
  split
  · exact (hc _).app hf
  · exact (hc _).app hf

theorem fresh_initial (born : Nat) (t : XJ P) (k : PKey) (has : Bool) :
    FreshOp (initial E born t k has) := by
  simp only [initial, M.bind_eq, M.pure_eq]
  split
  · refine FreshOp.bind (fresh_tGet hE _ _ _) (fun x => FreshOp.bind ?_ (fun _ => FreshOp.pure _))
    exact fun eq σ h hf => (fresh_proxifyO E _ x).app hf
  · exact FreshOp.pure _

/-- StateProxyGet (sec-stateproxyget). -/
theorem fresh_pget (i : Nat) (k : PKey) : FreshOp (pget E i k) := by
  intro eq σ h hf
  simp only [pget]
  have := fresh_initial hE; have := @fresh_createProp P _; have := fresh_tGet hE
  fresh_here

/-- Steps 5.a to 5.d of StateProxySet: ToPrimitive is a user function. -/
theorem fresh_toLen (v : XJ P) : FreshOp (toLen E v) := by
  have := hE.toPrim
  unfold toLen
  fresh_auto

theorem fresh_truncOne (i n : Nat) : FreshOp (truncOne E i n) := by
  intro eq σ h hf
  simp only [truncOne]
  have := @fresh_createProp P _
  fresh_here

/-- Step 5.g of StateProxySet. -/
theorem fresh_truncate (i : Nat) : ∀ ns : List Nat, FreshOp (truncate E i ns)
  | [] => FreshOp.pure' _
  | n :: ns => by
    have := fresh_truncOne hE i n; have := fresh_truncate i ns
    simp only [truncate]
    fresh_auto

omit hE in
theorem fresh_extendLen (E : Env P) (r : PR P) (k : PKey) : FreshOp (extendLen E r k) := by
  unfold extendLen
  fresh_auto

omit hE in
theorem fresh_bumpVersion (r : PR P) : FreshOp (bumpVersion r : M P Unit) := by
  unfold bumpVersion
  fresh_auto

theorem fresh_psetTail (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (has0 : Bool) :
    FreshOp (psetTail E i r k v has0) := by
  have := @fresh_createProp P _; have := fresh_proxify E; have := hE.fns
  have := fresh_extendLen E; have := @fresh_bumpVersion P _
  unfold psetTail
  try dsimp only
  fresh_auto

/-- StateProxySet (sec-stateproxyset). -/
theorem fresh_pset (i : Nat) (k : PKey) (v : XJ P) : FreshOp (pset E i k v) := by
  intro eq σ h hf
  simp only [pset]
  have := @fresh_checkMutation P _; have := fresh_toLen hE; have := fresh_truncate hE
  have := @fresh_bumpVersion P _; have := fresh_psetTail hE
  fresh_here

/-- The [[Set]] of a Proxy object: the trap, then the invariant. -/
theorem fresh_proxySet (i : Nat) (k : PKey) (v : XJ P) : FreshOp (proxySet E i k v) := by
  have := fresh_pset hE i k v
  unfold proxySet
  simp only [M.bind_eq]
  repeat' (first
    | fresh_leaf
    | (with_reducible apply FreshOp.bindR; intro _)
    | split)

/-- StateProxyHas (sec-stateproxyhas). -/
theorem fresh_phas (i : Nat) (k : PKey) : FreshOp (phas E i k) := by
  intro eq σ h hf
  simp only [phas]
  have := fresh_initial hE; have := @fresh_createProp P _
  split
  · exact (FreshOp.pure _).app hf
  · refine FreshOp.app ?_ hf
    refine FreshOp.bind ?_ (fun has => ?_)
    · fresh_auto
    · intro eq' σ' h' hf'
      try dsimp only
      fresh_here

/-- StateProxyGetOwnProperty (sec-stateproxygetownproperty). -/
theorem fresh_pgop (i : Nat) (k : PKey) : FreshOp (pgop E i k) := by
  have := fresh_phas hE i k
  unfold pgop
  simp only [M.bind_eq]
  fresh_auto

/-- StateProxyDefineOwnProperty (sec-stateproxydefineownproperty). -/
theorem fresh_pdefine (i : Nat) (k : PKey) (d : DIn P) : FreshOp (pdefine E i k d) := by
  intro eq σ h hf
  simp only [pdefine]
  have := @fresh_checkMutation P _; have := fresh_pset hE; have := @fresh_createProp P _
  have := fresh_proxify E; have := fresh_extendLen E; have := @fresh_bumpVersion P _
  split
  · exact (FreshOp.pure _).app hf
  · split
    · exact (FreshOp.throw _).app hf
    · split
      · exact (FreshOp.throw _).app hf
      · refine FreshOp.app ?_ hf
        try dsimp only
        fresh_auto

/-- StateProxyDelete (sec-stateproxydelete). -/
theorem fresh_pdelete (i : Nat) (k : PKey) : FreshOp (pdelete E i k) := by
  intro eq σ h hf
  simp only [pdelete]
  have := @fresh_checkMutation P _; have := @fresh_createProp P _; have := @fresh_bumpVersion P _
  split
  · exact (FreshOp.pure _).app hf
  · refine FreshOp.app ?_ hf
    try dsimp only
    fresh_auto

omit hE in
theorem fresh_presentKeys (r : PR P) (h0 : H P) : ∀ ks, FreshOp (presentKeys r h0 ks : M P (List PKey))
  | [] => FreshOp.pure' _
  | k :: ks => by
    have := fresh_presentKeys r h0 ks
    simp only [presentKeys]
    try dsimp only
    fresh_auto

omit hE in
theorem fresh_addedKeys (E : Env P) (h0 : H P) (t : XJ P) : ∀ l, FreshOp (addedKeys E h0 t l)
  | [] => FreshOp.pure' _
  | (k, s) :: l => by
    have := fresh_addedKeys E h0 t l
    simp only [addedKeys]
    try dsimp only
    fresh_auto

/-- StateProxyOwnKeys (sec-stateproxyownkeys). -/
theorem fresh_pownKeys (i : Nat) : FreshOp (pownKeys E i) := by
  intro eq σ h hf
  simp only [pownKeys]
  have := @fresh_presentKeys P _; have := fresh_addedKeys (P := P)
  split
  · exact (FreshOp.pure _).app hf
  · refine FreshOp.app ?_ hf
    try dsimp only
    fresh_auto

theorem fresh_vGet (v : XJ P) (k : PKey) : FreshOp (vGet E v k) := by
  have := fresh_pget hE; have := fresh_tGet hE
  unfold vGet
  fresh_auto

theorem fresh_vHas (v : XJ P) (k : PKey) : FreshOp (vHas E v k) := by
  intro eq σ h hf
  have := fresh_phas hE
  simp only [vHas]
  fresh_here

theorem fresh_vSet (v : XJ P) (k : PKey) (x : XJ P) : FreshOp (vSet E v k x) := by
  have := fresh_proxySet hE
  unfold vSet
  fresh_auto

theorem fresh_vDelete (v : XJ P) (k : PKey) : FreshOp (vDelete E v k) := by
  have := fresh_pdelete hE
  unfold vDelete
  fresh_auto

theorem fresh_vOwnKeys (v : XJ P) : FreshOp (vOwnKeys E v) := by
  intro eq σ h hf
  have := fresh_pownKeys hE
  simp only [vOwnKeys]
  fresh_here

theorem fresh_vGop (v : XJ P) (k : PKey) : FreshOp (vGop E v k) := by
  intro eq σ h hf
  have := fresh_pgop hE
  simp only [vGop]
  fresh_here

theorem fresh_vKeys_go (v : XJ P) : ∀ ks, FreshOp (vKeys.go E v ks)
  | [] => FreshOp.pure' _
  | k :: ks => by
    have := fresh_vGop hE v; have := fresh_vKeys_go v ks
    simp only [vKeys.go]
    fresh_auto

/-- `Object.keys` (EnumerableOwnProperties). -/
theorem fresh_vKeys (v : XJ P) : FreshOp (vKeys E v) := by
  have := fresh_vOwnKeys hE v; have := fresh_vKeys_go hE v
  unfold vKeys
  fresh_auto

omit hE in
/-- `untrack(fn)` (sec-untrack) changes only Untracking. -/
theorem fresh_untrack {α : Type} (m : M P α) (hm : FreshOp m) : FreshOp (untrack m) := by
  intro eq σ h hf
  have h1 := (hm eq σ { h with untrack := true } ⟨hf.unset, hf.inits, hf.owned, hf.pos⟩)
  simp only [untrack]
  rw [Prg.exec_bind]
  revert h1
  generalize (m { h with untrack := true }).exec eq σ = r
  obtain ⟨res, acts, σ1⟩ := r
  intro h1
  cases res with
  | ok a h' => exact ⟨h1.unset, h1.inits, h1.owned, h1.pos⟩
  | err e h' => exact ⟨h1.unset, h1.inits, h1.owned, h1.pos⟩

/-! ### Snapshot -/

omit hE in
theorem fresh_allocObj (o : HObj P) : FreshOp (allocObj o : M P (XJ P)) :=
  FreshOp.keep (fun eq σ h => by simp [allocObj, Prg.exec, Res.mem])

omit hE in
theorem fresh_fillObj (i : Nat) (props : List (PKey × XJ P)) : FreshOp (fillObj i props : M P Unit) :=
  FreshOp.keep (fun eq σ h => by simp [fillObj, Prg.exec, Res.mem])

omit hE in
theorem fresh_warn (c : String) : FreshOp (warn c : M P Unit) :=
  FreshOp.keep (fun eq σ h => by simp [warn, Prg.exec, Res.mem])

theorem fresh_cloneIdx (rc : XJ P → CSt P → M P (XJ P × CSt P)) (hrc : ∀ x st, FreshOp (rc x st))
    (v : XJ P) : ∀ ns acc st, FreshOp (cloneIdx E rc v ns acc st)
  | [], _, _ => FreshOp.pure' _
  | n :: ns, acc, st => by
    have := fresh_vHas hE v; have := fresh_vGet hE v; have := fresh_cloneIdx rc hrc v ns
    simp only [cloneIdx]
    fresh_auto

theorem fresh_cloneKeys (rc : XJ P → CSt P → M P (XJ P × CSt P)) (hrc : ∀ x st, FreshOp (rc x st))
    (v : XJ P) : ∀ ks acc st, FreshOp (cloneKeys E rc v ks acc st)
  | [], _, _ => FreshOp.pure' _
  | k :: ks, acc, st => by
    have := fresh_vGet hE v; have := fresh_cloneKeys rc hrc v ks
    simp only [cloneKeys]
    fresh_auto

/-- Clone (sec-snapshot-clone). -/
theorem fresh_clone : ∀ (fuel : Nat) (v orig : XJ P) (st : CSt P), FreshOp (clone E fuel v orig st)
  | 0, _, _, _ => FreshOp.pure' _
  | fuel + 1, v, orig, (cl, unc) => by
    intro eq σ h hf
    have hrc : ∀ x st, FreshOp (clone E fuel x .undef st) := fun x st => fresh_clone fuel x .undef st
    have := fresh_cloneIdx hE _ hrc; have := fresh_cloneKeys hE _ hrc; have := fresh_vGet hE
    have := fresh_vKeys hE; have := @fresh_allocObj P _; have := @fresh_fillObj P _
    have := hE.fns; have := fun x => fresh_clone fuel x v (cl, unc)
    simp only [clone]
    fresh_here

/-- Snapshot (sec-snapshot). -/
theorem fresh_snapshot (fuel : Nat) (w : Bool) (v : XJ P) : FreshOp (snapshot E fuel w v) := by
  have := fresh_clone hE; have := @fresh_warn P _
  unfold snapshot
  fresh_auto

end ops

/-! ### The hypotheses about the next source are consequences of freshness -/

/-- **Get of a missing key, from a fresh memory (state.proxy.get-missing).** `pget_missing` with
  its hypotheses about the next source discharged by `Fresh`: reading a key that neither the proxy
  nor the target has, in a reaction that did not create the proxy, reads with Get exactly the
  source that it creates (the reaction depends on it) and returns `undefined`. -/
theorem pget_missing_fresh (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (k : PKey) (hf : Fresh h σ)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = none) (hx : tHas E h.objs r.target k = false)
    (hu : h.untrack = false) (hown : ownAs h r.born = false) :
    Prg.Act.tracked ((pget E i k h).exec eq σ).2.1 = [h.nsrc] ∧
    (match ((pget E i k h).exec eq σ).1 with | .ok v _ => v = .undef | .err _ _ => False) :=
  pget_missing E eq σ h i r k hr hs hx hu hown hf.next.2.2 hf.next.1 hf.next.2.1

/-- **Assigning an inherited writable key, from a fresh and well-formed memory
  (state.proxy.set-inherited-key).** `pset_inherited_creates` with its hypotheses about the next
  source and [[Version]] discharged by `Fresh` and `WF`: the assignment writes a new source, then
  [[Version]]. -/
theorem pset_inherited_creates_fresh (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P)
    (h : H P) (i : Nat) (r : PR P) (k : PKey) (p : P) (hf : Fresh h σ) (hw : WF E h)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = none) (hk : ¬ (r.isArray = true ∧ k = PKey.length))
    (hno : tGop E h.objs r.target k = none) (hig : inhIgnored E h.objs r.target k = false)
    (hrx : h.rx = none ∨ h.rx = some .effect) (hidx : ∀ n, k ≠ .idx n) :
    Prg.Act.written ((pset E i k (.prim p) h).exec eq σ).2.1 = [h.nsrc, r.version] :=
  pset_inherited_creates E eq σ h i r k p hr hs hk hno hig hrx hidx
    (hw.srcs _ (allSrcs_mem (show h.prx[i]? = some r from hr)).1).2 hf.next.1 hf.next.2.1

end SvelteReactivity.StateExt
