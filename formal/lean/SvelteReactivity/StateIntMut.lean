/-
  Annex D.1, state extension, internal methods (sec-annex-d-lean-state-int): CheckMutation in
  deriveds, block effects and eager effects, as properties of the runs of the internal methods
  and of the reactions of the machine.

  `checkMutation_unsafe` (`StateExtProofs.lean`) restates the branches of CheckMutation. This file
  proves what they imply for programs:
  * the mutating internal methods (StateProxySet with the invariant of [[Set]], StateProxyDelete,
    StateProxyDefineOwnProperty with a valid descriptor, the assignment of a state variable) on
    state that the run did not create, in a derived, a block effect or an eager effect, throw
    `state_unsafe_mutation` and do nothing else: no Get, no Set, the memory unchanged
    (`unsafe_*`);
  * the state that the run creates is owned by it for the rest of the run, whatever the run does in
    between (`Keeps`, proved for every internal method, `untrack` and Snapshot), so writing it never
    throws `state_unsafe_mutation` (`local_proxy_ok`, `local_var_ok`;
    state.unsafe-mutation.local);
  * after any operations that keep the run (reads of proxies, snapshots, `untrack`...), a mutation
    of state the run did not create still throws, and adds no Set to those of the operations
    (`unsafe_after`);
  * inside `untrack`, a derived or a block effect may write (`untrack_write`), an eager effect may
    not (`untrack_eager_unsafe`);
  * on the machine, a reaction of these kinds whose body mutates a proxy that it did not create
    completes abruptly, records no dependency, and leaves every source but the memory cell
    unchanged (`react_unsafe_run`).

  Clause references: sec-checkmutation, sec-state-unsafe-mutation, sec-reactivity-owned-sources,
  sec-createsource, sec-createstateproxy, sec-stateproxyset, sec-stateproxydelete,
  sec-stateproxydefineownproperty, sec-state-variables, sec-untrack, sec-updatereaction,
  sec-runeffect, sec-evaluateeager, sec-reactivity-effect-kinds.
-/
import SvelteReactivity.StateIntWF
import SvelteReactivity.StateExtReach

namespace SvelteReactivity.StateExt

open M (getS peekS setS newSrc getH setH)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### The run of a reaction is kept by the operations -/

/-- The memory `h'` belongs to the same run as `h` (sec-updatereaction, sec-reactivity-owned-sources):
  ActiveReaction, the run and Untracking are the same, the owned sources of `h` are still owned,
  and every proxy of `h` still exists with the same [[Version]]. -/
structure SameRun (h h' : H P) : Prop where
  rx : h'.rx = h.rx
  run : h'.run = h.run
  untrack : h'.untrack = h.untrack
  owned : ∀ s ∈ h.owned, s ∈ h'.owned
  ver : ∀ j r, prxAt h j = some r → ∃ r', prxAt h' j = some r' ∧ r'.version = r.version
  nsrc : h.nsrc ≤ h'.nsrc
  newOwned : ∀ s ∈ h'.owned, s ∈ h.owned ∨ h.nsrc ≤ s

theorem SameRun.refl (h : H P) : SameRun h h :=
  ⟨rfl, rfl, rfl, fun _ hs => hs, fun j r hr => ⟨r, hr, rfl⟩, Nat.le_refl _, fun _ hs => Or.inl hs⟩

theorem SameRun.trans {h1 h2 h3 : H P} (a : SameRun h1 h2) (b : SameRun h2 h3) : SameRun h1 h3 :=
  ⟨b.rx.trans a.rx, b.run.trans a.run, b.untrack.trans a.untrack, fun s hs => b.owned s (a.owned s hs),
   fun j r hr => by
     obtain ⟨r2, h2r, v2⟩ := a.ver j r hr
     obtain ⟨r3, h3r, v3⟩ := b.ver j r2 h2r
     exact ⟨r3, h3r, v3.trans v2⟩, Nat.le_trans a.nsrc b.nsrc,
   fun s hs => by
     rcases b.newOwned s hs with h2 | h2
     · exact a.newOwned s h2
     · exact Or.inr (Nat.le_trans a.nsrc h2)⟩

/-- An operation keeps the run on every path (sec-updatereaction). -/
def Keeps {α : Type} (m : M P α) : Prop := ∀ h, (m h).All (fun r => SameRun h r.mem)

namespace Keeps

theorem app {α : Type} {m : M P α} (hm : Keeps m) (h : H P) : (m h).All (fun r => SameRun h r.mem) := hm h

theorem pure {α : Type} (a : α) : Keeps (M.pure a : M P α) := fun h => SameRun.refl h
theorem pure' {α : Type} (a : α) : Keeps (Pure.pure a : M P α) := fun h => SameRun.refl h
theorem throw {α : Type} (e : Err) : Keeps (M.throw e : M P α) := fun h => SameRun.refl h
theorem getH : Keeps (M.getH : M P (H P)) := fun h => SameRun.refl h

theorem getS (s : Nat) : Keeps (M.getS s : M P (SV P)) := by
  intro h; unfold M.getS; split
  · exact fun _ => SameRun.refl h
  · exact fun _ => SameRun.refl h

theorem peekS (s : Nat) : Keeps (M.peekS s : M P (SV P)) := fun h _ => SameRun.refl h

theorem setS (s : Nat) (v : SV P) : Keeps (M.setS s v : M P Unit) := by
  intro h cur; dsimp only; split
  · exact SameRun.refl h
  · exact SameRun.refl h

/-- CreateSource (sec-createsource) only adds an owned source. -/
theorem newSrc (v : SV P) (own : Bool) : Keeps (M.newSrc v own : M P Nat) := by
  intro h
  simp only [M.newSrc, Prg.All, Res.mem]
  refine ⟨rfl, rfl, rfl, fun s hs => ?_, fun j r hr => ⟨r, hr, rfl⟩, Nat.le_succ _, fun s hs => ?_⟩
  · split
    · exact List.mem_append_left _ hs
    · exact hs
  · split at hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact Or.inl hs
      · simp at hs; exact Or.inr (by omega)
    · exact Or.inl hs

theorem bind {α β : Type} {m : M P α} {f : α → M P β} (hm : Keeps m) (hf : ∀ a, Keeps (f a)) :
    Keeps (M.bind m f) := by
  intro h
  unfold M.bind
  apply Prg.All.bind (Q := fun r => SameRun h r.mem) _ _ (hm h)
  intro r hr
  cases r with
  | ok a h' => exact Prg.All.imp (fun r' hr' => hr.trans hr') _ (hf a h')
  | err e h' => exact hr

theorem bindR {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, Keeps (f a)) (hm : Keeps m) :
    Keeps (M.bind m f) := bind hm hf

theorem bindR' {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, Keeps (f a)) (hm : Keeps m) :
    Keeps (m >>= f) := bind hm hf

/-- An operation that changes only the objects, the warnings, the log or the initial values. -/
theorem keep {α : Type} {m : M P α}
    (hm : ∀ h, (m h).All (fun r => r.mem.prx = h.prx ∧ r.mem.rx = h.rx ∧ r.mem.run = h.run ∧
      r.mem.untrack = h.untrack ∧ r.mem.owned = h.owned ∧ r.mem.nsrc = h.nsrc)) : Keeps m := by
  intro h
  apply Prg.All.imp _ _ (hm h)
  intro r ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h2, h3, h4, fun s hs => by rw [h5]; exact hs,
    fun j r' hr => ⟨r', by simp only [prxAt, h1]; exact hr, rfl⟩, by rw [h6]; exact Nat.le_refl _,
    fun s hs => Or.inl (by rw [← h5]; exact hs)⟩

end Keeps

/-- Closes `Keeps` of a composite operation (sec-updatereaction). -/
syntax "keeps_auto" : tactic
macro_rules
  | `(tactic| keeps_auto) => `(tactic| repeat' (first
      | with_reducible exact Keeps.pure _
      | with_reducible exact Keeps.pure' _
      | with_reducible exact Keeps.throw _
      | with_reducible exact Keeps.getH
      | with_reducible exact Keeps.getS _
      | with_reducible exact Keeps.peekS _
      | with_reducible exact Keeps.setS _ _
      | with_reducible exact Keeps.newSrc _ _
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*]
      | (with_reducible apply Keeps.bindR; intro _)
      | (with_reducible apply Keeps.bindR'; intro _)
      | split))

/-- The same after the branches on the memory (sec-updatereaction). -/
syntax "keeps_here" : tactic
macro_rules
  | `(tactic| keeps_here) => `(tactic| repeat' (first
      | (refine Keeps.app ?_ _; keeps_auto; done)
      | split))

/-- The user functions keep the run: a getter, a setter, `toJSON` or ToPrimitive called by an
  internal method returns to the same run (sec-updatereaction). A hypothesis about the program,
  never an axiom. -/
structure EnvKeeps (E : Env P) : Prop where
  fns : ∀ f t args, Keeps (E.fns f t args)
  toPrim : ∀ v, Keeps (E.toPrim v)

section ops
variable (E : Env P)

theorem keeps_addSource (i : Nat) (k : PKey) (s : Nat) : Keeps (addSource i k s : M P Unit) := by
  intro h
  rw [addSource_eq]
  simp only [Prg.All, Res.mem, addSrcH]
  cases hr : prxAt h i with
  | none => exact SameRun.refl h
  | some r =>
    refine ⟨rfl, rfl, rfl, fun _ hs => hs, fun j r' hj => ?_, Nat.le_refl _, fun _ hs => Or.inl hs⟩
    by_cases hji : j = i
    · subst hji
      rw [hr] at hj; cases hj
      exact ⟨_, lset_self h.prx j _ r hr, rfl⟩
    · exact ⟨r', by simp only [prxAt, lset_getElem?_ne _ _ _ _ hji]; exact hj, rfl⟩

theorem keeps_createProp (i : Nat) (k : PKey) (v : SV P) : Keeps (createProp i k v : M P Nat) := by
  intro h
  simp only [createProp]
  have := keeps_addSource (P := P)
  refine Keeps.app ?_ h
  keeps_auto

theorem keeps_checkMutation (s : Nat) : Keeps (checkMutation s : M P Unit) :=
  Keeps.keep (fun h => by
    unfold checkMutation; split <;> (try split) <;> (try split) <;> simp [Prg.All, Res.mem])

/-- Steps 6 and 7 of CreateStateProxy (sec-createstateproxy): a new proxy record is appended. -/
theorem keeps_mkProxyO (own : Bool) (t : XJ P) (arr : Bool) : Keeps (mkProxyO E own t arr) := by
  intro h
  have hpre : ∀ (h1 : H P) (l : List (PR P)), (∀ j r, prxAt h j = some r → h1.prx[j]? = some r) →
      ∀ j r, prxAt h j = some r → ∃ r', prxAt { h1 with prx := h1.prx ++ l } j = some r' ∧ r'.version = r.version := by
    intro h1 l hp j r hr
    have := hp j r hr
    exact ⟨r, by simp only [prxAt]; rw [List.getElem?_append_left (lt_of_getElem?_some this)]; exact this, rfl⟩
  cases arr with
  | false =>
    simp only [mkProxyO, pure, bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All,
      Res.mem, Bool.false_eq_true, ↓reduceIte]
    refine ⟨rfl, rfl, rfl, fun s hs => ?_, hpre _ _ (fun j r hr => hr), Nat.le_succ _, fun s hs => ?_⟩
    · split
      · exact List.mem_append_left _ hs
      · exact hs
    · split at hs
      · rcases List.mem_append.mp hs with hs | hs
        · exact Or.inl hs
        · simp at hs; exact Or.inr (by omega)
      · exact Or.inl hs
  | true =>
    simp only [mkProxyO, pure, bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All,
      Res.mem, ↓reduceIte]
    refine ⟨rfl, rfl, rfl, fun s hs => ?_, hpre _ _ (fun j r hr => hr),
      show h.nsrc ≤ h.nsrc + 1 + 1 by omega, fun s hs => ?_⟩
    · split
      · exact List.mem_append_left _ (List.mem_append_left _ hs)
      · exact hs
    · split at hs
      · rcases List.mem_append.mp hs with hs | hs
        · rcases List.mem_append.mp hs with hs | hs
          · exact Or.inl hs
          · simp at hs; exact Or.inr (by omega)
        · simp at hs; exact Or.inr (by omega)
      · exact Or.inl hs

theorem keeps_proxifyO (own : Bool) (v : XJ P) : Keeps (proxifyO E own v) := by
  intro h
  unfold proxifyO
  have := keeps_mkProxyO E
  keeps_here

theorem keeps_proxify (v : XJ P) : Keeps (proxify E v) := fun h => keeps_proxifyO E (inReaction h) v h

theorem keeps_bumpVersion (r : PR P) : Keeps (bumpVersion r : M P Unit) := by
  unfold bumpVersion
  keeps_auto

theorem keeps_extendLen (r : PR P) (k : PKey) : Keeps (extendLen E r k) := by
  unfold extendLen
  keeps_auto

variable {E} (hE : EnvKeeps E)
include hE

theorem keeps_tGet (t : XJ P) (k : PKey) (recv : XJ P) : Keeps (tGet E t k recv) := by
  intro h
  have hc : ∀ d : Option (Desc P), Keeps (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact Keeps.pure _
    · exact Keeps.pure _
    · exact Keeps.pure _
    · exact hE.fns _ _ _
  simp only [tGet]
  split
  · exact (hc _).app h
  · exact (hc _).app h

theorem keeps_initial (born : Nat) (t : XJ P) (k : PKey) (has : Bool) :
    Keeps (initial E born t k has) := by
  simp only [initial, M.bind_eq, M.pure_eq]
  split
  · refine Keeps.bind (keeps_tGet hE _ _ _) (fun x => Keeps.bind ?_ (fun _ => Keeps.pure _))
    exact fun h => (keeps_proxifyO E _ x).app h
  · exact Keeps.pure _

theorem keeps_pget (i : Nat) (k : PKey) : Keeps (pget E i k) := by
  intro h
  simp only [pget]
  have := keeps_initial hE; have := keeps_createProp (P := P); have := keeps_tGet hE
  keeps_here

theorem keeps_toLen (v : XJ P) : Keeps (toLen E v) := by
  have := hE.toPrim
  unfold toLen
  keeps_auto

theorem keeps_truncOne (i n : Nat) : Keeps (truncOne E i n) := by
  intro h
  simp only [truncOne]
  have := keeps_createProp (P := P)
  keeps_here

theorem keeps_truncate (i : Nat) : ∀ ns : List Nat, Keeps (truncate E i ns)
  | [] => Keeps.pure' _
  | n :: ns => by
    have := keeps_truncOne hE i n; have := keeps_truncate i ns
    simp only [truncate]
    keeps_auto

theorem keeps_psetTail (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (has0 : Bool) :
    Keeps (psetTail E i r k v has0) := by
  have := keeps_createProp (P := P); have := keeps_proxify E; have := hE.fns
  have := keeps_extendLen E; have := keeps_bumpVersion (P := P)
  unfold psetTail
  try dsimp only
  keeps_auto

theorem keeps_pset (i : Nat) (k : PKey) (v : XJ P) : Keeps (pset E i k v) := by
  intro h
  simp only [pset]
  have := keeps_checkMutation (P := P); have := keeps_toLen hE; have := keeps_truncate hE
  have := keeps_bumpVersion (P := P); have := keeps_psetTail hE
  keeps_here

theorem keeps_proxySet (i : Nat) (k : PKey) (v : XJ P) : Keeps (proxySet E i k v) := by
  have := keeps_pset hE i k v
  unfold proxySet
  simp only [M.bind_eq]
  keeps_auto

theorem keeps_phas (i : Nat) (k : PKey) : Keeps (phas E i k) := by
  intro h
  simp only [phas]
  have := keeps_initial hE; have := keeps_createProp (P := P)
  split
  · exact (Keeps.pure _).app h
  · refine Keeps.app ?_ h
    refine Keeps.bind ?_ (fun has => ?_)
    · keeps_auto
    · intro h'
      try dsimp only
      keeps_here

theorem keeps_pgop (i : Nat) (k : PKey) : Keeps (pgop E i k) := by
  have := keeps_phas hE i k
  unfold pgop
  simp only [M.bind_eq]
  keeps_auto

theorem keeps_pdefine (i : Nat) (k : PKey) (d : DIn P) : Keeps (pdefine E i k d) := by
  intro h
  simp only [pdefine]
  have := keeps_checkMutation (P := P); have := keeps_pset hE; have := keeps_createProp (P := P)
  have := keeps_proxify E; have := keeps_extendLen E; have := keeps_bumpVersion (P := P)
  split
  · exact (Keeps.pure _).app h
  · split
    · exact (Keeps.throw _).app h
    · split
      · exact (Keeps.throw _).app h
      · refine Keeps.app ?_ h
        try dsimp only
        keeps_auto

theorem keeps_pdelete (i : Nat) (k : PKey) : Keeps (pdelete E i k) := by
  intro h
  simp only [pdelete]
  have := keeps_checkMutation (P := P); have := keeps_createProp (P := P); have := keeps_bumpVersion (P := P)
  split
  · exact (Keeps.pure _).app h
  · refine Keeps.app ?_ h
    try dsimp only
    keeps_auto

omit hE in
theorem keeps_presentKeys (r : PR P) (h0 : H P) : ∀ ks, Keeps (presentKeys r h0 ks : M P (List PKey))
  | [] => Keeps.pure' _
  | k :: ks => by
    have := keeps_presentKeys r h0 ks
    simp only [presentKeys]
    try dsimp only
    keeps_auto

omit hE in
theorem keeps_addedKeys (h0 : H P) (t : XJ P) : ∀ l, Keeps (addedKeys E h0 t l)
  | [] => Keeps.pure' _
  | (k, s) :: l => by
    have := keeps_addedKeys h0 t l
    simp only [addedKeys]
    try dsimp only
    keeps_auto

theorem keeps_pownKeys (i : Nat) : Keeps (pownKeys E i) := by
  intro h
  simp only [pownKeys]
  have := keeps_presentKeys (P := P); have := keeps_addedKeys (E := E)
  split
  · exact (Keeps.pure _).app h
  · refine Keeps.app ?_ h
    try dsimp only
    keeps_auto

theorem keeps_vGet (v : XJ P) (k : PKey) : Keeps (vGet E v k) := by
  have := keeps_pget hE; have := keeps_tGet hE
  unfold vGet
  keeps_auto

theorem keeps_vHas (v : XJ P) (k : PKey) : Keeps (vHas E v k) := by
  intro h
  have := keeps_phas hE
  simp only [vHas]
  keeps_here

theorem keeps_vSet (v : XJ P) (k : PKey) (x : XJ P) : Keeps (vSet E v k x) := by
  have := keeps_proxySet hE
  unfold vSet
  keeps_auto

theorem keeps_vDelete (v : XJ P) (k : PKey) : Keeps (vDelete E v k) := by
  have := keeps_pdelete hE
  unfold vDelete
  keeps_auto

theorem keeps_vOwnKeys (v : XJ P) : Keeps (vOwnKeys E v) := by
  intro h
  have := keeps_pownKeys hE
  simp only [vOwnKeys]
  keeps_here

theorem keeps_vGop (v : XJ P) (k : PKey) : Keeps (vGop E v k) := by
  intro h
  have := keeps_pgop hE
  simp only [vGop]
  keeps_here

theorem keeps_vKeys_go (v : XJ P) : ∀ ks, Keeps (vKeys.go E v ks)
  | [] => Keeps.pure' _
  | k :: ks => by
    have := keeps_vGop hE v; have := keeps_vKeys_go v ks
    simp only [vKeys.go]
    keeps_auto

theorem keeps_vKeys (v : XJ P) : Keeps (vKeys E v) := by
  have := keeps_vOwnKeys hE v; have := keeps_vKeys_go hE v
  unfold vKeys
  keeps_auto

omit hE in
theorem keeps_stateVar (raw : Bool) (v : XJ P) : Keeps (stateVar E raw v) := by
  have := keeps_proxify E
  unfold stateVar
  keeps_auto

omit hE in
theorem keeps_setVar (s : Nat) (raw : Bool) (v : XJ P) : Keeps (setVar E s raw v) := by
  have := keeps_proxify E; have := keeps_checkMutation (P := P)
  unfold setVar
  keeps_auto

omit hE in
/-- `untrack(fn)` (sec-untrack) restores Untracking. -/
theorem keeps_untrack {α : Type} (m : M P α) (hm : Keeps m) : Keeps (untrack m) := by
  intro h
  simp only [untrack]
  apply Prg.All.bind _ _ (hm { h with untrack := true })
  intro r hr
  cases r with
  | ok a h' => exact ⟨hr.rx, hr.run, rfl, hr.owned, hr.ver, hr.nsrc, hr.newOwned⟩
  | err e h' => exact ⟨hr.rx, hr.run, rfl, hr.owned, hr.ver, hr.nsrc, hr.newOwned⟩

omit hE in
theorem keeps_allocObj (o : HObj P) : Keeps (allocObj o : M P (XJ P)) :=
  Keeps.keep (fun h => by simp [allocObj, Prg.All, Res.mem])

omit hE in
theorem keeps_fillObj (i : Nat) (props : List (PKey × XJ P)) : Keeps (fillObj i props : M P Unit) :=
  Keeps.keep (fun h => by simp [fillObj, Prg.All, Res.mem])

omit hE in
theorem keeps_warn (c : String) : Keeps (warn c : M P Unit) :=
  Keeps.keep (fun h => by simp [warn, Prg.All, Res.mem])

theorem keeps_cloneIdx (rc : XJ P → CSt P → M P (XJ P × CSt P)) (hrc : ∀ x st, Keeps (rc x st))
    (v : XJ P) : ∀ ns acc st, Keeps (cloneIdx E rc v ns acc st)
  | [], _, _ => Keeps.pure' _
  | n :: ns, acc, st => by
    have := keeps_vHas hE v; have := keeps_vGet hE v; have := keeps_cloneIdx rc hrc v ns
    simp only [cloneIdx]
    keeps_auto

theorem keeps_cloneKeys (rc : XJ P → CSt P → M P (XJ P × CSt P)) (hrc : ∀ x st, Keeps (rc x st))
    (v : XJ P) : ∀ ks acc st, Keeps (cloneKeys E rc v ks acc st)
  | [], _, _ => Keeps.pure' _
  | k :: ks, acc, st => by
    have := keeps_vGet hE v; have := keeps_cloneKeys rc hrc v ks
    simp only [cloneKeys]
    keeps_auto

theorem keeps_clone : ∀ (fuel : Nat) (v orig : XJ P) (st : CSt P), Keeps (clone E fuel v orig st)
  | 0, _, _, _ => Keeps.pure' _
  | fuel + 1, v, orig, (cl, unc) => by
    intro h
    have hrc : ∀ x st, Keeps (clone E fuel x .undef st) := fun x st => keeps_clone fuel x .undef st
    have := keeps_cloneIdx hE _ hrc; have := keeps_cloneKeys hE _ hrc; have := keeps_vGet hE
    have := keeps_vKeys hE; have := keeps_allocObj (P := P); have := keeps_fillObj (P := P)
    have := hE.fns; have := fun x => keeps_clone fuel x v (cl, unc)
    simp only [clone]
    keeps_here

theorem keeps_snapshot (fuel : Nat) (w : Bool) (v : XJ P) : Keeps (snapshot E fuel w v) := by
  have := keeps_clone hE; have := keeps_warn (P := P)
  unfold snapshot
  keeps_auto

end ops

/-! ### Mutations of state that the run did not create -/

/-- The running reaction is a derived, a block effect or an eager effect, outside `untrack` unless
  it is an eager effect (sec-checkmutation): the condition under which CheckMutation rejects a
  source that the run does not own. -/
def Guarded (h : H P) : Prop :=
  ∃ k, h.rx = some k ∧ (k = .derived ∨ k = .block ∨ k = .eager) ∧ (h.untrack = false ∨ k = .eager)

theorem checkMutation_guarded {h : H P} {s : Nat} (hg : Guarded h) (ho : s ∉ h.owned) :
    checkMutation s h = .ret (.err (.rt "state_unsafe_mutation") h) := by
  obtain ⟨k, hrx, hk, hu⟩ := hg
  rw [checkMutation_unsafe h s k hk hrx hu]; simp [ho]

section unsafeMut
variable (E : Env P)

/-- **Assigning a property of a proxy that the run did not create (state.unsafe-mutation.proxy,
  state.unsafe-mutation.template, state.unsafe-mutation.eager).** In a derived, a block effect or an
  eager effect, the [[Set]] of a state proxy whose [[Version]] is not owned by the run throws
  `state_unsafe_mutation` and does nothing else: the program is a bare result, so it performs no
  Get and no Set, and the memory is unchanged. This holds for every key (also `length` of an array,
  before ToPrimitive is called) and every value. -/
theorem unsafe_set (h : H P) (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (hr : prxAt h i = some r)
    (hg : Guarded h) (ho : r.version ∉ h.owned) :
    proxySet E i k v h = .ret (.err (.rt "state_unsafe_mutation") h) := by
  simp only [proxySet, M.bind_eq, M.bind, pset, hr, checkMutation_guarded hg ho, Prg.bind]

/-- **Deleting a property of a proxy that the run did not create (state.unsafe-mutation.proxy).** -/
theorem unsafe_delete (h : H P) (i : Nat) (r : PR P) (k : PKey) (hr : prxAt h i = some r)
    (hg : Guarded h) (ho : r.version ∉ h.owned) :
    pdelete E i k h = .ret (.err (.rt "state_unsafe_mutation") h) := by
  simp only [pdelete, hr, M.bind_eq, M.bind, checkMutation_guarded hg ho, Prg.bind]

/-- **Defining a property of a proxy that the run did not create.** With a descriptor that
  StateProxyDefineOwnProperty accepts (a value, no field false, not an accessor), the definition
  throws `state_unsafe_mutation` and does nothing else (step 2 of sec-stateproxydefineownproperty
  performs CheckMutation, or StateProxySet for `length` of an array). -/
theorem unsafe_define (h : H P) (i : Nat) (r : PR P) (k : PKey) (d : DIn P) (v : XJ P)
    (hr : prxAt h i = some r) (hv : d.value = some v) (hd : ¬ (d.accessor ∨ d.c = some false ∨
      d.e = some false ∨ d.w = some false)) (hg : Guarded h) (ho : r.version ∉ h.owned) :
    pdefine E i k d h = .ret (.err (.rt "state_unsafe_mutation") h) := by
  unfold pdefine
  rw [hr]
  dsimp only
  rw [hv]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' hd)]
  split
  · simp only [M.bind_eq, M.bind]
    unfold pset
    rw [hr]
    simp only [M.bind_eq, M.bind, checkMutation_guarded hg ho, Prg.bind]
  · simp only [M.bind_eq, M.bind, checkMutation_guarded hg ho, Prg.bind]

/-- **Assigning a state variable that the run did not create (state.unsafe-mutation.derived).** -/
theorem unsafe_var (h : H P) (s : Nat) (raw : Bool) (v : XJ P) (hg : Guarded h) (ho : s ∉ h.owned) :
    setVar E s raw v h = .ret (.err (.rt "state_unsafe_mutation") h) := by
  simp only [setVar, M.bind_eq, M.bind, checkMutation_guarded hg ho, Prg.bind]

/-- A run of a reaction (step 3 of sec-updatereaction) owns no source yet, so every proxy that
  exists when it starts is one it did not create. -/
theorem startRun_guarded (h : H P) (k : RK) (hk : k = .derived ∨ k = .block ∨ k = .eager) :
    Guarded (startRun k h) := ⟨k, rfl, hk, Or.inl rfl⟩

/-- `Guarded` and non-ownership of a source are kept by the operations of the same run. -/
theorem guarded_same {h h' : H P} (hs : SameRun h h') (hg : Guarded h) : Guarded h' := by
  obtain ⟨k, hrx, hk, hu⟩ := hg
  exact ⟨k, hs.rx.trans hrx, hk, by rw [hs.untrack]; exact hu⟩

/-- **A mutation after other operations of the run (state.unsafe-mutation.proxy).** In a derived,
  a block effect or an eager effect, after any operation that keeps the run (reads of proxies,
  `Object.keys`, snapshots, `untrack`, and the internal methods themselves: `Keeps`), assigning a
  proxy that exists when the run starts and whose [[Version]] is not owned then still throws
  `state_unsafe_mutation`, and the program performs exactly the operations on sources of the
  first operation: the assignment adds no Get and no Set. The source owned by the run can only grow
  by sources that CreateSource creates, which are new, so they are never the [[Version]] of an
  existing proxy (`WF`, `Fresh`). -/
theorem unsafe_after {α : Type} (m : M P α) (hm : Keeps m)
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (hw : WF E h)
    (i : Nat) (r : PR P) (k : PKey) (f : α → XJ P) (hr : prxAt h i = some r)
    (hg : Guarded h) (ho : r.version ∉ h.owned) :
    (∃ e h', ((M.bind m (fun a => proxySet E i k (f a)) h).exec eq σ).1 = .err e h') ∧
    ((M.bind m (fun a => proxySet E i k (f a)) h).exec eq σ).2.1 = ((m h).exec eq σ).2.1 ∧
    ((M.bind m (fun a => proxySet E i k (f a)) h).exec eq σ).2.2 = ((m h).exec eq σ).2.2 := by
  have h1 := Prg.All.exec eq σ _ (hm h)
  unfold M.bind
  rw [Prg.exec_bind]
  revert h1
  generalize (m h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  intro h1
  cases res with
  | err e h' => simp [Prg.exec]
  | ok a h' =>
    simp only [Res.mem] at h1
    obtain ⟨r', hr', hv'⟩ := h1.ver i r hr
    have ho' : r'.version ∉ h'.owned := by
      rw [hv']
      intro hin
      have hlt := (hw.srcs _ (allSrcs_mem (show h.prx[i]? = some r from hr)).1).2
      rcases h1.newOwned _ hin with h3 | h3
      · exact ho h3
      · omega
    dsimp only
    rw [unsafe_set E h' i r' k (f a) hr' (guarded_same h1 hg) ho']
    simp [Prg.exec]

end unsafeMut

/-! ### State created by the run -/

/-- **CreateStateProxy in a reaction makes an owned proxy (step 3 of sec-createsource).** In a
  reaction, every proxy record that CreateStateProxy creates has a [[Version]] owned by the run. -/
theorem proxify_owned (E : Env P) (h : H P) (v : XJ P) (hrx : h.rx.isSome = true) :
    (proxify E v h).All (fun res => ∀ j r, h.prx.length ≤ j → prxAt res.mem j = some r →
      r.version ∈ res.mem.owned) := by
  have hin : inReaction h = true := hrx
  have hnone : ∀ j r, h.prx.length ≤ j → prxAt h j = some r → r.version ∈ h.owned := by
    intro j r hj hr
    have := lt_of_getElem?_some (show h.prx[j]? = some r from hr)
    omega
  unfold proxify proxifyO
  rw [hin]
  by_cases hp : isStateProxy E v = true
  · simp only [hp, ↓reduceIte, M.pure, Prg.All, Res.mem]; exact hnone
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    have hmk : ∀ arr, (mkProxyO E true v arr h).All (fun res => ∀ j r, h.prx.length ≤ j →
        prxAt res.mem j = some r → r.version ∈ res.mem.owned) := by
      intro arr
      have key : ∀ (l : List (PR P)) (r0 : PR P) (j : Nat) (r : PR P), h.prx.length ≤ j →
          (l ++ [r0])[j]? = some r → l = h.prx → r = r0 := by
        intro l r0 j r hj hr hl
        subst hl
        have := lt_of_getElem?_some hr
        simp at this
        have hj' : j = h.prx.length := by omega
        subst hj'
        simpa using hr.symm
      cases arr
      · simp only [mkProxyO, pure, bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All,
          Res.mem, Bool.false_eq_true, ↓reduceIte, prxAt]
        intro j r hj hr
        rw [key _ _ j r hj hr rfl]; simp
      · simp only [mkProxyO, pure, bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All,
          Res.mem, ↓reduceIte, prxAt]
        intro j r hj hr
        rw [key _ _ j r hj hr rfl]; simp
    cases hk : kindOf E h.objs v with
    | none => simp only [M.pure, Prg.All, Res.mem]; exact hnone
    | some k =>
      cases k with
      | plain => exact hmk false
      | array => exact hmk true
      | _ => simp only [M.pure, Prg.All, Res.mem]; exact hnone

/-- **State created by the run may be written by it (state.unsafe-mutation.local).** In a derived,
  a block effect or an eager effect, a state proxy created by the run (CreateStateProxy evaluated
  in the run: `$state({...})`, an object assigned to a proxy) keeps a [[Version]] owned by the run
  after any operations of the run, so CheckMutation on it passes, inside and outside `untrack`. -/
theorem local_proxy_ok {α : Type} (E : Env P) (m : M P α) (hm : Keeps m) (h h' : H P) (j : Nat) (r : PR P)
    (hr : prxAt h j = some r) (ho : r.version ∈ h.owned) :
    (m h).All (fun res => ∃ r', prxAt res.mem j = some r' ∧ checkMutation r'.version res.mem =
      .ret (.ok () res.mem)) := by
  apply Prg.All.imp _ _ (hm h)
  intro res hs
  obtain ⟨r', hr', hv⟩ := hs.ver j r hr
  refine ⟨r', hr', ?_⟩
  have hown : r'.version ∈ res.mem.owned := by rw [hv]; exact hs.owned _ ho
  unfold checkMutation
  split
  · rfl
  · split
    · rfl
    · split
      · rename_i hc; exact absurd hown hc.2
      · rfl

/-- **A state variable created by the run may be written by it (state.unsafe-mutation.local).**
  `$state(v)` evaluated in a reaction creates an owned source (step 3 of sec-createsource), and after
  any operations of the run, assigning it does not throw `state_unsafe_mutation`. -/
theorem local_var_ok {α : Type} (E : Env P) (m : M P α) (hm : Keeps m) (h : H P) (raw : Bool)
    (v : XJ P) (hrx : h.rx.isSome = true) :
    (stateVar E raw v h).All (fun res => match res with
      | .ok s h1 => (m h1).All (fun res2 => checkMutation s res2.mem = .ret (.ok () res2.mem))
      | .err _ _ => True) := by
  have hown : ∀ h1 : H P, ∀ s, s ∈ h1.owned → (m h1).All (fun res2 => checkMutation s res2.mem = .ret (.ok () res2.mem)) := by
    intro h1 s hs
    apply Prg.All.imp _ _ (hm h1)
    intro res2 hsr
    have := hsr.owned s hs
    unfold checkMutation
    split
    · rfl
    · split
      · rfl
      · split
        · rename_i hc; exact absurd this hc.2
        · rfl
  have hin : ∀ h0 : H P, h0.rx = h.rx → inReaction h0 = true := by
    intro h0 he; unfold inReaction; rw [he]; exact hrx
  have hp := keeps_proxify E v
  cases raw with
  | true =>
    simp only [stateVar, ↓reduceIte, M.bind_eq, M.bind, M.pureStd_app, Prg.bind_ret, M.getH, M.newSrc,
      Prg.All]
    rw [hin h rfl]
    simpa using hown _ h.nsrc (by simp)
  | false =>
    simp only [stateVar, Bool.false_eq_true, ↓reduceIte, M.bind_eq, M.bind]
    apply Prg.All.bind _ _ (hp h)
    intro res hs
    cases res with
    | ok pv h1 =>
      simp only [M.getH, M.newSrc, Prg.bind, Prg.All]
      rw [hin h1 hs.rx]
      simpa using hown _ h1.nsrc (by simp)
    | err e h1 => trivial

/-! ### `untrack` -/

/-- **Writes inside `untrack` in a derived or a block effect (state.unsafe-mutation.untrack).**
  Inside `untrack`, CheckMutation passes in a derived and in a block effect, whatever the source,
  so assigning a state variable there is performed: its program is a look at the source followed,
  unless the value is the initial value of a source that the machine has not written, by a Set of
  that source and nothing else. -/
theorem untrack_write (E : Env P) (h : H P) (s : Nat) (v : XJ P) (k : RK)
    (hrx : h.rx = some k) (hk : k = .derived ∨ k = .block) (hs : s < h.nsrc) :
    ∀ (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P),
      (∃ h', ((untrack (setVar E s true v) h).exec eq σ).1 = .ok () h') ∧
      Prg.Act.written ((untrack (setVar E s true v) h).exec eq σ).2.1 =
        (if σ s = .unset ∧ M.resolve { h with untrack := true } s (σ s) = .js v then [] else [s]) := by
  intro eq σ
  have hne : k ≠ .eager := by rcases hk with hk | hk <;> rw [hk] <;> decide
  have hcm : checkMutation s { h with untrack := true } = .ret (.ok () { h with untrack := true }) := by
    simp [checkMutation, hrx, hne]
  simp only [untrack, setVar, M.bind_eq, M.bind, hcm, Prg.bind, ↓reduceIte, M.pureStd_app, M.setS]
  simp only [Prg.exec]
  split
  · rename_i hc
    have hc' : ¬ (σ s = .unset ∧ M.resolve { h with untrack := true } s (σ s) = .js v) := hc.2
    simp [Prg.exec, Prg.bind, Prg.Act.written, hc']
  · rename_i hc
    have hc' : σ s = .unset ∧ M.resolve { h with untrack := true } s (σ s) = .js v := by
      exact Classical.byContradiction (fun hn => hc ⟨hs, hn⟩)
    have h2 : M.resolve { h with untrack := true } s .unset = .js v := by rw [← hc'.1]; exact hc'.2
    simp only [Prg.exec, Prg.bind, Prg.Act.written, hc', and_self, ↓reduceIte]
    refine ⟨⟨_, rfl⟩, ?_⟩
    simp [h2]

/-- **`untrack` does not exempt eager effects (state.unsafe-mutation.eager).** In an eager effect
  (the argument of `$state.eager`, the callback of `$inspect(...).with`), assigning state that the
  run did not create throws `state_unsafe_mutation` also inside `untrack`, and does nothing else. -/
theorem untrack_eager_unsafe (E : Env P) (h : H P) (s : Nat) (raw : Bool) (v : XJ P)
    (hrx : h.rx = some .eager) (ho : s ∉ h.owned) :
    untrack (setVar E s raw v) h = .ret (.err (.rt "state_unsafe_mutation") h) := by
  have hg : Guarded { h with untrack := true } := ⟨.eager, hrx, Or.inr (Or.inr rfl), Or.inr rfl⟩
  simp only [untrack, unsafe_var E { h with untrack := true } s raw v hg ho, Prg.bind]
  cases h; rfl

/-! ### On the machine -/

/-- **Theorem U (unsafe mutations on the machine).** A run of an effect of the machine whose
  function is a reaction of kind derived, block or eager (`react k body`) and whose body starts by
  assigning a property of a proxy that existed when the run started throws `state_unsafe_mutation`
  without any other effect: the run completes abruptly (step 8 of sec-updatereaction: `exc`, and
  the effect is among the failed runs), records no dependency, and every source other than the
  memory cell keeps its value (state.unsafe-mutation.proxy, state.unsafe-mutation.template,
  state.unsafe-mutation.eager, sec-runeffect, sec-handleerror). The kind is the ActiveReaction of
  the memory: with `k = .derived`, the run is still an effect of the machine whose function runs as
  a derived would (a derived of the machine is `rder`, see `derived_unsafe_value`); async reactions
  (step 4 of sec-checkmutation) have no kind in `RK`. -/
theorem react_unsafe_run (E : Env P) (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK)
    (hk : k = .derived ∨ k = .block ∨ k = .eager) (i : Nat) (key : PKey) (v : XJ P)
    (f : Unit → M P Unit)
    (hge : g.eff e = react k (M.bind (proxySet E i key v) f)) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (r : PR P) (hr : prxAt h i = some r) :
    (runEff g e st).exc = true ∧ e ∈ (runEff g e st).failed ∧ sigs ((runEff g e st).effDeps e) = [] ∧
      ∀ s, s ≠ cell → (runEff g e st).src.val s = st.src.val s := by
  have hr' : prxAt (startRun k h) i = some r := hr
  have hbody : M.bind (proxySet E i key v) f (startRun k h) =
      .ret (.err (.rt "state_unsafe_mutation") (startRun k h)) := by
    simp only [M.bind, unsafe_set E (startRun k h) i r key v hr' (startRun_guarded h k hk)
      (by simp [startRun]), Prg.bind]
  have hdeps := react_run_deps g hv e k _ hge st h hm
  rw [hbody] at hdeps
  have hexec : execEff g e (g.eff e) [] [] (runStart e st) =
      execEff g e (finish (.err (.rt "state_unsafe_mutation") (startRun k h))) [] [] (runStart e st) := by
    rw [hge]
    simp only [react, execEff, getU]
    have : (runStart e st).src.val cell = .mem h := hm
    rw [this]
    dsimp only
    rw [hbody]
    rfl
  have hexc : (execEff g e (g.eff e) [] [] (runStart e st)).1.exc = true := by
    rw [hexec]; simp [finish, execEff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold runEff; simp only [hexc, ↓reduceIte]; simp [commitAbrupt, hexc]
  · unfold runEff; simp only [hexc, ↓reduceIte]; simp [commitAbrupt]
  · rw [hdeps]; simp [Prg.exec, Prg.Act.tracked, addSigs]
  · intro s hs
    rw [runEff_src, hexec]
    simp only [finish, execEff, setBy_src, set_src_val_eq]
    split
    · rfl
    · rw [fset_ne _ _ hs]; rfl

end SvelteReactivity.StateExt
