/-
  Annex D.1, internal methods on the machine (sec-annex-d-lean-state-int): operations that respect
  Untracking.

  Get records a dependency only when Untracking is false (sec-get); `untrack(fn)` sets it for the
  run of `fn` and restores it afterwards (sec-untrack). `Quiet m` says that `m`, run with Untracking
  true, performs no tracked Get on any path and leaves Untracking true. It holds for Get, the looks,
  InternalSet, CreateSource, CheckMutation, the reads of state variables and the Get of a state
  proxy, it is closed under sequencing and `untrack`, and for user functions it is a hypothesis
  about the program (`EnvQuiet`), as `EnvGood` and `EnvKeeps` are. With it, the reads of code run
  inside `untrack` are never dependencies, whatever that code reads (`untrack_noGet`).

  Clause references: sec-get, sec-untrack, untrack.inv.untracked, sec-stateproxyget,
  sec-createsource, sec-internalset, sec-checkmutation.
-/
import SvelteReactivity.StateIntClone

namespace SvelteReactivity.StateExt

open M (getS peekS setS newSrc getH setH)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- An operation respects Untracking (sec-get, sec-untrack): run with Untracking true, it performs
  no tracked Get on any path, and Untracking is still true when it returns or throws. -/
def Quiet {α : Type} (m : M P α) : Prop :=
  ∀ h : H P, h.untrack = true → (m h).NoGet ∧ (m h).All (fun r => r.mem.untrack = true)

/-- A program without Get, followed on each result that satisfies `Q` by a program without Get, has
  no Get (sec-get). -/
theorem Prg.noGet_bind_all {S α β : Type} {Q : α → Prop} {f : α → Prg S β}
    (hf : ∀ a, Q a → (f a).NoGet) : ∀ (p : Prg S α), p.NoGet → p.All Q → (p.bind f).NoGet
  | .ret a, _, hq => hf a hq
  | .get _ _, hn, _ => hn.elim
  | .peek _ k, hn, hq => fun v => Prg.noGet_bind_all hf (k v) (hn v) (hq v)
  | .set _ _ k, hn, hq => Prg.noGet_bind_all hf k hn hq

namespace Quiet

theorem pure {α : Type} (a : α) : Quiet (M.pure a : M P α) := fun _ hu => ⟨trivial, hu⟩
theorem pure' {α : Type} (a : α) : Quiet (Pure.pure a : M P α) := fun _ hu => ⟨trivial, hu⟩
theorem throw {α : Type} (e : Err) : Quiet (M.throw e : M P α) := fun _ hu => ⟨trivial, hu⟩
theorem getH : Quiet (M.getH : M P (H P)) := fun _ hu => ⟨trivial, hu⟩

/-- Get with Untracking true is a look (step 2 of sec-get). -/
theorem getS (s : Nat) : Quiet (M.getS s : M P (SV P)) := by
  intro h hu
  simp only [M.getS, hu, true_or, ↓reduceIte]
  exact ⟨fun _ => trivial, fun _ => hu⟩

theorem peekS (s : Nat) : Quiet (M.peekS s : M P (SV P)) := fun _ hu => ⟨fun _ => trivial, fun _ => hu⟩

/-- InternalSet (sec-internalset) reads its source with a look. -/
theorem setS (s : Nat) (v : SV P) : Quiet (M.setS s v : M P Unit) := by
  intro h hu
  refine ⟨fun cur => ?_, fun cur => ?_⟩ <;> dsimp only <;> split <;> first | trivial | exact hu

/-- CreateSource (sec-createsource) reads nothing. -/
theorem newSrc (v : SV P) (own : Bool) : Quiet (M.newSrc v own : M P Nat) := fun _ hu => ⟨trivial, hu⟩

/-- CheckMutation (sec-checkmutation) reads nothing. -/
theorem checkMutation (s : Nat) : Quiet (checkMutation s : M P Unit) := by
  intro h hu
  unfold StateExt.checkMutation
  split <;> (try split) <;> (try split) <;> exact ⟨trivial, hu⟩

/-- Sequencing (sec-reactivity-error-operations). -/
theorem bind {α β : Type} {m : M P α} {f : α → M P β} (hm : Quiet m) (hf : ∀ a, Quiet (f a)) :
    Quiet (M.bind m f) := by
  intro h hu
  obtain ⟨hn, ha⟩ := hm h hu
  unfold M.bind
  refine ⟨Prg.noGet_bind_all (Q := fun r : Res P α => r.mem.untrack = true) (fun r hr => ?_) _ hn ha,
    Prg.All.bind (Q := fun r : Res P α => r.mem.untrack = true) (fun r hr => ?_) _ ha⟩
  · cases r with
    | ok a h' => exact (hf a h' hr).1
    | err e h' => trivial
  · cases r with
    | ok a h' => exact (hf a h' hr).2
    | err e h' => exact hr

theorem bind' {α β : Type} {m : M P α} {f : α → M P β} (hm : Quiet m) (hf : ∀ a, Quiet (f a)) :
    Quiet (m >>= f) := bind hm hf

/-- An operation that keeps the run (`Keeps`, so Untracking) and performs no Get is quiet
  (sec-get). -/
theorem ofKeeps {α : Type} {m : M P α} (hk : Keeps m) (hn : ∀ h : H P, (m h).NoGet) : Quiet m :=
  fun h hu => ⟨hn h, Prg.All.imp (fun r hr => hr.untrack.trans hu) _ (hk h)⟩

end Quiet

/-- **Code run inside `untrack` records no dependency (untrack.inv.untracked).** For every quiet
  operation, `untrack(fn)` performs no tracked Get on any path, whatever Untracking was before: the
  reads made by `fn` are never dependencies of the running reaction (sec-untrack, sec-get). -/
theorem Quiet.untrack_noGet {α : Type} {m : M P α} (hm : Quiet m) : NoGet (untrack m) := by
  intro h
  unfold untrack
  exact Prg.NoGet.bind (fun r => by cases r <;> trivial) _ (hm { h with untrack := true } rfl).1

/-- `untrack` is quiet when its function is (sec-untrack): it restores Untracking, which was true. -/
theorem Quiet.untracked {α : Type} {m : M P α} (hm : Quiet m) : Quiet (untrack m) := by
  intro h hu
  refine ⟨Quiet.untrack_noGet hm h, ?_⟩
  unfold untrack
  exact Prg.All.bind (Q := fun r : Res P α => r.mem.untrack = true)
    (fun r _ => by cases r <;> exact hu) _ (hm { h with untrack := true } rfl).2

/-- The user functions respect Untracking: a getter, a setter, the callback of `$inspect` or the
  label of `$inspect.trace` reads state only through the operations of the runtime, which do
  (sec-get). A hypothesis about the program, never an axiom. -/
structure EnvQuiet (E : Env P) : Prop where
  fns : ∀ f t args, Quiet (E.fns f t args)
  toPrim : ∀ v, Quiet (E.toPrim v)

section ops
variable (E : Env P)

/-- A read of a state variable (sec-state-variables) inside `untrack` is a look. -/
theorem quiet_getVar (s : Nat) : Quiet (getVar s : M P (XJ P)) :=
  Quiet.bind' (Quiet.getS s) (fun _ => Quiet.pure' _)

theorem quiet_addSource (i : Nat) (k : PKey) (s : Nat) : Quiet (addSource i k s : M P Unit) :=
  Quiet.ofKeeps (keeps_addSource i k s) (fun h => by rw [addSource_eq]; trivial)

theorem quiet_createProp (i : Nat) (k : PKey) (v : SV P) : Quiet (createProp i k v : M P Nat) := by
  intro h hu
  simp only [createProp]
  exact Quiet.bind (Quiet.newSrc _ _) (fun s => Quiet.bind (quiet_addSource i k s) (fun _ => Quiet.pure _)) h hu

theorem quiet_mkProxyO (own : Bool) (t : XJ P) (arr : Bool) : Quiet (mkProxyO E own t arr) := by
  refine Quiet.ofKeeps (keeps_mkProxyO E own t arr) (fun h => ?_)
  cases arr <;> simp [mkProxyO, pure, bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.NoGet]

theorem quiet_proxifyO (own : Bool) (v : XJ P) : Quiet (proxifyO E own v) := by
  intro h hu
  unfold proxifyO
  split
  · exact Quiet.pure _ h hu
  · split
    · exact quiet_mkProxyO E own v false h hu
    · exact quiet_mkProxyO E own v true h hu
    · exact Quiet.pure _ h hu

variable {E} (hQ : EnvQuiet E)
include hQ

theorem quiet_tGet (t : XJ P) (k : PKey) (recv : XJ P) : Quiet (tGet E t k recv) := by
  intro h hu
  have hc : ∀ d : Option (Desc P), Quiet (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact Quiet.pure _
    · exact Quiet.pure _
    · exact Quiet.pure _
    · exact hQ.fns _ _ _
  simp only [tGet]
  split
  · exact hc _ h hu
  · exact hc _ h hu

theorem quiet_initial (born : Nat) (t : XJ P) (k : PKey) (has : Bool) :
    Quiet (initial E born t k has) := by
  simp only [initial, M.bind_eq, M.pure_eq]
  split
  · exact Quiet.bind (quiet_tGet hQ _ _ _) (fun x => Quiet.bind
      (fun h hu => quiet_proxifyO E _ x h hu) (fun _ => Quiet.pure _))
  · exact Quiet.pure _

/-- **StateProxyGet inside `untrack` reads nothing (sec-stateproxyget, sec-get).** Reading a key of
  a state proxy with Untracking true, including the creation of its property source and the
  getters of the target, performs no tracked Get. -/
theorem quiet_pget (i : Nat) (k : PKey) : Quiet (pget E i k) := by
  intro h hu
  simp only [pget]
  split
  · exact Quiet.pure _ h hu
  · split
    · exact Quiet.bind (Quiet.getS _) (fun _ => Quiet.pure _) h hu
    · split
      · exact Quiet.bind (quiet_initial hQ _ _ _ _) (fun _ => Quiet.bind (quiet_createProp _ _ _)
          (fun _ => Quiet.bind (Quiet.getS _) (fun _ => Quiet.pure _))) h hu
      · exact quiet_tGet hQ _ _ _ h hu

/-- [[Get]] of any value inside `untrack` reads nothing (sec-stateproxyget). -/
theorem quiet_vGet (v : XJ P) (k : PKey) : Quiet (vGet E v k) := by
  unfold vGet
  split
  · exact quiet_pget hQ _ _
  · split
    · exact quiet_tGet hQ _ _ _
    · exact quiet_tGet hQ _ _ _
    · exact Quiet.pure' _

end ops

end SvelteReactivity.StateExt
