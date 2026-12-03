/-
  Annex D.1, chapters 04 and 06 on the machine (sec-annex-d-lean-rows-04-06): what a mutating method
  of `Array.prototype` returns when a derived, a block effect or an eager effect calls it on an array
  state proxy that the run did not create.

  Theorem AM (`Rows46Array.lean`) says that such a call performs no Set. This file says how the run
  ends: it throws `state_unsafe_mutation` (sec-checkmutation) exactly when the transcription of
  ECMA-262 reaches a [[Set]] or a [[Delete]] of the proxy, and it completes normally otherwise, with
  every source unchanged in both cases. The decision is a function of the method and the length
  (`AMeth.throws`), proved for every length (`ameth_result`), and the generated tests take their
  expected results from the `#guard` lines at the end of this file.

  The reads of the method (`length`, [[HasProperty]] and [[Get]] of indices) are assumed to complete
  normally from every memory of the same run (`ReadsOk`: the array has the length `n` and no holes
  below it). This is a hypothesis about the array, not proved from the target: a getter of the target
  that throws would end the run earlier, with its own exception.

  Clause references: sec-checkmutation, sec-state-unsafe-mutation, sec-stateproxyset,
  sec-stateproxydelete, sec-stateproxyget, sec-stateproxyhas, sec-updatereaction,
  state.unsafe-mutation.proxy, state.unsafe-mutation.template, state.unsafe-mutation.eager,
  derived.unsafe-mutation.
-/
import SvelteReactivity.Rows46Array

namespace SvelteReactivity.StateExt.Rows46

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- The exception of CheckMutation for a source that the run did not create (sec-checkmutation,
  state.unsafe-mutation.proxy). -/
def unsafeErr : Err := .rt "state_unsafe_mutation"

/-! ### How a run ends -/

/-- The memories of a run that started from `h0` in which the proxy `i` is locked
  (sec-checkmutation, sec-updatereaction). -/
def Ctx (i : Nat) (h0 h : H P) : Prop := Locked i h ∧ SameRun h0 h

/-- From every such memory, the operation throws `state_unsafe_mutation` and changes no source
  (sec-checkmutation). -/
def Thr {α : Type} (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (i : Nat) (h0 : H P) (m : M P α) :
    Prop :=
  ∀ h, Ctx i h0 h → ∃ h', ((m h).exec eq σ).1 = .err unsafeErr h' ∧ ((m h).exec eq σ).2.2 = σ

/-- From every such memory, the operation completes normally with a result satisfying `Q`, in a
  memory of the same run, and changes no source (sec-reactivity-error-operations). -/
def Fin {α : Type} (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (i : Nat) (h0 : H P) (Q : α → Prop)
    (m : M P α) : Prop :=
  ∀ h, Ctx i h0 h → ∃ a h', ((m h).exec eq σ).1 = .ok a h' ∧ Q a ∧ Ctx i h0 h' ∧ ((m h).exec eq σ).2.2 = σ

/-- From every such memory, one or the other (sec-checkmutation). -/
def Sf {α : Type} (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (i : Nat) (h0 : H P) (m : M P α) :
    Prop :=
  ∀ h, Ctx i h0 h → (∃ h', ((m h).exec eq σ).1 = .err unsafeErr h' ∧ ((m h).exec eq σ).2.2 = σ) ∨
    (∃ a h', ((m h).exec eq σ).1 = .ok a h' ∧ Ctx i h0 h' ∧ ((m h).exec eq σ).2.2 = σ)

/-- The reads of the array complete normally from every memory of the run (sec-stateproxyget,
  sec-stateproxyhas): `length` gives `n`, every [[Get]] of a key completes, and every [[HasProperty]]
  of an index completes, with true below `n` (no holes). A hypothesis about the array. -/
structure ReadsOk (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (i : Nat) (h0 : H P)
    (n : Nat) : Prop where
  len : ∀ h, SameRun h0 h → ∃ h', ((aLen E (.prx i) h).exec eq σ).1 = .ok n h'
  get : ∀ h, SameRun h0 h → ∀ k, ∃ v h', ((vGet E (.prx i) k h).exec eq σ).1 = .ok v h'
  has : ∀ h, SameRun h0 h → ∀ j, ∃ b h', ((vHas E (.prx i) (.idx j) h).exec eq σ).1 = .ok b h' ∧
    (j < n → b = true)

/-- A sequence whose first operation throws (sec-reactivity-error-operations). -/
theorem exec_bindM_err {α β : Type} (m : M P α) (f : α → M P β) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) (e : Err) (h' : H P) (h1 : ((m h).exec eq σ).1 = .err e h')
    (h2 : ((m h).exec eq σ).2.2 = σ) :
    ((M.bind m f h).exec eq σ).1 = .err e h' ∧ ((M.bind m f h).exec eq σ).2.2 = σ := by
  unfold M.bind
  rw [Prg.exec_bind]
  generalize hq : (m h).exec eq σ = q at h1 h2
  obtain ⟨res, acts, σ1⟩ := q
  simp only at h1 h2
  subst h1; subst h2
  exact ⟨rfl, rfl⟩

/-- A sequence whose first operation completes without changing a source
  (sec-reactivity-error-operations). -/
theorem exec_bindM_ok {α β : Type} (m : M P α) (f : α → M P β) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) (a : α) (h' : H P) (h1 : ((m h).exec eq σ).1 = .ok a h')
    (h2 : ((m h).exec eq σ).2.2 = σ) :
    ((M.bind m f h).exec eq σ).1 = ((f a h').exec eq σ).1 ∧
      ((M.bind m f h).exec eq σ).2.2 = ((f a h').exec eq σ).2.2 := by
  unfold M.bind
  rw [Prg.exec_bind]
  generalize hq : (m h).exec eq σ = q at h1 h2
  obtain ⟨res, acts, σ1⟩ := q
  simp only at h1 h2
  subst h1; subst h2
  exact ⟨rfl, rfl⟩

section results
variable {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {i : Nat} {h0 : H P}

theorem Thr.sf {α : Type} {m : M P α} (hm : Thr eq σ i h0 m) : Sf eq σ i h0 m :=
  fun h hc => Or.inl (hm h hc)

theorem Fin.sf {α : Type} {Q : α → Prop} {m : M P α} (hm : Fin eq σ i h0 Q m) : Sf eq σ i h0 m :=
  fun h hc => by
    obtain ⟨a, h', e1, _, hc', e2⟩ := hm h hc
    exact Or.inr ⟨a, h', e1, hc', e2⟩

theorem Fin.mono {α : Type} {Q R : α → Prop} {m : M P α} (hqr : ∀ a, Q a → R a) (hm : Fin eq σ i h0 Q m) :
    Fin eq σ i h0 R m := fun h hc => by
  obtain ⟨a, h', e1, hq, hc', e2⟩ := hm h hc
  exact ⟨a, h', e1, hqr a hq, hc', e2⟩

theorem fin_pure {α : Type} (a : α) : Fin eq σ i h0 (fun x => x = a) (M.pure a : M P α) :=
  fun h hc => ⟨a, h, rfl, rfl, hc, rfl⟩

theorem fin_pureT {α : Type} (a : α) : Fin eq σ i h0 (fun _ => True) (M.pure a : M P α) :=
  Fin.mono (fun _ _ => trivial) (fin_pure a)

theorem thr_bind {α β : Type} {m : M P α} {f : α → M P β} (hm : Thr eq σ i h0 m) :
    Thr eq σ i h0 (M.bind m f) := fun h hc => by
  obtain ⟨h', e1, e2⟩ := hm h hc
  exact ⟨h', exec_bindM_err m f eq σ h unsafeErr h' e1 e2⟩

theorem fin_bind_thr {α β : Type} {Q : α → Prop} {m : M P α} {f : α → M P β} (hm : Fin eq σ i h0 Q m)
    (hf : ∀ a, Q a → Thr eq σ i h0 (f a)) : Thr eq σ i h0 (M.bind m f) := fun h hc => by
  obtain ⟨a, h', e1, hq, hc', e2⟩ := hm h hc
  obtain ⟨b1, b2⟩ := exec_bindM_ok m f eq σ h a h' e1 e2
  obtain ⟨h'', t1, t2⟩ := hf a hq h' hc'
  exact ⟨h'', b1.trans t1, b2.trans t2⟩

theorem fin_bind_fin {α β : Type} {Q : α → Prop} {R : β → Prop} {m : M P α} {f : α → M P β}
    (hm : Fin eq σ i h0 Q m) (hf : ∀ a, Q a → Fin eq σ i h0 R (f a)) : Fin eq σ i h0 R (M.bind m f) :=
  fun h hc => by
    obtain ⟨a, h', e1, hq, hc', e2⟩ := hm h hc
    obtain ⟨b1, b2⟩ := exec_bindM_ok m f eq σ h a h' e1 e2
    obtain ⟨c, h'', t1, hr, hc'', t2⟩ := hf a hq h' hc'
    exact ⟨c, h'', b1.trans t1, hr, hc'', b2.trans t2⟩

theorem sf_bind_thr {α β : Type} {m : M P α} {f : α → M P β} (hm : Sf eq σ i h0 m)
    (hf : ∀ a, Thr eq σ i h0 (f a)) : Thr eq σ i h0 (M.bind m f) := fun h hc => by
  rcases hm h hc with ⟨h', e1, e2⟩ | ⟨a, h', e1, hc', e2⟩
  · exact ⟨h', exec_bindM_err m f eq σ h unsafeErr h' e1 e2⟩
  · obtain ⟨b1, b2⟩ := exec_bindM_ok m f eq σ h a h' e1 e2
    obtain ⟨h'', t1, t2⟩ := hf a h' hc'
    exact ⟨h'', b1.trans t1, b2.trans t2⟩

theorem sf_bind_sf {α β : Type} {m : M P α} {f : α → M P β} (hm : Sf eq σ i h0 m)
    (hf : ∀ a, Sf eq σ i h0 (f a)) : Sf eq σ i h0 (M.bind m f) := fun h hc => by
  rcases hm h hc with ⟨h', e1, e2⟩ | ⟨a, h', e1, hc', e2⟩
  · exact Or.inl ⟨h', exec_bindM_err m f eq σ h unsafeErr h' e1 e2⟩
  · obtain ⟨b1, b2⟩ := exec_bindM_ok m f eq σ h a h' e1 e2
    rcases hf a h' hc' with ⟨h'', t1, t2⟩ | ⟨c, h'', t1, hc'', t2⟩
    · exact Or.inl ⟨h'', b1.trans t1, b2.trans t2⟩
    · exact Or.inr ⟨c, h'', b1.trans t1, hc'', b2.trans t2⟩

/-- A loop whose steps each throw or complete (the `Repeat` steps of ECMA-262 23.1.3). -/
theorem sf_forL {f : Nat → M P Unit} (hf : ∀ k, Sf eq σ i h0 (f k)) :
    ∀ ns, Sf eq σ i h0 (forL f ns)
  | [] => (fin_pure ()).sf
  | k :: ks => sf_bind_sf (hf k) (fun _ => sf_forL hf ks)

/-- A loop over a non-empty list whose steps throw throws at its first step. -/
theorem thr_forL {f : Nat → M P Unit} {ns : List Nat} (hf : ∀ k ∈ ns, Thr eq σ i h0 (f k))
    (hne : ns ≠ []) : Thr eq σ i h0 (forL f ns) := by
  cases ns with
  | nil => exact absurd rfl hne
  | cons k ks => exact thr_bind (hf k List.mem_cons_self)

/-- An operation that is `LockSafe` and completes from every memory of the run keeps the run and
  changes no source (sec-checkmutation, sec-set). -/
theorem fin_of_lockSafe {α : Type} {Q : α → Prop} {m : M P α} (hm : LockSafe i m)
    (hok : ∀ h, SameRun h0 h → ∃ a h', ((m h).exec eq σ).1 = .ok a h' ∧ Q a) : Fin eq σ i h0 Q m :=
  fun h hc => by
    obtain ⟨hl, hs⟩ := hc
    obtain ⟨a, h', e1, hq⟩ := hok h hs
    have hkp := Prg.All.exec eq σ _ (hm.1 h)
    have hns := (Prg.NoSet.exec eq σ _ (hm.2 h hl)).1
    rw [e1] at hkp
    exact ⟨a, h', e1, hq, ⟨hl.same hkp, hs.trans hkp⟩, hns⟩

/-- [[Set]] of the locked proxy throws (state.unsafe-mutation.proxy). -/
theorem thr_vSet (E : Env P) (k : PKey) (x : XJ P) : Thr eq σ i h0 (vSet E (.prx i) k x) := by
  intro h ⟨hl, _⟩
  obtain ⟨hg, r, hr, ho, _⟩ := hl
  have : vSet E (.prx i) k x = proxySet E i k x := rfl
  refine ⟨h, ?_⟩
  rw [this, unsafe_set E h i r k x hr hg ho]
  exact ⟨rfl, rfl⟩

/-- [[Delete]] of the locked proxy throws (state.unsafe-mutation.proxy). -/
theorem thr_vDelete (E : Env P) (k : PKey) : Thr eq σ i h0 (vDelete E (.prx i) k) := by
  intro h ⟨hl, _⟩
  obtain ⟨hg, r, hr, ho, _⟩ := hl
  have : vDelete E (.prx i) k = pdelete E i k := rfl
  refine ⟨h, ?_⟩
  rw [this, unsafe_delete E h i r k hr hg ho]
  exact ⟨rfl, rfl⟩

theorem thr_setLen (E : Env P) (m : Nat) : Thr eq σ i h0 (setLenA E (.prx i) m) := thr_vSet E _ _

section reads
variable {E : Env P} (hK : EnvKeeps E) (hN : EnvNoSet E) {n : Nat} (R : ReadsOk E eq σ i h0 n)
include hK hN R

theorem fin_aLen : Fin eq σ i h0 (fun a => a = n) (aLen E (.prx i)) :=
  fin_of_lockSafe (lockSafe_aLen hK hN i _) (fun h hs => by
    obtain ⟨h', e⟩ := R.len h hs
    exact ⟨n, h', e, rfl⟩)

theorem fin_vGet (k : PKey) : Fin eq σ i h0 (fun _ => True) (vGet E (.prx i) k) :=
  fin_of_lockSafe (lockSafe_vGet hK hN i _ _) (fun h hs => by
    obtain ⟨v, h', e⟩ := R.get h hs k
    exact ⟨v, h', e, trivial⟩)

theorem fin_vHas (j : Nat) : Fin eq σ i h0 (fun b => j < n → b = true) (vHas E (.prx i) (.idx j)) :=
  fin_of_lockSafe (lockSafe_vHas hK hN i _ _) (fun h hs => R.has h hs j)

/-- The move of an element always writes: [[Set]] if `from` is present, [[Delete]] otherwise. -/
theorem thr_moveA (fr to : Nat) : Thr eq σ i h0 (moveA E (.prx i) fr to) := by
  unfold moveA
  refine fin_bind_thr (fin_vHas hK hN R fr) (fun b _ => ?_)
  split
  · exact fin_bind_thr (fin_vGet hK hN R _) (fun x _ => thr_vSet E _ x)
  · exact thr_vDelete E _

theorem sf_getsA : ∀ ks, Sf eq σ i h0 (getsA E (.prx i) ks)
  | [] => (fin_pure _).sf
  | k :: ks => sf_bind_sf (fin_vHas hK hN R k).sf (fun b => sf_bind_sf
      (by split; exact (fin_vGet hK hN R _).sf; exact (fin_pure _).sf)
      (fun x => sf_bind_sf (sf_getsA ks) (fun rest => (fin_pure _).sf)))

/-! ### Each method -/

theorem fill_thr (v : XJ P) (hn : 0 < n) : Thr eq σ i h0 (fillA E (.prx i) v) := by
  unfold fillA
  refine fin_bind_thr (fin_aLen hK hN R) (fun a ha => ?_)
  cases ha
  exact thr_forL (fun k _ => thr_vSet E _ v) (by rw [Ne, List.range_eq_nil]; omega)

theorem fill_fin (v : XJ P) (hn : n = 0) : Fin eq σ i h0 (fun _ => True) (fillA E (.prx i) v) := by
  unfold fillA
  refine fin_bind_fin (fin_aLen hK hN R) (fun a ha => ?_)
  cases ha; subst hn
  exact fin_pureT ()

theorem reverse_thr (hn : 2 ≤ n) : Thr eq σ i h0 (reverseA E (.prx i)) := by
  unfold reverseA
  refine fin_bind_thr (fin_aLen hK hN R) (fun a ha => ?_)
  cases ha
  refine thr_forL (fun lo hlo => ?_) (by rw [Ne, List.range_eq_nil]; omega)
  have hlo' := List.mem_range.mp hlo
  unfold revStep
  refine fin_bind_thr (fin_vHas hK hN R lo) (fun le hle => ?_)
  have hle' := hle (by omega)
  subst hle'
  refine fin_bind_thr (Q := fun _ => True) (by simpa using fin_vGet hK hN R _) (fun lv _ => ?_)
  refine fin_bind_thr (fin_vHas hK hN R (n - 1 - lo)) (fun ue hue => ?_)
  have hue' := hue (by omega)
  subst hue'
  refine fin_bind_thr (Q := fun _ => True) (by simpa using fin_vGet hK hN R _) (fun uv _ => ?_)
  simp only [Bool.and_self, ↓reduceIte]
  exact thr_bind (thr_vSet E _ _)

theorem reverse_fin (hn : n < 2) : Fin eq σ i h0 (fun _ => True) (reverseA E (.prx i)) := by
  unfold reverseA
  refine fin_bind_fin (fin_aLen hK hN R) (fun a ha => ?_)
  cases ha
  have : n / 2 = 0 := by omega
  rw [this]
  exact fin_pureT ()

theorem shift_thr : Thr eq σ i h0 (shiftA E (.prx i)) := by
  unfold shiftA
  refine fin_bind_thr (fin_aLen hK hN R) (fun a _ => ?_)
  split
  · exact thr_bind (thr_setLen E 0)
  · refine fin_bind_thr (fin_vGet hK hN R _) (fun first _ => ?_)
    refine sf_bind_thr (sf_forL (fun k => (thr_moveA hK hN R k (k - 1)).sf) _) (fun _ => ?_)
    exact thr_bind (thr_vDelete E _)

theorem unshift_thr (items : List (XJ P)) : Thr eq σ i h0 (unshiftA E (.prx i) items) := by
  unfold unshiftA
  refine fin_bind_thr (fin_aLen hK hN R) (fun a _ => ?_)
  refine sf_bind_thr ?_ (fun _ => ?_)
  · split
    · exact (fin_pure ()).sf
    · exact sf_forL (fun k => (thr_moveA hK hN R _ _).sf) _
  · refine sf_bind_thr (sf_forL (fun j => (thr_vSet E _ _).sf) _) (fun _ => ?_)
    exact thr_bind (thr_setLen E _)

theorem push_thr (items : List (XJ P)) : Thr eq σ i h0 (pushA E (.prx i) items) := by
  unfold pushA
  refine fin_bind_thr (fin_aLen hK hN R) (fun a _ => ?_)
  refine sf_bind_thr (sf_forL (fun j => (thr_vSet E _ _).sf) _) (fun _ => ?_)
  exact thr_bind (thr_setLen E _)

theorem pop_thr : Thr eq σ i h0 (popA E (.prx i)) := by
  unfold popA
  refine fin_bind_thr (fin_aLen hK hN R) (fun a _ => ?_)
  split
  · exact thr_bind (thr_setLen E 0)
  · refine fin_bind_thr (fin_vGet hK hN R _) (fun x _ => ?_)
    exact thr_bind (thr_vDelete E _)

theorem splice_thr (start del : Nat) (items : List (XJ P)) :
    Thr eq σ i h0 (spliceA E (.prx i) start del items) := by
  unfold spliceA
  refine fin_bind_thr (fin_aLen hK hN R) (fun a _ => ?_)
  dsimp only
  refine sf_bind_thr (sf_getsA hK hN R _) (fun removed => ?_)
  refine sf_bind_thr ?_ (fun _ => ?_)
  · split
    · exact sf_bind_sf (sf_forL (fun k => (thr_moveA hK hN R _ _).sf) _)
        (fun _ => sf_forL (fun k => (thr_vDelete E _).sf) _)
    · split
      · exact sf_forL (fun k => (thr_moveA hK hN R _ _).sf) _
      · exact (fin_pure ()).sf
  · refine sf_bind_thr (sf_forL (fun j => (thr_vSet E _ _).sf) _) (fun _ => ?_)
    exact thr_bind (thr_setLen E _)

theorem copyWithin_thr (target start : Nat) (fin : Option Nat)
    (hc : 0 < min (min (fin.getD n) n - min start n) (n - min target n)) :
    Thr eq σ i h0 (copyWithinA E (.prx i) target start fin) := by
  unfold copyWithinA
  refine fin_bind_thr (fin_aLen hK hN R) (fun a ha => ?_)
  cases ha
  dsimp only
  refine thr_forL (fun k _ => thr_moveA hK hN R _ _) ?_
  split <;> simp only [ne_eq, List.reverse_eq_nil_iff, List.range_eq_nil] <;> omega

theorem copyWithin_fin (target start : Nat) (fin : Option Nat)
    (hc : min (min (fin.getD n) n - min start n) (n - min target n) = 0) :
    Fin eq σ i h0 (fun _ => True) (copyWithinA E (.prx i) target start fin) := by
  unfold copyWithinA
  refine fin_bind_fin (fin_aLen hK hN R) (fun a ha => ?_)
  cases ha
  dsimp only
  rw [hc]
  split <;> exact fin_pureT ()

end reads
end results

/-! ### The calls of the generated tests -/

/-- The calls that the generated tests make (sec-annex-d-lean-rows-04-06): `fill(0)`, `reverse()`,
  `shift()`, `unshift()`, `unshift(9)`, `push()`, `push(4)`, `pop()`, `splice(0, 0, 9)`,
  `splice(0, 1)` and `copyWithin(0, 1)` (state.unsafe-mutation.proxy). -/
inductive AMeth where
  | fill
  | reverse
  | shift
  | unshiftNone
  | unshift
  | pushNone
  | push
  | pop
  | spliceInsert
  | spliceRemove
  | copyWithin
  deriving DecidableEq, Repr

/-- The program of each call, its result discarded (ECMA-262 23.1.3, state.unsafe-mutation.proxy). -/
def AMeth.prog (E : Env P) (o : XJ P) : AMeth → M P Unit
  | .fill => fillA E o (.prim (E.O.ofNat 0))
  | .reverse => reverseA E o
  | .shift => M.bind (shiftA E o) (fun _ => M.pure ())
  | .unshiftNone => M.bind (unshiftA E o []) (fun _ => M.pure ())
  | .unshift => M.bind (unshiftA E o [.prim (E.O.ofNat 9)]) (fun _ => M.pure ())
  | .pushNone => M.bind (pushA E o []) (fun _ => M.pure ())
  | .push => M.bind (pushA E o [.prim (E.O.ofNat 4)]) (fun _ => M.pure ())
  | .pop => M.bind (popA E o) (fun _ => M.pure ())
  | .spliceInsert => M.bind (spliceA E o 0 0 [.prim (E.O.ofNat 9)]) (fun _ => M.pure ())
  | .spliceRemove => M.bind (spliceA E o 0 1 []) (fun _ => M.pure ())
  | .copyWithin => copyWithinA E o 0 1 none

/-- Whether the call, on an array of length `n` without holes, reaches a [[Set]] or [[Delete]] of
  the array (ECMA-262 23.1.3): `fill` from length 1, `reverse` and `copyWithin(0, 1)` from length 2,
  every other call always (they all set `length` in the end) (state.unsafe-mutation.proxy). -/
def AMeth.throws : AMeth → Nat → Bool
  | .fill, n => decide (0 < n)
  | .reverse, n => decide (2 ≤ n)
  | .copyWithin, n => decide (2 ≤ n)
  | _, _ => true

/-- **How the call ends (state.unsafe-mutation.proxy, derived.unsafe-mutation,
  state.unsafe-mutation.template, state.unsafe-mutation.eager).** From a memory of a derived, a
  block effect or an eager effect in which the array state proxy `i` is locked, whose reads complete
  with length `n` (`ReadsOk`), each call throws `state_unsafe_mutation` when `AMeth.throws` says it
  reaches a write and completes normally otherwise, changing no source in both cases. -/
theorem ameth_result {E : Env P} (hK : EnvKeeps E) (hN : EnvNoSet E) {eq : Nat → SV P → SV P → Bool}
    {σ : Nat → SV P} {i : Nat} {h0 : H P} {n : Nat} (R : ReadsOk E eq σ i h0 n) (m : AMeth) :
    (m.throws n = true → Thr eq σ i h0 (m.prog E (.prx i))) ∧
      (m.throws n = false → Fin eq σ i h0 (fun _ => True) (m.prog E (.prx i))) := by
  cases m with
  | fill =>
    refine ⟨fun ht => fill_thr hK hN R _ (by simpa [AMeth.throws] using ht),
      fun ht => fill_fin hK hN R _ (by simp [AMeth.throws] at ht; omega)⟩
  | reverse =>
    refine ⟨fun ht => reverse_thr hK hN R (by simpa [AMeth.throws] using ht),
      fun ht => reverse_fin hK hN R (by simp [AMeth.throws] at ht; omega)⟩
  | copyWithin =>
    refine ⟨fun ht => copyWithin_thr hK hN R _ _ _ ?_, fun ht => copyWithin_fin hK hN R _ _ _ ?_⟩
    · simp [AMeth.throws] at ht; simp only [Option.getD_none, Nat.min_self]; omega
    · simp [AMeth.throws] at ht; simp only [Option.getD_none, Nat.min_self]; omega
  | shift => exact ⟨fun _ => thr_bind (shift_thr hK hN R), fun ht => by simp [AMeth.throws] at ht⟩
  | unshiftNone => exact ⟨fun _ => thr_bind (unshift_thr hK hN R _), fun ht => by simp [AMeth.throws] at ht⟩
  | unshift => exact ⟨fun _ => thr_bind (unshift_thr hK hN R _), fun ht => by simp [AMeth.throws] at ht⟩
  | pushNone => exact ⟨fun _ => thr_bind (push_thr hK hN R _), fun ht => by simp [AMeth.throws] at ht⟩
  | push => exact ⟨fun _ => thr_bind (push_thr hK hN R _), fun ht => by simp [AMeth.throws] at ht⟩
  | pop => exact ⟨fun _ => thr_bind (pop_thr hK hN R), fun ht => by simp [AMeth.throws] at ht⟩
  | spliceInsert => exact ⟨fun _ => thr_bind (splice_thr hK hN R _ _ _), fun ht => by simp [AMeth.throws] at ht⟩
  | spliceRemove => exact ⟨fun _ => thr_bind (splice_thr hK hN R _ _ _), fun ht => by simp [AMeth.throws] at ht⟩

/-- **The run of the reaction, in every reachable state (Theorem AM, how it ends;
  state.unsafe-mutation.proxy, derived.unsafe-mutation).** In every state that programs reach with
  teardowns, let a derived, a block effect or an eager effect call one of the calls on an array state
  proxy of the memory. From the memory at the start of its run (step 3 of sec-updatereaction), with
  the values of the sources of the state (which RunEffect does not change before the body runs), the
  body throws `state_unsafe_mutation` exactly when `AMeth.throws` says so and completes normally
  otherwise, and leaves every source as it was. -/
theorem treach_ameth_result {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hK : EnvKeeps E) (hN : EnvNoSet E) {st : St (SV P)} (hreach : TReach E n0 g st) (k : RK)
    (hk : k = .derived ∨ k = .block ∨ k = .eager) {h : H P} (hm : st.src.val cell = .mem h)
    (i : Nat) (r : PR P) (hr : prxAt h i = some r) (n : Nat)
    (R : ReadsOk E g.srcEquals st.src.val i (startRun k h) n) (m : AMeth) :
    (m.throws n = true → ∃ h', ((m.prog E (.prx i) (startRun k h)).exec g.srcEquals st.src.val).1 =
        .err unsafeErr h') ∧
      (m.throws n = false → ∃ h', ((m.prog E (.prx i) (startRun k h)).exec g.srcEquals st.src.val).1 =
        .ok () h') ∧
      ((m.prog E (.prx i) (startRun k h)).exec g.srcEquals st.src.val).2.2 = st.src.val := by
  obtain ⟨⟨h1, hm1, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm1; cases hm1
  have hlt := (hw.srcs _ (allSrcs_mem (show h.prx[i]? = some r from hr)).1).2
  have hc : Ctx i (startRun k h) (startRun k h) :=
    ⟨⟨startRun_guarded h k hk, r, hr, List.not_mem_nil, hlt⟩, SameRun.refl _⟩
  obtain ⟨hT, hF⟩ := ameth_result hK hN R m
  cases ht : m.throws n
  · obtain ⟨u, h', e1, _, _, e2⟩ := hF ht _ hc
    exact ⟨fun h => by simp at h, fun _ => ⟨h', e1⟩, e2⟩
  · obtain ⟨h', e1, e2⟩ := hT ht _ hc
    exact ⟨fun _ => ⟨h', e1⟩, fun h => by simp at h, e2⟩

/-! ### The expected results of the generated tests

`tools/gen-lean-rows46-tests.js` reads these lines: for an empty array, `[1, 2]` and `[1, 2, 3]`,
whether the call throws (`ameth_result`, `treach_ameth_result`). -/

#guard AMeth.throws .fill 0 = false
#guard AMeth.throws .fill 3 = true
#guard AMeth.throws .reverse 0 = false
#guard AMeth.throws .reverse 2 = true
#guard AMeth.throws .reverse 3 = true
#guard AMeth.throws .shift 0 = true
#guard AMeth.throws .shift 3 = true
#guard AMeth.throws .unshiftNone 0 = true
#guard AMeth.throws .unshiftNone 3 = true
#guard AMeth.throws .unshift 0 = true
#guard AMeth.throws .unshift 3 = true
#guard AMeth.throws .pushNone 0 = true
#guard AMeth.throws .pushNone 3 = true
#guard AMeth.throws .push 0 = true
#guard AMeth.throws .push 3 = true
#guard AMeth.throws .pop 0 = true
#guard AMeth.throws .pop 3 = true
#guard AMeth.throws .spliceInsert 0 = true
#guard AMeth.throws .spliceInsert 3 = true
#guard AMeth.throws .spliceRemove 0 = true
#guard AMeth.throws .spliceRemove 3 = true
#guard AMeth.throws .copyWithin 0 = false
#guard AMeth.throws .copyWithin 3 = true

end SvelteReactivity.StateExt.Rows46
