/-
  Annex D.10 (SvelteStdlib), area "r20": `readonly` over the store machine of `Store.lean` when the
  start function of the store sets values later, asynchronously (sec-store-readonly,
  sec-store-writable, sec-annex-d-stdlib-r20).

  `ELIntReadonly.lean` models the start function of a writable store as the values it passes to
  `set` synchronously while the store starts (`Kind.writable init start stop`). A start function
  may also keep the `set` it receives and call it later, from a timer or a promise (sec-store-writable:
  the start function is called with `set` and `update`; StoreSet, sec-storeset, does not check
  that the store is started). Such a later call is a StoreSet of the store made by the event loop,
  between the other actions of the program. Here a program is any interleaving of the actions of
  user code, which holds only readonly handles of the store (no `set` on it), and of those later
  calls, whose values are in a list `A` (the values the start function's closure passes to `set`
  after it returned). `readonly_async_mem`: in every reachable state the value of the store is its
  initial value, a value its start function sets synchronously, or a value in `A`, whatever the
  subscriptions, `get` calls, derived stores and the order of the later calls; and
  `readonly_objects_async` is the same for programs of calls on the objects that `readonly`
  returns.

  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-r20).
-/
import SvelteStdlib.ELIntReadonly

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace R20Readonly
open Store ELIntReadonly

variable {V : Type} [Inhabited V]

/-- Every `set` on `s0` of a list of actions passes a value of `A`: the later calls of the `set`
    that the start function of `s0` received (sec-store-writable), with the values its closure
    passes. -/
def SetsIn (s0 : Nat) (A : List V) (as : List (Act V)) : Prop := ∀ v, Act.set s0 v ∈ as → v ∈ A

/-- Every pending `set` on `s0` of the control stack passes a value of `L`. -/
def CtlSetsIn (s0 : Nat) (L : List V) (k : List (Ctl V)) : Prop :=
  ∀ v, Ctl.act (Act.set s0 v) ∈ k → v ∈ L

/-- StoreSet (sec-storeset) of a store leaves its value unchanged or sets it to the new value
    (step 2); notifying the subscribers changes no value. -/
theorem storeSet_self (c : Cfg V) (σ : St V) (st : Nat) (v : V) :
    ((storeSet c σ st v).1.store st).value = (σ.store st).value ∨
      ((storeSet c σ st v).1.store st).value = v := by
  simp only [storeSet]
  split
  · split
    · right
      rw [(foldl_notify _ _ v).1]
      simp
    · right; simp
  · left; rfl

section
variable (c : Cfg V) (s0 : Nat) {v0 : V} {start : List V} {stop : Bool} (L : List V)

/-- The invariant: the value of `s0` is in `L`, and every pending `set` on `s0` passes a value of
    `L`. -/
def AInv (σ : St V) (k : List (Ctl V)) : Prop := G s0 L σ ∧ CtlSetsIn s0 L k

theorem execAct_AG (hk : c.kind s0 = .writable v0 start stop) (hL : ∀ w ∈ start, w ∈ L)
    (σ : St V) (a : Act V) (ha : ∀ w, a = .set s0 w → w ∈ L) (hg : G s0 L σ) :
    G s0 L (execAct c σ a).1 := by
  by_cases e : ∃ w, a = .set s0 w
  · obtain ⟨w, rfl⟩ := e
    have hw := ha w rfl
    simp only [execAct, hk]
    rcases storeSet_self c σ s0 w with h | h
    · unfold G; rw [h]; exact hg
    · unfold G; rw [h]; exact hw
  · exact execAct_G c s0 L hk hL σ a (fun w h => e ⟨w, h⟩) hg

theorem step_ainv (hk : c.kind s0 = .writable v0 start stop) (hL : ∀ w ∈ start, w ∈ L)
    (hcb : ROnly c s0) (σ : St V) (k : List (Ctl V)) (σ' : St V) (k' : List (Ctl V))
    (hi : AInv s0 L σ k) (hs : Store.step c σ k = some (σ', k')) : AInv s0 L σ' k' := by
  obtain ⟨hg, hn⟩ := hi
  cases k with
  | nil => simp [Store.step] at hs
  | cons o k =>
    have hk' : CtlSetsIn s0 L k := fun w hw => hn w (List.mem_cons_of_mem _ hw)
    cases o with
    | act a =>
      simp only [Store.step, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine ⟨execAct_AG c s0 L hk hL σ a (fun w e => hn w (by rw [← e]; exact List.mem_cons_self ..)) hg, ?_⟩
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact absurd h (execAct_noSet c s0 hcb σ a w)
      · exact hk' w h
    | deliver =>
      simp only [Store.step] at hs
      split at hs
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine ⟨callRun_G c s0 L _ _ _ (by simpa [G] using hg), ?_⟩
        intro w hw
        rcases List.mem_append.mp hw with h | h
        · exact absurd h (callRun_noSet c s0 hcb _ _ _ w)
        · rcases List.mem_cons.mp h with h | h
          · cases h
          · exact hk' w h
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨by simpa [G] using hg, hk'⟩
    | sync p =>
      simp only [Store.step, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine ⟨sync_G c s0 L hk σ p hg, ?_⟩
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · split at h <;> simp at h
      · exact hk' w h
    | bind h sid =>
      simp only [Store.step, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨by simpa [G] using hg, hk'⟩

end

/-- **readonly with a start function that sets values later** (lib.store.readonly,
    sec-store-readonly, sec-store-writable, sec-storeset, sec-storesubscribe, sec-store-get,
    sec-derivedstart). For every program that interleaves the actions of user code holding only
    readonly handles of the writable store `s0` (no `set` on `s0` in the program nor in any run
    callback) with later calls of the `set` that the start function of `s0` received, with values
    in `A`, in every reachable state the value of `s0` is its initial value, a value its start
    function sets synchronously, or a value of `A`. -/
theorem readonly_async_mem (c : Cfg V) (s0 : Nat) {v0 : V} {start : List V} {stop : Bool}
    (hk : c.kind s0 = .writable v0 start stop) (hcb : ROnly c s0) (A : List V)
    {prog : List (Act V)} (hp : SetsIn s0 A prog) {σ : St V} {k : List (Ctl V)}
    (h : ReachP c prog σ k) :
    (σ.store s0).value ∈ v0 :: start ++ A := by
  have hL : ∀ w ∈ start, w ∈ v0 :: start ++ A := fun w hw => by simp [hw]
  suffices AInv s0 (v0 :: start ++ A) σ k from this.1
  induction h with
  | init =>
    refine ⟨?_, ?_⟩
    · simp [G, Store.init, hk]
    · intro w hw
      simp only [List.mem_map] at hw
      obtain ⟨a, ha, he⟩ := hw
      cases he; simp [hp w ha]
  | step _ hs ih => exact step_ainv c s0 (v0 :: start ++ A) hk hL hcb _ _ _ _ ih hs

/-- A program without later calls is the case `A = []`: `readonly_value_mem`. -/
theorem readonly_async_nil (c : Cfg V) (s0 : Nat) {v0 : V} {start : List V} {stop : Bool}
    (hk : c.kind s0 = .writable v0 start stop) (hcb : ROnly c s0) {prog : List (Act V)}
    (hp : NoSet s0 prog) {σ : St V} {k : List (Ctl V)} (h : ReachP c prog σ k) :
    (σ.store s0).value ∈ v0 :: start := by
  have := readonly_async_mem c s0 hk hcb [] (fun v hv => absurd hv (hp v)) h
  simpa using this

/-- A call on a store object or the later call of the start function's `set` with a value
    (sec-annex-d-stdlib-r20): the event loop runs both. -/
inductive ACall (V : Type) where
  | call (x : HCall V)
  | later (v : V)

/-- The action of a call (`lower` of `ELIntReadonly.lean`) or of a later call of `set` on `s0`. -/
def lowerA (s0 : Nat) : ACall V → Option (Act V)
  | .call x => lower x
  | .later v => some (.set s0 v)

/-- **readonly objects with later sets** (lib.store.readonly, sec-store-readonly steps 1 to 5).
    For every program of calls on readonly objects of `s0` (and on other stores), interleaved with
    later calls of the `set` that the start function of `s0` received with values in `A`, every
    reachable state of the actions it performs has a value of `s0` in its initial value, the
    values its start function sets synchronously, and `A`. -/
theorem readonly_objects_async (c : Cfg V) (s0 : Nat) {v0 : V} {start : List V} {stop : Bool}
    (hk : c.kind s0 = .writable v0 start stop) (hcb : ROnly c s0) (A : List V)
    (p : List (ACall V)) (hp : ROProg s0 (p.filterMap fun x => match x with | .call y => some y | .later _ => none))
    (hA : ∀ v, ACall.later v ∈ p → v ∈ A)
    {σ : St V} {k : List (Ctl V)} (h : ReachP c (p.filterMap (lowerA s0)) σ k) :
    (σ.store s0).value ∈ v0 :: start ++ A := by
  apply readonly_async_mem c s0 hk hcb A _ h
  intro v hv
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hv
  cases x with
  | later w => simp only [lowerA, Option.some.injEq, Act.set.injEq] at he; obtain ⟨-, rfl⟩ := he; exact hA _ hx
  | call y =>
    simp only [lowerA] at he
    have hn := lowerP_noSet s0 _ hp v
    exact absurd (List.mem_filterMap.mpr ⟨y, List.mem_filterMap.mpr ⟨.call y, hx, rfl⟩, he⟩) hn

end R20Readonly
end SvelteStdlib
