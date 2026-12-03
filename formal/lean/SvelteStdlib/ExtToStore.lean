/-
  Annex D (SvelteStdlib, area "ext"): `toStore` (sec-store-tostore) with the effect that was active
  when it was called, on the model of SvelteStdlib/FullStore.lean.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-ext).

  `FullStore.lean` models the store, the root effect of step 3.d and its render effect, but not
  where the root effect sits in the effect tree. Here it is a child of the effect `P` that was
  active when `toStore` was called (step 3.c sets ActiveEffect to it, and CreateEffect appends the
  new effect to the children of ActiveEffect, sec-createeffect step 6). `P` can be destroyed or
  re-run; both call DestroyEffectChildren(P) (sec-destroyeffect, sec-runeffect), which sets the
  [[Parent]] of a root child to null instead of destroying it (sec-destroyeffectchildren step 2.b).
  A flush traverses the trees of the effects reachable from a root of the tree
  (sec-traverseeffecttree): the render effect runs only if its root effect is independent, or its
  parent `P` is in the tree (not destroyed).
-/
import SvelteStdlib.FullStoreProofs

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace FullStore
namespace Ext

variable {V : Type} [DecidableEq V]

/-- `toStore` with the effect `P` that was active when it was called (sec-store-tostore step 1):
    the state of `FullStore.TS`, whether `P` is destroyed, and whether the root effect of step 3.d
    has `P` as [[Parent]] (`attached`). -/
structure PS (V : Type) where
  ts : TS V
  pDead : Bool
  attached : Bool

/-- `toStore(get)` called while `P` runs. -/
def pinit (g : V) : PS V := ⟨tinit g, false, false⟩

/-- The operations: those of `FullStore`, the destruction of `P` (sec-destroyeffect) and a re-run
    of `P` (sec-runeffect, which destroys its children first). -/
inductive POp (V : Type) where
  | t (o : TOp V)
  | destroyP
  | rerunP

/-- The render effect is traversed by a flush (sec-traverseeffecttree): its root effect is
    independent, or its parent `P` is in the tree. -/
def reached (σ : PS V) : Bool := !σ.attached || !σ.pDead

/-- One operation:
    * a subscription that starts the store creates the root effect as a child of `P` (step 3.c,
      sec-createeffect step 6), also when `P` is destroyed (step 6 appends it to the children of
      `P` whatever `P`'s state);
    * an unsubscription that stops the store destroys the root effect (step 3.h);
    * a flush runs the render effect only if it is reached;
    * destroying or re-running `P` performs DestroyEffectChildren(P): the root effect, if it
      exists, gets [[Parent]] null (sec-destroyeffectchildren step 2.b). -/
def pstep (pol : TPol) (σ : PS V) : POp V → PS V
  | .t .sub =>
    let started := σ.ts.n = 0
    { σ with ts := tsub pol σ.ts, attached := if started then true else σ.attached }
  | .t .unsub => { σ with ts := tunsub σ.ts, attached := if σ.ts.n = 1 then false else σ.attached }
  | .t (.write v) => { σ with ts := twrite σ.ts v }
  | .t .flush => if reached σ then { σ with ts := tflush σ.ts } else σ
  | .destroyP => { σ with pDead := true, attached := false }
  | .rerunP => { σ with attached := false }

/-- A sequence of operations. -/
def prun (pol : TPol) (σ : PS V) : List (POp V) → PS V
  | [] => σ
  | o :: os => prun pol (pstep pol σ o) os

/-- The operations of `FullStore`, without those on `P`. -/
def onlyT : List (POp V) → List (TOp V)
  | [] => []
  | .t o :: os => o :: onlyT os
  | _ :: os => onlyT os

/-- Every start of the store (a subscription while it has none) happens while `P` is not destroyed. -/
def StartsAlive (σ : PS V) : List (POp V) → Prop
  | [] => True
  | o :: os =>
    (match o with
     | .t .sub => σ.ts.n = 0 → σ.pDead = false
     | _ => True) ∧ StartsAlive (pstep .spec σ o) os

/-- The invariant: while the root effect hangs under `P`, `P` is not destroyed. -/
def Reach (σ : PS V) : Prop := σ.attached = true → σ.pDead = false

theorem reach_step (pol : TPol) (σ : PS V) (o : POp V) (h : Reach σ)
    (hs : match o with | .t .sub => σ.ts.n = 0 → σ.pDead = false | _ => True) :
    Reach (pstep pol σ o) := by
  unfold Reach at *
  cases o with
  | t o =>
    cases o with
    | sub =>
      simp only [pstep]
      by_cases hn : σ.ts.n = 0
      · simp only [hn, ite_true]; exact fun _ => hs hn
      · simp only [hn, ite_false]; exact h
    | unsub =>
      simp only [pstep]
      split
      · simp
      · exact h
    | write v => exact h
    | flush => simp only [pstep]; split <;> exact h
  | destroyP => simp [pstep]
  | rerunP => simp only [pstep]; simp

/-- lib.store.tostore.outlives-parent, with lib.store.tostore.update: in every program in which the
    store is started only while the effect that was active when `toStore` was called is not
    destroyed, destroying or re-running that effect changes nothing the store does: the calls of
    get and the values delivered to subscribers are those of the model without `P` (`trun`), so
    later changes of get's source are still delivered at each flush (`tostore_update`) until the
    last subscriber unsubscribes. -/
theorem tostore_outlives_parent (σ : PS V) (hr : Reach σ) (os : List (POp V))
    (hs : StartsAlive σ os) :
    (prun .spec σ os).ts = trun .spec σ.ts (onlyT os) := by
  induction os generalizing σ with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨h1, h2⟩ := hs
    have hr' := reach_step .spec σ o hr h1
    cases o with
    | t o =>
      cases o with
      | flush =>
        have hre : reached σ = true := by
          unfold reached; unfold Reach at hr
          cases ha : σ.attached
          · rfl
          · simp [hr ha]
        simp only [prun, onlyT, trun]
        rw [ih _ hr' h2]
        simp [pstep, hre, tstep]
      | sub | unsub | write v =>
        simp only [prun, onlyT, trun]
        rw [ih _ hr' h2]; rfl
    | destroyP =>
      simp only [prun, onlyT]
      exact ih _ hr' h2
    | rerunP =>
      simp only [prun, onlyT]
      exact ih _ hr' h2

/-- `toStore` called in an effect `P` that is destroyed before the first subscription: the root
    effect is created as a child of the destroyed `P` (sec-createeffect step 6), is never traversed,
    and a write of get's source followed by a flush delivers nothing, although the store has a
    subscriber; the model without `P` (lib.store.tostore.update) delivers the new value. -/
theorem tostore_late_start :
    (prun .spec (pinit (0 : Nat)) [.destroyP, .t .sub, .t (.write 1), .t .flush]).ts.log =
        [.get, .get, .get, .run 0] ∧
      (trun .spec (tinit (0 : Nat)) [.sub, .write 1, .flush]).log =
        [.get, .get, .get, .run 0, .get, .run 1] := by
  decide

end Ext
end FullStore
end SvelteStdlib
