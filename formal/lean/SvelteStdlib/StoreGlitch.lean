/-
  Annex D (SvelteStdlib): glitch-freedom of `derived` (sec-derivedstart,
  lib.store.derived.glitch-free). DerivedStart postpones the callback while a dependency index is
  in `pending` (`sync_calls_fn`). `pending` is a set: a dependency that is written again by a
  subscriber callback before its first notification is delivered has two notifications in the
  queue but one index in `pending`, so the callback runs after the first one, with a value that
  is no longer the value of the dependency (`glitch_counterexample`, sec-annex-d-stdlib-findings).
-/
import SvelteStdlib.StoreProofs

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace Store

variable {V : Type} [Inhabited V]

/-- Runs of the machine stay reachable. -/
theorem run_reach (c : Cfg V) : ∀ (f : Nat) {σ : St V} {k : List (Ctl V)}, Reach c σ k →
    Reach c (run c f σ k).1 (run c f σ k).2
  | 0, _, _, h => h
  | f + 1, σ, k, h => by
    simp only [run]
    cases hs : step c σ k with
    | none => exact h
    | some r => exact run_reach c f (Reach.step h hs)

theorem notify_log (σ : St V) (sid : Nat) (v : V) : (notify σ sid v).log = σ.log := by
  unfold notify; split <;> (try split) <;> rfl

theorem foldl_notify_log (l : List Nat) (σ : St V) (v : V) :
    (l.foldl (fun σ sid => notify σ sid v) σ).log = σ.log := by
  induction l generalizing σ with
  | nil => rfl
  | cons a l ih => simp only [List.foldl]; rw [ih, notify_log]

theorem storeSet_log (c : Cfg V) (σ : St V) (st : Nat) (v : V) : (storeSet c σ st v).1.log = σ.log := by
  simp only [storeSet]
  split
  · split
    · rw [foldl_notify_log]
    · rfl
  · rfl

/-- Step 5.a of DerivedStart (sec-derivedstart): `sync` calls the callback of the derived store,
    with the values of its dependencies, exactly when no dependency index is pending. This
    unfolds the definitions of `sync` and `storeSet`: it checks the transcription of step 5.a,
    and is not a proof of lib.store.derived.glitch-free (which does not hold as worded,
    `glitch_counterexample`). -/
theorem sync_calls_fn (c : Cfg V) (σ : St V) (p : Nat) {deps : List Nat} {init : V} {fn : List V → V}
    (hk : c.kind (σ.per p).store = .derived deps init fn) :
    (sync c σ p).1.log =
      σ.log ++ (if (σ.per p).pending = [] then [.fn (σ.per p).store (args (σ.per p) deps)] else []) := by
  unfold sync
  by_cases he : (σ.per p).pending = []
  · simp only [he, ite_true, hk]; rw [storeSet_log]
  · simp [he]

/-- The configuration of the finding: store 0 is `writable(0)`, store 1 is
    `derived(store 0, x => x)`; subscriber callback 0 sets store 0 to 2 when it receives 1. -/
def gcfg : Cfg Int :=
  { n := 2,
    kind := fun st => if st = 0 then .writable 0 [] false else .derived [0] 0 (fun l => l.headD 0),
    cb := fun cb v => if cb = 0 ∧ v = 1 then [.set 0 2] else [],
    safeNeq := fun a b => a != b }

/-- The program: subscribe callback 0 to store 0, callback 1 to store 1, then `set(1)` on store 0. -/
def gprog : List (Act Int) := [.subscribe 0 0, .subscribe 1 1, .set 0 1]

/-- sec-annex-d-stdlib-findings, lib.store.derived.glitch-free: DerivedStart as specified calls
    the callback of a derived store while one of its dependencies has been invalidated and has
    not yet delivered its value. In a reachable state of the program `gprog`, the last event is
    the call of the callback of store 1 with « 1 », while the queue still holds the undelivered
    notification of the value 2 to the run callback of dependency 0 of the started period of
    store 1 (subscription 2). -/
theorem glitch_counterexample :
    ∃ σ k, Reach gcfg σ k ∧ σ.log.getLast? = some (.fn 1 [1]) ∧ (σ.sub 2).store = 0 ∧
      (σ.sub 2).kind = .dep 0 0 ∧ (σ.per 0).store = 1 ∧ (σ.per 0).started = true ∧
      (2, 2) ∈ σ.queue.drop σ.dIdx := by
  refine ⟨_, _, run_reach gcfg 9 (Reach.init gprog), ?_⟩
  decide

/-- The sum of a list of integers (the callbacks of the examples below). -/
def isum (l : List Int) : Int := l.foldl (· + ·) 0

/-- A diamond: store 0 is `writable(0)`, stores 1 and 2 are derived from store 0 (`x => x + 1`,
    `x => x + 2`), store 3 is derived from stores 1 and 2 (their sum). -/
def diamondKind : Nat → Kind Int
  | 0 => .writable 0 [] false
  | 1 => .derived [0] 0 (fun l => isum l + 1)
  | 2 => .derived [0] 0 (fun l => isum l + 2)
  | _ => .derived [1, 2] 0 isum

def diamondCfg : Cfg Int := { n := 4, kind := diamondKind, cb := fun _ _ => [], safeNeq := fun a b => a != b }

/-- lib.store.derived.glitch-free ("in particular" clause), for the diamond: after
    `subscribe` to store 3 and `set(5)` on store 0, the machine stops, and the callback of store 3
    is called once for the `set`, with the new values « 6, 7 » of both dependencies (and the
    subscriber receives 13). -/
theorem diamond_example :
    (run diamondCfg 200 (init diamondCfg) ([.subscribe 3 0, .set 0 5].map .act)).1.log =
      [.start 0, .fn 1 [0], .fn 2 [0], .fn 3 [1, 2], .call 0 0 3, .fn 1 [5], .fn 2 [5], .fn 3 [6, 7], .call 0 0 13] ∧
    (run diamondCfg 200 (init diamondCfg) ([.subscribe 3 0, .set 0 5].map .act)).2.isEmpty = true := by
  decide

/-- Unequal paths: store 0 is `writable(0)`, store 1 is derived from store 0 (`x => x + 1`),
    store 2 is derived from stores 0 and 1 (their sum). -/
def unequalKind : Nat → Kind Int
  | 0 => .writable 0 [] false
  | 1 => .derived [0] 0 (fun l => isum l + 1)
  | _ => .derived [0, 1] 0 isum

def unequalCfg : Cfg Int := { n := 3, kind := unequalKind, cb := fun _ _ => [], safeNeq := fun a b => a != b }

/-- lib.store.derived.unequal-paths: after `subscribe` to store 2 and `set(5)` on store 0, the
    callback of store 2 is called twice for the `set`: first with the old value 1 of store 1
    (« 5, 1 »), then with its new value (« 5, 6 »). -/
theorem unequal_paths_example :
    (run unequalCfg 200 (init unequalCfg) ([.subscribe 2 0, .set 0 5].map .act)).1.log =
      [.start 0, .fn 1 [0], .fn 2 [0, 1], .call 0 0 1, .fn 2 [5, 1], .fn 1 [5], .call 0 0 6, .fn 2 [5, 6], .call 0 0 11] ∧
    (run unequalCfg 200 (init unequalCfg) ([.subscribe 2 0, .set 0 5].map .act)).2.isEmpty = true := by
  decide

end Store
end SvelteStdlib
