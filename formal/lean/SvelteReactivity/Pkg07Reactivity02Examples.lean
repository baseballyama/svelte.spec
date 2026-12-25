/-
  Annex D.1, package 07-reactivity-02: programs that satisfy the hypotheses of the theorems of the
  package, checked by evaluation (`#guard`), and programs in which the view differs from the present
  values, so that the theorems are not about the trivial case.

  Clause references: sec-teardown-view, sec-teardownvalue, sec-teardownwrite, sec-processbatch,
  sec-destroyeffect.
-/
import SvelteReactivity.Pkg07Reactivity02Command

namespace SvelteReactivity.Pkg07Reactivity02.Examples

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects06 (HE Phase Anchor lastW hist)

/-- No clean effect is collected (`userRunQ`), as the algorithm does for these programs. -/
def none' : St Int → List Nat := fun _ => []

/-- An `$effect.root` (0) with three user effects. Effect 1 reads `s0`; its teardown writes `s2 = 7`.
  Effect 2 reads `s0`, `s1` and `d1`; its teardown reads `s0`, `s1`, `s2` and `d1`. Effect 3 reads `s0`
  and, when it is 1, writes `s1 = 5` (into the next batch). `d0` is `s0 + s1` and `d1` is `d0 + s2`. -/
def two : Graph Int where
  fn := fun k => match k with
    | 0 => .read (.src 0) (fun a => .read (.src 1) (fun b => .pure (a + b)))
    | 1 => .read (.der 0) (fun a => .read (.src 2) (fun b => .pure (a + b)))
    | _ => .pure 0
  nEff := 4
  parent := fun e => if e = 0 then none else some 0
  kind := fun e => if e = 0 then .root else .user
  eff := fun e => match e with
    | 1 => .read (.src 0) (fun _ => .done)
    | 3 => .read (.src 0) (fun v => if v = 1 then .write 1 5 .done else .done)
    | 2 => .read (.src 0) (fun _ => .read (.src 1) (fun _ => .read (.der 1) (fun _ => .done)))
    | _ => .done
  teardown := fun e _ => match e with
    | 1 => some (.write 2 7 .done)
    | 2 => some (.read (.src 0) (fun _ => .read (.src 1) (fun _ => .read (.src 2) (fun _ => .read (.der 1) (fun _ => .done)))))
    | _ => none

/-- The hypotheses `Graph.Acyclic` and `Graph.Std` of the theorems hold (sec-createderived). -/
theorem two_acyclic : two.Acyclic := by
  intro d
  match d with
  | 0 => exact ⟨(fun j h => by cases h), fun _ => ⟨(fun j h => by cases h), fun _ => trivial⟩⟩
  | 1 => exact ⟨(fun j h => by cases h; exact Nat.zero_lt_one), fun _ => ⟨(fun j h => by cases h), fun _ => trivial⟩⟩
  | _ + 2 => exact trivial

theorem two_std : two.Std := ⟨rfl, fun _ v w h _ _ => by simpa [Graph.derEquals, two] using h⟩

/-- The mount and its flush, with the sources 0, 0, 0. -/
def mounted : St Int := (Pkg05DerivedEffects06.flush two none' 1000 100 (init two (fun _ => 0))).state

/-- The event `s0 = 1`, not flushed yet. -/
def pending : St Int := set two mounted 0 1

/-- The state before the flush of the event is reachable, with the values before the event (hypothesis
  `Anchor` of the theorems, sec-flushbatch). -/
theorem pending_anchor : Anchor two pending mounted.src.val :=
  .set 0 1 (.flush none' 1000 100 (.init (fun _ => 0)))

/-- Its flush. -/
def history : List (Phase Int) := flushT two none' 1000 100 pending

/-- The values that the teardowns read in a history. -/
def readsOf (l : List (HE Int)) : List Int := l.filterMap (fun x => match x with | .rd _ v => some v | _ => none)

-- Two batches: the user effects of the event's batch, those of the batch of the write of effect 3,
-- both with teardown reads: the hypotheses "is a commit" and "a commit comes before" hold.
#guard history.map Phase.isCommit == [false, true, false, true]
-- First call: `s0` and `s1` as before the batch (`s0` is 1 now), `s2` as the teardown of effect 1 wrote
-- it, `d1` from these: 0 + 0 + 7. Second call, in the next batch: `s0 = 1` is not undone, `s1` is.
#guard readsOf (hist history) == [0, 0, 7, 7, 1, 0, 7, 8]
#guard pending.src.val 0 == 1
-- The first reads: nothing wrote `s0` in the history of the part before them.
#guard (hist history).take 4 == [.tw 2 7, .rd (.src 0) 0, .rd (.src 1) 0, .rd (.src 2) 7]

/-- The derived `d1` when the teardown of effect 2 reads it for the first time: its dependency `d0` is
  undone while `s2` is not. -/
def torn : Option (St Int) :=
  ((passS two (Pkg05DerivedEffects06.flushStart pending) ++
      commitS two none' (pass two (Pkg05DerivedEffects06.flushStart pending))).filterMap
    (fun x => match x with | .rd st (.der 1) => some st | _ => none)).head?

-- TeardownValue evaluates `d1` in the view: 7 there, while the sources give 8 now.
#guard torn.map (fun st => (tdValue two st (.der 1)).1) == some 7
#guard torn.map (fun st => trueVal two st.src (.der 1)) == some 8

-- Outside a flush, the destruction of the root sees the pending write: `s0` is 1; `s2` was written by
-- the teardown of effect 1, which runs first; `d1` is 1 + 0 + 7.
#guard readsOf (vals two (destroyTopS two 0 pending).2) == [1, 0, 7, 8]

/-- The hypotheses of `teardown_sees_pending` hold: the write of the event changes the source. -/
theorem pending_changes : (two.srcEquals 0 1 (mounted.src.val 0)) = false := by decide +kernel

/-- A write of a teardown of the value that the source has: effect 1 reads `s0`, its teardown writes
  `s0` with its present value 1 and reads it. -/
def same : Graph Int where
  fn := fun _ => .pure 0
  nEff := 1
  eff := fun _ => .read (.src 0) (fun _ => .done)
  teardown := fun _ _ => some (.read (.src 0) (fun _ => .write 0 1 (.read (.src 0) (fun _ => .done))))

-- 0 before the write (the value before the batch), 1 after it, although the write changes nothing.
#guard readsOf (hist (flushT same none' 1000 100
  (set same (Pkg05DerivedEffects06.flush same none' 1000 100 (init same (fun _ => 0))).state 0 1))) == [0, 1]

end SvelteReactivity.Pkg07Reactivity02.Examples
