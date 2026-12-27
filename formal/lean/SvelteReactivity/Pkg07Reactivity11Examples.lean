/-
  Annex D.1, package 07-reactivity-11: the hypotheses of the theorems are satisfiable, and programs that
  the machine runs.

  Clause references: reactivity.inv.teardown-view, sec-teardown-view.
-/
import SvelteReactivity.Pkg07Reactivity11Records

namespace SvelteReactivity.Pkg07Reactivity11.Ex

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects06 (valueOf)

/-- Three sources, 0 at first, and the derived `d0 = s0 + s1`. -/
def g : Graph Nat :=
  { fn := fun k => if k = 0 then .read (.src 0) (fun a => .read (.src 1) (fun b => .pure (a + b))) else .pure 0
    eff := fun _ => .done, nEff := 0 }

theorem g_acyclic : g.Acyclic := by
  intro d
  show Prog.Below d (if d = 0 then _ else _)
  split
  · exact ⟨fun _ h => (by cases h), fun _ => ⟨fun _ h => (by cases h), fun _ => trivial⟩⟩
  · trivial

theorem g_std : g.Std := ⟨rfl, fun _ _ _ h _ _ => by simpa [Graph.derEquals, g] using h⟩

/-- The program graph `g` with the initial values 0. -/
def P : Prg Nat := { g := g, vals := fun _ => 0, limit := 1000, acyclic := g_acyclic, std := g_std }

/-- A state with the operations that reach it. -/
abbrev R := { c : Core Nat // Run g (fun _ => 0) c }

def start : R := ⟨Core.init g (fun _ => 0), .init⟩
def R.rd (i : Nat) (c : R) : R := ⟨(c.1.read g (.src i)).1, .read _ c.2⟩
def R.w (i v : Nat) (c : R) : R := ⟨c.1.write g i v, .write i v c.2⟩
def R.tw (i v : Nat) (c : R) : R := ⟨c.1.tdWrite g i v, .tdWrite i v c.2⟩
def R.unset (b : Nat) (c : R) : R := ⟨c.1.unset b, .unset b c.2⟩
def R.openF (c : R) : R := ⟨c.1.openF, .openF c.2⟩
def R.nextB (c : R) : R := ⟨c.1.nextB, .nextB c.2⟩
def R.closeF (c : R) : R := ⟨c.1.closeF, .closeF c.2⟩

/-- `s0 = 7`; a flush; a user effect writes `s1 = 5`; the flush goes on to this batch; a teardown reads
  `s1` and `s0`. -/
def later : R := (((((start.w 0 7).openF).unset 0).w 1 5).nextB).rd 1 |>.rd 0

theorem later_log : later.1.log = [.batch 0, .uw 0 0 7, .openF 0, .drop, .batch 1, .uw 1 1 5, .next 1, .rd (.src 1) 0, .rd (.src 0) 7] := rfl

/-- `LaterBatch` and `Only` can hold, and so do the hypotheses of `teardown_view_batches`: the second
  batch is processed, only it wrote `s1`, and it did not write `s0`. -/
example : LaterBatch 1 [.batch 0, .uw 0 0 7, .openF 0, .drop, .batch 1, .uw 1 1 5, .next 1] ([] : List (Ev Nat)) ∧
    Only 1 1 [.batch 0, .uw 0 0 7, .openF 0, .drop, .batch 1, .uw 1 1 5, .next (V := Nat) 1] ∧
    ¬ Wrote 1 0 [.batch 0, .uw 0 0 7, .openF 0, .drop, .batch 1, .uw 1 1 5, .next (V := Nat) 1] := by
  refine ⟨⟨[.batch 0, .uw 0 0 7], 0, [.drop, .batch 1, .uw 1 1 5], rfl, rfl, rfl, fun c h => by simp [own] at h⟩,
    ⟨fun ⟨x, w, h⟩ => by simp [since] at h, fun X x w Y h => ?_⟩, fun ⟨w, h⟩ => by simp at h⟩
  simp only [since, Nat.zero_ne_one, ↓reduceIte] at h
  cases X with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, Ev.uw.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨rfl, by simp [lvl]⟩
  | cons a X =>
    simp only [List.cons_append, List.cons.injEq] at h
    cases X with
    | nil => simp at h
    | cons b X => simp at h

/-- `FirstBatch` and `Only` can hold: `s0 = 7; flushSync()`, a teardown reads `s0`. -/
example : ∃ (c : R), c.1.log = [.batch 0, .uw 0 0 7, .openF 0] ++ .rd (.src 0) 0 :: [] ∧
    FirstBatch 0 [.batch 0, .uw 0 0 7, .openF (V := Nat) 0] ∧ Only 0 0 [.batch 0, .uw 0 0 7, .openF (V := Nat) 0] := by
  refine ⟨((start.w 0 7).openF).rd 0, rfl, ⟨[.batch 0, .uw 0 0 7], [], rfl, rfl, rfl, fun c h => by simp [own] at h⟩,
    ⟨fun ⟨x, w, h⟩ => by simp [since] at h, fun X x w Y h => ?_⟩⟩
  simp only [since, ↓reduceIte] at h
  cases X with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, Ev.uw.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨rfl, by simp [lvl]⟩
  | cons a X =>
    simp only [List.cons_append, List.cons.injEq] at h
    cases X with
    | nil => simp at h
    | cons b X => simp at h

/-- The hypotheses of `teardown_own_writes`, with the write in a flush nested in the one of the read:
  the teardown of the enclosing flush sees it. -/
example : ∃ (c : R) (A M X Y : List (Ev Nat)) (x : Option Nat), c.1.log = A ++ .rd (.src 1) 9 :: [] ∧
    A = [.batch 0, .uw 0 0 7] ++ .openF 0 :: M ∧ lvl 0 M = some 0 ∧ M = X ++ .tw x 1 9 :: Y ∧ ¬ EffW 1 (own Y) ∧
    Quiet 1 Y :=
  ⟨((((((((start.w 0 7).openF).unset 0).w 2 5).openF).tw 1 9).closeF)).rd 1, _, _,
    [.drop, .batch 1, .uw 1 2 5, .openF 1], [.closeF], _, rfl, rfl, rfl, rfl, fun ⟨_, _, h⟩ => by simp [own, lvl] at h,
    fun e he w h => by
      simp only [List.mem_singleton] at he
      subst he
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h⟩

/-- The hypotheses of `nested_first`, for a source of each kind: the batch of the nested flush wrote `s1`
  before the call, and `s0` only the batch of the enclosing flush. Both show the value from before their
  batch. -/
def inherits : R := ((((((start.w 0 7).openF).unset 0).w 1 5).openF).rd 0).rd 1

example : inherits.1.log = [.batch 0, .uw 0 0 7, .openF 0, .drop, .batch 1, .uw 1 1 5, .openF 1, .rd (.src 0) 0, .rd (.src 1) 0] := rfl

example : lvl 0 [.batch 0, .uw 0 0 7, .openF 0, .drop, .batch 1, .uw (V := Nat) 1 1 5] ≠ some 0 ∧
    Wrote 1 1 [.batch 0, .uw 0 0 7, .openF 0, .drop, .batch 1, .uw (V := Nat) 1 1 5] ∧
    ¬ Wrote 1 0 [.batch 0, .uw 0 0 7, .openF 0, .drop, .batch 1, .uw (V := Nat) 1 1 5] :=
  ⟨by simp [lvl], ⟨5, by simp⟩, fun ⟨w, h⟩ => by simp at h⟩

/-- The hypotheses of `effect_write`, after a nested flush: `s1 = 5; flushSync(); s1 = 6` in a user
  effect; a teardown that runs later in the enclosing commit reads 5. -/
def again : R := ((((((((start.w 0 7).openF).unset 0).w 1 5).openF).unset 1).closeF).w 1 6).rd 1

example : again.1.log = [.batch 0, .uw 0 0 7] ++ .openF 0 ::
    ([.drop, .batch 1, .uw 1 1 5, .openF 1, .drop, .closeF, .batch 2] ++ .uw 2 1 6 :: []) ++ .rd (.src 1) 5 :: [] := rfl

example : lvl 0 ([.drop, .batch 1, .uw 1 1 5, .openF 1, .drop, .closeF, .batch 2] ++ .uw (V := Nat) 2 1 6 :: []) = some 0 := rfl

/-- The hypotheses of `nested_after`: an effect that the nested flush runs writes `s2`; a teardown of the
  enclosing flush reads the present value of it, and of `s0` the value from before its batch. -/
def nestedWrite : R := ((((((((start.w 0 7).openF).unset 0).w 1 5).openF).unset 1).w 2 8).closeF).rd 2 |>.rd 0

example : nestedWrite.1.log = [.batch 0, .uw 0 0 7, .openF 0, .drop, .batch 1, .uw 1 1 5] ++
    .openF 1 :: ([.drop, .batch 2, .uw 2 2 8] ++ [.closeF]) ++ [.rd (.src 2) 8, .rd (.src 0) 0] := rfl

/-- Outside a flush (`teardown_outside`): the write is not flushed yet. -/
example : ((start.w 0 7).rd 0).1.log = [.batch 0, .uw 0 0 7, .rd (.src 0) 7] ∧
    lvl 0 [.batch 0, .uw (V := Nat) 0 0 7] = some 0 := ⟨rfl, rfl⟩

/-! ### Programs -/

/-- An effect that reads the source 0 and, if it is not 0, writes the source 1 and calls `flushSync()`. -/
def flusher : Fn Nat := .read (.src 0) (fun v => if v = 0 then .done else .write 1 5 (.flush (fun _ => .done)))

/-- An effect that reads the source `i`, with a teardown that reads all signals. -/
def watcher (i : Nat) : Fn Nat :=
  .read (.src i) (fun _ => .ret (.read (.src 0) (fun _ => .read (.src 1) (fun _ => .read (.der 0) (fun _ => .done)))))

/-- The values that the teardowns read in a program. -/
def tdReads (l : List (Fn Nat)) : List (Sig × Nat) :=
  (runAll P 10000 l (M.init P)).c.1.log.filterMap (fun e => match e with | .rd s v => some (s, v) | _ => none)

-- The teardown that the nested flush calls reads the values from before both batches, and the derived is
-- computed from them (reactivity.inv.teardown-view).
#guard tdReads [.spawn .root 0 (.spawn .user 1 flusher (fun _ => .spawn .user 2 (watcher 1) (fun _ => .done))) (fun _ => .done),
    .flush (fun _ => .done), .write 0 7 (.flush (fun _ => .done))] = [(.src 0, 0), (.src 1, 0), (.der 0, 0)]

-- The teardown that the enclosing flush calls after the nested one reads the same: `s1` is undone too.
#guard tdReads [.spawn .root 0 (.spawn .user 1 flusher (fun _ => .spawn .user 2 (watcher 0) (fun _ => .done))) (fun _ => .done),
    .flush (fun _ => .done), .write 0 7 (.flush (fun _ => .done))] = [(.src 0, 0), (.src 1, 0), (.der 0, 0)]

end SvelteReactivity.Pkg07Reactivity11.Ex
