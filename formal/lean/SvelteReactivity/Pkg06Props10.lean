/-
  Annex D.1, package 06-props-10: `$inspect(...).with(...)` during server rendering in the machine of
  `Pkg06Props09.lean`, which has the later writes, flushes and effects of a program (inspect.server.with).

  Clause references: sec-inspect-rune-server.
-/
import SvelteReactivity.Pkg06Props09Reqs

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg06Props10

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg06Props08 SvelteReactivity.Pkg06Props09

variable {P : Type} [DecidableEq P]

theorem srvStep_ok {α β : Type} {E : Env P} {m : M P α} {h : H P} {σ : Nat → SV P} {evs : List (Ev P)}
    {f : α → H P → (Nat → SV P) → Except Err β × List (Ev P) × H P × (Nat → SV P)} {v : β} (hv : (srvStep E m h σ evs f).1 = .ok v) :
    ∃ a h' σ', (f a h' σ').1 = .ok v ∧ (srvStep E m h σ evs f).2.1 = evs ++ (f a h' σ').2.1 := by
  unfold srvStep at hv ⊢
  dsimp only at hv ⊢
  split at hv
  · exact ⟨_, _, _, hv, rfl⟩
  · cases hv

/-- The `$inspect` that the server evaluates has no dependencies: no change makes it run again. -/
theorem server_off (E : U P) (hd : E.mode.dev = true) (hs : E.mode.server = true) (c : Cur) (I : Inspect P) (s : S P) :
    Off (evalI E c I s).2.w s.w.insps.length := by
  unfold evalI
  rw [ite_eq_right (by simp [hd]), ite_eq_left hs]
  refine ⟨⟨I, false, ⟨[], s.w.cur, false⟩⟩, ?_, rfl, rfl⟩
  simp [srvInspect]

/-- **inspect.server.with, once and in order**: in a server render in development mode, `$inspect(...).with(cb)`
  that completes, in any state and with any inspected expressions, adds exactly three events: the evaluation of the
  callback expression, the evaluation of the inspected expressions, and one call of the callback with `"init"` and
  the values. Whatever runs afterwards (`Later`: writes to the inspected state, flushes, effects, destructions, other
  code, in any order and number), nothing of this `$inspect` is evaluated again: the callback is not called a second
  time. -/
theorem server_with_once (E : U P) (hd : E.mode.dev = true) (hs : E.mode.server = true) (c : Cur) (I : Inspect P) (hI : I.withType = true)
    (s : S P) {v : XJ P} (hv : (evalI E c I s).1 = .ok v) :
    (∃ f vs h, (evalI E c I s).2.w.trace = s.w.trace ++ [.cbExpr s.w.insps.length, .thunk s.w.insps.length,
      .call s.w.insps.length f (typeOf I true :: vs) h]) ∧
    ∀ (n : Nat) (s' : S P), Later E n (evalI E c I s).2 s' →
      ∃ l, s'.w.trace = (evalI E c I s).2.w.trace ++ l ∧ ∀ e ∈ l, ¬ e.of s.w.insps.length := by
  constructor
  · unfold evalI at hv ⊢
    rw [ite_eq_right (by simp [hd]), ite_eq_left hs] at hv ⊢
    unfold srvInspect at hv ⊢
    simp only [hI, ↓reduceIte] at hv ⊢
    obtain ⟨fv, h1, σ1, hv, e1⟩ := srvStep_ok hv
    obtain ⟨vs, h2, σ2, hv, e2⟩ := srvStep_ok hv
    rw [e1, e2]
    split at hv
    · cases hv
    · rename_i f heq
      obtain ⟨_, _, _, _, e3⟩ := srvStep_ok hv
      exact ⟨f, vs, h2, by rw [e3]; rfl⟩
  · intro n s' hl
    obtain ⟨_, l, k1, k2⟩ := hl.rel.silent
    exact ⟨l, k1, (k2 _ (server_off E hd hs c I s)).2⟩

end SvelteReactivity.Pkg06Props10
