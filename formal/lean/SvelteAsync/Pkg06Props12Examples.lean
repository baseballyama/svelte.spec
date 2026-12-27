/-
  Annex D.9 (SvelteAsync), work package 06-props-12: the hypotheses of the theorems of
  `Pkg06Props12Thm.lean` and `Pkg06Props12Commit.lean` hold in reachable states, and the calls of small programs.
-/
import SvelteAsync.Pkg06Props12Commit

namespace SvelteAsync.Pkg06Props12.Examples

open SvelteReactivity (Sig Prog)

/-- Sources 0 and 1; the derived 0 is `s0 + 10`; the template shows `{await f(s0)}`. -/
def app : App Int :=
  { g := { fn := fun _ => .read (.src 0) (fun x => .pure (x + 10)), eff := fun _ => .done, nEff := 0 },
    init := fun _ => 0, nA := 1, areq := fun _ => .read (.src 0) .pure, nodes := [.aexp 0] }

/-- `$inspect(s0, d0)`. -/
def both : List (Prog Int) := [.read (.src 0) .pure, .read (.der 0) .pure]

/-- Mounted, with the `$inspect`, and `fork(() => { s0 = 5; })` at time 1, whose async work is pending. -/
def forked : ISt Int :=
  iexec app (iinit app) [.inspect both, .ev (.resolve ⟨0, 0, 0⟩ 0), .ev (.fork 1 [(0, 5)])]

theorem forked_reach : IReach app forked := ireach_exec _ .init

/-- The hypotheses of `fork_invisible` and `discard_invisible`: a fork with a write that is inspected, then an
  update of the same source, another fork, and an `$inspect`. -/
example : app.variant = .model ∧ IReach app (iinit app) ∧ (iinit app).base.clock ≤ 1 ∧
    ∀ e ∈ [IEvent.ev (.update 2 [(0, 7)]), .ev (.fork 3 [(0, 8)]), .ev (.commitFork 3), .inspect both],
      IAvoids 1 e := by
  refine ⟨rfl, .init, by decide, ?_⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [IAvoids, Avoids]

/-- The hypotheses of `commit_update`: the fork is open, and it wrote the inspected source with another
  value, last. -/
example : ∃ f w I, findFork forked.base 1 = some f ∧ w ∈ f.ws ∧
    (∀ w' ∈ forked.base.hist, w'.src = w.src → w'.bid ≤ 1) ∧ w.val ≠ eagerSrc app forked.base w.src ∧
    I ∈ forked.ins ∧ Sig.src w.src ∈ sigs (world app forked.base) I.exprs := by
  cases hf : findFork forked.base 1 with
  | none => exact absurd hf (by decide)
  | some f =>
    refine ⟨f, ⟨0, 5, 1⟩, ⟨0, both, snap (world app (init app)) both⟩, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · have : (findFork forked.base 1).map (·.ws) = some [⟨0, 5, 1⟩] := by decide
      rw [hf] at this
      simp at this
      simp [this]
    · decide
    · decide
    · have : forked.ins = [⟨0, both, snap (world app (init app)) both⟩] := by with_unfolding_all rfl
      rw [this]; exact List.mem_cons_self
    · decide

/-- The hypothesis of `unrelated_silent`: with the fork pending, a write of source 1 is unrelated to the
  `$inspect` of `s0` and of the derived that reads it. -/
example : forked.base.bs.any (·.fork) = true ∧
    ∀ I ∈ forked.ins, Unrelated app forked.base [1] I := by
  refine ⟨by decide, ?_⟩
  intro I hI src hsrc y hy
  have hins : forked.ins = [⟨0, both, snap (world app (init app)) both⟩] := by with_unfolding_all rfl
  rw [hins] at hI
  simp only [List.mem_singleton] at hI
  subst hI
  have h0 : src 0 = eagerSrc app forked.base 0 := hsrc 0 (by decide)
  have hy : y = .src 0 ∨ y = .der 0 := by simpa [sigs, both, Prog.reads] using hy
  rcases hy with rfl | rfl
  · exact h0
  · with_unfolding_all exact congrArg (fun v : Int => v + 10) h0

/-- The hypotheses of `commit_superseded`: after `s0 = 7` in a later batch, the write of the fork is
  replaced. -/
example : ∃ f, findFork (istep app forked (.ev (.update 2 [(0, 7)]))).base 1 = some f ∧
    ∀ w ∈ f.ws, ∃ w' ∈ (istep app forked (.ev (.update 2 [(0, 7)]))).base.hist, w'.src = w.src ∧ 1 < w'.bid := by
  cases hf : findFork (istep app forked (.ev (.update 2 [(0, 7)]))).base 1 with
  | none => exact absurd hf (by decide)
  | some f =>
    refine ⟨f, rfl, ?_⟩
    have : (findFork (istep app forked (.ev (.update 2 [(0, 7)]))).base 1).map (·.ws) = some [⟨0, 5, 1⟩] := by decide
    rw [hf] at this
    simp at this
    rw [this]
    decide

/-- The mounted state with the `$inspect`, in which `forked` creates its fork. -/
def mounted : ISt Int := iexec app (iinit app) [.inspect both, .ev (.resolve ⟨0, 0, 0⟩ 0)]

/-- The hypotheses of `fork_commit_update`: the function of the fork writes `s0 = 3; s0 = 5`, and an update of
  source 1, another fork that writes `s0 = 9` and the discard of that fork come before the commit. -/
example : ∃ I ∈ (iexec app mounted [.ev (.update 2 [(1, 4)]), .ev (.fork 3 [(0, 9)]), .ev (.discard 3)]).ins,
    let ws := [(0, 3), (0, 5)]
    let n := iexec app mounted [.ev (.update 2 [(1, 4)]), .ev (.fork 3 [(0, 9)]), .ev (.discard 3)]
    mounted.base.clock ≤ 1 ∧ assign (eagerSrc app mounted.base) ws 0 = 5 ∧
      assign (eagerSrc app mounted.base) ws 0 ≠ eagerSrc app mounted.base 0 ∧
      (∀ w ∈ n.base.hist, w.src = 0 → w.bid ≤ 1) ∧
      assign (eagerSrc app mounted.base) ws 0 ≠ eagerSrc app n.base 0 ∧
      Sig.src 0 ∈ sigs (world app n.base) I.exprs := by
  refine ⟨⟨0, both, snap (world app (init app)) both⟩, ?_, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  have : (iexec app mounted [.ev (.update 2 [(1, 4)]), .ev (.fork 3 [(0, 9)]), .ev (.discard 3)]).ins =
      [⟨0, both, snap (world app (init app)) both⟩] := by with_unfolding_all rfl
  rw [this]; exact List.mem_cons_self

-- the fork calls nothing; its commit calls once, before its async work settles; settling calls nothing
#guard forked.calls = [⟨0, true, [0, 10]⟩]
#guard (istep app forked (.ev (.discard 1))).calls = forked.calls
#guard (istep app forked (.ev (.commitFork 1))).calls = forked.calls ++ [⟨0, false, [5, 15]⟩]
#guard (iexec app forked [.ev (.commitFork 1), .ev (.resolve ⟨1, 0, 0⟩ 5)]).calls = forked.calls ++ [⟨0, false, [5, 15]⟩]
-- an update calls once for each of its writes, and a later write replaces that of the fork
#guard (istep app forked (.ev (.update 2 [(0, 1), (0, 2)]))).calls = forked.calls ++ [⟨0, false, [1, 11]⟩, ⟨0, false, [2, 12]⟩]
#guard (iexec app forked [.ev (.update 2 [(0, 7)]), .ev (.commitFork 1)]).calls = forked.calls ++ [⟨0, false, [7, 17]⟩]

end SvelteAsync.Pkg06Props12.Examples
