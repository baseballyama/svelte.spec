/-
  Annex D.1, labelled statements at the top level of the instance script
  (sec-annex-d-lean-script-labels): the hypotheses of the theorems of
  `Pkg01SourceText02Labels.lean` are satisfiable, and the label `$` of a legacy component does what
  the theorems exclude for other labels.
-/
import SvelteReactivity.Pkg01SourceText02LabelsCommand

namespace SvelteReactivity.Pkg01SourceText02.Examples

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg01SourceText02

/-- `outer: { log(x); if (x) break outer; log(7); }  log(x + 100);` with the label `l`. -/
def script (runes : Bool) (l : String) : Script :=
  ⟨runes, [⟨some l, .seq (.log (.var 0)) (.seq (.cond (.var 0) (.brk l) .skip) (.log (.num 7)))⟩,
    ⟨none, .log (.add (.var 0) (.num 100))⟩]⟩

/-- The output of the mount, a write to `x` and a flush, with `x = v` at first. -/
def outOf (S : Script) (v : Nat) : List Nat × List Nat :=
  let st0 := (TopOp.mount 0 (100 + S.fuel)).run (component S) (MS.init fun _ => v)
  let st := [Later.set 0 5, .flush 100].foldl (fun s o => o.op.run (component S) s) st0
  (console st0, console st)

/-- The hypothesis `Script.Ordinary` of `mount_evaluates` and `labels_once` holds in runes mode and
  for another label in legacy mode, and fails for `$` in legacy mode (req mode.runes.other-labels). -/
example : (script true "outer").Ordinary ∧ (script false "outer").Ordinary ∧ ¬ (script false "$").Ordinary := by
  refine ⟨.inl rfl, .inr ?_, ?_⟩
  · intro it hi
    simp only [script, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h <;> subst h <;> simp
  · rintro (h | h)
    · cases h
    · exact h _ (List.mem_cons_self ..) rfl

/-- `labels_once` on this script: one evaluation, although `x` changed. -/
example (n : Nat) :
    let st0 := (TopOp.mount 0 (n + (script true "outer").fuel)).run (component (script true "outer")) (MS.init fun _ => 1)
    console (((Later.flush 9).op.run (component (script true "outer"))
      ((Later.set 0 5).op.run (component (script true "outer")) st0))) = [1, 101] :=
  (labels_once (S := script true "outer") (.inl rfl) (fun _ => 1) n [.set 0 5, .flush 9]).1

-- The output at the mount and after the change: once in runes mode and for another label; the label
-- `$` in legacy mode makes an effect, which runs again (req mode.runes.other-labels).
#guard outOf (script true "outer") 1 == ([1, 101], [1, 101])
#guard outOf (script true "outer") 0 == ([0, 7, 100], [0, 7, 100])
#guard outOf (script false "outer") 1 == ([1, 101], [1, 101])
#guard outOf (script false "$") 1 == ([101, 1], [101, 1, 5])

/-- The hypotheses of `script_runs_once`: the mounted component is a reachable state of the machine
  with a root effect, for every script without legacy reactive statement (req mode.runes.other-labels). -/
example (S : Script) (hS : S.Ordinary) : ∃ st r, MReach (component S) st ∧ st.effs 0 = some r ∧
    (component S).kind r.t = .root ∧ (component S).x.Acyclic := by
  obtain ⟨_, _, _, ⟨r, hr, ht⟩, _⟩ := mount_evaluates hS (idle_init fun _ => 1) 0
  exact ⟨_, r, .step (.mount 0 _) (.init fun _ => 1), hr, by rw [ht]; rfl, fun _ => trivial⟩

/-- The hypothesis of `label_is_body`, with the label `$` (req mode.runes.nested-dollar-label). -/
example : ev (.labeled "$" (.log (.var 0))) (fun _ => 3) = ev (.log (.var 0)) (fun _ => 3) :=
  label_is_body _ _ _ (by simp [ev])

end SvelteReactivity.Pkg01SourceText02.Examples
