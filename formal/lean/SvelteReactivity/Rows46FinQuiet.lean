/-
  Annex D.1, chapters 04 and 06 on the machine, third part (sec-annex-d-lean-rows-04-06-fin): the
  converse of Theorem W. Theorem W (`top_write_schedules`) says that a program at the top level
  that changes a source an effect depends on schedules the effect. Here: a program at the top level
  schedules an effect only through a Set that changes one of its dependencies (sec-set step 1,
  sec-markreactions): if every dependency of a live effect is a source other than the memory cell
  that the run of the program does not change, the effect is scheduled after the program only if
  it was scheduled before it (`topRun_quiet`, `top_quiet`).

  This is what the "no re-run" theorems of this part need: a reaction that a write does not reach
  is not re-run by it (props.rest.contents, state.proxy.define-value for an index below the length).

  Clause references: sec-set, sec-internalset, sec-markreactions, sec-scheduleeffect,
  sec-reactivity-agent-state, sec-updatereaction.
-/
import SvelteReactivity.Rows46GapArray

namespace SvelteReactivity.StateExt.Rows46Fin

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD
  SvelteReactivity.StateExt.Rows46 SvelteReactivity.StateExt.Rows46Gap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

section quiet
variable {g : Graph (SV P)}

/-- The dependencies of effect `e` are sources, none of which is `x` unless `ok x` holds
  (sec-reactivity-invariants: [[Deps]] of an effect lists the signals it read). -/
def SrcDeps (st : St (SV P)) (e : Nat) (ok : Nat → Prop) : Prop :=
  ∀ d ∈ st.effDeps e, ∃ x, d.sig = .src x ∧ ok x

/-- **A Set reaches only the effects that depend on the source (sec-set, sec-markreactions).** When
  every dependency of `e` is a source, and the dependency on `i`, if any, holds a value that
  [[Equals]] finds equal to `v`, Set(`i`, `v`) does not add `e` to the schedule. -/
theorem set_sched_quiet (st : St (SV P)) (i : Nat) (v : SV P) (e : Nat)
    (hd : SrcDeps st e (fun x => x = i → g.srcEquals i v (st.src.val i) = true))
    (hs : e ∈ (set g st i v).sched) : e ∈ st.sched := by
  unfold set at hs
  split at hs
  · exact hs
  · rename_i hne
    simp only [mark, List.mem_append, List.mem_filter, List.mem_range] at hs
    rcases hs with hs | ⟨_, haff⟩
    · exact hs
    · exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq] at haff
      obtain ⟨haff, _⟩ := haff
      unfold affEff at haff
      rw [List.any_eq_true] at haff
      obtain ⟨d, hdm, hda⟩ := haff
      obtain ⟨x, hx, hok⟩ := hd d hdm
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hx] at hda
      obtain ⟨_, hda⟩ := hda
      rcases hda with hda | hda
      · cases hda
        exact hne (hok rfl)
      · simp at hda

/-- The effects whose dependencies are sources keep that property along the steps of a program at
  the top level (Get and Set do not change [[Deps]] of effects). -/
theorem srcDeps_set (st : St (SV P)) (i : Nat) (v : SV P) (e : Nat) (ok : Nat → Prop)
    (hd : SrcDeps st e ok) : SrcDeps (set g st i v) e ok := by
  intro d hdm
  rw [(set_life g st i v).2.2.2.2.2.2.2.2] at hdm
  exact hd d hdm

/-- **The converse of Theorem W, for a compiled program (sec-markreactions, sec-set step 1).** A
  program at the top level, followed by the write of the memory cell (`finish`), schedules an effect
  whose dependencies are sources other than the memory cell only if its run changes one of them: if
  it changes none, the effect is in the schedule after the program only if it was before. -/
theorem topRun_quiet (e : Nat) :
    ∀ (p : Prg (SV P) (Res P Unit)) (st : St (SV P)),
      SrcDeps st e (fun x => x ≠ cell ∧ ¬ p.Changes g.srcEquals x st.src.val) →
      e ∈ (topRun g (p.toEff finish) st).sched → e ∈ st.sched
  | .ret r, st, hd, hs => by
    have hd' : ∀ v : SV P, SrcDeps st e (fun x => x = cell → g.srcEquals cell v (st.src.val cell) = true) := by
      intro v d hdm
      obtain ⟨x, hx, hc, _⟩ := hd d hdm
      exact ⟨x, hx, fun h => absurd h hc⟩
    cases r with
    | ok a h' =>
      simp only [Prg.toEff, finish, topRun] at hs
      exact set_sched_quiet st cell _ e (hd' _) hs
    | err x h' =>
      simp only [Prg.toEff, finish, topRun] at hs
      exact set_sched_quiet st cell _ e (hd' _) hs
  | .get t k, st, hd, hs => by
    simp only [Prg.toEff, topRun] at hs
    exact topRun_quiet e (k (st.src.val t)) _ (fun d hdm => hd d hdm) hs
  | .peek t k, st, hd, hs => by
    simp only [Prg.toEff, topRun] at hs
    exact topRun_quiet e (k (st.src.val t)) _ (fun d hdm => hd d hdm) hs
  | .set t v k, st, hd, hs => by
    simp only [Prg.toEff, topRun] at hs
    have h1 : SrcDeps (set g st t v) e
        (fun x => x ≠ cell ∧ ¬ k.Changes g.srcEquals x (set g st t v).src.val) := by
      intro d hdm
      rw [(set_life g st t v).2.2.2.2.2.2.2.2] at hdm
      obtain ⟨x, hx, hc, hn⟩ := hd d hdm
      refine ⟨x, hx, hc, fun hk => hn (Or.inr ?_)⟩
      rw [set_src_val_eq] at hk
      exact hk
    have h2 := topRun_quiet e k _ h1 hs
    refine set_sched_quiet st t v e (fun d hdm => ?_) h2
    obtain ⟨x, hx, hc, hn⟩ := hd d hdm
    refine ⟨x, hx, fun hxt => ?_⟩
    subst hxt
    cases hq : g.srcEquals x v (st.src.val x)
    · exact absurd (Or.inl ⟨rfl, hq⟩) hn
    · rfl

/-- **The converse of Theorem W (sec-markreactions, sec-set step 1, sec-reactivity-agent-state).**
  From a state whose memory cell holds `h`, an event handler `body` leaves an effect scheduled only
  if it was scheduled before, or the run of the body changes a source that the effect depends on:
  when every dependency of the effect is a source other than the memory cell that the run does not
  change, the handler does not schedule it. (That the next flush then does not run it, when it was
  not scheduled before, is a property of the flush, not proved here.) The state is any state whose
  memory cell holds a memory, not only a reachable one. -/
theorem top_quiet (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h) (body : M P Unit) (e : Nat)
    (hd : SrcDeps st e (fun x => x ≠ cell ∧ ¬ (body (endRun h)).Changes g.srcEquals x st.src.val))
    (hs : e ∈ (topRun g (top body) st).sched) : e ∈ st.sched := by
  simp only [top, topRun] at hs
  have : (get g st.src (.src cell) st.ds).2 = .mem h := hm
  rw [this] at hs
  exact topRun_quiet e _ _ (fun d hdm => hd d hdm) hs

/-- An effect with no dependency is never scheduled by a program at the top level
  (sec-markreactions). -/
theorem top_quiet_nodeps (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h) (body : M P Unit)
    (e : Nat) (hd : st.effDeps e = []) (hs : e ∈ (topRun g (top body) st).sched) : e ∈ st.sched :=
  top_quiet st h hm body e (fun d hdm => by rw [hd] at hdm; cases hdm) hs

end quiet

end SvelteReactivity.StateExt.Rows46Fin
