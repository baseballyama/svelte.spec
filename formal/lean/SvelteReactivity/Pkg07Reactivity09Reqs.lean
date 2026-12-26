/-
  Annex D.1, package 07-reactivity-09: the requirements about owned sources (reactivity.owned.derived,
  reactivity.owned.effect-sync, reactivity.owned.nested-effect), for every history of the machine from its initial state.
  The other requirements of the package are stated by the theorems of `Pkg07Reactivity09Check.lean` and
  `Pkg07Reactivity09Rerun.lean`.

  Clause references: those of `Pkg07Reactivity09Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity09Rerun

namespace SvelteReactivity.Pkg07Reactivity09

open SvelteReactivity

variable {V : Type} {cf : Cfg V}

/-- The states between the operations of a history satisfy the invariants, and so does every state inside an operation. -/
theorem reachable_inv {n : Nat} {ops : List (Op V)} {t : Task V} {m : Nat} :
    Inv (steps cf n ops (init cf)) ∧ Inv (go cf m t (steps cf n ops (init cf))).1 :=
  ⟨steps_inv n ops (init_inv cf), go_inv m t (steps_inv n ops (init_inv cf))⟩

/-- **A signal created while a derived is evaluated is not a dependency of that derived**, although the evaluation reads it, and the
  evaluation may write it (reactivity.owned.derived). `F` is the evaluation, `s` a source or a derived that it creates:
  at no point of the evaluation is `s` recorded, a write to it passes CheckMutation there, and the [[Deps]] that
  the derived has after the evaluation do not contain it. -/
theorem owned_derived {n m : Nat} {d : Nat} {p q : Prog V} {st st' : St V} (h : Inv st) (ha : Arrives cf n p (beginD d st) m q st') {s : Sig}
    (ho : Ev.own st.nr s ∈ st'.log) :
    (∃ F rest, st'.runs = F :: rest ∧ F.id = st.nr ∧ hasSig F.acc s = false ∧
      ∀ u i, s = .src i → checkMutation u i st' = none) ∧
    ∀ {b : St V}, Later cf st' b → (b.ders d).last = some st.nr → hasSig (b.ders d).deps s = false := by
  have hi : Inv (beginD d st) := (Step.one (cf := cf) (fl := false) (.beginD d)).inv h
  have hI' := ha.steps.inv hi
  obtain ⟨G, rest', h1, h2, _, _⟩ := arrive_run rfl ha hi
  refine ⟨⟨G, rest', h1, h2, ?_, fun u i hs => owned_passes hi rfl ha (hs ▸ ho)⟩, fun hb hl => ?_⟩
  · refine Bool.eq_false_iff.mpr (fun hc => ?_)
    exact ((run_deps hI' (by rw [h1]; exact List.mem_cons_self) s).mp hc).2 (by rw [h2]; exact ho)
  · refine Bool.eq_false_iff.mpr (fun hc => ?_)
    exact ((derived_deps (hb.inv hI') hl s).mp hc).2 (later_log hb _ ho)
where
  later_log {a b : St V} (h : Later cf a b) : ∀ x, x ∈ a.log → x ∈ b.log := by
    induction h with
    | refl => exact fun _ h => h
    | step _ s ih => intro x hx; obtain ⟨l, e⟩ := step_log s; rw [e]; exact List.mem_append_left _ (ih x hx)
    | out _ y ih => intro x hx; exact List.mem_append_left _ (ih x hx)
    | abandon _ ih => intro x hx; exact List.mem_append_left _ (ih x hx)

/-- **A signal created while an effect runs is not a dependency of that effect** (reactivity.owned.effect-sync, first part): the
  same for a source, and for a derived declared during the run. The second part is `owned_writes_quiet`. -/
theorem owned_effect {n m : Nat} {fl : Bool} {e : Nat} {p q : Prog V} {st st' : St V} (h : Inv st) (hd : (st.effs e).dead = false)
    (hf : fl = true ∨ fresh (st.effs e) = true) (ha : Arrives cf n p (beginE e st) m q st') {s : Sig} (ho : Ev.own st.nr s ∈ st'.log) :
    (∃ F rest, st'.runs = F :: rest ∧ F.id = st.nr ∧ hasSig F.acc s = false ∧
      ∀ u i, s = .src i → checkMutation u i st' = none) ∧
    ∀ {b : St V}, Later cf st' b → (b.effs e).last = some st.nr → hasSig (b.effs e).deps s = false := by
  have hi := beginE_inv h hd hf
  have hI' := ha.steps.inv hi
  obtain ⟨G, rest', h1, h2, _, _⟩ := arrive_run rfl ha hi
  refine ⟨⟨G, rest', h1, h2, ?_, fun u i hs => owned_passes hi rfl ha (hs ▸ ho)⟩, fun hb hl => ?_⟩
  · refine Bool.eq_false_iff.mpr (fun hc => ?_)
    exact ((run_deps hI' (by rw [h1]; exact List.mem_cons_self) s).mp hc).2 (by rw [h2]; exact ho)
  · refine Bool.eq_false_iff.mpr (fun hc => ?_)
    exact ((effect_deps (hb.inv hI') hl s).mp hc).2 (owned_derived.later_log hb _ ho)

/-- **An owned signal is an ordinary signal for every other run** (reactivity.owned.nested-effect): run `r` created `s`, and the last run
  `r'` of effect `c`, another run, read `s` outside `untrack`; then `c` depends on `s`. -/
theorem child_depends {st : St V} (h : Inv st) {c r r' : Nat} {s : Sig} (ho : Ev.own r s ∈ st.log) (hl : (st.effs c).last = some r') (hne : r' ≠ r)
    (hr : Ev.read r' s false ∈ st.log) : hasSig (st.effs c).deps s = true :=
  (effect_deps h hl s).mpr ⟨hr, fun hx => hne (h.l.uniq r' r s hx ho)⟩

/-- **A child effect that reads a source of the run of its parent runs again when the source changes** (reactivity.owned.nested-effect):
  `written_reruns` for an owned source. The runs of the parent and of the child are distinct runs, because every
  run has its own number (`InvL`). -/
theorem child_reruns {n : Nat} {st s1 s2 : St V} {o : Out V} {i c r r' : Nat} {v : V} (h : Inv st) (ho : Ev.own r (.src i) ∈ st.log)
    (hlast : (st.effs c).last = some r') (hne : r' ≠ r) (hread : Ev.read r' (.src i) false ∈ st.log)
    (hd : (st.effs c).dead = false) (hk : (st.effs c).kind ≠ .eager) (hl : (st.effs c).lost = false) (hr : st.runningRx (.eff c) = false)
    (hs : Later cf (wr i v st) s1) (hid : s1.runs = []) (hf : go cf n .flush s1 = (s2, .ok o)) :
    ∃ l, s2.log = (wr i v st).log ++ l ∧ ((∃ r, Ev.start r (.eff c) ∈ l) ∨ (s2.effs c).dead = true ∨ Ev.fail c ∈ l) :=
  written_reruns h (of_decide_eq_true (h.l.ownlt r _ ho).2) hd hk hl hr (child_depends h ho hlast hne hread) hs hid hf

end SvelteReactivity.Pkg07Reactivity09
