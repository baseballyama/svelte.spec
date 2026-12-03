/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-ext): the deriveds of the base machine
  are deriveds of the extended machine, and the two machines agree.

  A graph of the base machine (`Graph`, `Basic.lean`) is a graph of the extended machine whose
  programs make only tracked reads, never throw and never call `getAbortSignal()` (`ofBase`). On
  such a graph, and while no derived is assigned, the extended machine computes the meaning
  `trueVal` of every signal, which Theorem B' (`pull`) proves the base machine computes; so the two
  machines return the same value for every Get (`get_agree_base`).

  Clause references: sec-get, sec-updatederived, sec-annex-d-lean-values.
-/
import SvelteReactivity.MachineDerivedProofs
import SvelteReactivity.Theorems

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XM

open SvelteReactivity

variable {V X R : Type} [Inhabited V] [DecidableEq V]

/-- A program of the base machine (`Prog`) as a program of the extended machine: a read continues
  with the value read; the error branch does not arise, since no derived of such a graph holds an
  error. -/
def liftP : Prog V → XProg V X
  | .pure v => .ret v
  | .read s k => .read s (fun r => match r with
    | .ok v => liftP (k v)
    | .error _ => .ret default)

/-- The graph of the base machine as a graph of the extended machine (sec-reactivity-signals); the
  oracles of the extended machine (IsStrictlyEqual, the stale reaction error) are parameters. -/
def ofBase (bg : Graph V) (strictEq : V → V → Bool) (stale : R) (isError : R → Bool) : XGraph V X R :=
  { fn := fun d => liftP (bg.fn d), srcEq := bg.srcEq, strictEq := strictEq, stale := stale,
    isError := isError }

theorem liftP_below {n : Nat} : ∀ (q : Prog V), q.Below n → (liftP q : XProg V X).Below n
  | .pure _, _ => trivial
  | .read s k, h => by
    rw [liftP, XProg.Below]
    refine ⟨h.1, fun r => ?_⟩
    cases r with
    | ok v => exact liftP_below (k v) (h.2 v)
    | error _ => trivial

theorem ofBase_acyclic {bg : Graph V} (hbg : bg.Acyclic) (se : V → V → Bool) (stale : R)
    (ie : R → Bool) : (ofBase bg se stale ie : XGraph V X R).Acyclic :=
  fun d => liftP_below (bg.fn d) (hbg d)

/-- The lifted program computes the base program when its tracked reads are answered by values. -/
theorem liftP_eval (o u : Sig → Except X V) (ρ : Sig → V) : ∀ (q : Prog V),
    (∀ s ∈ (liftP q : XProg V X).treads o u, o s = .ok (ρ s)) →
    (liftP q : XProg V X).eval o u = .ok (q.eval ρ)
  | .pure _, _ => rfl
  | .read s k, h => by
    have hs : o s = .ok (ρ s) := h s (by simp [liftP, XProg.treads])
    have h' : ∀ s' ∈ (liftP (k (ρ s)) : XProg V X).treads o u, o s' = .ok (ρ s') := by
      intro s' hs'
      apply h s'
      simp only [liftP, XProg.treads, hs]
      exact List.mem_cons_of_mem _ hs'
    simp only [liftP, XProg.eval, hs, Prog.eval]
    exact liftP_eval o u ρ (k (ρ s)) h'

/-- The source values of a state of the extended machine, as the source store of the base machine. -/
def DS.src (st : DS V X R) : Src V := ⟨st.sval, st.sver⟩

/-- **Agreement of the deriveds.** On a graph of the base machine, in a state of the invariant
  where no derived is assigned, every up-to-date derived holds the meaning `trueDer` of the base
  machine for the current source values (sec-annex-d-lean-values). -/
theorem agree {bg : Graph V} (hbg : bg.Acyclic) {se : V → V → Bool} {stale : R} {ie : R → Bool}
    {st : DS V X R} (hi : Inv (ofBase bg se stale ie) st) (hna : ∀ j, st.asg j = false) :
    ∀ j, fresh st (.der j) → st.dval j = some (.ok (trueDer bg st.src j))
  | j, hf => by
    obtain ⟨hc, hreads⟩ := consistency (ofBase bg se stale ie) hi hf (hna j)
    rw [hc]
    congr 1
    have hv : ∀ s ∈ ((ofBase bg se stale ie : XGraph V X R).fn j).treads st.cur (oracleR (st.ureads j)),
        st.cur s = .ok (trueVal bg st.src s) := by
      intro s hs
      obtain ⟨d, hd, hds⟩ := hreads s hs
      cases s with
      | src i => rfl
      | der m =>
        have hf' := hf
        rw [fresh_der] at hf'
        obtain ⟨hmj, hfm⟩ := (hf'.2.2 d hd).2 m hds
        have := agree hbg hi hna m hfm
        simp only [DS.cur, this, Option.getD_some, trueVal]
    exact (liftP_eval _ _ (trueVal bg st.src) (bg.fn j) hv).trans (by rw [trueDer_eq bg hbg st.src j])
termination_by j => j

/-- **The extended machine computes the meanings of the base machine.** On a graph of the base
  machine, from a state of the invariant where no derived is assigned, Get of any signal returns
  its meaning `trueVal` (Theorem B' of sec-annex-d-lean-theorems for the base machine). -/
theorem get_agree {bg : Graph V} (hbg : bg.Acyclic) {se : V → V → Bool} {stale : R} {ie : R → Bool}
    {st : DS V X R} (hi : Inv (ofBase bg se stale ie) st) (hna : ∀ j, st.asg j = false) (s : Sig) :
    (get (ofBase bg se stale ie) s st).2 = .ok (trueVal bg st.src s) := by
  cases s with
  | src i => rfl
  | der j =>
    have hu := upd_ok (ofBase bg se stale ie) (ofBase_acyclic hbg se stale ie) j st hi
    have hna' : ∀ m, (upd (ofBase bg se stale ie) j st).asg m = false := by
      intro m
      cases h : (upd (ofBase bg se stale ie) j st).asg m
      · rfl
      · have := hu.mono.asgF m h; rw [hna m] at this; cases this
    have hsrc : (upd (ofBase bg se stale ie) j st).src = st.src := by
      simp only [DS.src, hu.mono.frame.sval, hu.mono.frame.sver]
    have := agree hbg hu.mono.inv hna' j hu.fresh
    simp only [get, DS.cur, this, Option.getD_some, trueVal, hsrc]

/-- **The two machines agree** (sec-annex-d-lean-machine-ext). For a graph of the base machine
  that satisfies the hypotheses of the base theorems, a reachable state of the base machine and a
  state of the extended machine with the same source values, in which no derived is assigned,
  Get of every signal returns the same value in both machines. -/
theorem get_agree_base {bg : Graph V} (hbg : bg.Acyclic) (hstd : bg.Std) {bst : St V}
    (hr : Reachable bg bst) {se : V → V → Bool} {stale : R} {ie : R → Bool} {st : DS V X R}
    (hi : Inv (ofBase bg se stale ie) st) (hna : ∀ j, st.asg j = false) (hval : st.sval = bst.src.val)
    (s : Sig) :
    (get (ofBase bg se stale ie) s st).2 = .ok (SvelteReactivity.get bg bst.src s bst.ds).2 := by
  rw [get_agree hbg hi hna s, pull hbg hstd hr s]
  congr 1
  have e : ∀ (a b : Src V), a.val = b.val → ∀ s, trueVal bg a s = trueVal bg b s := by
    intro a b hab s
    have hd : ∀ j, trueDer bg a j = trueDer bg b j := by
      intro j
      induction j using Nat.strongRecOn with
      | _ j ih =>
        rw [trueDer, trueDer]
        congr 1
        funext s
        cases s with
        | src i => simp [hab]
        | der m =>
          by_cases h : m < j
          · simp [h, ih m h]
          · simp [h]
    cases s with
    | src i => simp [trueVal, hab]
    | der j => exact hd j
  exact e _ _ hval s

end SvelteReactivity.XM
