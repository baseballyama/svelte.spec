/-
  Annex D.12 (SvelteElements), package "19-custom-elements-04": the creation of an instance with its
  first reflection (ce.reflect.initial), and an element that is disconnected and connected again
  (ce.lifecycle.reconnect).
-/
import SvelteElements.Pkg19CustomElements04Props

namespace SvelteElements.Pkg19CustomElements04

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Pkg19CustomElements03

variable {V : Type}

/-! ## The first reflection -/

/-- ce.reflect.initial, over every program `ss` that leaves a connected element without instance
    whose next microtask is the creation: when that microtask has run, and before any other one, the
    attribute of every reflected declared prop is the current value of the prop, converted. The
    value is the stored one (`given`: undefined selects the fallback), whether a property, an
    attribute or an earlier reflection stored it; without a stored value, an own property or an
    attribute for it, it is the fallback value (or undefined). -/
theorem reflect_initial (P : PComp V) (O : Oracle V) (E : EqLaws O) (D : Distinct P)
    (ss : List (LStep V)) (x y : PHost V) (hrun : runQ P O PHost.new ss = .ok x)
    (hi : x.h.inst = none) (hc : x.h.connected = true) (ts : List Task)
    (hq : x.h.queue = .create :: ts) (h : stepQ P O x .micro = .ok y) (d : PropDef)
    (hd : d ∈ P.defs) (hr : P.reflects d = true) :
    (∃ j, y.h.inst = some j) ∧ Reflected P O y d (getPropP P O y d.name) ∧
      (∀ v, getAttr d.name x.h.data = some v → getPropP P O y d.name = given P O d.name v) ∧
      (getAttr d.name x.h.data = none → (∀ p ∈ x.h.attrs, propNameL P.low P.defs p.1 ≠ d.name) →
        getPropP P O y d.name = (P.fallback d.name).getD O.undefined) := by
  have hx := run_inv P O E ss _ x hrun (Inv.new P O)
  have h1 : createP P O (withQueue x ts) = .ok y := by
    unfold stepQ microP at h
    dsimp only at h
    rw [hq] at h
    exact h
  have hrec := defOf_mem hd
  have hdecl := reflects_declared hr
  obtain ⟨_, _, _, _, _, a4, _⟩ := create_full P O (withQueue x ts) y hi hc hx.own h1
  refine ⟨⟨_, a4⟩, effect_writes P O D x y hx.own (.create ts hi hc h1) d hd hr, fun v hv => ?_,
    fun hn ha => ?_⟩
  · obtain ⟨j, j1, j2, _⟩ := create_given P O (withQueue x ts) y hi hc hx.own h1 d.name v hv
    rw [getPropP_inst P O y j j1 d.name hrec hdecl]
    exact (j2 hdecl).1
  · obtain ⟨j, j1, _, j3⟩ := create_absent P O (withQueue x ts) y hi hc h1 d.name hn
      (hx.own d hd) ha
    rw [getPropP_inst P O y j j1 d.name hrec hdecl]
    exact (j3 hdecl).1

/-! ## Reconnection -/

/-- An element with the attributes, the stored values and the own properties of `x` and without
    instance, as it is before its first connection; `gen` numbers its next instance. It has no part
    for the state of an instance. -/
def unconnected (x : PHost V) (gen : Nat) : PHost V :=
  ⟨{ attrs := x.h.attrs, data := x.h.data, own := x.h.own, inst := none, connected := false,
     queue := [], nextGen := gen }, []⟩

/-- The creation does not depend on the props that were bound in an earlier instance
    (sec-initializeprop step 2). -/
theorem create_bound_free (P : PComp V) (O : Oracle V) (h : Host V) (b c : List String)
    (hi : h.inst = none) (hc : h.connected = true) : createP P O ⟨h, b⟩ = createP P O ⟨h, c⟩ := by
  unfold createP
  simp only [hi, hc, Option.isNone_none, Bool.and_self, ↓reduceIte]

/-- After the creation and its flush, a prop still has the value it was created with. -/
theorem created_flush (P : PComp V) (O : Oracle V) (E : EqLaws O) (y z : PHost V)
    (hy : Inv P O y) (h : Flushes P O y z) (n : String) (v : V)
    (hcl : ∀ j, y.h.inst = some j → j.restChanged = false) (hc : CreatedWith P O y n v) :
    CreatedWith P O z n v ∧ ∀ j, y.h.inst = some j → ∃ k, z.h.inst = some k ∧ k.gen = j.gen := by
  obtain ⟨j, j1, j2, j3, j4⟩ := hc
  obtain ⟨q, hf⟩ := h
  obtain ⟨h1, h2⟩ := flushP_ok hf
  obtain ⟨k, k1, k2, k3, k4, k5, _⟩ := flush_inst _ O E.same (withQueue y q).h z.h j j1 (hy.inst j j1).1 h1
  refine ⟨⟨k, k1, fun hd => ?_, fun hd => ?_, fun hv => by rw [k2]; exact j4 hv⟩, fun j' hj' => ?_⟩
  · rw [h2]
    refine ⟨(k4 n).trans (j2 hd).1, ?_⟩
    rw [k5]
    exact (snapD P O _ j n hd).trans (congrArg some (j2 hd).1)
  · refine ⟨by rw [k2]; exact (j3 hd).1, ?_⟩
    rw [k5]
    refine (snapU P O _ j n hd).trans ?_
    rw [hcl j j1]; exact (j3 hd).2
  · rw [j1] at hj'; cases hj'
    exact ⟨k, k1, k3⟩

/-- ce.lifecycle.reconnect, over every program `ss` after which the element has an instance `i` and
    nothing is pending. The element is disconnected and the microtasks run: the instance is
    destroyed, and the stored values, the attributes and the own properties stay (`x1`). It is then
    connected again and the microtasks run (`y`):

    * a new instance is created, with a later number;
    * this is what happens when an element that never had an instance, with these stored values,
      attributes and own properties, is connected (`unconnected`): nothing else of the destroyed
      instance is passed on;
    * every prop with a stored value `v` has it (a declared prop its fallback for undefined). -/
theorem reconnect (P : PComp V) (O : Oracle V) (E : EqLaws O) (ss : List (LStep V)) (x : PHost V)
    (hrun : runQ P O PHost.new ss = .ok x) (i : Inst V) (hi : x.h.inst = some i)
    (hq : x.h.queue = []) :
    ∃ x1, settleP P O (disconnectP x) = .ok x1 ∧ x1.h.inst = none ∧ x1.h.data = x.h.data ∧
      x1.h.attrs = x.h.attrs ∧ x1.h.own = x.h.own ∧
      settleP P O (connectP x1) = settleP P O (connectP (unconnected x x.h.nextGen)) ∧
      ∀ y, settleP P O (connectP x1) = .ok y →
        (∃ j, y.h.inst = some j ∧ i.gen < j.gen) ∧
        ∀ n v, getAttr n x.h.data = some v → CreatedWith P O y n v := by
  have hx := run_inv P O E ss _ x hrun (Inv.new P O)
  obtain ⟨x1, hx1⟩ : ∃ x1 : PHost V, x1 = { x with h := { x.h with
    inst := none, connected := false, queue := [] } } := ⟨_, rfl⟩
  have hs1 : settleP P O (disconnectP x) = .ok x1 := by
    rw [hx1]
    simp [settleP, disconnectP, disconnect, hq, drainP, runTaskP, destroy, hi, bind, Except.bind,
      pure, Except.pure]
  refine ⟨x1, hs1, by rw [hx1], by rw [hx1], by rw [hx1], by rw [hx1], ?_, fun y hy => ?_⟩
  · rw [hx1]
    have e : ∀ b : List String, settleP P O (connectP { unconnected x x.h.nextGen with bound := b }) =
        (createP P O ⟨{ (unconnected x x.h.nextGen).h with connected := true }, b⟩ >>= drainP P O 3) := by
      intro b
      simp [settleP, connectP, connect, drainP, runTaskP, unconnected]
    exact (e x.bound).trans ((congrArg (· >>= drainP P O 3)
      (create_bound_free P O _ x.bound [] rfl rfl)).trans (e []).symm)
  · have hn1 : x1.h.inst = none := by rw [hx1]
    have hq1 : x1.h.queue = [] := by rw [hx1]
    have hg1 : x1.h.nextGen = x.h.nextGen := by rw [hx1]
    have hd1 : x1.h.data = x.h.data := by rw [hx1]
    have hinv1 : Inv P O x1 := by
      rw [hx1]
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), hx.own⟩
    obtain ⟨z, hz, hf⟩ := settle_create P O x1 y hn1 hq1 hy
    have hci : Inv P O (connected x1) :=
      ⟨fun j hj => hinv1.inst j hj, fun j hj => (by
        have : x1.h.inst = some j := hj
        rw [hn1] at this; cases this), hinv1.own⟩
    have hzi := inv_create P O (connected x1) z hz hci
    obtain ⟨_, r, _, _, _, a4, _⟩ := create_full P O (connected x1) z hn1 rfl hinv1.own hz
    have hfl : Flushes P O z y := ⟨[], hf⟩
    obtain ⟨_, k1⟩ := flushP_ok hf
    constructor
    · obtain ⟨_, ⟨k, z1, _, _, z4, _⟩, _⟩ := flush_reflects _ O { z.h with queue := [] } _ _ a4 (flushP_ok hf).1
      refine ⟨k, z1, ?_⟩
      rw [z4]
      show i.gen < x1.h.nextGen
      rw [hg1]; exact (hx.inst i hi).2
    · intro n v hv
      refine (created_flush P O E z y hzi hfl n v (fun j hj => ?_)
        (create_given P O (connected x1) z hn1 rfl hinv1.own hz n v (by
          show getAttr n x1.h.data = some v
          rw [hd1]; exact hv))).1
      exact create_rest P O (connected x1) z hn1 rfl hz j hj

/-- ce.lifecycle.reconnect, on what the component assigned: after any program with nothing pending, the
    component assigns `v` to a declared prop `n` and a flush follows (`x2`). An assignment to a
    prop that is not reflected is not stored: the stored value of `n` is the one before. For a
    reflected prop, when the assignment is a change (as in `assign_reflected`), the stored value is
    the new value of the prop. With `reconnect`, the next instance has the old value of the first and
    the new value of the second. -/
theorem assigned_stored (P : PComp V) (O : Oracle V) (E : EqLaws O) (D : Distinct P)
    (ss : List (LStep V)) (x x2 : PHost V) (hrun : runQ P O PHost.new ss = .ok x)
    (hq : Task.flush ∉ x.h.queue) (i : Inst V) (hi : x.h.inst = some i) (n : String) (v : V)
    (hf : Flushes P O (assignP P O x n v) x2) :
    (P.reflectsName n = false → getAttr n x2.h.data = getAttr n x.h.data) ∧
    ∀ d ∈ P.defs, d.name = n → P.reflects d = true →
      (if x.bound.contains n then O.safeEq ((getAttr n i.props).getD O.undefined) v = false
        else O.sameValue (localV P n v) (getPropP P O x n) = false) →
      getAttr n x2.h.data = some (getPropP P O (assignP P O x n v) n) := by
  refine ⟨fun hn => ?_, fun d hd he hr hc => ?_⟩
  · obtain ⟨q, hf⟩ := hf
    have hdata := (assign_frame P O x n v).1
    obtain ⟨hf', _⟩ := flushP_ok hf
    rw [← hdata]
    cases hj : (assignP P O x n v).h.inst with
    | none =>
      have := (flush_frame _ O _ _ hf').2.2.2.2 hj
      rw [this]; rfl
    | some j =>
      obtain ⟨_, _, r1, r2⟩ := flush_reflects _ O (withQueue (assignP P O x n v) q).h _ j hj hf'
      cases hd : (evalAll (instComp P (assignP P O x n v).bound) O j P.declared).changed with
      | false => rw [(r2 hd).2]; rfl
      | true =>
        have hr := r1 hd
        unfold reflect at hr
        simp only at hr
        obtain ⟨⟨as, dd⟩, h3, h4⟩ := except_bind_ok hr
        simp only [pure, Except.pure, Except.ok.injEq] at h4
        rw [← h4]
        refine reflectL_frame_data _ O _ n P.defs _ _ as dd h3 fun d hd hr he => ?_
        have := reflectsName_of (P := P) hd hr
        rw [he, hn] at this; cases this
  · subst he
    obtain ⟨_, _, h3, _⟩ := assign_reflected P O E D ss x x2 hrun hq i hi d hd hr v hc hf
    exact h3.2.1

end SvelteElements.Pkg19CustomElements04
