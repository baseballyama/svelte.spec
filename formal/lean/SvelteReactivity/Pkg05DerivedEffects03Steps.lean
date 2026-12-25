/-
  Annex D.1, package 05-derived-effects-03: what the operations keep, for every sequence of operations.

  * `steps_good`: the invariant `Good` holds in every reachable state, so the theorems about a state of
    the package apply to every state that `svelte-model pkg-05-derived-effects-03` reaches.
  * `self_reference`: in the log of every sequence of operations, no derived is evaluated while it is
    being evaluated, no attempt to bring such a derived up to date completes, and no read of it returns a
    value, except the last value of a derived whose owner was destroyed or paused (req
    derived.self-reference, sec-executederived).
  * `fixed_forever`: a derived that has a value and no dependencies is never evaluated again, never
    warns, and keeps its value (req derived.inert.unevaluated).

  Clause references: sec-flushbatch, sec-destroyeffect, sec-pauseeffect, sec-internalset.
-/
import SvelteReactivity.Pkg05DerivedEffects03Teardown

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg05DerivedEffects03

open SvelteReactivity

variable {V X : Type}

/-- The invariant between operations: `Inv`, and the dependencies of the effects exist. -/
structure Good (st : St V X) : Prop where
  inv : Inv st
  eff : ∀ e, ∀ p ∈ (st.effs e).deps, st.has p.sig = true

/-- The derived has a value and no dependencies. -/
def Fixed (st : St V X) (d : Nat) : Prop := (st.ders d).val.isSome = true ∧ (st.ders d).deps = []

theorem Fixed.cur {st : St V X} {d : Nat} (h : Fixed st d) : Cur st (.der d) :=
  .der d h.1 (by rw [h.2]; simp) (by rw [h.2]; simp)

/-- What every operation keeps. -/
structure Nx (st st' : St V X) : Prop where
  good : Good st'
  nd : st.nd ≤ st'.nd
  fixed : ∀ d, Fixed st d → st'.ders d = st.ders d
  log : ∃ L, st'.log = st.log ++ L ∧ ScanOk [] L ∧ ∀ d, Fixed st d → Ev.eval d ∉ L ∧ Ev.warn d ∉ L

theorem Nx.refl {st : St V X} (h : Good st) : Nx st st :=
  ⟨h, Nat.le_refl _, fun _ _ => rfl, ⟨[], by simp, .nil _, by simp⟩⟩

theorem Nx.trans {a b d : St V X} (h1 : Nx a b) (h2 : Nx b d) : Nx a d := by
  obtain ⟨L1, e1, s1, f1⟩ := h1.log
  obtain ⟨L2, e2, s2, f2⟩ := h2.log
  have hk : ∀ m, Fixed a m → Fixed b m := fun m hm => by unfold Fixed; rw [h1.fixed m hm]; exact hm
  refine ⟨h2.good, Nat.le_trans h1.nd h2.nd, fun m hm => (h2.fixed m (hk m hm)).trans (h1.fixed m hm),
    ⟨L1 ++ L2, by rw [e2, e1, List.append_assoc], s1.append s2, fun m hm => ?_⟩⟩
  have a1 := f1 m hm
  have a2 := f2 m (hk m hm)
  exact ⟨by simp [a1.1, a2.1], by simp [a1.2, a2.2]⟩

/-- A change that keeps the deriveds and the sources, and appends one event that `scan` ignores. -/
theorem nx_of {st st' : St V X} (h : Good st) (hv : st'.sver = st.sver) (hw : st'.wv = st.wv)
    (hd : st'.ders = st.ders) (hn : st'.nd = st.nd) (he : ∀ e, ∀ p ∈ (st'.effs e).deps, st.has p.sig = true)
    (hl : st'.log = st.log ∨ ∃ ev, st'.log = st.log ++ [ev] ∧ ScanOk [] [ev] ∧ (∀ d, ev ≠ .eval d) ∧ ∀ d, ev ≠ .warn d) :
    Nx st st' := by
  have hc : ∀ s, st'.curVer s = st.curVer s := by intro s; cases s <;> simp [St.curVer, hv, hd]
  have hh : ∀ s, st'.has s = st.has s := by intro s; cases s <;> simp [St.has, hn]
  refine ⟨⟨⟨fun i => by rw [hv, hw]; exact h.inv.sv i, fun d => by rw [hd, hw]; exact h.inv.dv d,
    fun d p hp => by rw [hd] at hp; rw [hh, hc]; exact h.inv.dep d p hp, fun d hd' => by
      rw [hn] at hd'; rw [hd]; exact h.inv.new d hd'⟩, fun e p hp => by rw [hh]; exact he e p hp⟩,
    Nat.le_of_eq hn.symm, fun d _ => by rw [hd], ?_⟩
  rcases hl with hl | ⟨ev, hl, hs, h1, h2⟩
  · exact ⟨[], by simp [hl], .nil _, by simp⟩
  · exact ⟨[ev], hl, hs, fun d _ => ⟨fun h => h1 d (List.mem_singleton.1 h).symm,
      fun h => h2 d (List.mem_singleton.1 h).symm⟩⟩

theorem Fr.nx {st st' : St V X} (h : Good st) (hf : Fr [] [] st st') : Nx st st' := by
  obtain ⟨L, e, s, f, w⟩ := hf.log
  refine ⟨⟨hf.inv, fun e p hp => ?_⟩, hf.nd, fun d hd => hf.cur d hd.cur,
    ⟨L, e, s, fun d hd => ⟨f d (.inr hd.cur), fun hm => (w d hm).2.2.1 hd.cur⟩⟩⟩
  rw [(hf.eff e).deps] at hp; exact hf.has (h.eff e p hp)

theorem FrT.nx {st st' : St V X} (h : Good st) (hf : FrT [] [] st st') : Nx st st' := by
  obtain ⟨L, e, s, w, f⟩ := hf.log
  refine ⟨⟨hf.inv, fun e p hp => ?_⟩, hf.nd, fun d hd => hf.ders d (fixed_lt h.inv hd.1),
    ⟨L, e, s, fun d hd => ⟨f d hd.1 hd.2, w d⟩⟩⟩
  rw [(hf.eff e).deps] at hp
  have := h.eff e p hp
  cases hs : p.sig with
  | src i => rfl
  | der m =>
    rw [hs] at this; simp only [St.has, decide_eq_true_eq] at this ⊢; exact Nat.lt_of_lt_of_le this hf.nd

theorem opens_nil (st : St V X) : Opens [] [] st := ⟨by simp, by simp⟩

theorem updsOk_nil (c : Cfg V X) (n : Nat) : UpdsOk [] [] (updD c n [] []) := upd_ok c n [] []

/-- Code called outside the evaluation of deriveds. -/
theorem run_top (c : Cfg V X) (n : Nat) (trk : Bool) (ae : Option Nat) (p : Prog V X) {st : St V X}
    (h : Good st) : RunOk [] [] st [] (runP c (get c n) trk ae p [] [] st) :=
  run_ok c (readerOk c (updsOk_nil c n)) trk ae p [] [] st h.inv (opens_nil st) (by intro p hp; cases hp)

theorem runTd_nx (c : Cfg V X) (n e : Nat) (p : Prog V X) {st : St V X} (h : Good st) :
    Nx st (runTd c n e p st).1 := by
  have h0 : Nx st ({ st with cache := fun _ => none }.emit (.td e)) :=
    nx_of h rfl rfl rfl rfl h.eff (.inr ⟨.td e, rfl, fun w => ⟨none, rfl⟩, by simp, by simp⟩)
  have h1 := (runTd_fr c n e p h.inv).nx h0.good
  exact (h0.trans h1).trans (nx_of h1.good rfl rfl rfl rfl h1.good.eff (.inl rfl))

theorem runTds_nx (c : Cfg V X) (n : Nat) : ∀ (l : List (Nat × Prog V X)) {st : St V X}, Good st →
    Nx st (runTds c n l st) := by
  intro l
  induction l with
  | nil => intro st h; exact .refl h
  | cons a rest ih =>
    obtain ⟨e, p⟩ := a
    intro st h
    have h1 := runTd_nx c n e p h
    unfold runTds
    dsimp only
    split
    · exact h1.trans (ih h1.good)
    · next x _ =>
      have h2 : Nx (runTd c n e p st).1 ((runTd c n e p st).1.emit (.out (.error x))) :=
        nx_of h1.good rfl rfl rfl rfl h1.good.eff (.inr ⟨_, rfl, fun w => ⟨none, rfl⟩, by simp, by simp⟩)
      exact (h1.trans h2).trans (ih h2.good)

theorem markUnder_nx {st : St V X} (h : Good st) (f : ER V X → ER V X) (hf : ∀ r, (f r).deps = r.deps) (e : Nat) :
    Nx st (markUnder f e st) := by
  refine nx_of h rfl rfl rfl rfl (fun a p hp => h.eff a p ?_) (.inl rfl)
  simp only [markUnder] at hp
  split at hp
  · rw [hf] at hp; exact hp
  · exact hp

theorem destroy_nx (c : Cfg V X) (n e : Nat) {st : St V X} (h : Good st) : Nx st (destroy c n e st) := by
  have h0 : Nx st { st with old := fun _ => none } := nx_of h rfl rfl rfl rfl h.eff (.inl rfl)
  have h1 := markUnder_nx h0.good (fun r => { r with dead := true }) (fun _ => rfl) e
  have h2 := runTds_nx c n (tds e st) h1.good
  exact ((h0.trans h1).trans h2).trans (nx_of h2.good rfl rfl rfl rfl h2.good.eff (.inl rfl))

theorem runE_nx (c : Cfg V X) (n e : Nat) {st : St V X} (h : Good st) : Nx st (runE c n e st).1 := by
  unfold runE
  dsimp only
  have h1 : Nx st (tdAgain c n e st) := by
    unfold tdAgain
    split
    · exact runTd_nx c n e _ h
    · exact .refl h
  generalize tdAgain c n e st = st1 at h1 ⊢
  have h2 : Nx st1 ({ st1 with running := true }.emit (.run e)) :=
    nx_of h1.good rfl rfl rfl rfl h1.good.eff (.inr ⟨_, rfl, fun w => ⟨none, rfl⟩, by simp, by simp⟩)
  have q := run_top c n true (some e) (st.effs e).fn h2.good
  generalize runP c (get c n) true (some e) (st.effs e).fn [] [] ({ st1 with running := true }.emit (.run e)) = r at q ⊢
  have h3 := (h1.trans h2).trans (q.fr.nx h2.good)
  have hfin : ∀ st', Fr [] [] r.st st' →
      Nx st (dropMuted c { st' with
        effs := fset st'.effs e { st'.effs e with ran := true, deps := resolve st' r.acc }, running := false }) := by
    intro st' hf
    have h4 := hf.nx h3.good
    refine (h3.trans h4).trans (nx_of h4.good rfl rfl rfl rfl (fun a p hp => ?_) (.inl rfl))
    by_cases ha : a = e
    · subst ha
      have hp : p ∈ resolve st' r.acc := by simpa [fset, dropMuted] using hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
      exact hf.has (q.reads b hb).1
    · simp only [dropMuted, fset_ne _ _ ha] at hp
      exact h4.good.eff a p hp
  split
  · exact hfin _ (.refl q.fr.inv)
  · next x _ =>
    have hh := (fr_handle (stk := []) (chk := []) q.fr.inv (some e) x).1
    split <;> next heq => rw [heq] at hh; exact hfin _ hh

theorem visit_nx (c : Cfg V X) (n e : Nat) {st : St V X} (h : Good st) : Nx st (visit c n e st).1 := by
  unfold visit
  dsimp only
  split
  · exact .refl h
  · split
    · exact runE_nx c n e h
    · have q := check_ok (updsOk_nil c n) (st.effs e).deps st h.inv (opens_nil st) (h.eff e)
      split <;> next st' heq => 
        rw [heq] at q
        have h1 := q.fr.nx h
        first
        | exact h1
        | (split
           · exact h1
           · exact h1.trans (runE_nx c n e h1.good))

theorem visits_nx (c : Cfg V X) (n : Nat) : ∀ (l : List Nat) {st : St V X}, Good st → Nx st (visits c n l st) := by
  intro l
  induction l with
  | nil => intro st h; exact .refl h
  | cons e rest ih =>
    intro st h
    have h1 := visit_nx c n e h
    unfold visits
    split <;> next heq => 
      rw [heq] at h1
      first
      | exact h1.trans (ih h1.good)
      | exact h1.trans (nx_of h1.good rfl rfl rfl rfl h1.good.eff
          (.inr ⟨_, rfl, fun w => ⟨none, rfl⟩, by simp, by simp⟩))

theorem write_nx (c : Cfg V X) (i : Nat) (v : V) {st : St V X} (h : Good st) : Nx st (write c i v st) := by
  unfold write
  split
  · exact .refl h
  · refine ⟨⟨⟨fun j => ?_, fun d => Nat.le_succ_of_le (h.inv.dv d), fun d p hp => ⟨?_, ?_⟩, h.inv.new⟩, ?_⟩,
      Nat.le_refl _, fun _ _ => rfl, ⟨[], by simp, .nil _, by simp⟩⟩
    · show fset st.sver i (st.wv + 1) j ≤ st.wv + 1
      have := h.inv.sv j
      by_cases hj : j = i
      · subst hj; simp
      · rw [fset_ne _ _ hj]; omega
    · have := (h.inv.dep d p hp).1
      cases hs : p.sig <;> rw [hs] at this <;> exact this
    · have := (h.inv.dep d p hp).2
      cases hs : p.sig with
      | der m => rw [hs] at this; exact this
      | src j =>
        rw [hs] at this
        show p.ver ≤ fset st.sver i (st.wv + 1) j
        have h2 := h.inv.sv j
        simp only [St.curVer] at this
        by_cases hj : j = i
        · subst hj; simp; omega
        · rw [fset_ne _ _ hj]; exact this
    · intro e p hp
      have := h.eff e p hp
      cases hs : p.sig <;> rw [hs] at this <;> exact this

/-- Every operation keeps the invariant, appends a well-bracketed log and leaves the deriveds without
  dependencies as they are. -/
theorem step_nx (c : Cfg V X) (n : Nat) (o : Op V X) {st : St V X} (h : Good st) : Nx st (step c n o st) := by
  cases o with
  | eff parent kind fn td =>
    refine nx_of h rfl rfl rfl rfl (fun a p hp => ?_) (.inl rfl)
    by_cases ha : a = st.ne
    · subst ha; simp [step, fset] at hp
    · simp only [step, fset_ne _ _ ha] at hp; exact h.eff a p hp
  | scope e p =>
    have h1 := (run_top c n false e p h).fr.nx h
    exact h1.trans (nx_of h1.good rfl rfl rfl rfl h1.good.eff
      (.inr ⟨_, rfl, fun w => ⟨none, rfl⟩, by simp, by simp⟩))
  | finish e =>
    refine nx_of h rfl rfl rfl rfl (fun a p hp => ?_) (.inl rfl)
    by_cases ha : a = e
    · subst ha; simp [step, fset] at hp; exact h.eff a p hp
    · simp only [step, fset_ne _ _ ha] at hp; exact h.eff a p hp
  | write i v => exact write_nx c i v h
  | flush =>
    have h1 := visits_nx c n (List.range st.ne) h
    exact h1.trans (nx_of h1.good rfl rfl rfl rfl h1.good.eff (.inl rfl))
  | destroy e => exact destroy_nx c n e h
  | pause e => exact markUnder_nx h (fun r => { r with inert := true }) (fun _ => rfl) e

theorem steps_nx (c : Cfg V X) (n : Nat) : ∀ (ops : List (Op V X)) {st : St V X}, Good st →
    Nx st (steps c n ops st) := by
  intro ops
  induction ops with
  | nil => intro st h; exact .refl h
  | cons o rest ih => intro st h; have h1 := step_nx c n o h; exact h1.trans (ih h1.good)

theorem init_good (c : Cfg V X) (vals : Nat → V) : Good (init c vals) :=
  ⟨⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, by simp [init], fun _ _ => ⟨rfl, rfl, rfl⟩⟩, by simp [init]⟩

/-- Every reachable state satisfies the invariant. -/
theorem steps_good (c : Cfg V X) (n : Nat) (ops : List (Op V X)) (vals : Nat → V) :
    Good (steps c n ops (init c vals)) := (steps_nx c n ops (init_good c vals)).good

/-- **A derived never observes itself** (req derived.self-reference). In the log of every sequence of
  operations, for every graph (cyclic or not), every program (whether or not it catches exceptions) and
  every mode, `scan` accepts: an evaluation of a derived never starts while the same derived is being
  evaluated, every UpdateDerived of a derived that is being evaluated throws, and so does the read that
  performed it, except if `derived_inert` was emitted for it (step 2 of sec-executederived, when the
  run destroyed the owner, for example through an error boundary). -/
theorem self_reference (c : Cfg V X) (n : Nat) (ops : List (Op V X)) (vals : Nat → V) :
    ∃ w, scan [] none (steps c n ops (init c vals)).log = some ([], w) := by
  obtain ⟨L, e, s, -⟩ := (steps_nx c n ops (init_good c vals)).log
  obtain ⟨w, hw⟩ := s none
  exact ⟨w, by rw [e]; exact hw⟩

/-- **A value without dependencies is final** (req derived.inert.unevaluated): after any operations
  (writes, flushes, destructions, reads by any code, teardown functions included), the record of the
  derived is the same, its function was not called again and no `derived_inert` was emitted for it. -/
theorem fixed_forever (c : Cfg V X) (n : Nat) (ops : List (Op V X)) {st : St V X} (h : Good st) {d : Nat}
    (hd : Fixed st d) : (steps c n ops st).ders d = st.ders d ∧
    ∃ L, (steps c n ops st).log = st.log ++ L ∧ Ev.eval d ∉ L ∧ Ev.warn d ∉ L := by
  have q := steps_nx c n ops h
  obtain ⟨L, e, -, f⟩ := q.log
  exact ⟨q.fixed d hd, L, e, f d hd⟩

end SvelteReactivity.Pkg05DerivedEffects03
