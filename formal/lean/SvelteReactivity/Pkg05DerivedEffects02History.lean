/-
  Annex D.1, package 05-derived-effects-02: histories of the machine of `Pkg05DerivedEffects02Machine.lean`:
  every operation (a declaration, an event handler, a flush, a disconnection) keeps the invariant and is a
  step (`Later`), so two states of a history are related whatever happens between them.

  Clause references: sec-flushbatch, sec-runeffect, sec-isdirty, sec-commitdependencies,
  sec-removereaction, sec-initializederiveddeclarator.
-/
import SvelteReactivity.Pkg05DerivedEffects02Update

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects02

open SvelteReactivity SvelteReactivity.Values

variable {P : Type} [DecidableEq P]

/-- The invariant of a program with effects: that of the store, and the [[Deps]] of effects are not newer
  than the current versions. -/
structure WInv (N : Ora P) (w : W P) : Prop where
  st : Inv N w.st
  recs : ∀ e, RecOK w.st (w.edeps e)

/-- An effect did not run between `a` and `b`, or it ran and either it had never run or a recorded
  dependency has a newer version in `b` (sec-isdirty). -/
def EffStep (e : Nat) (a b : W P) : Prop :=
  (b.eruns e = a.eruns e ∧ b.edeps e = a.edeps e ∧ b.eran e = a.eran e) ∨
  (a.eruns e < b.eruns e ∧ (a.eran e = false ∨ ∃ dp ∈ a.edeps e, dp.ver < b.st.d.curVer dp.sig))

/-- `b` is a later state than `a`. -/
structure Later (a b : W P) : Prop where
  st : Grows a.st b.st
  eff : ∀ e, EffStep e a b

theorem EffStep.refl (e : Nat) (a : W P) : EffStep e a a := .inl ⟨rfl, rfl, rfl⟩

theorem Later.refl (a : W P) : Later a a := ⟨Grows.refl _, fun e => EffStep.refl e a⟩

theorem Later.trans {a b c : W P} (h1 : Later a b) (h2 : Later b c) : Later a c := by
  refine ⟨h1.st.trans h2.st, fun e => ?_⟩
  rcases h1.eff e with ⟨x1, x2, x3⟩ | ⟨x1, x2⟩
  · rcases h2.eff e with ⟨y1, y2, y3⟩ | ⟨y1, y2⟩
    · exact .inl ⟨y1.trans x1, y2.trans x2, y3.trans x3⟩
    · exact .inr ⟨by omega, by rw [← x2, ← x3]; exact y2⟩
  · refine .inr ⟨?_, ?_⟩
    · rcases h2.eff e with ⟨y1, _⟩ | ⟨y1, _⟩ <;> omega
    · rcases x2 with h | ⟨dp, hd, h⟩
      · exact .inl h
      · exact .inr ⟨dp, hd, Nat.lt_of_lt_of_le h (h2.st.ver _)⟩

/-- A step of the store alone. -/
theorem Later.ofSt {N : Ora P} {w : W P} (hw : WInv N w) {s : St P} (hg : Grows w.st s) (hi : Inv N s) :
    WInv N { w with st := s } ∧ Later w { w with st := s } :=
  ⟨⟨hi, fun e => (hw.recs e).mono hg⟩, ⟨hg, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩⟩

/-- A program run by an event handler or an effect (sec-updatereaction). -/
theorem prog_ok (g : Graph P) {m : Mode} (c : Code P) (st : St P) (hi : Inv g.N st) :
    Grows st (exec g.N (upd g) m c st {}).st ∧ Inv g.N (exec g.N (upd g) m c st {}).st ∧
      RecOK (exec g.N (upd g) m c st {}).st (exec g.N (upd g) m c st {}).run.acc := by
  have h := exec_ok (m := m) (n := st.nsrc) (fun j _ => upd_ok g j) c st {} (Pre.start m hi (Nat.le_refl _))
  exact ⟨h.grows, h.inv, h.recs⟩

/-- Every list of dependencies has a bound on its deriveds. -/
theorem exists_bound (l : List (Dep (Cmp P))) : ∃ k, ∀ e ∈ l, ∀ m, e.sig = .der m → m < k := by
  induction l with
  | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | cons e l ih =>
    obtain ⟨k, hk⟩ := ih
    cases hs : e.sig with
    | src i =>
      refine ⟨k, fun e' he' m hm => ?_⟩
      rcases List.mem_cons.mp he' with h | h
      · subst h; rw [hs] at hm; cases hm
      · exact hk e' h m hm
    | der j =>
      refine ⟨max k (j + 1), fun e' he' m hm => ?_⟩
      rcases List.mem_cons.mp he' with h | h
      · subst h; rw [hs] at hm; cases hm; omega
      · have := hk e' h m hm; omega

/-- IsDirty of an effect, or of any reaction whose recorded dependencies are `l` (step 4 of sec-isdirty). -/
theorem checkAll_ok (g : Graph P) (st : St P) (hi : Inv g.N st) (l : List (Dep (Cmp P))) (hl : RecOK st l) :
    Grows st (checkDeps (upd g) l st).2 ∧ Inv g.N (checkDeps (upd g) l st).2 ∧
    ((checkDeps (upd g) l st).1 = false →
      ∀ e ∈ l, XM.fresh (checkDeps (upd g) l st).2.d e.sig ∧ (checkDeps (upd g) l st).2.d.curVer e.sig = e.ver) ∧
    ((checkDeps (upd g) l st).1 = true → ∃ e ∈ l, e.ver < (checkDeps (upd g) l st).2.d.curVer e.sig) := by
  obtain ⟨k, hk⟩ := exists_bound l
  obtain ⟨a, b, c, d⟩ := checkDeps_ok (N := g.N) (up := upd g) k st.nsrc l st hi (Nat.le_refl _)
    (fun e he m hm => ⟨hk e he m hm, (hl e he).2 m hm, upd_ok g m⟩)
  refine ⟨a.toGrows, b, c, fun h => ?_⟩
  obtain ⟨e, he, hne⟩ := d h
  have h1 := (hl e he).1
  have h2 := a.ver e.sig
  exact ⟨e, he, by omega⟩

theorem runE_ok (g : Graph P) {w0 w : W P} (hw : WInv g.N w) (e : Nat) (h0 : w0.eruns e = w.eruns e)
    (hsame : ∀ i, i ≠ e → w0.eruns i = w.eruns i ∧ w0.edeps i = w.edeps i ∧ w0.eran i = w.eran i)
    (hg : Grows w0.st w.st) (hwhy : w0.eran e = false ∨ ∃ dp ∈ w0.edeps e, dp.ver < w.st.d.curVer dp.sig) :
    WInv g.N (runE g e w) ∧ Later w0 (runE g e w) := by
  obtain ⟨a, b, c⟩ := prog_ok g (m := .effect) (g.eff e) w.st hw.st
  refine ⟨⟨b, fun i => ?_⟩, ⟨hg.trans a, fun i => ?_⟩⟩
  · simp only [runE, fset]
    split
    · exact c
    · exact (hw.recs i).mono a
  · by_cases hi : i = e
    · subst hi
      refine .inr ⟨by simp only [runE, fset_same]; omega, ?_⟩
      rcases hwhy with h | ⟨dp, hd, h⟩
      · exact .inl h
      · exact .inr ⟨dp, hd, Nat.lt_of_lt_of_le h (a.ver _)⟩
    · obtain ⟨x, y, z⟩ := hsame i hi
      exact .inl ⟨by simp [runE, fset, hi, x], by simp [runE, fset, hi, y], by simp [runE, fset, hi, z]⟩

theorem visit_ok (g : Graph P) {w : W P} (hw : WInv g.N w) (e : Nat) :
    WInv g.N (visit g w e) ∧ Later w (visit g w e) := by
  unfold visit
  by_cases hr : w.eran e = true
  · simp only [hr, ite_true]
    obtain ⟨a, b, c, d⟩ := checkAll_ok g w.st hw.st (w.edeps e) (hw.recs e)
    generalize checkDeps (upd g) (w.edeps e) w.st = q at a b c d
    obtain ⟨h1, h2⟩ := Later.ofSt hw a b
    split
    · rename_i hq
      exact runE_ok g h1 e rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) a (.inr (d hq))
    · exact ⟨h1, h2⟩
  · simp only [Bool.not_eq_true] at hr
    simp only [hr, Bool.false_eq_true, ite_false, ite_true]
    exact runE_ok g hw e rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) (Grows.refl _) (.inl hr)

theorem visits_ok (g : Graph P) : ∀ (l : List Nat) {w : W P}, WInv g.N w →
    WInv g.N (l.foldl (visit g) w) ∧ Later w (l.foldl (visit g) w)
  | [], w, hw => ⟨hw, Later.refl w⟩
  | e :: l, w, hw => by
    obtain ⟨a, b⟩ := visit_ok g hw e
    obtain ⟨c, d⟩ := visits_ok g l a
    exact ⟨c, b.trans d⟩

theorem flush_ok (g : Graph P) : ∀ (n : Nat) {w : W P}, WInv g.N w →
    WInv g.N (flush g n w) ∧ Later w (flush g n w)
  | 0, w, hw => ⟨hw, Later.refl w⟩
  | n + 1, w, hw => by
    obtain ⟨a, b⟩ := visits_ok g (List.range g.nEff) hw
    unfold flush round
    dsimp only
    split
    · exact ⟨a, b⟩
    · obtain ⟨c, d⟩ := flush_ok g n a
      exact ⟨c, b.trans d⟩

theorem declare_quiet (d : Nat) (st : St P) : Grows st (declare d st).1 ∧ (declare d st).1.d = st.d := by
  refine ⟨Grows.of_quiet rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Nat.le_refl _) rfl rfl (fun j h => ?_) (Nat.le_refl _)
    (HeapLe.refl _), rfl⟩
  simp only [declare, fset]; split
  · rfl
  · exact h

theorem disconnect_ok {N : Ora P} (d : Nat) (st : St P) (hi : Inv N st) :
    Grows st (disconnect d st) ∧ Inv N (disconnect d st) := by
  unfold disconnect
  split
  · refine ⟨⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun j => ?_, fun _ h => h,
      Nat.le_refl _, HeapLe.refl _, fun m => .inl ⟨rfl, rfl, rfl, id, fun h => ?_, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩,
      ⟨hi.sverLe, hi.dverLe, hi.depLe, hi.below, hi.seen, hi.none_iff, hi.why, hi.last, hi.prox⟩⟩
    · simp only [fset]; split <;> simp_all
    · by_cases hm : m = d
      · subst hm; exact .inr (by simp)
      · simp only [fset, hm, ite_false] at h; exact .inl h
  · exact ⟨Grows.refl st, hi⟩

/-- Every operation of a history keeps the invariant and is a step. -/
theorem op_ok (g : Graph P) (o : Op P) {w : W P} (hw : WInv g.N w) :
    WInv g.N (o.run g w).1 ∧ Later w (o.run g w).1 := by
  cases o with
  | declare d =>
    obtain ⟨h1, h2⟩ := declare_quiet d w.st
    refine Later.ofSt hw h1 ?_
    exact ⟨hw.st.sverLe, hw.st.dverLe, hw.st.depLe, hw.st.below, hw.st.seen, hw.st.none_iff, hw.st.why, hw.st.last,
      hw.st.prox⟩
  | handler c =>
    obtain ⟨a, b, _⟩ := prog_ok g (m := .none) c w.st hw.st
    exact Later.ofSt hw a b
  | flush n => exact flush_ok g n hw
  | disconnect d =>
    obtain ⟨a, b⟩ := disconnect_ok d w.st hw.st
    exact Later.ofSt hw a b

theorem runOps_ok (g : Graph P) : ∀ (ops : List (Op P)) {w : W P}, WInv g.N w →
    WInv g.N (runOps g w ops) ∧ Later w (runOps g w ops)
  | [], w, hw => ⟨hw, Later.refl w⟩
  | o :: ops, w, hw => by
    obtain ⟨a, b⟩ := op_ok g o hw
    obtain ⟨c, d⟩ := runOps_ok g ops a
    exact ⟨c, b.trans d⟩

theorem init_winv (N : Ora P) (vals : List (JV P)) : WInv N (W.init vals) :=
  ⟨init_inv N vals, fun _ _ h => absurd h List.not_mem_nil⟩

/-- The states of the histories of a program. -/
def Reachable (g : Graph P) (w : W P) : Prop := ∃ vals ops, w = runOps g (W.init vals) ops

theorem Reachable.inv {g : Graph P} {w : W P} (h : Reachable g w) : WInv g.N w := by
  obtain ⟨vals, ops, rfl⟩ := h
  exact (runOps_ok g ops (init_winv g.N vals)).1

theorem Reachable.run {g : Graph P} {w : W P} (h : Reachable g w) (ops : List (Op P)) : Reachable g (runOps g w ops) := by
  obtain ⟨vals, ops', rfl⟩ := h
  exact ⟨vals, ops' ++ ops, by simp [runOps]⟩

end SvelteReactivity.Pkg05DerivedEffects02
