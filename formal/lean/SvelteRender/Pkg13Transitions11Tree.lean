/-
  Annex D.6 (SvelteRender), work package 13-transitions-11: the destruction of content and the content of the state
  (transition.stop, sec-stoptransitions, sec-destroyeffect).

  A manager that exists is in the content of the state, or it is `Dead` (`Cv`): no operation loses content without
  destroying it. The destruction aborts every run of the managers of the content (`destroyL_stops`), whatever units
  the content has and whatever their state is, and content that a sweep or a failed boundary removes from the tree is destroyed
  (`sweep_stops`, `failCheck_stops`). These hold in every state, reachable or not. `Go` says that a flush or a frame gives an
  aborted run of a manager outside the content no entry in the log.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions11Steps

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions11

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase tOfL tOfU truthy)
open SvelteRender.Pkg13Transitions05
open SvelteRender.Pkg13Transitions06
open SvelteRender.Pkg13Transitions03 (Bnd It itsL itsU lvI mansI mansI_append mem_mansI tOfL_sub itsU_cons itsU_append instL_new unlive mansOf mansOf_eq mem_elsI)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-! ## Destruction -/

/-- The manager `m` does not exist any more (sec-destroyeffect). -/
def Dead (u : UState F) (m : Nat) : Prop := ∀ y, u.mgrs[m]? = some y → y.alive = false
/-- Every run of the manager `m` is aborted and applies no styles (sec-stoptransitions, sec-abortrun). -/
def Stopped (u : UState F) (m : Nat) : Prop := ∀ (r : Nat) (x : URun F), u.runs[r]? = some x → x.mgr = some m → x.aborted = true ∧ x.styled = false
/-- What a destruction does with a manager of the content (sec-stoptransitions). -/
def Gone (u : UState F) (m : Nat) : Prop := Dead u m ∧ Stopped u m

/-- The managers of content. -/
abbrev mL (l : List INode) : List Nat := mansI (itsL l)
/-- The managers of units. -/
abbrev mU (l : List IUnit) : List Nat := mansI (itsU l)

theorem mL_el (iid : Nat) (ms : List Nat) (kids rest : List INode) : mL (.el iid ms kids :: rest) = ms ++ (mL kids ++ mL rest) := by
  simp [itsL, mansI, It.ms]
theorem mL_slot (sc : Bool) (us : List IUnit) (rest : List INode) : mL (.slot sc us :: rest) = mU us ++ mL rest := by
  show mansI (itsL _) = _; rw [itsL, mansI_append]
theorem mU_mk (k : Val) (st : USt) (g : Option Nat) (kids : List INode) (rest : List IUnit) : mU (.mk k st g kids :: rest) = mL kids ++ mU rest := by
  show mansI (itsU _) = _; rw [itsU, mansI_append, mansI_append, lvI_mans]; simp
theorem mU_cons (u : IUnit) (us : List IUnit) : mU (u :: us) = mU [u] ++ mU us := by
  show mansI (itsU _) = _; rw [itsU_cons, mansI_append]
theorem mU_append (a b : List IUnit) : mU (a ++ b) = mU a ++ mU b := by
  show mansI (itsU _) = _; rw [itsU_append, mansI_append]
theorem mL_cons (i : INode) (l : List INode) : mL (i :: l) = mL [i] ++ mL l := by
  cases i with
  | el iid ms kids => rw [mL_el, mL_el]; simp [itsL, mansI]
  | slot sc us => rw [mL_slot, mL_slot]; simp [itsL, mansI]

/-- What a destruction does with the managers and runs. -/
structure De (u u' : UState F) : Prop where
  ub : Ub u u'
  mlq : u'.mgrs.length = u.mgrs.length
  rb : ∀ (r : Nat) (x' : URun F), u'.runs[r]? = some x' → ∃ x, u.runs[r]? = some x ∧ x'.mgr = x.mgr ∧ (x.aborted = true → x'.aborted = true) ∧
    (x.styled = false → x'.styled = false)

theorem De.of_eq {u u' : UState F} (h1 : u'.info = u.info) (h2 : u'.mgrs = u.mgrs) (h3 : u'.runs = u.runs) : De u u' :=
  ⟨.of_eq h1 h2 h3, by rw [h2], fun r x h => ⟨x, by rw [← h3]; exact h, rfl, id, id⟩⟩
theorem De.refl (u : UState F) : De u u := .of_eq rfl rfl rfl
theorem De.trans {u1 u2 u3 : UState F} (h1 : De u1 u2) (h2 : De u2 u3) : De u1 u3 :=
  ⟨h1.ub.trans h2.ub, h2.mlq.trans h1.mlq, fun r x3 h => by
    obtain ⟨x2, a, b, c, d⟩ := h2.rb r x3 h
    obtain ⟨x1, a', b', c', d'⟩ := h1.rb r x2 a
    exact ⟨x1, a', b.trans b', fun h => c (c' h), fun h => d (d' h)⟩⟩

theorem Dead.next {u u' : UState F} (h : De u u') {m : Nat} (d : Dead u m) : Dead u' m := by
  intro y' hy
  rcases h.ub.mg m y' hy with ⟨y, a, b, -⟩ | ⟨a, -⟩
  · cases ha : y'.alive with
    | false => rfl
    | true => have := d y a; rw [b ha] at this; cases this
  · have := (List.getElem?_eq_some_iff.mp hy).1; rw [h.mlq] at this; omega
theorem Stopped.next {u u' : UState F} (h : De u u') {m : Nat} (d : Stopped u m) : Stopped u' m := by
  intro r x' hx hm
  obtain ⟨x, a, b, c, e⟩ := h.rb r x' hx
  obtain ⟨p, q⟩ := d r x a (b.symm.trans hm)
  exact ⟨c p, e q⟩
theorem Gone.next {u u' : UState F} (h : De u u') {m : Nat} (d : Gone u m) : Gone u' m := ⟨d.1.next h, d.2.next h⟩

theorem de_abort (u : UState F) (r : Nat) : De u (MotionU.abortRun u r) := by
  refine ⟨.abort u r, rfl, fun i x' h => ?_⟩
  rw [show MotionU.abortRun u r = UState.setRun u r _ from rfl, run_set] at h
  cases hx : u.runs[i]? with
  | none => rw [hx] at h; split at h <;> cases h
  | some x =>
    rw [hx] at h
    split at h
    · simp only [Option.map_some, Option.some.injEq] at h
      subst h; exact ⟨x, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    · cases h; exact ⟨_, rfl, rfl, id, id⟩

/-- **StopTransitions** (sec-stoptransitions): every run that has been created for the manager is aborted, and the manager does not exist
    any more. -/
theorem stop_gone (u : UState F) (m : Nat) : De u ((MotionU.stopRuns u m).setMgr m (fun x => { x with alive := false })) ∧
    Gone ((MotionU.stopRuns u m).setMgr m (fun x => { x with alive := false })) m := by
  have h1 : De u (MotionU.stopRuns u m) := MotionU.stopRuns_rel (P := De) .refl De.trans de_abort u m
  have h2 : ∀ u1 : UState F, De u1 (u1.setMgr m (fun x => { x with alive := false })) := fun u1 =>
    ⟨.setMgr u1 m _ (fun _ => ⟨rfl, (fun h => by cases h), .inl rfl⟩), len_setMgr u1 m _, fun r x h => ⟨x, h, rfl, id, id⟩⟩
  refine ⟨h1.trans (h2 _), fun y hy => ?_, fun r x hx hm => ?_⟩
  · rw [mgr_set] at hy
    cases h : (MotionU.stopRuns u m).mgrs[m]? with
    | none => rw [h] at hy; simp at hy
    | some z => rw [h] at hy; simp at hy; rw [← hy]
  · have hx : (MotionU.stopRuns u m).runs[r]? = some x := hx
    rw [MotionU.stopRuns_get] at hx
    cases h : u.runs[r]? with
    | none => rw [h] at hx; cases hx
    | some z =>
      rw [h] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      split at hx
      · subst hx; exact ⟨rfl, rfl⟩
      · subst hx; exact absurd hm (by assumption)

theorem de_anim (u1 : UState F) (iid : Nat) : De u1 (match u1.anims.lookup iid with
      | some r => { MotionU.abortRun u1 r with anims := u1.anims.filter (·.1 != iid) }
      | none => u1) := by
  split
  · exact (de_abort u1 _).trans (.of_eq rfl rfl rfl)
  · exact .refl u1

theorem de_td (u2 : UState F) (view : List (Nat × Val)) (iid : Nat) : De u2 (match (MotionU.infoOf u2 iid).2.2 with
      | some w => u2.addLog iid (.teardown (MotionU.seen u2 view w))
      | none => u2) := by
  split
  · exact .of_eq rfl rfl rfl
  · exact .refl u2

theorem destroyEl_stops (u : UState F) (view : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    De u (MotionU.destroyEl u view iid ms) ∧ ∀ m ∈ ms, Gone (MotionU.destroyEl u view iid ms) m := by
  have loop : ∀ (l : List Nat) (u : UState F), De u (l.foldl (fun S m => (MotionU.stopRuns S m).setMgr m (fun x => { x with alive := false })) u) ∧
      ∀ m ∈ l, Gone (l.foldl (fun S m => (MotionU.stopRuns S m).setMgr m (fun x => { x with alive := false })) u) m := by
    intro l
    induction l with
    | nil => intro u; exact ⟨.refl u, fun _ h => by cases h⟩
    | cons m l ih =>
      intro u
      rw [List.foldl_cons]
      obtain ⟨a, b⟩ := stop_gone u m
      obtain ⟨c, d⟩ := ih ((MotionU.stopRuns u m).setMgr m (fun x => { x with alive := false }))
      refine ⟨a.trans c, fun m' hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact b.next c
      · exact d m' hm
  obtain ⟨h1, g1⟩ := loop ms u
  have key : ∀ u1 : UState F, De u u1 → (∀ m ∈ ms, Gone u1 m) → ∀ u' : UState F, u' = (let u2 := match u1.anims.lookup iid with
        | some r => { MotionU.abortRun u1 r with anims := u1.anims.filter (·.1 != iid) }
        | none => u1
      let u3 := match (MotionU.infoOf u2 iid).2.2 with
        | some w => u2.addLog iid (.teardown (MotionU.seen u2 view w))
        | none => u2
      { u3 with els := u3.els.filter (· != iid), inert := u3.inert.filter (· != iid), fixed := u3.fixed.filter (· != iid) }) →
      De u u' ∧ ∀ m ∈ ms, Gone u' m := by
    intro u1 h1 g1 u' e
    have h4 : De u1 u' := by
      rw [e]
      exact ((de_anim u1 iid).trans (de_td _ view iid)).trans (.of_eq rfl rfl rfl)
    exact ⟨h1.trans h4, fun m hm => (g1 m hm).next h4⟩
  exact key _ h1 g1 _ rfl

mutual
/-- **The destruction of content aborts every run of its transitions** (transition.stop, sec-destroyeffect with sec-stoptransitions), in every
    state: also the runs of the content of nested units, whether they are shown or being removed, and the runs that a waiting run was to
    replace. -/
theorem destroyL_stops (view : List (Nat × Val)) : ∀ (l : List INode) (u : UState F),
    De u (MotionU.destroyL u view l) ∧ ∀ m ∈ mL l, Gone (MotionU.destroyL u view l) m
  | [], u => by rw [MotionU.destroyL]; exact ⟨.refl u, fun _ h => by simp [itsL, mansI] at h⟩
  | .el iid ms kids :: rest, u => by
    rw [MotionU.destroyL, mL_el]
    obtain ⟨a1, b1⟩ := destroyEl_stops u view iid ms
    obtain ⟨a2, b2⟩ := destroyL_stops view kids (MotionU.destroyEl u view iid ms)
    obtain ⟨a3, b3⟩ := destroyL_stops view rest (MotionU.destroyL (MotionU.destroyEl u view iid ms) view kids)
    refine ⟨(a1.trans a2).trans a3, fun m hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact ((b1 m hm).next a2).next a3
    · rcases List.mem_append.mp hm with hm | hm
      · exact (b2 m hm).next a3
      · exact b3 m hm
  | .slot sc us :: rest, u => by
    rw [MotionU.destroyL, mL_slot]
    obtain ⟨a1, b1⟩ := destroyU_stops view us u
    obtain ⟨a2, b2⟩ := destroyL_stops view rest (MotionU.destroyU u view us)
    exact ⟨a1.trans a2, fun m hm => (List.mem_append.mp hm).elim (fun h => (b1 m h).next a2) (b2 m)⟩
/-- As `destroyL_stops`, for units (transition.stop). -/
theorem destroyU_stops (view : List (Nat × Val)) : ∀ (l : List IUnit) (u : UState F),
    De u (MotionU.destroyU u view l) ∧ ∀ m ∈ mU l, Gone (MotionU.destroyU u view l) m
  | [], u => by rw [MotionU.destroyU]; exact ⟨.refl u, fun _ h => by simp [itsU, mansI] at h⟩
  | .mk k st g kids :: rest, u => by
    have e : MotionU.destroyU u view (.mk k st g kids :: rest) = MotionU.destroyU (MotionU.destroyL (unlive u st) view kids) view rest := by
      cases st <;> simp [MotionU.destroyU, unlive]
    rw [e, mU_mk]
    have h0 : De u (unlive u st) := by cases st <;> exact .of_eq rfl rfl rfl
    obtain ⟨a1, b1⟩ := destroyL_stops view kids (unlive u st)
    obtain ⟨a2, b2⟩ := destroyU_stops view rest (MotionU.destroyL (unlive u st) view kids)
    exact ⟨(h0.trans a1).trans a2, fun m hm => (List.mem_append.mp hm).elim (fun h => (b1 m h).next a2) (b2 m)⟩
end

/-- The managers `l` that are not in `l'` are gone, and `l'` has no others. -/
def Swp (u u' : UState F) (l l' : List Nat) : Prop := De u u' ∧ (∀ m ∈ l, m ∈ l' ∨ Gone u' m) ∧ ∀ m ∈ l', m ∈ l

theorem Swp.refl (u : UState F) (l : List Nat) : Swp u u l l := ⟨.refl u, fun _ => .inl, fun _ => id⟩
theorem Swp.seq {u1 u2 u3 : UState F} {a a' c c' : List Nat} (h1 : Swp u1 u2 a a') (h2 : Swp u2 u3 c c') : Swp u1 u3 (a ++ c) (a' ++ c') := by
  refine ⟨h1.1.trans h2.1, fun m hm => ?_, fun m hm => ?_⟩
  · rw [List.mem_append]
    rcases List.mem_append.mp hm with hm | hm
    · exact (h1.2.1 m hm).imp .inl (fun h => h.next h2.1)
    · exact (h2.2.1 m hm).imp .inr id
  · rw [List.mem_append]
    exact (List.mem_append.mp hm).imp (h1.2.2 m) (h2.2.2 m)

mutual
theorem sweepL_stops : ∀ (l : List INode) (u : UState F), Swp u (MotionU.sweepL u l).1 (mL l) (mL (MotionU.sweepL u l).2)
  | [], u => by rw [MotionU.sweepL]; exact .refl u _
  | .el iid ms kids :: rest, u => by
    rw [MotionU.sweepL]
    dsimp only
    rw [mL_el, mL_el]
    exact (Swp.refl u ms).seq ((sweepL_stops kids u).seq (sweepL_stops rest _))
  | .slot sc us :: rest, u => by
    rw [MotionU.sweepL]
    dsimp only
    rw [mL_slot, mL_slot]
    exact (sweepU_stops us us u).seq (sweepL_stops rest _)
theorem sweepU_stops : ∀ (l all : List IUnit) (u : UState F), Swp u (MotionU.sweepU u all l).1 (mU l) (mU (MotionU.sweepU u all l).2)
  | [], all, u => by rw [MotionU.sweepU]; exact .refl u _
  | .mk k st g kids :: rest, all, u => by
    rw [MotionU.sweepU]
    split
    · dsimp only
      obtain ⟨a, b⟩ := destroyL_stops (MotionU.viewOf u (.mk k st g kids)) kids u
      rw [mU_mk]
      exact Swp.seq (a' := []) ⟨a, fun m hm => .inr (b m hm), fun _ h => by cases h⟩ (sweepU_stops rest all _)
    · dsimp only
      rw [mU_mk, mU_mk]
      exact (sweepL_stops kids u).seq (sweepU_stops rest all _)
end

/-- **A sweep destroys what it removes** (sec-outros, sec-updatebranchslot): the runs of content that is not in the tree any more are aborted
    (transition.stop). -/
theorem sweep_stops (u : UState F) : Swp u (MotionU.sweep u) (mL u.tree) (mL (MotionU.sweep u).tree) := by
  obtain ⟨a, b, c⟩ := sweepL_stops u.tree u
  have h : De (MotionU.sweepL u u.tree).1 (MotionU.sweep u) := .of_eq rfl rfl rfl
  exact ⟨a.trans h, fun m hm => (b m hm).imp id (fun g => g.next h), c⟩

/-- **A failed boundary destroys its content** without outros (sec-invokeerrorboundary, transition.fn.error): all its runs are aborted
    (transition.stop). -/
theorem failCheck_stops (u : UState F) : Swp u (MotionU.failCheck u) (mL u.tree) (mL (MotionU.failCheck u).tree) := by
  unfold MotionU.failCheck
  split
  · obtain ⟨a, b⟩ := destroyL_stops u.view u.tree u
    have h : De (MotionU.destroyL u u.view u.tree) { MotionU.destroyL u u.view u.tree with
        tree := [], pends := (MotionU.destroyL u u.view u.tree).pends.map (fun x => { x with live := false }) } := .of_eq rfl rfl rfl
    exact ⟨a.trans h, fun m hm => .inr ((b m hm).next h), fun m hm => by simp [itsL, mansI] at hm⟩
  · exact .refl u _

/-! ## Updates of content -/

/-- What an update that replaces content with the managers `a` by content with the managers `a'` does: none of `a` is lost, and every new
    manager is in the new content. -/
structure Ch0 (S S' : St F) (a a' : List Nat) : Prop where
  ub : Ub S.u S'.u
  sl : ∀ r m, m ∉ a → K r m S.u → S'.sub r = S.sub r
  keep : ∀ m ∈ a, m ∈ a'
  new : ∀ m, S.u.mgrs.length ≤ m → m < S'.u.mgrs.length → m ∈ a'
  sub : ∀ m ∈ a', m ∈ a ∨ S.u.mgrs.length ≤ m
/-- `Ch0`, when the elements of the managers exist. -/
def Ch (S S' : St F) (a a' : List Nat) : Prop := Bnd S.u → Ch0 S S' a a'

theorem Sb.ch {S S' : St F} {a : List Nat} (h : Sb S S' (· ∈ a)) : Ch S S' a a := fun _ =>
  ⟨h.ub, h.sl, fun _ => id, fun m h1 h2 => by rw [h.mlq] at h2; omega, fun _ => .inl⟩
theorem Ch.refl (S : St F) (a : List Nat) : Ch S S a a := (Sb.refl S _).ch

theorem Ch.seq {S S1 S2 : St F} {a a1 c c1 : List Nat} (h1 : Ch S S1 a a1) (h2 : Ch S1 S2 c c1) : Ch S S2 (a ++ c) (a1 ++ c1) := by
  intro b
  have h1 := h1 b
  have h2 := h2 (h1.ub.bnd b)
  refine ⟨h1.ub.trans h2.ub, fun r m hm k => ?_, fun m hm => ?_, fun m h3 h4 => ?_, fun m hm => ?_⟩
  · rw [List.mem_append, _root_.not_or] at hm
    exact (h2.sl r m hm.2 (k.next h1.ub)).trans (h1.sl r m hm.1 k)
  · rw [List.mem_append]; exact (List.mem_append.mp hm).imp (h1.keep m) (h2.keep m)
  · rw [List.mem_append]
    by_cases h : m < S1.u.mgrs.length
    · exact .inl (h1.new m h3 h)
    · exact .inr (h2.new m (Nat.not_lt.mp h) h4)
  · rw [List.mem_append]
    rcases List.mem_append.mp hm with hm | hm
    · exact (h1.sub m hm).imp .inl id
    · exact (h2.sub m hm).imp .inr (Nat.le_trans h1.ub.mlen)

theorem Ch.trans {S S1 S2 : St F} {a c d : List Nat} (h1 : Ch S S1 a c) (h2 : Ch S1 S2 c d) : Ch S S2 a d := by
  intro b
  have h1 := h1 b
  have h2 := h2 (h1.ub.bnd b)
  refine ⟨h1.ub.trans h2.ub, fun r m hm k => ?_, fun m hm => h2.keep m (h1.keep m hm), fun m h3 h4 => ?_, fun m hm => ?_⟩
  · refine (h2.sl r m (fun h => ?_) (k.next h1.ub)).trans (h1.sl r m hm k)
    rcases h1.sub m h with h | h
    · exact hm h
    · have := k.2.1; omega
  · by_cases h : m < S1.u.mgrs.length
    · exact h2.keep m (h1.new m h3 h)
    · exact h2.new m (Nat.not_lt.mp h) h4
  · rcases h2.sub m hm with h | h
    · exact h1.sub m h
    · exact .inr (Nat.le_trans h1.ub.mlen h)

theorem ch_create (S : St F) (inn : Option Bool) (path : List Nat) (t : List UNode) : Ch S (create C S inn path t).1 [] (mL (create C S inn path t).2) := by
  intro b
  have h := instL_new C.u t S.u inn path b
  have bnd : Bnd S.u → Bnd (create C S inn path t).1.u := fun b => b.next h
  unfold create at bnd ⊢
  dsimp only at bnd ⊢
  generalize MotionU.instL C.u S.u inn path t = q at h bnd
  obtain ⟨u', l, sch⟩ := q
  dsimp only at h bnd ⊢
  refine ⟨⟨h.mlen, Nat.le_of_eq (by rw [h.runs]), bnd, fun m y hy => ?_, fun r x hx => ⟨x, by rw [show u'.runs = _ from h.runs]; exact hx, rfl, id⟩⟩,
    fun r m _ _ => rfl, fun _ h => (by cases h), fun m h1 h2 => ?_, fun m hm => ?_⟩
  · by_cases hl : m < S.u.mgrs.length
    · exact .inl ⟨y, by rw [← h.old m hl]; exact hy, id, .inl rfl⟩
    · obtain ⟨-, -, -, -, e, -⟩ := h.new m y hy (Nat.not_lt.mp hl)
      exact .inr ⟨Nat.not_lt.mp hl, fun r hr => by rw [e] at hr; cases hr⟩
  · obtain ⟨-, ha, -, -, -, he, -⟩ := h.new m _ (List.getElem?_eq_getElem h2) h1
    obtain ⟨ms, hn⟩ := mem_elsI.mp he
    exact mem_mansI.mpr ⟨_, ms, hn, (h.node _ ms hn).2.1.2.2 m _ (List.getElem?_eq_getElem h2) ha rfl⟩
  · obtain ⟨iid, ms, h1, h2⟩ := mem_mansI.mp hm
    exact .inr ((h.node iid ms h1).2.2 m h2)

theorem mU_one (k : Val) (st : USt) (g : Option Nat) (kids : List INode) : mU [.mk k st g kids] = mL kids := by
  rw [mU_mk]; simp [itsU, mansI]

/-- An operation that starts from a state that differs from `S` only in other fields. -/
theorem Sb.pre {S S' S2 : St F} {D : Nat → Prop} (h : Sb S' S2 D) (h1 : S'.u.info = S.u.info) (h2 : S'.u.mgrs = S.u.mgrs) (h3 : S'.u.runs = S.u.runs)
    (h4 : S'.u.tree = S.u.tree) (h5 : S'.log = S.log) : Sb S S2 D :=
  (Sb.of (.of_eq h1 h2 h3) (by rw [h2]) h4 h5 D).trans h
theorem Si.pre {S S' S2 : St F} (h : Si S' S2) (h1 : S'.u.info = S.u.info) (h2 : S'.u.mgrs = S.u.mgrs) (h3 : S'.u.runs = S.u.runs)
    (h5 : S'.log = S.log) : Si S S2 :=
  (Si.of (.of_eq h1 h2 h3) h5).trans h

/-- PauseTransitions (sec-pausetransitions). -/
theorem ch_pause (grp : Option Nat) (S : St F) (u : IUnit) : Ch S (pauseUnit C grp S u).1 (mU [u]) (mU [(pauseUnit C grp S u).2]) := by
  obtain ⟨k, st, g, kids⟩ := u
  rw [show (pauseUnit C grp S (.mk k st g kids)).2 = .mk k (.leaving S.u.pends.length) grp kids from rfl, mU_one, mU_one]
  unfold pauseUnit
  dsimp only
  refine Sb.ch (Sb.pre (sb_fold _ _ (fun S m _ => sb_out _ S m _)) ?_ ?_ ?_ ?_ ?_) <;> rfl

/-- ResumeTransitions (sec-resumetransitions). -/
theorem ch_resume (S : St F) (u : IUnit) : Ch S (resumeUnit C S u).1 (mU [u]) (mU [(resumeUnit C S u).2]) := by
  obtain ⟨k, st, g, kids⟩ := u
  cases st with
  | on => exact .refl S _
  | leaving p =>
    rw [show (resumeUnit C S (.mk k (.leaving p) g kids)).2 = .mk k .on none kids from rfl, mU_one, mU_one]
    unfold resumeUnit
    dsimp only
    refine Sb.ch (Sb.pre ((sb_ins _ _).mono (fun m hm => tOfL_sub _ _ _ m hm)) ?_ ?_ ?_ ?_ ?_) <;> rfl

theorem ch_mapU {f : St F → IUnit → St F × IUnit} (h : ∀ S u, Ch S (f S u).1 (mU [u]) (mU [(f S u).2])) :
    ∀ (us : List IUnit) (S : St F), Ch S (mapU f S us).1 (mU us) (mU (mapU f S us).2)
  | [], S => .refl S _
  | u :: us, S => by
    simp only [mapU]
    rw [mU_cons, mU_cons (f S u).2]
    exact (h S u).seq (ch_mapU h us _)

theorem ch_addU {create : St F → Val → St F × List INode} (hc : ∀ S k, Ch S (create S k).1 [] (mL (create S k).2)) :
    ∀ (ks : List Val) (S : St F) (us : List IUnit), Ch S (addU create S us ks).1 (mU us) (mU (addU create S us ks).2)
  | [], S, us => .refl S _
  | k :: ks, S, us => by
    unfold addU
    split
    · exact ch_addU hc ks S us
    · refine Ch.trans ?_ (ch_addU hc ks _ _)
      rw [mU_append, mU_one]
      have := (Ch.refl S (mU us)).seq (hc S k)
      rwa [List.append_nil] at this

theorem ch_block {want : List Val} {grp : Option Nat} {create : St F → Val → St F × List INode} {upd : St F → Val → List INode → St F × List INode}
    (hc : ∀ S k, Ch S (create S k).1 [] (mL (create S k).2)) (hu : ∀ S k ks, Ch S (upd S k ks).1 (mL ks) (mL (upd S k ks).2))
    (S : St F) (us : List IUnit) : Ch S (blockUpd C S want grp create upd us).1 (mU us) (mU (blockUpd C S want grp create upd us).2) := by
  unfold blockUpd
  dsimp only
  refine Ch.trans (Ch.trans (Ch.trans (ch_mapU ?_ us S) (ch_mapU ?_ _ _)) (ch_mapU ?_ _ _)) (ch_addU hc _ _ _)
  · intro S u
    split
    · exact ch_resume S u
    · exact .refl S _
  · intro S u
    split
    · exact .refl S _
    · split
      · exact ch_pause grp S u
      · exact .refl S _
  · intro S u
    split
    · obtain ⟨k, st, g, kids⟩ := u
      dsimp only [MotionU.IUnit.withKids, MotionU.IUnit.key, MotionU.IUnit.kids]
      rw [mU_one, mU_one]
      exact hu S k kids
    · exact .refl S _

/-- An update of the content of a component loses no content, and gives an aborted run of other content no entry in the log. -/
theorem ch_updL : ∀ (t : List UNode) (S : St F) (path : List Nat) (is : List INode), Ch S (updL C S path t is).1 (mL is) (mL (updL C S path t is).2)
  | [], S, path, is => by rw [updL]; exact .refl S _
  | t :: ts, S, path, [] => by
    have : updL C S path (t :: ts) [] = (S, []) := by cases t <;> simp [updL]
    rw [this]; exact .refl S _
  | t :: ts, S, path, i :: is => by
    have fin : ∀ (S1 : St F) (i' : INode), Ch S S1 (mL [i]) (mL [i']) →
        Ch S (updL C S1 path ts is).1 (mL (i :: is)) (mL (i' :: (updL C S1 path ts is).2)) := by
      intro S1 i' h
      rw [mL_cons i, mL_cons i']
      exact h.seq (ch_updL ts S1 path is)
    have same := fin S i (.refl S _)
    have one : ∀ sc us, mL [.slot sc us] = mU us := by intro sc us; rw [mL_slot]; simp [itsL, mansI]
    cases t with
    | el id dirs an td kidsT =>
      cases i with
      | slot sc us => simp only [updL]; exact same
      | el iid ms kids =>
        simp only [updL]
        refine fin _ (.el iid ms (updL C S path kidsT kids).2) ?_
        rw [mL_el, mL_el]
        exact (Ch.refl S ms).seq (((ch_updL kidsT S path kids)).seq (.refl _ _))
    | ifb id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact same
      | slot sc us =>
        simp only [updL]
        refine fin _ (.slot sc _) ?_
        rw [one, one]
        exact ch_block (fun S k => ch_create S _ _ _) (fun S k ks => ch_updL kidsT S path ks) S us
    | keyb id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact same
      | slot sc us =>
        simp only [updL]
        refine fin _ (.slot sc _) ?_
        rw [one, one]
        exact ch_block (fun S k => ch_create S _ _ _) (fun S k ks => ch_updL kidsT S (path ++ [k.headD 0]) ks) S us
    | each id v kidsT =>
      cases i with
      | el iid ms kids => simp only [updL]; exact same
      | slot sc us =>
        simp only [updL]
        have h0 : Ch S { S with u := { S.u with ngroups := S.u.ngroups + 1 } } (mU us) (mU us) := by
          refine Sb.ch (Sb.pre (.refl _ _) ?_ ?_ ?_ ?_ ?_) <;> rfl
        have h1 := h0.trans (ch_block (C := C) (want := (S.u.var v).map (fun k => [k])) (grp := some S.u.ngroups)
          (create := fun S k => create C S (some true) (path ++ [k.headD 0]) kidsT) (upd := fun S k ks => updL C S (path ++ [k.headD 0]) kidsT ks)
          (fun S k => ch_create S _ _ _) (fun S k ks => ch_updL kidsT S (path ++ [k.headD 0]) ks) _ us)
        refine fin _ (.slot sc _) ?_
        rw [one, one]
        split
        · exact h1.trans (sb_items _ _ _ _ _ _).ch
        · exact h1
    | dyn id v dirs td kids => cases i <;> simp only [updL] <;> exact same
    | later kids => cases i <;> simp only [updL] <;> exact same
    | nested => cases i <;> simp only [updL] <;> exact same

/-! ## Flushes and frames -/

/-- The elements of the managers exist, and every manager that exists is in the content of the state. -/
def Cv (u : UState F) : Prop := Bnd u ∧ ∀ (m : Nat) (y : UMgr), u.mgrs[m]? = some y → y.alive = true → m ∈ mL u.tree

/-- See the head of the file. -/
structure Go (S S' : St F) : Prop where
  ub : Ub S.u S'.u
  cv : Cv S.u → Cv S'.u
  out : Bnd S.u → ∀ m, m < S.u.mgrs.length → m ∉ mL S.u.tree → m ∉ mL S'.u.tree
  sl : ∀ r m, m ∉ mL S.u.tree → K r m S.u → S'.sub r = S.sub r

theorem Go.refl (S : St F) : Go S S := ⟨.refl _, id, fun _ _ _ h => h, fun _ _ _ _ => rfl⟩
theorem Go.trans {S1 S2 S3 : St F} (h1 : Go S1 S2) (h2 : Go S2 S3) : Go S1 S3 :=
  ⟨h1.ub.trans h2.ub, fun h => h2.cv (h1.cv h), fun b m hl hm => h2.out (h1.ub.bnd b) m (Nat.lt_of_lt_of_le hl h1.ub.mlen) (h1.out b m hl hm),
    fun r m hm k => (h2.sl r m (h1.out k.1 m k.2.1 hm) (k.next h1.ub)).trans (h1.sl r m hm k)⟩

theorem Sb.go {S S' : St F} (h : Sb S S' (· ∈ mL S.u.tree)) : Go S S' :=
  ⟨h.ub, fun c => ⟨h.ub.bnd c.1, fun m y' hy ha => by
      rw [h.tree]
      rcases h.ub.mg m y' hy with ⟨y, a, b, -⟩ | ⟨a, -⟩
      · exact c.2 m y a (b ha)
      · have := (List.getElem?_eq_some_iff.mp hy).1; rw [h.mlq] at this; omega⟩,
    fun _ m _ hm => by rw [h.tree]; exact hm, h.sl⟩

theorem Swp.go {S : St F} {u' : UState F} (h : Swp S.u u' (mL S.u.tree) (mL u'.tree)) : Go S { S with u := u' } :=
  ⟨h.1.ub, fun c => ⟨h.1.ub.bnd c.1, fun m y' hy ha => by
      rcases h.1.ub.mg m y' hy with ⟨y, a, b, -⟩ | ⟨a, -⟩
      · rcases h.2.1 m (c.2 m y a (b ha)) with e | e
        · exact e
        · rw [e.1 y' hy] at ha; cases ha
      · have := (List.getElem?_eq_some_iff.mp hy).1; rw [h.1.mlq] at this; omega⟩,
    fun _ m _ hm h' => hm (h.2.2 m h'), fun _ _ _ _ => rfl⟩

theorem go_effs (S : St F) : Go S (runEffs C S) := by
  refine Sb.go (Sb.pre ((sb_ins (C := C) ((mansOf S.u.tree).filter S.effs.contains) { S with effs := [] }).mono (fun m hm => by
    have := (List.mem_filter.mp hm).1
    rwa [mansOf_eq] at this)) ?_ ?_ ?_ ?_ ?_) <;> rfl

/-- A sweep writes nothing to the log of a run. -/
theorem si_sweep (S : St F) : Si S { S with u := MotionU.sweep S.u } := by
  refine Si.of ?_ ?_
  · exact (sweep_stops S.u).1.ub
  · rfl
theorem go_sweep (S : St F) : Go S { S with u := MotionU.sweep S.u } := Swp.go (S := S) (sweep_stops S.u)

theorem due_unaborted {S : St F} {T : F} {r : Nat} {d : F} (h : MotionU.nextDue S.u T = some (r, d)) {x : URun F} (hx : S.u.runs[r]? = some x) :
    x.aborted = false := by
  obtain ⟨x', hx', ha, -⟩ := MotionU.Live.nextDue_spec S.u T h
  have : S.u.runs[r]? = some x' := hx'
  rw [hx] at this; cases this; exact ha

/-- StartRun or FinishRun of a run that is due. -/
theorem due_step {S : St F} {T : F} {r : Nat} {d : F} (hn : MotionU.nextDue S.u T = some (r, d)) (l : List (Nat × F × Bool)) :
    Si S (stepAt C { S with u := { S.u with now := T, dues := l } } r) ∧ ∀ D, Sb S (stepAt C { S with u := { S.u with now := T, dues := l } } r) D := by
  have h0 : Si S { S with u := { S.u with now := T, dues := l } } := by refine Si.pre (.refl _) ?_ ?_ ?_ ?_ <;> rfl
  have hr : ∀ x, S.u.runs[r]? = some x → x.aborted = false := fun x hx => due_unaborted hn hx
  unfold stepAt
  split
  · split
    · have h1 := h0.trans (si_start (C := C) _ r hr)
      refine ⟨h1, h1.sb ?_ ?_⟩
      · unfold startRun; split
        · rfl
        · exact len_start _ _
      · unfold startRun; split
        · rfl
        · exact tree_start _ _
    · have h1 := h0.trans (si_finish (C := C) _ r hr)
      refine ⟨h1, h1.sb ?_ ?_⟩
      · unfold finishRun; split
        · rfl
        · exact len_finish _ _
      · unfold finishRun; split
        · rfl
        · exact tree_finish _ _
  · exact ⟨h0, h0.sb rfl rfl⟩

theorem go_settle (T : F) : ∀ (n : Nat) (S : St F), Go S (settle C S T n)
  | 0, S => .refl S
  | n + 1, S => by
    unfold settle
    split
    · exact .refl S
    · rename_i r d hn
      dsimp only
      exact ((due_step hn _).2 _).go.trans ((go_sweep _).trans (go_settle T n _))

/-- **The runs that are due after a run has been aborted leave it alone** (transition.stop), also when a destruction aborts it in
    the middle of a step: the rest of the step is `settle` from the state after the destruction. -/
theorem settle_silent (T : F) : ∀ (n : Nat) (S : St F), Si S (settle C S T n)
  | 0, S => .refl S
  | n + 1, S => by
    unfold settle
    split
    · exact .refl S
    · rename_i r d hn
      dsimp only
      exact (due_step hn _).1.trans ((si_sweep _).trans (settle_silent T n _))

theorem go_finish (S : St F) : Go S (finish C S) := by
  unfold finish
  dsimp only
  refine (go_effs S).trans ((Swp.go (S := runEffs C S) (failCheck_stops _)).trans ((go_sweep _).trans (((sb_drain _ _).go).trans ((go_sweep _).trans (go_settle _ _ _)))))

/-- The end of a flush after its failed boundary and its first sweep (sec-outros): what a destruction at these points aborts gets no entry in the log
    (transition.stop). -/
theorem finish_silent (S : St F) : let S1 := { runEffs C S with u := MotionU.failCheck (runEffs C S).u }
    Si S1 (finish C S) ∧ Si { S1 with u := MotionU.sweep S1.u } (finish C S) := by
  intro S1
  have h : Si { S1 with u := MotionU.sweep S1.u } (finish C S) := by
    unfold finish
    dsimp only
    exact (si_drain _).trans ((si_sweep _).trans (settle_silent _ _ _))
  exact ⟨(si_sweep S1).trans h, h⟩

theorem tick_silent (T : F) (l : List Nat) (S : St F) : Si S (l.foldl (tickRun C T) S) := by
  refine si_fold (fun S r => ?_) l S
  unfold tickRun
  split
  · rename_i x hx
    split
    · split
      · rename_i h
        refine .add (r := r) (.refl _) rfl (fun x' hx' => ?_)
        rw [show S.u.runs[r]? = some x from hx] at hx'; cases hx'
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        exact h.1.1
      · exact .refl S
    · exact .refl S
  · exact .refl S

/-- A frame gives a run that is aborted no entry in the log (transition.stop). -/
theorem frame_silent (S : St F) (T : F) : Si S (frame C S T) := by
  unfold frame
  dsimp only
  refine Si.pre ((settle_silent _ _ _).trans (tick_silent _ _ _)) ?_ ?_ ?_ ?_ <;> rfl

theorem go_frame (S : St F) (T : F) : Go S (frame C S T) := by
  unfold frame
  dsimp only
  have h1 : Go S { S with step := S.step + 1, u := { S.u with now := T } } := by
    refine Sb.go (Sb.pre (.refl _ _) ?_ ?_ ?_ ?_ ?_) <;> rfl
  refine (h1.trans (go_settle _ _ _)).trans (Sb.go ((tick_silent _ _ _).sb ?_ ?_ _))
  all_goals
    generalize settle C _ _ _ = S1
    generalize List.range S1.u.runs.length = l
    induction l generalizing S1 with
    | nil => rfl
    | cons r l ih =>
      rw [List.foldl_cons]
      refine (ih _).trans ?_
      rw [tickRun_eq]; rfl

/-- The content after an update of the tree. -/
theorem Ch.go {S S' : St F} {t : List INode} {e : Bool} (h : Ch S S' (mL S.u.tree) (mL t)) (b : Bnd S.u) :
    Go S { S' with u := { S'.u with tree := t, ie := e } } := by
  have h := h b
  have e' : Ub S'.u { S'.u with tree := t, ie := e } := .of_eq rfl rfl rfl
  refine ⟨h.ub.trans e', fun c => ⟨(h.ub.trans e').bnd b, fun m y' hy ha => ?_⟩, fun _ m hl hm h' => ?_, h.sl⟩
  · have hl := (List.getElem?_eq_some_iff.mp hy).1
    rcases h.ub.mg m y' hy with ⟨y, a, b, -⟩ | ⟨a, -⟩
    · exact h.keep m (c.2 m y a (b ha))
    · exact h.new m a hl
  · rcases h.sub m h' with h1 | h1
    · exact hm h1
    · omega

theorem go_flush (S : St F) (writes : List (Nat × Val)) (b : Bnd S.u) : Go S (flush C S writes) := by
  unfold flush
  dsimp only
  generalize List.foldl _ _ writes = view
  have h0 : Go S ({ S with step := S.step + 1, effs := [], u := { S.u with env := writes.reverse ++ S.u.env, view, ie := true } } : St F) := by
    refine Sb.go (Sb.pre (.refl _ _) ?_ ?_ ?_ ?_ ?_) <;> rfl
  split
  · exact h0
  · exact h0.trans (((ch_updL C.prog _ [] _).go (h0.ub.bnd b)).trans (go_finish _))

/-- **No content gets lost**: in every reachable state a manager that exists is in the content (transition.stop). -/
theorem reach_cv {S : St F} (h : Reach C S) : Cv S.u := by
  induction h with
  | mount env0 intro =>
    unfold mount
    dsimp only
    have b : Bnd (init env0 intro : St F).u := fun m y h => by simp [init] at h
    have h0 : Ch (init env0 intro) (create C (init env0 intro) none [] C.prog).1 (mL (init env0 intro : St F).u.tree) (mL (create C (init env0 intro) none [] C.prog).2) := by
      rw [show mL (init env0 intro : St F).u.tree = [] by simp [init, itsL, mansI]]
      exact ch_create _ _ _ _
    refine (go_finish _).cv ((h0.go (e := true) b).cv ⟨b, fun m y h => ?_⟩)
    simp [init] at h
  | @flush S _ writes ih => exact (go_flush S writes ih.1).cv ih
  | @frame S _ T _ ih => exact (go_frame S T).cv ih

end SvelteRender.Pkg13Transitions11
