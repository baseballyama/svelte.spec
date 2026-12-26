/-
  Annex D.1, package 14-element-directives-06: more facts about the three phases of a round for one
  directive: nothing happens after an exception; a directive whose signals keep the versions that
  its effects recorded has no event; an effect whose signal has changed runs or is destroyed; the
  effects below a directive stay or are destroyed; and a round that ran nothing found every effect
  up to date.

  Clause references: sec-processbatch, sec-isdirty, sec-runusereffects, sec-destroyeffect.
-/
import SvelteReactivity.Pkg14ElementDirectives06Moves

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (h : Host V X)

/-! ### After an exception -/

theorem stepA_stop {el i : Nat} {d : Dir V X} {s : DSt V X} {m : Mem V X R} (hx : m.exc.isSome = true) : stepA g h el i d s m = (s, m) := by
  unfold stepA; rw [ite_eq_left hx]
theorem stepB_stop {i : Nat} {d : Dir V X} {s : DSt V X} {m : Mem V X R} (hx : m.exc.isSome = true) : stepB g h i d s m = (s, m) := by
  unfold stepB; rw [ite_eq_left hx]
theorem stepC_stop {el i : Nat} {d : Dir V X} {s : DSt V X} {m : Mem V X R} (hx : m.exc.isSome = true) : stepC g h el i d s m = (s, m) := by
  unfold stepC; rw [ite_eq_left hx]

/-! ### The dependencies of a directive -/

/-- Every recorded signal has the recorded version. -/
def Same (e : DS V X R) (l : List (Dep (Except X V))) : Prop := ∀ p ∈ l, e.curVer p.sig = p.ver

/-- Every recorded signal is up to date and has the recorded version: the effect is not dirty
  (sec-isdirty). -/
def Fresh (e : DS V X R) (l : List (Dep (Except X V))) : Prop := ∀ p ∈ l, fresh e p.sig ∧ e.curVer p.sig = p.ver

theorem Fresh.frame {d e : DS V X R} {l : List (Dep (Except X V))} (hl : Fresh d l) (hf : Frame d e) : Fresh e l := fun p hp =>
  ⟨fresh_frame hf _ (hl p hp).1, by rw [(frame_cur hf (hl p hp).1).2]; exact (hl p hp).2⟩

/-- The effects that the runtime itself creates for a directive, without those of user code: for an
  applied action, its function, its update effect and its `destroy`; for an attach tag, its block
  effect, `current` and the user effect of the attachment. -/
inductive Core (V X : Type) where
  | pend
  | use (f : V) (upd : Option ((V → Code V X) × Option V × List (Dep (Except X V)))) (dd : Option (Code V X))
  | att (ran : Bool) (deps : List (Dep (Except X V))) (cur : V) (c : Option (Nat × Bool × List (Dep (Except X V)) × Bool))

/-- The state of a directive without the effects of user code. -/
def DSt.core : DSt V X → Core V X
  | .use none => .pend
  | .use (some a) => .use a.f (a.upd.map (fun u => (u.fn, u.prev, u.deps))) a.destroy
  | .att a => .att a.ran a.deps a.cur (a.child.map (fun c => (c.id, c.ran, c.deps, c.td.isSome)))

/-- The directive has been applied, and every signal that the parameter expression, `update`, the
  attachment expression or the attachment read in their last runs has the version that was read. -/
def Core.Calm (e : DS V X R) : Core V X → Prop
  | .pend => False
  | .use _ u _ => ∀ x, u = some x → Same e x.2.2
  | .att ran deps _ c => ran = true ∧ Same e deps ∧ ∀ x, c = some x → x.2.1 = true ∧ Same e x.2.2.1

theorem stepA_calm (hg : g.Acyclic) {el i : Nat} {d : Dir V X} {s : DSt V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) {e : DS V X R} (hv : VerStep (stepA g h el i d s m).2.ds e) (hc : s.core.Calm e) :
    (stepA g h el i d s m).1 = s ∧ proj i (since m (stepA g h el i d s m).2) = [] := by
  have nil : proj i (since m m) = [] := by rw [since_same rfl]; rfl
  unfold stepA at hv ⊢
  by_cases hx : m.exc.isSome = true
  · rw [ite_eq_left hx]; exact ⟨rfl, nil⟩
  · rw [ite_eq_right hx] at hv ⊢
    match s, hs with
    | .use none, ⟨_, _, h1⟩ => exact hc.elim
    | .use (some a), ⟨ref, p, h1, _⟩ => subst h1; exact ⟨rfl, nil⟩
    | .att a, hs =>
      obtain ⟨x, h1, h2, h3⟩ := hs
      subst h1
      obtain ⟨c1, c2, _⟩ := hc
      simp only [c1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg a.deps m.ds hi
      split at hv
      · have gs : (DSt.att a).Good g h el i (.attach x) (stale g a.deps m.ds).2 m.next :=
          DSt.Good.step (el := el) (i := i) (dir := .attach x) (s := .att a) h ⟨x, rfl, h2, h3⟩ b2 (Nat.le_refl _)
        have st := (evalAtt_ok h hg el i x a { m with ds := (stale g a.deps m.ds).2 } b3 gs).1
        have := stale_later hg a.deps m.ds e hi h2 (st.vs.trans hv) c2
        simp_all
      · rename_i hst
        rw [ite_eq_right hst]
        exact ⟨rfl, nil⟩

theorem stepB_calm (hg : g.Acyclic) {el i : Nat} {d : Dir V X} {s : DSt V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) {e : DS V X R} (hv : VerStep (stepB g h i d s m).2.ds e) (hc : s.core.Calm e) :
    (stepB g h i d s m).1 = s ∧ proj i (since m (stepB g h i d s m).2) = [] := by
  have nil : proj i (since m m) = [] := by rw [since_same rfl]; rfl
  unfold stepB at hv ⊢
  by_cases hx : m.exc.isSome = true
  · rw [ite_eq_left hx]; exact ⟨rfl, nil⟩
  · rw [ite_eq_right hx] at hv ⊢
    match s, hs with
    | .use none, ⟨_, _, h1⟩ => exact hc.elim
    | .att a, ⟨x, h1, _⟩ => subst h1; exact ⟨rfl, nil⟩
    | .use (some a), hs =>
      obtain ⟨ref, p, h1, h2, h3, h4⟩ := hs
      subst h1
      cases p with
      | none => exact ⟨rfl, nil⟩
      | some pc =>
        cases hup : a.upd with
        | none => simp only [hup] at hv ⊢; exact ⟨trivial, nil⟩
        | some u =>
          simp only [hup] at hv ⊢
          obtain ⟨u1, _⟩ := h4 u hup
          have c2 : Same e u.deps := hc (u.fn, u.prev, u.deps) (by rw [hup]; rfl)
          obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg u.deps m.ds hi
          obtain ⟨g1, g2⟩ := goodL_split _ _ h3
          rw [hup] at g2
          split at hv
          · have st := (rerunUpd_ok h hg i a.f pc u { m with ds := (stale g u.deps m.ds).2 } b3 (GoodL.step b2 (Nat.le_refl m.next) _ g2)).1
            have := stale_later hg u.deps m.ds e hi u1 (st.vs.trans hv) c2
            simp_all
          · rename_i hst
            rw [ite_eq_right hst]
            exact ⟨rfl, nil⟩

/-- The visit of an effect whose signals have the recorded versions does not run it. -/
theorem visit_calm (hg : g.Acyclic) {n : Eff V X} {m : Mem V X R} (hi : Inv g m.ds) (hr : VR m.ds n.deps)
    (hk : GoodL m.ds m.next n.kids) {e : DS V X R} (hv : VerStep (visit g h n m).2.ds e) (h1 : n.ran = true) (h2 : Same e n.deps) :
    Step g Ev.isUser m (visit g h n m).2 ∧ (visit g h n m).1.ran = true ∧ (visit g h n m).1.deps = n.deps ∧ (visit g h n m).1.td = n.td := by
  cases n with
  | mk k w b r dps td ks =>
    simp only [Eff.ran] at h1
    subst h1
    rw [visit] at hv ⊢
    split at hv
    · rename_i hx; rw [ite_eq_left hx]; exact ⟨Step.refl hi, rfl, rfl, rfl⟩
    · rename_i hx
      rw [ite_eq_right hx]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg dps m.ds hi
      have hk' := GoodL.step b2 (Nat.le_refl m.next) _ hk
      split at hv
      · have st := (node_run h hg (.mk k w b true dps td ks) m hk _ b2 b3).step
        obtain ⟨_, _, _, _, _, _, st, _⟩ := runNode_ok h hg (.mk k w b true dps td ks) { m with ds := (stale g dps m.ds).2 } b3 hk'
        have := stale_later hg dps m.ds e hi hr (st.vs.trans hv) h2
        simp_all
      · rename_i hst
        rw [ite_eq_right hst]
        exact ⟨(bring_step b2 b3).trans (visitL_ok h hg ks { m with ds := (stale g dps m.ds).2 } b3 hk').step, rfl, rfl, rfl⟩

theorem stepC_calm (hg : g.Acyclic) {el i : Nat} {d : Dir V X} {s : DSt V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) {e : DS V X R} (hv : VerStep (stepC g h el i d s m).2.ds e) (hc : s.core.Calm e) :
    (stepC g h el i d s m).1.core = s.core ∧ proj i (since m (stepC g h el i d s m).2) = [] := by
  have nil : proj i (since m m) = [] := by rw [since_same rfl]; rfl
  unfold stepC at hv ⊢
  by_cases hx : m.exc.isSome = true
  · rw [ite_eq_left hx]; exact ⟨rfl, nil⟩
  · rw [ite_eq_right hx] at hv ⊢
    match s, hs with
    | .use none, ⟨_, _, h1⟩ => exact hc.elim
    | .use (some a), hs =>
      obtain ⟨ref, p, h1, h2, h3, h4⟩ := hs
      subst h1
      have hst : stale g a.deps m.ds = (false, m.ds) := by rw [h2]; rfl
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      obtain ⟨q, c1, c2, c3, c4, c5⟩ := visitApp_ok h hg a m hi h3
      refine ⟨?_, proj_user q.step.since.2⟩
      simp only [DSt.core, c1, c3, c4, Option.map_map]
      cases a.upd <;> rfl
    | .att a, hs =>
      obtain ⟨x, h1, h2, h3, h4⟩ := hs
      subst h1
      cases hch : a.child with
      | none => simp only [hch] at hv ⊢; exact ⟨trivial, nil⟩
      | some c =>
        simp only [hch] at hv ⊢
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hch
        obtain ⟨_, _, k3⟩ := hc
        obtain ⟨k4, k5⟩ := k3 (c.id, c.ran, c.deps, c.td.isSome) (by rw [hch]; rfl)
        have q := visit_ok h hg c m hi c4 c5
        obtain ⟨r1, r2, r3, r4⟩ := visit_calm h hg hi c4 c5 hv k4 k5
        refine ⟨?_, proj_user r1.since.2⟩
        simp only [DSt.core, hch, Option.map_some, r2, r3, r4, q.same.1]
        rw [show c.ran = true from k4]

/-! ### The effects below a directive -/

/-- The numbers of the effects of a directive: those of user code below the user effect of an action;
  the user effect of an attachment and those below it. -/
def DSt.ids : DSt V X → List Nat
  | .use none => []
  | .use (some a) => idsL a.below
  | .att a => match a.child with | some c => c.ids | none => []

theorem stepA_keeps (hg : g.Acyclic) (el i : Nat) (d : Dir V X) (s : DSt V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) : ∀ n ∈ s.ids, n ∈ (stepA g h el i d s m).1.ids ∨ Killed n (since m (stepA g h el i d s m).2) := by
  intro n hn
  unfold stepA
  split
  · exact Or.inl hn
  · match s, hs with
    | .use none, _ => cases d <;> exact Or.inl hn
    | .use (some a), _ => cases d <;> exact Or.inl hn
    | .att a, hs =>
      obtain ⟨x, h1, h2, h3, h4⟩ := hs
      subst h1
      dsimp only
      have key : ∀ (D : DS V X R), VerStep m.ds D → Inv g D →
          n ∈ (DSt.att (evalAtt g h i el x a { m with ds := D }).1).ids ∨ Killed n (since m (evalAtt g h i el x a { m with ds := D }).2) := by
        intro D hD hID
        have s0 : Step g (fun _ : Ev V X => True) m ({ m with ds := D } : Mem V X R).tick := ⟨hD, hID, Nat.le_refl _, Nat.le_succ _, [], by simp [Mem.tick], by simp⟩
        have q := exec_ok h hg true false x [] [] ({ m with ds := D } : Mem V X R).tick hID
        unfold evalAtt
        dsimp only
        generalize exec g h true false x [] [] ({ m with ds := D } : Mem V X R).tick = O at q
        split
        · exact Or.inl hn
        · rename_i f _
          split
          · exact Or.inl hn
          · cases hch : a.child with
            | none => simp [DSt.ids, hch] at hn
            | some c =>
              obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hch
              have s1 := s0.trans (q.step.mono (F := fun _ => True) (fun _ _ => trivial))
              have p1 : Step g (fun _ : Ev V X => True) O.m (O.m.push (.expr i f)) := Step.push q.step.inv trivial
              have s2 := s1.trans p1
              obtain ⟨k1, k2, k3, k4⟩ := kill_ok h hg c (O.m.push (.expr i f)) q.step.inv (GoodL.step s2.vs s2.next _ c5)
              have : Killed n (since m (kill g h c (O.m.push (.expr i f)))) := by
                rw [since_trans s2 k1]
                refine Killed.right (k4 n ?_)
                simpa [DSt.ids, hch] using hn
              simp only [killO]
              split
              · exact Or.inr this
              · exact Or.inr this
      split
      · exact key m.ds (VerStep.refl (curVer_le hi)) hi
      · split
        · obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg a.deps m.ds hi
          exact key _ b2 b3
        · exact Or.inl hn

theorem below_ids (a : App V X) (n : Nat) : n ∈ idsL a.below ↔ n ∈ idsL a.kids ∨ ∃ u, a.upd = some u ∧ n ∈ idsL u.kids := by
  unfold App.below
  cases a.upd with
  | none => simp [idsL]
  | some u => simp [idsL_append]

theorem stepB_keeps (hg : g.Acyclic) (el i : Nat) (d : Dir V X) (s : DSt V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) : ∀ n ∈ s.ids, n ∈ (stepB g h i d s m).1.ids ∨ Killed n (since m (stepB g h i d s m).2) := by
  intro n hn
  unfold stepB
  split
  · exact Or.inl hn
  · match s, hs with
    | .use none, ⟨_, p, h1⟩ => subst h1; cases p <;> exact Or.inl hn
    | .att a, ⟨x, h1, _⟩ => subst h1; exact Or.inl hn
    | .use (some a), hs =>
      obtain ⟨ref, p, h1, h2, h3, h4⟩ := hs
      subst h1
      cases p with
      | none => exact Or.inl hn
      | some pc =>
        cases hup : a.upd with
        | none => simp only [hup]; exact Or.inl hn
        | some u =>
          simp only [hup]
          obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg u.deps m.ds hi
          obtain ⟨g1, g2⟩ := goodL_split _ _ h3
          rw [hup] at g2
          split
          · have q := rerunUpd_ok h hg i a.f pc u { m with ds := (stale g u.deps m.ds).2 } b3 (GoodL.step b2 (Nat.le_refl m.next) _ g2)
            rcases (below_ids a n).mp hn with hk | ⟨u', hu', hk⟩
            · exact Or.inl ((below_ids _ n).mpr (Or.inl hk))
            · rw [hup] at hu'; cases hu'
              exact Or.inr (q.2.2.2.2.2.2.1 n hk)
          · exact Or.inl hn

theorem ids_eq (e : Eff V X) : e.ids = e.id :: idsL e.kids := by cases e; rw [Eff.ids]; rfl

theorem stepC_keeps (hg : g.Acyclic) (el i : Nat) (d : Dir V X) (s : DSt V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) : ∀ n ∈ s.ids, n ∈ (stepC g h el i d s m).1.ids ∨ Killed n (since m (stepC g h el i d s m).2) := by
  intro n hn
  unfold stepC
  split
  · exact Or.inl hn
  · match s, hs with
    | .use none, _ => simp [DSt.ids] at hn
    | .use (some a), hs =>
      obtain ⟨ref, p, h1, h2, h3, h4⟩ := hs
      subst h1
      have hst : stale g a.deps m.ds = (false, m.ds) := by rw [h2]; rfl
      simp only [hst, Bool.false_eq_true, ↓reduceIte]
      exact (visitApp_ok h hg a m hi h3).1.keeps n hn
    | .att a, hs =>
      obtain ⟨x, h1, h2, h3, h4⟩ := hs
      subst h1
      cases hch : a.child with
      | none => simp only [hch]; exact Or.inl hn
      | some c =>
        simp only [hch]
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hch
        have q := visit_ok h hg c m hi c4 c5
        simp only [DSt.ids, hch, ids_eq] at hn ⊢
        rcases List.mem_cons.mp hn with hn | hn
        · subst hn; exact Or.inl (by rw [q.same.1]; exact List.mem_cons_self ..)
        · rcases q.life with ⟨_, _, _, _, k⟩ | ⟨_, _, t1, t2, k0, _, k, _⟩
          · exact (k n hn).imp (List.mem_cons_of_mem _) id
          · rw [k0]; exact Or.inr (k n hn).left.left

/-! ### Changed signals -/

/-- The effects of user code below a directive, and the user effect of an attachment. -/
def DSt.nodes : DSt V X → List (Eff V X)
  | .use none => []
  | .use (some a) => nodesL a.below
  | .att a => match a.child with | some c => c.nodes | none => []

theorem nodesL_append (a b : List (Eff V X)) : nodesL (a ++ b) = nodesL a ++ nodesL b := by
  induction a with
  | nil => simp [nodesL]
  | cons e es ih => simp [nodesL, ih, List.append_assoc]

/-- An effect of the directive one of whose signals has changed runs in phase 3, or is destroyed. -/
theorem stepC_moved (hg : g.Acyclic) (el i : Nat) (d : Dir V X) (s : DSt V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) (hx : (stepC g h el i d s m).2.exc = none) :
    ∀ x ∈ s.nodes, ∀ p ∈ x.deps, m.ds.curVer p.sig ≠ p.ver →
      Ran x.id (since m (stepC g h el i d s m).2) ∨ Killed x.id (since m (stepC g h el i d s m).2) := by
  intro x hn p hp hne
  have hm := (stepC_ok h hg el i d s m hi hs).exc hx
  unfold stepC at hx ⊢
  rw [ite_eq_right (by simp [hm])] at hx ⊢
  match s, hs with
  | .use none, _ => simp [DSt.nodes] at hn
  | .use (some a), hs =>
    obtain ⟨ref, pa, h1, h2, h3, h4⟩ := hs
    subst h1
    have hst : stale g a.deps m.ds = (false, m.ds) := by rw [h2]; rfl
    simp only [hst, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    exact (visitApp_ok h hg a m hi h3).1.moved hx x hn p hp hne
  | .att a, hs =>
    obtain ⟨e, h1, h2, h3, h4⟩ := hs
    subst h1
    cases hch : a.child with
    | none => simp [DSt.nodes, hch] at hn
    | some c =>
      simp only [hch] at hx ⊢
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hch
      simp only [DSt.nodes, hch] at hn
      exact (visit_ok h hg c m hi c4 c5).moved hx x hn p hp hne

/-! ### A round that runs nothing -/

/-- Every effect of a directive has run and is up to date: a flush has nothing to do for it. -/
def DSt.Clean (e : DS V X R) : DSt V X → Prop
  | .use none => False
  | .use (some a) => CleanL e a.below ∧ ∀ u, a.upd = some u → Fresh e u.deps
  | .att a => a.ran = true ∧ Fresh e a.deps ∧ ∀ c, a.child = some c → c.Clean e

/-- The effects of user code of a directive, and the user effect of an attachment, are up to date. -/
def DSt.CleanKids (e : DS V X R) : DSt V X → Prop
  | .use none => False
  | .use (some a) => CleanL e a.below
  | .att a => ∀ c, a.child = some c → c.Clean e

theorem stepA_clean (hg : g.Acyclic) {el i : Nat} {x : Code V X} {a : Att V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hs : (DSt.att a).Good g h el i (.attach x) m.ds m.next) (hx : m.exc = none)
    (hr : (stepA g h el i (.attach x) (.att a) m).2.runs = m.runs) :
    a.ran = true ∧ Fresh (stepA g h el i (.attach x) (.att a) m).2.ds a.deps := by
  unfold stepA at hr ⊢
  rw [ite_eq_right (by simp [hx])] at hr ⊢
  dsimp only at hr ⊢
  obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg a.deps m.ds hi
  split at hr
  · rw [(evalAtt_ok h hg el i x a m hi hs).2.2.2.2.1] at hr; exact absurd hr (Nat.succ_ne_self _)
  · rename_i hran
    split at hr
    · rw [(evalAtt_ok h hg el i x a { m with ds := (stale g a.deps m.ds).2 } b3 (hs.step h b2 (Nat.le_refl _))).2.2.2.2.1] at hr
      exact absurd hr (Nat.succ_ne_self _)
    · rename_i hst
      rw [ite_eq_right hran, ite_eq_right hst]
      exact ⟨by simpa using hran, b4 (by simpa using hst)⟩

theorem stepB_clean (hg : g.Acyclic) {el i : Nat} {ref pc : Code V X} {a : App V X} {u : Upd V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hs : (DSt.use (some a)).Good g h el i (.use ref (some pc)) m.ds m.next) (hx : m.exc = none) (hup : a.upd = some u)
    (hr : (stepB g h i (.use ref (some pc)) (.use (some a)) m).2.runs = m.runs) :
    Fresh (stepB g h i (.use ref (some pc)) (.use (some a)) m).2.ds u.deps := by
  unfold stepB at hr ⊢
  rw [ite_eq_right (by simp [hx])] at hr ⊢
  simp only [hup] at hr ⊢
  obtain ⟨_, _, h1, h2, h3, h4⟩ := hs
  obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg u.deps m.ds hi
  obtain ⟨g1, g2⟩ := goodL_split _ _ h3
  rw [hup] at g2
  split at hr
  · rw [(rerunUpd_ok h hg i a.f pc u { m with ds := (stale g u.deps m.ds).2 } b3 (GoodL.step b2 (Nat.le_refl m.next) _ g2)).2.1] at hr
    exact absurd hr (Nat.succ_ne_self _)
  · rename_i hst
    rw [ite_eq_right hst]
    exact b4 (by simpa using hst)

theorem stepC_clean (hg : g.Acyclic) {el i : Nat} {d : Dir V X} {s : DSt V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) (hx : m.exc = none) (hr : (stepC g h el i d s m).2.runs = m.runs) :
    s.CleanKids (stepC g h el i d s m).2.ds := by
  unfold stepC at hr ⊢
  rw [ite_eq_right (by simp [hx])] at hr ⊢
  match s, hs with
  | .use none, ⟨ref, p, h1⟩ =>
    subst h1
    dsimp only at hr
    rw [(applyUse_ok h hg i el ref p m hi).2.1] at hr; exact absurd hr (Nat.succ_ne_self _)
  | .use (some a), hs =>
    obtain ⟨ref, pa, h1, h2, h3, h4⟩ := hs
    subst h1
    have hst : stale g a.deps m.ds = (false, m.ds) := by rw [h2]; rfl
    simp only [hst, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    exact ((visitApp_ok h hg a m hi h3).1.quiet hr).2.2.2 hx
  | .att a, hs =>
    obtain ⟨e, h1, h2, h3, h4⟩ := hs
    subst h1
    intro c hch
    simp only [hch] at hr ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hch
    exact ((visit_ok h hg c m hi c4 c5).quiet hr).2.2.2 hx

/-! ### Runs that a changed signal causes -/

/-- A changed signal of the attachment expression: phase 1 evaluates the expression. -/
theorem stepA_run (hg : g.Acyclic) {el i : Nat} {x : Code V X} {a : Att V X} {m : Mem V X R} (hi : Inv g m.ds) (hr : VR m.ds a.deps)
    (hx : m.exc = none) {p : Dep (Except X V)} (hp : p ∈ a.deps) (hne : m.ds.curVer p.sig ≠ p.ver) :
    ∃ d, VerStep m.ds d ∧ Inv g d ∧ stepA g h el i (.attach x) (.att a) m =
      (.att (evalAtt g h i el x a { m with ds := d }).1, (evalAtt g h i el x a { m with ds := d }).2) := by
  unfold stepA
  rw [ite_eq_right (by simp [hx])]
  obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg a.deps m.ds hi
  dsimp only
  split
  · exact ⟨m.ds, VerStep.refl (curVer_le hi), hi, rfl⟩
  · rw [ite_eq_left (stale_moved hg hi hr hp hne)]
    exact ⟨_, b2, b3, rfl⟩

/-- A changed signal of the parameter, of the deep read or of `update`: phase 2 runs the update
  effect. -/
theorem stepB_run (hg : g.Acyclic) {i : Nat} {ref pc : Code V X} {a : App V X} {u : Upd V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hr : VR m.ds u.deps) (hup : a.upd = some u) (hx : m.exc = none) {p : Dep (Except X V)} (hp : p ∈ u.deps)
    (hne : m.ds.curVer p.sig ≠ p.ver) :
    ∃ d, VerStep m.ds d ∧ Inv g d ∧ stepB g h i (.use ref (some pc)) (.use (some a)) m =
      (.use (some { a with upd := some (rerunUpd g h i a.f pc u { m with ds := d }).1 }), (rerunUpd g h i a.f pc u { m with ds := d }).2) := by
  unfold stepB
  rw [ite_eq_right (by simp [hx])]
  obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg u.deps m.ds hi
  simp only [hup]
  rw [ite_eq_left (stale_moved hg hi hr hp hne)]
  exact ⟨_, b2, b3, rfl⟩

/-- An effect that has not run, or one of whose signals has changed, runs when it is visited. -/
theorem visit_run (hg : g.Acyclic) {n : Eff V X} {m : Mem V X R} (hi : Inv g m.ds) (hr : VR m.ds n.deps) (hx : m.exc = none)
    (hn : n.ran = false ∨ ∃ p ∈ n.deps, m.ds.curVer p.sig ≠ p.ver) :
    ∃ d, VerStep m.ds d ∧ Inv g d ∧ visit g h n m = runNode g h n { m with ds := d } := by
  cases n with
  | mk k w b r dps td ks =>
    obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg dps m.ds hi
    rw [visit, ite_eq_right (by simp [hx])]
    split
    · exact ⟨m.ds, VerStep.refl (curVer_le hi), hi, rfl⟩
    · rename_i hran
      rcases hn with hn | ⟨p, hp, hne⟩
      · simp only [Eff.ran] at hn; simp [hn] at hran
      · have hst : (stale g dps m.ds).1 = true := stale_moved hg hi hr hp hne
        dsimp only
        rw [ite_eq_left hst]
        exact ⟨_, b2, b3, rfl⟩

end SvelteReactivity.Pkg14ElementDirectives06
