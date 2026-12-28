/-
  Annex D.1, package 07-reactivity-13: why an effect is destroyed or paused. An effect that is not a root effect is destroyed
  only if user code asks for it, or its parent starts a run or is destroyed; it is paused only by a pause of an effect
  between it and its nearest root effect.

  Clause references: sec-destroyeffect, sec-destroyeffectchildren, sec-pauseeffect, sec-runeffect, sec-createeffect.
-/
import SvelteReactivity.Pkg07Reactivity13Vers

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity13

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps)

variable {V X R : Type}

/-- Only a pause makes an effect inert: an effect that is inert is no root effect, and an effect between it and its nearest root
  effect has been paused. So the pause of the creator of a root effect does not count, also for an effect that is created
  later. -/
def Ih (st : TS V X R) : Prop := ∀ x s, st.shp x = some s → s.inert = true → s.k ≠ .root ∧ ∃ e, Ev.pause e ∈ st.ev ∧ Below st.shp e x

theorem Below.fwd {σ σ' : Nat → Option Shp} (hk : ∀ x s, σ x = some s → ∃ s', σ' x = some s' ∧ s'.k = s.k ∧ (s.k ≠ .root → s'.parent = s.parent))
    {e x : Nat} (h : Below σ e x) : Below σ' e x := by
  induction h with
  | refl => exact .refl
  | sub h1 h2 h3 _ ih =>
    obtain ⟨s', k1, k2, k3⟩ := hk _ _ h1
    exact .sub k1 (by rw [k2]; exact h2) ((k3 h2).trans h3) ih

/-- `Ih` for the effects that existed. -/
theorem Ih.keep {a b : TS V X R} (j : Ih a) (hev : ∃ l, b.ev = a.ev ++ l)
    (hk : ∀ x s, a.shp x = some s → ∃ s', b.shp x = some s' ∧ s'.k = s.k ∧ (s.k ≠ .root → s'.parent = s.parent)) {x : Nat} {s : Shp} (hs : a.shp x = some s) (hi : s.inert = true) :
    s.k ≠ .root ∧ ∃ e, Ev.pause e ∈ b.ev ∧ Below b.shp e x := by
  obtain ⟨h1, e, h2, h3⟩ := j x s hs hi
  obtain ⟨l, hl⟩ := hev
  exact ⟨h1, e, by rw [hl]; exact List.mem_append_left _ h2, h3.fwd hk⟩

/-- What happened to the life and to the pauses of the effects between `a` and `b`. `P` holds for the effects that the
  operation itself destroys. -/
structure Lf (P : Nat → Prop) (a b : TS V X R) : Prop where
  ev : ∃ l, b.ev = a.ev ++ l
  ki : ∀ x s, a.shp x = some s → ∃ s', b.shp x = some s' ∧ s'.k = s.k ∧ (s.k ≠ .root → s'.parent = s.parent)
  de : ∀ x s s' l, a.shp x = some s → b.shp x = some s' → b.ev = a.ev ++ l → s.dead = false → s'.dead = true → Ev.destroy x ∈ l
  dd : ∀ x s s' l, a.shp x = some s → b.shp x = some s' → b.ev = a.ev ++ l → s.k ≠ .root → s.dead = false → s'.dead = true →
    Ev.ask x ∈ l ∨ (∃ p, s.parent = some p ∧ (Ev.start p ∈ l ∨ Ev.destroy p ∈ l)) ∨ P x
  pa : ∀ x s s' l, a.shp x = some s → b.shp x = some s' → b.ev = a.ev ++ l → s.k ≠ .root → s.inert = false → s'.inert = true →
    ∃ e, Ev.pause e ∈ l ∧ Below a.shp e x
  ih : Ih a → Ih b

/-- The parent of an effect that is not a root effect exists. -/
def Cl (st : TS V X R) : Prop := ∀ x s p, st.shp x = some s → s.k ≠ .root → s.parent = some p → ∃ q, st.shp p = some q

theorem Tree.cl {E : Nat → Prop} {st : TS V X R} (t : Tree E st) : Cl st := fun x s p h _ hp =>
  (t.lt p).mpr (Nat.lt_trans (t.par h hp) ((t.lt x).mp ⟨s, h⟩))

theorem Below.back {a b : TS V X R} (hc : Cl a) (hk : ∀ x s, a.shp x = some s → ∃ s', b.shp x = some s' ∧ s'.k = s.k ∧ (s.k ≠ .root → s'.parent = s.parent))
    {e x : Nat} (h : Below b.shp e x) : (∃ s, a.shp x = some s) → Below a.shp e x := by
  induction h with
  | refl => exact fun _ => .refl
  | sub h1 h2 h3 _ ih =>
    rintro ⟨s, hs⟩
    obtain ⟨s', k1, k2, k3⟩ := hk _ s hs
    rw [h1] at k1; cases k1
    have hr : s.k ≠ .root := by rw [← k2]; exact h2
    have hp := (k3 hr).symm.trans h3
    exact .sub hs hr hp (ih (hc _ s _ hs hr hp))

theorem Lf.trans {P Q W : Nat → Prop} {a b c : TS V X R} (hc : Cl a) (h : Lf P a b) (k : Lf Q b c) (hP : ∀ x, P x → W x) (hQ : ∀ x, Q x → W x) : Lf W a c := by
  obtain ⟨m, hm⟩ := h.ev
  obtain ⟨n, hn⟩ := k.ev
  have hl : ∀ l, c.ev = a.ev ++ l → l = m ++ n := fun l hl => List.append_cancel_left (hl.symm.trans (by rw [hn, hm, List.append_assoc]))
  refine ⟨⟨m ++ n, by rw [hn, hm, List.append_assoc]⟩, fun x s hs => ?_, fun x s s' l hs hs' he hd hd' => ?_, fun x s s' l hs hs' he hr hd hd' => ?_, fun x s s' l hs hs' he hr hi hi' => ?_, k.ih ∘ h.ih⟩
  · obtain ⟨s1, h1, h2, h3⟩ := h.ki x s hs
    obtain ⟨s2, k1, k2, k3⟩ := k.ki x s1 h1
    exact ⟨s2, k1, k2.trans h2, fun hr => (k3 (by rw [h2]; exact hr)).trans (h3 hr)⟩
  · obtain ⟨s1, h1, h2, h3⟩ := h.ki x s hs
    rw [hl l he]
    cases hd1 : s1.dead with
    | true => exact List.mem_append_left _ (h.de x s s1 m hs h1 hm hd hd1)
    | false => exact List.mem_append_right _ (k.de x s1 s' n h1 hs' hn hd1 hd')
  · obtain ⟨s1, h1, h2, h3⟩ := h.ki x s hs
    rw [hl l he]
    cases hd1 : s1.dead with
    | true =>
      rcases h.dd x s s1 m hs h1 hm hr hd hd1 with e | ⟨p, e1, e2⟩ | e
      · exact .inl (List.mem_append_left _ e)
      · exact .inr (.inl ⟨p, e1, e2.imp (List.mem_append_left _) (List.mem_append_left _)⟩)
      · exact .inr (.inr (hP x e))
    | false =>
      rcases k.dd x s1 s' n h1 hs' hn (by rw [h2]; exact hr) hd1 hd' with e | ⟨p, e1, e2⟩ | e
      · exact .inl (List.mem_append_right _ e)
      · exact .inr (.inl ⟨p, (h3 hr).symm.trans e1, e2.imp (List.mem_append_right _) (List.mem_append_right _)⟩)
      · exact .inr (.inr (hQ x e))
  · obtain ⟨s1, h1, h2, h3⟩ := h.ki x s hs
    rw [hl l he]
    cases hi1 : s1.inert with
    | true =>
      obtain ⟨e, e1, e2⟩ := h.pa x s s1 m hs h1 hm hr hi hi1
      exact ⟨e, List.mem_append_left _ e1, e2⟩
    | false =>
      obtain ⟨e, e1, e2⟩ := k.pa x s1 s' n h1 hs' hn (by rw [h2]; exact hr) hi1 hi'
      exact ⟨e, List.mem_append_right _ e1, e2.back hc h.ki ⟨s, hs⟩⟩

/-- An operation that destroys and pauses nothing. -/
theorem Lf.same {P : Nat → Prop} {a b : TS V X R} (hev : ∃ l, b.ev = a.ev ++ l)
    (h : ∀ x s, a.shp x = some s → ∃ s', b.shp x = some s' ∧ s'.k = s.k ∧ (s.k ≠ .root → s'.parent = s.parent) ∧ s'.dead = s.dead ∧ (s'.inert = true → s.inert = true))
    (hn : ∀ x, a.shp x = none → b.shp x = none) : Lf P a b := by
  refine ⟨hev, fun x s hs => ?_, fun x s s' l hs hs' he hd hd' => ?_, fun x s s' l hs hs' he hr hd hd' => ?_, fun x s s' l hs hs' he hr hi hi' => ?_, fun j x s' hs' hi => ?_⟩
  rotate_right
  ·
    cases hs : a.shp x with
    | none => rw [hn x hs] at hs'; cases hs'
    | some s =>
      obtain ⟨s1, h1, h2, h3, h4, h5⟩ := h x s hs
      rw [hs'] at h1; cases h1
      have k := j.keep hev (fun x s hs => let ⟨s1, h1, h2, h3, _⟩ := h x s hs; ⟨s1, h1, h2, h3⟩) hs (h5 hi)
      exact ⟨by rw [h2]; exact k.1, k.2⟩
  all_goals obtain ⟨s1, h1, h2, h3, h4, h5⟩ := h x s hs
  · exact ⟨s1, h1, h2, h3⟩
  · rw [hs'] at h1; cases h1; rw [h4, hd] at hd'; cases hd'
  · rw [hs'] at h1; cases h1; rw [h4, hd] at hd'; cases hd'
  · rw [hs'] at h1; cases h1; rw [h5 hi'] at hi; cases hi

theorem Lf.shp {P : Nat → Prop} {a b : TS V X R} (hev : ∃ l, b.ev = a.ev ++ l) (h : b.shp = a.shp) : Lf P a b :=
  .same hev (fun x s hs => ⟨s, by rw [h]; exact hs, rfl, fun _ => rfl, rfl, id⟩) (fun x hx => by rw [h]; exact hx)

theorem Lf.refl {P : Nat → Prop} (a : TS V X R) : Lf P a a := .shp ⟨[], by simp⟩ rfl

/-- A change of one record that keeps [[Kind]], [[Parent]], [[Destroyed]] and [[Inert]]. -/
theorem Lf.upE {P : Nat → Prop} (e : Nat) (f : Ef V X → Ef V X) (st : TS V X R)
    (h : ∀ r, st.effs e = some r → (f r).k = r.k ∧ (r.k ≠ .root → (f r).parent = r.parent) ∧ (f r).dead = r.dead ∧ (f r).inert = r.inert) : Lf P st (upE e f st) := by
  refine .same ⟨[], by rw [(upE_fields e f st).2.2.2.1]; simp⟩ (fun x s hs => ?_) (fun x hx => ?_)
  rotate_right
  ·
    have hx : st.effs x = none := by
      cases h : st.effs x with
      | none => rfl
      | some r => rw [shp_some h] at hx; cases hx
    unfold TS.shp; rw [upE_eff]; split
    · rename_i h; subst h; rw [hx]; rfl
    · rw [hx]; rfl
  obtain ⟨r, hr, rfl⟩ := shp_inv hs
  by_cases hx : x = e
  · subst hx
    obtain ⟨h1, h2, h3, h4⟩ := h r hr
    exact ⟨(f r).shp, shp_some (by rw [upE_eff, ite_eq_left rfl, hr]; rfl), h1, h2, h3, fun hi => h4.symm.trans hi⟩
  · exact ⟨r.shp, shp_some (by rw [upE_eff, ite_eq_right hx]; exact hr), rfl, fun _ => rfl, rfl, id⟩

/-- The effects that the operation itself destroys have a parent that starts a run or is destroyed. -/
theorem Lf.absorb {P Q : Nat → Prop} {a b : TS V X R} (h : Lf P a b)
    (hP : ∀ x s l, a.shp x = some s → s.k ≠ .root → b.ev = a.ev ++ l → P x → Ev.ask x ∈ l ∨ (∃ p, s.parent = some p ∧ (Ev.start p ∈ l ∨ Ev.destroy p ∈ l)) ∨ Q x) : Lf Q a b :=
  ⟨h.ev, h.ki, h.de, fun x s s' l hs hs' he hr hd hd' => by
      rcases h.dd x s s' l hs hs' he hr hd hd' with e | e | e
      · exact .inl e
      · exact .inr (.inl e)
      · exact hP x s l hs hr he e, h.pa, h.ih⟩

/-! ### Operations that keep the shape of the tree -/

section
variable [Inhabited V] [DecidableEq V] [Keep V X] {g : G V X R}

theorem foldl_shp {α : Type} (f : TS V X R → α → TS V X R) (h : ∀ st x, (f st x).shp = st.shp) : ∀ (l : List α) (st : TS V X R), (l.foldl f st).shp = st.shp
  | [], _ => rfl
  | x :: l, st => (foldl_shp f h l _).trans (h st x)

theorem clean_shp (e : Nat) (st : TS V X R) : (upE e (fun r => { r with st := .clean, left := none }) st).shp = st.shp :=
  upE_shp (e := e) (f := fun r => { r with st := .clean, left := none }) (fun _ => rfl) st

theorem ensure_shp (st : TS V X R) : (ensure st).shp = st.shp := shp_congr (d_eq st).2

theorem upF_shp (f : Pf → Pf) (st : TS V X R) : (upF f st).shp = st.shp := by unfold upF; split <;> rfl

theorem markOne_shp (e : Nat) (s : St) (st : TS V X R) : (markOne e s st).shp = st.shp := by
  unfold markOne; split
  · rfl
  · split
    · rfl
    · split
      · exact upE_shp (e := e) (f := Ef.raiseTo s) (fun _ => rfl) st
      · exact scheduleE_shp ..

theorem addW_shp (x : Sig) (st : TS V X R) : (addW x st).shp = st.shp := by
  unfold addW; split
  · split <;> rfl
  · rfl

theorem weaken_shp (f : Fr V X) (st : TS V X R) : (weaken f st).shp = st.shp := by
  unfold weaken; split
  · rfl
  · exact upE_shp (e := f.e) (f := fun r => { r with st := if r.st = .dirty then .maybe else r.st }) (fun _ => rfl) st

theorem wr_shp (i : Nat) (v : V) (st : TS V X R) : (wr g i v st).shp = st.shp := by
  unfold wr; split
  · rfl
  · exact ((addW_shp _ _).trans (foldl_shp (fun st (p : Nat × St) => markOne p.1 p.2 st) (fun st p => markOne_shp p.1 p.2 st) _ _)).trans (ensure_shp st)

theorem wrL_shp (ws : List (Nat × V)) (st : TS V X R) : (wrL g ws st).shp = st.shp :=
  foldl_shp (fun st (p : Nat × V) => wr g p.1 p.2 st) (fun st p => wr_shp p.1 p.2 st) ws { st with ar := none }

theorem selfInv_shp (f : Fr V X) (st : TS V X R) : (selfInv f st).shp = st.shp := by
  unfold selfInv; split
  · split
    · exact scheduleE_shp ..
    · split
      · exact scheduleE_shp ..
      · rfl
  · rfl

theorem commit_shp (td : Option (List (Nat × V))) (st : TS V X R) : (commit g td st).shp = st.shp := by
  unfold commit; split
  · rfl
  · rename_i f fs _
    split
    · rfl
    · split
      · split
        · exact wrL_shp ..
        · rfl
      · refine (show (selfInv f _).shp = _ from (selfInv_shp f _).trans (weaken_shp f _)).trans ?_
        exact upE_shp (e := f.e) (f := fun r => { r with deps := f.acc, ran := true, td := td }) (fun _ => rfl) st

theorem startRun_shp (e : Nat) (a0 : Option Nat) (st : TS V X R) : (startRun e a0 st).shp = st.shp := by
  unfold startRun; split
  · rename_i r hr
    funext x; simp only [TS.shp, oset]; split
    · rename_i h; subst h; rw [hr]; rfl
    · rfl
  · rfl

theorem isDirty_shp (e : Nat) (st : TS V X R) : (isDirty g e st).2.shp = st.shp := by
  unfold isDirty; split
  · rfl
  · split
    · rfl
    · rfl
    · dsimp only; split
      · rfl
      · exact upE_shp (e := e) (f := fun r => { r with st := .clean, left := none }) (fun _ => rfl) _

theorem tear_shp (e : Nat) (st : TS V X R) : (tear g e st).shp = st.shp := by
  unfold tear; split
  · rename_i r hr
    split
    · refine (wrL_shp ..).trans ?_
      funext x; simp only [TS.shp, oset, emit]; split
      · rename_i h; subst h; rw [hr]; rfl
      · rfl
    · rfl
  · rfl

theorem schedM_shp (l : List Nat) (st : TS V X R) : (l.foldl (fun s x => if s.nc x then scheduleE x .maybe s else s) st).shp = st.shp :=
  foldl_shp _ (fun s x => by split; exact scheduleE_shp ..; rfl) l st

theorem resched_shp (c : Nat) (st : TS V X R) : (resched c st).shp = st.shp := by
  unfold resched; dsimp only
  refine (foldl_shp _ (fun s x => ?_) _ _).trans ?_
  · split
    · split
      · exact scheduleE_shp ..
      · rfl
    · rfl
  · funext x; simp only [TS.shp]
    cases st.effs x with
    | none => rfl
    | some r => simp only [Option.map_some]; split <;> rfl

theorem openB_shp (b : Nat) (st : TS V X R) : (openB b st).shp = st.shp :=
  foldl_shp (fun s (p : Nat × St) => { upE p.1 (Ef.raiseTo p.2) s with sched := s.sched ++ [p.1] }) (fun s p => upE_shp (e := p.1) (f := Ef.raiseTo p.2) (fun _ => rfl) s) st.unproc st

theorem recollect_shp (st : TS V X R) : (recollect st).shp = st.shp := by
  unfold recollect; split
  · rfl
  · split <;> rfl

theorem commitB_shp (st : TS V X R) : (commitB st).shp = st.shp := by
  unfold commitB; split
  · rfl
  · dsimp only; split
    · rfl
    · exact (schedM_shp _ _).trans (ensure_shp _)

theorem climb_shp : ∀ (n a : Nat) (st : TS V X R), (climb n a st).shp = st.shp
  | 0, _, _ => rfl
  | n + 1, a, st => by
    unfold climb; split
    · exact upF_shp _ st
    · rename_i p _
      split
      · rfl
      · split
        · split
          · rfl
          · dsimp only
            refine (climb_shp n p _).trans ?_
            have h := upE_shp (e := p) (f := fun r => { r with st := St.dirty }) (fun _ => rfl) st
            split
            · exact (upF_shp _ _).trans h
            · exact h
        · exact climb_shp n p st

theorem resolveL_shp : ∀ (l : List Nat) (st : TS V X R), (resolveL l st).shp = st.shp
  | [], _ => rfl
  | e :: es, st => by
    unfold resolveL; dsimp only; split
    · exact (resolveL_shp es _).trans (climb_shp _ _ { st with sched := es })
    · exact resolveL_shp es { st with sched := es }

/-! ### Operations that change the tree -/

theorem attach_lf {P : Nat → Prop} (par : Option Nat) (c : Nat) (st : TS V X R) : Lf P st (attach par c st) := by
  unfold attach; split
  · exact .upE _ _ _ (fun _ _ => ⟨rfl, fun _ => rfl, rfl, rfl⟩)
  · exact .refl st

theorem attachS_lf {P : Nat → Prop} (par : Option Nat) (c n0 : Nat) (st : TS V X R) : Lf P st (attachS par c n0 st) := by
  have h1 : Lf P st (attach par c { st with fresh := st.fresh.tail }) := by
    have := attach_lf (P := P) par c { st with fresh := st.fresh.tail }
    exact ⟨this.ev, this.ki, this.de, this.dd, this.pa, this.ih⟩
  unfold attachS; dsimp only; split
  · obtain ⟨⟨l, hl⟩, _⟩ := (resched_step c (attach par c { st with fresh := st.fresh.tail })).later
    have hs := resched_shp c (attach par c { st with fresh := st.fresh.tail })
    generalize resched c (attach par c { st with fresh := st.fresh.tail }) = b at hl hs ⊢
    generalize attach par c { st with fresh := st.fresh.tail } = a at h1 hl hs
    obtain ⟨m, hm⟩ := h1.ev
    refine ⟨⟨m ++ l, by rw [hl, hm, List.append_assoc]⟩, by rw [hs]; exact h1.ki, ?_, ?_, ?_, fun j x s h2 h3 => ?_⟩
    rotate_right
    ·
      rw [hs] at h2 ⊢
      obtain ⟨k1, e, k2, k3⟩ := h1.ih j x s h2 h3
      exact ⟨k1, e, by rw [hl]; exact List.mem_append_left _ k2, k3⟩
    all_goals rw [hs]
    all_goals
      intro x s s' n k1 k2 k3 <;> have hn : n = m ++ l := List.append_cancel_left (k3.symm.trans (by rw [hl, hm, List.append_assoc])) <;> subst hn
    · exact fun k4 k5 => List.mem_append_left _ (h1.de x s s' m k1 k2 hm k4 k5)
    · intro k4 k5 k6
      rcases h1.dd x s s' m k1 k2 hm k4 k5 k6 with e | ⟨p, e1, e2⟩ | e
      · exact .inl (List.mem_append_left _ e)
      · exact .inr (.inl ⟨p, e1, e2.imp (List.mem_append_left _) (List.mem_append_left _)⟩)
      · exact .inr (.inr e)
    · intro k4 k5 k6
      obtain ⟨e, e1, e2⟩ := h1.pa x s s' m k1 k2 hm k4 k5 k6
      exact ⟨e, List.mem_append_left _ e1, e2⟩
  · exact h1

theorem create_lf {P : Nat → Prop} (par : Option Nat) (t : Nat) {st : TS V X R} (w : WF st) : Lf P st (create g par t st) := by
  have key : ∀ x s, st.shp x = some s → (create g par t st).shp x = some s := fun x s hs => by
    obtain ⟨r, hr, rfl⟩ := shp_inv hs
    have := w.lt x r hr
    refine shp_some ?_
    simp only [create, oset]; rw [ite_eq_right (Nat.ne_of_lt this)]; exact hr
  have hev : ∃ l, (create g par t st).ev = st.ev ++ l := ⟨_, rfl⟩
  have hk : ∀ x s, st.shp x = some s → ∃ s', (create g par t st).shp x = some s' ∧ s'.k = s.k ∧ (s.k ≠ .root → s'.parent = s.parent) :=
    fun x s hs => ⟨s, key x s hs, rfl, fun _ => rfl⟩
  refine ⟨hev, hk, fun x s s' l hs hs' _ hd hd' => ?_, fun x s s' l hs hs' _ _ hd hd' => ?_, fun x s s' l hs hs' _ _ hi hi' => ?_, fun j x s' hs' hi => ?_⟩
  · rw [key x s hs] at hs'; cases hs'; rw [hd] at hd'; cases hd'
  · rw [key x s hs] at hs'; cases hs'; rw [hd] at hd'; cases hd'
  · rw [key x s hs] at hs'; cases hs'; rw [hi] at hi'; cases hi'
  · cases hs : st.shp x with
    | some s => rw [key x s hs] at hs'; cases hs'; exact j.keep hev hk hs hi
    | none =>
      by_cases hx : x = st.next
      · -- the new effect is inert only if its parent is
        subst hx
        have hs1 := hs'
        unfold TS.shp create at hs'; simp only [oset, ↓reduceIte, Option.map_some, Option.some.injEq] at hs'
        subst hs'
        simp only [Ef.shp, Bool.and_eq_true, decide_eq_true_eq] at hi
        obtain ⟨h1, h2⟩ := hi
        cases par with
        | none => cases h2
        | some p =>
          have h2 : (st.effs p).any (·.inert) = true := h2
          cases hp : st.effs p with
          | none => rw [hp] at h2; cases h2
          | some r =>
            rw [hp] at h2
            obtain ⟨_, e, k1, k2⟩ := j.keep hev hk (shp_some hp) h2
            exact ⟨h1, e, k1, .sub hs1 h1 rfl k2⟩
      · exfalso
        unfold TS.shp create at hs'; simp only [oset] at hs'; rw [ite_eq_right hx] at hs'
        unfold TS.shp at hs; rw [hs] at hs'; cases hs'

theorem pause_lf {P : Nat → Prop} (e : Nat) (st : TS V X R) : Lf P st (pauseE e st) := by
  unfold pauseE; split
  · exact .refl st
  · rename_i hne0
    generalize hb : ({ st with effs := fun x => (st.effs x).map (fun r => if region st e x then { r with inert := true, own := r.own || decide (x = e) } else r) } : TS V X R) = b
    have hbe : ∀ x, b.effs x = (st.effs x).map (fun r => if region st e x then { r with inert := true, own := r.own || decide (x = e) } else r) := fun x => by rw [← hb]
    have hev : (emit (.pause e) b).ev = st.ev ++ [.pause e] := by rw [← hb]; rfl
    have key : ∀ x s, st.shp x = some s → ∃ s', b.shp x = some s' ∧ s'.k = s.k ∧ s'.parent = s.parent ∧ s'.dead = s.dead ∧ (s'.inert = true → s.inert = true ∨ region st e x = true) := by
      intro x s hs
      obtain ⟨r, hr, rfl⟩ := shp_inv hs
      refine ⟨_, shp_some (by rw [hbe, hr]; rfl), ?_⟩
      dsimp only; split
      · rename_i h; exact ⟨rfl, rfl, rfl, fun _ => .inr h⟩
      · exact ⟨rfl, rfl, rfl, .inl⟩
    have hsh : (emit (.pause e) b).shp = b.shp := rfl
    refine ⟨⟨_, hev⟩, fun x s hs => ?_, fun x s s' l hs hs' he hd hd' => ?_, fun x s s' l hs hs' he hr hd hd' => ?_, fun x s s' l hs hs' he hr hi hi' => ?_, fun j x s' hs' hi => ?_⟩
    rotate_right
    ·
      have hk : ∀ x s, st.shp x = some s → ∃ s', (emit (.pause e) b).shp x = some s' ∧ s'.k = s.k ∧ (s.k ≠ .root → s'.parent = s.parent) :=
        fun x s hs => let ⟨s1, h1, h2, h3, _⟩ := key x s hs; ⟨s1, h1, h2, fun _ => h3⟩
      cases hs : st.effs x with
      | none =>
        rw [hsh] at hs'; unfold TS.shp at hs'; rw [hbe, hs] at hs'; cases hs'
      | some r =>
        obtain ⟨s1, h1, h2, h3, h4, h5⟩ := key x _ (shp_some hs)
        rw [hsh, h1] at hs'; cases hs'
        rcases h5 hi with h | h
        · have k := j.keep ⟨_, hev⟩ hk (shp_some hs) h
          exact ⟨by rw [h2]; exact k.1, k.2⟩
        · refine ⟨fun hroot => ?_, e, by rw [hev]; simp, (region_below h).fwd hk⟩
          have hroot : r.k = .root := h2.symm.trans hroot
          have hxe : x ≠ e := fun hxe => by subst hxe; rw [hs] at hne0; exact hne0 (by simp [hroot])
          have hb := region_below h
          cases hb with
          | refl => exact hxe rfl
          | sub k1 k2 _ _ => rw [shp_some hs] at k1; cases k1; exact k2 hroot
    all_goals obtain ⟨s1, h1, h2, h3, h4, h5⟩ := key x s hs
    · exact ⟨s1, h1, h2, fun _ => h3⟩
    · rw [hsh, h1] at hs'; cases hs'; rw [h4, hd] at hd'; cases hd'
    · rw [hsh, h1] at hs'; cases hs'; rw [h4, hd] at hd'; cases hd'
    · rw [hsh, h1] at hs'; cases hs'
      have : l = [.pause e] := List.append_cancel_left (he.symm.trans hev)
      rcases h5 hi' with h | h
      · rw [hi] at h; cases h
      · exact ⟨e, by rw [this]; simp, region_below h⟩

theorem resume_lf {P : Nat → Prop} (e : Nat) (st : TS V X R) : Lf P st (resumeE e st) := by
  have hev := (resumeE_step e st).later.1
  unfold resumeE at hev ⊢; split
  · exact .refl st
  · rename_i h
    rw [ite_eq_right h] at hev
    dsimp only at hev ⊢
    refine .same hev (fun x s hs => ?_) (fun x hx => ?_)
    rotate_right
    ·
      rw [schedM_shp]; unfold TS.shp at hx ⊢; dsimp only
      cases h : st.effs x with
      | none => rfl
      | some r => rw [h] at hx; cases hx
    rw [schedM_shp]
    obtain ⟨r, hr, rfl⟩ := shp_inv hs
    refine ⟨_, shp_some (by dsimp only; rw [hr]; rfl), ?_⟩
    dsimp only; split
    · exact ⟨rfl, fun _ => rfl, rfl, fun h => by cases h⟩
    · exact ⟨rfl, fun _ => rfl, rfl, id⟩

theorem markDead_aux {e : Nat} {st a : TS V X R} (k0 : a.ev = st.ev)
    (k1 : ∀ x r, st.effs x = some r → ∃ r', a.effs x = some r' ∧ r'.k = r.k ∧ r'.parent = r.parent ∧ r'.dead = r.dead ∧ r'.inert = r.inert)
    (k2 : ∀ x, st.effs x = none → a.effs x = none) :
    Lf (· = e) st (emit (.destroy e) (upE e (fun r => { r with dead := true }) a)) ∧
      ∀ l, (emit (.destroy e) (upE e (fun r => { r with dead := true }) a)).ev = st.ev ++ l → Ev.destroy e ∈ l := by
  have hev : (emit (.destroy e) (upE e (fun r => { r with dead := true }) a)).ev = st.ev ++ [.destroy e] := by
    show (upE _ _ a).ev ++ _ = _; rw [(upE_fields _ _ a).2.2.2.1, k0]
  have key : ∀ x s, st.shp x = some s → ∃ s', (emit (.destroy e) (upE e (fun r => { r with dead := true }) a)).shp x = some s' ∧ s'.k = s.k ∧ s'.parent = s.parent ∧ s'.inert = s.inert ∧ (x ≠ e → s'.dead = s.dead) := by
    intro x s hs
    obtain ⟨q, hq, rfl⟩ := shp_inv hs
    obtain ⟨q', m1, m2, m3, m4, m5⟩ := k1 x q hq
    by_cases hx : x = e
    · subst hx
      exact ⟨_, shp_some (r := { q' with dead := true }) (by show (upE _ _ a).effs x = _; rw [upE_eff, ite_eq_left rfl, m1]; rfl), m2, m3, m5, fun h => absurd rfl h⟩
    · exact ⟨_, shp_some (by show (upE _ _ a).effs x = _; rw [upE_eff, ite_eq_right hx]; exact m1), m2, m3, m5, fun _ => m4⟩
  have keyn : ∀ x, st.effs x = none → (emit (.destroy e) (upE e (fun r => { r with dead := true }) a)).shp x = none := by
    intro x hx
    show ((upE _ _ a).effs x).map _ = none
    rw [upE_eff]; split
    · rename_i h; subst h; rw [k2 x hx]; rfl
    · rw [k2 x hx]; rfl
  generalize emit (.destroy e) (upE e (fun r => { r with dead := true }) a) = b at hev key keyn ⊢
  have hl : ∀ l, b.ev = st.ev ++ l → l = [.destroy e] := fun l he => List.append_cancel_left (he.symm.trans hev)
  refine ⟨⟨⟨_, hev⟩, fun x s hs => ?_, fun x s s' l hs hs' he hd hd' => ?_, fun x s s' l hs hs' he hr hd hd' => ?_, fun x s s' l hs hs' he hr hi hi' => ?_, fun j x s' hs' hi => ?_⟩, fun l h => by rw [hl l h]; simp⟩
  rotate_right
  ·
    cases hs : st.effs x with
    | none => rw [keyn x hs] at hs'; cases hs'
    | some r =>
      obtain ⟨s1, h1, h2, h3, h4, _⟩ := key x _ (shp_some hs)
      rw [h1] at hs'; cases hs'
      have k := j.keep ⟨_, hev⟩ (fun x s hs => let ⟨s1, h1, h2, h3, _⟩ := key x s hs; ⟨s1, h1, h2, fun _ => h3⟩) (shp_some hs) (h4.symm.trans hi)
      exact ⟨by rw [h2]; exact k.1, k.2⟩
  all_goals obtain ⟨s1, h1, h2, h3, h4, h5⟩ := key x s hs
  · exact ⟨s1, h1, h2, fun _ => h3⟩
  · rw [h1] at hs'; cases hs'
    by_cases hx : x = e
    · subst hx; rw [hl l he]; simp
    · rw [h5 hx, hd] at hd'; cases hd'
  · rw [h1] at hs'; cases hs'
    by_cases hx : x = e
    · exact .inr (.inr hx)
    · rw [h5 hx, hd] at hd'; cases hd'
  · rw [h1] at hs'; cases hs'; rw [h4, hi] at hi'; cases hi'

theorem markDead_lf (e : Nat) (st : TS V X R) : Lf (· = e) st (markDead e st) ∧ ((∃ r, st.effs e = some r ∧ r.dead = false) → ∀ l, (markDead e st).ev = st.ev ++ l → Ev.destroy e ∈ l) := by
  unfold markDead; split
  · rename_i r hr
    split
    · rename_i hd; exact ⟨.refl st, fun ⟨q, h1, h2⟩ => by rw [hr] at h1; cases h1; rw [hd] at h2; cases h2⟩
    · rename_i hd
      have := markDead_aux (e := e) (st := st) (a := match r.parent with | some p => upE p (fun r => { r with kids := r.kids.filter (fun x => x ≠ e) }) st | none => st)
        (by split; exact (upE_fields _ _ st).2.2.2.1; rfl) (fun x q hq => by
          split
          · rw [upE_eff]; split
            · rename_i h; subst h; rw [hq]; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
            · exact ⟨q, hq, rfl, rfl, rfl, rfl⟩
          · exact ⟨q, hq, rfl, rfl, rfl, rfl⟩) (fun x hx => by
          split
          · rw [upE_eff]; split
            · rename_i h; rw [← h, hx]; rfl
            · exact hx
          · exact hx)
      exact ⟨this.1, fun _ => this.2⟩
  · rename_i hr; exact ⟨.refl st, fun ⟨q, h1, _⟩ => by rw [hr] at h1; cases h1⟩

/-! ### DestroyEffect -/

variable (g)

theorem kill_lf : ∀ n : Nat, (∀ (e : Nat) (st : TS V X R) (E A H : Nat → Prop), WF st → Inv g.x E A H st → Ok (go g n (.destroyE e) st) → Lf (· = e) st (go g n (.destroyE e) st)) ∧
    (∀ (cs : List Nat) (st : TS V X R) (E A H : Nat → Prop), WF st →
      Inv g.x (fun x => E x ∨ (x ∈ cs ∧ ∃ s, st.shp x = some s ∧ s.k ≠ .root)) (fun x => A x ∨ (x ∈ cs ∧ ∃ s, st.shp x = some s ∧ s.k ≠ .root)) H st →
      Ok (go g n (.kill cs) st) → Lf (· ∈ cs) st (go g n (.kill cs) st)) := by
  intro n
  induction n with
  | zero => exact ⟨fun e st _ _ _ _ _ h => (fuel_ok g _ _ h).elim, fun e st _ _ _ _ _ h => (fuel_ok g _ _ h).elim⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro e st E A H w i hx
      have hcl := i.tree.cl
      unfold go at hx ⊢; split at hx
      · exact .refl st
      · rename_i r hr
        split at hx
        · rename_i hd; rw [ite_eq_left hd]; exact .refl st
        · rename_i hd
          rw [ite_eq_right hd]
          have i1 := cut_inv (e := e) r.kids (fun _ => []) (fun _ _ h => by cases h) (fun q hq x hx _ => by rw [hr] at hq; cases hq; exact hx) i
          have l1 : Lf Non st (upE e (fun r => { r with kids := [] }) st) := .upE _ _ _ (fun _ _ => ⟨rfl, fun _ => rfl, rfl, rfl⟩)
          have w1 : WF (upE e (fun r => { r with kids := [] }) st) := (upE_step' e (fun r => { r with kids := [] }) st (fun r => .refl r) (fun _ => rfl)).wf w
          have hro : ∀ x, (∃ s, (upE e (fun r => { r with kids := [] }) st).shp x = some s ∧ s.k ≠ .root) ↔ (∃ s, st.shp x = some s ∧ s.k ≠ .root) := by
            intro x; rw [upE_shp']; split
            · rename_i h; subst h; rw [hr, shp_some hr]; simp [Ef.shp]
            · rfl
          have he1 : (upE e (fun r => { r with kids := [] }) st).effs e = some { r with kids := [] } := by rw [upE_eff, ite_eq_left rfl, hr]; rfl
          generalize upE e (fun r => { r with kids := [] }) st = a1 at i1 l1 w1 hro he1 hx ⊢
          have i1 : Inv g.x (fun x => E x ∨ (x ∈ r.kids ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root)) (fun x => A x ∨ (x ∈ r.kids ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root)) H a1 := by
            simp only [hro]; exact i1
          have gk := go_good g n (.kill r.kids) a1 w1 trivial
          have hx2 : Ok (go g n (.kill r.kids) a1) := (finish_good g e gk.wf).ok hx
          have l2 := ih2 r.kids a1 E A H w1 i1 hx2
          generalize go g n (.kill r.kids) a1 = a2 at l2 gk hx ⊢
          have l3 : Lf Non a2 (tear g e a2) := .shp (tear_later g e a2).1 (tear_shp e a2)
          generalize tear g e a2 = a3 at l3 hx ⊢
          obtain ⟨l4, h4⟩ := markDead_lf e a3
          have l12 := l1.trans hcl l2 (W := (· ∈ r.kids)) (fun _ h => h.elim) (fun _ => id)
          have l13 := l12.trans hcl l3 (W := (· ∈ r.kids)) (fun _ => id) (fun _ h => h.elim)
          have l14 := l13.trans hcl l4 (W := fun x => x ∈ r.kids ∨ x = e) (fun _ => .inl) (fun _ => .inr)
          -- `e` is destroyed by the end
          have hdes : ∀ l, (markDead e a3).ev = st.ev ++ l → Ev.destroy e ∈ l := by
            intro l hl
            obtain ⟨s3, m1, m2, _⟩ := l13.ki e _ (shp_some hr)
            obtain ⟨r3, m3, rfl⟩ := shp_inv m1
            obtain ⟨l0, hl0⟩ := l13.ev
            obtain ⟨m, hm⟩ := l4.ev
            have : l = l0 ++ m := List.append_cancel_left (hl.symm.trans (by rw [hm, hl0, List.append_assoc]))
            rw [this]
            cases hd3 : r3.dead with
            | true => exact List.mem_append_left _ (l13.de e _ _ l0 (shp_some hr) m1 hl0 (show r.dead = false by simpa using hd) hd3)
            | false => exact List.mem_append_right _ (h4 ⟨r3, m3, hd3⟩ m hm)
          refine l14.absorb (fun x s l hs hnr he hx => ?_)
          rcases hx with hx | hx
          · obtain ⟨s', m1, m2⟩ := i.tree.kid (shp_some hr) hx
            rw [hs] at m1; cases m1
            exact .inr (.inl ⟨e, m2 hnr, .inr (hdes l he)⟩)
          · exact .inr (.inr hx)
    · intro cs st E A H w i hx
      have hcl := i.tree.cl
      cases cs with
      | nil => unfold go; exact .refl st
      | cons c cs =>
        unfold go at hx ⊢
        by_cases hk : (st.effs c).any (·.k = .root) = true
        · rw [ite_eq_left hk] at hx ⊢
          have hroot : ∀ r, st.effs c = some r → r.k = .root := fun r hr => by rw [hr] at hk; simpa using hk
          obtain ⟨i1, sp⟩ := detach_inv hroot i
          have w1 := (detach_step c st).wf w
          have l1 : Lf Non st (detach c st) := .upE _ _ _ (fun r hr => ⟨rfl, fun h => absurd (hroot r hr) h, rfl, rfl⟩)
          generalize detach c st = a1 at i1 sp w1 l1 hx ⊢
          have hcr : ∃ s, st.shp c = some s ∧ s.k = .root := by
            cases hr : st.effs c with
            | none => rw [hr] at hk; cases hk
            | some r => exact ⟨_, shp_some hr, hroot r hr⟩
          have mv : ∀ (P : Nat → Prop) x, P x ∨ (x ∈ c :: cs ∧ ∃ s, st.shp x = some s ∧ s.k ≠ .root) → P x ∨ (x ∈ cs ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root) := by
            intro P x h
            refine h.imp id (fun ⟨h1, s, h2, h3⟩ => ?_)
            rcases List.mem_cons.mp h1 with h1 | h1
            · subst h1; obtain ⟨s', m1, m2⟩ := hcr; rw [m1] at h2; cases h2; exact absurd m2 h3
            · obtain ⟨s', m1, m2, _⟩ := (sp.ctx (T := Non)).ki x s h2
              exact ⟨h1, s', m1, by rw [m2]; exact h3⟩
          have l2 := ih2 cs a1 E A H w1 (i1.weak (fun x _ _ _ _ => mv E x) (fun x _ => mv A x) (fun _ _ _ => id)) hx
          exact l1.trans hcl l2 (fun _ h => h.elim) (fun _ => List.mem_cons_of_mem _)
        · rw [ite_eq_right hk] at hx ⊢
          have gd := go_good g n (.destroyE c) st w trivial
          have hx1 : Ok (go g n (.destroyE c) st) := (go_good g n (.kill cs) _ gd.wf trivial).ok hx
          have l1 := ih1 c st _ _ H w i hx1
          obtain ⟨i1, c1, d1⟩ := (kill_inv g n).1 c st _ _ H Non w i hx1
          generalize go g n (.destroyE c) st = a1 at i1 c1 d1 l1 gd hx ⊢
          have mv : ∀ (P : Nat → Prop) x s, a1.shp x = some s → s.dead = false → P x ∨ (x ∈ c :: cs ∧ ∃ s, st.shp x = some s ∧ s.k ≠ .root) →
              P x ∨ (x ∈ cs ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root) := by
            intro P x s hs hd h
            refine h.imp id (fun ⟨h1, s0, h2, h3⟩ => ?_)
            obtain ⟨s', m1, m2, _⟩ := c1.ki x s0 h2
            rcases List.mem_cons.mp h1 with h1 | h1
            · subst h1; obtain ⟨r, k1, rfl⟩ := shp_inv hs
              have := d1 r k1; have hd : r.dead = false := hd; rw [this] at hd; cases hd
            · exact ⟨h1, s', m1, by rw [m2]; exact h3⟩
          have l2 := ih2 cs a1 E A H gd.wf (i1.weak (fun x s h1 h2 _ => mv E x s h1 h2) (fun x o => by obtain ⟨s, m1, m2⟩ := o.live; exact mv A x s m1 m2) (fun _ _ _ => id)) hx
          exact l1.trans hcl l2 (fun x h => by rw [h]; exact List.mem_cons_self ..) (fun _ => List.mem_cons_of_mem _)

/-! ### Every task -/

theorem Lf.none {P Q : Nat → Prop} {a b : TS V X R} (h : Lf P a b) (hP : ∀ x, P x → Q x) : Lf Q a b :=
  h.absorb (fun x _ _ _ _ _ hp => .inr (.inr (hP x hp)))

variable (hg : g.x.Acyclic)
include hg

/-- Every task, unless an exception propagates. -/
theorem go_lf : ∀ (n : Nat) (t : T V X) (st : TS V X R), WF st → Pre t st → PreI g t st → (go g n t st).exc = false → Lf Non st (go g n t st) := by
  intro n
  induction n with
  | zero => intro t st _ _ _ h; rw [fuel_exc] at h; cases h
  | succ n ih =>
    intro t st w hp hi hx
    have wfgo : ∀ (t : T V X) (a : TS V X R), WF a → Pre t a → WF (go g n t a) := fun t a w hp => (go_good g n t a w hp).wf
    -- a step that keeps the shape
    have sh : ∀ {a b : TS V X R}, Step a b → b.shp = a.shp → Lf Non a b := fun h k => .shp h.later.1 k
    have q : ∀ {a b : TS V X R}, b.ev = a.ev → b.shp = a.shp → Lf Non a b := fun h k => .shp ⟨[], by rw [h]; simp⟩ k
    have tr : ∀ {a b c : TS V X R}, Cl a → Lf Non a b → Lf Non b c → Lf Non a c := fun hc h k => h.trans hc k (fun _ => id) (fun _ => id)
    cases t with
    | destroyE e => exact hi.elim
    | kill cs => exact hi.elim
    | runE e =>
      obtain ⟨i, hf⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx ⊢
      split at hx
      · exact .refl st
      · rename_i r hr
        split at hx
        · rename_i hd; rw [ite_eq_left hd]; exact .refl st
        · rename_i hd
          rw [ite_eq_right hd]
          dsimp only at hx ⊢
          have hks : ∀ x, x ∈ (if r.k = .block then r.kids.filter (fun c => !(st.effs c).any (·.k = .branch)) else r.kids) → x ∈ r.kids := by
            intro x h; split at h
            · exact (List.mem_filter.mp h).1
            · exact h
          generalize (if r.k = .block then _ else _ : List Nat) = ks at hx hks ⊢
          have i1 := cut_inv (e := e) ks (fun l => l.filter (fun c => !ks.contains c)) (fun _ _ h => (List.mem_filter.mp h).1) (fun q hq x hx hn => by
            refine Classical.byContradiction (fun h => hn (List.mem_filter.mpr ⟨hx, ?_⟩)); simpa using h) i
          have l1 : Lf Non st { upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st with act := some e } := by
            have := Lf.upE (P := Non) e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st (fun _ _ => ⟨rfl, fun _ => rfl, rfl, rfl⟩)
            exact ⟨this.ev, this.ki, this.de, this.dd, this.pa, this.ih⟩
          have w1 := (upE_step' e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st (fun r => .refl r) (fun _ => rfl)).wf w
          have sp := (upE_kids_sp e (fun l => l.filter (fun c => !ks.contains c)) st).ctx (T := Non)
          have hro : ∀ x, (∃ s, (upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st).shp x = some s ∧ s.k ≠ .root) ↔ (∃ s, st.shp x = some s ∧ s.k ≠ .root) := by
            intro x; rw [upE_shp']; split
            · rename_i h; subst h; rw [hr, shp_some hr]; simp [Ef.shp]
            · rfl
          generalize upE e (fun r => { r with kids := r.kids.filter (fun c => !ks.contains c) }) st = a1 at i1 l1 sp w1 hro hx ⊢
          have i1 : Inv g.x (fun x => Non x ∨ (x ∈ ks ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root)) (fun x => Non x ∨ (x ∈ ks ∧ ∃ s, a1.shp x = some s ∧ s.k ≠ .root)) (· = e) a1 := by
            simp only [hro]; exact i1
          obtain ⟨i2, _⟩ := act_inv (o := some e) (fun a h => by cases h; exact Nat.lt_of_lt_of_le (i.vl.lt e r hr) sp.next) i1
          have w2 : WF { a1 with act := some e } := wf_q w1 rfl rfl rfl
          have hsh2 : ({ a1 with act := some e } : TS V X R).shp = a1.shp := rfl
          rw [← hsh2] at i2
          generalize ({ a1 with act := some e } : TS V X R) = a2 at i2 l1 w2 hx ⊢
          have g3 := go_good g n (.kill ks) a2 w2 trivial
          have hx3 : (go g n (.kill ks) a2).exc = false ∧ ((tear g e (go g n (.kill ks) a2)).exc = false) := by
            have hex : (tear g e (go g n (.kill ks) a2)).exc = false := by
              cases h : (tear g e (go g n (.kill ks) a2)).exc with
              | false => rfl
              | true => rw [h] at hx; simp at hx
            exact ⟨live_of ((tear_ok g e _).1 (e + 1) (by omega)).exc hex, hex⟩
          have l3 := (kill_lf g n).2 ks a2 Non Non (· = e) w2 i2 (.inl hx3.1)
          obtain ⟨i3, c3⟩ := (kill_inv g n).2 ks a2 Non Non (· = e) Non w2 i2 (.inl hx3.1)
          generalize go g n (.kill ks) a2 = a3 at i3 c3 l3 g3 hx hx3 ⊢
          have l4 : Lf Non a3 (tear g e a3) := .shp (tear_later g e a3).1 (tear_shp e a3)
          obtain ⟨u4, _⟩ := tear_up (T := Non) g e i3.vl
          have i4 := u4.inv i3
          have w4 := (tear_ok g e a3).2.2.1 g3.wf
          generalize tear g e a3 = a4 at i4 w4 l4 hx hx3 ⊢
          have l14 := (l1.trans hcl l3 (W := (· ∈ ks)) (fun _ h => h.elim) (fun _ => id)).trans hcl l4 (W := (· ∈ ks)) (fun _ => id) (fun _ h => h.elim)
          -- the destroyed children have the parent `e`
          have fin : ∀ b : TS V X R, Lf (· ∈ ks) st b → (∀ l, b.ev = st.ev ++ l → Ev.start e ∈ l ∨ Ev.destroy e ∈ l) → Lf Non st b := by
            intro b l h
            refine l.absorb (fun x s m hs hnr he hx => ?_)
            obtain ⟨s', m1, m2⟩ := i.tree.kid (shp_some hr) (hks x hx)
            rw [hs] at m1; cases m1
            exact .inr (.inl ⟨e, m2 hnr, h m he⟩)
          split
          · rename_i hc
            have hl : a4.live e = false := by rw [hx3.2] at hc; simpa using hc
            refine fin _ (l14.trans hcl (Lf.shp (P := Non) (b := { a4 with act := st.act }) ⟨[], by simp⟩ rfl) (fun _ => id) (fun _ h => h.elim)) (fun l he => .inr ?_)
            obtain ⟨s4, m1, _, _⟩ := l14.ki e _ (shp_some hr)
            obtain ⟨r4, m2, rfl⟩ := shp_inv m1
            refine l14.de e _ _ l (shp_some hr) m1 he (show r.dead = false by simpa using hd) (Classical.byContradiction (fun h => ?_))
            have h : r4.dead = false := by cases h4 : r4.dead with
              | false => rfl
              | true => exact absurd h4 h
            rw [liveB_iff.mpr ⟨r4, m2, h⟩] at hl; cases hl
          · rename_i hc
            rw [ite_eq_right hc] at hx
            have hl : a4.live e = true := by rw [hx3.2] at hc; simpa using hc
            obtain ⟨r4, hr4, _⟩ := liveB_iff.mp hl
            have hbq : r4.k.br = false := by
              obtain ⟨s', k1, k2, _⟩ := l14.ki e _ (shp_some hr)
              rw [shp_some hr4] at k1; cases k1
              rw [show r4.k = r.k from k2]; exact (hp r hr).2
            have c4 := c3.trans u4.up.ctx
            obtain ⟨i5, c5, hs5⟩ := startRun_inv (T := Non) (H := Non) (a0 := st.act) hr4 (fun a h => by
                have := i.tree.act a h
                have h1 := (i4.tree.lt a).mp (by
                  obtain ⟨s, hs⟩ := (i.tree.lt a).mpr this
                  obtain ⟨s', h1, _⟩ := l14.ki a s hs; exact ⟨s', h1⟩)
                exact h1) (fun h => by rw [hbq] at h; cases h) (i4.weak (H' := fun x => Non x ∨ x = e) (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ => .inr))
            obtain ⟨u1, u2, u3, u4', u5⟩ := startRun_ok e st.act a4
            have hev5 := (u5 r4 hr4).2
            have l5 : Lf Non a4 (startRun e st.act a4) := .shp u2.1 (startRun_shp e st.act a4)
            have w5 := u3 w4
            generalize startRun e st.act a4 = a5 at i5 hs5 w5 l5 hev5 hx ⊢
            have l6 := ih (.exec _) a5 w5 trivial ⟨i5, _, _, hs5⟩ hx
            refine fin _ ((l14.trans hcl l5 (W := (· ∈ ks)) (fun _ => id) (fun _ h => h.elim)).trans hcl l6 (fun _ => id) (fun _ h => h.elim)) (fun l he => .inl ?_)
            obtain ⟨l0, h0⟩ := l14.ev
            obtain ⟨m, hm⟩ := l6.ev
            have : l = (l0 ++ [.start e]) ++ m := List.append_cancel_left (he.symm.trans (by rw [hm, hev5, h0]; simp))
            rw [this]; simp
    | exec p =>
      obtain ⟨i, e0, l0, hs⟩ := hi
      have hcl := i.tree.cl
      have next : ∀ (p' : P V X) (a' : TS V X R), WF a' → Inv g.x Non Non Non a' → stkE a' = stkE st → Lf Non st a' → (go g n (.exec p') a').exc = false →
          Lf Non st (go g n (.exec p') a') := fun p' a' w' i' hs' l h => tr hcl l (ih (.exec p') a' w' trivial ⟨i', e0, l0, hs'.trans hs⟩ h)
      have up : ∀ a' : TS V X R, Step st a' → UpV g.x Non st a' → ∀ p', (go g n (.exec p') a').exc = false → Lf Non st (go g n (.exec p') a') := fun a' s u p' h =>
        next p' a' (s.wf w) (u.inv i) s.stk (sh s u.up.sh.shp) h
      have sub : ∀ (b : TS V X R) (q : P V X), WF b → (b.exc = false → Inv g.x Non Non Non b ∧ stkE b = stkE st ∧ Lf Non st b) →
          (if b.exc = true then abrupt b else go g n (.exec q) b).exc = false → Lf Non st (if b.exc = true then abrupt b else go g n (.exec q) b) := by
        intro b q wb hb h
        by_cases he : b.exc = true
        · rw [ite_eq_left he] at h; rw [abrupt_exc] at h; cases h
        · rw [ite_eq_right he] at h ⊢
          obtain ⟨h1, h2, h3⟩ := hb (by simpa using he)
          exact next q b wb h1 h2 h3 h
      unfold go at hx ⊢
      cases p with
      | ret td => exact .shp (commit_ends g td st).later.1 (commit_shp td st)
      | throw => dsimp only at hx; rw [abrupt_exc] at hx; cases hx
      | read s k => exact up _ (rd_step g _ s st) (rd_up g hg _ s i.vl id) _ hx
      | readU s k => exact up _ (rd_step g _ s st) (rd_up g hg _ s i.vl (fun h => by cases h)) _ hx
      | write i' v nx => exact up _ (wr_step g i' v st) (wr_up g i' v i.vl).1 _ hx
      | assign j v nx => exact up _ (asg_step g j v st) (asg_up g hg j v i.vl).1 _ hx
      | spawn t k =>
        have gg := go_good g n (.spawn st.act t) st w trivial
        exact sub _ _ gg.wf (fun h => ⟨(go_inv g hg n (.spawn st.act t) st w trivial ⟨i, i.tree.act⟩ h).1, gg.stk (.inl h), ih (.spawn st.act t) st w trivial ⟨i, i.tree.act⟩ h⟩) hx
      | spawnAt p t k =>
        dsimp only at hx ⊢
        split at hx
        · rename_i hl
          rw [ite_eq_left hl]
          have gg := go_good g n (.spawn (some p) t) st w trivial
          have hpre : PreI g (.spawn (some p) t) st := ⟨i, fun q hq => by cases hq; obtain ⟨r, hr, _⟩ := liveB_iff.mp hl; exact i.vl.lt _ r hr⟩
          exact sub _ _ gg.wf (fun h => ⟨(go_inv g hg n (.spawn (some p) t) st w trivial hpre h).1, gg.stk (.inl h), ih (.spawn (some p) t) st w trivial hpre h⟩) hx
        · rw [abrupt_exc] at hx; cases hx
      | flush nx =>
        have gg := go_good g n .fsync st w trivial
        exact sub _ _ gg.wf (fun h => ⟨(go_inv g hg n .fsync st w trivial i h).1, gg.stk (.inl h), ih .fsync st w trivial i h⟩) hx
      | destroy e nx =>
        have s := emit_step (V := V) (.ask e) (fun _ => rfl) st
        have gg := go_good g n (.destroyE e) (emit (.ask e) st) (s.wf w) trivial
        refine sub _ _ gg.wf (fun h => ?_) hx
        have u : UpV g.x Non st (emit (.ask e) st) := .of' i.vl (emit_up (.ask e) st Non) rfl ⟨rfl, rfl⟩
        obtain ⟨k1, _, _⟩ := (kill_inv g n).1 e _ Non Non Non Non (s.wf w) (u.inv i) (.inl h)
        refine ⟨k1, (gg.stk (.inl h)).trans s.stk, ?_⟩
        have l1 := (Lf.shp (P := Non) (b := emit (.ask e) st) ⟨[.ask e], rfl⟩ rfl).trans hcl ((kill_lf g n).1 e _ Non Non Non (s.wf w) (u.inv i) (.inl h)) (W := (· = e)) (fun _ h => h.elim) (fun _ => id)
        refine l1.absorb (fun x _ l _ _ he hx => .inl ?_)
        obtain ⟨m, hm⟩ := ((kill_lf g n).1 e _ Non Non Non (s.wf w) (u.inv i) (.inl h)).ev
        have : l = .ask e :: m := List.append_cancel_left (he.symm.trans (by rw [hm]; simp [emit]))
        rw [this, show x = e from hx]; simp
      | pause e nx => exact next _ _ ((pauseE_step e st).wf w) (pause_inv (T := Non) e i).1 (pauseE_step e st).stk (pause_lf e st) hx
      | resume e nx => exact next _ _ ((resumeE_step e st).wf w) (resume_inv (T := Non) e i).1 (resumeE_step e st).stk (resume_lf e st) hx
      | kids k => exact next _ _ w i rfl (.refl st) hx
      | out v nx => exact up _ (emit_step (.log v) (fun _ => rfl) st) (.of' i.vl (emit_up (.log v) st Non) rfl ⟨rfl, rfl⟩) _ hx
    | spawn par t =>
      obtain ⟨i, hpar⟩ := hi
      have hcl := i.tree.cl
      -- a new effect that runs now
      have run : ∀ a s : TS V X R, WF a → Lf Non st a → Cl a → a.next = st.next → s.shp = (create g par t a).shp → s.ev = (create g par t a).ev → WF s → 
          Inv g.x Non Non (· = st.next) s → (∀ a, st.act = some a → a < s.next) → (∀ y, ¬ Kid s.shp st.next y) →
          (go g n (.exec (g.prog t 0)) (startRun st.next st.act s)).exc = false → Lf Non st (go g n (.exec (g.prog t 0)) (startRun st.next st.act s)) := by
        intro a s wa la ca hn h1 h2 ws is hact hkid h
        have l1 : Lf Non st s := by
          have := tr hcl la (create_lf (g := g) par t wa)
          exact ⟨by rw [h2]; exact this.ev, by rw [h1]; exact this.ki, by rw [h1, h2]; exact this.de, by rw [h1, h2]; exact this.dd, by rw [h1, h2]; exact this.pa, fun j => by have := this.ih j; unfold Ih at this ⊢; rw [h1, h2]; exact this⟩
        obtain ⟨r, hr⟩ : ∃ r, s.effs st.next = some r := by
          obtain ⟨_, _, _, _, _, r, c6, _⟩ := create_ok g par t wa
          obtain ⟨r', h3, _⟩ := shp_inv (h1 ▸ shp_some c6)
          exact ⟨r', hn ▸ h3⟩
        obtain ⟨i2, _, hs2⟩ := startRun_inv (T := Non) (H := Non) (a0 := st.act) hr hact (fun _ => hkid) (is.weak (H' := fun x => Non x ∨ x = st.next) (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ => .inr))
        obtain ⟨u1, u2, u3, _⟩ := startRun_ok st.next st.act s
        have l2 : Lf Non s (startRun st.next st.act s) := .shp u2.1 (startRun_shp st.next st.act s)
        exact tr hcl (tr hcl l1 l2) (ih _ _ (u3 ws) trivial ⟨i2, _, _, hs2⟩ h)
      have gd : ∀ a : TS V X R, WF a → a.exc = true → (go g n (.destroyE st.next) a).exc = true := fun a w h => (go_good g n (.destroyE st.next) a w trivial).exc h
      unfold go at hx ⊢; dsimp only at hx ⊢
      split at hx
      · cases hx
      · rename_i hg0
        rw [ite_eq_right hg0]
        have hr0 : par = none → g.kind t = .root := by
          intro h; subst h; simpa using hg0
        split at hx
        · refine tr hcl (tr hcl (create_lf (g := g) par t w) ?_) (attach_lf _ _ _)
          split
          · exact q rfl rfl
          · obtain ⟨_, _, _, _, _, r, c6, _, _, c9, _⟩ := create_ok g par t w
            exact sh (scheduleE_step _ _ _ (fun _ hq => by obtain ⟨⟨q, h1, _, h2, _⟩, _⟩ := hq; rw [c6] at h1; cases h1; exact h2 ((status_nc (by rw [c9]; nofun)).trans c9))) (scheduleE_shp ..)
        · rename_i hk
          have w0 := (ensure_step st).wf w
          have w1 := (create_ok g par t w0).2.2.1
          by_cases he : (go g n (.exec (g.prog t 0)) (startRun st.next st.act (create g par t (ensure st)))).exc = true
          · rw [ite_eq_left he] at hx
            rw [gd _ (go_good g n (.exec (g.prog t 0)) _ ((startRun_ok st.next st.act _).2.2.1 w1) trivial).wf he] at hx; cases hx
          · rw [ite_eq_right he]
            have u0 := ensure_up st Non
            have hen : (ensure st).next = st.next := u0.sh.next
            have i0 : Inv g.x Non Non Non (ensure st) := (UpV.of' i.vl u0 (d_eq st).1 (by unfold ensure; split <;> exact .refl _)).inv i
            obtain ⟨i1, c1, ⟨s, s1, s2, _⟩, _, hkid⟩ := create_inv (T := Non) (t := t) (par := par) (st := ensure st) (by rw [hen]; exact hpar) hr0 i0
            rw [hen] at i1 s1 hkid
            have i1 : Inv g.x Non Non (· = st.next) (create g par t (ensure st)) := i1.weak (fun x s' h1 _ h3 h4 => by
              have h4 : x = st.next := h4
              subst h4; rw [s1] at h1; cases h1; exact absurd (s2.trans hk) h3) (fun _ _ => id) (fun _ _ _ => id)
            exact tr hcl (run (ensure st) _ w0 (sh (ensure_step st) (ensure_shp st)) i0.tree.cl hen rfl rfl w1 i1
              (fun x hx => Nat.lt_of_lt_of_le (i.tree.act x hx) (hen ▸ c1.next)) hkid (by simpa using he)) (attach_lf _ _ _)
        · rename_i hk1 hk2
          have w1 := (create_ok g par t w).2.2.1
          have w2 : WF { create g par t st with fresh := (st.next, st.nfl) :: st.fresh } := wf_q w1 rfl rfl rfl
          by_cases he : (go g n (.exec (g.prog t 0)) (startRun st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh })).exc = true
          · rw [ite_eq_left he] at hx
            have := gd _ (wf_q (go_good g n (.exec (g.prog t 0)) _ ((startRun_ok st.next st.act _).2.2.1 w2) trivial).wf rfl rfl rfl :
              WF { go g n (.exec (g.prog t 0)) (startRun st.next st.act { create g par t st with fresh := (st.next, st.nfl) :: st.fresh }) with fresh := st.fresh }) he
            rw [this] at hx; cases hx
          · rw [ite_eq_right he]
            obtain ⟨i1, c1, ⟨s, s1, s2, _⟩, _, hkid⟩ := create_inv (T := Non) (t := t) hpar hr0 i
            have hnk : ∀ p s, (create g par t st).shp p = some s → st.next ∉ s.kids := by
              intro p s' h1 h2
              unfold TS.shp create at h1; simp only [oset] at h1
              split at h1
              · cases h1; cases h2
              · obtain ⟨s2, m1, _⟩ := i.tree.kid (p := p) (q := s') h1 h2
                exact Nat.lt_irrefl _ ((i.tree.lt _).mp ⟨s2, m1⟩)
            have i2 := fresh_inv s1 (by rw [s2]; exact hk2) (by rw [s2]; exact hk1) hnk i1
            exact tr hcl (run st { create g par t st with fresh := (st.next, st.nfl) :: st.fresh } w (.refl st) hcl rfl rfl rfl w2 i2
              (fun x hx => Nat.lt_of_lt_of_le (i.tree.act x hx) c1.next) hkid (by simpa using he)) (attachS_lf _ _ _ _)
    | fsync =>
      have i : Inv g.x Non Non Non st := hi
      have hcl := i.tree.cl
      unfold go at hx ⊢
      split at hx
      · rename_i hc; rw [ite_eq_left hc]; exact .refl st
      · rename_i hc; rw [ite_eq_right hc]
        dsimp only at hx ⊢
        obtain ⟨i1, c1, h1⟩ := nfl_inv i
        by_cases he : (go g n .flush { st with nfl := st.nfl + 1 }).exc = true
        · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
        · rw [ite_eq_right he]
          exact tr hcl (tr hcl (q (b := { st with nfl := st.nfl + 1 }) rfl rfl) (ih .flush _ (wf_q w rfl rfl rfl) trivial ⟨i1, h1⟩ (by simpa using he))) (q rfl rfl)
    | flush =>
      obtain ⟨i, hF⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx ⊢
      split at hx
      · exact .refl st
      · rename_i b hc
        dsimp only at hx ⊢
        obtain ⟨i1, c1, f1, _⟩ := openB_inv (T := Non) hc i
        have w1 := (openB_step b st).wf w
        have l1 := sh (openB_step b st) (openB_shp b st)
        generalize openB b st = a1 at i1 c1 f1 w1 l1 hx ⊢
        have w2 := wfgo .loop a1 w1 trivial
        by_cases he : (go g n .loop a1).exc = true
        · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
        · rw [ite_eq_right he] at hx ⊢
          have he : (go g n .loop a1).exc = false := by simpa using he
          have hpre : PreI g (.loop : T V X) a1 := ⟨i1, c1.hf hF, _, _, f1, rfl, rfl, rfl⟩
          have l2 := ih .loop a1 w1 trivial hpre he
          obtain ⟨i2, c2, k2⟩ := go_inv g hg n .loop a1 w1 trivial hpre he
          obtain ⟨f2, k3, _, k4, k5⟩ := k2 _ _ f1
          generalize go g n .loop a1 = a2 at i2 c2 k3 k5 w2 l2 hx ⊢
          obtain ⟨i3, c3, m1, f3, m2, m3, m4, m5, m6⟩ := commitB_inv (T := Non) k3 k5 i2
          have w3 := (commitB_step a2).wf w2
          have l3 := sh (commitB_step a2) (commitB_shp a2)
          generalize commitB a2 = a3 at i3 c3 m1 m2 w3 l3 hx ⊢
          have w4 := wfgo .users a3 w3 trivial
          have c13 := (c1.trans c2).trans c3
          by_cases he : (go g n .users a3).exc = true
          · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
          · rw [ite_eq_right he] at hx ⊢
            have he : (go g n .users a3).exc = false := by simpa using he
            have hpre : PreI g (.users : T V X) a3 := ⟨i3, c13.hf hF, m1, f3, _, m2, ⟨m3.trans k4.1, m4.trans k4.2.1, m5.trans k4.2.2⟩, m6⟩
            have l4 := ih .users a3 w3 trivial hpre he
            obtain ⟨i4, c4, n1, n2⟩ := go_inv g hg n .users a3 w3 trivial hpre he
            obtain ⟨f4, n3, n4, n5, n6⟩ := n2 _ _ m2
            generalize go g n .users a3 = a4 at i4 c4 n1 n3 w4 l4 hx ⊢
            obtain ⟨i5, c5⟩ := tail_inv (T := Non) n3 n6 n5 n4.2.1 n4.2.2 n4.1 i4
            have w5 := (tail_step a4).wf w4
            have hto : a4.frames.tail = st.frames := by rw [n3]; rfl
            rw [hto] at hx w5 ⊢
            exact tr hcl (tr hcl (tr hcl (tr hcl (tr hcl l1 l2) l3) l4) (q (b := { a4 with frames := st.frames }) rfl rfl)) (ih .flush _ w5 trivial ⟨i5, (((c13.trans c4).trans c5)).hf hF⟩ hx)
    | loop =>
      obtain ⟨i, hF, f, fs, hf, hE⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx ⊢
      split at hx
      · exact .refl st
      rename_i f' fs' hf'
      rw [hf] at hf'; cases hf'
      split at hx
      · rename_i hc
        rw [ite_eq_left hc]
        split at hx
        · cases hx
        · rename_i hl
          rw [ite_eq_right hl]
          have u : UpV g.x Non st { st with count := st.count + 1 } := .of' i.vl (by apply up_q <;> rfl) rfl ⟨rfl, rfl⟩
          obtain ⟨i1, r1, s1, f1⟩ := resolveL_inv (g := g) st.sched { st with count := st.count + 1 } rfl (u.up.ctx.cn.hf hF) (by show st.frames ≠ []; rw [hf]; simp) (u.inv i)
          have w1 := (resolveL_step st.sched { st with count := st.count + 1 }).wf (u.up.sh.next ▸ wf_q w rfl rfl rfl)
          have c1 := u.up.ctx.cn.trans (r1.cn (T := Non))
          obtain ⟨f', k1, k2, _⟩ := r1.fr f fs hf
          have l1 := tr hcl (q (a := st) (b := { st with count := st.count + 1 }) rfl rfl) (sh (resolveL_step st.sched { st with count := st.count + 1 }) (resolveL_shp _ _))
          generalize resolveL st.sched { st with count := st.count + 1 } = a1 at i1 c1 k1 w1 l1 hx ⊢
          have w2 := wfgo .trav a1 w1 trivial
          by_cases he : (go g n .trav a1).exc = true
          · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
          · rw [ite_eq_right he] at hx ⊢
            have he : (go g n .trav a1).exc = false := by simpa using he
            have l2 := ih .trav a1 w1 trivial ⟨i1, c1.hf hF⟩ he
            obtain ⟨i2, c2, h2⟩ := go_inv g hg n .trav a1 w1 trivial ⟨i1, c1.hf hF⟩ he
            obtain ⟨f2, m1, m2, m3⟩ := h2 _ _ k1
            generalize go g n .trav a1 = a2 at i2 c2 m1 w2 l2 hx ⊢
            obtain ⟨i3, c3, f3, n1, n2, n3, n4, n5⟩ := recollect_inv (T := Non) m1 i2
            have w3 := (recollect_step a2).wf w2
            have l3 := sh (recollect_step a2) (recollect_shp a2)
            generalize recollect a2 = a3 at i3 c3 n1 w3 l3 hx ⊢
            exact tr hcl (tr hcl (tr hcl l1 l2) l3) (ih .loop a3 w3 trivial ⟨i3, ((c1.trans c2).trans c3).hf hF, f3, fs, n1, n3.trans m3.1, n4.trans m3.2.1, n5.trans m3.2.2⟩ hx)
      · rename_i hc
        rw [ite_eq_right hc]; exact .refl st
    | evals l =>
      have i : Inv g.x Non Non Non st := hi
      have hcl := i.tree.cl
      cases l with
      | nil => unfold go; exact .refl st
      | cons q l =>
        unfold go at hx ⊢
        split at hx
        · rename_i hl; rw [ite_eq_left hl]; exact ih (.evals l) st w trivial i hx
        · rename_i hl
          rw [ite_eq_right hl]
          dsimp only at hx ⊢
          have wv := wfgo (.spawn q.1 q.2) st w trivial
          by_cases he : (go g n (.spawn q.1 q.2) st).exc = true
          · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
          · rw [ite_eq_right he] at hx ⊢
            have hs := evals_pre g i hl
            have he : (go g n (.spawn q.1 q.2) st).exc = false := by simpa using he
            exact tr hcl (ih (.spawn q.1 q.2) st w trivial hs he) (ih (.evals l) _ wv trivial (go_inv g hg n (.spawn q.1 q.2) st w trivial hs he).1 hx)
    | trav =>
      obtain ⟨i, hF⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx ⊢
      dsimp only at hx ⊢
      have wv := wfgo (.evals (g.evals st)) st w trivial
      by_cases he : (go g n (.evals (g.evals st)) st).exc = true
      · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
      · rw [ite_eq_right he] at hx ⊢
        have he : (go g n (.evals (g.evals st)) st).exc = false := by simpa using he
        obtain ⟨i1, c1⟩ := go_inv g hg n (.evals (g.evals st)) st w trivial i he
        exact tr hcl (ih (.evals (g.evals st)) st w trivial i he) (ih .trav1 _ wv trivial ⟨i1, c1.cn.hf hF⟩ hx)
    | users =>
      obtain ⟨i, hF, hco, f, fs, hf, hE, hU⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx ⊢
      dsimp only at hx ⊢
      have wv := wfgo (.evals (g.evals st)) st w trivial
      by_cases he : (go g n (.evals (g.evals st)) st).exc = true
      · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
      · rw [ite_eq_right he] at hx ⊢
        have he : (go g n (.evals (g.evals st)) st).exc = false := by simpa using he
        obtain ⟨i1, c1⟩ := go_inv g hg n (.evals (g.evals st)) st w trivial i he
        obtain ⟨f1, m1, _, m3, m4, m5, m6⟩ := c1.fx.head hf
        exact tr hcl (ih (.evals (g.evals st)) st w trivial i he) (ih .users1 _ wv trivial
          ⟨i1, c1.cn.hf hF, c1.coll hco, f1, fs, m1, ⟨m3.trans hE.1, m4.trans hE.2.1, m5.trans hE.2.2⟩, (m6 hco).trans hU⟩ hx)
    | trav1 =>
      obtain ⟨i, hF⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx ⊢
      split at hx
      · exact .refl st
      · rename_i f fs hf
        -- the rest of the traversal after one step
        have rest : ∀ a : TS V X R, WF a → Inv g.x Non Non Non a → Cn Non st a → Lf Non st a → (go g n .trav a).exc = false → Lf Non st (go g n .trav a) :=
          fun a wa ia ca la h => tr hcl la (ih .trav a wa trivial ⟨ia, ca.hf hF⟩ h)
        split at hx
        · rename_i p seen rs ht
          split at hx
          · rename_i hnone
            have k := walk_inv (g := g) (T := Non) (H' := Non) (Z := Non) (cl := none) (f' := { f with todo := rs }) hf i (fun _ h => by cases h) rfl rfl
              (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (fun q hq x hk hx => by
                rw [ht] at hq
                rcases List.mem_cons.mp hq with hq | hq
                · subst hq
                  obtain ⟨_, q, h1, h2⟩ := hk
                  obtain ⟨r, h3, h4⟩ := shp_inv h1
                  rw [h3] at hnone
                  have := List.find?_eq_none.mp hnone x (by rw [← h4] at h2; exact h2)
                  exact absurd (by simpa using this) hx
                · exact .inr ⟨q, hq, rfl, hx⟩)
              (fun _ h => h.elim) (fun _ h => h.elim) (fun x h => by cases h)
            exact rest _ ((fr_step hf (by exact fun _ h => h)).wf w) k.1 k.2.1 (sh (fr_step hf (by exact fun _ h => h)) rfl) hx
          · rename_i c hsome
            dsimp only at hx ⊢
            have hc : ∃ q, st.shp p = some q ∧ c ∈ q.kids := by
              have := List.mem_of_find?_eq_some hsome
              cases hr : st.effs p with
              | none => rw [hr] at this; cases this
              | some r => rw [hr] at this; exact ⟨_, shp_some hr, this⟩
            have wv := wfgo (.visit c) st w trivial
            by_cases he : (go g n (.visit c) st).exc = true
            · rw [ite_eq_left he] at hx; rw [hx] at he; cases he
            · rw [ite_eq_right he] at hx ⊢
              have he : (go g n (.visit c) st).exc = false := by simpa using he
              obtain ⟨i2, c2, _⟩ := go_inv g hg n (.visit c) st w trivial ⟨i, hF, f, fs, p, seen, rs, hf, ht, hc⟩ he
              exact rest _ wv i2 c2 (ih (.visit c) st w trivial ⟨i, hF, f, fs, p, seen, rs, hf, ht, hc⟩ he) hx
        · rename_i ht
          have root : ∀ r, r ∈ f.roots ∨ r ∈ f.nested → ∃ q, st.effs r = some q ∧ q.k = .root := by
            intro r hr
            obtain ⟨s, h1, h2⟩ := (i.bat.u8 f (by simp [hf])).2 r hr
            obtain ⟨q, h3, rfl⟩ := shp_inv h1
            exact ⟨q, h3, h2⟩
          -- a root effect is traversed
          have go1 : ∀ (r : Nat) (rs ns : List Nat), (r ∈ f.roots ∨ r ∈ f.nested) → (∀ x, x ∈ rs ∨ x ∈ ns → x ∈ f.roots ∨ x ∈ f.nested) → (∀ x, x ∈ f.roots ∨ x ∈ f.nested → (x ∈ rs ∨ x ∈ ns) ∨ x = r) →
              let b : TS V X R := upE r (fun q => { q with st := .clean, left := none }) { st with frames := { f with roots := rs, nested := ns, todo := [(r, [])] } :: fs }
              Inv g.x Non Non Non b ∧ Cn Non st b ∧ b.frames = { f with roots := rs, nested := ns, todo := [(r, [])] } :: fs := by
            intro r rs ns hr h1 h2
            exact walk_inv (g := g) (T := Non) (H' := Non) (Z := fun x => x = r) (cl := some r) (f' := { f with roots := rs, nested := ns, todo := [(r, [])] }) hf i
              (fun x h => by cases h; obtain ⟨q, k1, k2⟩ := root r hr; exact ⟨q, k1, by rw [k2]; rfl⟩) rfl rfl h1 (fun _ h => h) h2
              (fun q hq => by rw [ht] at hq; cases hq) (fun x h _ => .inl (by rw [h])) (fun x h _ _ y _ => ⟨_, List.mem_cons_self .., h.symm, by simp⟩)
              (fun x h y _ => ⟨_, List.mem_cons_self .., Option.some.inj h, by simp⟩)
          split at hx
          · rename_i r rs hro
            have k := go1 r rs f.nested (.inl (by rw [hro]; simp)) (fun x h => h.imp (fun h => by rw [hro]; exact List.mem_cons_of_mem _ h) id)
              (fun x h => by
                rcases h with h | h
                · rw [hro] at h; rcases List.mem_cons.mp h with h | h
                  · exact .inr h
                  · exact .inl (.inl h)
                · exact .inl (.inr h))
            exact rest _ (((fr_step hf (by exact fun _ h => h)).trans (clean_step _ _)).wf w) k.1 k.2.1 (sh ((fr_step hf (by exact fun _ h => h)).trans (clean_step _ _)) (clean_shp _ _)) hx
          · rename_i r rs hro hne
            have mem : ∀ x, x ∈ f.roots ∨ x ∈ f.nested → (x ∈ f.roots ∨ x ∈ rs) ∨ x = r := fun x h => by
              rcases h with h | h
              · exact .inl (.inl h)
              · rw [hne] at h; rcases List.mem_cons.mp h with h | h
                · exact .inr h
                · exact .inl (.inr h)
            have mem2 : ∀ x, x ∈ f.roots ∨ x ∈ rs → x ∈ f.roots ∨ x ∈ f.nested := fun x h => h.imp id (fun h => by rw [hne]; exact List.mem_cons_of_mem _ h)
            split at hx
            · rename_i hc
              rw [ite_eq_left hc]
              have k := go1 r f.roots rs (.inr (by rw [hne]; simp)) mem2 mem
              exact rest _ (((fr_step hf (by exact fun _ h => h)).trans (clean_step _ _)).wf w) k.1 k.2.1 (sh ((fr_step hf (by exact fun _ h => h)).trans (clean_step _ _)) (clean_shp _ _)) hx
            · rename_i hc
              rw [ite_eq_right hc]
              obtain ⟨q, hq1, hq2⟩ := root r (.inr (by rw [hne]; simp))
              have hno : Open st.shp r → ¬ NC st r := fun o hn => by
                obtain ⟨q', k1, k2, _⟩ := eff_open o
                exact hc (by rw [liveB_iff.mpr ⟨q', k1, k2⟩, nsB_iff.mpr hn.ns]; rfl)
              have k := walk_inv (g := g) (T := Non) (H' := Non) (Z := fun x => x = r) (cl := none) (f' := { f with nested := rs }) hf i (fun _ h => by cases h) rfl rfl
                mem2 (fun _ h => h) mem (fun q hq => by rw [ht] at hq; cases hq) (fun x h o => .inr (.inr (.inl (by subst h; exact hno o))))
                (fun x h o hn => by subst h; exact absurd (hn ((ne_br_root hq1).mpr (by rw [hq2]; rfl))) (hno o)) (fun x h => by cases h)
              exact rest _ ((fr_step hf (by exact fun _ h => h)).wf w) k.1 k.2.1 (sh (fr_step hf (by exact fun _ h => h)) rfl) hx
          · exact .refl st
    | visit c =>
      obtain ⟨i, hF, f, fs, p, seen, rs, hf, ht, q0, hq0, hc0⟩ := hi
      have hcl := i.tree.cl
      have hen : enter c st = { st with frames := { f with todo := (c, []) :: (p, c :: seen) :: rs } :: fs } := by unfold enter upF; rw [hf]; dsimp only; rw [ht]; rfl
      have push' : ∀ (c : Nat) (a : TS V X R), ∃ l, (pass c a).ev = a.ev ++ l := fun c a => (upF_step (fun f => { f with todo := see c f.todo }) a (fun _ => rfl)).later.1
      have push : ∀ a : TS V X R, Step a (enter c a) := fun a => upF_step _ a (fun _ => rfl)
      unfold go at hx ⊢
      split at hx
      · rename_i hr; exact .shp (push' c st) (upF_shp _ st)
      · rename_i r hr
        split at hx
        · rename_i h
          rw [ite_eq_left h]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact .shp (push' c st) (upF_shp _ st)
        · rename_i h1
          rw [ite_eq_right h1]
          split at hx
          · rename_i h
            rw [ite_eq_left h]
            exact .shp (push' c st) (upF_shp _ st)
          · rename_i h2
            rw [ite_eq_right h2]
            split at hx
            · rename_i hb
              rw [ite_eq_left hb]
              exact sh ((push st).trans (clean_step c _)) ((clean_shp _ _).trans (upF_shp _ st))
            · rename_i hb
              rw [ite_eq_right hb]
              have hbr : ¬ Br st.shp c := fun h => hb ((ne_br_root hr).mp h)
              split at hx
              · rename_i hu
                rw [ite_eq_left hu]
                have hl : ∀ (F : Pf → Pf) (a : TS V X R), (upF F a).ev = a.ev := fun F a => by unfold upF; split <;> rfl
                exact q ((hl _ _).trans (hl _ _)) ((upF_shp _ _).trans (upF_shp _ st))
              · rename_i hu
                rw [ite_eq_right hu]
                dsimp only at hx ⊢
                have k := enter_inv (g := g) (T := Non) (H' := fun x => Non x ∨ x = c) (cl := none) (f' := { f with todo := (c, []) :: (p, c :: seen) :: rs }) hf ht
                  (fun x h => by cases h) rfl rfl rfl rfl rfl (fun _ h => h) (.inr (.inl (.inr rfl))) i
                dsimp only at k
                rw [← hen] at k
                have w1 := (push st).wf w
                have l1 := sh (push st) (upF_shp (fun f => { f with todo := (c, []) :: see c f.todo }) st)
                have hr1 : (enter c st).effs c = some r := by rw [hen]; exact hr
                have f1 : (enter c st).frames = { f with todo := (c, []) :: (p, c :: seen) :: rs } :: fs := by rw [hen]
                change Lf Non st (enter c st) at l1
                generalize enter c st = a1 at k w1 hr1 f1 l1 hx ⊢
                obtain ⟨i1, c1, _⟩ := k
                have hb' : r.k.br = false := by simpa using hb
                obtain ⟨c2, _, s2, _, _, i2, _⟩ := isDirty_inv (g := g) hg (T := Non) (H := Non) hr1 hb' i1
                have w2 := (isDirty_step g c a1).wf w1
                have l2 := sh (isDirty_step g c a1) (isDirty_shp c a1)
                split
                · rename_i hd
                  rw [ite_eq_left hd] at hx
                  have hpre : Pre (.runE c : T V X) (isDirty g c a1).2 := fun q hq => ⟨isDirty_back g hd, by
                    have := shp_some hq; rw [s2, shp_some hr1] at this
                    rw [show q.k = r.k from (congrArg Shp.k (Option.some.inj this)).symm]; exact hb'⟩
                  exact tr hcl (tr hcl l1 l2) (ih (.runE c) _ w2 hpre ⟨i2.weak (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ h => h.elim (fun h => h.elim) id), fun q hq hqc => by
                    rw [c2.fresh, c1.fresh] at hq
                    exact (i.tree.frs q hq).2.2 p q0 hq0 (by rw [hqc]; exact hc0)⟩ hx)
                · exact tr hcl l1 l2
    | users1 =>
      obtain ⟨i, hF, hco, f, fs, hf, hE, hU⟩ := hi
      have hcl := i.tree.cl
      unfold go at hx ⊢
      split at hx
      · exact .refl st
      rename_i f' fs' hf'
      rw [hf] at hf'; cases hf'
      split at hx
      · exact .refl st
      · rename_i e es he
        obtain ⟨i1, c1⟩ := popE_inv (T := Non) hf he i
        obtain ⟨r, hr, hk⟩ := w.us f (by simp [hf]) e (by simp [he])
        have w1 : WF { st with frames := { f with effs := es } :: fs } := (fr_step hf (fun x hx => by rw [he]; exact List.mem_cons_of_mem _ hx)).wf w
        -- the rest of the list
        have rest : ∀ a : TS V X R, WF a → Inv g.x Non Non Non a → Cn Non st a → Lf Non st a → (a.coll = false ∧ ∃ f', a.frames = f' :: fs ∧ Emp f' ∧ f'.ups = []) → (go g n .users a).exc = false →
            Lf Non st (go g n .users a) := by
          rintro a wa ia ca la ⟨ha, f', k1, k2, k3⟩ h
          exact tr hcl la (ih .users a wa trivial ⟨ia, ca.hf hF, ha, f', fs, k1, k2, k3⟩ h)
        have l1 : Lf Non st { st with frames := { f with effs := es } :: fs } := q rfl rfl
        have hr1 : ({ st with frames := { f with effs := es } :: fs } : TS V X R).effs e = some r := hr
        have hf1 : ({ st with frames := { f with effs := es } :: fs } : TS V X R).frames = { f with effs := es } :: fs := rfl
        have hco1 : ({ st with frames := { f with effs := es } :: fs } : TS V X R).coll = false := hco
        have hE1 : Emp { f with effs := es } := hE
        have hU1 : ({ f with effs := es } : Pf).ups = [] := hU
        generalize ({ f with effs := es } : Pf) = f' at hf1 hE1 hU1 i1 c1 w1 hr1 hco1 l1 hx ⊢
        generalize hs1 : ({ st with frames := f' :: fs } : TS V X R) = a1 at i1 c1 w1 hr1 hf1 hco1 l1 hx ⊢
        have hsh1 : a1.shp = st.shp := by rw [← hs1]; rfl
        have carry : ∀ a : TS V X R, Ctx Non a1 a → a.coll = false ∧ ∃ f2, a.frames = f2 :: fs ∧ Emp f2 ∧ f2.ups = [] := by
          intro a c
          obtain ⟨f2, m1, _, m3, m4, m5, m6⟩ := c.fx.head hf1
          exact ⟨c.coll hco1, f2, m1, ⟨m3.trans hE1.1, m4.trans hE1.2.1, m5.trans hE1.2.2⟩, (m6 hco1).trans hU1⟩
        split at hx
        · rename_i hl
          rw [ite_eq_left hl]
          dsimp only at hx ⊢
          have hb : r.k.br = false := by rw [hk]; rfl
          obtain ⟨c2, _, s2, _, _, i2, j2⟩ := isDirty_inv (g := g) hg (T := Non) (H := Non) hr1 hb (i1.weak (H' := fun x => Non x ∨ x = e) (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ => .inr))
          have w2 := (isDirty_step g e a1).wf w1
          have l2 := tr hcl l1 (sh (isDirty_step g e a1) (isDirty_shp e a1))
          split at hx
          · rename_i hd
            rw [ite_eq_left hd]
            have hpre : Pre (.runE e : T V X) (isDirty g e a1).2 := fun q hq => ⟨isDirty_back g hd, by
              have := shp_some hq; rw [s2, shp_some hr1] at this
              rw [show q.k = r.k from (congrArg Shp.k (Option.some.inj this)).symm]; exact hb⟩
            have w3 := wfgo (.runE e) _ w2 hpre
            by_cases hex : (go g n (.runE e) (isDirty g e a1).2).exc = true
            · rw [ite_eq_left hex] at hx; rw [hx] at hex; cases hex
            · rw [ite_eq_right hex] at hx ⊢
              have hex : (go g n (.runE e) (isDirty g e a1).2).exc = false := by simpa using hex
              have hpi : PreI g (.runE e : T V X) (isDirty g e a1).2 := ⟨i2.weak (fun _ _ _ _ _ => id) (fun _ _ => id) (fun _ _ _ h => h.elim (fun h => h.elim) id), fun q hq hqc => by
                rw [c2.fresh, c1.fresh] at hq
                obtain ⟨_, ⟨s, k1, _, k2⟩, _⟩ := i.tree.frs q hq
                rw [hqc, shp_some hr] at k1; cases k1; exact k2 hk⟩
              have l3 := ih (.runE e) _ w2 hpre hpi hex
              obtain ⟨i3, c3⟩ := go_inv g hg n (.runE e) _ w2 hpre hpi hex
              have c := c2.trans c3
              exact rest _ w3 i3 (c1.trans c.cn) (tr hcl l2 l3) (carry _ c) hx
          · rename_i hd
            rw [ite_eq_right hd]
            exact rest _ w2 (j2 (by simpa using hd)) (c1.trans c2.cn) l2 (carry _ c2) hx
        · rename_i hl
          rw [ite_eq_right hl]
          refine rest a1 w1 (i1.weak (fun _ _ _ _ _ => id) (fun _ _ => id) (fun x o _ h => ?_)) c1 l1 (carry _ (.refl _ _)) hx
          have h : x = e := h
          subst h; rw [hsh1] at o
          obtain ⟨q, k1, k2, k3⟩ := eff_open o
          rw [hr] at k1; cases k1
          exact hl (by rw [liveB_iff.mpr ⟨r, hr, k2⟩, hr]; simp [k3 (by rw [hk]; simp)])

end

end SvelteReactivity.Pkg07Reactivity13
