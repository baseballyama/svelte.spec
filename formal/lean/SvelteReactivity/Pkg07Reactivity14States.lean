/-
  Annex D.1, package 07-reactivity-14: the states between operations in histories with exceptions.

  An exception that no boundary catches ends the operation, for example the flush, and leaves effects behind that it did not
  reach (step 3.b of sec-flushbatch). `qs_reach`: the invariants of the machine hold after it. For an effect that was left
  behind they do not say that it is up to date, but they can be followed from any later state for any choice (`Keep`) of
  dependencies that are up to date in that state (`rebase`).

  Clause references: sec-flushbatch, sec-processbatch, sec-markreactions, sec-internalset, sec-assignderived.
-/
import SvelteReactivity.Pkg07Reactivity14Exit

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity14

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX DReach CleanDeps)
open SvelteReactivity.Pkg07Reactivity13

variable {V X R : Type}

/-- Nothing is said about the versions: for the states that an exception passes through. -/
@[instance_reducible] def offK : Keep V X := ⟨fun _ => [], True⟩

/-- The choice `l` for the effect `x`. -/
@[instance_reducible] def oneK (x : Nat) (l : List (Dep (Except X V))) : Keep V X := ⟨fun y => if y = x then l else [], False⟩

section
variable [Inhabited V] [DecidableEq V] {g : G V X R}

/-- What the invariants say without a choice of dependencies; `P` stands for the effects that were left behind. -/
structure Pt (g : G V X R) (P : Prop) (st : TS V X R) : Prop where
  tree : Tree Non st
  bat : Bat st
  dr : DReach g.x st.d
  dp : Dp st
  lt : ∀ x r, st.effs x = some r → x < st.next
  cov : Cov Non Non st
  val : ∀ x r, st.effs x = some r → r.dead = false → r.k.br = false → x ∉ stkE st →
    (r.ran = true ∨ r.status = .dirty) ∧ (r.st = .clean → InU st x ∨ CleanDeps st.d r.deps ∨ r.left.isSome = true ∨ P)
  frames : st.frames = []
  fresh : st.fresh = []
  coll : st.coll = false

theorem Pt.of [Keep V X] {st : TS V X R} (h : Qs g st) : Pt g (Keep.off V X) st := by
  obtain ⟨⟨t, b, v, c⟩, h2, h3, h4⟩ := h
  refine ⟨t, b, v.dr, v.dp, v.lt, c, fun x r hr hd hb hs => ?_, h2, h3, h4⟩
  obtain ⟨v1, v2⟩ := v.val x r hr hd hb hs
  exact ⟨v1, fun hc => (v2 hc).imp id (Or.imp id (Or.imp (·.1) id))⟩

/-- The invariants hold for a choice of dependencies, if those of every effect without a mark are up to date. -/
theorem Pt.qs [Keep V X] {P : Prop} {st : TS V X R} (h : Pt g P st) (hP : P → Keep.off V X)
    (hk : ∀ x r, st.effs x = some r → r.st = .clean → ¬ InU st x → CleanDeps st.d (Keep.K (V := V) (X := X) x) ∧ ∀ dp ∈ Keep.K (V := V) (X := X) x, dp ∈ r.deps) : Qs g st := by
  obtain ⟨t, b, v1, v2, v3, c, v4, h2, h3, h4⟩ := h
  refine ⟨⟨t, b, ⟨v1, fun x r hr hd hb hs => ?_, v2, v3⟩, c⟩, h2, h3, h4⟩
  obtain ⟨w1, w2⟩ := v4 x r hr hd hb hs
  refine ⟨w1, fun hc => ?_⟩
  by_cases hu : InU st x
  · exact .inl hu
  · refine .inr ?_
    rcases (w2 hc).resolve_left hu with k | k | k
    · exact .inl k
    · exact .inr (.inl ⟨k, hk x r hr hc hu⟩)
    · exact .inr (.inr (hP k))

theorem unmark_shp (st : TS V X R) : (settle st).shp = st.shp := by
  unfold settle; split
  · funext x
    unfold TS.shp unmark; dsimp only
    cases st.effs x <;> rfl
  · rfl

theorem step_dry (n : Nat) (o : Op V) {st : TS V X R} (w : WF st) (h : (step g n o st).dry = false) : st.dry = false ∧ (opGo g n o st).dry = false := by
  have h : (settle (opGo g n o st)).dry = false := h
  have h1 : (opGo g n o st).dry = false := by unfold settle at h; split at h <;> exact h
  exact ⟨live_of (opGo_good (g := g) n o w).dry h1, h1⟩

variable (hg : g.x.Acyclic)
include hg

/-- An operation that an exception ended, before step 3.b of sec-flushbatch. -/
theorem opGo_xp (n : Nat) (o : Op V) {st : TS V X R} (w : WF st) (q : Pt g False st) (h0 : st.exc = false) (hx : (opGo g n o st).exc = true)
    (hd : (opGo g n o st).dry = false) : @Xp V X R _ _ offK g st (opGo g n o st) := by
  letI : Keep V X := offK
  have i := (q.qs False.elim (fun _ _ _ _ _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩) : Qs g st).inv
  have no : ∀ {b : Bool}, b = st.exc → b = true → False := fun h1 h2 => by rw [h1, h0] at h2; cases h2
  cases o with
  | set j v => exact (no (wr_exc g j v st) hx).elim
  | assign j v => exact (no (asg_exc g j v st) hx).elim
  | get s => exact (no (rd_exc g false s st) hx).elim
  | flush => exact go_xp g hg trivial n .fsync st w trivial i h0 hx hd
  | mount t =>
    have hx : (if g.kind t = .root then go g n (.spawn none t) st else st).exc = true := hx
    have hd : (if g.kind t = .root then go g n (.spawn none t) st else st).dry = false := hd
    show Xp g st (if g.kind t = .root then go g n (.spawn none t) st else st)
    split at hx
    · rename_i hk
      rw [ite_eq_left hk] at hd ⊢
      exact go_xp g hg trivial n (.spawn none t) st w trivial ⟨i, fun _ h => by cases h⟩ h0 hx hd
    · exact (no rfl hx).elim
  | mountAt p t =>
    have hx : (if st.live p then go g n (.spawn (some p) t) st else st).exc = true := hx
    have hd : (if st.live p then go g n (.spawn (some p) t) st else st).dry = false := hd
    show Xp g st (if st.live p then go g n (.spawn (some p) t) st else st)
    split at hx
    · rename_i hk
      rw [ite_eq_left hk] at hd ⊢
      exact go_xp g hg trivial n (.spawn (some p) t) st w trivial ⟨i, fun q hq => by cases hq; obtain ⟨r, hr, _⟩ := liveB_iff.mp hk; exact i.vl.lt _ r hr⟩ h0 hx hd
    · exact (no rfl hx).elim
  | destroy e =>
    have s := emit_step (V := V) (.ask e) (fun _ => rfl) st
    exact (no ((kill_exc g n).1 e (emit (.ask e) st) (s.wf w) hd) hx).elim
  | pause e => exact (no (pauseE_exc e st) hx).elim
  | resume e => exact (no (resumeE_exc e st) hx).elim

/-- **After an exception the invariants hold again** (step 3.b of sec-flushbatch): no batch, no mark on a branch or root
  effect, and an effect that was left behind says so (`left`). -/
theorem step_xp (n : Nat) (o : Op V) {st : TS V X R} (w : WF st) (q : Pt g False st) (h0 : st.exc = false) (hstk : st.stk = []) (hx : (opGo g n o st).exc = true)
    (hd : (opGo g n o st).dry = false) : Pt g False (step g n o st) ∧ Lf Non st (step g n o st) := by
  letI : Keep V X := offK
  have x := opGo_xp hg n o w q h0 hx hd
  have gd := opGo_good (g := g) n o w
  have wb := gd.wf
  have hsb : ∀ y, y ∉ stkE (opGo g n o st) := fun y => by rw [show stkE (opGo g n o st) = stkE st from gd.stk (.inr hd)]; exact stkE_nil hstk y
  have hsh := unmark_shp (opGo g n o st)
  have hev := (settle_eq (opGo g n o st)).2.1
  show Pt g False (settle _) ∧ Lf Non st (settle _)
  clear gd
  generalize opGo g n o st = b at x wb hx hsh hev hsb ⊢
  obtain ⟨i, hf, l⟩ := x
  have t := i.tree
  have hfr : b.fresh = [] := hf.trans q.fresh
  have hS : settle b = { b with effs := unmark b.effs, cur := none, sched := [], unproc := [], view := none, proc := none, coll := false, frames := [], stk := [], fresh := [], count := 0, act := none, ar := none, exc := false, lost := b.lost + 1 } := by unfold settle; rw [ite_eq_left hx]
  refine ⟨?_, l.trans q.tree.cl (Lf.shp (P := Non) ⟨[], by rw [hev]; simp⟩ hsh) (fun _ => id) (fun _ => id)⟩
  rw [hS] at hsh ⊢
  generalize hU : unmark b.effs = U at hsh ⊢
  have hu : ∀ x r', U x = some r' → ∃ r, b.effs x = some r ∧ r' = r.leave := fun x r' h => unmark_some (hU ▸ h)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, (fun q hq => by cases hq), (fun a h => by cases h), (fun f h => by cases h)⟩, ?_, i.vl.dr, ⟨?_, trivial⟩, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [hsh]; exact t.lt
  · rw [hsh]; exact t.par
  · rw [hsh]; exact t.top
  · rw [hsh]; exact t.kid
  · rw [hsh]; intro y s p h1 h2 h3 h4
    rcases t.att h1 h2 h3 h4 with k | ⟨q, k, _⟩ | k
    · exact .inl k
    · rw [hfr] at k; cases k
    · exact k.elim
  · rw [hsh]; exact t.own
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · intro y r' hr hb
    obtain ⟨r, h1, h2⟩ := hu y r' hr
    subst h2
    exact i.vl.dp.bd y r h1 hb
  · intro y r' hr
    obtain ⟨r, h1, _⟩ := hu y r' hr
    exact i.vl.lt y r h1
  · intro y _ _ ⟨r', hr, hn⟩
    obtain ⟨r, _, h2⟩ := hu y r' hr
    subst h2; exact absurd rfl hn
  · intro y r' hr hdd hb _
    obtain ⟨r, h1, h2⟩ := hu y r' hr
    subst h2
    have hbr : r.k.br = false := hb
    refine ⟨?_, fun _ => .inr (.inr (.inl (by unfold Ef.leave; simp [hbr])))⟩
    cases hn : r.ran with
    | true => exact .inl hn
    | false =>
      refine .inr ?_
      rw [leave_status hbr, hn]
      -- an effect that never ran and is not running is `dirty`
      exact (i.vl.val y r h1 hdd hbr (hsb y)).1.resolve_left (by rw [hn]; simp)

end

end SvelteReactivity.Pkg07Reactivity14
