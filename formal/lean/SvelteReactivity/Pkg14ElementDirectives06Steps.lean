/-
  Annex D.1, package 14-element-directives-06: the steps of one directive: the application of an
  action, a run of its update effect, the evaluation of an attachment expression, and what the
  three phases of a round do with the state of a directive.

  Clause references: sec-applyaction, sec-applyattachment, sec-processbatch, sec-runusereffects.
-/
import SvelteReactivity.Pkg14ElementDirectives06Tree

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (h : Host V X)

/-! ### The events of one directive -/

/-- The directive that an event belongs to; the events of effects of user code belong to none. -/
def Ev.dirOf {V X : Type} : Ev V X → Option Nat
  | .action i _ _ _ | .init i _ | .param i _ | .update i _ _ | .destroy i _ | .expr i _ => some i
  | .run (.attach i _ _) _ | .td (.attach i _ _) _ | .kill (.attach i _ _) _ => some i
  | _ => none

/-- The events of directive `i`, in order. -/
def proj {V X : Type} (i : Nat) (l : List (Ev V X)) : List (Ev V X) := l.filter (fun e => e.dirOf == some i)

theorem proj_append {V X : Type} (i : Nat) (a b : List (Ev V X)) : proj i (a ++ b) = proj i a ++ proj i b := by
  simp [proj]

theorem user_dir {V X : Type} {e : Ev V X} (he : e.isUser) : e.dirOf = none := by
  cases e with
  | run w n => cases w <;> simp_all [Ev.isUser, Ev.dirOf]
  | td w n => cases w <;> simp_all [Ev.isUser, Ev.dirOf]
  | kill w n => cases w <;> simp_all [Ev.isUser, Ev.dirOf]
  | _ => simp_all [Ev.isUser, Ev.dirOf]

theorem proj_none {V X : Type} {i : Nat} {l : List (Ev V X)} (hl : ∀ e ∈ l, e.dirOf ≠ some i) : proj i l = [] := by
  simp only [proj, List.filter_eq_nil_iff, beq_iff_eq]; exact hl

theorem proj_user {V X : Type} {i : Nat} {l : List (Ev V X)} (hl : ∀ e ∈ l, e.isUser) : proj i l = [] :=
  proj_none (fun e he => by rw [user_dir (hl e he)]; simp)

theorem proj_print {V X : Type} {i : Nat} {l : List (Ev V X)} (hl : ∀ e ∈ l, e.isPrint) : proj i l = [] :=
  proj_user (fun e he => print_user e (hl e he))

/-- An event of directive `j`, or of no directive. -/
def For {V X : Type} (j : Nat) (e : Ev V X) : Prop := e.dirOf = none ∨ e.dirOf = some j

theorem for_user {V X : Type} {j : Nat} (e : Ev V X) (he : e.isUser) : For j e := Or.inl (user_dir he)
theorem for_print {V X : Type} {j : Nat} (e : Ev V X) (he : e.isPrint) : For j e := for_user e (print_user e he)

/-! ### The application of an action -/

/-- The update effect `u` of the action `f`, whose parameter is `p`: `u.fn` is the `update` of an object
  that a call of `f` returned, and its dependencies are those of its last run, from a memory whose
  signals `d` has followed. -/
structure Upd.From (g : XGraph V X R) (h : Host V X) (i : Nat) (f : V) (p : Code V X) (d : DS V X R) (u : Upd V X) : Prop where
  called : ∃ el arg ks m0 hd dc, (exec g h false true (h.action f el arg) [] ks m0).res = .obj true u.fn hd dc
  last : ∃ (m0 mE : Mem V X R), Inv g m0.ds ∧ VerStep mE.ds d ∧
    ((∃ u1, initUpd g h i u.fn p m0 = (some u1, mE) ∧ u.deps = u1.deps ∧ u.prev = none ∧ u1.prev = none) ∨
     (∃ u0 u1, rerunUpd g h i f p u0 m0 = (u1, mE) ∧ GoodL m0.ds m0.next u0.kids ∧ u0.fn = u.fn ∧ u.deps = u1.deps ∧ u.prev = u1.prev))

theorem Upd.From.step {i : Nat} {f : V} {p : Code V X} {d d' : DS V X R} {u : Upd V X} (hu : u.From g h i f p d)
    (hv : VerStep d d') : u.From g h i f p d' := by
  refine ⟨hu.called, ?_⟩
  obtain ⟨m0, mE, a, b, c⟩ := hu.last
  exact ⟨m0, mE, a, b.trans hv, c⟩

theorem raise_step {E : Ev V X → Prop} {a b : Mem V X R} (hs : Step g E a b) (x : X) : Step g E a (b.raise x) :=
  ⟨hs.vs, hs.inv, hs.next, hs.runs, hs.log⟩

theorem vr_nil (d : DS V X R) : VR d ([] : List (Dep (Except X V))) := fun _ hp => by simp at hp
theorem goodL_nil (d : DS V X R) (n : Nat) : GoodL d n ([] : List (Eff V X)) := by rw [GoodL]; trivial

/-- What the first run of the update effect does: it invokes nothing; the only event besides those of
  user code is `init`. -/
theorem initUpd_ok (hg : g.Acyclic) (i : Nat) (u : V → Code V X) (p : Code V X) (m : Mem V X R) (hi : Inv g m.ds) :
    Step g (For i) m (initUpd g h i u p m).2 ∧ (initUpd g h i u p m).2.runs = m.runs ∧
    ((initUpd g h i u p m).2.exc = none → m.exc = none) ∧
    (((initUpd g h i u p m).1 = none ∧ proj i (since m (initUpd g h i u p m).2) = [] ∧ (initUpd g h i u p m).2.exc ≠ none) ∨
     ∃ u1 v, (initUpd g h i u p m).1 = some u1 ∧ u1.fn = u ∧ u1.prev = none ∧
       VR (initUpd g h i u p m).2.ds u1.deps ∧ GoodL (initUpd g h i u p m).2.ds (initUpd g h i u p m).2.next u1.kids ∧
       proj i (since m (initUpd g h i u p m).2) = [.init i v]) := by
  have q1 := exec_ok h hg true true p [] [] m hi
  unfold initUpd
  dsimp only
  split
  · refine ⟨(raise_step q1.step _).mono for_print, q1.runs, fun hx => by simp [Mem.raise] at hx, Or.inl ⟨rfl, ?_, by simp [Mem.raise]⟩⟩
    exact proj_print q1.step.since.2
  · rename_i v _
    have q2 := exec_ok h hg true true (h.deep v) (exec g h true true p [] [] m).acc (exec g h true true p [] [] m).kids _ q1.step.inv
    split
    · refine ⟨(raise_step (q1.step.trans q2.step) _).mono for_print, q2.runs.trans q1.runs, fun hx => by simp [Mem.raise] at hx,
        Or.inl ⟨rfl, ?_, by simp [Mem.raise]⟩⟩
      exact proj_print (q1.step.trans q2.step).since.2
    · have s3 : Step g (For i) (exec g h true true (h.deep v) (exec g h true true p [] [] m).acc (exec g h true true p [] [] m).kids (exec g h true true p [] [] m).m).m _ :=
        Step.push (e := .init i v) q2.step.inv (Or.inr rfl)
      refine ⟨((q1.step.trans q2.step).mono for_print).trans s3, q2.runs.trans q1.runs, fun hx => ?_, Or.inr ⟨_, v, rfl, rfl, rfl, ?_, ?_, ?_⟩⟩
      · rw [← q1.exc, ← q2.exc]; exact hx
      · exact q2.vr (q1.vr (vr_nil _))
      · exact q2.good (q1.good (goodL_nil _ _))
      · rw [since_trans (q1.step.trans q2.step) s3, proj_append, proj_print (q1.step.trans q2.step).since.2, since_push]
        simp [proj, Ev.dirOf]

/-- What a later run of the update effect does (step 1.c.iii of sec-applyaction). It destroys the
  effects that the previous run created. If the parameter and the deep read complete, it logs the
  value `v`, and, exactly when `v` is not SafeEquals to the value of the last invocation, the
  invocation of `update` with `v` follows at once. -/
theorem rerunUpd_ok (hg : g.Acyclic) (i : Nat) (f : V) (p : Code V X) (u : Upd V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hk : GoodL m.ds m.next u.kids) :
    Step g (For i) m (rerunUpd g h i f p u m).2 ∧ (rerunUpd g h i f p u m).2.runs = m.runs + 1 ∧
    ((rerunUpd g h i f p u m).2.exc = none → m.exc = none) ∧ (rerunUpd g h i f p u m).1.fn = u.fn ∧
    VR (rerunUpd g h i f p u m).2.ds (rerunUpd g h i f p u m).1.deps ∧
    GoodL (rerunUpd g h i f p u m).2.ds (rerunUpd g h i f p u m).2.next (rerunUpd g h i f p u m).1.kids ∧
    (∀ n ∈ idsL u.kids, Killed n (since m (rerunUpd g h i f p u m).2)) ∧
    (((rerunUpd g h i f p u m).2.exc ≠ none ∧ (rerunUpd g h i f p u m).1.prev = u.prev ∧ proj i (since m (rerunUpd g h i f p u m).2) = []) ∨
     (∃ v, h.needs u.prev v = false ∧ (rerunUpd g h i f p u m).1.prev = u.prev ∧ proj i (since m (rerunUpd g h i f p u m).2) = [.param i v] ∧
       (exec g h true true p [] [] (killL g h u.kids m).tick).res.toVal = .ok v) ∨
     (∃ v, h.needs u.prev v = true ∧ (rerunUpd g h i f p u m).1.prev = some v ∧
       proj i (since m (rerunUpd g h i f p u m).2) = [.param i v, .update i f v] ∧
       (exec g h true true p [] [] (killL g h u.kids m).tick).res.toVal = .ok v)) := by
  obtain ⟨a1, a2, a3, a4⟩ := killL_ok h hg u.kids m hi hk
  have s0 : Step g Ev.isUser (killL g h u.kids m) (killL g h u.kids m).tick := Step.same a1.inv rfl (Nat.le_refl _) (Nat.le_succ _) rfl
  have q1 := exec_ok h hg true true p [] [] (killL g h u.kids m).tick a1.inv
  have s1 := (a1.trans s0).trans (q1.step.mono print_user)
  have r1 : (exec g h true true p [] [] (killL g h u.kids m).tick).m.runs = m.runs + 1 := by rw [q1.runs]; simp [Mem.tick, a2]
  have kd : ∀ {E : Ev V X → Prop} {b : Mem V X R}, Step g E (killL g h u.kids m) b → ∀ n ∈ idsL u.kids, Killed n (since m b) := by
    intro E b hb n hn; rw [since_trans a1 hb]; exact (a4 n hn).left
  unfold rerunUpd
  dsimp only
  split
  · refine ⟨(raise_step s1 _).mono for_user, r1, fun hx => by simp [Mem.raise] at hx, rfl, q1.vr (vr_nil _), q1.good (goodL_nil _ _),
      kd (raise_step (s0.trans (q1.step.mono print_user)) _), Or.inl ⟨by simp [Mem.raise], rfl, proj_user (raise_step s1 _).since.2⟩⟩
  · rename_i v hval
    have q2 := exec_ok h hg true true (h.deep v) (exec g h true true p [] [] (killL g h u.kids m).tick).acc
      (exec g h true true p [] [] (killL g h u.kids m).tick).kids _ q1.step.inv
    have s2 := s1.trans (q2.step.mono print_user)
    generalize hM : exec g h true true (h.deep v) (exec g h true true p [] [] (killL g h u.kids m).tick).acc
      (exec g h true true p [] [] (killL g h u.kids m).tick).kids (exec g h true true p [] [] (killL g h u.kids m).tick).m = O at q2 s2
    have v2 := q2.vr (q1.vr (vr_nil _))
    have k2 := q2.good (q1.good (goodL_nil _ _))
    split
    · refine ⟨(raise_step s2 _).mono for_user, q2.runs.trans r1, fun hx => by simp [Mem.raise] at hx, rfl, v2, k2,
        kd (raise_step ((s0.trans (q1.step.mono print_user)).trans (q2.step.mono print_user)) _),
        Or.inl ⟨by simp [Mem.raise], rfl, proj_user (raise_step s2 _).since.2⟩⟩
    · have p1 : Step g (For i) O.m (O.m.push (.param i v)) := Step.push q2.step.inv (Or.inr rfl)
      split
      · rename_i hneed
        have p2 : Step g (For i) (O.m.push (.param i v)) ((O.m.push (.param i v)).push (.update i f v)) := Step.push (a := O.m.push (.param i v)) q2.step.inv (Or.inr rfl)
        have q3 := exec_ok h hg true true (u.fn v) O.acc O.kids ((O.m.push (.param i v)).push (.update i f v)) q2.step.inv
        obtain ⟨f1, f2, f3, f4, f5, f6⟩ := finish_ok q3
        have s3 := (((s2.mono for_user).trans p1).trans p2).trans (f1.mono for_print)
        refine ⟨s3, by rw [f5]; exact q2.runs.trans r1, fun hx => ?_, rfl, ?_, ?_,
          kd ((((((s0.trans (q1.step.mono print_user)).trans (q2.step.mono print_user)).mono for_user).trans p1).trans p2).trans (f1.mono for_print)),
          Or.inr (Or.inr ⟨v, hneed, rfl, ?_, hval⟩)⟩
        · have := f6 hx
          simp only [Mem.push] at this
          rw [q2.exc, q1.exc] at this
          simp only [Mem.tick] at this
          rw [← a3]; exact this
        · rw [f2]; exact q3.vr v2
        · rw [f2, f3]; exact q3.good k2
        · rw [since_trans (((s2.mono for_user).trans p1).trans p2) (f1.mono (F := For i) for_print), since_trans ((s2.mono for_user).trans p1) p2,
            since_trans (s2.mono (F := For i) for_user) p1, since_push, since_push, proj_append, proj_append, proj_append, proj_user s2.since.2,
            proj_print f1.since.2]
          simp [proj, Ev.dirOf]
      · rename_i hneed
        refine ⟨(s2.mono for_user).trans p1, q2.runs.trans r1, fun hx => ?_, rfl, v2, k2,
          kd ((((s0.trans (q1.step.mono print_user)).trans (q2.step.mono print_user)).mono for_user).trans p1), Or.inr (Or.inl ⟨v, by simpa using hneed, rfl, ?_, hval⟩)⟩
        · simp only [Mem.push] at hx
          rw [q2.exc, q1.exc] at hx
          simp only [Mem.tick] at hx
          rw [← a3]; exact hx
        · rw [since_trans (s2.mono (F := For i) for_user) p1, since_push, proj_append, proj_user s2.since.2]
          simp [proj, Ev.dirOf]

theorem evalArg_ok (hg : g.Acyclic) (p : Option (Code V X)) (m : Mem V X R) (hi : Inv g m.ds) :
    ExecOK (g := g) false [] [] m (evalArg g h p m).2 := by
  cases p with
  | none => exact ⟨Step.refl hi, id, fun _ => rfl, ⟨[], rfl⟩, ⟨[], rfl, by simp⟩, rfl, rfl⟩
  | some c => exact exec_ok h hg false true c [] [] m hi

/-- What the application of an action does (sec-applyaction). The user effect records no dependency.
  The events of the directive are: none, if the action was not called; the call; and, if the
  returned object has `update` and the directive has a parameter, `init`. -/
theorem applyUse_ok (hg : g.Acyclic) (i el : Nat) (ref : Code V X) (p : Option (Code V X)) (m : Mem V X R) (hi : Inv g m.ds) :
    Step g (For i) m (applyUse g h i el ref p m).2 ∧ (applyUse g h i el ref p m).2.runs = m.runs + 1 ∧
    ((applyUse g h i el ref p m).2.exc = none → m.exc = none) ∧
    (applyUse g h i el ref p m).1.deps = [] ∧
    GoodL (applyUse g h i el ref p m).2.ds (applyUse g h i el ref p m).2.next (applyUse g h i el ref p m).1.kids ∧
    (∀ u, (applyUse g h i el ref p m).1.upd = some u →
      VR (applyUse g h i el ref p m).2.ds u.deps ∧ GoodL (applyUse g h i el ref p m).2.ds (applyUse g h i el ref p m).2.next u.kids ∧
      u.prev = none ∧ ∃ pc, p = some pc ∧ u.From g h i (applyUse g h i el ref p m).1.f pc (applyUse g h i el ref p m).2.ds) ∧
    ((proj i (since m (applyUse g h i el ref p m).2) = [] ∧ (applyUse g h i el ref p m).1.upd = none ∧ (applyUse g h i el ref p m).1.destroy = none) ∨
     (∃ arg, proj i (since m (applyUse g h i el ref p m).2) = [.action i (applyUse g h i el ref p m).1.f arg el] ∧ (applyUse g h i el ref p m).1.upd = none) ∨
     (∃ arg v, proj i (since m (applyUse g h i el ref p m).2) = [.action i (applyUse g h i el ref p m).1.f arg el, .init i v] ∧
       (applyUse g h i el ref p m).1.upd.isSome)) := by
  have s0 : Step g Ev.isPrint m m.tick := Step.same hi rfl (Nat.le_refl _) (Nat.le_succ _) rfl
  have q1 := evalArg_ok h hg p m.tick hi
  have e1 := q1.untr rfl
  unfold applyUse
  dsimp only
  generalize evalArg g h p m.tick = A at q1 e1
  have k1 := q1.good (goodL_nil _ _)
  have s1 := s0.trans q1.step
  split
  · exact ⟨(raise_step s1 _).mono for_print, q1.runs, fun hx => by simp [Mem.raise] at hx, e1, k1, fun u hu => by simp at hu,
      Or.inl ⟨proj_print s1.since.2, rfl, rfl⟩⟩
  · rename_i arg _
    have q2 := exec_ok h hg false true ref A.2.acc A.2.kids A.2.m q1.step.inv
    have e2 := (q2.untr rfl).trans e1
    generalize exec g h false true ref A.2.acc A.2.kids A.2.m = B at q2 e2
    have k2 := q2.good k1
    have s2 := s1.trans q2.step
    have r2 : B.m.runs = m.runs + 1 := q2.runs.trans q1.runs
    have x2 : B.m.exc = m.exc := q2.exc.trans q1.exc
    split
    · exact ⟨(raise_step s2 _).mono for_print, r2, fun hx => by simp [Mem.raise] at hx, e2, k2, fun u hu => by simp at hu,
        Or.inl ⟨proj_print s2.since.2, rfl, rfl⟩⟩
    · rename_i f _
      split
      · exact ⟨s2.mono for_print, r2, fun hx => by rw [← x2]; exact hx, e2, k2, fun u hu => by simp at hu,
          Or.inl ⟨proj_print s2.since.2, rfl, rfl⟩⟩
      · have p1 : Step g (For i) B.m (B.m.push (.action i f arg el)) := Step.push q2.step.inv (Or.inr rfl)
        have q3 := exec_ok h hg false true (h.action f el arg) B.acc B.kids (B.m.push (.action i f arg el)) q2.step.inv
        have e3 := (q3.untr rfl).trans e2
        have hcall : ∀ hu u hd d, (exec g h false true (h.action f el arg) B.acc B.kids (B.m.push (.action i f arg el))).res = .obj hu u hd d →
            (exec g h false true (h.action f el arg) [] B.kids (B.m.push (.action i f arg el))).res = .obj hu u hd d := by
          rw [e2]; exact fun _ _ _ _ hh => hh
        generalize exec g h false true (h.action f el arg) B.acc B.kids (B.m.push (.action i f arg el)) = C at q3 e3 hcall
        have k3 := q3.good k2
        have s3 := ((s2.mono (F := For i) for_print).trans p1).trans (q3.step.mono for_print)
        have hp3 : proj i (since m C.m) = [.action i f arg el] := by
          rw [since_trans ((s2.mono (F := For i) for_print).trans p1) q3.step, since_trans s2 p1, since_push, proj_append, proj_append,
            proj_print s2.since.2, proj_print q3.step.since.2]
          simp [proj, Ev.dirOf]
        have r3 : C.m.runs = m.runs + 1 := q3.runs.trans r2
        have x3 : C.m.exc = m.exc := q3.exc.trans x2
        split
        · exact ⟨raise_step s3 _, r3, fun hx => by simp [Mem.raise] at hx, e3, k3, fun u hu => by simp at hu, Or.inr (Or.inl ⟨arg, hp3, rfl⟩)⟩
        · rename_i hu u hd d hres
          have plain : ∀ dd, Step g (For i) m C.m ∧ C.m.runs = m.runs + 1 ∧ (C.m.exc = none → m.exc = none) ∧ C.acc = [] ∧
              GoodL C.m.ds C.m.next C.kids ∧ (∀ u', (⟨f, C.acc, none, dd, C.kids⟩ : App V X).upd = some u' → False) ∧
              proj i (since m C.m) = [.action i f arg el] :=
            fun dd => ⟨s3, r3, fun hx => by rw [← x3]; exact hx, e3, k3, fun u' hu' => by simp at hu', hp3⟩
          cases p with
          | none =>
            obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := plain (if hd then some d else none)
            exact ⟨b1, b2, b3, b4, b5, fun u' hu' => (b6 u' hu').elim, Or.inr (Or.inl ⟨arg, b7, rfl⟩)⟩
          | some pc =>
            dsimp only
            cases hu with
            | false =>
              obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := plain (if hd then some d else none)
              exact ⟨b1, b2, b3, b4, b5, fun u' hu' => (b6 u' hu').elim, Or.inr (Or.inl ⟨arg, b7, rfl⟩)⟩
            | true =>
              simp only [↓reduceIte]
              obtain ⟨c1, c2, c3, c4⟩ := initUpd_ok h hg i u pc C.m q3.step.inv
              refine ⟨s3.trans c1, c2.trans r3, fun hx => by rw [← x3]; exact c3 hx, e3, GoodL.step c1.vs c1.next _ k3, fun u' hu' => ?_, ?_⟩
              · rcases c4 with ⟨c4, _⟩ | ⟨u1, v, c4, c5, c6, c7, c8, _⟩
                · rw [c4] at hu'; cases hu'
                · rw [c4] at hu'
                  cases hu'
                  refine ⟨c7, c8, c6, pc, rfl, ⟨el, arg, B.kids, _, hd, d, by rw [c5]; exact hcall _ _ _ _ hres⟩, C.m, _, q3.step.inv,
                    VerStep.refl (curVer_le c1.inv), Or.inl ⟨_, ?_, rfl, c6, c6⟩⟩
                  rw [c5, ← c4]
              · rw [since_trans s3 c1, proj_append, hp3]
                rcases c4 with ⟨c4, c5, _⟩ | ⟨u1, v, c4, _, _, _, _, c5⟩
                · refine Or.inr (Or.inl ⟨arg, by rw [c5]; rfl, c4⟩)
                · refine Or.inr (Or.inr ⟨arg, v, by rw [c5]; rfl, by rw [c4]; rfl⟩)
        · exact ⟨s3, r3, fun hx => by rw [← x3]; exact hx, e3, k3, fun u hu => by simp at hu, Or.inr (Or.inl ⟨arg, hp3, rfl⟩)⟩

/-! ### The destruction of an action -/

theorem runDestroy_ok (hg : g.Acyclic) (i : Nat) (a : App V X) (m : Mem V X R) (hi : Inv g m.ds) :
    Step g (For i) m (runDestroy g h i a m) ∧ (runDestroy g h i a m).runs = m.runs ∧ (runDestroy g h i a m).exc = m.exc ∧
    proj i (since m (runDestroy g h i a m)) = if a.destroy.isSome then [.destroy i a.f] else [] := by
  unfold runDestroy
  cases a.destroy with
  | none => exact ⟨Step.refl hi, rfl, rfl, by simp [since, proj]⟩
  | some c =>
    have p1 : Step g (For i) m (m.push (.destroy i a.f)) := Step.push hi (Or.inr rfl)
    have q := exec_ok h hg false false c [] [] (m.push (.destroy i a.f)) hi
    refine ⟨p1.trans (q.step.mono for_print), q.runs, q.exc, ?_⟩
    rw [since_trans p1 q.step, since_push, proj_append, proj_print q.step.since.2]
    simp [proj, Ev.dirOf]

/-- The effects below the user effect of an action: those that the call created, and those that the
  last run of the update effect created (sec-applyaction). -/
def App.below (a : App V X) : List (Eff V X) := a.kids ++ (match a.upd with | some u => u.kids | none => [])

theorem idsL_append (a b : List (Eff V X)) : idsL (a ++ b) = idsL a ++ idsL b := by
  induction a with
  | nil => simp [idsL]
  | cons e es ih => simp [idsL, ih, List.append_assoc]

/-- What the destruction of an action does: every effect below it is destroyed, and `destroy` is invoked
  if it was truthy. -/
theorem killApp_ok (hg : g.Acyclic) (i : Nat) (a : App V X) (m : Mem V X R) (hi : Inv g m.ds) (hk : GoodL m.ds m.next a.below) :
    Step g (For i) m (killApp g h i a m) ∧ (killApp g h i a m).runs = m.runs ∧ (killApp g h i a m).exc = m.exc ∧
    (∀ n ∈ idsL a.below, Killed n (since m (killApp g h i a m))) ∧
    proj i (since m (killApp g h i a m)) = if a.destroy.isSome then [.destroy i a.f] else [] := by
  have hsplit : ∀ {d : DS V X R} {n : Nat} (x y : List (Eff V X)), GoodL d n (x ++ y) → GoodL d n x ∧ GoodL d n y := by
    intro d n x y
    induction x with
    | nil => exact fun hh => ⟨goodL_nil _ _, hh⟩
    | cons e es ih =>
      intro hh
      rw [List.cons_append, GoodL] at hh
      rw [GoodL]
      exact ⟨⟨hh.1, (ih hh.2).1⟩, (ih hh.2).2⟩
  obtain ⟨k1, k2⟩ := hsplit _ _ hk
  obtain ⟨a1, a2, a3, a4⟩ := killL_ok h hg a.kids m hi k1
  unfold killApp
  cases hup : a.upd with
  | none =>
    obtain ⟨b1, b2, b3, b4⟩ := runDestroy_ok h hg i a (killL g h a.kids m) a1.inv
    refine ⟨(a1.mono for_user).trans b1, b2.trans a2, b3.trans a3, fun n hn => ?_, ?_⟩
    · rw [since_trans a1 b1]
      simp only [App.below, hup, List.append_nil] at hn
      exact (a4 n hn).left
    · rw [since_trans a1 b1, proj_append, proj_user a1.since.2, b4]; rfl
  | some u =>
    simp only [hup] at k2
    obtain ⟨c1, c2, c3, c4⟩ := killL_ok h hg u.kids _ a1.inv (GoodL.step a1.vs a1.next _ k2)
    obtain ⟨b1, b2, b3, b4⟩ := runDestroy_ok h hg i a _ c1.inv
    have s := a1.trans c1
    refine ⟨(s.mono for_user).trans b1, b2.trans (c2.trans a2), b3.trans (c3.trans a3), fun n hn => ?_, ?_⟩
    · rw [since_trans s b1, since_trans a1 c1]
      simp only [App.below, hup, idsL_append] at hn
      rcases List.mem_append.mp hn with hn | hn
      · exact (a4 n hn).left.left
      · exact (c4 n hn).right.left
    · rw [since_trans s b1, proj_append, proj_user s.since.2, b4]; rfl

end SvelteReactivity.Pkg14ElementDirectives06
