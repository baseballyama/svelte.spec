/-
  Annex D.1, package 14-element-directives-06: signals that change without a new version when the flush
  begins. A derived gets its new version only when it is brought up to date (sec-isdirty), so the
  theorems that ask for another version at the start of the flush do not speak about a derived whose
  sources have changed. The theorems of this file ask only that at the end of the flush the signal
  has another value than the one that the last run read: a source or a derived, changed by an event
  handler or by an effect of the flush itself.

  Clause references: sec-isdirty, sec-flush, sec-applyaction, sec-applyattachment.
-/
import SvelteReactivity.Pkg14ElementDirectives06Attach

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (h : Host V X)

/-- Get gives another value of a signal of `l` than the one that was recorded. -/
def Differs (g : XGraph V X R) (d : DS V X R) (l : List (Dep (Except X V))) : Prop :=
  ∃ x ∈ l, (XM.get g x.sig d).2 ≠ x.val

/-- An effect that is not dirty has read the current values. -/
theorem Fresh.not_differs (hg : g.Acyclic) {d : DS V X R} {l : List (Dep (Except X V))} (hi : Inv g d) (hr : VR d l) (hf : Fresh d l) :
    ¬ Differs g d l := by
  rintro ⟨x, hx, hne⟩
  obtain ⟨h1, h2⟩ := hf x hx
  obtain ⟨a1, _, _, _, a5⟩ := get_mono hg x.sig hi
  apply hne
  rw [a5, (frame_cur a1 h1).1]
  exact (hr x hx).2 h2

/-! ### A phase without an event of the effect -/

/-- Phase 1: if the attachment expression is not evaluated, the attach tag stays as it is. -/
theorem stepA_silent (hg : g.Acyclic) {el i : Nat} {d : Dir V X} {s : DSt V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) (hx : (stepA g h el i d s m).2.exc = none)
    (hn : ∀ f, .expr i f ∉ since m (stepA g h el i d s m).2) : (stepA g h el i d s m).1 = s := by
  unfold stepA at hx hn ⊢
  split at hx
  · rename_i hy; rw [ite_eq_left hy]
  · rename_i hy
    rw [ite_eq_right hy] at hn ⊢
    match s, hs with
    | .use none, ⟨_, _, h1⟩ => subst h1; rfl
    | .use (some a), ⟨_, _, h1, _⟩ => subst h1; rfl
    | .att a, hs =>
      obtain ⟨x, h1, h2⟩ := hs
      subst h1
      dsimp only at hx hn ⊢
      split at hx
      · rename_i hr
        rw [ite_eq_left hr] at hn
        obtain ⟨_, _, _, k, _⟩ := evalAtt_ok h hg el i x a m hi ⟨x, rfl, h2⟩
        obtain ⟨f, hf⟩ := (k hx).2
        exact absurd hf (hn f)
      · rename_i hr
        rw [ite_eq_right hr] at hn ⊢
        obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg a.deps m.ds hi
        split at hx
        · rename_i hst
          rw [ite_eq_left hst] at hn
          have gs : (DSt.att a).Good g h el i (.attach x) (stale g a.deps m.ds).2 m.next :=
            DSt.Good.step (el := el) (i := i) (dir := .attach x) (s := .att a) h ⟨x, rfl, h2⟩ b2 (Nat.le_refl _)
          obtain ⟨_, _, _, k, _⟩ := evalAtt_ok h hg el i x a { m with ds := (stale g a.deps m.ds).2 } b3 gs
          obtain ⟨f, hf⟩ := (k hx).2
          exact absurd hf (hn f)
        · rename_i hst
          rw [ite_eq_right hst]

/-- Phase 2: if the parameter expression is not evaluated, the action stays as it is. -/
theorem stepB_silent (hg : g.Acyclic) {el i : Nat} {d : Dir V X} {s : DSt V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) (hx : (stepB g h i d s m).2.exc = none)
    (hn : proj i (since m (stepB g h i d s m).2) = [] ∨ ∃ e, d = .attach e) : (stepB g h i d s m).1 = s := by
  rcases hn with hn | ⟨e, rfl⟩
  · unfold stepB at hx hn ⊢
    split at hx
    · rename_i hy; rw [ite_eq_left hy]
    · rename_i hy
      rw [ite_eq_right hy] at hn ⊢
      match s, hs with
      | .use none, ⟨_, p, h1⟩ => subst h1; cases p <;> rfl
      | .att a, ⟨x, h1, _⟩ => subst h1; rfl
      | .use (some a), hs =>
        obtain ⟨ref, p, h1, h2, h3, h4⟩ := hs
        subst h1
        cases p with
        | none => rfl
        | some pc =>
          cases hup : a.upd with
          | none => simp only [hup]
          | some u =>
            simp only [hup] at hx hn ⊢
            obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg u.deps m.ds hi
            obtain ⟨g1, g2⟩ := goodL_split _ _ h3
            rw [hup] at g2
            split at hx
            · rename_i hst
              rw [ite_eq_left hst] at hn
              have hn' : proj i (since { m with ds := (stale g u.deps m.ds).2 } (rerunUpd g h i a.f pc u { m with ds := (stale g u.deps m.ds).2 }).2) = [] := hn
              rcases (rerunUpd_ok h hg i a.f pc u { m with ds := (stale g u.deps m.ds).2 } b3 (GoodL.step b2 (Nat.le_refl m.next) _ g2)).2.2.2.2.2.2.2 with
                ⟨c, _⟩ | ⟨v, _, _, c, _⟩ | ⟨v, _, _, c, _⟩
              · exact absurd hx c
              · rw [hn'] at c; cases c
              · rw [hn'] at c; cases c
            · rename_i hst
              rw [ite_eq_right hst]
  · rw [stepB_attach]

/-- Phase 3 does not touch the update effect of an action nor the attachment expression; and if the
  attachment is not called, its effect keeps its dependencies. -/
theorem stepC_silent (hg : g.Acyclic) {el i : Nat} {d : Dir V X} {s : DSt V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) : 
    (∀ a, s = .use (some a) → (stepC g h el i d s m).1.core = s.core) ∧
    (∀ a, s = .att a → ∃ a', (stepC g h el i d s m).1 = .att a' ∧ a'.ran = a.ran ∧ a'.deps = a.deps ∧ a'.cur = a.cur ∧
      a'.child.map Eff.id = a.child.map Eff.id ∧ (a.child = none → a'.child = none) ∧
      (proj i (since m (stepC g h el i d s m).2) = [] → (stepC g h el i d s m).1.core = s.core)) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · subst ha
    unfold stepC
    split
    · rfl
    · obtain ⟨ref, p, h1, h2, h3, h4⟩ := hs
      subst h1
      have hst : stale g a.deps m.ds = (false, m.ds) := by rw [h2]; rfl
      simp only [hst, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨q, c1, c2, c3, c4, c5⟩ := visitApp_ok h hg a m hi h3
      simp only [DSt.core, c1, c3, c4, Option.map_map]
      cases a.upd <;> rfl
  · subst ha
    unfold stepC
    split
    · exact ⟨a, rfl, rfl, rfl, rfl, rfl, id, fun _ => rfl⟩
    · obtain ⟨x, h1, h2, h3, h4⟩ := hs
      subst h1
      cases hch : a.child with
      | none => simp only [hch]; exact ⟨a, rfl, rfl, rfl, rfl, by rw [hch], fun _ => hch, fun _ => trivial⟩
      | some c =>
        simp only [hch]
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hch
        have q := visit_ok h hg c m hi c4 c5
        refine ⟨_, rfl, rfl, rfl, rfl, by simp only [Option.map_some, q.same.1], fun hh => (by cases hh), fun hp => ?_⟩
        rcases q.life with ⟨_, k1, k2, k3, _⟩ | ⟨_, _, t1, t2, k1, _, _, t3, t4, k4, _⟩
        · simp only [DSt.core, hch, Option.map_some, k1, k2, k3, q.same.1]
        · exfalso
          have : (.run c.who c.id : Ev V X) ∈ proj i (since m (visit g h c m).2) :=
            List.mem_filter.mpr ⟨by rw [k1, k4]; simp, by simp [c1, Ev.dirOf]⟩
          rw [hp] at this; cases this

/-! ### use.update -/

/-- The part of `use_update` that needs only that the update effect is dirty when phase 2 reaches it. -/
theorem use_update_dirty (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {ref pc : Code V X} {a : App V X} {u : Upd V X}
    (hj : p.dirs[j]? = some (.use ref (some pc), .use (some a))) (hu : a.upd = some u) (hx : (p.round g h).m.exc = none)
    (hne : proj j (since p.m (p.round g h).m) ≠ []) :
    ∃ v m0, VerStep p.m.ds m0.ds ∧ (exec g h true true pc [] [] m0).res.toVal = .ok v ∧
      proj j (since p.m (p.round g h).m) = trace h j a.f u.prev [v] := by
  obtain ⟨r, v1, v2, v3, x1, x3, x5, x2, x4, x6⟩ := round_mems h hg hp.good hx hj
  have e1 : p.st1 g h j (.use ref (some pc)) (.use (some a)) = .use (some a) := by unfold Page.st1; rw [stepA_use]
  have eA : proj j (since (p.memA g h j) (stepA g h p.el j (.use ref (some pc)) (.use (some a)) (p.memA g h j)).2) = [] := by
    rw [stepA_use, since_same rfl]; rfl
  have rb := r.b
  have rc := r.c
  have hproj := r.proj
  rw [eA, List.nil_append] at hproj
  -- phase 3 has no event of the directive
  have eC : proj j (since (p.memC g h j) (stepC g h p.el j (.use ref (some pc)) (p.st2 g h j (.use ref (some pc)) (.use (some a))) (p.memC g h j)).2) = [] := by
    have gc := rc.good
    obtain ⟨a2, ha2⟩ : ∃ a2, p.st2 g h j (.use ref (some pc)) (.use (some a)) = .use (some a2) := by
      unfold Page.st2; rw [e1]; unfold stepB; split
      · exact ⟨_, rfl⟩
      · simp only [hu]; split <;> exact ⟨_, rfl⟩
    rw [ha2] at gc ⊢
    unfold stepC
    rw [ite_eq_right (by simp [x5])]
    obtain ⟨_, _, h1, h2, h3, h4⟩ := gc
    cases h1
    have hst : stale g a2.deps (p.memC g h j).ds = (false, (p.memC g h j).ds) := by rw [h2]; rfl
    simp only [hst, Bool.false_eq_true, ↓reduceIte]
    exact proj_user (visitApp_ok h hg a2 (p.memC g h j) rc.inv h3).1.step.since.2
  rw [eC, List.append_nil, e1] at hproj
  rw [hproj] at hne ⊢
  rw [e1] at rb x4
  have rg := rb.good
  obtain ⟨_, _, _, _, g3, _⟩ := rg
  obtain ⟨_, g2⟩ := goodL_split _ _ g3
  rw [hu] at g2
  obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg u.deps (p.memB g h j).ds rb.inv
  unfold stepB at x4 hne ⊢
  rw [ite_eq_right (by simp [x3])] at x4 hne ⊢
  simp only [hu] at x4 hne ⊢
  by_cases hst : (stale g u.deps (p.memB g h j).ds).1 = true
  · rw [ite_eq_left hst] at x4 hne ⊢
    have k0 := GoodL.step b2 (Nat.le_refl _) _ g2
    have q := rerunUpd_ok h hg j a.f pc u { p.memB g h j with ds := (stale g u.deps (p.memB g h j).ds).2 } b3 k0
    have k1 := (killL_ok h hg u.kids { p.memB g h j with ds := (stale g u.deps (p.memB g h j).ds).2 } b3 k0).1
    have hm := (v2.trans b2).trans k1.vs
    have hs0 : since (p.memB g h j) (rerunUpd g h j a.f pc u { p.memB g h j with ds := (stale g u.deps (p.memB g h j).ds).2 }).2 =
      since { p.memB g h j with ds := (stale g u.deps (p.memB g h j).ds).2 } (rerunUpd g h j a.f pc u { p.memB g h j with ds := (stale g u.deps (p.memB g h j).ds).2 }).2 := rfl
    rcases q.2.2.2.2.2.2.2 with ⟨c1, _⟩ | ⟨v, c0, c1, c2, c3⟩ | ⟨v, c0, c1, c2, c3⟩
    · exact absurd x4 c1
    · refine ⟨v, _, ?_, c3, by dsimp only; rw [hs0, c2]; simp [trace, c0]⟩
      exact hm
    · refine ⟨v, _, ?_, c3, by dsimp only; rw [hs0, c2]; simp [trace, c0]⟩
      exact hm
  · rw [ite_eq_right hst] at hne
    exact absurd (by rw [show since (p.memB g h j) { p.memB g h j with ds := (stale g u.deps (p.memB g h j).ds).2 } = [] from since_same rfl]; rfl) hne

theorem flush_succ (n : Nat) (p : Page V X R) : p.flush g h (n + 1) =
    match (p.round g h).m.exc with
    | some x => ((p.round g h).fail g h x, .failed x)
    | none => if (p.round g h).m.runs = p.m.runs then (p.round g h, .settled) else (p.round g h).flush g h n := by
  conv => lhs; unfold Page.flush
  rfl

/-- One round of a flush that ends normally: either it is the last one, or the flush goes on from the page
  after it. -/
theorem flush_settled_step {n : Nat} {p : Page V X R} (hs : (p.flush g h (n + 1)).2 = .settled) :
    (p.round g h).m.exc = none ∧ ((p.flush g h (n + 1)).1 = p.round g h ∨
      ((p.flush g h (n + 1)).1 = ((p.round g h).flush g h n).1 ∧ ((p.round g h).flush g h n).2 = .settled)) := by
  rw [flush_succ] at hs ⊢
  split at hs
  · simp at hs
  · rename_i hx
    simp only [hx]
    refine ⟨trivial, ?_⟩
    split at hs
    · rename_i hr; exact Or.inl (by rw [ite_eq_left hr])
    · rename_i hr; exact Or.inr ⟨by rw [ite_eq_right hr], hs⟩

/-- If a flush that ends normally has no event of an applied action, the update effect is not dirty at its
  end and is the one of the start. -/
theorem flush_quiet_use (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), Ready g h p → (p.flush g h n).2 = .settled →
    ∀ (j : Nat) (ref pc : Code V X) (a : App V X) (u : Upd V X), p.dirs[j]? = some (.use ref (some pc), .use (some a)) → a.upd = some u →
      Fresh (p.flush g h n).1.m.ds u.deps ∨
      ∃ v vs m0, VerStep p.m.ds m0.ds ∧ (exec g h true true pc [] [] m0).res.toVal = .ok v ∧
        proj j (since p.m (p.flush g h n).1.m) = trace h j a.f u.prev (v :: vs)
  | 0, p, _, hs => by simp [Page.flush] at hs
  | n + 1, p, hp, hs => by
    intro j ref pc a u hj hu
    have hcl := flush_settled h hg (n + 1) p hp hs
    obtain ⟨hx, hend⟩ := flush_settled_step h hs
    have r1 := pstep_round h hg p hp.good hp.alive
    have rq : Ready g h (p.round g h) := ⟨r1.good, hp.alive, hx⟩
    have hf : (p.flush g h (n + 1)).2.Fine := fun x hx => by rw [hs] at hx; cases hx
    obtain ⟨_, _, r3, r4⟩ := flush_first h hg n p hp hf
    by_cases hne : proj j (since p.m (p.round g h).m) = []
    · -- the round has no event: the directive is as before
      obtain ⟨r, v1, v2, v3, x1, x3, x5, x2, x4, x6⟩ := round_mems h hg hp.good hx hj
      have hpr := r.proj
      rw [hne] at hpr
      have hpr' := hpr.symm
      simp only [List.append_eq_nil_iff] at hpr'
      have e1 : p.st1 g h j (.use ref (some pc)) (.use (some a)) = .use (some a) := by unfold Page.st1; rw [stepA_use]
      have e2 : p.st2 g h j (.use ref (some pc)) (.use (some a)) = .use (some a) :=
        (stepB_silent h hg r.b.inv r.b.good x4 (Or.inl hpr'.1.2)).trans e1
      have rc := r.c
      have ho := r.out
      unfold Page.st3 at ho
      rw [e2] at rc ho
      have e3 := (stepC_silent h hg rc.inv rc.good).1 a rfl
      generalize (stepC g h p.el j (.use ref (some pc)) (.use (some a)) (p.memC g h j)).1 = S at ho e3
      match S, e3, ho with
      | .use none, e3, _ => cases e3
      | .att _, e3, _ => cases e3
      | .use (some a'), e3, ho =>
        simp only [DSt.core, Core.use.injEq, hu, Option.map_some, Option.map_eq_some_iff] at e3
        obtain ⟨f1, ⟨u', f2, f3⟩, _⟩ := e3
        simp only [Prod.mk.injEq] at f3
        obtain ⟨f3, f4, f5⟩ := f3
        rcases hend with he | ⟨he, hs'⟩
        · rw [he] at hcl ⊢
          have := (hcl j _ _ ho).2 u' f2
          rw [f5] at this
          exact Or.inl this
        · have ih := flush_quiet_use hg n _ rq hs' _ _ _ _ _ ho f2
          rw [f5, f4, f1] at ih
          rw [he]
          refine ih.imp id (fun ⟨v, vs, m0, a1, a2, a3⟩ => ⟨v, vs, m0, r1.step.vs.trans a1, a2, ?_⟩)
          rw [he] at r3
          rw [since_trans r1.step r3.step, proj_append, hne, List.nil_append]
          exact a3
    · refine Or.inr ?_
      obtain ⟨v, m0, a1, a2, a3⟩ := use_update_dirty h hg hp hj hu hx hne
      obtain ⟨s1, b1, b2, _⟩ := r1.live h hp.alive hj
      obtain ⟨s2, _, b3, _⟩ := r3.live h r4 b1
      have mm := b2.trans h (r1.el ▸ b3)
      obtain ⟨vs, pr', z1, _⟩ := moves_use h mm (f := a.f) (u := some (u.fn, u.prev)) (dd := a.destroy) (by simp [DSt.vis, hu])
      rw [← proj_append, ← since_trans r1.step r3.step] at z1
      refine ⟨v, vs.tail, m0, a1, a2, ?_⟩
      rw [z1]
      have hz : ∃ t, trace h j a.f u.prev vs = trace h j a.f u.prev [v] ++ t := by
        rw [← z1, since_trans r1.step r3.step, proj_append, a3]; exact ⟨_, rfl⟩
      obtain ⟨t, ht⟩ := hz
      cases vs with
      | nil => simp only [trace] at ht; split at ht <;> cases ht
      | cons w vs =>
        have : w = v := by
          simp only [trace] at ht
          split at ht <;> split at ht <;>
            (simp only [List.cons_append, List.nil_append, List.cons.injEq, Ev.param.injEq] at ht; exact ht.1.2)
        rw [this]; rfl

/-- **use.update, for any signal.** The update effect `u` of an applied action read, in its last run, the
  signals `u.deps`, among them all those of the parameter expression, of the deep read and of `update`
  (`initUpd_reads`, `rerunUpd_reads`). If a flush ends normally and one of these signals, a source or a
  derived, then has another value than the one that was read, whoever changed it, the flush has
  evaluated the parameter expression again and has called `update` as `trace` says. -/
theorem use_update_settled (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {ref pc : Code V X} {a : App V X} {u : Upd V X}
    (hj : p.dirs[j]? = some (.use ref (some pc), .use (some a))) (hu : a.upd = some u) {n : Nat} (hs : (p.flush g h n).2 = .settled)
    (hd : Differs g (p.flush g h n).1.m.ds u.deps) :
    ∃ v vs m0, VerStep p.m.ds m0.ds ∧ (exec g h true true pc [] [] m0).res.toVal = .ok v ∧
      proj j (since p.m (p.flush g h n).1.m) = trace h j a.f u.prev (v :: vs) := by
  have t := (flush_ok h hg n p hp.good hp.alive hp.exc).1
  obtain ⟨_, _, _, _, _, h4⟩ := hp.good.2 j _ _ hj
  rcases flush_quiet_use h hg n p hp hs _ _ _ _ _ hj hu with hf | hr
  · exact absurd hd (hf.not_differs hg t.good.1 ((h4 u hu).1.step t.step.vs))
  · exact hr

/-- An `update` that throws in a later round: a round without an exception that ran something is followed
  by the flush of a page that is again `Ready`, so `use_update_throws` applies to every round. -/
theorem flush_next (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) (hx : (p.round g h).m.exc = none)
    (hr : (p.round g h).m.runs ≠ p.m.runs) (n : Nat) :
    p.flush g h (n + 1) = (p.round g h).flush g h n ∧ Ready g h (p.round g h) := by
  refine ⟨?_, (pstep_round h hg p hp.good hp.alive).good, hp.alive, hx⟩
  rw [flush_succ]
  simp only [hx]
  rw [ite_eq_right hr]

/-! ### attach.change and attach.tracking -/

/-- Phase 1 for an attach tag: nothing, or an evaluation of the expression. -/
theorem stepA_cases (hg : g.Acyclic) {el i : Nat} {e : Code V X} {a : Att V X} {m : Mem V X R} (hi : Inv g m.ds) (hx : m.exc = none) :
    ((stepA g h el i (.attach e) (.att a) m).1 = .att a ∧ since m (stepA g h el i (.attach e) (.att a) m).2 = []) ∨
    ∃ d, VerStep m.ds d ∧ Inv g d ∧ stepA g h el i (.attach e) (.att a) m =
      (.att (evalAtt g h i el e a { m with ds := d }).1, (evalAtt g h i el e a { m with ds := d }).2) := by
  unfold stepA
  rw [ite_eq_right (by simp [hx])]
  obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg a.deps m.ds hi
  dsimp only
  split
  · exact Or.inr ⟨m.ds, VerStep.refl (curVer_le hi), hi, rfl⟩
  · split
    · exact Or.inr ⟨_, b2, b3, rfl⟩
    · exact Or.inl ⟨rfl, since_same rfl⟩

/-- An event of a call of the attachment `f` of the tag `j`, or of its cleanup. -/
def Ev.isCall {V X : Type} (j : Nat) (f : V) (el : Nat) (e : Ev V X) : Prop :=
  ∃ k, e = .td (.attach j f el) k ∨ e = .run (.attach j f el) k

/-- Phase 3 has only calls and cleanups of the attachment of the tag. -/
theorem stepC_calls (hg : g.Acyclic) {el i : Nat} {e : Code V X} {a : Att V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hs : (DSt.att a).Good g h el i (.attach e) m.ds m.next) :
    ∀ v ∈ proj i (since m (stepC g h el i (.attach e) (.att a) m).2), v.isCall i a.cur el := by
  unfold stepC
  split
  · intro v hv; rw [show since m m = [] from since_same rfl] at hv; cases hv
  · obtain ⟨x, h1, h2, h3, h4⟩ := hs
    dsimp only
    cases hch : a.child with
    | none => intro v hv; simp only [hch] at hv; rw [show since m m = [] from since_same rfl] at hv; cases hv
    | some c =>
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hch
      have q := visit_ok h hg c m hi c4 c5
      intro v hv
      simp only [hch] at hv
      obtain ⟨hv, hd⟩ := List.mem_filter.mp hv
      rcases q.step.since.2 v hv with k | k | k
      · exfalso
        have : proj i [v] = [] := proj_user (by intro w hw; rw [List.mem_singleton.mp hw]; exact k)
        simp only [proj, List.filter_cons, hd, ↓reduceIte] at this; cases this
      · exact ⟨c.id, Or.inl (by rw [k, c1])⟩
      · exact ⟨c.id, Or.inr (by rw [k, c1])⟩

/-- What an evaluation of the attachment expression to `f` is followed by, when the attachment was `cur`
  with the effect number `k0`: nothing if `f` is the same value; otherwise the cleanup and the
  destruction of the previous effect, and then, if `f` is truthy, the call of `f` in a new effect. -/
def Evaluated (h : Host V X) (j el : Nat) (cur : V) (k0 : Option Nat) (f : V) (l : List (Ev V X)) : Prop :=
  ∃ rest, (h.strictEq f cur = true ∧ l = .expr j f :: rest) ∨
    (h.strictEq f cur = false ∧ ∃ c, c.map Prod.fst = k0 ∧
      ((h.truthy f = false ∧ l = .expr j f :: (closing j cur el c ++ rest)) ∨
       (h.truthy f = true ∧ ∃ k, (∀ n, k0 = some n → n < k) ∧ l = .expr j f :: (closing j cur el c ++ .run (.attach j f el) k :: rest))))

theorem Evaluated.append {j el : Nat} {cur : V} {k0 : Option Nat} {f : V} {l t : List (Ev V X)} (he : Evaluated h j el cur k0 f l) :
    Evaluated h j el cur k0 f (l ++ t) := by
  obtain ⟨rest, ⟨a1, a2⟩ | ⟨a1, c, a2, ⟨a3, a4⟩ | ⟨a3, k, a4, a5⟩⟩⟩ := he
  · exact ⟨rest ++ t, Or.inl ⟨a1, by rw [a2]; rfl⟩⟩
  · exact ⟨rest ++ t, Or.inr ⟨a1, c, a2, Or.inl ⟨a3, by rw [a4]; simp⟩⟩⟩
  · exact ⟨rest ++ t, Or.inr ⟨a1, c, a2, Or.inr ⟨a3, k, a4, by rw [a5]; simp⟩⟩⟩

/-- A round without an exception, seen from an attach tag: the expression is not evaluated, and the round
  has only calls of the attachment and leaves the tag its expression's dependencies and its
  attachment; or it is evaluated. -/
theorem attach_round (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {e : Code V X} {a : Att V X}
    (hj : p.dirs[j]? = some (.attach e, .att a)) (hx : (p.round g h).m.exc = none) :
    ((∀ v ∈ proj j (since p.m (p.round g h).m), v.isCall j a.cur p.el) ∧
      ∃ a', (p.round g h).dirs[j]? = some (.attach e, .att a') ∧ a'.deps = a.deps ∧ a'.cur = a.cur ∧ a'.child.map Eff.id = a.child.map Eff.id) ∨
    ∃ f m0, VerStep p.m.ds m0.ds ∧ (exec g h true false e [] [] m0).res.toVal = .ok f ∧
      Evaluated h j p.el a.cur (a.child.map Eff.id) f (proj j (since p.m (p.round g h).m)) := by
  obtain ⟨r, v1, v2, v3, x1, x3, x5, x2, x4, x6⟩ := round_mems h hg hp.good hx hj
  have eB : ∀ s, since (p.memB g h j) (stepB g h j (.attach e) s (p.memB g h j)).2 = [] := by intro s; rw [stepB_attach]; exact since_same rfl
  have e2 : p.st2 g h j (.attach e) (.att a) = p.st1 g h j (.attach e) (.att a) := by unfold Page.st2; rw [stepB_attach]
  have hproj := r.proj
  rw [eB, e2] at hproj
  have rc := r.c
  have ho := r.out
  unfold Page.st3 at ho
  rw [e2] at rc ho
  rcases stepA_cases h hg (el := p.el) (i := j) (e := e) (a := a) r.a.inv x1 with ⟨k1, k2⟩ | ⟨d, w1, w2, w3⟩
  · have e1 : p.st1 g h j (.attach e) (.att a) = .att a := k1
    rw [e1] at rc ho hproj
    rw [k2] at hproj
    have hproj' : proj j (since p.m (p.round g h).m) = proj j (since (p.memC g h j) (stepC g h p.el j (.attach e) (.att a) (p.memC g h j)).2) := by
      rw [hproj]; simp [proj]
    refine Or.inl ⟨by rw [hproj']; exact stepC_calls h hg rc.inv rc.good, ?_⟩
    obtain ⟨a', b1, _, b2, b3, b4, _⟩ := (stepC_silent h hg rc.inv rc.good).2 a rfl
    exact ⟨a', by rw [← b1]; exact ho, b2, b3, b4⟩
  · refine Or.inr ?_
    rw [w3] at x2
    have e1 : p.st1 g h j (.attach e) (.att a) = .att (evalAtt g h j p.el e a { p.memA g h j with ds := d }).1 := by unfold Page.st1; rw [w3]
    rw [e1] at rc hproj
    rw [w3] at hproj
    obtain ⟨_, _, _, _, hc'⟩ := r.a.good
    have hcc : ∀ c, a.child = some c → ChildOK g h p.el j a.cur ({ p.memA g h j with ds := d } : Mem V X R).ds ({ p.memA g h j with ds := d } : Mem V X R).next c := by
      intro c hch
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc' c hch
      refine ⟨c1, c2, c3, c4.step w1, GoodL.step w1 (Nat.le_refl _) _ c5, c6, fun hr => ?_⟩
      obtain ⟨m0, b1, b2, b3⟩ := c7 hr; exact ⟨m0, b1, b2, b3.trans w1⟩
    obtain ⟨f, k1, k2⟩ := evalAtt_cases h hg p.el j e a { p.memA g h j with ds := d } w2 hcc x2
    have hs0 : ∀ b : Mem V X R, since ({ p.memA g h j with ds := d } : Mem V X R) b = since (p.memA g h j) b := fun _ => rfl
    refine ⟨f, ({ p.memA g h j with ds := d } : Mem V X R).tick, v1.trans w1, k1, ?_⟩
    simp only [hs0] at k2
    have hid : (a.child.map Eff.vis).map Prod.fst = a.child.map Eff.id := by rw [Option.map_map]; rfl
    rcases k2 with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4, c5⟩
    · exact ⟨_, Or.inl ⟨c1, by rw [hproj, c4]; simp [proj]; rfl⟩⟩
    · rcases c5 with ⟨d1, d2⟩ | ⟨d1, k, d2, d3⟩
      · refine ⟨proj j (since (p.memC g h j) (stepC g h p.el j (.attach e) (.att (evalAtt g h j p.el e a { p.memA g h j with ds := d }).1) (p.memC g h j)).2),
          Or.inr ⟨c1, _, hid, Or.inl ⟨d1, by rw [hproj, c3]; simp [proj]⟩⟩⟩
      · obtain ⟨_, _, _, _, _, _, _, _, e1⟩ := stepC_attach h hg rc.inv rc.good d2 x5 (Or.inl rfl)
        refine ⟨[], Or.inr ⟨c1, _, hid, Or.inr ⟨d1, k, fun n hn => ?_, ?_⟩⟩⟩
        · cases hch : a.child with
          | none => rw [hch] at hn; cases hn
          | some c => rw [hch] at hn; cases hn; exact d3 c hch
        · rw [hproj, c3, e1, c2]; simp [Eff.td, Eff.id, proj]

theorem flush_quiet_expr (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), Ready g h p → (p.flush g h n).2 = .settled →
    ∀ (j : Nat) (e : Code V X) (a : Att V X), p.dirs[j]? = some (.attach e, .att a) →
      Fresh (p.flush g h n).1.m.ds a.deps ∨
      ∃ pre f l m0, VerStep p.m.ds m0.ds ∧ (exec g h true false e [] [] m0).res.toVal = .ok f ∧ (∀ v ∈ pre, v.isCall j a.cur p.el) ∧
        proj j (since p.m (p.flush g h n).1.m) = pre ++ l ∧ Evaluated h j p.el a.cur (a.child.map Eff.id) f l
  | 0, p, _, hs => by simp [Page.flush] at hs
  | n + 1, p, hp, hs => by
    intro j e a hj
    have hcl := flush_settled h hg (n + 1) p hp hs
    obtain ⟨hx, hend⟩ := flush_settled_step h hs
    have r1 := pstep_round h hg p hp.good hp.alive
    have hf : (p.flush g h (n + 1)).2.Fine := fun x hx => by rw [hs] at hx; cases hx
    obtain ⟨_, _, r3, r4⟩ := flush_first h hg n p hp hf
    rcases attach_round h hg hp hj hx with ⟨b0, a', b1, b2, b3, b4⟩ | ⟨f, m0, b1, b2, b3⟩
    · rcases hend with he | ⟨he, hs'⟩
      · rw [he] at hcl ⊢
        have := (hcl j _ _ b1).2.1
        rw [b2] at this
        exact Or.inl this
      · have ih := flush_quiet_expr hg n _ ⟨r1.good, hp.alive, hx⟩ hs' j e a' b1
        rw [b2, b3, b4] at ih
        rw [he] at r3 ⊢
        refine ih.imp id (fun ⟨pre, f, l, m0, a1, a2, a3, a4, a5⟩ => ⟨proj j (since p.m (p.round g h).m) ++ pre, f, l, m0, r1.step.vs.trans a1, a2, fun v hv => ?_, ?_, a5⟩)
        rotate_left
        · rw [since_trans r1.step r3.step, proj_append, a4, List.append_assoc]
        · rcases List.mem_append.mp hv with hv | hv
          · exact b0 v hv
          · exact a3 v hv
    · refine Or.inr ⟨[], f, _, m0, b1, b2, fun v hv => (by cases hv), ?_, b3.append h (t := proj j (since (p.round g h).m (p.flush g h (n + 1)).1.m))⟩
      rw [since_trans r1.step r3.step, proj_append]; rfl

/-- **attach.change, for any signal.** The last evaluation of the attachment expression read the signals
  `a.deps` (`attach_deps`). If a flush ends normally and one of them, a source or a derived, then has
  another value than the one that was read, the flush has evaluated the expression again (after
  `pre`: calls of the attachment that signals of its own caused), to a value `f`, with the events of
  `Evaluated`: if `f` is not the same value as the previous one, first the cleanup of the previous
  attachment and the destruction of its effect, then, if `f` is truthy, the call of `f` with the
  element in a new effect. -/
theorem attach_change_settled (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {e : Code V X} {a : Att V X}
    (hj : p.dirs[j]? = some (.attach e, .att a)) {n : Nat} (hs : (p.flush g h n).2 = .settled)
    (hd : Differs g (p.flush g h n).1.m.ds a.deps) :
    ∃ pre f l m0, VerStep p.m.ds m0.ds ∧ (exec g h true false e [] [] m0).res.toVal = .ok f ∧ (∀ v ∈ pre, v.isCall j a.cur p.el) ∧
      proj j (since p.m (p.flush g h n).1.m) = pre ++ l ∧ Evaluated h j p.el a.cur (a.child.map Eff.id) f l := by
  have t := (flush_ok h hg n p hp.good hp.alive hp.exc).1
  obtain ⟨_, _, h2, _⟩ := hp.good.2 j _ _ hj
  rcases flush_quiet_expr h hg n p hp hs j e a hj with hf | hr
  · exact absurd hd (hf.not_differs hg t.good.1 (h2.step t.step.vs))
  · exact hr

/-- The events of a flush after a signal of the attachment has changed: evaluations of the expression to
  the value that it had, and then the cleanup of the attachment and its call with the element in the
  same effect; or the replacement of the attachment, because the expression has another value. -/
def Recalled (h : Host V X) (j el : Nat) (cur : V) (c : Eff V X) (l : List (Ev V X)) : Prop :=
  ∃ pre rest, (∀ v ∈ pre, ∃ f, h.strictEq f cur = true ∧ v = .expr j f) ∧
    (l = pre ++ ((if c.td.isSome then [.td (.attach j cur el) c.id] else []) ++ .run (.attach j cur el) c.id :: rest) ∨
     ∃ f, h.strictEq f cur = false ∧ l = pre ++ (.expr j f :: (closing j cur el (some c.vis) ++ rest)))

theorem flush_quiet_call (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), Ready g h p → (p.flush g h n).2 = .settled →
    ∀ (j : Nat) (e : Code V X) (a : Att V X) (c : Eff V X), p.dirs[j]? = some (.attach e, .att a) → a.child = some c →
      Fresh (p.flush g h n).1.m.ds c.deps ∨ Recalled h j p.el a.cur c (proj j (since p.m (p.flush g h n).1.m))
  | 0, p, _, hs => by simp [Page.flush] at hs
  | n + 1, p, hp, hs => by
    intro j e a c hj hch
    have hcl := flush_settled h hg (n + 1) p hp hs
    obtain ⟨hx, hend⟩ := flush_settled_step h hs
    have r1 := pstep_round h hg p hp.good hp.alive
    have hf : (p.flush g h (n + 1)).2.Fine := fun x hx => by rw [hs] at hx; cases hx
    obtain ⟨_, _, r3, r4⟩ := flush_first h hg n p hp hf
    have hw : proj j (since p.m (p.flush g h (n + 1)).1.m) = proj j (since p.m (p.round g h).m) ++ proj j (since (p.round g h).m (p.flush g h (n + 1)).1.m) := by
      rw [since_trans r1.step r3.step, proj_append]
    obtain ⟨r, v1, v2, v3, x1, x3, x5, x2, x4, x6⟩ := round_mems h hg hp.good hx hj
    have eB : ∀ s, since (p.memB g h j) (stepB g h j (.attach e) s (p.memB g h j)).2 = [] := by intro s; rw [stepB_attach]; exact since_same rfl
    have e2 : p.st2 g h j (.attach e) (.att a) = p.st1 g h j (.attach e) (.att a) := by unfold Page.st2; rw [stepB_attach]
    have hproj := r.proj
    rw [eB, e2] at hproj
    have rc := r.c
    have ho := r.out
    unfold Page.st3 at ho
    rw [e2] at rc ho
    -- phase 1 keeps the attachment, or replaces it
    have hA : (∃ a1 pre, p.st1 g h j (.attach e) (.att a) = .att a1 ∧ a1.child = some c ∧ a1.cur = a.cur ∧
          proj j (since (p.memA g h j) (stepA g h p.el j (.attach e) (.att a) (p.memA g h j)).2) = pre ∧ ∀ v ∈ pre, ∃ f, h.strictEq f a.cur = true ∧ v = .expr j f) ∨
        ∃ f, h.strictEq f a.cur = false ∧ proj j (since (p.memA g h j) (stepA g h p.el j (.attach e) (.att a) (p.memA g h j)).2) = .expr j f :: closing j a.cur p.el (some c.vis) := by
      rcases stepA_cases h hg (el := p.el) (i := j) (e := e) (a := a) r.a.inv x1 with ⟨k1, k2⟩ | ⟨d, w1, w2, w3⟩
      · exact Or.inl ⟨a, [], k1, hch, rfl, by rw [k2]; rfl, fun v hv => by cases hv⟩
      · rw [w3] at x2
        obtain ⟨_, _, _, _, hc'⟩ := r.a.good
        have hcc : ∀ c, a.child = some c → ChildOK g h p.el j a.cur ({ p.memA g h j with ds := d } : Mem V X R).ds ({ p.memA g h j with ds := d } : Mem V X R).next c := by
          intro c hch
          obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc' c hch
          refine ⟨c1, c2, c3, c4.step w1, GoodL.step w1 (Nat.le_refl _) _ c5, c6, fun hr => ?_⟩
          obtain ⟨m0, b1, b2, b3⟩ := c7 hr; exact ⟨m0, b1, b2, b3.trans w1⟩
        obtain ⟨f, k1, k2⟩ := evalAtt_cases h hg p.el j e a { p.memA g h j with ds := d } w2 hcc x2
        have hs0 : ∀ b : Mem V X R, since ({ p.memA g h j with ds := d } : Mem V X R) b = since (p.memA g h j) b := fun _ => rfl
        simp only [hs0] at k2
        rw [w3]
        rcases k2 with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, _⟩
        · refine Or.inl ⟨_, [.expr j f], by unfold Page.st1; rw [w3], c3.trans hch, c2, c4, fun v hv => ⟨f, c1, List.mem_singleton.mp hv⟩⟩
        · exact Or.inr ⟨f, c1, by rw [c3, hch]; rfl⟩
    rcases hA with ⟨a1, pre, e1, d1, d2, d3, d4⟩ | ⟨f, d1, d2⟩
    · rw [e1] at rc ho hproj
      rw [d3] at hproj
      have hproj' : proj j (since p.m (p.round g h).m) = pre ++ proj j (since (p.memC g h j) (stepC g h p.el j (.attach e) (.att a1) (p.memC g h j)).2) := by
        rw [hproj]; simp [proj]
      obtain ⟨_, _, _, _, hc4⟩ := rc.good
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc4 c d1
      have q := visit_ok h hg c (p.memC g h j) rc.inv c4 c5
      have hC : stepC g h p.el j (.attach e) (.att a1) (p.memC g h j) = (.att { a1 with child := some (visit g h c (p.memC g h j)).1 }, (visit g h c (p.memC g h j)).2) := by
        unfold stepC; rw [ite_eq_right (by simp [x5])]; simp only [d1]
      rw [hC] at ho hproj'
      dsimp only at ho hproj'
      rcases q.life with ⟨k0, k1, k2, k3, _⟩ | ⟨_, _, t1, t2, k1, k2, _, t3, t4, k4, k5, k6⟩
      · rw [proj_user k0.since.2, List.append_nil] at hproj'
        rcases hend with he | ⟨he, hs'⟩
        · rw [he] at hcl ⊢
          have hz := (hcl j _ _ ho).2.2 _ rfl
          refine Or.inl ?_
          rw [← k2]
          generalize (visit g h c (p.memC g h j)).1 = c' at hz
          cases c' with | mk => rw [Eff.Clean] at hz; exact hz.2.1
        · have ih := flush_quiet_call hg n _ ⟨r1.good, hp.alive, hx⟩ hs' j e _ _ ho rfl
          rw [he] at hw ⊢
          rw [k2] at ih
          refine ih.imp id (fun ⟨pre2, rest, b1, b2⟩ => ⟨pre ++ pre2, rest, fun v hv => ?_, ?_⟩)
          · rcases List.mem_append.mp hv with hv | hv
            · exact d4 v hv
            · have := b1 v hv; rw [show ({ a1 with child := some (visit g h c (p.memC g h j)).1 } : Att V X).cur = a.cur from d2] at this; exact this
          · rw [hw, hproj']
            have hvis : (visit g h c (p.memC g h j)).1.vis = c.vis := by simp only [Eff.vis, q.same.1, k1, k3]
            rw [hvis, k3, q.same.1, show ({ a1 with child := some (visit g h c (p.memC g h j)).1 } : Att V X).cur = a.cur from d2] at b2
            rcases b2 with b2 | ⟨f, b0, b2⟩
            · exact Or.inl (by rw [show (p.round g h).el = p.el from rfl] at b2; rw [b2, List.append_assoc])
            · exact Or.inr ⟨f, b0, by rw [show (p.round g h).el = p.el from rfl] at b2; rw [b2, List.append_assoc]⟩
      · refine Or.inr ⟨pre, proj j (since (p.round g h).m (p.flush g h (n + 1)).1.m), d4, Or.inl ?_⟩
        rw [hw, hproj', k1, k4, c1, d2, proj_append, proj_append, proj_append, proj_user k2, proj_print k5, proj_td]
        have e1 : proj j (.run (.attach j a.cur p.el) c.id :: t4 : List (Ev V X)) = [.run (.attach j a.cur p.el) c.id] := by
          have := proj_append j [.run (.attach j a.cur p.el) c.id] t4
          rw [proj_print k6] at this
          simpa [proj, Ev.dirOf] using this
        rw [e1]; simp
    · refine Or.inr ⟨[], proj j (since (p.memC g h j) (stepC g h p.el j (.attach e) (p.st1 g h j (.attach e) (.att a)) (p.memC g h j)).2) ++ proj j (since (p.round g h).m (p.flush g h (n + 1)).1.m), fun v hv => (by cases hv), Or.inr ⟨f, d1, ?_⟩⟩
      rw [hw, hproj, d2]; simp [proj]

/-- **attach.tracking, for any signal.** The last call of the attachment read the signals `c.deps`
  (`attach_deps`). If a flush ends normally and one of them, a source or a derived, then has another
  value than the one that was read, the flush has called the cleanup of the attachment, if it
  returned one, and then the attachment again with the element, or has replaced it (`Recalled`). -/
theorem attach_tracking_settled (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {e : Code V X} {a : Att V X} {c : Eff V X}
    (hj : p.dirs[j]? = some (.attach e, .att a)) (hch : a.child = some c) {n : Nat} (hs : (p.flush g h n).2 = .settled)
    (hd : Differs g (p.flush g h n).1.m.ds c.deps) : Recalled h j p.el a.cur c (proj j (since p.m (p.flush g h n).1.m)) := by
  have t := (flush_ok h hg n p hp.good hp.alive hp.exc).1
  obtain ⟨_, _, _, _, h4⟩ := hp.good.2 j _ _ hj
  obtain ⟨_, _, _, c4, _⟩ := h4 c hch
  rcases flush_quiet_call h hg n p hp hs j e a c hj hch with hf | hr
  · exact absurd hd (hf.not_differs hg t.good.1 (c4.step t.step.vs))
  · exact hr

/-! ### The effects that actions and attachments create -/

/-- The effect `x` ran or was destroyed in the events `t`, or it is still among the effects `l` with the
  same dependencies. -/
def Persists (t : List (Ev V X)) (l : List (Eff V X)) (x : Eff V X) : Prop :=
  Ran x.id t ∨ Killed x.id t ∨ ∃ y ∈ l, y.id = x.id ∧ y.deps = x.deps

theorem Persists.sub {t t' : List (Ev V X)} {l l' : List (Eff V X)} {x : Eff V X} (hk : Persists t l x) (h1 : ∀ e ∈ t, e ∈ t') (h2 : ∀ y ∈ l, y ∈ l') : Persists t' l' x := by
  rcases hk with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨y, hy, hh⟩
  · exact Or.inl ⟨w, h1 _ hw⟩
  · exact Or.inr (Or.inl ⟨w, h1 _ hw⟩)
  · exact Or.inr (Or.inr ⟨y, h2 y hy, hh⟩)

theorem runNode_kept (hg : g.Acyclic) (e : Eff V X) (m : Mem V X R) (hk : GoodL m.ds m.next e.kids) (d : DS V X R)
    (hv : VerStep m.ds d) (hi' : Inv g d) : ∀ x ∈ e.nodes, Persists (since m (runNode g h e { m with ds := d }).2) (runNode g h e { m with ds := d }).1.nodes x := by
  intro x hx
  obtain ⟨t1, t2, a0, _, a2, ⟨t3, t4, ht, _⟩, _⟩ := runNode_ok h hg e { m with ds := d } hi' (GoodL.step hv (Nat.le_refl _) _ hk)
  have hs : since m (runNode g h e { m with ds := d }).2 = since { m with ds := d } (runNode g h e { m with ds := d }).2 := rfl
  rw [hs, a0]
  cases e with
  | mk i w b r dps td ks =>
    rw [Eff.nodes] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst hx; exact Or.inl ⟨w, by rw [ht]; simp [Eff.who, Eff.id]⟩
    · exact Or.inr (Or.inl (Killed.left (a2 _ (nodesL_ids ks x hx))).left)

mutual
theorem visit_kept (hg : g.Acyclic) : ∀ (e : Eff V X) (m : Mem V X R), Inv g m.ds → VR m.ds e.deps → GoodL m.ds m.next e.kids →
    ∀ x ∈ e.nodes, Persists (since m (visit g h e m).2) (visit g h e m).1.nodes x
  | .mk i w b r dps td ks, m, hi, hr, hk => by
    intro x hx
    rw [visit]
    split
    · exact Or.inr (Or.inr ⟨x, hx, rfl, rfl⟩)
    · split
      · exact runNode_kept h hg _ m hk m.ds (VerStep.refl (curVer_le hi)) hi x hx
      · obtain ⟨a1, a2, a3, a4⟩ := stale_ok hg dps m.ds hi
        dsimp only
        split
        · exact runNode_kept h hg _ m hk _ a2 a3 x hx
        · have q := visitL_kept hg ks { m with ds := (stale g dps m.ds).2 } a3 (GoodL.step a2 (Nat.le_refl _) _ hk)
          rw [Eff.nodes] at hx
          rcases List.mem_cons.mp hx with hx | hx
          · subst hx
            exact Or.inr (Or.inr ⟨.mk i w b r dps td (visitL g h ks { m with ds := (stale g dps m.ds).2 }).1, by rw [Eff.nodes]; exact List.mem_cons_self .., rfl, rfl⟩)
          · exact (q x hx).sub (fun _ he => he) (fun y hy => by rw [Eff.nodes]; exact List.mem_cons_of_mem _ hy)
theorem visitL_kept (hg : g.Acyclic) : ∀ (l : List (Eff V X)) (m : Mem V X R), Inv g m.ds → GoodL m.ds m.next l →
    ∀ x ∈ nodesL l, Persists (since m (visitL g h l m).2) (nodesL (visitL g h l m).1) x
  | [], m, _, _ => by intro x hx; simp [nodesL] at hx
  | .mk i w b r dps td ks :: es, m, hi, hk => by
    intro x hx
    rw [GoodL, Eff.Good] at hk
    have a := visit_ok h hg (.mk i w b r dps td ks) m hi hk.1.2.2.1 hk.1.2.2.2
    have hk2 := GoodL.step a.step.vs a.step.next es hk.2
    have b1 := visitL_ok h hg es _ a.step.inv hk2
    rw [visitL]
    dsimp only
    rw [since_trans a.step b1.step, nodesL]
    rw [nodesL] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (visit_kept hg (.mk i w b r dps td ks) m hi hk.1.2.2.1 hk.1.2.2.2 x hx).sub (fun _ he => List.mem_append_left _ he) (fun _ hy => List.mem_append_left _ hy)
    · exact (visitL_kept hg es _ a.step.inv hk2 x hx).sub (fun _ he => List.mem_append_right _ he) (fun _ hy => List.mem_append_right _ hy)
end

theorem killed_kept {t : List (Ev V X)} {l : List (Eff V X)} {x : Eff V X} (hk : Killed x.id t) : Persists t l x := Or.inr (Or.inl hk)
theorem same_kept {t : List (Ev V X)} {l : List (Eff V X)} {x : Eff V X} (hx : x ∈ l) : Persists t l x := Or.inr (Or.inr ⟨x, hx, rfl, rfl⟩)

theorem stepA_kept (hg : g.Acyclic) (el i : Nat) (d : Dir V X) (s : DSt V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) (hx : (stepA g h el i d s m).2.exc = none) :
    ∀ x ∈ s.nodes, Persists (since m (stepA g h el i d s m).2) (stepA g h el i d s m).1.nodes x := by
  intro x hn
  have hm := (stepA_ok h hg el i d s m hi hs).exc hx
  match s, hs with
  | .use none, _ => simp [DSt.nodes] at hn
  | .use (some a), ⟨ref, p, h1, _⟩ => subst h1; rw [stepA_use] at *; exact same_kept hn
  | .att a, hs =>
    obtain ⟨e, h1, h2, h3, h4⟩ := hs
    subst h1
    rcases stepA_cases h hg (el := el) (i := i) (e := e) (a := a) hi hm with ⟨k1, k2⟩ | ⟨D, w1, w2, w3⟩
    · rw [k1]; exact same_kept hn
    · rw [w3] at hx ⊢
      have hcc : ∀ c, a.child = some c → ChildOK g h el i a.cur ({ m with ds := D } : Mem V X R).ds ({ m with ds := D } : Mem V X R).next c := by
        intro c hch
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hch
        refine ⟨c1, c2, c3, c4.step w1, GoodL.step w1 (Nat.le_refl _) _ c5, c6, fun hr => ?_⟩
        obtain ⟨m0, b1, b2, b3⟩ := c7 hr; exact ⟨m0, b1, b2, b3.trans w1⟩
      obtain ⟨f, _, k2⟩ := evalAtt_cases h hg el i e a { m with ds := D } w2 hcc hx
      cases hch : a.child with
      | none => simp [DSt.nodes, hch] at hn
      | some c =>
        rcases k2 with ⟨_, _, c3, _⟩ | ⟨_, _, _, c4, _⟩
        · refine same_kept ?_
          simp only [DSt.nodes, hch] at hn
          simp only [DSt.nodes, c3, hch]; exact hn
        · simp only [DSt.nodes, hch] at hn
          exact killed_kept (c4 c hch _ (nodes_ids _ _ hn))

theorem stepB_kept (hg : g.Acyclic) (el i : Nat) (d : Dir V X) (s : DSt V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) : ∀ x ∈ s.nodes, Persists (since m (stepB g h i d s m).2) (stepB g h i d s m).1.nodes x := by
  intro x hn
  unfold stepB
  split
  · exact same_kept hn
  · match s, hs with
    | .use none, _ => simp [DSt.nodes] at hn
    | .att a, ⟨e, h1, _⟩ => subst h1; exact same_kept hn
    | .use (some a), hs =>
      obtain ⟨ref, p, h1, h2, h3, h4⟩ := hs
      subst h1
      cases p with
      | none => exact same_kept hn
      | some pc =>
        cases hup : a.upd with
        | none => simp only [hup]; exact same_kept hn
        | some u =>
          simp only [hup]
          obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg u.deps m.ds hi
          obtain ⟨g1, g2⟩ := goodL_split _ _ h3
          rw [hup] at g2
          split
          · have q := rerunUpd_ok h hg i a.f pc u { m with ds := (stale g u.deps m.ds).2 } b3 (GoodL.step b2 (Nat.le_refl m.next) _ g2)
            simp only [DSt.nodes, App.below, hup, nodesL_append] at hn ⊢
            rcases List.mem_append.mp hn with hk | hk
            · exact same_kept (List.mem_append_left _ hk)
            · exact killed_kept (q.2.2.2.2.2.2.1 _ (nodesL_ids _ _ hk))
          · exact same_kept hn

theorem stepC_kept (hg : g.Acyclic) (el i : Nat) (d : Dir V X) (s : DSt V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) : ∀ x ∈ s.nodes, Persists (since m (stepC g h el i d s m).2) (stepC g h el i d s m).1.nodes x := by
  intro x hn
  unfold stepC
  split
  · exact same_kept hn
  · match s, hs with
    | .use none, _ => simp [DSt.nodes] at hn
    | .use (some a), hs =>
      obtain ⟨ref, p, h1, h2, h3, h4⟩ := hs
      subst h1
      have hst : stale g a.deps m.ds = (false, m.ds) := by rw [h2]; rfl
      simp only [hst, Bool.false_eq_true, ↓reduceIte]
      have happ : ∀ (x y : List (Eff V X)) (n : Mem V X R), visitL g h (x ++ y) n =
          ((visitL g h x n).1 ++ (visitL g h y (visitL g h x n).2).1, (visitL g h y (visitL g h x n).2).2) := by
        intro x y
        induction x with
        | nil => intro n; simp [visitL]
        | cons e es ih => intro n; simp only [List.cons_append, visitL]; rw [ih]
      have q := visitL_kept h hg a.below m hi h3 x hn
      have hq : visitL g h a.below m = ((visitApp g h a m).1.below, (visitApp g h a m).2) := by
        unfold App.below visitApp
        cases hup : a.upd with
        | none => simp [happ, visitL]
        | some u => simp [happ]
      rw [hq] at q
      exact q
    | .att a, hs =>
      obtain ⟨e, h1, h2, h3, h4⟩ := hs
      subst h1
      cases hch : a.child with
      | none => simp [DSt.nodes, hch] at hn
      | some c =>
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hch
        simp only [DSt.nodes, hch] at hn ⊢
        exact visit_kept h hg c m hi c4 c5 x hn

mutual
theorem clean_nodes {d : DS V X R} : ∀ (e : Eff V X), e.Clean d → ∀ x ∈ e.nodes, Fresh d x.deps
  | .mk i w b r dps td ks, hc, x, hx => by
    rw [Eff.Clean] at hc
    rw [Eff.nodes] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst hx; exact hc.2.1
    · exact cleanL_nodes ks hc.2.2 x hx
theorem cleanL_nodes {d : DS V X R} : ∀ (l : List (Eff V X)), CleanL d l → ∀ x ∈ nodesL l, Fresh d x.deps
  | [], _, x, hx => by simp [nodesL] at hx
  | e :: es, hc, x, hx => by
    rw [CleanL] at hc
    rw [nodesL] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact clean_nodes e hc.1 x hx
    · exact cleanL_nodes es hc.2 x hx
end

mutual
theorem good_vr {d : DS V X R} {k : Nat} : ∀ (e : Eff V X), VR d e.deps → GoodL d k e.kids → ∀ x ∈ e.nodes, VR d x.deps
  | .mk i w b r dps td ks, h1, h2, x, hx => by
    rw [Eff.nodes] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst hx; exact h1
    · exact goodL_vr ks h2 x hx
theorem goodL_vr {d : DS V X R} {k : Nat} : ∀ (l : List (Eff V X)), GoodL d k l → ∀ x ∈ nodesL l, VR d x.deps
  | [], _, x, hx => by simp [nodesL] at hx
  | .mk i w b r dps td ks :: es, hk, x, hx => by
    rw [GoodL, Eff.Good] at hk
    rw [nodesL] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact good_vr (.mk i w b r dps td ks) hk.1.2.2.1 hk.1.2.2.2 x hx
    · exact goodL_vr es hk.2 x hx
end

theorem DSt.Good.nodes {el i : Nat} {dir : Dir V X} {d : DS V X R} {k : Nat} {s : DSt V X} (hs : s.Good g h el i dir d k) :
    ∀ x ∈ s.nodes, VR d x.deps := by
  intro x hx
  match s, hs with
  | .use none, _ => simp [DSt.nodes] at hx
  | .use (some a), ⟨_, _, _, _, h3, _⟩ => exact goodL_vr _ h3 x hx
  | .att a, ⟨_, _, _, _, h4⟩ =>
    cases hch : a.child with
    | none => simp [DSt.nodes, hch] at hx
    | some c =>
      obtain ⟨_, _, _, c4, c5, _⟩ := h4 c hch
      simp only [DSt.nodes, hch] at hx; exact good_vr c c4 c5 x hx

theorem DSt.Clean.nodes {d : DS V X R} {s : DSt V X} (hc : s.Clean d) : ∀ x ∈ s.nodes, Fresh d x.deps := by
  intro x hx
  match s, hc with
  | .use (some a), hc => exact cleanL_nodes _ hc.1 x hx
  | .att a, hc =>
    cases hch : a.child with
    | none => simp [DSt.nodes, hch] at hx
    | some c => simp only [DSt.nodes, hch] at hx; exact clean_nodes _ (hc.2.2 c hch) x hx

theorem flush_kept (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), Ready g h p → (p.flush g h n).2 = .settled →
    ∀ (j : Nat) (d : Dir V X) (s : DSt V X), p.dirs[j]? = some (d, s) → ∃ s', (p.flush g h n).1.dirs[j]? = some (d, s') ∧
      ∀ x ∈ s.nodes, Persists (since p.m (p.flush g h n).1.m) s'.nodes x
  | 0, p, _, hs => by simp [Page.flush] at hs
  | n + 1, p, hp, hs => by
    intro j d s hj
    obtain ⟨hx, hend⟩ := flush_settled_step h hs
    have r1 := pstep_round h hg p hp.good hp.alive
    have hf : (p.flush g h (n + 1)).2.Fine := fun x hx => by rw [hs] at hx; cases hx
    obtain ⟨_, _, r3, r4⟩ := flush_first h hg n p hp hf
    obtain ⟨r, v1, v2, v3, x1, x3, x5, x2, x4, x6⟩ := round_mems h hg hp.good hx hj
    have hr : ∀ x ∈ s.nodes, Persists (since p.m (p.round g h).m) (p.st3 g h j d s).nodes x := by
      intro x hx
      rw [r.whole, r.a.whole, r.b.whole, r.c.whole]
      rcases stepA_kept h hg _ _ _ _ _ r.a.inv r.a.good x2 x hx with k | k | ⟨y, hy, y1, y2⟩
      · exact Or.inl k.right.left.left.left
      · exact Or.inr (Or.inl k.right.left.left.left)
      · rcases stepB_kept h hg p.el _ _ _ _ r.b.inv r.b.good y hy with k | k | ⟨z, hz, z1, z2⟩
        · rw [y1] at k; exact Or.inl k.right.left.right.left
        · rw [y1] at k; exact Or.inr (Or.inl k.right.left.right.left)
        · rcases stepC_kept h hg _ _ _ _ _ r.c.inv r.c.good z hz with k | k | ⟨w, hw, w1, w2⟩
          · rw [z1, y1] at k; exact Or.inl k.right.left.right
          · rw [z1, y1] at k; exact Or.inr (Or.inl k.right.left.right)
          · exact Or.inr (Or.inr ⟨w, hw, by rw [w1, z1, y1], by rw [w2, z2, y2]⟩)
    rcases hend with he | ⟨he, hs'⟩
    · rw [he]; exact ⟨_, r.out, hr⟩
    · obtain ⟨s', b1, b2⟩ := flush_kept hg n _ ⟨r1.good, hp.alive, hx⟩ hs' j d _ r.out
      rw [he] at r3 ⊢
      refine ⟨s', b1, fun x hx => ?_⟩
      rw [since_trans r1.step r3.step]
      rcases hr x hx with k | k | ⟨y, hy, y1, y2⟩
      · exact Or.inl k.left
      · exact Or.inr (Or.inl k.left)
      · rcases b2 y hy with k | k | ⟨z, hz, z1, z2⟩
        · rw [y1] at k; exact Or.inl k.right
        · rw [y1] at k; exact Or.inr (Or.inl k.right)
        · exact Or.inr (Or.inr ⟨z, hz, z1.trans y1, z2.trans y2⟩)

/-- **The effects that the code of a directive creates with `$effect`, for any signal** (`s.nodes`: those of
  an action and of its `update`, or the effect of an attachment and those that it created): when a flush
  ends normally and a signal that the last run of such an effect read has another value than the
  one that was read, the effect has run again, or has been destroyed because the run that created it
  was replaced. -/
theorem effects_settled (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {d : Dir V X} {s : DSt V X}
    (hj : p.dirs[j]? = some (d, s)) {n : Nat} (hs : (p.flush g h n).2 = .settled) :
    ∀ x ∈ s.nodes, Differs g (p.flush g h n).1.m.ds x.deps →
      Ran x.id (since p.m (p.flush g h n).1.m) ∨ Killed x.id (since p.m (p.flush g h n).1.m) := by
  intro x hx hd
  have hr := (hp.good.2 j _ _ hj).nodes h x hx
  have t := (flush_ok h hg n p hp.good hp.alive hp.exc).1
  obtain ⟨s', b1, b2⟩ := flush_kept h hg n p hp hs j d s hj
  rcases b2 x hx with k | k | ⟨y, hy, _, y2⟩
  · exact Or.inl k
  · exact Or.inr k
  · have := (flush_settled h hg n p hp hs j d s' b1).nodes y hy
    rw [y2] at this
    exact absurd hd (this.not_differs hg t.good.1 (hr.step t.step.vs))

end SvelteReactivity.Pkg14ElementDirectives06
