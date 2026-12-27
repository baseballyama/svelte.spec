/-
  Annex D.1, package 21-stdlib-motion-14: what a flush does to an applied attachment
  `fromAction(action, fn)`: when its render effect runs again, when the attachment is cleaned up, and
  when nothing happens (sec-fromaction, sec-isdirty, sec-processbatch, sec-flush).
-/
import SvelteReactivity.Pkg21StdlibMotion14Live

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg21StdlibMotion14

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg14ElementDirectives06
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (E : Env V X)

/-! ### Phases -/

/-- Phase 1, for an attach tag with an attachment: the expression throws, or it leaves the attachment as it
  is, or the attachment is cleaned up. -/
theorem stepA_cases (e : Code V X) (t : Tag V X) (w : W V X R) {k : Kid V X} (hk : t.kid = some k) :
    ((∃ x, (stepA g E e t w).2.m.exc = some x) ∧ (stepA g E e t w).1.kid = some k ∧ own (stepA g E e t w).2.log = own w.log) ∨
    ((stepA g E e t w).1.kid = some k ∧ (stepA g E e t w).1.cur = t.cur ∧ own (stepA g E e t w).2.log = own w.log) ∨
    ∃ c r, Ending E k.destroy c ∧ own (stepA g E e t w).2.log = own w.log ++ (c ++ r) := by
  have key : ∀ w' : W V X R, own w'.log = own w.log →
      ((∃ x, (evalTag g E e t w').2.m.exc = some x) ∧ (evalTag g E e t w').1.kid = some k ∧ own (evalTag g E e t w').2.log = own w.log) ∨
      ((evalTag g E e t w').1.kid = some k ∧ (evalTag g E e t w').1.cur = t.cur ∧ own (evalTag g E e t w').2.log = own w.log) ∨
      ∃ c r, Ending E k.destroy c ∧ own (evalTag g E e t w').2.log = own w.log ++ (c ++ r) := by
    intro w' hw
    rcases evalTag_spec g E e t w' with ⟨h0, h1, h2, h3⟩ | ⟨f, _, ⟨_, h1, h2, h3⟩ | ⟨_, _, c, h1, _, h3⟩⟩
    · exact Or.inl ⟨h0, h2.trans hk, h1.trans hw⟩
    · exact Or.inr (Or.inl ⟨h2.trans hk, h3, h1.trans hw⟩)
    · rcases h3 with ⟨_, _, h5⟩ | ⟨_, k', _, _, h6⟩
      · exact Or.inr (Or.inr ⟨c, [], h1 k hk, by rw [h5, hw, List.append_nil]⟩)
      · exact Or.inr (Or.inr ⟨c, [.new f], h1 k hk, by rw [h6, hw]⟩)
  unfold stepA
  split
  · exact Or.inr (Or.inl ⟨hk, rfl, rfl⟩)
  · split
    · exact key w rfl
    · dsimp only; split
      · exact key _ rfl
      · exact Or.inr (Or.inl ⟨hk, rfl, rfl⟩)

/-- Phase 2 for an attachment with a render effect: it runs again exactly if one of its dependencies has
  changed. -/
theorem stepB_cases (hg : g.Acyclic) (t : Tag V X) (w : W V X R) (hi : Inv g w.m.ds) (hx : w.m.exc = none)
    {a : V} {fn : Option V} {ap : Ap V X} {u : Upd V X} (hk : t.kid = some (.conv a fn (some ap))) (hu : ap.upd = some u) :
    (∃ r, Rerun E fn u.f r ∧ own (stepB g E t w).2.log = own w.log ++ r) ∨
    ((stepB g E t w).1 = t ∧ own (stepB g E t w).2.log = own w.log ∧ (stepB g E t w).2.m.exc = none ∧ Fresh (stepB g E t w).2.m.ds u.deps) := by
  unfold stepB
  simp only [hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hk, hu]
  split
  · obtain ⟨_, r, h1, h2⟩ := rerun_spec g E fn u (w.bring (stale g u.deps w.m.ds).2)
    exact Or.inl ⟨r, h2, h1⟩
  · rename_i hst
    exact Or.inr ⟨rfl, rfl, hx, (stale_ok hg u.deps w.m.ds hi).2.2.2 (by simpa using hst)⟩

/-- An applied attachment after steps that neither cleaned it up nor ran its render effect: the same
  functions and dependencies. -/
def SameAp (ap ap' : Ap V X) : Prop :=
  ap'.deps = ap.deps ∧ ap'.destroy = ap.destroy ∧ ap'.upd.map (fun u => (u.f, u.deps)) = ap.upd.map (fun u => (u.f, u.deps))

theorem SameAp.refl (ap : Ap V X) : SameAp ap ap := ⟨rfl, rfl, rfl⟩
theorem SameAp.trans {a b c : Ap V X} (h1 : SameAp a b) (h2 : SameAp b c) : SameAp a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem SameAp.upd {ap ap' : Ap V X} {u : Upd V X} (h : SameAp ap ap') (hu : ap.upd = some u) :
    ∃ u', ap'.upd = some u' ∧ u'.f = u.f ∧ u'.deps = u.deps := by
  have h3 := h.2.2
  rw [hu] at h3
  cases h' : ap'.upd with
  | none => rw [h'] at h3; cases h3
  | some u' =>
    rw [h'] at h3
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h3
    exact ⟨u', rfl, h3.1, h3.2⟩

/-- Phase 3 for an applied attachment: only the effects below it may run. -/
theorem stepC_cases (t : Tag V X) (w : W V X R) {a : V} {fn : Option V} {ap : Ap V X}
    (hk : t.kid = some (.conv a fn (some ap))) (hd : ap.deps = []) :
    own (stepC g E t w).2.log = own w.log ∧ (stepC g E t w).1.ran = t.ran ∧ (stepC g E t w).1.deps = t.deps ∧ (stepC g E t w).1.cur = t.cur ∧
      ∃ ap', (stepC g E t w).1.kid = some (.conv a fn (some ap')) ∧ SameAp ap ap' := by
  unfold stepC
  split
  · exact ⟨rfl, rfl, rfl, rfl, ap, hk, .refl _⟩
  · have hst : stale g ap.deps w.m.ds = (false, w.m.ds) := by rw [hd]; rfl
    simp only [hk, hst, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h1, h2, h3, h4⟩ := visitAp_spec g E ap (w.bring w.m.ds)
    exact ⟨h1, trivial, trivial, trivial, _, rfl, h2, h4, h3⟩

/-! ### Rounds -/

/-- An exception of phase 1 ends the round. -/
theorem round_exc (p : Page V X R) {x : X} (hx : (stepA g E p.expr p.t p.w).2.m.exc = some x) :
    (p.round g E).w = (stepA g E p.expr p.t p.w).2 := by
  unfold Page.round
  dsimp only
  have hb : stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2 = stepA g E p.expr p.t p.w := by
    unfold stepB; simp [hx]
  rw [hb]
  unfold stepC; simp [hx]

/-- Phase 2 for any applied attachment: it stays, and its events are later runs of its render effect. -/
theorem stepB_keeps (t : Tag V X) (w : W V X R) {a : V} {fn : Option V} {ap : Ap V X} (hk : t.kid = some (.conv a fn (some ap))) :
    ∃ ap2, (stepB g E t w).1 = { t with kid := some (.conv a fn (some ap2)) } ∧ ap2.deps = ap.deps ∧
      ap2.upd.map Upd.f = ap.upd.map Upd.f ∧ ap2.destroy = ap.destroy ∧
      ∃ l, own (stepB g E t w).2.log = own w.log ++ l ∧ Reruns E fn (ap.upd.map Upd.f) l := by
  have hsame : t = { t with kid := some (.conv a fn (some ap)) } := by rw [← hk]
  unfold stepB
  split
  · exact ⟨ap, hsame, rfl, rfl, rfl, [], (List.append_nil _).symm, .nil _⟩
  · simp only [hk]
    cases hu : ap.upd with
    | none => exact ⟨ap, hsame, rfl, by rw [hu], rfl, [], (List.append_nil _).symm, .nil _⟩
    | some u =>
      dsimp only
      split
      · obtain ⟨k1, r, k2, k3⟩ := rerun_spec g E fn u (w.bring (stale g u.deps w.m.ds).2)
        exact ⟨_, rfl, rfl, by simp [k1], rfl, r, k2, by have := Reruns.snoc (.nil (some u.f)) k3; simpa using this⟩
      · exact ⟨ap, hsame, rfl, by rw [hu], rfl, [], (List.append_nil _).symm, .nil _⟩

/-- A round for an attachment with a render effect, in which the attachment expression does not throw: the
  attachment is cleaned up; or its render effect runs; or no signal that it has recorded has another
  version, and the attachment stays as it is. -/
theorem round_cases (hg : g.Acyclic) (p : Page V X R) (hp : p.Good g E)
    {a : V} {fn : Option V} {ap : Ap V X} {u : Upd V X} (hk : p.t.kid = some (.conv a fn (some ap))) (hu : ap.upd = some u)
    (hx : (stepA g E p.expr p.t p.w).2.m.exc = none) :
    (∃ c l, Ending E ap.destroy c ∧ own (p.round g E).w.log = own p.w.log ++ (c ++ l)) ∨
    (∃ r, Rerun E fn u.f r ∧ own (p.round g E).w.log = own p.w.log ++ r) ∨
    (own (p.round g E).w.log = own p.w.log ∧ (∀ x ∈ u.deps, p.w.m.ds.curVer x.sig = x.ver) ∧
      (∃ ap', (p.round g E).t.kid = some (.conv a fn (some ap')) ∧ SameAp ap ap') ∧
      ((p.round g E).w.m.runs = p.w.m.runs → Fresh (p.round g E).w.m.ds u.deps)) := by
  have a1 := stepA_ok E hg p.expr p.t p.w hp.1 hp.2
  have b1 := stepB_ok E hg _ _ a1.st.inv a1.good
  have c1 := stepC_ok E hg _ _ b1.st.inv b1.good
  obtain ⟨hd, _, hv⟩ := hp.2.2.1 _ hk
  obtain ⟨hv, _, _⟩ := hv u hu
  rcases stepA_cases E p.expr p.t p.w hk with ⟨⟨x, h⟩, _⟩ | ⟨h1, _, h3⟩ | ⟨c, r, h1, h2⟩
  · rw [hx] at h; cases h
  · have hC : ∀ q, stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2 = q →
        ∀ ap2, q.1.kid = some (.conv a fn (some ap2)) → ap2.deps = [] → own (p.round g E).w.log = own q.2.log := by
      intro q hq ap2 h h'
      unfold Page.round
      dsimp only
      rw [hq]
      exact (stepC_cases E q.1 q.2 h h').1
    rcases stepB_cases E hg _ _ a1.st.inv hx h1 hu with ⟨r, k1, k2⟩ | ⟨k1, k2, k3, k4⟩
    · -- the render effect ran
      have hkB : ∃ ap2, (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).1.kid = some (.conv a fn (some ap2)) := by
        unfold stepB
        simp only [hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, h1, hu]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨_, h1⟩
      obtain ⟨ap2, hkB⟩ := hkB
      have := (b1.good.2.1 _ hkB).1
      exact Or.inr (Or.inl ⟨r, k1, by rw [hC _ rfl ap2 hkB this, k2, h3]⟩)
    · -- it did not
      have hkB := (congrArg Tag.kid k1).trans h1
      refine Or.inr (Or.inr ⟨by rw [hC _ rfl ap hkB hd, k2, h3], fun x hx' => ?_, ?_, fun hr => ?_⟩)
      · by_cases he : p.w.m.ds.curVer x.sig = x.ver
        · exact he
        · exact absurd (k4 x hx').2 (moved_step (a1.st.trans b1.st).vs (hv x hx').1 he)
      · exact (stepC_cases E _ _ hkB hd).2.2.2.2
      · have r1 := a1.st.runs
        have r2 := b1.st.runs
        have r3 := c1.st.runs
        have hr : (stepC g E (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).1
          (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).2).2.m.runs = p.w.m.runs := hr
        exact k4.frame (c1.quiet (by omega)).2
  · refine Or.inl ⟨c, ?_⟩
    obtain ⟨l, hl⟩ := (b1.st.trans c1.st).own
    exact ⟨r ++ l, h1, by rw [show own (p.round g E).w.log = _ from hl, h2]; simp⟩

/-! ### Flushes -/

theorem flush_succ (n : Nat) (p : Page V X R) : p.flush g E (n + 1) =
    match (p.round g E).w.m.exc with
    | some x => ((p.round g E).fail g E x, .failed x)
    | none => if (p.round g E).w.m.runs = p.w.m.runs then (p.round g E, .settled) else (p.round g E).flush g E n := by
  conv => lhs; unfold Page.flush
  rfl

/-- The events of a flush begin with those of its first round. -/
theorem flush_own (hg : g.Acyclic) (n : Nat) (p : Page V X R) (hp : p.Good g E) :
    ∃ l, own (p.flush g E (n + 1)).1.w.log = own (p.round g E).w.log ++ l := by
  have r := round_ok E hg p hp
  rw [flush_succ]
  split
  · exact (fail_ok E hg _ _ r.good).1.st.own
  · rename_i hx
    split
    · exact ⟨[], (List.append_nil _).symm⟩
    · exact (flush_ok E hg n _ r.good hx).1.st.own

theorem flush_settled_step {n : Nat} {p : Page V X R} (hs : (p.flush g E (n + 1)).2 = .settled) :
    (p.round g E).w.m.exc = none ∧ (((p.flush g E (n + 1)).1 = p.round g E ∧ (p.round g E).w.m.runs = p.w.m.runs) ∨
      ((p.flush g E (n + 1)).1 = ((p.round g E).flush g E n).1 ∧ ((p.round g E).flush g E n).2 = .settled)) := by
  rw [flush_succ] at hs ⊢
  split at hs
  · cases hs
  · rename_i hx
    simp only [hx]
    refine ⟨trivial, ?_⟩
    split at hs
    · rename_i hr; exact Or.inl (by rw [ite_eq_left hr]; exact ⟨rfl, hr⟩)
    · rename_i hr; exact Or.inr ⟨by rw [ite_eq_right hr], hs⟩

/-- **A flush that settles**: the attachment was cleaned up, or its render effect ran, as the first thing that
  happened to it, or the render effect is not dirty at the end. -/
theorem flush_cases (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), p.Good g E → (p.flush g E n).2 = .settled →
    ∀ (a : V) (fn : Option V) (ap : Ap V X) (u : Upd V X), p.t.kid = some (.conv a fn (some ap)) → ap.upd = some u →
    (∃ c l, Ending E ap.destroy c ∧ own (p.flush g E n).1.w.log = own p.w.log ++ (c ++ l)) ∨
    (∃ r l, Rerun E fn u.f r ∧ own (p.flush g E n).1.w.log = own p.w.log ++ (r ++ l)) ∨
    Fresh (p.flush g E n).1.w.m.ds u.deps
  | 0, _, _, hs => by cases hs
  | n + 1, p, hp, hs => by
    intro a fn ap u hk hu
    obtain ⟨hx, hend⟩ := flush_settled_step E hs
    have hx' : (stepA g E p.expr p.t p.w).2.m.exc = none := by
      cases h : (stepA g E p.expr p.t p.w).2.m.exc with
      | none => rfl
      | some x => rw [round_exc E p h, h] at hx; cases hx
    obtain ⟨l, hl⟩ := flush_own E hg n p hp
    rcases round_cases E hg p hp hk hu hx' with ⟨c, l', h1, h2⟩ | ⟨r, h1, h2⟩ | ⟨h1, _, ⟨ap', h2, h3⟩, h4⟩
    · exact Or.inl ⟨c, l' ++ l, h1, by rw [hl, h2]; simp⟩
    · exact Or.inr (Or.inl ⟨r, l, h1, by rw [hl, h2]; simp⟩)
    · rcases hend with ⟨he, hr⟩ | ⟨he, hs'⟩
      · exact Or.inr (Or.inr (by rw [he]; exact h4 hr))
      · obtain ⟨u', k1, k2, k3⟩ := h3.upd hu
        have ih := flush_cases hg n _ (round_ok E hg p hp).good hs' a fn ap' u' h2 k1
        rw [k2, k3, h3.2.1, h1, ← he] at ih
        exact ih

/-! ### Nothing that the expression reads has changed -/

theorem Reruns.append {fn : Option V} {u : Option V} {a b : List (CEv V X)} (h1 : Reruns E fn u a) (h2 : Reruns E fn u b) :
    Reruns E fn u (a ++ b) := by
  induction h2 with
  | nil _ => rw [List.append_nil]; exact h1
  | snoc _ hr ih => rw [← List.append_assoc]; exact .snoc (ih h1) hr

/-- The attachment of `p` is applied, is still the one of `q`, with the same action, `update` and `destroy`,
  and its events since are later runs of its render effect. -/
def Stays (E : Env V X) (p q : Page V X R) : Prop :=
  q.t.ran = p.t.ran ∧ q.t.deps = p.t.deps ∧ q.t.cur = p.t.cur ∧ ∃ a fn ap ap', p.t.kid = some (.conv a fn (some ap)) ∧
    q.t.kid = some (.conv a fn (some ap')) ∧ ap'.upd.map Upd.f = ap.upd.map Upd.f ∧ ap'.destroy = ap.destroy ∧
    ∃ l, own q.w.log = own p.w.log ++ l ∧ Reruns E fn (ap.upd.map Upd.f) l

theorem Stays.trans {p q r : Page V X R} (h1 : Stays E p q) (h2 : Stays E q r) : Stays E p r := by
  obtain ⟨a1, a2, a3, a, fn, ap, ap', a4, a5, a6, a7, l, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, a', fn', ap1, ap'', b4, b5, b6, b7, l', b8, b9⟩ := h2
  rw [a5] at b4
  cases b4
  rw [a6] at b9
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, a, fn, ap, ap'', a4, b5, b6.trans a6, b7.trans a7, l ++ l', by rw [b8, a8, List.append_assoc], a9.append E b9⟩

/-- Whether the action of the current attachment has been called: the user effect has run. -/
def Tag.Applied (t : Tag V X) : Prop := ∃ a fn ap, t.kid = some (.conv a fn (some ap))

theorem Stays.applied {p q : Page V X R} (h : Stays E p q) : q.t.Applied := by
  obtain ⟨_, _, _, a, fn, _, ap', _, h5, _⟩ := h
  exact ⟨a, fn, ap', h5⟩

theorem Stays.here {p q : Page V X R} (hk : p.t.Applied) (ht : q.t = p.t) (hl : own q.w.log = own p.w.log) : Stays E p q := by
  obtain ⟨a, fn, ap, hk⟩ := hk
  exact ⟨by rw [ht], by rw [ht], by rw [ht], a, fn, ap, ap, hk, by rw [ht]; exact hk, rfl, rfl, [], by rw [hl, List.append_nil], .nil _⟩

/-- Phase 1 does not evaluate the expression if, in a later state, no signal that it read has another
  version. -/
theorem stepA_calm (hg : g.Acyclic) (e : Code V X) (t : Tag V X) (w : W V X R) (hi : Inv g w.m.ds) (ht : t.Good g E w.m.ds w.m.next)
    (hr : t.ran = true) {d : DS V X R} (hv : VerStep (stepA g E e t w).2.m.ds d) (hs : Same d t.deps) :
    (stepA g E e t w).1 = t ∧ own (stepA g E e t w).2.log = own w.log := by
  have q := stale_quiet E hg hi ht t.deps
  unfold stepA at hv ⊢
  split at hv
  · rename_i h; rw [ite_eq_left h]; exact ⟨rfl, rfl⟩
  · rename_i h
    rw [ite_eq_right h]
    simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv ⊢
    have hvs : VerStep (stale g t.deps w.m.ds).2 d := by
      split at hv
      · exact (evalTag_ok E hg e t (w.bring (stale g t.deps w.m.ds).2) q.st.inv q.good).1.vs.trans hv
      · exact hv
    rw [stale_later hg t.deps w.m.ds d hi ht.1 hvs hs]
    exact ⟨rfl, rfl⟩

theorem round_calm (hg : g.Acyclic) (p : Page V X R) (hp : p.Good g E) (hr : p.t.ran = true) (hk : p.t.Applied)
    {d : DS V X R} (hv : VerStep (p.round g E).w.m.ds d) (hs : Same d p.t.deps) : Stays E p (p.round g E) := by
  have a1 := stepA_ok E hg p.expr p.t p.w hp.1 hp.2
  have b1 := stepB_ok E hg _ _ a1.st.inv a1.good
  have c1 := stepC_ok E hg _ _ b1.st.inv b1.good
  obtain ⟨h1, h2⟩ := stepA_calm E hg p.expr p.t p.w hp.1 hp.2 hr ((b1.st.trans c1.st).vs.trans hv) hs
  obtain ⟨a, fn, ap, hk⟩ := hk
  have hd := (hp.2.2.1 _ hk).1
  obtain ⟨ap2, k1, k2, k3, k4, l, k5, k6⟩ := stepB_keeps E p.t (stepA g E p.expr p.t p.w).2 hk
  have hkB : (stepB g E p.t (stepA g E p.expr p.t p.w).2).1.kid = some (.conv a fn (some ap2)) := by rw [k1]
  obtain ⟨c2, c3, c4, c5, ap3, c6, c7⟩ := stepC_cases (g := g) E _ (stepB g E p.t (stepA g E p.expr p.t p.w).2).2 hkB (k2.trans hd)
  have e1 : (p.round g E).t = (stepC g E (stepB g E p.t (stepA g E p.expr p.t p.w).2).1 (stepB g E p.t (stepA g E p.expr p.t p.w).2).2).1 := by
    unfold Page.round; dsimp only; rw [h1]
  have e2 : (p.round g E).w = (stepC g E (stepB g E p.t (stepA g E p.expr p.t p.w).2).1 (stepB g E p.t (stepA g E p.expr p.t p.w).2).2).2 := by
    unfold Page.round; dsimp only; rw [h1]
  refine ⟨by rw [e1, c3, k1], by rw [e1, c4, k1], by rw [e1, c5, k1], a, fn, ap, ap3, hk, by rw [e1]; exact c6, ?_, c7.2.1.trans k4, l, by rw [e2, c2, k5, h2], k6⟩
  have := congrArg (Option.map Prod.fst) c7.2.2
  rw [Option.map_map, Option.map_map] at this
  exact this.trans k3

theorem flush_calm (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), p.Good g E → p.t.ran = true → p.t.Applied → p.alive = true →
    (p.flush g E n).1.alive = true → ∀ d, VerStep (p.flush g E n).1.w.m.ds d → Same d p.t.deps → Stays E p (p.flush g E n).1
  | 0, _, _, _, hk, _, _ => fun _ _ _ => .here E hk rfl rfl
  | n + 1, p, hp, hr, hk, ha, ha' => by
    intro d hv hs
    have r := round_ok E hg p hp
    rw [flush_succ] at ha' hv ⊢
    split at hv
    · rename_i x hx
      simp only [hx] at ha' ⊢
      have s := round_calm E hg p hp hr hk ((fail_ok E hg x _ r.good).1.st.vs.trans hv) hs
      refine s.trans E ?_
      unfold Page.fail at ha' ⊢
      dsimp only at ha' ⊢
      split at ha'
      · have : (p.round g E).alive = true := ha
        unfold Page.remove at ha'
        simp [this] at ha'
      · rename_i hb
        rw [ite_eq_right hb]
        exact .here E (s.applied E) rfl (by rw [own_push]; simp [CEv.own])
    · rename_i hx
      simp only [hx] at ha' ⊢
      split at hv
      · rename_i h; rw [ite_eq_left h]
        exact round_calm E hg p hp hr hk hv hs
      · rename_i h
        rw [ite_eq_right h] at ha' ⊢
        have s := round_calm E hg p hp hr hk ((flush_ok E hg n _ r.good hx).1.st.vs.trans hv) hs
        exact s.trans E (flush_calm hg n _ r.good (s.1.trans hr) (s.applied E) ha ha' d hv (by rw [s.2.1]; exact hs))

theorem step_dead (p : Page V X R) (o : Op V X) (h : p.alive = false) : (p.step g E o).alive = false := by
  cases o with
  | handler c => unfold Page.step; dsimp only; split <;> exact h
  | flush n => unfold Page.step; simp [h]
  | remove => unfold Page.step Page.remove; simp [h]

theorem runOps_dead : ∀ (ops : List (Op V X)) (p : Page V X R), p.alive = false → (p.runOps g E ops).alive = false
  | [], _, h => h
  | o :: ops, p, h => runOps_dead ops _ (step_dead E p o h)

theorem step_calm (hg : g.Acyclic) (p : Page V X R) (o : Op V X) (hp : p.Good g E) (hr : p.t.ran = true) (hk : p.t.Applied)
    (ha : p.alive = true) (ha' : (p.step g E o).alive = true) {d : DS V X R} (hv : VerStep (p.step g E o).w.m.ds d) (hs : Same d p.t.deps) :
    Stays E p (p.step g E o) := by
  cases o with
  | handler c =>
    refine .here E hk ?_ ?_
    · unfold Page.step; dsimp only; split <;> rfl
    · unfold Page.step; dsimp only; split
      · rw [own_push, own_on]; simp [CEv.own]
      · exact own_on _ _
  | flush n =>
    unfold Page.step at ha' hv ⊢
    simp only [ha, ↓reduceIte] at ha' hv ⊢
    exact flush_calm E hg n p hp hr hk ha ha' d hv hs
  | remove => unfold Page.step Page.remove at ha'; simp [ha] at ha'

theorem runOps_calm (hg : g.Acyclic) : ∀ (ops : List (Op V X)) (p : Page V X R), p.Good g E → p.w.m.exc = none → p.t.ran = true → p.t.Applied →
    p.alive = true → (p.runOps g E ops).alive = true → Same (p.runOps g E ops).w.m.ds p.t.deps → Stays E p (p.runOps g E ops)
  | [], _, _, _, _, hk, _, _, _ => .here E hk rfl rfl
  | o :: ops, p, hp, hx, hr, hk, ha, ha', hs => by
    obtain ⟨s1, s2⟩ := step_ok E hg p o hp hx
    have ha1 : (p.step g E o).alive = true := by
      cases h : (p.step g E o).alive with
      | true => rfl
      | false => exact absurd ha' (by rw [show (p.runOps g E (o :: ops)) = (p.step g E o).runOps g E ops from rfl, runOps_dead E ops _ h]; simp)
    have h := step_calm E hg p o hp hr hk ha ha1 (runOps_ok E hg ops _ s1.good s2).1.st.vs hs
    exact h.trans E (runOps_calm hg ops _ s1.good s2 (h.1.trans hr) (h.applied E) ha1 ha' (by rw [h.2.1]; exact hs))

/-! ### What becomes of an applied attachment -/

/-- What has happened in `q` to the attachment of `p` with the effect `ap`: it is still the attachment of the
  element, and its events since are later runs of its render effect; or after such runs it was cleaned up
  (`Ending`, with the registered `destroy`), and what follows belongs to other attachments. -/
def After (E : Env V X) (a : V) (fn : Option V) (ap : Ap V X) (p q : Page V X R) : Prop :=
  (q.alive = p.alive ∧ q.t.cur = p.t.cur ∧ (∃ ap', q.t.kid = some (.conv a fn (some ap')) ∧
      ap'.upd.map Upd.f = ap.upd.map Upd.f ∧ ap'.destroy = ap.destroy) ∧
    ∃ l, Reruns E fn (ap.upd.map Upd.f) l ∧ own q.w.log = own p.w.log ++ l) ∨
  ∃ l c l', Reruns E fn (ap.upd.map Upd.f) l ∧ Ending E ap.destroy c ∧ own q.w.log = own p.w.log ++ (l ++ (c ++ l'))

theorem After.trans {a : V} {fn : Option V} {ap : Ap V X} {p q r : Page V X R} (h1 : After E a fn ap p q)
    (h2 : ∀ ap', q.t.kid = some (.conv a fn (some ap')) → After E a fn ap' q r) (h3 : ∃ l, own r.w.log = own q.w.log ++ l) :
    After E a fn ap p r := by
  rcases h1 with ⟨a1, a2, ⟨ap', a3, a4, a5⟩, l, a6, a7⟩ | ⟨l, c, l', a1, a2, a3⟩
  · rcases h2 ap' a3 with ⟨b1, b2, ⟨ap'', b3, b4, b5⟩, l', b6, b7⟩ | ⟨l', c, l'', b1, b2, b3⟩
    · rw [a4] at b6
      exact Or.inl ⟨b1.trans a1, b2.trans a2, ⟨ap'', b3, b4.trans a4, b5.trans a5⟩, l ++ l', a6.append E b6, by rw [b7, a7, List.append_assoc]⟩
    · rw [a4] at b1
      rw [a5] at b2
      exact Or.inr ⟨l ++ l', c, l'', a6.append E b1, b2, by rw [b3, a7]; simp⟩
  · obtain ⟨t, h3⟩ := h3
    exact Or.inr ⟨l, c, l' ++ t, a1, a2, by rw [h3, a3]; simp⟩

theorem After.here {a : V} {fn : Option V} {ap : Ap V X} {p q : Page V X R} (hk : p.t.kid = some (.conv a fn (some ap)))
    (ha : q.alive = p.alive) (ht : q.t = p.t) (hl : own q.w.log = own p.w.log) : After E a fn ap p q :=
  Or.inl ⟨ha, by rw [ht], ⟨ap, by rw [ht]; exact hk, rfl, rfl⟩, [], .nil _, by rw [hl, List.append_nil]⟩

theorem round_after (hg : g.Acyclic) (p : Page V X R) (hp : p.Good g E) {a : V} {fn : Option V} {ap : Ap V X}
    (hk : p.t.kid = some (.conv a fn (some ap))) : After E a fn ap p (p.round g E) := by
  have a1 := stepA_ok E hg p.expr p.t p.w hp.1 hp.2
  have b1 := stepB_ok E hg _ _ a1.st.inv a1.good
  have c1 := stepC_ok E hg _ _ b1.st.inv b1.good
  have hd := (hp.2.2.1 _ hk).1
  have keep : (stepA g E p.expr p.t p.w).1.kid = some (.conv a fn (some ap)) → (stepA g E p.expr p.t p.w).1.cur = p.t.cur →
      own (stepA g E p.expr p.t p.w).2.log = own p.w.log → After E a fn ap p (p.round g E) := by
    intro h1 h2 h3
    obtain ⟨ap2, k1, k2, k3, k4, l, k5, k6⟩ := stepB_keeps (g := g) E _ (stepA g E p.expr p.t p.w).2 h1
    have hkB : (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).1.kid = some (.conv a fn (some ap2)) := by rw [k1]
    obtain ⟨c2, _, _, c5, ap3, c6, c7⟩ := stepC_cases (g := g) E _ (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).2 hkB (k2.trans hd)
    have hf := congrArg (Option.map Prod.fst) c7.2.2
    rw [Option.map_map, Option.map_map] at hf
    exact Or.inl ⟨rfl, c5.trans (by rw [k1]; exact h2), ⟨ap3, c6, hf.trans k3, c7.2.1.trans k4⟩, l, k6, c2.trans (by rw [k5, h3])⟩
  rcases stepA_cases E p.expr p.t p.w hk with ⟨⟨x, hx⟩, h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨c, r, h1, h2⟩
  · refine keep h1 ?_ h2
    -- an exception of the expression leaves `current`
    have : ∀ w', (evalTag g E p.expr p.t w').1.kid = some (.conv a fn (some ap)) →
        own (evalTag g E p.expr p.t w').2.log = own w'.log → (evalTag g E p.expr p.t w').1.cur = p.t.cur := by
      intro w' _ hl
      rcases evalTag_spec g E p.expr p.t w' with ⟨_, _, _, h⟩ | ⟨f, _, ⟨_, _, _, h⟩ | ⟨_, _, c, hc, _, h⟩⟩
      · exact h
      · exact h
      · exfalso
        have hc := hc _ hk
        have hne : c ≠ [] := by
          intro h0; subst h0
          revert hc
          unfold Ending
          split
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
          · intro h; cases h
        rcases h with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩
        · rw [h] at hl
          exact hne (List.append_right_eq_self.mp hl)
        · rw [h] at hl
          exact hne (List.append_eq_nil_iff.mp (List.append_right_eq_self.mp hl)).1
    unfold stepA at h1 h2 ⊢
    split at h1
    · rename_i h; rw [ite_eq_left h]
    · rename_i h
      rw [ite_eq_right h] at h2 ⊢
      split at h1
      · rename_i h; rw [ite_eq_left h] at h2 ⊢; exact this _ h1 h2
      · rename_i h
        rw [ite_eq_right h] at h2 ⊢
        dsimp only at h1 h2 ⊢
        split at h1
        · rename_i h; rw [ite_eq_left h] at h2 ⊢; exact this _ h1 h2
        · rename_i h; rw [ite_eq_right h]
  · exact keep h1 h2 h3
  · obtain ⟨l, hl⟩ := (b1.st.trans c1.st).own
    exact Or.inr ⟨[], c, r ++ l, .nil _, h1, by rw [show own (p.round g E).w.log = _ from hl, h2]; simp⟩

theorem remove_after (p : Page V X R) (ha : p.alive = true) {a : V} {fn : Option V} {ap : Ap V X}
    (hk : p.t.kid = some (.conv a fn (some ap))) :
    ∃ c, Ending E ap.destroy c ∧ own (p.remove g E).w.log = own p.w.log ++ c := by
  obtain ⟨c, h1, h2⟩ := killKid_spec g E (.conv a fn (some ap)) p.w
  refine ⟨c, h2, ?_⟩
  unfold Page.remove
  rw [ite_eq_left ha, hk]
  exact h1

theorem fail_after (x : X) (p : Page V X R) (ha : p.alive = true) {a : V} {fn : Option V} {ap : Ap V X}
    (hk : p.t.kid = some (.conv a fn (some ap))) : After E a fn ap p (p.fail g E x) := by
  unfold Page.fail
  dsimp only
  split
  · obtain ⟨c, h1, h2⟩ := remove_after (g := g) E { p with w := { p.w with m := { p.w.m with exc := none } } } ha hk
    exact Or.inr ⟨[], c, [], .nil _, h1, by rw [own_push, h2]; simp [CEv.own]⟩
  · exact .here E hk rfl rfl (by rw [own_push]; simp [CEv.own])

theorem flush_after (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), p.Good g E → p.alive = true →
    ∀ (a : V) (fn : Option V) (ap : Ap V X), p.t.kid = some (.conv a fn (some ap)) → After E a fn ap p (p.flush g E n).1
  | 0, _, _, _ => fun _ _ _ hk => .here E hk rfl rfl rfl
  | n + 1, p, hp, ha => fun a fn ap hk => by
    have r := round_ok E hg p hp
    have h := round_after E hg p hp hk
    rw [flush_succ]
    split
    · exact h.trans E (fun ap' hk' => fail_after E _ (p.round g E) ha hk') (fail_ok E hg _ _ r.good).1.st.own
    · rename_i hx
      split
      · exact h
      · exact h.trans E (fun ap' hk' => flush_after hg n _ r.good ha _ _ _ hk') (flush_ok E hg n _ r.good hx).1.st.own

theorem step_after (hg : g.Acyclic) (p : Page V X R) (o : Op V X) (hp : p.Good g E) (ha : p.alive = true)
    {a : V} {fn : Option V} {ap : Ap V X} (hk : p.t.kid = some (.conv a fn (some ap))) : After E a fn ap p (p.step g E o) := by
  cases o with
  | handler c =>
    unfold Page.step; dsimp only; split
    · exact .here E hk rfl rfl (by rw [own_push, own_on]; simp [CEv.own])
    · exact .here E hk rfl rfl (own_on _ _)
  | flush n =>
    unfold Page.step
    simp only [ha, ↓reduceIte]
    exact flush_after E hg n p hp ha _ _ _ hk
  | remove =>
    obtain ⟨c, h1, h2⟩ := remove_after (g := g) E p ha hk
    exact Or.inr ⟨[], c, [], .nil _, h1, by rw [show (p.step g E .remove) = p.remove g E from rfl, h2]; simp⟩

theorem runOps_after (hg : g.Acyclic) : ∀ (ops : List (Op V X)) (p : Page V X R), p.Good g E → p.w.m.exc = none → p.alive = true →
    ∀ (a : V) (fn : Option V) (ap : Ap V X), p.t.kid = some (.conv a fn (some ap)) → After E a fn ap p (p.runOps g E ops)
  | [], _, _, _, _ => fun _ _ _ hk => .here E hk rfl rfl rfl
  | o :: ops, p, hp, hx, ha => fun a fn ap hk => by
    obtain ⟨s1, s2⟩ := step_ok E hg p o hp hx
    have h := step_after E hg p o hp ha hk
    have hl := (runOps_ok E hg ops _ s1.good s2).1.st.own
    rcases h with h | h
    · have ha' := h.1.trans ha
      exact After.trans E (Or.inl h) (fun ap' hk' => runOps_after hg ops _ s1.good s2 ha' _ _ _ hk') hl
    · obtain ⟨l, c, l', a1, a2, a3⟩ := h
      obtain ⟨t, h3⟩ := hl
      exact Or.inr ⟨l, c, l' ++ t, a1, a2, by rw [show p.runOps g E (o :: ops) = (p.step g E o).runOps g E ops from rfl, h3, a3]; simp⟩

/-! ### The first run -/

/-- After a round without an exception, the attachment has been applied. -/
theorem round_applied (p : Page V X R) (hx : (p.round g E).w.m.exc = none) (a : V) (fn : Option V) :
    (p.round g E).t.kid ≠ some (.conv a fn none) := by
  have key : ∀ (t : Tag V X) (w : W V X R), (stepC g E t w).2.m.exc = none → (stepC g E t w).1.kid ≠ some (.conv a fn none) := by
    intro t w h
    unfold stepC at h ⊢
    split
    · rename_i h'; rw [ite_eq_left h'] at h; dsimp only at h; rw [h] at h'; cases h'
    · split
      · intro h; cases h
      · dsimp only; split <;> (intro h; cases h)
      · intro h; cases h
      · rename_i h'; rw [h']; intro h; cases h
  exact key _ _ hx

/-- A flush that throws nothing has applied the attachment. -/
theorem flush_applied : ∀ (n : Nat) (p : Page V X R), (∀ x, (p.flush g E (n + 1)).2 ≠ .failed x) → ∀ (a : V) (fn : Option V),
    (p.flush g E (n + 1)).1.t.kid ≠ some (.conv a fn none) := by
  intro n
  induction n with
  | zero =>
    intro p hs a fn
    rw [flush_succ] at hs ⊢
    split at hs
    · rename_i x _; exact absurd rfl (hs x)
    · rename_i hx
      split <;> exact round_applied E p hx a fn
  | succ n ih =>
    intro p hs a fn
    rw [flush_succ] at hs ⊢
    split at hs
    · rename_i x _; exact absurd rfl (hs x)
    · rename_i hx
      split
      · exact round_applied E p hx a fn
      · rename_i hr
        rw [ite_eq_right hr] at hs
        exact ih _ hs a fn

end SvelteReactivity.Pkg21StdlibMotion14
