/-
  Annex D.1, package 21-stdlib-motion-14: what holds at the end of a flush that settles, and why an
  attachment `fromAction(action, fn)` is cleaned up (sec-fromaction, sec-applyattachment, sec-flush).

  * `update_current`: the last call of `fn` has read the current values of its signals.
  * `Seen`, `seen`: `current` of the attach tag is the value of the last evaluation of the expression;
    `from_action_destroy_settled`: with current signals, also deriveds, whose sources have changed.
  * `from_action_stays`: an applied attachment stays the same one until the element is gone or the
    expression evaluates to a value that is not strictly equal; nothing else applies it again.
-/
import SvelteReactivity.Pkg21StdlibMotion14Reqs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg21StdlibMotion14

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg14ElementDirectives06
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (E : Env V X)

/-! ### The end of a flush that settles -/

theorem stepA_fresh (hg : g.Acyclic) (e : Code V X) (t : Tag V X) (w : W V X R) (hi : Inv g w.m.ds) (ht : t.Good g E w.m.ds w.m.next)
    (hx : w.m.exc = none) (hr : (stepA g E e t w).2.m.runs = w.m.runs) : Fresh (stepA g E e t w).2.m.ds t.deps := by
  unfold stepA at hr ⊢
  simp only [hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hr ⊢
  split at hr
  · have := (evalTag_ok E hg e t w hi ht).2.2.1; omega
  · rename_i h
    rw [ite_eq_right h]
    have q := stale_quiet E hg hi ht t.deps
    split at hr
    · have := (evalTag_ok E hg e t (w.bring (stale g t.deps w.m.ds).2) q.st.inv q.good).2.2.1
      rw [this] at hr
      exact absurd hr (Nat.succ_ne_self _)
    · rename_i h2
      rw [ite_eq_right h2]
      exact (stale_ok hg t.deps w.m.ds hi).2.2.2 (by simpa using h2)

/-- A round that runs nothing: no effect of the page is dirty. -/
theorem round_quiet (hg : g.Acyclic) (p : Page V X R) (hp : p.Good g E) (hx : (p.round g E).w.m.exc = none)
    (hr : (p.round g E).w.m.runs = p.w.m.runs) :
    (p.round g E).t = p.t ∧ Fresh (p.round g E).w.m.ds p.t.deps ∧
      ∀ a fn ap u, p.t.kid = some (.conv a fn (some ap)) → ap.upd = some u → Fresh (p.round g E).w.m.ds u.deps := by
  have a1 := stepA_ok E hg p.expr p.t p.w hp.1 hp.2
  have b1 := stepB_ok E hg _ _ a1.st.inv a1.good
  have c1 := stepC_ok E hg _ _ b1.st.inv b1.good
  have r1 := a1.st.runs
  have r2 := b1.st.runs
  have r3 := c1.st.runs
  have hr' : (stepC g E (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).1
    (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).2).2.m.runs = p.w.m.runs := hr
  obtain ⟨ta, fa⟩ := a1.quiet (by omega)
  obtain ⟨tb, fb⟩ := b1.quiet (by omega)
  obtain ⟨tc, fc⟩ := c1.quiet (by omega)
  have hxa : (stepA g E p.expr p.t p.w).2.m.exc = none := by
    cases h : (stepA g E p.expr p.t p.w).2.m.exc with
    | none => rfl
    | some x => rw [round_exc E p h, h] at hx; cases hx
  have hxp : p.w.m.exc = none := by
    cases h : p.w.m.exc with
    | none => rfl
    | some x =>
      have : stepA g E p.expr p.t p.w = (p.t, p.w) := by unfold stepA; simp [h]
      rw [this, h] at hxa; cases hxa
  refine ⟨tc.trans (tb.trans ta), ((stepA_fresh E hg _ _ _ hp.1 hp.2 hxp (by omega)).frame fb).frame fc, fun a fn ap u hk hu => ?_⟩
  rcases stepB_cases E hg (stepA g E p.expr p.t p.w).1 _ a1.st.inv hxa (by rw [ta]; exact hk) hu with ⟨r, k1, k2⟩ | ⟨_, _, _, k4⟩
  · exfalso
    -- a run of the render effect counts
    have hs := stale_ok hg u.deps (stepA g E p.expr p.t p.w).2.m.ds a1.st.inv
    have hb : (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).2.m.runs = (stepA g E p.expr p.t p.w).2.m.runs := by omega
    have hk' : (stepA g E p.expr p.t p.w).1.kid = some (.conv a fn (some ap)) := by rw [ta]; exact hk
    have hne : r ≠ [] := by cases k1 <;> simp
    unfold stepB at hb k2
    simp only [hxa, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hk', hu] at hb k2
    split at hb
    · have := (rerun_ok E hg fn u ((stepA g E p.expr p.t p.w).2.bring (stale g u.deps (stepA g E p.expr p.t p.w).2.m.ds).2) hs.2.2.1
        (GoodL.step hs.2.1 (Nat.le_refl _) _ ((a1.good.2.1 _ hk').2.2 u hu).2.1)).2.2.2.2
      rw [this] at hb
      exact absurd hb (Nat.succ_ne_self _)
    · rename_i h
      rw [ite_eq_right h] at k2
      exact hne (List.append_right_eq_self.mp k2.symm)
  · exact k4.frame fc

theorem flush_settled_quiet (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), p.Good g E → (p.flush g E n).2 = .settled →
    Fresh (p.flush g E n).1.w.m.ds (p.flush g E n).1.t.deps ∧
      ∀ a fn ap u, (p.flush g E n).1.t.kid = some (.conv a fn (some ap)) → ap.upd = some u → Fresh (p.flush g E n).1.w.m.ds u.deps
  | 0, _, _, hs => by cases hs
  | n + 1, p, hp, hs => by
    obtain ⟨hx, ⟨he, hr⟩ | ⟨he, hs'⟩⟩ := flush_settled_step E hs
    · obtain ⟨h1, h2, h3⟩ := round_quiet E hg p hp hx hr
      rw [he, h1]
      exact ⟨h2, h3⟩
    · rw [he]
      exact flush_settled_quiet hg n _ (round_ok E hg p hp).good hs'

/-- **lib.attachments.from-action.update**, at the end of a flush that settles, however many rounds it had and whatever
  the effects, `fn` and `update` wrote in it: every signal that the last call of `fn` read (`m0` is the
  memory in which it ran) has the value that this call read. So no change is left for which `fn` and
  `update` were not called. -/
theorem update_current (hg : g.Acyclic) {p : Page V X R} (hp : Ready g E p) {n : Nat} (hs : (p.flush g E n).2 = .settled)
    {a c : V} {ap : Ap V X} {u : Upd V X} (hk : (p.flush g E n).1.t.kid = some (.conv a (some c) (some ap))) (hu : ap.upd = some u) :
    ¬ Differs g (p.flush g E n).1.w.m.ds u.deps ∧
    ∃ m0 : Mem V X R, Inv g m0.ds ∧ VerStep (exec g E.h true true (E.call c E.h.undef []) [] [] m0).m.ds (p.flush g E n).1.w.m.ds ∧
      ∀ s ∈ reads (g := g) true true (E.call c E.h.undef []) m0, ∃ x ∈ u.deps, x.sig = s ∧ (XM.get g s (p.flush g E n).1.w.m.ds).2 = x.val := by
  have f := (flush_ok E hg n p hp.good hp.exc).1.good
  obtain ⟨_, _, h⟩ := f.2.2.1 _ hk
  obtain ⟨hv, _, hc⟩ := h u hu
  have hd := Fresh.not_differs hg f.1 hv ((flush_settled_quiet E hg n p hp.good hs).2 _ _ _ _ hk hu)
  obtain ⟨m0, t, h1, h2, h3⟩ := hc c rfl
  refine ⟨hd, m0, h1, h3, fun s hs => ?_⟩
  obtain ⟨x, hx, hs⟩ := exec_reads E.h hg true (E.call c E.h.undef []) [] [] m0 h1 s hs
  have hx' : x ∈ u.deps := by rw [h2]; exact List.mem_append_left _ hx
  refine ⟨x, hx', hs, ?_⟩
  rw [← hs]
  exact Classical.byContradiction fun hne => hd ⟨x, hx', hne⟩

/-! ### The value of the attachment expression -/

/-- A run of the block effect: what it records, and its evaluation among the new events. If the attachment
  does not stay as it is, the evaluation gave a value that is not strictly equal to `current`. -/
theorem evalTag_new (hg : g.Acyclic) (e : Code V X) (t : Tag V X) (w : W V X R) (hi : Inv g w.m.ds) (ht : t.Good g E w.m.ds w.m.next) :
    (evalTag g E e t w).1.deps = (exec g E.h true false e [] [] w.tick.off).acc ∧
    VerStep (exec g E.h true false e [] [] w.tick.off).m.ds (evalTag g E e t w).2.m.ds ∧
    (∀ f, (exec g E.h true false e [] [] w.tick.off).res.toVal = .ok f →
      E.h.strictEq f (evalTag g E e t w).1.cur = true ∨ f = (evalTag g E e t w).1.cur) ∧
    (((evalTag g E e t w).1.kid = t.kid ∧ (evalTag g E e t w).1.cur = t.cur ∧ own (evalTag g E e t w).2.log = own w.log) ∨
      ∃ f l, (evalTag g E e t w).2.log = w.log ++ l ∧ .expr f ∈ l ∧ E.h.strictEq f t.cur = false) := by
  have o := exec_ok E.h hg true false e [] [] w.tick.off hi
  have s1 : St g w (w.on (exec g E.h true false e [] [] w.tick.off).m) :=
    ⟨o.step.vs, o.step.inv, o.step.next, Nat.le_trans (Nat.le_succ _) o.step.runs, _, rfl⟩
  have hds : (w.on (exec g E.h true false e [] [] w.tick.off).m).m.ds = (exec g E.h true false e [] [] w.tick.off).m.ds := rfl
  have hown : own (w.on (exec g E.h true false e [] [] w.tick.off).m).log = own w.log := own_on _ _
  unfold evalTag
  dsimp only
  rw [← hds]
  generalize (w.on (exec g E.h true false e [] [] w.tick.off).m) = w1 at s1 hown ⊢
  have t1 := ht.step E s1.vs s1.next
  have rfl1 := VerStep.refl (curVer_le s1.inv)
  split
  · rename_i x hx
    exact ⟨rfl, rfl1, fun f hf => (by rw [hx] at hf; cases hf), Or.inl ⟨rfl, rfl, hown⟩⟩
  · rename_i f hf
    have hown2 : own (w1.push (.expr f)).log = own w.log := by rw [own_push, hown]; simp [CEv.own]
    have s2 := st_push (g := g) s1.inv (.expr f)
    split
    · rename_i hs
      exact ⟨rfl, rfl1, fun f' hf' => (by rw [hf] at hf'; cases hf'; exact Or.inl hs), Or.inl ⟨rfl, rfl, hown2⟩⟩
    · rename_i hs
      have hs' : E.h.strictEq f t.cur = false := by simpa using hs
      obtain ⟨l0, e0⟩ := s1.log
      have fin : ∀ w' : W V X R, St g (w1.push (.expr f)) w' → ∃ f' l, w'.log = w.log ++ l ∧ .expr f' ∈ l ∧ E.h.strictEq f' t.cur = false := by
        intro w' h
        obtain ⟨l, hl⟩ := h.log
        exact ⟨f, l0 ++ [.expr f] ++ l, by rw [hl, show (w1.push (.expr f)).log = w1.log ++ [.expr f] from rfl, e0]; simp, by simp, hs'⟩
      obtain ⟨k1, _, _⟩ := killOpt_ok E hg t (w1.push (.expr f)) s2.inv t1
      split
      · obtain ⟨n1, _, _⟩ := newKid_ok E f (killOpt g E t.kid (w1.push (.expr f))) k1.inv
        exact ⟨rfl, k1.vs.trans n1.vs, fun f' hf' => (by rw [hf] at hf'; cases hf'; exact Or.inr rfl), Or.inr (fin _ (k1.trans n1))⟩
      · exact ⟨rfl, k1.vs, fun f' hf' => (by rw [hf] at hf'; cases hf'; exact Or.inr rfl), Or.inr (fin _ k1)⟩

/-- The attach tag remembers the last evaluation of its expression `e`: it ran in the memory `m0`, the
  dependencies are what it read, and its value, unless it threw, is `current` (or strictly equal to it). -/
def Seen (g : XGraph V X R) (E : Env V X) (e : Code V X) (t : Tag V X) (d : DS V X R) : Prop :=
  t.ran = true → ∃ m0 : Mem V X R, Inv g m0.ds ∧ t.deps = (exec g E.h true false e [] [] m0).acc ∧
    VerStep (exec g E.h true false e [] [] m0).m.ds d ∧
    ∀ f, (exec g E.h true false e [] [] m0).res.toVal = .ok f → E.h.strictEq f t.cur = true ∨ f = t.cur

theorem Seen.step {e : Code V X} {t t' : Tag V X} {d d' : DS V X R} (h : Seen g E e t d) (hv : VerStep d d')
    (h1 : t'.ran = t.ran) (h2 : t'.deps = t.deps) (h3 : t'.cur = t.cur) : Seen g E e t' d' := by
  intro hr
  obtain ⟨m0, a1, a2, a3, a4⟩ := h (h1 ▸ hr)
  exact ⟨m0, a1, by rw [h2, a2], a3.trans hv, by rw [h3]; exact a4⟩

theorem stepA_seen (hg : g.Acyclic) (e : Code V X) (t : Tag V X) (w : W V X R) (hi : Inv g w.m.ds) (ht : t.Good g E w.m.ds w.m.next)
    (h : Seen g E e t w.m.ds) : Seen g E e (stepA g E e t w).1 (stepA g E e t w).2.m.ds := by
  have key : ∀ w' : W V X R, Inv g w'.m.ds → t.Good g E w'.m.ds w'.m.next → Seen g E e (evalTag g E e t w').1 (evalTag g E e t w').2.m.ds := by
    intro w' hi' ht' _
    obtain ⟨h1, h2, h3, _⟩ := evalTag_new E hg e t w' hi' ht'
    exact ⟨w'.tick.off, hi', h1, h2, h3⟩
  have q := stale_quiet E hg hi ht t.deps
  unfold stepA
  split
  · exact h
  · split
    · exact key w hi ht
    · dsimp only; split
      · exact key _ q.st.inv q.good
      · exact h.step E q.st.vs rfl rfl rfl

/-- Phases 2 and 3 do not touch the block effect. -/
theorem stepB_tag (t : Tag V X) (w : W V X R) :
    (stepB g E t w).1.ran = t.ran ∧ (stepB g E t w).1.deps = t.deps ∧ (stepB g E t w).1.cur = t.cur := by
  unfold stepB
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · split
      · dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

theorem stepC_tag (t : Tag V X) (w : W V X R) :
    (stepC g E t w).1.ran = t.ran ∧ (stepC g E t w).1.deps = t.deps ∧ (stepC g E t w).1.cur = t.cur := by
  unfold stepC
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

theorem round_seen (hg : g.Acyclic) (p : Page V X R) (hp : p.Good g E) (h : Seen g E p.expr p.t p.w.m.ds) :
    Seen g E p.expr (p.round g E).t (p.round g E).w.m.ds := by
  have a1 := stepA_ok E hg p.expr p.t p.w hp.1 hp.2
  have b1 := stepB_ok E hg _ _ a1.st.inv a1.good
  have c1 := stepC_ok E hg _ _ b1.st.inv b1.good
  obtain ⟨b2, b3, b4⟩ := stepB_tag (g := g) E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2
  obtain ⟨c2, c3, c4⟩ := stepC_tag (g := g) E (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).1
    (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).2
  exact ((stepA_seen E hg _ _ _ hp.1 hp.2 h).step E b1.st.vs b2 b3 b4).step E c1.st.vs c2 c3 c4

theorem remove_tag (p : Page V X R) : (p.remove g E).t.ran = p.t.ran ∧ (p.remove g E).t.deps = p.t.deps ∧ (p.remove g E).t.cur = p.t.cur := by
  unfold Page.remove; split <;> exact ⟨rfl, rfl, rfl⟩

theorem fail_expr (x : X) (p : Page V X R) : (p.fail g E x).expr = p.expr := by
  unfold Page.fail Page.remove; dsimp only; split
  · split <;> rfl
  · rfl

theorem fail_seen (hg : g.Acyclic) (x : X) (p : Page V X R) (hp : p.Good g E) (h : Seen g E p.expr p.t p.w.m.ds) :
    Seen g E p.expr (p.fail g E x).t (p.fail g E x).w.m.ds := by
  have f := (fail_ok E hg x p hp).1.st.vs
  have ht : (p.fail g E x).t.ran = p.t.ran ∧ (p.fail g E x).t.deps = p.t.deps ∧ (p.fail g E x).t.cur = p.t.cur := by
    unfold Page.fail; dsimp only; split
    · exact remove_tag E { p with w := { p.w with m := { p.w.m with exc := none } } }
    · exact ⟨rfl, rfl, rfl⟩
  exact h.step E f ht.1 ht.2.1 ht.2.2

theorem flush_seen (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), p.Good g E → Seen g E p.expr p.t p.w.m.ds →
    Seen g E p.expr (p.flush g E n).1.t (p.flush g E n).1.w.m.ds
  | 0, _, _, h => h
  | n + 1, p, hp, h => by
    have r := round_ok E hg p hp
    have s := round_seen E hg p hp h
    rw [flush_succ]
    split
    · exact fail_seen E hg _ (p.round g E) r.good s
    · split
      · exact s
      · exact flush_seen hg n (p.round g E) r.good s

theorem step_seen (hg : g.Acyclic) (p : Page V X R) (o : Op V X) (hp : p.Good g E) (hx : p.w.m.exc = none) (h : Seen g E p.expr p.t p.w.m.ds) :
    Seen g E p.expr (p.step g E o).t (p.step g E o).w.m.ds := by
  have s := (step_ok E hg p o hp hx).1.st.vs
  cases o with
  | handler c =>
    refine h.step E s ?_ ?_ ?_ <;> (unfold Page.step; dsimp only; split <;> rfl)
  | flush n =>
    unfold Page.step; dsimp only; split
    · exact flush_seen E hg n p hp h
    · exact h
  | remove =>
    obtain ⟨h1, h2, h3⟩ := remove_tag (g := g) E p
    exact h.step E s h1 h2 h3

theorem runOps_seen (hg : g.Acyclic) : ∀ (ops : List (Op V X)) (p : Page V X R), p.Good g E → p.w.m.exc = none → Seen g E p.expr p.t p.w.m.ds →
    Seen g E p.expr (p.runOps g E ops).t (p.runOps g E ops).w.m.ds
  | [], _, _, _, h => h
  | o :: ops, p, hp, hx, h => by
    obtain ⟨a1, a2⟩ := step_ok E hg p o hp hx
    have s := step_seen E hg p o hp hx h
    rw [← a1.expr] at s ⊢
    exact runOps_seen hg ops _ a1.good a2 s

/-- **Every page** that the mount and any operations give is `Seen`. -/
theorem seen (hg : g.Acyclic) (vals : Nat → V) (e : Code V X) (b : Bool) (ops : List (Op V X)) :
    Seen g E ((mount g E vals e b).runOps g E ops).expr ((mount g E vals e b).runOps g E ops).t ((mount g E vals e b).runOps g E ops).w.m.ds := by
  obtain ⟨m1, m2⟩ := mount_ok E hg vals e b
  rw [(runOps_ok E hg ops _ m1 m2).1.expr]
  refine runOps_seen E hg ops _ m1 m2 ?_
  have h0 : (blank (R := R) E vals e b).Good g E := ⟨init_inv g vals, vr_nil _, fun k hk => (by cases hk), fun _ => rfl⟩
  have a := stepA_ok E hg e _ _ h0.1 h0.2
  have s := stepA_seen E hg e _ _ h0.1 h0.2 (fun h => by cases h)
  unfold mount
  dsimp only
  split
  · rw [fail_expr]
    exact fail_seen E hg _ { blank (R := R) E vals e b with t := (stepA g E e (blank (R := R) E vals e b).t (blank (R := R) E vals e b).w).1, w := (stepA g E e (blank (R := R) E vals e b).t (blank (R := R) E vals e b).w).2 } ⟨a.st.inv, a.good⟩ s
  · exact s

/-- **lib.attachments.from-action.destroy**, when the value of the expression changes, by any signals, also by deriveds whose sources
  have changed, and by changes made in the flush. At the end of a flush that settles, let `m0` be the memory
  of the last evaluation of the expression: every signal that it read has the value that it read still. If
  its value `f` is not strictly equal to the value that the attachment of `p` has (an attachment is a function,
  which is strictly equal to itself), then `destroy` was called in the flush, once, without arguments, and
  that attachment is gone. -/
theorem from_action_destroy_settled (hg : g.Acyclic) {p : Page V X R} (hp : Ready g E p) (hsn : Seen g E p.expr p.t p.w.m.ds)
    {a : V} {fn : Option V} {ap : Ap V X} {d : V} (hk : p.t.kid = some (.conv a fn (some ap))) (hd : ap.destroy = some d)
    (hrefl : E.h.strictEq p.t.cur p.t.cur = true) {n : Nat} (hs : (p.flush g E n).2 = .settled) :
    ∃ m0 : Mem V X R, Inv g m0.ds ∧
      (∀ s ∈ reads (g := g) false true p.expr m0, ∃ x ∈ (p.flush g E n).1.t.deps, x.sig = s ∧ (XM.get g s (p.flush g E n).1.w.m.ds).2 = x.val) ∧
      (p.flush g E n).1.t.deps = (exec g E.h true false p.expr [] [] m0).acc ∧
      ∀ f, (exec g E.h true false p.expr [] [] m0).res.toVal = .ok f → E.h.strictEq f p.t.cur = false →
        ∃ l e l', own (p.flush g E n).1.w.log = own p.w.log ++ (l ++ .call .destroy d E.tdThis [] :: e :: .gone :: l') ∧ NoCall .destroy l ∧
          ((∃ v, e = .ret .destroy v) ∨ ∃ x, e = .threw .destroy x) := by
  have f := (flush_ok E hg n p hp.good hp.exc).1.good
  have hran : (p.flush g E n).1.t.ran = true := by
    cases n with
    | zero => cases hs
    | succ n =>
      have key : ∀ (n : Nat) (p : Page V X R), p.Good g E → p.t.ran = true → (p.flush g E n).2 = .settled → (p.flush g E n).1.t.ran = true := by
        intro n
        induction n with
        | zero => intro p _ _ h; cases h
        | succ n ih =>
          intro p hp hr hs
          have hr' : (p.round g E).t.ran = true := by
            have h1 := (stepC_tag (g := g) E (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).1
              (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).2).1
            have h2 := (stepB_tag (g := g) E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).1
            refine h1.trans (h2.trans ?_)
            have q := stale_quiet E hg hp.1 hp.2 p.t.deps
            unfold stepA
            split
            · exact hr
            · split
              · exact (evalTag_ok E hg _ _ _ hp.1 hp.2).2.2.2
              · dsimp only; split
                · exact (evalTag_ok E hg _ _ _ q.st.inv q.good).2.2.2
                · exact hr
          obtain ⟨_, ⟨he, _⟩ | ⟨he, hs'⟩⟩ := flush_settled_step E hs
          · rw [he]; exact hr'
          · rw [he]; exact ih _ (round_ok E hg p hp).good hr' hs'
      refine key _ p hp.good ?_ hs
      cases h : p.t.ran with
      | true => rfl
      | false => have := hp.good.2.2.2 h; rw [hk] at this; cases this
  obtain ⟨m0, h1, h2, _, h4⟩ := flush_seen E hg n p hp.good hsn hran
  have hnd := Fresh.not_differs hg f.1 f.2.1 (flush_settled_quiet E hg n p hp.good hs).1
  refine ⟨m0, h1, fun s hs => ?_, h2, fun v hv hne => ?_⟩
  · obtain ⟨x, hx, hs⟩ := exec_reads E.h hg false p.expr [] [] m0 h1 s hs
    rw [← h2] at hx
    refine ⟨x, hx, hs, ?_⟩
    rw [← hs]
    exact Classical.byContradiction fun hne => hnd ⟨x, hx, hne⟩
  · have hq : p.runOps g E [.flush n] = (p.flush g E n).1 := by
      show p.step g E (.flush n) = _
      unfold Page.step; dsimp only; rw [ite_eq_left hp.alive]
    have := from_action_destroy E hg hp hk hd [.flush n]
    rw [hq] at this
    rcases this with ⟨_, hc, _⟩ | h
    · exfalso
      rcases h4 v hv with h | h
      · rw [hc, hne] at h; cases h
      · rw [h, hc, hrefl] at hne; cases hne
    · exact h

/-! ### Why an attachment is cleaned up -/

/-- The element is gone, or since `p` the attachment expression evaluated to a value that is not strictly equal
  to the value `cur` (step 3.b of sec-applyattachment). -/
def Cause (E : Env V X) (cur : V) (p q : Page V X R) : Prop :=
  q.alive = false ∨ ∃ l f, q.w.log = p.w.log ++ l ∧ .expr f ∈ l ∧ E.h.strictEq f cur = false

/-- The attachment of `p` with the effect `ap` is still the one of `q`, and its events since are later runs of
  its render effect. -/
def Kept (E : Env V X) (a : V) (fn : Option V) (ap : Ap V X) (p q : Page V X R) : Prop :=
  q.t.cur = p.t.cur ∧ (∃ ap', q.t.kid = some (.conv a fn (some ap')) ∧
      ap'.upd.map Upd.f = ap.upd.map Upd.f ∧ ap'.destroy = ap.destroy) ∧
    ∃ l, Reruns E fn (ap.upd.map Upd.f) l ∧ own q.w.log = own p.w.log ++ l

theorem Kept.trans {a : V} {fn : Option V} {ap : Ap V X} {p q r : Page V X R} (h1 : Kept E a fn ap p q ∨ Cause E p.t.cur p q)
    (h2 : ∀ ap', q.t.kid = some (.conv a fn (some ap')) → Kept E a fn ap' q r ∨ Cause E q.t.cur q r)
    (h3 : ∃ l, q.w.log = p.w.log ++ l) (h4 : ∃ l, r.w.log = q.w.log ++ l) (h5 : q.alive = false → r.alive = false) :
    Kept E a fn ap p r ∨ Cause E p.t.cur p r := by
  obtain ⟨l1, h3⟩ := h3
  obtain ⟨l2, h4⟩ := h4
  rcases h1 with ⟨a1, ⟨ap', a2, a3, a4⟩, l, a5, a6⟩ | h | ⟨l, f, b1, b2, b3⟩
  · rcases h2 ap' a2 with ⟨c1, ⟨ap'', c2, c3, c4⟩, l', c5, c6⟩ | h | ⟨l', f, c1, c2, c3⟩
    · rw [a3] at c5
      exact Or.inl ⟨c1.trans a1, ⟨ap'', c2, c3.trans a3, c4.trans a4⟩, l ++ l', a5.append E c5, by rw [c6, a6, List.append_assoc]⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨l1 ++ l', f, by rw [c1, h3, List.append_assoc], List.mem_append_right _ c2, a1 ▸ c3⟩)
  · exact Or.inr (Or.inl (h5 h))
  · exact Or.inr (Or.inr ⟨l ++ l2, f, by rw [h4, b1, List.append_assoc], List.mem_append_left _ b2, b3⟩)

theorem Kept.here {a : V} {fn : Option V} {ap : Ap V X} {p q : Page V X R} (hk : p.t.kid = some (.conv a fn (some ap)))
    (ht : q.t = p.t) (hl : own q.w.log = own p.w.log) : Kept E a fn ap p q :=
  ⟨by rw [ht], ⟨ap, by rw [ht]; exact hk, rfl, rfl⟩, [], .nil _, by rw [hl, List.append_nil]⟩

theorem stepA_kept (hg : g.Acyclic) (e : Code V X) (t : Tag V X) (w : W V X R) (hi : Inv g w.m.ds) (ht : t.Good g E w.m.ds w.m.next) :
    ((stepA g E e t w).1.kid = t.kid ∧ (stepA g E e t w).1.cur = t.cur ∧ own (stepA g E e t w).2.log = own w.log) ∨
      ∃ f l, (stepA g E e t w).2.log = w.log ++ l ∧ .expr f ∈ l ∧ E.h.strictEq f t.cur = false := by
  have q := stale_quiet E hg hi ht t.deps
  unfold stepA
  split
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · split
    · exact (evalTag_new E hg e t w hi ht).2.2.2
    · dsimp only; split
      · exact (evalTag_new E hg e t _ q.st.inv q.good).2.2.2
      · exact Or.inl ⟨rfl, rfl, rfl⟩

theorem round_kept (hg : g.Acyclic) (p : Page V X R) (hp : p.Good g E) {a : V} {fn : Option V} {ap : Ap V X}
    (hk : p.t.kid = some (.conv a fn (some ap))) : Kept E a fn ap p (p.round g E) ∨ Cause E p.t.cur p (p.round g E) := by
  have a1 := stepA_ok E hg p.expr p.t p.w hp.1 hp.2
  have b1 := stepB_ok E hg _ _ a1.st.inv a1.good
  have c1 := stepC_ok E hg _ _ b1.st.inv b1.good
  have hd := (hp.2.2.1 _ hk).1
  rcases stepA_kept E hg p.expr p.t p.w hp.1 hp.2 with ⟨h1, h2, h3⟩ | ⟨f, l, h1, h2, h3⟩
  · obtain ⟨ap2, k1, k2, k3, k4, l, k5, k6⟩ := stepB_keeps (g := g) E _ (stepA g E p.expr p.t p.w).2 (h1.trans hk)
    have hkB : (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).1.kid = some (.conv a fn (some ap2)) := by rw [k1]
    obtain ⟨c2, _, _, c5, ap3, c6, c7⟩ := stepC_cases (g := g) E _ (stepB g E (stepA g E p.expr p.t p.w).1 (stepA g E p.expr p.t p.w).2).2 hkB (k2.trans hd)
    have hf := congrArg (Option.map Prod.fst) c7.2.2
    rw [Option.map_map, Option.map_map] at hf
    exact Or.inl ⟨c5.trans (by rw [k1]; exact h2), ⟨ap3, c6, hf.trans k3, c7.2.1.trans k4⟩, l, k6, c2.trans (by rw [k5, h3])⟩
  · obtain ⟨l', hl⟩ := (b1.st.trans c1.st).log
    exact Or.inr (Or.inr ⟨l ++ l', f, by rw [show (p.round g E).w.log = _ from hl, h1, List.append_assoc], List.mem_append_left _ h2, h3⟩)

theorem fail_kept (x : X) (p : Page V X R) (ha : p.alive = true) {a : V} {fn : Option V} {ap : Ap V X}
    (hk : p.t.kid = some (.conv a fn (some ap))) : Kept E a fn ap p (p.fail g E x) ∨ Cause E p.t.cur p (p.fail g E x) := by
  unfold Page.fail
  dsimp only
  split
  · exact Or.inr (Or.inl (by unfold Page.remove; simp [ha]))
  · exact Or.inl (.here E hk rfl (by rw [own_push]; simp [CEv.own]))

theorem flush_kept (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), p.Good g E → p.alive = true →
    ∀ (a : V) (fn : Option V) (ap : Ap V X), p.t.kid = some (.conv a fn (some ap)) →
      Kept E a fn ap p (p.flush g E n).1 ∨ Cause E p.t.cur p (p.flush g E n).1
  | 0, _, _, _ => fun _ _ _ hk => Or.inl (.here E hk rfl rfl)
  | n + 1, p, hp, ha => fun a fn ap hk => by
    have r := round_ok E hg p hp
    have h := round_kept E hg p hp hk
    have hal : (p.round g E).alive = true := ha
    rw [flush_succ]
    split
    · exact Kept.trans E h (fun ap' hk' => fail_kept E _ (p.round g E) ha hk') r.st.log (fail_ok E hg _ _ r.good).1.st.log
        (fun h => by rw [hal] at h; cases h)
    · rename_i hx
      split
      · exact h
      · exact Kept.trans E h (fun ap' hk' => flush_kept hg n _ r.good ha _ _ _ hk') r.st.log (flush_ok E hg n _ r.good hx).1.st.log
          (fun h => by rw [hal] at h; cases h)

theorem step_kept (hg : g.Acyclic) (p : Page V X R) (o : Op V X) (hp : p.Good g E) (ha : p.alive = true)
    {a : V} {fn : Option V} {ap : Ap V X} (hk : p.t.kid = some (.conv a fn (some ap))) :
    Kept E a fn ap p (p.step g E o) ∨ Cause E p.t.cur p (p.step g E o) := by
  cases o with
  | handler c =>
    unfold Page.step; dsimp only; split
    · exact Or.inl (.here E hk rfl (by rw [own_push, own_on]; simp [CEv.own]))
    · exact Or.inl (.here E hk rfl (own_on _ _))
  | flush n =>
    unfold Page.step
    simp only [ha, ↓reduceIte]
    exact flush_kept E hg n p hp ha _ _ _ hk
  | remove => exact Or.inr (Or.inl (by unfold Page.step Page.remove; simp [ha]))

/-- **lib.attachments.from-action.untracked**, **lib.attachments.from-action.destroy**: after any operations, whatever signals they have
  changed, an applied attachment is still the same one, with the same `update` and `destroy`, and its events
  since are later runs of its render effect (so the action was not called again, and `destroy` was not called);
  unless the element is gone, or the attachment expression has evaluated, after `p`, to a value that is not
  strictly equal to the attachment. -/
theorem from_action_stays (hg : g.Acyclic) : ∀ (ops : List (Op V X)) {p : Page V X R}, Ready g E p → ∀ {a : V} {fn : Option V} {ap : Ap V X},
    p.t.kid = some (.conv a fn (some ap)) → Kept E a fn ap p (p.runOps g E ops) ∨ Cause E p.t.cur p (p.runOps g E ops)
  | [], _, _, _, _, _, hk => Or.inl (.here E hk rfl rfl)
  | o :: ops, p, hp, a, fn, ap, hk => by
    obtain ⟨s1, s2⟩ := step_ok E hg p o hp.good hp.exc
    have h := step_kept E hg p o hp.good hp.alive hk
    have hl := (runOps_ok E hg ops _ s1.good s2).1.st.log
    cases ha : (p.step g E o).alive with
    | false => exact Or.inr (Or.inl (runOps_dead E ops _ ha))
    | true =>
      exact Kept.trans E h (fun ap' hk' => from_action_stays hg ops ⟨s1.good, ha, s2, step_hist g E p o hp.hist⟩ hk') s1.st.log hl
        (fun h => by rw [ha] at h; cases h)

/-- What `Kept` says about the calls. -/
theorem Kept.no_call {a : V} {fn : Option V} {ap : Ap V X} {p q : Page V X R} (h : Kept E a fn ap p q) :
    ∃ l, own q.w.log = own p.w.log ++ l ∧ NoCall .action l ∧ NoCall .destroy l := by
  obtain ⟨_, _, l, h1, h2⟩ := h
  exact ⟨l, h2, reruns_no E (by simp) (by simp) h1, reruns_no E (by simp) (by simp) h1⟩

end SvelteReactivity.Pkg21StdlibMotion14
