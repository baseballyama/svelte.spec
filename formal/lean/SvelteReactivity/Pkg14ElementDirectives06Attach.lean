/-
  Annex D.1, package 14-element-directives-06: the requirements of attach tags: attach.change,
  attach.tracking, attach.effect-context.

  Clause references: sec-applyattachment, sec-attach-tag-runtime.
-/
import SvelteReactivity.Pkg14ElementDirectives06Use

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (h : Host V X)

/-! ### An evaluation of the expression and a run of the attachment -/

/-- What an evaluation of the attachment expression does if no exception is thrown (step 3 of
  sec-applyattachment). The expression has the value `f`. If `f` is the value of `current`, nothing
  else happens and `child` stays. Otherwise the effects of the previous attachment are destroyed,
  with its cleanup, and a new effect, which has not run and has a new number, is created if `f` is
  truthy. -/
theorem evalAtt_cases (hg : g.Acyclic) (el i : Nat) (e : Code V X) (a : Att V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hc : ∀ c, a.child = some c → ChildOK g h el i a.cur m.ds m.next c) (hx : (evalAtt g h i el e a m).2.exc = none) :
    ∃ f, (exec g h true false e [] [] m.tick).res.toVal = .ok f ∧
      ((h.strictEq f a.cur = true ∧ (evalAtt g h i el e a m).1.cur = a.cur ∧ (evalAtt g h i el e a m).1.child = a.child ∧
          proj i (since m (evalAtt g h i el e a m).2) = [.expr i f]) ∨
       (h.strictEq f a.cur = false ∧ (evalAtt g h i el e a m).1.cur = f ∧
          proj i (since m (evalAtt g h i el e a m).2) = .expr i f :: closing i a.cur el (a.child.map Eff.vis) ∧
          (∀ c, a.child = some c → ∀ n ∈ c.ids, Killed n (since m (evalAtt g h i el e a m).2)) ∧
          ((h.truthy f = false ∧ (evalAtt g h i el e a m).1.child = none) ∨
           (h.truthy f = true ∧ ∃ n, (evalAtt g h i el e a m).1.child = some (.mk n (.attach i f el) (h.attach f el) false [] none []) ∧
              ∀ c, a.child = some c → c.id < n)))) := by
  have s0 : Step g Ev.isPrint m m.tick := Step.same hi rfl (Nat.le_refl _) (Nat.le_succ _) rfl
  have q := exec_ok h hg true false e [] [] m.tick hi
  unfold evalAtt at hx ⊢
  dsimp only at hx ⊢
  generalize exec g h true false e [] [] m.tick = O at q hx ⊢
  have s1 := s0.trans q.step
  cases hv : O.res.toVal with
  | error x => simp [hv, Mem.raise] at hx
  | ok f =>
    refine ⟨f, rfl, ?_⟩
    simp only [hv] at hx ⊢
    have p1 : Step g (For i) O.m (O.m.push (.expr i f)) := Step.push q.step.inv (Or.inr rfl)
    have s2 := (s1.mono (F := For i) for_print).trans p1
    have hp : proj i (since m (O.m.push (.expr i f))) = [.expr i f] := by
      rw [since_trans s1 p1, since_push, proj_append, proj_print s1.since.2]; simp [proj, Ev.dirOf]
    by_cases heq : h.strictEq f a.cur = true
    · rw [ite_eq_left heq]
      exact Or.inl ⟨heq, rfl, rfl, hp⟩
    · rw [ite_eq_right heq]
      have hc' : ∀ c, a.child = some c → ChildOK g h el i a.cur (O.m.push (.expr i f)).ds (O.m.push (.expr i f)).next c := fun c hch => by
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc c hch
        refine ⟨c1, c2, Nat.lt_of_lt_of_le c3 s1.next, c4.step s1.vs, GoodL.step s1.vs s1.next _ c5, c6, fun hr => ?_⟩
        obtain ⟨m0, b1, b2, b3⟩ := c7 hr; exact ⟨m0, b1, b2, b3.trans s1.vs⟩
      obtain ⟨k1, k2, k3, k4⟩ := killO_ok h hg (el := el) (i := i) (cur := a.cur) a.child (O.m.push (.expr i f)) q.step.inv hc'
      have kk : ∀ c, a.child = some c → ∀ n ∈ c.ids, Killed n (since m (killO g h a.child (O.m.push (.expr i f)))) := by
        intro c hch n hn
        rw [since_trans s2 k1, hch]
        obtain ⟨_, _, _, _, c5, _⟩ := hc' c hch
        exact ((kill_ok h hg c (O.m.push (.expr i f)) q.step.inv c5).2.2.2 n hn).right
      generalize killO g h a.child (O.m.push (.expr i f)) = K at k1 k2 k3 k4 kk ⊢
      have hp3 : proj i (since m K) = .expr i f :: closing i a.cur el (a.child.map Eff.vis) := by
        rw [since_trans s2 k1, proj_append, hp, k4]; rfl
      refine Or.inr ⟨by simpa using heq, ?_⟩
      by_cases ht : h.truthy f = true
      · rw [ite_eq_left ht]
        have hsame : since m { K with next := K.next + 1 } = since m K := rfl
        refine ⟨rfl, by rw [hsame]; exact hp3, by rw [hsame]; exact kk, Or.inr ⟨ht, K.next, rfl, fun c hch => ?_⟩⟩
        exact Nat.lt_of_lt_of_le (hc c hch).2.2.1 (Nat.le_trans s2.next k1.next)
      · rw [ite_eq_right ht]
        exact ⟨rfl, hp3, kk, Or.inl ⟨by simpa using ht, rfl⟩⟩

/-- Phase 3 runs the user effect of an attachment that has not run, or one of whose signals has changed:
  the effects that the previous run created are destroyed, then the cleanup that it returned is
  called, if any, then the attachment is called with the element. -/
theorem stepC_attach (hg : g.Acyclic) {el i : Nat} {e : Code V X} {a : Att V X} {c : Eff V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hs : (DSt.att a).Good g h el i (.attach e) m.ds m.next) (hch : a.child = some c) (hx : m.exc = none)
    (hn : c.ran = false ∨ ∃ p ∈ c.deps, m.ds.curVer p.sig ≠ p.ver) :
    ∃ t1 t3 t2, since m (stepC g h el i (.attach e) (.att a) m).2 =
        t1 ++ (if c.td.isSome then [.td (.attach i a.cur el) c.id] else []) ++ (t3 ++ .run (.attach i a.cur el) c.id :: t2) ∧
      (∀ n ∈ idsL c.kids, Killed n t1) ∧ (∀ v ∈ t1, v.isUser) ∧ (∀ v ∈ t3, v.isPrint) ∧ (∀ v ∈ t2, v.isPrint) ∧
      proj i (since m (stepC g h el i (.attach e) (.att a) m).2) =
        (if c.td.isSome then [.td (.attach i a.cur el) c.id] else []) ++ [.run (.attach i a.cur el) c.id] := by
  obtain ⟨_, h1, h2, h3, h4⟩ := hs
  cases h1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hch
  obtain ⟨d, w1, w2, w3⟩ := visit_run h hg hi c4 hx hn
  have hst : (stepC g h el i (.attach e) (.att a) m).2 = (runNode g h c { m with ds := d }).2 := by
    unfold stepC
    rw [ite_eq_right (by simp [hx])]
    simp only [hch, w3]
  obtain ⟨t1, t2, a0, a1, a2, ⟨t3, t4, b1, b2, b3⟩, _⟩ := runNode_ok h hg c { m with ds := d } w2 (GoodL.step w1 (Nat.le_refl _) _ c5)
  rw [hst]
  have hs0 : since m (runNode g h c { m with ds := d }).2 = since { m with ds := d } (runNode g h c { m with ds := d }).2 := rfl
  have hord : since m (runNode g h c { m with ds := d }).2 =
      t1 ++ (if c.td.isSome then [.td (.attach i a.cur el) c.id] else []) ++ (t3 ++ .run (.attach i a.cur el) c.id :: t4) := by
    rw [hs0, a0, b1, c1]
  refine ⟨t1, t3, t4, hord, a2, a1, b2, b3, ?_⟩
  have e1 : proj i (.run (.attach i a.cur el) c.id :: t4 : List (Ev V X)) = [.run (.attach i a.cur el) c.id] := by
    have := proj_append i [.run (.attach i a.cur el) c.id] t4
    rw [proj_print b3] at this
    simpa [proj, Ev.dirOf] using this
  rw [hord, proj_append, proj_append, proj_append, proj_user a1, proj_print b2, proj_td, e1]
  simp

/-! ### The first round of a flush for an attach tag -/

theorem stepB_attach {i : Nat} {e : Code V X} {s : DSt V X} {m : Mem V X R} : stepB g h i (.attach e) s m = (s, m) := by
  unfold stepB; split <;> cases s <;> rfl

/-- The events of a flush that does not fail, for an attach tag: those of phase 1 and phase 3 of its first
  round, then those of the rest of the flush, which are moves. -/
theorem attach_flush (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {e : Code V X} {a : Att V X}
    (hj : p.dirs[j]? = some (.attach e, .att a)) {n : Nat} (hf : (p.flush g h (n + 1)).2.Fine) :
    ∃ a1 mA mC m1 rest, VerStep p.m.ds mA.ds ∧ Inv g mA.ds ∧ (DSt.att a).Good g h p.el j (.attach e) mA.ds mA.next ∧ mA.exc = none ∧
      stepA g h p.el j (.attach e) (.att a) mA = (.att a1, m1) ∧ m1.exc = none ∧ Step g (For j) mA m1 ∧
      VerStep p.m.ds mC.ds ∧ Inv g mC.ds ∧ (DSt.att a1).Good g h p.el j (.attach e) mC.ds mC.next ∧ mC.exc = none ∧
      proj j (since p.m (p.flush g h (n + 1)).1.m) =
        proj j (since mA m1) ++ (proj j (since mC (stepC g h p.el j (.attach e) (.att a1) mC).2) ++ rest) ∧
      ∃ t0 t1 t2 t3, since p.m (p.flush g h (n + 1)).1.m = t0 ++ since mA m1 ++ t1 ++ since mC (stepC g h p.el j (.attach e) (.att a1) mC).2 ++ t2 ++ t3 ∧
        proj j t0 = [] ∧ proj j t1 = [] := by
  obtain ⟨r1, r2, r3, r4⟩ := flush_first h hg n p hp hf
  obtain ⟨r, v1, v2, v3, x1, x3, x5, x2, x4, x6⟩ := round_mems h hg hp.good r2 hj
  have gA := (stepA_ok h hg _ _ _ _ _ r.a.inv r.a.good).good
  obtain ⟨a1, ha1⟩ : ∃ a1, (stepA g h p.el j (.attach e) (.att a) (p.memA g h j)).1 = .att a1 := by
    revert gA
    generalize (stepA g h p.el j (.attach e) (.att a) (p.memA g h j)).1 = S
    intro gA
    match S, gA with
    | .att a1, _ => exact ⟨a1, rfl⟩
    | .use none, ⟨_, _, hh⟩ => cases hh
    | .use (some _), ⟨_, _, hh, _⟩ => cases hh
  have e2 : p.st2 g h j (.attach e) (.att a) = .att a1 := by unfold Page.st2 Page.st1; rw [stepB_attach, ha1]
  have eB : ∀ s, since (p.memB g h j) (stepB g h j (.attach e) s (p.memB g h j)).2 = [] := by intro s; rw [stepB_attach]; exact since_same rfl
  have rc := r.c
  rw [e2] at rc
  have hproj := r.proj
  rw [e2, eB] at hproj
  refine ⟨a1, _, _, _, proj j (since (p.round g h).m (p.flush g h (n + 1)).1.m), v1, r.a.inv, r.a.good, x1, Prod.ext ha1 rfl, x2, r.a.own, v3, rc.inv, rc.good, x5, ?_, ?_⟩
  · rw [since_trans r1.step r3.step, proj_append, hproj]
    simp [proj]
  · refine ⟨_, since (stepA g h p.el j (.attach e) (.att a) (p.memA g h j)).2 (p.afterA g h).2 ++ since (p.afterA g h).2 (p.memB g h j) ++
      since (stepB g h j (.attach e) (p.st1 g h j (.attach e) (.att a)) (p.memB g h j)).2 (p.afterB g h).2 ++ since (p.afterB g h).2 (p.memC g h j),
      since (stepC g h p.el j (.attach e) (.att a1) (p.memC g h j)).2 (p.round g h).m, since (p.round g h).m (p.flush g h (n + 1)).1.m, ?_, proj_none r.a.before.since.2, ?_⟩
    · rw [since_trans r1.step r3.step, r.whole, r.a.whole, r.b.whole, rc.whole, eB]
      simp only [List.append_assoc, List.append_nil, List.nil_append]
    · rw [proj_append, proj_append, proj_append, proj_none r.a.after.since.2, proj_none r.b.before.since.2, proj_none r.b.after.since.2, proj_none rc.before.since.2]
      rfl

/-! ### attach.change -/

/-- The events of `closing` and of a new call: the cleanup and the destruction of the previous effect, in
  this order, before the call. -/
theorem attach_change_dep (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {e : Code V X} {a : Att V X}
    (hj : p.dirs[j]? = some (.attach e, .att a)) (hd : ∃ x ∈ a.deps, p.m.ds.curVer x.sig ≠ x.ver)
    {n : Nat} (hf : (p.flush g h (n + 1)).2.Fine) :
    ∃ f m0 rest, VerStep p.m.ds m0.ds ∧ (exec g h true false e [] [] m0).res.toVal = .ok f ∧
      ((h.strictEq f a.cur = true ∧ proj j (since p.m (p.flush g h (n + 1)).1.m) = .expr j f :: rest) ∨
       (h.strictEq f a.cur = false ∧ (∀ c, a.child = some c → ∀ k ∈ c.ids, Killed k (since p.m (p.flush g h (n + 1)).1.m)) ∧
        ((h.truthy f = false ∧ proj j (since p.m (p.flush g h (n + 1)).1.m) = .expr j f :: (closing j a.cur p.el (a.child.map Eff.vis) ++ rest)) ∨
         (h.truthy f = true ∧ ∃ k, (∀ c, a.child = some c → c.id < k) ∧
          proj j (since p.m (p.flush g h (n + 1)).1.m) =
            .expr j f :: (closing j a.cur p.el (a.child.map Eff.vis) ++ .run (.attach j f p.el) k :: rest))))) := by
  obtain ⟨a1, mA, mC, m1, rest, v1, iA, gA, xA, hA, x1, sA, v3, iC, gC, xC, hproj, t0, t1, t2, t3, hw, _⟩ := attach_flush h hg hp hj hf
  obtain ⟨x, hx, hne⟩ := hd
  obtain ⟨_, _, hr, _⟩ := hp.good.2 j _ _ hj
  obtain ⟨_, _, hr', _, hc'⟩ := gA
  obtain ⟨d, w1, w2, w3⟩ := stepA_run h hg (el := p.el) (i := j) (x := e) (a := a) iA hr' xA hx (moved_later v1 hr hx hne)
  rw [w3] at hA
  simp only [Prod.mk.injEq, DSt.att.injEq] at hA
  obtain ⟨hA1, hA2⟩ := hA
  have hcc : ∀ c, a.child = some c → ChildOK g h p.el j a.cur ({ mA with ds := d } : Mem V X R).ds ({ mA with ds := d } : Mem V X R).next c := by
    intro c hch
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc' c hch
    refine ⟨c1, c2, c3, c4.step w1, GoodL.step w1 (Nat.le_refl _) _ c5, c6, fun hr => ?_⟩
    obtain ⟨m0, b1, b2, b3⟩ := c7 hr; exact ⟨m0, b1, b2, b3.trans w1⟩
  obtain ⟨f, k1, k2⟩ := evalAtt_cases h hg p.el j e a { mA with ds := d } w2 hcc (by rw [hA2]; exact x1)
  have hs0 : ∀ b : Mem V X R, since ({ mA with ds := d } : Mem V X R) b = since mA b := fun _ => rfl
  rw [hA1, hA2, hs0] at k2
  rcases k2 with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4, c5⟩
  · exact ⟨f, _, _, v1.trans w1, k1, Or.inl ⟨c1, by rw [hproj, c4]; rfl⟩⟩
  · have hk : ∀ c, a.child = some c → ∀ k ∈ c.ids, Killed k (since p.m (p.flush g h (n + 1)).1.m) := by
      intro c hch k hk
      rw [hw]
      exact (c4 c hch k hk).right.left.left.left.left
    rcases c5 with ⟨d1, d2⟩ | ⟨d1, k, d2, d3⟩
    · exact ⟨f, _, _, v1.trans w1, k1, Or.inr ⟨c1, hk, Or.inl ⟨d1, by rw [hproj, c3]; rfl⟩⟩⟩
    · obtain ⟨_, _, _, _, _, _, _, _, e1⟩ := stepC_attach h hg iC gC d2 xC (Or.inl rfl)
      refine ⟨f, _, rest, v1.trans w1, k1, Or.inr ⟨c1, hk, Or.inr ⟨d1, k, d3, ?_⟩⟩⟩
      rw [hproj, c3, e1, c2]
      simp [Eff.td, Eff.id]

/-- **attach.change.** If a signal `s` that the last evaluation of the attachment expression read has changed
  when a flush begins, and the flush does not end with an exception, then the expression is
  evaluated again, to a value `f`, and if `f` is not the same value as the previous one, the events of
  the tag are, in this order: the cleanup of the previous attachment, if it returned one, and the
  destruction of its effect; then, if `f` is truthy, the call of `f` with the host element, in an
  effect with a new number. If `f` is falsy, there is no call. -/
theorem attach_change (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {e : Code V X} {a : Att V X}
    (hj : p.dirs[j]? = some (.attach e, .att a)) {s : Sig} (hs : ReadChanged g h false e a.deps s p.m.ds)
    {n : Nat} (hf : (p.flush g h (n + 1)).2.Fine) :
    ∃ f m0 rest, VerStep p.m.ds m0.ds ∧ (exec g h true false e [] [] m0).res.toVal = .ok f ∧
      ((h.strictEq f a.cur = true ∧ proj j (since p.m (p.flush g h (n + 1)).1.m) = .expr j f :: rest) ∨
       (h.strictEq f a.cur = false ∧ (∀ c, a.child = some c → ∀ k ∈ c.ids, Killed k (since p.m (p.flush g h (n + 1)).1.m)) ∧
        ((h.truthy f = false ∧ proj j (since p.m (p.flush g h (n + 1)).1.m) = .expr j f :: (closing j a.cur p.el (a.child.map Eff.vis) ++ rest)) ∨
         (h.truthy f = true ∧ ∃ k, (∀ c, a.child = some c → c.id < k) ∧
          proj j (since p.m (p.flush g h (n + 1)).1.m) =
            .expr j f :: (closing j a.cur p.el (a.child.map Eff.vis) ++ .run (.attach j f p.el) k :: rest))))) :=
  attach_change_dep h hg hp hj (hs.dep h hg) hf

/-- The dependencies of an attach tag and of its user effect are those of the last runs of the expression
  and of the call of the attachment `a.cur` with the element: every signal that they read is one of
  them (sec-adddependency). -/
theorem attach_deps (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {e : Code V X} {a : Att V X}
    (hj : p.dirs[j]? = some (.attach e, .att a)) :
    (a.ran = true → ∃ m0 : Mem V X R, Inv g m0.ds ∧ a.deps = (exec g h true false e [] [] m0).acc ∧
      ∀ s ∈ reads (g := g) false true e m0, ∃ x ∈ a.deps, x.sig = s) ∧
    ∀ c, a.child = some c → c.who = .attach j a.cur p.el ∧ c.body = h.attach a.cur p.el ∧ h.truthy a.cur = true ∧
      (c.ran = true → ∃ m0 : Mem V X R, Inv g m0.ds ∧ c.deps = (exec g h true true (h.attach a.cur p.el) [] [] m0).acc ∧
        ∀ s ∈ reads (g := g) true true (h.attach a.cur p.el) m0, ∃ x ∈ c.deps, x.sig = s) := by
  obtain ⟨_, h1, h2, h3, h4⟩ := hp.good.2 j _ _ hj
  cases h1
  refine ⟨fun hr => ?_, fun c hc => ?_⟩
  · obtain ⟨m0, b1, b2, _⟩ := h3 hr
    exact ⟨m0, b1, b2, fun s hs => by rw [b2]; exact exec_reads h hg false e [] [] m0 b1 s hs⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hc
    rw [Nat.zero_add] at c1
    refine ⟨c1, c2, c6, fun hr => ?_⟩
    obtain ⟨m0, b1, b2, _⟩ := c7 hr
    rw [c2] at b2
    exact ⟨m0, b1, b2, fun s hs => by rw [b2]; exact exec_reads h hg true _ [] [] m0 b1 s hs⟩

/-! ### attach.tracking -/

theorem attach_tracking_dep (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {e : Code V X} {a : Att V X} {c : Eff V X}
    (hj : p.dirs[j]? = some (.attach e, .att a)) (hch : a.child = some c) (hd : ∃ x ∈ c.deps, p.m.ds.curVer x.sig ≠ x.ver)
    {n : Nat} (hf : (p.flush g h (n + 1)).2.Fine) :
    ∃ rest, (∃ pre t1 t2, (pre = [] ∨ ∃ f, h.strictEq f a.cur = true ∧ pre = [.expr j f]) ∧
        proj j (since p.m (p.flush g h (n + 1)).1.m) =
          pre ++ ((if c.td.isSome then [.td (.attach j a.cur p.el) c.id] else []) ++ .run (.attach j a.cur p.el) c.id :: rest) ∧
        since p.m (p.flush g h (n + 1)).1.m = t1 ++ t2 ∧ proj j t1 = pre ∧ ∀ k ∈ idsL c.kids, Killed k t1) ∨
      (∃ f, h.strictEq f a.cur = false ∧ proj j (since p.m (p.flush g h (n + 1)).1.m) = .expr j f :: (closing j a.cur p.el (some c.vis) ++ rest) ∧
        ∀ k ∈ c.ids, Killed k (since p.m (p.flush g h (n + 1)).1.m)) := by
  obtain ⟨a1, mA, mC, m1, rest, v1, iA, gA, xA, hA, x1, sA, v3, iC, gC, xC, hproj, t0, t1, t2, t3, hw, ht0, ht1⟩ := attach_flush h hg hp hj hf
  obtain ⟨x, hx, hne⟩ := hd
  obtain ⟨_, _, hr, _, h4⟩ := hp.good.2 j _ _ hj
  obtain ⟨_, _, _, r4, _⟩ := h4 c hch
  have hneC : mC.ds.curVer x.sig ≠ x.ver := moved_later v3 r4 hx hne
  have hcA := gA
  obtain ⟨_, _, hr', _, hc'⟩ := hcA
  -- phase 1 keeps the child, or destroys it
  have hA' : (a1.child = a.child ∧ a1.cur = a.cur ∧ (proj j (since mA m1) = [] ∨ ∃ f, h.strictEq f a.cur = true ∧ proj j (since mA m1) = [.expr j f])) ∨
      (∃ f, h.strictEq f a.cur = false ∧ proj j (since mA m1) = .expr j f :: closing j a.cur p.el (some c.vis) ∧ ∀ k ∈ c.ids, Killed k (since mA m1)) := by
    have key : ∀ d, VerStep mA.ds d → Inv g d → stepA g h p.el j (.attach e) (.att a) mA =
        (.att (evalAtt g h j p.el e a { mA with ds := d }).1, (evalAtt g h j p.el e a { mA with ds := d }).2) →
        (a1.child = a.child ∧ a1.cur = a.cur ∧ (proj j (since mA m1) = [] ∨ ∃ f, h.strictEq f a.cur = true ∧ proj j (since mA m1) = [.expr j f])) ∨
        (∃ f, h.strictEq f a.cur = false ∧ proj j (since mA m1) = .expr j f :: closing j a.cur p.el (some c.vis) ∧ ∀ k ∈ c.ids, Killed k (since mA m1)) := by
      intro d w1 w2 w3
      rw [w3] at hA
      simp only [Prod.mk.injEq, DSt.att.injEq] at hA
      obtain ⟨hA1, hA2⟩ := hA
      have hcc : ∀ c, a.child = some c → ChildOK g h p.el j a.cur ({ mA with ds := d } : Mem V X R).ds ({ mA with ds := d } : Mem V X R).next c := by
        intro c hch
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc' c hch
        refine ⟨c1, c2, c3, c4.step w1, GoodL.step w1 (Nat.le_refl _) _ c5, c6, fun hr => ?_⟩
        obtain ⟨m0, b1, b2, b3⟩ := c7 hr; exact ⟨m0, b1, b2, b3.trans w1⟩
      obtain ⟨f, k1, k2⟩ := evalAtt_cases h hg p.el j e a { mA with ds := d } w2 hcc (by rw [hA2]; exact x1)
      have hs0 : ∀ b : Mem V X R, since ({ mA with ds := d } : Mem V X R) b = since mA b := fun _ => rfl
      rw [hA1, hA2, hs0, hch] at k2
      rcases k2 with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4, c5⟩
      · exact Or.inl ⟨c3.trans hch.symm, c2, Or.inr ⟨f, c1, c4⟩⟩
      · exact Or.inr ⟨f, c1, c3, c4 c rfl⟩
    by_cases hran : a.ran = true
    · obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg a.deps mA.ds iA
      by_cases hst : (stale g a.deps mA.ds).1 = true
      · exact key _ b2 b3 (by unfold stepA; rw [ite_eq_right (by simp [xA])]; simp only [hran, hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
      · have : stepA g h p.el j (.attach e) (.att a) mA = (.att a, { mA with ds := (stale g a.deps mA.ds).2 }) := by
          unfold stepA; rw [ite_eq_right (by simp [xA])]; simp only [hran, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right hst]
        rw [this] at hA
        simp only [Prod.mk.injEq, DSt.att.injEq] at hA
        obtain ⟨hA1, hA2⟩ := hA
        subst hA1; subst hA2
        refine Or.inl ⟨rfl, rfl, Or.inl ?_⟩
        rw [show since mA { mA with ds := (stale g a.deps mA.ds).2 } = [] from since_same rfl]; rfl
    · exact key mA.ds (VerStep.refl (curVer_le iA)) iA (by unfold stepA; rw [ite_eq_right (by simp [xA])]; simp only [hran]; rfl)
  rcases hA' with ⟨d1, d2, d3⟩ | ⟨f, d1, d2, d3⟩
  · obtain ⟨s1, s3, s2, e1, e2, e3, e4, e5, e6⟩ := stepC_attach h hg iC gC (d1.trans hch) xC (Or.inr ⟨x, hx, hneC⟩)
    rw [d2] at e1 e6
    refine ⟨rest, Or.inl ⟨proj j (since mA m1), t0 ++ since mA m1 ++ t1 ++ s1,
      (if c.td.isSome then [.td (.attach j a.cur p.el) c.id] else []) ++ (s3 ++ .run (.attach j a.cur p.el) c.id :: s2) ++ t2 ++ t3, d3, ?_, ?_, ?_, fun k hk => (e2 k hk).right⟩⟩
    · rw [hproj, e6]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    · rw [hw, e1]; simp only [List.append_assoc]
    · rw [proj_append, proj_append, proj_append, ht0, ht1, proj_user e3]; simp
  · refine ⟨_, Or.inr ⟨f, d1, by rw [hproj, d2]; rfl, fun k hk => ?_⟩⟩
    rw [hw]
    exact (d3 k hk).right.left.left.left.left

/-- **attach.tracking.** If a signal `s` that the last call of the attachment read synchronously has changed
  when a flush begins, and the flush does not end with an exception, then in the flush the cleanup
  that the call returned, if any, is called, and then the attachment `a.cur` is called again with
  the host element (after a re-evaluation of the expression to the same value, if its signals
  changed too); unless the expression now has another value `f`, in which case that is a change of the
  attachment (attach.change). -/
theorem attach_tracking (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {e : Code V X} {a : Att V X} {c : Eff V X}
    (hj : p.dirs[j]? = some (.attach e, .att a)) (hch : a.child = some c) {s : Sig}
    (hs : ReadChanged g h true (h.attach a.cur p.el) c.deps s p.m.ds) {n : Nat} (hf : (p.flush g h (n + 1)).2.Fine) :
    ∃ rest, (∃ pre, (pre = [] ∨ ∃ f, h.strictEq f a.cur = true ∧ pre = [.expr j f]) ∧
        proj j (since p.m (p.flush g h (n + 1)).1.m) =
          pre ++ ((if c.td.isSome then [.td (.attach j a.cur p.el) c.id] else []) ++ .run (.attach j a.cur p.el) c.id :: rest)) ∨
      (∃ f, h.strictEq f a.cur = false ∧ proj j (since p.m (p.flush g h (n + 1)).1.m) = .expr j f :: (closing j a.cur p.el (some c.vis) ++ rest)) := by
  obtain ⟨rest, ⟨pre, _, _, h1, h2, _⟩ | ⟨f, h1, h2, _⟩⟩ := attach_tracking_dep h hg hp hj hch (hs.dep h hg) hf
  · exact ⟨rest, Or.inl ⟨pre, h1, h2⟩⟩
  · exact ⟨rest, Or.inr ⟨f, h1, h2⟩⟩

/-- **attach.tracking, independence.** Whatever the operations do to the other directives, an attach tag
  whose own signals (those of its expression and those of its attachment) still have, at the end, the
  versions that its last runs read, has no event: its expression is not evaluated, its attachment
  is neither cleaned up nor called, and it has the same effect. -/
theorem attach_independent (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {e : Code V X} {a : Att V X}
    (hj : p.dirs[j]? = some (.attach e, .att a)) (ops : List (Op V X)) (ha : (p.runOps g h ops).alive = true)
    (h1 : a.ran = true) (h2 : Same (p.runOps g h ops).m.ds a.deps)
    (h3 : ∀ c, a.child = some c → c.ran = true ∧ Same (p.runOps g h ops).m.ds c.deps) :
    proj j (since p.m (p.runOps g h ops).m) = [] ∧
    ∃ a', (p.runOps g h ops).dirs[j]? = some (.attach e, .att a') ∧ a'.cur = a.cur ∧ a'.child.map Eff.vis = a.child.map Eff.vis := by
  have t := (runOps_ok h hg ops p hp.good hp.exc).1
  obtain ⟨s', k1, _, _, k⟩ := t.live h ha hj
  obtain ⟨k2, k3⟩ := k _ (VerStep.refl (curVer_le t.good.1)) (by
    refine ⟨h1, h2, fun x hx => ?_⟩
    cases hch : a.child with
    | none => rw [hch] at hx; cases hx
    | some c => rw [hch] at hx; cases hx; exact h3 c hch)
  refine ⟨k3, ?_⟩
  match s', k2, k1 with
  | .use none, k2, _ => cases k2
  | .use (some _), k2, _ => cases k2
  | .att a', k2, k1 =>
    simp only [DSt.core, Core.att.injEq] at k2
    refine ⟨a', k1, k2.2.2.1, ?_⟩
    have := congrArg (Option.map (fun x : Nat × Bool × List (Dep (Except X V)) × Bool => (x.1, x.2.1, x.2.2.2))) k2.2.2.2
    rw [Option.map_map, Option.map_map] at this
    exact this

/-! ### attach.effect-context -/

/-- **attach.effect-context**, creation: a run of the effect of an attachment calls it, in some memory
  `m1` (after the destruction of its children and the cleanup), while its effect is active: the
  attachment cannot observe the error `x` that `$effect` throws without one, and the children of
  the effect after the run are exactly the effects that the call created with `$effect`, in order. -/
theorem attach_effect_active (x : X) (c : Eff V X) (m : Mem V X R) :
    ∃ m1, runNode g h c m = (.mk c.id c.who c.body true (exec g h true true c.body [] [] m1).acc (exec g h true true c.body [] [] m1).res.td
        (exec g h true true c.body [] [] m1).kids, (exec g h true true c.body [] [] m1).finish) ∧
      exec g { h with orphan := x } true true c.body [] [] m1 = exec g h true true c.body [] [] m1 ∧
      (runNode g h c m).1.kids.map Eff.body = created g true c.body m1 := by
  refine ⟨_, rfl, exec_active h x true _ _ _ _, ?_⟩
  show (exec g h true true c.body [] [] _).kids.map Eff.body = _
  rw [exec_created]; rfl

/-- **attach.effect-context**, destruction: when the attachment is called again, or replaced, or the element
  is removed, every effect that its last call created is destroyed. In a flush, that happens before
  the cleanup and the new call (`attach_tracking_dep`, `kill_attach`). -/
theorem attach_effect_destroyed (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {e : Code V X} {a : Att V X} {c : Eff V X}
    (hj : p.dirs[j]? = some (.attach e, .att a)) (hch : a.child = some c) (ops : List (Op V X)) :
    ((p.runOps g h ops).alive = true → ∃ a', (p.runOps g h ops).dirs[j]? = some (.attach e, .att a') ∧
      ∀ n ∈ c.ids, (∃ c', a'.child = some c' ∧ n ∈ c'.ids) ∨ Killed n (since p.m (p.runOps g h ops).m)) ∧
    ((p.runOps g h ops).alive = false → (∀ n ∈ c.ids, Killed n (since p.m (p.runOps g h ops).m)) ∧
      ∀ ops' n, ¬ Ran n (since (p.runOps g h ops).m ((p.runOps g h ops).runOps g h ops').m)) := by
  obtain ⟨t, tx⟩ := runOps_ok h hg ops p hp.good hp.exc
  have hids : (DSt.att a).ids = c.ids := by simp [DSt.ids, hch]
  refine ⟨fun ha => ?_, fun ha => ⟨?_, fun ops' n hn => ?_⟩⟩
  · obtain ⟨s', c1, _, c3, _⟩ := t.live h ha hj
    have hg' := t.good.2 j _ _ c1
    match s', hg', c1, c3 with
    | .use none, ⟨_, _, hh⟩, _, _ => cases hh
    | .use (some _), ⟨_, _, hh, _⟩, _, _ => cases hh
    | .att a', _, c1, c3 =>
      refine ⟨a', c1, fun n hn => (c3 n (by rw [hids]; exact hn)).imp (fun hk => ?_) id⟩
      cases hch' : a'.child with
      | none => simp [DSt.ids, hch'] at hk
      | some c' => exact ⟨c', rfl, by simpa [DSt.ids, hch'] using hk⟩
  · rcases t.track j _ _ hj with ⟨c1, _⟩ | ⟨_, _, _, _, _, _, k⟩
    · rw [c1, hp.alive] at ha; cases ha
    · rw [hids] at k; exact k
  · obtain ⟨w, hw⟩ := hn
    exact (((runOps_ok h hg ops' _ t.good tx).1.dead ha).2.since.2 _ hw).2 w n rfl

/-- **attach.effect-context**, independence: when a signal of an effect `x` that the attachment created has
  changed, and those of the expression and of the attachment have not, a flush runs `x` again (or
  destroys it, if an effect above it runs again), and the attachment is neither cleaned up nor
  called again. -/
theorem attach_effect_independent (hg : g.Acyclic) {p : Page V X R} (hp : Ready g h p) {j : Nat} {e : Code V X} {a : Att V X} {c : Eff V X}
    (hj : p.dirs[j]? = some (.attach e, .att a)) (hch : a.child = some c) {n : Nat} (hf : (p.flush g h (n + 1)).2.Fine)
    (h1 : a.ran = true) (h2 : Same (p.flush g h (n + 1)).1.m.ds a.deps) (h3 : c.ran = true) (h4 : Same (p.flush g h (n + 1)).1.m.ds c.deps) :
    proj j (since p.m (p.flush g h (n + 1)).1.m) = [] ∧
    ∀ x ∈ nodesL c.kids, (∃ y ∈ x.deps, p.m.ds.curVer y.sig ≠ y.ver) →
      Ran x.id (since p.m (p.flush g h (n + 1)).1.m) ∨ Killed x.id (since p.m (p.flush g h (n + 1)).1.m) := by
  obtain ⟨r1, r2, r3, r4⟩ := flush_first h hg n p hp hf
  have t := r1.trans h r3
  have calm : ∀ e', VerStep (p.flush g h (n + 1)).1.m.ds e' → Same e' a.deps → Same e' c.deps → (DSt.att a).core.Calm e' := by
    intro e' _ q1 q2
    refine ⟨h1, q1, fun x hx => ?_⟩
    rw [hch] at hx; cases hx; exact ⟨h3, q2⟩
  have cc := calm _ (VerStep.refl (curVer_le t.good.1)) h2 h4
  obtain ⟨_, _, _, _, k⟩ := t.live h r4 hj
  refine ⟨(k _ (VerStep.refl (curVer_le t.good.1)) cc).2, fun x hx ⟨y, hy, hne⟩ => ?_⟩
  obtain ⟨r, v1, v2, v3, x1, x3, x5, x2, x4, x6⟩ := round_mems h hg hp.good r2 hj
  have vA := ((((((r.a.after.vs.trans r.b.before.vs).trans r.b.own.vs).trans r.b.after.vs).trans r.c.before.vs).trans r.c.own.vs).trans r.c.after.vs).trans r3.step.vs
  have e1 : p.st1 g h j (.attach e) (.att a) = .att a := (stepA_calm h hg r.a.inv r.a.good vA cc).1
  have e2 : p.st2 g h j (.attach e) (.att a) = .att a := by unfold Page.st2; rw [stepB_attach]; exact e1
  have rc := r.c
  rw [e2] at rc x6
  have hle : y.ver ≤ p.m.ds.wv := by
    obtain ⟨_, _, _, _, h4'⟩ := hp.good.2 j _ _ hj
    exact goodL_deps (g := g) h _ (h4' c hch).2.2.2.2.1 x hx y hy
  rw [since_trans r1.step r3.step, r.whole, rc.whole]
  have hx' : x ∈ (DSt.att a).nodes := by
    simp only [DSt.nodes, hch]
    cases c; rw [Eff.nodes]; exact List.mem_cons_of_mem _ hx
  rcases stepC_moved h hg p.el j _ _ _ rc.inv rc.good x6 x hx' y hy (moved_step v3 hle hne) with q | q
  · exact Or.inl q.right.left.right.left
  · exact Or.inr q.right.left.right.left

end SvelteReactivity.Pkg14ElementDirectives06
