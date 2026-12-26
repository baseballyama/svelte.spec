/-
  Annex D.1, package 14-element-directives-06: the life of one directive as moves. `Move` lists the
  only things that can happen to a directive, each with its observable events in order; the
  theorems of this file prove that the three phases of a round do nothing else.

  Clause references: sec-applyaction, sec-applyattachment, sec-processbatch, sec-destroyeffect.
-/
import SvelteReactivity.Pkg14ElementDirectives06Steps

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (h : Host V X)

/-! ### The visible state of a directive and its moves -/

/-- What of the state of a directive decides its later events: for an applied action, the function, its
  `update` with the value of the last invocation, and its `destroy`; for an attach tag, `current`,
  and the number of the user effect of the attachment, whether it has run, and whether its last run
  returned a cleanup. -/
inductive Vis (V X : Type) where
  | pend
  | use (f : V) (upd : Option ((V → Code V X) × Option V)) (dd : Option (Code V X))
  | att (cur : V) (c : Option (Nat × Bool × Bool))

/-- The visible part of an effect node. -/
def Eff.vis (e : Eff V X) : Nat × Bool × Bool := (e.id, e.ran, e.td.isSome)

/-- The visible part of the state of a directive. -/
def DSt.vis : DSt V X → Vis V X
  | .use none => .pend
  | .use (some a) => .use a.f (a.upd.map (fun u => (u.fn, u.prev))) a.destroy
  | .att a => .att a.cur (a.child.map Eff.vis)

/-- The events of the destruction of the user effect of attachment `f` of tag `i`: its cleanup, if it
  returned one, and its destruction. -/
def closing (i : Nat) (f : V) (el : Nat) (c : Option (Nat × Bool × Bool)) : List (Ev V X) :=
  match c with
  | some (n, _, td) => (if td then [.td (.attach i f el) n] else []) ++ [.kill (.attach i f el) n]
  | none => []

/-- The moves of directive `i` on the element `el`, with their events:
  * `idle`: nothing visible happens;
  * `fail`, `call`, `callUpd`: the user effect of ApplyAction runs; the action is not called, is called,
    or is called and returns an object with `update` for a directive with a parameter, whose update
    effect then runs for the first time, without invoking `update`;
  * `same`, `update`: the update effect runs again and evaluates the parameter to `v`; `update` is
    invoked with `v`, on the object that the call returned, exactly when `needs` says so;
  * `expr`: the attachment expression is evaluated to the value that `current` has: nothing else
    happens;
  * `change`: it is evaluated to another value `f`: the user effect of the previous attachment is
    destroyed, with its cleanup, and if `f` is truthy a new effect, which has not run, is created;
  * `run`: the user effect of the attachment runs: the cleanup of the previous run is called, then the
    attachment with the element. -/
inductive Move (h : Host V X) (el i : Nat) : Vis V X → List (Ev V X) → Vis V X → Prop where
  | idle (s) : Move h el i s [] s
  | fail (f) : Move h el i .pend [] (.use f none none)
  | call (f arg dd) : Move h el i .pend [.action i f arg el] (.use f none dd)
  | callUpd (f arg dd v un) : Move h el i .pend [.action i f arg el, .init i v] (.use f (some (un, none)) dd)
  | same (f dd un pr v) (hn : h.needs pr v = false) :
      Move h el i (.use f (some (un, pr)) dd) [.param i v] (.use f (some (un, pr)) dd)
  | update (f dd un pr v) (hn : h.needs pr v = true) :
      Move h el i (.use f (some (un, pr)) dd) [.param i v, .update i f v] (.use f (some (un, some v)) dd)
  | expr (cur c f) (hs : h.strictEq f cur = true) : Move h el i (.att cur c) [.expr i f] (.att cur c)
  | change (cur c f c') (hs : h.strictEq f cur = false)
      (hc : (h.truthy f = false ∧ c' = none) ∨
        (h.truthy f = true ∧ ∃ n, c' = some (n, false, false) ∧ ∀ c0, c = some c0 → c0.1 < n)) :
      Move h el i (.att cur c) (.expr i f :: closing i cur el c) (.att f c')
  | run (cur n rn td td') :
      Move h el i (.att cur (some (n, rn, td)))
        ((if td then [.td (.attach i cur el) n] else []) ++ [.run (.attach i cur el) n])
        (.att cur (some (n, true, td')))

/-- Any number of moves, with their events. -/
inductive Moves (h : Host V X) (el i : Nat) : Vis V X → List (Ev V X) → Vis V X → Prop where
  | nil (s) : Moves h el i s [] s
  | cons {s l s' l' s''} : Move h el i s l s' → Moves h el i s' l' s'' → Moves h el i s (l ++ l') s''

theorem Moves.one {el i : Nat} {s s' : Vis V X} {l : List (Ev V X)} (hm : Move h el i s l s') : Moves h el i s l s' := by
  have := Moves.cons hm (Moves.nil s'); simpa using this

theorem Moves.trans {el i : Nat} {s s' s'' : Vis V X} {l l' : List (Ev V X)} (h1 : Moves h el i s l s')
    (h2 : Moves h el i s' l' s'') : Moves h el i s (l ++ l') s'' := by
  induction h1 with
  | nil => exact h2
  | cons hm _ ih => rw [List.append_assoc]; exact .cons hm (ih h2)

/-! ### The invariant of the state of a directive -/

/-- The dependencies `deps` of the block effect of an attach tag are the signals that its last run read
  from some memory, and `d` is a later state of the signals. -/
def ExprFrom (g : XGraph V X R) (h : Host V X) (e : Code V X) (deps : List (Dep (Except X V))) (d : DS V X R) : Prop :=
  ∃ m0 : Mem V X R, Inv g m0.ds ∧ deps = (exec g h true false e [] [] m0).acc ∧
    VerStep (exec g h true false e [] [] m0).m.ds d

/-- The invariant of the state of directive `i` on `el`: it is a state of that kind of directive; the
  user effect of an action has no dependency; every recorded dependency is valid and comes from
  the last run of its effect; the numbers of the effects are below the next number. -/
def DSt.Good (g : XGraph V X R) (h : Host V X) (el i : Nat) (dir : Dir V X) (d : DS V X R) (n : Nat) : DSt V X → Prop
  | .use none => ∃ ref p, dir = .use ref p
  | .use (some a) => ∃ ref p, dir = .use ref p ∧ a.deps = [] ∧ GoodL d n a.below ∧
      ∀ u, a.upd = some u → VR d u.deps ∧ ∃ pc, p = some pc ∧ u.From g h i a.f pc d
  | .att a => ∃ e, dir = .attach e ∧ VR d a.deps ∧ (a.ran = true → ExprFrom g h e a.deps d) ∧
      ∀ c, a.child = some c → c.who = .attach i a.cur el ∧ c.body = h.attach a.cur el ∧ c.id < n ∧ VR d c.deps ∧
        GoodL d n c.kids ∧ h.truthy a.cur = true ∧ (c.ran = true → FromRun g h c.body c.deps d)

theorem DSt.Good.step {el i : Nat} {dir : Dir V X} {d d' : DS V X R} {n n' : Nat} {s : DSt V X}
    (hs : s.Good g h el i dir d n) (hv : VerStep d d') (hn : n ≤ n') : s.Good g h el i dir d' n' := by
  match s, hs with
  | .use none, hs => exact hs
  | .use (some a), ⟨ref, p, h1, h2, h3, h4⟩ =>
    refine ⟨ref, p, h1, h2, GoodL.step hv hn _ h3, fun u hu => ?_⟩
    obtain ⟨a1, pc, a2, a3⟩ := h4 u hu
    exact ⟨a1.step hv, pc, a2, a3.step h hv⟩
  | .att a, ⟨e, h1, h2, h3, h4⟩ =>
    refine ⟨e, h1, h2.step hv, fun hr => ?_, fun c hc => ?_⟩
    · obtain ⟨m0, b1, b2, b3⟩ := h3 hr; exact ⟨m0, b1, b2, b3.trans hv⟩
    · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hc
      refine ⟨c1, c2, Nat.lt_of_lt_of_le c3 hn, c4.step hv, GoodL.step hv hn _ c5, c6, fun hr => ?_⟩
      obtain ⟨m0, b1, b2, b3⟩ := c7 hr; exact ⟨m0, b1, b2, b3.trans hv⟩

/-- What a phase of a round does with one directive. -/
structure PhaseOK (g : XGraph V X R) (h : Host V X) (el i : Nat) (dir : Dir V X) (s : DSt V X) (m : Mem V X R) (s' : DSt V X) (m' : Mem V X R) : Prop where
  step : Step g (For i) m m'
  good : s'.Good g h el i dir m'.ds m'.next
  move : Move h el i s.vis (proj i (since m m')) s'.vis
  exc : m'.exc = none → m.exc = none
  quiet : m'.runs = m.runs → s' = s ∧ m'.exc = m.exc ∧ Frame m.ds m'.ds

theorem PhaseOK.refl {el i : Nat} {dir : Dir V X} {s : DSt V X} {m : Mem V X R} (hi : Inv g m.ds)
    (hs : s.Good g h el i dir m.ds m.next) : PhaseOK g h el i dir s m s m :=
  ⟨Step.refl hi, hs, by rw [since_same rfl]; exact .idle _, id, fun _ => ⟨rfl, rfl, Frame.refl _⟩⟩

/-- Only deriveds were brought up to date. -/
theorem PhaseOK.checked {el i : Nat} {dir : Dir V X} {s : DSt V X} {m : Mem V X R}
    (hs : s.Good g h el i dir m.ds m.next) {d : DS V X R} (hf : Frame m.ds d) (hv : VerStep m.ds d) (hi : Inv g d) :
    PhaseOK g h el i dir s m s { m with ds := d } :=
  ⟨⟨hv, hi, Nat.le_refl _, Nat.le_refl _, [], by simp, by simp⟩, hs.step h hv (Nat.le_refl _),
    by rw [show since m { m with ds := d } = [] from since_same rfl]; exact .idle _, id, fun _ => ⟨rfl, rfl, hf⟩⟩

theorem bring_step {E : Ev V X → Prop} {m : Mem V X R} {d : DS V X R} (hv : VerStep m.ds d) (hi : Inv g d) :
    Step g E m { m with ds := d } := ⟨hv, hi, Nat.le_refl _, Nat.le_refl _, [], by simp, by simp⟩

/-! ### Phase 1: the block effects of the attach tags -/

/-- The destruction of the user effect of an attachment, in order: the effects below it, all of which
  are destroyed; its cleanup; its destruction. -/
theorem kill_attach (hg : g.Acyclic) (e : Eff V X) (m : Mem V X R) (hi : Inv g m.ds) (hk : GoodL m.ds m.next e.kids) :
    ∃ t1 t2, since m (kill g h e m) = t1 ++ (if e.td.isSome then [.td e.who e.id] else []) ++ t2 ∧
      (∀ v ∈ t1, v.isUser) ∧ (∀ n ∈ idsL e.kids, Killed n t1) ∧
      ∃ t3, t2 = t3 ++ [.kill e.who e.id] ∧ ∀ v ∈ t3, v.isPrint := by
  cases e with
  | mk n w b r dps td ks =>
    obtain ⟨a1, a2, a3, a4⟩ := killL_ok h hg ks m hi hk
    obtain ⟨b1, b2, b3, b4⟩ := runTd_ok h hg w n td (killL g h ks m) a1.inv
    rw [kill]
    generalize hT : runTd g h w n td (killL g h ks m) = mT at b1 b2 b3 b4
    have c1 : Step g (fun v => v = .kill w n) mT (mT.push (.kill w n)) := Step.push b1.inv rfl
    let F : Ev V X → Prop := fun _ => True
    have s1 : Step g F m (killL g h ks m) := a1.mono (fun _ _ => trivial)
    have s2 : Step g F (killL g h ks m) mT := b1.mono (fun _ _ => trivial)
    have s3 : Step g F mT (mT.push (.kill w n)) := c1.mono (fun _ _ => trivial)
    refine ⟨since m (killL g h ks m), _, ?_, a1.since.2, a4,
      (since (killL g h ks m) mT).filter (fun e => match e with | .print _ => true | _ => false), rfl, fun v hv => ?_⟩
    · rw [since_trans (s1.trans s2) s3, since_trans s1 s2, since_push]
      have e : ∀ (a b c d : List (Ev V X)) e', b = c ++ d → a ++ b ++ [e'] = a ++ c ++ (d ++ [e']) := by
        intro a b c d e' hb; subst hb; simp only [List.append_assoc]
      exact e _ _ _ _ _ b4
    · have := (List.mem_filter.mp hv).2
      clear b4 a4 hT
      cases v <;> simp_all [Ev.isPrint]

theorem proj_td {i : Nat} {f : V} {el : Nat} (b : Bool) (n : Nat) :
    proj i (if b then [(.td (.attach i f el) n : Ev V X)] else []) = if b then [.td (.attach i f el) n] else [] := by
  cases b <;> simp [proj, Ev.dirOf]

theorem proj_kill (hg : g.Acyclic) {i el : Nat} {f : V} (e : Eff V X) (hw : e.who = .attach i f el) (m : Mem V X R) (hi : Inv g m.ds)
    (hk : GoodL m.ds m.next e.kids) : proj i (since m (kill g h e m)) = closing i f el (some e.vis) := by
  obtain ⟨t1, t2, h0, h1, _, t3, h3, h4⟩ := kill_attach h hg e m hi hk
  rw [h0, h3, proj_append, proj_append, proj_append, proj_user h1, proj_print h4, hw, proj_td]
  have hc : closing (X := X) i f el (some e.vis) = (if e.td.isSome then [.td (.attach i f el) e.id] else []) ++ [.kill (.attach i f el) e.id] := rfl
  rw [hc]
  simp [proj, Ev.dirOf]

/-- The child of an attach tag, as the invariant describes it. -/
def ChildOK (g : XGraph V X R) (h : Host V X) (el i : Nat) (cur : V) (d : DS V X R) (n : Nat) (c : Eff V X) : Prop :=
  c.who = .attach i cur el ∧ c.body = h.attach cur el ∧ c.id < n ∧ VR d c.deps ∧
    GoodL d n c.kids ∧ h.truthy cur = true ∧ (c.ran = true → FromRun g h c.body c.deps d)

theorem killO_ok (hg : g.Acyclic) {el i : Nat} {cur : V} (c : Option (Eff V X)) (m : Mem V X R) (hi : Inv g m.ds)
    (hc : ∀ e, c = some e → ChildOK g h el i cur m.ds m.next e) :
    Step g (For i) m (killO g h c m) ∧ (killO g h c m).runs = m.runs ∧ (killO g h c m).exc = m.exc ∧
    proj i (since m (killO g h c m)) = closing i cur el (c.map Eff.vis) := by
  cases c with
  | none => exact ⟨Step.refl hi, rfl, rfl, by simp [killO, since, proj, closing]⟩
  | some e =>
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc e rfl
    obtain ⟨a1, a2, a3, a4⟩ := kill_ok h hg e m hi c5
    refine ⟨a1.mono (fun v hv => ?_), a2, a3, proj_kill h hg e c1 m hi c5⟩
    rcases hv with hv | hv | hv
    · exact for_user v hv
    · subst hv; rw [c1]; exact Or.inr rfl
    · subst hv; rw [c1]; exact Or.inr rfl

/-- What a run of the block effect does (step 3 of sec-applyattachment). -/
theorem evalAtt_ok (hg : g.Acyclic) (el i : Nat) (e : Code V X) (a : Att V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hs : (DSt.att a).Good g h el i (.attach e) m.ds m.next) :
    Step g (For i) m (evalAtt g h i el e a m).2 ∧
    (DSt.att (evalAtt g h i el e a m).1).Good g h el i (.attach e) (evalAtt g h i el e a m).2.ds (evalAtt g h i el e a m).2.next ∧
    Move h el i (DSt.att a).vis (proj i (since m (evalAtt g h i el e a m).2)) (DSt.att (evalAtt g h i el e a m).1).vis ∧
    ((evalAtt g h i el e a m).2.exc = none → m.exc = none ∧ ∃ f, .expr i f ∈ since m (evalAtt g h i el e a m).2) ∧
    (evalAtt g h i el e a m).2.runs = m.runs + 1 ∧ (evalAtt g h i el e a m).1.ran = true := by
  obtain ⟨e', h1, h2, h3, h4⟩ := hs
  cases h1
  have s0 : Step g Ev.isPrint m m.tick := Step.same hi rfl (Nat.le_refl _) (Nat.le_succ _) rfl
  have q := exec_ok h hg true false e [] [] m.tick hi
  have hfrom : ∀ d, VerStep (exec g h true false e [] [] m.tick).m.ds d →
      ExprFrom g h e (exec g h true false e [] [] m.tick).acc d := fun d hd => ⟨m.tick, hi, rfl, hd⟩
  unfold evalAtt
  dsimp only
  generalize exec g h true false e [] [] m.tick = O at q hfrom
  have v1 := q.vr (vr_nil _)
  have s1 := s0.trans q.step
  have keep : ∀ (d : DS V X R) (n : Nat), VerStep O.m.ds d → O.m.next ≤ n →
      (DSt.att ⟨true, O.acc, a.cur, a.child⟩).Good g h el i (.attach e) d n := by
    intro d n hv hn
    refine ⟨e, rfl, v1.step hv, fun _ => hfrom d hv, fun c hc => ?_⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hc
    refine ⟨c1, c2, Nat.lt_of_lt_of_le c3 (Nat.le_trans s1.next hn), c4.step (s1.vs.trans hv), GoodL.step (s1.vs.trans hv) (Nat.le_trans s1.next hn) _ c5, c6, fun hr => ?_⟩
    obtain ⟨m0, b1, b2, b3⟩ := c7 hr; exact ⟨m0, b1, b2, b3.trans (s1.vs.trans hv)⟩
  split
  · refine ⟨(raise_step s1 _).mono for_print, keep _ _ (VerStep.refl (curVer_le q.step.inv)) (Nat.le_refl _), ?_, fun hx => by simp [Mem.raise] at hx, q.runs, rfl⟩
    rw [proj_print (raise_step s1 _).since.2]; exact .idle _
  · rename_i f _
    have p1 : Step g (For i) O.m (O.m.push (.expr i f)) := Step.push q.step.inv (Or.inr rfl)
    have s2 := (s1.mono (F := For i) for_print).trans p1
    have hp : proj i (since m (O.m.push (.expr i f))) = [.expr i f] := by
      rw [since_trans s1 p1, since_push, proj_append, proj_print s1.since.2]; simp [proj, Ev.dirOf]
    have hmem : (.expr i f : Ev V X) ∈ since m (O.m.push (.expr i f)) := by
      rw [since_trans s1 p1, since_push]; simp
    split
    · rename_i heq
      refine ⟨s2, keep _ _ (VerStep.refl (curVer_le q.step.inv)) (Nat.le_refl _), ?_, fun hx => ⟨by have := q.exc; simp only [Mem.push] at hx; rw [hx] at this; exact this.symm, f, hmem⟩, q.runs, rfl⟩
      rw [hp]; exact .expr _ _ f heq
    · rename_i hne
      obtain ⟨k1, k2, k3, k4⟩ := killO_ok h hg (el := el) (i := i) (cur := a.cur) a.child (O.m.push (.expr i f)) q.step.inv (fun c hc => by
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hc
        refine ⟨c1, c2, Nat.lt_of_lt_of_le c3 s1.next, c4.step s1.vs, GoodL.step s1.vs s1.next _ c5, c6, fun hr => ?_⟩
        obtain ⟨m0, b1, b2, b3⟩ := c7 hr; exact ⟨m0, b1, b2, b3.trans s1.vs⟩)
      generalize killO g h a.child (O.m.push (.expr i f)) = K at k1 k2 k3 k4
      have s3 := s2.trans k1
      have hp3 : proj i (since m K) = .expr i f :: closing i a.cur el (a.child.map Eff.vis) := by
        rw [since_trans s2 k1, proj_append, hp, k4]; rfl
      have hm3 : (.expr i f : Ev V X) ∈ since m K := by rw [since_trans s2 k1]; exact List.mem_append_left _ hmem
      have hne' : h.strictEq f a.cur = false := by simpa using hne
      have hx3 : K.exc = none → m.exc = none := fun hx => by
        rw [k3] at hx; simp only [Mem.push] at hx; rw [q.exc] at hx; exact hx
      have gd : VR K.ds O.acc := v1.step k1.vs
      split
      · rename_i ht
        refine ⟨s3.trans (Step.same (b := { K with next := K.next + 1 }) k1.inv rfl (Nat.le_succ _) (Nat.le_refl _) rfl), ?_, ?_, fun hx => ⟨hx3 hx, f, hm3⟩, by simp only []; rw [k2]; exact q.runs, rfl⟩
        · refine ⟨e, rfl, gd, fun _ => hfrom _ k1.vs, fun c hc => ?_⟩
          cases hc
          exact ⟨rfl, rfl, Nat.lt_succ_self _, vr_nil _, goodL_nil _ _, ht, fun hr => by simp [Eff.ran] at hr⟩
        · have : proj i (since m { K with next := K.next + 1 }) = proj i (since m K) := rfl
          rw [this, hp3]
          refine .change _ _ f _ hne' (Or.inr ⟨ht, K.next, rfl, fun c0 hc0 => ?_⟩)
          cases hch : a.child with
          | none => rw [hch] at hc0; cases hc0
          | some c =>
            rw [hch] at hc0; cases hc0
            exact Nat.lt_of_lt_of_le (h4 c hch).2.2.1 (Nat.le_trans s2.next k1.next)
      · rename_i ht
        refine ⟨s3, ⟨e, rfl, gd, fun _ => hfrom _ k1.vs, fun c hc => by cases hc⟩, ?_, fun hx => ⟨hx3 hx, f, hm3⟩, by simp only []; rw [k2]; exact q.runs, rfl⟩
        rw [hp3]
        exact .change _ _ f _ hne' (Or.inl ⟨by simpa using ht, rfl⟩)

theorem stepA_ok (hg : g.Acyclic) (el i : Nat) (dir : Dir V X) (s : DSt V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hs : s.Good g h el i dir m.ds m.next) :
    PhaseOK g h el i dir s m (stepA g h el i dir s m).1 (stepA g h el i dir s m).2 := by
  have hr := PhaseOK.refl h hi hs
  unfold stepA
  split
  · exact hr
  · match s, hs with
    | .use none, ⟨ref, p, h1⟩ => subst h1; exact hr
    | .use (some a), ⟨ref, p, h1, _⟩ => subst h1; exact hr
    | .att a, hs =>
      obtain ⟨e, h1, h2⟩ := hs
      subst h1
      dsimp only
      split
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := evalAtt_ok h hg el i e a m hi ⟨e, rfl, h2⟩
        exact ⟨a1, a2, a3, fun hx => (a4 hx).1, fun hx => by rw [a5] at hx; exact absurd hx (Nat.succ_ne_self _)⟩
      · obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg a.deps m.ds hi
        split
        · have gs : (DSt.att a).Good g h el i (.attach e) (stale g a.deps m.ds).2 m.next :=
            DSt.Good.step (el := el) (i := i) (dir := .attach e) (s := .att a) h ⟨e, rfl, h2⟩ b2 (Nat.le_refl _)
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := evalAtt_ok h hg el i e a { m with ds := (stale g a.deps m.ds).2 } b3 gs
          exact ⟨(bring_step b2 b3).trans a1, a2, a3, fun hx => (a4 hx).1, fun hx => by rw [a5] at hx; exact absurd hx (Nat.succ_ne_self _)⟩
        · exact PhaseOK.checked h (s := .att a) ⟨e, rfl, h2⟩ b1 b2 b3

/-! ### Phase 2: the action update effects -/

theorem goodL_split {d : DS V X R} {n : Nat} : ∀ (x y : List (Eff V X)), GoodL d n (x ++ y) → GoodL d n x ∧ GoodL d n y
  | [], _, hh => ⟨goodL_nil _ _, hh⟩
  | e :: es, y, hh => by
    rw [List.cons_append, GoodL] at hh
    rw [GoodL]
    exact ⟨⟨hh.1, (goodL_split es y hh.2).1⟩, (goodL_split es y hh.2).2⟩

theorem stepB_ok (hg : g.Acyclic) (el i : Nat) (dir : Dir V X) (s : DSt V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hs : s.Good g h el i dir m.ds m.next) :
    PhaseOK g h el i dir s m (stepB g h i dir s m).1 (stepB g h i dir s m).2 := by
  have hr := PhaseOK.refl h hi hs
  unfold stepB
  split
  · exact hr
  · match s, hs with
    | .use none, ⟨ref, p, h1⟩ => subst h1; cases p <;> exact hr
    | .att a, ⟨e, h1, _⟩ => subst h1; exact hr
    | .use (some a), hs =>
      obtain ⟨ref, p, h1, h2, h3, h4⟩ := hs
      subst h1
      cases p with
      | none => exact hr
      | some pc =>
        dsimp only
        cases hup : a.upd with
        | none => exact hr
        | some u =>
          dsimp only
          obtain ⟨u1, pc', u2, u3⟩ := h4 u hup
          cases u2
          obtain ⟨b1, b2, b3, b4⟩ := stale_ok hg u.deps m.ds hi
          obtain ⟨g1, g2⟩ := goodL_split _ _ h3
          rw [hup] at g2
          split
          · have k0 := GoodL.step b2 (Nat.le_refl m.next) _ g2
            obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := rerunUpd_ok h hg i a.f pc u { m with ds := (stale g u.deps m.ds).2 } b3 k0
            refine ⟨(bring_step b2 b3).trans a1, ⟨ref, some pc, rfl, h2, ?_, fun u' hu' => ?_⟩, ?_, a3, fun hx => by rw [a2] at hx; exact absurd hx (Nat.succ_ne_self _)⟩
            · exact goodL_append (GoodL.step (b2.trans a1.vs) a1.next _ g1) a6
            · cases hu'
              obtain ⟨el', arg, ks, m0, hd, dc, hcall⟩ := u3.called
              exact ⟨a5, pc, rfl, ⟨el', arg, ks, m0, hd, dc, by rw [a4]; exact hcall⟩, _, _, b3, VerStep.refl (curVer_le a1.inv),
                Or.inr ⟨u, _, rfl, k0, a4.symm, rfl, rfl⟩⟩
            · have hv : (DSt.use (some a)).vis = .use a.f (some (u.fn, u.prev)) a.destroy := by simp [DSt.vis, hup]
              have hs : since m (rerunUpd g h i a.f pc u { m with ds := (stale g u.deps m.ds).2 }).2 =
                since { m with ds := (stale g u.deps m.ds).2 } (rerunUpd g h i a.f pc u { m with ds := (stale g u.deps m.ds).2 }).2 := rfl
              have hv' : (DSt.use (some { a with upd := some (rerunUpd g h i a.f pc u { m with ds := (stale g u.deps m.ds).2 }).1 })).vis =
                .use a.f (some (u.fn, (rerunUpd g h i a.f pc u { m with ds := (stale g u.deps m.ds).2 }).1.prev)) a.destroy := by
                simp [DSt.vis, a4]
              dsimp only
              rw [hv, hv', hs]
              rcases a8 with ⟨_, c1, c2⟩ | ⟨v, c0, c1, c2, _⟩ | ⟨v, c0, c1, c2, _⟩
              · rw [c1, c2]; exact .idle _
              · rw [c1, c2]; exact .same _ _ _ _ v c0
              · rw [c1, c2]; exact .update _ _ _ _ v c0
          · exact PhaseOK.checked h (s := .use (some a)) ⟨ref, some pc, rfl, h2, h3, h4⟩ b1 b2 b3

/-! ### Phase 3: the user effects -/

/-- The visit of the effects below an action. -/
theorem visitApp_ok (hg : g.Acyclic) (a : App V X) (m : Mem V X R) (hi : Inv g m.ds) (hk : GoodL m.ds m.next a.below) :
    VisitOK (g := g) a.below m (visitApp g h a m).1.below (visitApp g h a m).2 ∧ (visitApp g h a m).1.f = a.f ∧
    (visitApp g h a m).1.deps = a.deps ∧ (visitApp g h a m).1.destroy = a.destroy ∧
    (visitApp g h a m).1.upd = a.upd.map (fun u => { u with kids := (visitL g h u.kids (visitL g h a.kids m).2).1 }) ∧
    ((visitApp g h a m).2.runs = m.runs → (visitApp g h a m).1 = a) := by
  have happ : ∀ (x y : List (Eff V X)) (n : Mem V X R), visitL g h (x ++ y) n =
      ((visitL g h x n).1 ++ (visitL g h y (visitL g h x n).2).1, (visitL g h y (visitL g h x n).2).2) := by
    intro x y
    induction x with
    | nil => intro n; simp [visitL]
    | cons e es ih => intro n; simp only [List.cons_append, visitL]; rw [ih]
  have q := visitL_ok h hg a.below m hi hk
  have hq : visitL g h a.below m = ((visitApp g h a m).1.below, (visitApp g h a m).2) := by
    unfold App.below visitApp
    cases hup : a.upd with
    | none => simp [happ, visitL]
    | some u => simp [happ]
  rw [hq] at q
  refine ⟨q, ?_, ?_, ?_, ?_, fun hrun => ?_⟩
  · unfold visitApp; cases a.upd <;> rfl
  · unfold visitApp; cases a.upd <;> rfl
  · unfold visitApp; cases a.upd <;> rfl
  · unfold visitApp; cases hup : a.upd <;> simp [hup]
  · unfold visitApp at hrun ⊢
    cases hup : a.upd with
    | none =>
      rw [hup] at hrun
      have k1 := visitL_ok h hg a.kids m hi (goodL_split _ _ hk).1
      have := (k1.quiet hrun).1
      dsimp only; rw [this]
      cases a; simp_all
    | some u =>
      rw [hup] at hrun
      have hk2 := (goodL_split _ _ hk).2
      rw [hup] at hk2
      have k1 := visitL_ok h hg a.kids m hi (goodL_split _ _ hk).1
      have k2 := visitL_ok h hg u.kids _ k1.step.inv (GoodL.step k1.step.vs k1.step.next _ hk2)
      dsimp only at hrun ⊢
      have r1 : (visitL g h a.kids m).2.runs = m.runs := Nat.le_antisymm (hrun ▸ k2.step.runs) k1.step.runs
      rw [(k1.quiet r1).1]
      rw [(k2.quiet (by rw [hrun, r1])).1]
      cases a; simp_all

theorem stepC_ok (hg : g.Acyclic) (el i : Nat) (dir : Dir V X) (s : DSt V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hs : s.Good g h el i dir m.ds m.next) :
    PhaseOK g h el i dir s m (stepC g h el i dir s m).1 (stepC g h el i dir s m).2 := by
  have hr := PhaseOK.refl h hi hs
  unfold stepC
  split
  · exact hr
  · match s, hs with
    | .use none, ⟨ref, p, h1⟩ =>
      subst h1
      dsimp only
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := applyUse_ok h hg i el ref p m hi
      refine ⟨a1, ⟨ref, p, rfl, a4, ?_, fun u hu => ⟨(a6 u hu).1, (a6 u hu).2.2.2⟩⟩, ?_, a3, fun hx => by rw [a2] at hx; exact absurd hx (Nat.succ_ne_self _)⟩
      · refine goodL_append a5 ?_
        cases hup : (applyUse g h i el ref p m).1.upd with
        | none => exact goodL_nil _ _
        | some u => exact (a6 u hup).2.1
      · rcases a7 with ⟨c1, c2, c3⟩ | ⟨arg, c1, c2⟩ | ⟨arg, v, c1, c2⟩
        · rw [c1]; simp only [DSt.vis, c2, c3, Option.map_none]; exact .fail _
        · rw [c1]; simp only [DSt.vis, c2, Option.map_none]; exact .call _ _ _
        · rw [c1]
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp c2
          simp only [DSt.vis, hu, Option.map_some, (a6 u hu).2.2.1]
          exact .callUpd _ _ _ _ _
    | .use (some a), hs =>
      obtain ⟨ref, p, h1, h2, h3, h4⟩ := hs
      subst h1
      dsimp only
      have hst : stale g a.deps m.ds = (false, m.ds) := by rw [h2]; rfl
      rw [hst]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨q, c1, c2, c3, c4, c5⟩ := visitApp_ok h hg a m hi h3
      refine ⟨q.step.mono for_user, ⟨ref, p, rfl, c2.trans h2, q.good, fun u hu => ?_⟩, ?_, q.exc, fun hrun => ?_⟩
      · rw [c4] at hu
        cases hup : a.upd with
        | none => rw [hup] at hu; cases hu
        | some u0 =>
          rw [hup] at hu
          cases hu
          obtain ⟨u1, pc, u2, u3⟩ := h4 u0 hup
          have := u3.step h q.step.vs
          rw [c1]
          exact ⟨u1.step q.step.vs, pc, u2, this.called, this.last⟩
      · rw [show proj i (since m (visitApp g h a m).2) = [] from proj_user q.step.since.2]
        have : (DSt.use (some (visitApp g h a m).1)).vis = (DSt.use (some a)).vis := by
          simp only [DSt.vis, c1, c3, c4, Option.map_map]
          cases a.upd <;> rfl
        rw [this]; exact .idle _
      · obtain ⟨_, d2, d3, _⟩ := q.quiet hrun
        exact ⟨by rw [c5 hrun], d2, d3⟩
    | .att a, hs =>
      obtain ⟨e, h1, h2, h3, h4⟩ := hs
      subst h1
      dsimp only
      cases hc : a.child with
      | none => exact hr
      | some c =>
        dsimp only
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hc
        have q := visit_ok h hg c m hi c4 c5
        have hstep : Step g (For i) m (visit g h c m).2 := q.step.mono (fun v hv => by
          rcases hv with hv | hv | hv
          · exact for_user v hv
          · subst hv; rw [c1]; exact Or.inr rfl
          · subst hv; rw [c1]; exact Or.inr rfl)
        refine ⟨hstep, ⟨e, rfl, h2.step hstep.vs, fun hr => ?_, fun c' hc' => ?_⟩, ?_, q.exc, fun hrun => ?_⟩
        · obtain ⟨m0, b1, b2, b3⟩ := h3 hr; exact ⟨m0, b1, b2, b3.trans hstep.vs⟩
        · cases hc'
          refine ⟨q.same.2.1.trans c1, q.same.2.2.trans c2, by rw [q.same.1]; exact Nat.lt_of_lt_of_le c3 hstep.next, q.vr, q.good, c6, fun hr => ?_⟩
          rcases q.life with ⟨_, d2, d3, _⟩ | ⟨_, d2, _⟩
          · rw [d3, q.same.2.2]
            obtain ⟨m0, b1, b2, b3⟩ := c7 (by rw [← d2]; exact hr)
            exact ⟨m0, b1, b2, b3.trans hstep.vs⟩
          · rw [q.same.2.2]; exact d2
        · have hv : (DSt.att a).vis = .att a.cur (some (c.id, c.ran, c.td.isSome)) := by simp [DSt.vis, hc, Eff.vis]
          rw [hv]
          simp only [DSt.vis, Option.map_some, Eff.vis, q.same.1]
          rcases q.life with ⟨d1, d2, _, d4, _⟩ | ⟨d1, _, t1, t2, d2, d3, _, t3, t4, d4, d5, d6⟩
          · rw [proj_user d1.since.2, d2, d4]; exact .idle _
          · rw [d2, d4, proj_append, proj_append, proj_append, proj_user d3, proj_print d5, c1, proj_td, d1]
            have : proj i (.run (.attach i a.cur el) c.id :: t4) = [.run (.attach i a.cur el) c.id] := by
              have := proj_append i [.run (.attach i a.cur el) c.id] t4
              rw [proj_print d6] at this
              simpa [proj, Ev.dirOf] using this
            rw [this, List.nil_append, List.nil_append]
            exact .run _ _ _ _ _
        · obtain ⟨d1, d2, d3, _⟩ := q.quiet hrun
          refine ⟨?_, d2, d3⟩
          rw [d1]
          cases a; simp_all

end SvelteReactivity.Pkg14ElementDirectives06
