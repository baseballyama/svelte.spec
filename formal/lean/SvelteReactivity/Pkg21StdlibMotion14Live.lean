/-
  Annex D.1, package 21-stdlib-motion-14: what every step does to the signals, to the recorded
  dependencies and to the effect of the attachment (sec-isdirty, sec-processbatch, sec-fromaction).
-/
import SvelteReactivity.Pkg21StdlibMotion14Life

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg21StdlibMotion14

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg14ElementDirectives06
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (E : Env V X)

/-- What every step does to the memory: versions only grow, the deriveds stay consistent, and events are
  appended. -/
structure St (g : XGraph V X R) (a b : W V X R) : Prop where
  vs : VerStep a.m.ds b.m.ds
  inv : Inv g b.m.ds
  next : a.m.next ≤ b.m.next
  runs : a.m.runs ≤ b.m.runs
  log : ∃ l, b.log = a.log ++ l

theorem St.refl {a : W V X R} (hi : Inv g a.m.ds) : St g a a :=
  ⟨VerStep.refl (curVer_le hi), hi, Nat.le_refl _, Nat.le_refl _, [], by simp⟩

theorem St.trans {a b c : W V X R} (h1 : St g a b) (h2 : St g b c) : St g a c := by
  obtain ⟨l1, e1⟩ := h1.log
  obtain ⟨l2, e2⟩ := h2.log
  exact ⟨h1.vs.trans h2.vs, h2.inv, Nat.le_trans h1.next h2.next, Nat.le_trans h1.runs h2.runs, l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩

/-- The events of the attachments are appended too. -/
theorem St.own {a b : W V X R} (h : St g a b) : ∃ l, Pkg21StdlibMotion14.own b.log = Pkg21StdlibMotion14.own a.log ++ l := by
  obtain ⟨l, hl⟩ := h.log
  exact ⟨_, by rw [hl, own_append]⟩

theorem st_on {P : Ev V X → Prop} {w : W V X R} {m : Mem V X R} (h : Step g P w.off m) : St g w (w.on m) :=
  ⟨h.vs, h.inv, h.next, h.runs, _, rfl⟩

theorem st_push {w : W V X R} (hi : Inv g w.m.ds) (e : CEv V X) : St g w (w.push e) :=
  ⟨VerStep.refl (curVer_le hi), hi, Nat.le_refl _, Nat.le_refl _, [e], rfl⟩

theorem st_raise {w : W V X R} (hi : Inv g w.m.ds) (x : X) : St g w (w.raise x) :=
  ⟨VerStep.refl (curVer_le hi), hi, Nat.le_refl _, Nat.le_refl _, [], (List.append_nil _).symm⟩

theorem st_tick {w : W V X R} (hi : Inv g w.m.ds) : St g w w.tick :=
  ⟨VerStep.refl (curVer_le hi), hi, Nat.le_refl _, Nat.le_succ _, [], (List.append_nil _).symm⟩

theorem st_bring {w : W V X R} {d : DS V X R} (hv : VerStep w.m.ds d) (hi : Inv g d) : St g w (w.bring d) :=
  ⟨hv, hi, Nat.le_refl _, Nat.le_refl _, [], (List.append_nil _).symm⟩

/-! ### Calls -/

/-- What a call does. -/
structure CallOK (acc : List (Dep (Except X V))) (ks : List (Eff V X)) (w : W V X R) (c : CR V X R) : Prop where
  st : St g w c.w
  vr : VR w.m.ds acc → VR c.w.m.ds c.acc
  sub : ∃ t, c.acc = acc ++ t
  good : GoodL w.m.ds w.m.next ks → GoodL c.w.m.ds c.w.m.next c.kids
  runs : c.w.m.runs = w.m.runs
  exc : c.w.m.exc = w.m.exc

theorem callR_ok (hg : g.Acyclic) (tr act : Bool) (r : Role) (f this : V) (args : List V) (acc : List (Dep (Except X V)))
    (ks : List (Eff V X)) (w : W V X R) (hi : Inv g w.m.ds) :
    CallOK (g := g) acc ks w (callR g E tr act r f this args acc ks w) ∧
    (callR g E tr act r f this args acc ks w).acc =
      (exec g E.h tr act (E.call f this args) acc ks (w.push (.call r f this args)).off).acc ∧
    (callR g E tr act r f this args acc ks w).w.m.ds =
      (exec g E.h tr act (E.call f this args) acc ks (w.push (.call r f this args)).off).m.ds := by
  have k := exec_ok E.h hg tr act (E.call f this args) acc ks (w.push (.call r f this args)).off hi
  have k2 : GoodL w.m.ds w.m.next ks → _ := k.good
  have s1 : St g w ((w.push (.call r f this args)).on (exec g E.h tr act (E.call f this args) acc ks (w.push (.call r f this args)).off).m) :=
    (st_push hi _).trans (st_on k.step)
  unfold callR
  dsimp only
  split
  · exact ⟨⟨s1.trans (st_push s1.inv _), k.vr, k.sub, k2, k.runs, k.exc⟩, rfl, rfl⟩
  · exact ⟨⟨s1.trans (st_push s1.inv _), k.vr, k.sub, k2, k.runs, k.exc⟩, rfl, rfl⟩

/-- `deps` are the dependencies that a run recorded which called `fn`, and perhaps `update` after it: `s` is
  a signal that this call of `fn` read (`reads`), and nothing has changed the versions backwards since. -/
def Read (g : XGraph V X R) (E : Env V X) (c : V) (deps : List (Dep (Except X V))) (s : Sig) (d : DS V X R) : Prop :=
  ∃ (m0 : Mem V X R) (t : List (Dep (Except X V))), Inv g m0.ds ∧
    deps = (exec g E.h true true (E.call c E.h.undef []) [] [] m0).acc ++ t ∧
    VerStep (exec g E.h true true (E.call c E.h.undef []) [] [] m0).m.ds d ∧
    s ∈ reads (g := g) true true (E.call c E.h.undef []) m0

/-- `deps` come from such a run. -/
def FromFn (g : XGraph V X R) (E : Env V X) (fn : Option V) (deps : List (Dep (Except X V))) (d : DS V X R) : Prop :=
  ∀ c, fn = some c → ∃ (m0 : Mem V X R) (t : List (Dep (Except X V))), Inv g m0.ds ∧
    deps = (exec g E.h true true (E.call c E.h.undef []) [] [] m0).acc ++ t ∧
    VerStep (exec g E.h true true (E.call c E.h.undef []) [] [] m0).m.ds d

theorem FromFn.step {fn : Option V} {deps : List (Dep (Except X V))} {d d' : DS V X R} (h : FromFn g E fn deps d)
    (hv : VerStep d d') : FromFn g E fn deps d' := fun c hc => by
  obtain ⟨m0, t, h1, h2, h3⟩ := h c hc
  exact ⟨m0, t, h1, h2, h3.trans hv⟩

theorem FromFn.more {fn : Option V} {deps t : List (Dep (Except X V))} {d : DS V X R} (h : FromFn g E fn deps d) :
    FromFn g E fn (deps ++ t) d := fun c hc => by
  obtain ⟨m0, t', h1, h2, h3⟩ := h c hc
  exact ⟨m0, t' ++ t, h1, by rw [h2, List.append_assoc], h3⟩

theorem callFn_ok (hg : g.Acyclic) (tr : Bool) (fn : Option V) (acc : List (Dep (Except X V)))
    (ks : List (Eff V X)) (w : W V X R) (hi : Inv g w.m.ds) :
    CallOK (g := g) acc ks w (callFn g E tr fn acc ks w) := by
  cases fn with
  | none => exact ⟨St.refl hi, id, ⟨[], by simp [callFn]⟩, id, rfl, rfl⟩
  | some c => exact (callR_ok E hg tr true .fn c E.h.undef [] acc ks w hi).1

theorem callFn_from (hg : g.Acyclic) (fn : Option V) (w : W V X R) (hi : Inv g w.m.ds) :
    FromFn g E fn (callFn g E true fn [] [] w).acc (callFn g E true fn [] [] w).w.m.ds := by
  intro c hc
  subst hc
  obtain ⟨h1, h2, h3⟩ := callR_ok E hg true true .fn c E.h.undef [] [] [] w hi
  refine ⟨(w.push (.call .fn c E.h.undef [])).off, [], hi, by rw [List.append_nil]; exact h2, ?_⟩
  show VerStep _ (callR g E true true .fn c E.h.undef [] [] [] w).w.m.ds
  rw [h3]
  exact VerStep.refl (curVer_le (by rw [← h3]; exact h1.st.inv))

/-! ### The effect of the attachment -/

/-- What holds of the effect of the attachment in every page: valid records, and the render effect has
  recorded what `fn` read. -/
def Kid.Good (g : XGraph V X R) (E : Env V X) (d : DS V X R) (n : Nat) : Kid V X → Prop
  | .plain e => VR d e.deps ∧ GoodL d n e.kids
  | .conv _ _ none => True
  | .conv _ fn (some ap) => ap.deps = [] ∧ GoodL d n ap.kids ∧
      ∀ u, ap.upd = some u → VR d u.deps ∧ GoodL d n u.kids ∧ FromFn g E fn u.deps d

theorem Kid.Good.step {d d' : DS V X R} {n n' : Nat} (hv : VerStep d d') (hn : n ≤ n') : ∀ {k : Kid V X}, k.Good g E d n → k.Good g E d' n'
  | .plain _, h => ⟨h.1.step hv, GoodL.step hv hn _ h.2⟩
  | .conv _ _ none, _ => trivial
  | .conv _ _ (some _), h => ⟨h.1, GoodL.step hv hn _ h.2.1, fun u hu =>
      ⟨(h.2.2 u hu).1.step hv, GoodL.step hv hn _ (h.2.2 u hu).2.1, (h.2.2 u hu).2.2.step E hv⟩⟩

/-- The same for the attach tag; before the first run of the block effect there is no attachment. -/
def Tag.Good (g : XGraph V X R) (E : Env V X) (d : DS V X R) (n : Nat) (t : Tag V X) : Prop :=
  VR d t.deps ∧ (∀ k, t.kid = some k → k.Good g E d n) ∧ (t.ran = false → t.kid = none)

theorem Tag.Good.step {d d' : DS V X R} {n n' : Nat} (hv : VerStep d d') (hn : n ≤ n') {t : Tag V X} (h : t.Good g E d n) : t.Good g E d' n' :=
  ⟨h.1.step hv, fun k hk => (h.2.1 k hk).step E hv hn, h.2.2⟩

theorem apply_ok (hg : g.Acyclic) (a : V) (fn : Option V) (w : W V X R) (hi : Inv g w.m.ds) :
    St g w (apply g E a fn w).2 ∧ (Kid.conv a fn (some (apply g E a fn w).1)).Good g E (apply g E a fn w).2.m.ds (apply g E a fn w).2.m.next ∧
    (apply g E a fn w).2.m.runs = w.m.runs + 1 := by
  have hdeps := (apply_spec g E a fn w).1
  suffices St g w (apply g E a fn w).2 ∧ GoodL (apply g E a fn w).2.m.ds (apply g E a fn w).2.m.next (apply g E a fn w).1.kids ∧
      (∀ u, (apply g E a fn w).1.upd = some u → VR (apply g E a fn w).2.m.ds u.deps ∧
        GoodL (apply g E a fn w).2.m.ds (apply g E a fn w).2.m.next u.kids ∧ FromFn g E fn u.deps (apply g E a fn w).2.m.ds) ∧
      (apply g E a fn w).2.m.runs = w.m.runs + 1 from
    ⟨this.1, ⟨hdeps, this.2.1, this.2.2.1⟩, this.2.2.2⟩
  clear hdeps
  have t0 := st_tick hi
  have p := callFn_ok E hg false fn [] [] w.tick t0.inv
  have pg := p.good (goodL_nil _ _)
  have pr : (callFn g E false fn [] [] w.tick).w.m.runs = w.m.runs + 1 := p.runs
  unfold apply
  dsimp only
  generalize callFn g E false fn [] [] w.tick = P at p pg pr ⊢
  cases P.res with
  | error x => exact ⟨(t0.trans p.st).trans (st_raise p.st.inv x), pg, fun u hu => (by cases hu), pr⟩
  | ok v =>
    dsimp only
    have c := (callR_ok E hg false true .action a E.h.undef [E.el, v] P.acc P.kids P.w p.st.inv).1
    have cg := c.good pg
    have cr := c.runs.trans pr
    generalize callR g E false true .action a E.h.undef [E.el, v] P.acc P.kids P.w = C at c cg cr ⊢
    cases C.res with
    | error x => exact ⟨((t0.trans p.st).trans c.st).trans (st_raise c.st.inv x), cg, fun u hu => (by cases hu), cr⟩
    | ok r =>
      dsimp only
      cases E.method E.updateOf r with
      | none => exact ⟨(t0.trans p.st).trans c.st, cg, fun u hu => (by cases hu), cr⟩
      | some u =>
        dsimp only
        have q := callFn_ok E hg true fn [] [] C.w c.st.inv
        have qf := callFn_from E hg fn C.w c.st.inv
        have qv := q.vr (vr_nil _)
        have qk := q.good (goodL_nil _ _)
        have qr := q.runs.trans cr
        generalize callFn g E true fn [] [] C.w = Q at q qf qv qk qr ⊢
        have cg' := GoodL.step q.st.vs q.st.next _ cg
        cases Q.res with
        | error x => exact ⟨(((t0.trans p.st).trans c.st).trans q.st).trans (st_raise q.st.inv x), cg', fun u hu => (by cases hu), qr⟩
        | ok _ =>
          refine ⟨((t0.trans p.st).trans c.st).trans q.st, cg', fun u' hu => ?_, qr⟩
          cases hu
          exact ⟨qv, qk, qf⟩

theorem rerun_ok (hg : g.Acyclic) (fn : Option V) (u : Upd V X) (w : W V X R) (hi : Inv g w.m.ds) (hk : GoodL w.m.ds w.m.next u.kids) :
    St g w (rerun g E fn u w).2 ∧ VR (rerun g E fn u w).2.m.ds (rerun g E fn u w).1.deps ∧
    GoodL (rerun g E fn u w).2.m.ds (rerun g E fn u w).2.m.next (rerun g E fn u w).1.kids ∧
    FromFn g E fn (rerun g E fn u w).1.deps (rerun g E fn u w).2.m.ds ∧ (rerun g E fn u w).2.m.runs = w.m.runs + 1 := by
  obtain ⟨k1, k2, _, _⟩ := killL_ok E.h hg u.kids w.off hi hk
  have s0 : St g w (w.on (killL g E.h u.kids w.off)) := st_on k1
  have s1 := s0.trans (st_tick s0.inv)
  have r1 : (w.on (killL g E.h u.kids w.off)).tick.m.runs = w.m.runs + 1 := congrArg (· + 1) k2
  unfold rerun
  dsimp only
  generalize (w.on (killL g E.h u.kids w.off)).tick = w1 at s1 r1 ⊢
  have p := callFn_ok E hg true fn [] [] w1 s1.inv
  have pf := callFn_from E hg fn w1 s1.inv
  have pv := p.vr (vr_nil _)
  have pk := p.good (goodL_nil _ _)
  have pr := p.runs.trans r1
  generalize callFn g E true fn [] [] w1 = P at p pf pv pk pr ⊢
  cases P.res with
  | error x => exact ⟨(s1.trans p.st).trans (st_raise p.st.inv x), pv, pk, pf, pr⟩
  | ok v =>
    dsimp only
    have c := (callR_ok E hg true true .update u.f E.h.undef [v] P.acc P.kids P.w p.st.inv).1
    have cv := c.vr pv
    have cg := c.good pk
    have cr := c.runs.trans pr
    obtain ⟨t, ct⟩ := c.sub
    generalize callR g E true true .update u.f E.h.undef [v] P.acc P.kids P.w = C at c cv cg cr ct ⊢
    have cf : FromFn g E fn C.acc C.w.m.ds := by rw [ct]; exact (pf.step E c.st.vs).more E
    cases C.res with
    | error x => exact ⟨((s1.trans p.st).trans c.st).trans (st_raise c.st.inv x), cv, cg, cf, cr⟩
    | ok _ => exact ⟨(s1.trans p.st).trans c.st, cv, cg, cf, cr⟩

theorem killKid_ok (hg : g.Acyclic) (k : Kid V X) (w : W V X R) (hi : Inv g w.m.ds) (hk : k.Good g E w.m.ds w.m.next) :
    St g w (killKid g E k w) ∧ (killKid g E k w).m.runs = w.m.runs ∧ (killKid g E k w).m.exc = w.m.exc := by
  unfold killKid
  match k with
  | .plain e =>
    obtain ⟨k1, k2, k3, _⟩ := kill_ok E.h hg e w.off hi hk.2
    exact ⟨(st_on k1).trans (st_push k1.inv _), k2, k3⟩
  | .conv _ _ none => exact ⟨st_push hi _, rfl, rfl⟩
  | .conv _ fn (some ap) =>
    dsimp only
    obtain ⟨_, h2, h3⟩ := hk
    have s : St g w (killSubs g E ap w) ∧ (killSubs g E ap w).m.runs = w.m.runs ∧ (killSubs g E ap w).m.exc = w.m.exc := by
      obtain ⟨k1, k2, k3, _⟩ := killL_ok E.h hg ap.kids w.off hi h2
      unfold killSubs
      dsimp only
      cases hu : ap.upd with
      | none => exact ⟨st_on k1, k2, k3⟩
      | some u =>
        obtain ⟨_, g2, _⟩ := h3 u hu
        obtain ⟨j1, j2, j3, _⟩ := killL_ok E.h hg u.kids (w.on (killL g E.h ap.kids w.off)).off k1.inv (GoodL.step k1.vs k1.next _ g2)
        exact ⟨(st_on k1).trans (st_on j1), j2.trans k2, j3.trans k3⟩
    obtain ⟨s1, s2, s3⟩ := s
    unfold killAp
    cases ap.destroy with
    | none => exact ⟨s1.trans (st_push s1.inv _), s2, s3⟩
    | some d =>
      have c := (callR_ok E hg false false .destroy d E.tdThis [] [] [] (killSubs g E ap w) s1.inv).1
      exact ⟨(s1.trans c.st).trans (st_push c.st.inv _), c.runs.trans s2, c.exc.trans s3⟩

theorem killOpt_ok (hg : g.Acyclic) (t : Tag V X) (w : W V X R) (hi : Inv g w.m.ds) (hk : t.Good g E w.m.ds w.m.next) :
    St g w (killOpt g E t.kid w) ∧ (killOpt g E t.kid w).m.runs = w.m.runs ∧ (killOpt g E t.kid w).m.exc = w.m.exc := by
  cases h : t.kid with
  | none => exact ⟨St.refl hi, rfl, rfl⟩
  | some k => exact killKid_ok E hg k w hi (hk.2.1 k h)

theorem newKid_ok (f : V) (w : W V X R) (hi : Inv g w.m.ds) :
    St g w (newKid E f w).2 ∧ (newKid E f w).1.Good g E (newKid E f w).2.m.ds (newKid E f w).2.m.next ∧ (newKid E f w).2.m.runs = w.m.runs := by
  unfold newKid
  split
  · exact ⟨st_push hi _, trivial, rfl⟩
  · exact ⟨⟨VerStep.refl (curVer_le hi), hi, Nat.le_succ _, Nat.le_refl _, _, rfl⟩, ⟨vr_nil _, goodL_nil _ _⟩, rfl⟩

theorem evalTag_ok (hg : g.Acyclic) (e : Code V X) (t : Tag V X) (w : W V X R) (hi : Inv g w.m.ds) (ht : t.Good g E w.m.ds w.m.next) :
    St g w (evalTag g E e t w).2 ∧ (evalTag g E e t w).1.Good g E (evalTag g E e t w).2.m.ds (evalTag g E e t w).2.m.next ∧
    (evalTag g E e t w).2.m.runs = w.m.runs + 1 ∧ (evalTag g E e t w).1.ran = true := by
  have o := exec_ok E.h hg true false e [] [] w.tick.off hi
  have ov := o.vr (vr_nil _)
  have s1 : St g w (w.on (exec g E.h true false e [] [] w.tick.off).m) :=
    ⟨o.step.vs, o.step.inv, o.step.next, Nat.le_trans (Nat.le_succ _) o.step.runs, _, rfl⟩
  have r1 : (w.on (exec g E.h true false e [] [] w.tick.off).m).m.runs = w.m.runs + 1 := o.runs
  have ov : VR (w.on (exec g E.h true false e [] [] w.tick.off).m).m.ds (exec g E.h true false e [] [] w.tick.off).acc := ov
  unfold evalTag
  dsimp only
  generalize (w.on (exec g E.h true false e [] [] w.tick.off).m) = w1 at s1 r1 ov ⊢
  have t1 := ht.step E s1.vs s1.next
  split
  · exact ⟨s1.trans (st_raise s1.inv _), ⟨ov, t1.2.1, fun h => by cases h⟩, r1, rfl⟩
  · rename_i f hf
    have s2 := s1.trans (st_push s1.inv (.expr f))
    split
    · exact ⟨s2, ⟨ov, t1.2.1, fun h => by cases h⟩, r1, rfl⟩
    · obtain ⟨k1, k2, _⟩ := killOpt_ok E hg t (w1.push (.expr f)) s2.inv t1
      split
      · obtain ⟨n1, n2, n3⟩ := newKid_ok E f (killOpt g E t.kid (w1.push (.expr f))) k1.inv
        refine ⟨(s2.trans k1).trans n1, ⟨ov.step (k1.vs.trans n1.vs), fun k hk => ?_, fun h => by cases h⟩, n3.trans (k2.trans r1), rfl⟩
        cases hk; exact n2
      · exact ⟨s2.trans k1, ⟨ov.step k1.vs, fun k hk => (by cases hk), fun h => by cases h⟩, k2.trans r1, rfl⟩

theorem visitAp_ok (hg : g.Acyclic) (a : V) (fn : Option V) (ap : Ap V X) (w : W V X R) (hi : Inv g w.m.ds)
    (hk : (Kid.conv a fn (some ap)).Good g E w.m.ds w.m.next) :
    St g w (visitAp g E ap w).2 ∧ (Kid.conv a fn (some (visitAp g E ap w).1)).Good g E (visitAp g E ap w).2.m.ds (visitAp g E ap w).2.m.next ∧
    ((visitAp g E ap w).2.m.runs = w.m.runs → (visitAp g E ap w).1 = ap ∧ Frame w.m.ds (visitAp g E ap w).2.m.ds) := by
  obtain ⟨h1, h2, h3⟩ := hk
  have q := visitL_ok E.h hg ap.kids w.off hi h2
  have s1 : St g w (w.on (visitL g E.h ap.kids w.off).2) := st_on q.step
  unfold visitAp
  dsimp only
  cases hu : ap.upd with
  | none =>
    refine ⟨s1, ⟨h1, q.good, fun u h => by cases h⟩, fun hr => ?_⟩
    obtain ⟨q1, _, q3, _⟩ := q.quiet hr
    exact ⟨by dsimp only; rw [q1, ← hu], q3⟩
  | some u =>
    obtain ⟨g1, g2, g3⟩ := h3 u hu
    have q' := visitL_ok E.h hg u.kids (w.on (visitL g E.h ap.kids w.off).2).off s1.inv (GoodL.step s1.vs s1.next _ g2)
    have s2 : St g (w.on (visitL g E.h ap.kids w.off).2) ((w.on (visitL g E.h ap.kids w.off).2).on (visitL g E.h u.kids (w.on (visitL g E.h ap.kids w.off).2).off).2) := st_on q'.step
    refine ⟨s1.trans s2, ⟨h1, GoodL.step s2.vs s2.next _ q.good, fun u' h => ?_⟩, fun hr => ?_⟩
    · cases h
      exact ⟨(g1.step s1.vs).step s2.vs, q'.good, (g3.step E s1.vs).step E s2.vs⟩
    · have r1 := s1.runs
      have r2 := s2.runs
      dsimp only at hr
      have e1 : (w.on (visitL g E.h ap.kids w.off).2).m.runs = w.m.runs := by omega
      have e2 : ((w.on (visitL g E.h ap.kids w.off).2).on (visitL g E.h u.kids (w.on (visitL g E.h ap.kids w.off).2).off).2).m.runs = (w.on (visitL g E.h ap.kids w.off).2).m.runs := by omega
      obtain ⟨q1, _, q3, _⟩ := q.quiet e1
      obtain ⟨q1', _, q3', _⟩ := q'.quiet e2
      refine ⟨?_, q3.trans q3'⟩
      dsimp only
      rw [q1, q1', ← hu]

/-! ### Rounds and operations -/

/-- What a phase does. `quiet`: a phase that runs no effect leaves everything as it was, but for deriveds
  that have been brought up to date. -/
structure PhOK (t : Tag V X) (w : W V X R) (r : Tag V X × W V X R) : Prop where
  st : St g w r.2
  good : r.1.Good g E r.2.m.ds r.2.m.next
  quiet : r.2.m.runs = w.m.runs → r.1 = t ∧ Frame w.m.ds r.2.m.ds

theorem stale_quiet (hg : g.Acyclic) {t : Tag V X} {w : W V X R} (hi : Inv g w.m.ds) (ht : t.Good g E w.m.ds w.m.next)
    (l : List (Dep (Except X V))) : PhOK (g := g) E t w (t, w.bring (stale g l w.m.ds).2) := by
  obtain ⟨h1, h2, h3, _⟩ := stale_ok hg l w.m.ds hi
  exact ⟨st_bring h2 h3, ht.step E h2 (Nat.le_refl _), fun _ => ⟨rfl, h1⟩⟩

theorem same_ok {t : Tag V X} {w : W V X R} (hi : Inv g w.m.ds) (ht : t.Good g E w.m.ds w.m.next) : PhOK (g := g) E t w (t, w) :=
  ⟨St.refl hi, ht, fun _ => ⟨rfl, Frame.refl _⟩⟩

theorem stepA_ok (hg : g.Acyclic) (e : Code V X) (t : Tag V X) (w : W V X R) (hi : Inv g w.m.ds) (ht : t.Good g E w.m.ds w.m.next) :
    PhOK (g := g) E t w (stepA g E e t w) := by
  unfold stepA
  split
  · exact same_ok E hi ht
  · split
    · obtain ⟨h1, h2, h3, _⟩ := evalTag_ok E hg e t w hi ht
      exact ⟨h1, h2, fun h => by omega⟩
    · have q := stale_quiet E hg hi ht t.deps
      dsimp only
      split
      · obtain ⟨h1, h2, h3, _⟩ := evalTag_ok E hg e t (w.bring (stale g t.deps w.m.ds).2) q.st.inv q.good
        exact ⟨q.st.trans h1, h2, fun h => by rw [h3] at h; exact absurd h (Nat.succ_ne_self _)⟩
      · exact q

theorem stepB_ok (hg : g.Acyclic) (t : Tag V X) (w : W V X R) (hi : Inv g w.m.ds) (ht : t.Good g E w.m.ds w.m.next) :
    PhOK (g := g) E t w (stepB g E t w) := by
  unfold stepB
  split
  · exact same_ok E hi ht
  · split
    · rename_i a fn ap hk
      split
      · rename_i u hu
        have q := stale_quiet E hg hi ht u.deps
        dsimp only
        split
        · obtain ⟨k1, k2, k3⟩ := q.good.2.1 _ hk
          obtain ⟨g1, g2, g3⟩ := k3 u hu
          obtain ⟨h1, h2, h3, h4, h5⟩ := rerun_ok E hg fn u (w.bring (stale g u.deps w.m.ds).2) q.st.inv g2
          refine ⟨q.st.trans h1, ⟨q.good.1.step h1.vs, fun k hk' => ?_, fun h => absurd (q.good.2.2 h) (by dsimp only; rw [hk]; simp)⟩, fun h => by rw [h5] at h; exact absurd h (Nat.succ_ne_self _)⟩
          cases hk'
          exact ⟨k1, GoodL.step h1.vs h1.next _ k2, fun u' hu' => by cases hu'; exact ⟨h2, h3, h4⟩⟩
        · exact q
      · exact same_ok E hi ht
    · exact same_ok E hi ht

theorem stepC_ok (hg : g.Acyclic) (t : Tag V X) (w : W V X R) (hi : Inv g w.m.ds) (ht : t.Good g E w.m.ds w.m.next) :
    PhOK (g := g) E t w (stepC g E t w) := by
  unfold stepC
  split
  · exact same_ok E hi ht
  · split
    · rename_i a fn hk
      obtain ⟨h1, h2, h3⟩ := apply_ok E hg a fn w hi
      refine ⟨h1, ⟨ht.1.step h1.vs, fun k hk' => (by cases hk'; exact h2), fun h => absurd (ht.2.2 h) (by rw [hk]; simp)⟩, fun h => ?_⟩
      dsimp only at h; rw [h3] at h; exact absurd h (Nat.succ_ne_self _)
    · rename_i a fn ap hk
      have hgd := ht.2.1 _ hk
      have hst : stale g ap.deps w.m.ds = (false, w.m.ds) := by rw [hgd.1]; rfl
      simp only [hst, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := visitAp_ok E hg a fn ap (w.bring w.m.ds) hi hgd
      refine ⟨h1, ⟨ht.1.step h1.vs, fun k hk' => (by cases hk'; exact h2), fun h => absurd (ht.2.2 h) (by rw [hk]; simp)⟩, fun h => ?_⟩
      obtain ⟨h4, h5⟩ := h3 h
      refine ⟨?_, h5⟩
      dsimp only
      rw [h4, ← hk]
    · rename_i e hk
      have hgd := ht.2.1 _ hk
      have q := visit_ok E.h hg e w.off hi hgd.1 hgd.2
      have s := st_on q.step
      refine ⟨s, ⟨ht.1.step s.vs, fun k hk' => (by cases hk'; exact ⟨q.vr, q.good⟩), fun h => absurd (ht.2.2 h) (by rw [hk]; simp)⟩, fun h => ?_⟩
      obtain ⟨h4, _, h5, _⟩ := q.quiet h
      refine ⟨?_, h5⟩
      dsimp only
      rw [h4, ← hk]
    · exact same_ok E hi ht

/-- What holds of every page. -/
def Page.Good (g : XGraph V X R) (E : Env V X) (p : Page V X R) : Prop :=
  Inv g p.w.m.ds ∧ p.t.Good g E p.w.m.ds p.w.m.next

/-- What a step of a page does. -/
structure PSt (g : XGraph V X R) (E : Env V X) (p q : Page V X R) : Prop where
  st : St g p.w q.w
  good : q.Good g E
  expr : q.expr = p.expr

theorem PSt.trans {p q r : Page V X R} (h1 : PSt g E p q) (h2 : PSt g E q r) : PSt g E p r :=
  ⟨h1.st.trans h2.st, h2.good, h2.expr.trans h1.expr⟩

theorem round_ok (hg : g.Acyclic) (p : Page V X R) (hp : p.Good g E) : PSt g E p (p.round g E) := by
  have a := stepA_ok E hg p.expr p.t p.w hp.1 hp.2
  have b := stepB_ok E hg _ _ a.st.inv a.good
  have c := stepC_ok E hg _ _ b.st.inv b.good
  exact ⟨(a.st.trans b.st).trans c.st, ⟨c.st.inv, c.good⟩, rfl⟩

theorem remove_ok (hg : g.Acyclic) (p : Page V X R) (hp : p.Good g E) :
    PSt g E p (p.remove g E) ∧ (p.remove g E).w.m.exc = p.w.m.exc := by
  unfold Page.remove
  split
  · obtain ⟨k1, _, k3⟩ := killOpt_ok E hg p.t p.w hp.1 hp.2
    exact ⟨⟨k1, ⟨k1.inv, ⟨hp.2.1.step k1.vs, fun k hk => (by cases hk), fun _ => rfl⟩⟩, rfl⟩, k3⟩
  · exact ⟨⟨St.refl hp.1, hp, rfl⟩, rfl⟩

theorem fail_ok (hg : g.Acyclic) (x : X) (p : Page V X R) (hp : p.Good g E) : PSt g E p (p.fail g E x) ∧ (p.fail g E x).w.m.exc = none := by
  have h0 : PSt g E p { p with w := { p.w with m := { p.w.m with exc := none } } } :=
    ⟨⟨VerStep.refl (curVer_le hp.1), hp.1, Nat.le_refl _, Nat.le_refl _, [], (List.append_nil _).symm⟩, hp, rfl⟩
  unfold Page.fail
  dsimp only
  split
  · obtain ⟨r1, r2⟩ := remove_ok E hg _ h0.good
    exact ⟨⟨h0.st.trans (r1.st.trans (st_push r1.good.1 _)), r1.good, r1.expr⟩, r2⟩
  · exact ⟨⟨h0.st.trans (st_push h0.good.1 _), hp, rfl⟩, rfl⟩

theorem flush_ok (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), p.Good g E → p.w.m.exc = none →
    PSt g E p (p.flush g E n).1 ∧ (p.flush g E n).1.w.m.exc = none
  | 0, p, hp, hx => ⟨⟨St.refl hp.1, hp, rfl⟩, hx⟩
  | n + 1, p, hp, hx => by
    have r := round_ok E hg p hp
    unfold Page.flush
    dsimp only
    split
    · obtain ⟨f1, f2⟩ := fail_ok E hg _ (p.round g E) r.good
      exact ⟨r.trans E f1, f2⟩
    · rename_i hx'
      split
      · exact ⟨r, hx'⟩
      · obtain ⟨f1, f2⟩ := flush_ok hg n _ r.good hx'
        exact ⟨r.trans E f1, f2⟩

theorem step_ok (hg : g.Acyclic) (p : Page V X R) (o : Op V X) (hp : p.Good g E) (hx : p.w.m.exc = none) :
    PSt g E p (p.step g E o) ∧ (p.step g E o).w.m.exc = none := by
  cases o with
  | handler c =>
    have o := exec_ok E.h hg false false c [] [] p.w.off hp.1
    have s := st_on o.step
    have hg' : Page.Good g E { p with w := p.w.on (exec g E.h false false c [] [] p.w.off).m } := ⟨s.inv, hp.2.step E s.vs s.next⟩
    have he := o.exc.trans hx
    unfold Page.step
    dsimp only
    split
    · exact ⟨⟨s.trans (st_push s.inv _), hg', rfl⟩, he⟩
    · exact ⟨⟨s, hg', rfl⟩, he⟩
  | flush n =>
    unfold Page.step
    dsimp only
    split
    · exact flush_ok E hg n p hp hx
    · exact ⟨⟨St.refl hp.1, hp, rfl⟩, hx⟩
  | remove =>
    obtain ⟨r1, r2⟩ := remove_ok E hg p hp
    exact ⟨r1, r2.trans hx⟩

theorem runOps_ok (hg : g.Acyclic) : ∀ (ops : List (Op V X)) (p : Page V X R), p.Good g E → p.w.m.exc = none →
    PSt g E p (p.runOps g E ops) ∧ (p.runOps g E ops).w.m.exc = none
  | [], p, hp, hx => ⟨⟨St.refl hp.1, hp, rfl⟩, hx⟩
  | o :: ops, p, hp, hx => by
    obtain ⟨a1, a2⟩ := step_ok E hg p o hp hx
    obtain ⟨b1, b2⟩ := runOps_ok hg ops _ a1.good a2
    exact ⟨a1.trans E b1, b2⟩

/-- What holds of every page while its element exists: the invariant, no exception that propagates, and the
  history of the attachments. -/
structure Ready (g : XGraph V X R) (E : Env V X) (p : Page V X R) : Prop where
  good : p.Good g E
  alive : p.alive = true
  exc : p.w.m.exc = none
  hist : Hist E p.t (own p.w.log)

theorem mount_ok (hg : g.Acyclic) (vals : Nat → V) (e : Code V X) (b : Bool) :
    (mount g E vals e b).Good g E ∧ (mount g E vals e b).w.m.exc = none := by
  have h0 : (blank (R := R) E vals e b).Good g E := ⟨init_inv g vals, vr_nil _, fun k hk => (by cases hk), fun _ => rfl⟩
  have a := stepA_ok E hg e _ _ h0.1 h0.2
  unfold mount
  dsimp only
  split
  · obtain ⟨f1, f2⟩ := fail_ok E hg _ { blank (R := R) E vals e b with t := (stepA g E e (blank (R := R) E vals e b).t (blank (R := R) E vals e b).w).1, w := (stepA g E e (blank (R := R) E vals e b).t (blank (R := R) E vals e b).w).2 } ⟨a.st.inv, a.good⟩
    exact ⟨f1.good, f2⟩
  · rename_i hx
    exact ⟨⟨a.st.inv, a.good⟩, hx⟩

/-- **Every page that the mount and any operations give is `Ready`** while its element exists. -/
theorem ready (hg : g.Acyclic) (vals : Nat → V) (e : Code V X) (b : Bool) (ops : List (Op V X))
    (ha : ((mount g E vals e b).runOps g E ops).alive = true) : Ready g E ((mount g E vals e b).runOps g E ops) := by
  obtain ⟨m1, m2⟩ := mount_ok E hg vals e b
  obtain ⟨r1, r2⟩ := runOps_ok E hg ops _ m1 m2
  exact ⟨r1.good, ha, r2, history g E vals e b ops⟩

end SvelteReactivity.Pkg21StdlibMotion14
