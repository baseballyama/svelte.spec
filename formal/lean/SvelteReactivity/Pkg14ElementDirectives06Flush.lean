/-
  Annex D.1, package 14-element-directives-06: the first round and the end of a flush, the signals that
  the last run of an effect read, and what `$effect` does with and without an active effect.

  Clause references: sec-flush, sec-processbatch, sec-isdirty, sec-adddependency, sec-createeffect,
  effect.context.
-/
import SvelteReactivity.Pkg14ElementDirectives06Page

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (h : Host V X)

/-- The page is mounted, no exception propagates, and it satisfies the invariant: the state between two
  operations (`ready_mount`, `Ready.ops`). -/
structure Ready (g : XGraph V X R) (h : Host V X) (p : Page V X R) : Prop where
  good : p.Good g h
  alive : p.alive = true
  exc : p.m.exc = none

/-- A page that is created, and is still there after any operations, is `Ready`: every theorem about a
  `Ready` page is about every reachable page. -/
theorem ready_reach (hg : g.Acyclic) (vals : Nat → V) (dirs : List (Dir V X)) (el : Nat) (b : Bool) (ops : List (Op V X))
    (ha : ((mount g h vals dirs el b).runOps g h ops).alive = true) : Ready g h ((mount g h vals dirs el b).runOps g h ops) := by
  obtain ⟨a1, a2⟩ := mount_ok (g := g) h hg vals dirs el b
  obtain ⟨b1, b2⟩ := runOps_ok h hg ops _ a1.good a2
  exact ⟨b1.good, ha, b2⟩

/-- The state of a directive when the page is still there after operations. -/
theorem PStep.live {p p' : Page V X R} (hs : PStep g h p p') (ha : p'.alive = true) {j : Nat} {d : Dir V X} {s : DSt V X}
    (hj : p.dirs[j]? = some (d, s)) :
    ∃ s', p'.dirs[j]? = some (d, s') ∧ Moves h p.el j s.vis (proj j (since p.m p'.m)) s'.vis ∧
      (∀ n ∈ s.ids, n ∈ s'.ids ∨ Killed n (since p.m p'.m)) ∧
      (∀ e, VerStep p'.m.ds e → s.core.Calm e → s'.core = s.core ∧ proj j (since p.m p'.m) = []) := by
  rcases hs.track j d s hj with ⟨_, s', a, b⟩ | ⟨_, a, _⟩
  · exact ⟨s', a, b⟩
  · rw [ha] at a; cases a

/-! ### The first round of a flush -/

/-- The flush did not end with an exception. -/
def Status.Fine {X : Type} (s : Status X) : Prop := ∀ x, s ≠ .failed x

/-- A flush that does not fail performs its first round without an exception and goes on from there. -/
theorem flush_first (hg : g.Acyclic) (n : Nat) (p : Page V X R) (hp : Ready g h p) (hf : (p.flush g h (n + 1)).2.Fine) :
    PStep g h p (p.round g h) ∧ (p.round g h).m.exc = none ∧ PStep g h (p.round g h) (p.flush g h (n + 1)).1 ∧
    (p.flush g h (n + 1)).1.alive = true := by
  have key : ∀ (n : Nat) (p : Page V X R), p.alive = true → (p.flush g h n).2.Fine → (p.flush g h n).1.alive = true := by
    intro n
    induction n with
    | zero => intro p ha _; exact ha
    | succ n ih =>
      intro p ha hf
      unfold Page.flush at hf ⊢
      dsimp only at hf ⊢
      split at hf
      · exact absurd rfl (hf _)
      · rename_i hx
        split at hf
        · rename_i hr; rw [ite_eq_left hr]; exact ha
        · rename_i hr; rw [ite_eq_right hr]; exact ih _ ha hf
  have r := pstep_round h hg p hp.good hp.alive
  have ka := key (n + 1) p hp.alive hf
  unfold Page.flush at hf ka ⊢
  dsimp only at hf ka ⊢
  split at hf
  · exact absurd rfl (hf _)
  · rename_i hx
    simp only [hx] at ka ⊢
    refine ⟨r, trivial, ?_, ka⟩
    split
    · exact pstep_mem h r.good (Step.refl r.good.1)
    · exact (flush_ok h hg n _ r.good hp.alive hx).1

/-- In a first round without an exception, a signal that has changed at the start is still changed when
  each phase comes to the directive, and no exception propagates there. -/
theorem round_mems (hg : g.Acyclic) {p : Page V X R} (hp : p.Good g h) (hx : (p.round g h).m.exc = none) {j : Nat} {d : Dir V X} {s : DSt V X}
    (hj : p.dirs[j]? = some (d, s)) :
    RoundAt g h p j d s ∧
    VerStep p.m.ds (p.memA g h j).ds ∧ VerStep p.m.ds (p.memB g h j).ds ∧ VerStep p.m.ds (p.memC g h j).ds ∧
    (p.memA g h j).exc = none ∧ (p.memB g h j).exc = none ∧ (p.memC g h j).exc = none ∧
    (stepA g h p.el j d s (p.memA g h j)).2.exc = none ∧ (stepB g h j d (p.st1 g h j d s) (p.memB g h j)).2.exc = none ∧
    (stepC g h p.el j d (p.st2 g h j d s) (p.memC g h j)).2.exc = none := by
  have r := (round_ok h hg p hp).2.2.2.2.2.2 j d s hj
  have x6 := r.c.t3.1 hx
  have x5 := r.c.t2.1 x6
  have x4 := r.b.t3.1 (r.c.t1.1 x5)
  have x3 := r.b.t2.1 x4
  have x2 := r.a.t3.1 (r.b.t1.1 x3)
  have x1 := r.a.t2.1 x2
  have v1 := r.a.before.vs
  have v2 := ((v1.trans r.a.own.vs).trans r.a.after.vs).trans r.b.before.vs
  exact ⟨r, v1, v2, ((v2.trans r.b.own.vs).trans r.b.after.vs).trans r.c.before.vs, x1, x3, x5, x2, x4, x6⟩

/-- A signal whose version differs from the recorded one keeps differing. -/
theorem moved_later {a b : DS V X R} (hv : VerStep a b) {l : List (Dep (Except X V))} (hr : VR a l) {p : Dep (Except X V)} (hp : p ∈ l)
    (hne : a.curVer p.sig ≠ p.ver) : b.curVer p.sig ≠ p.ver := moved_step hv (hr p hp).1 hne

/-! ### The end of a flush -/

/-- **When a flush ends normally, no effect is dirty**: every directive has been applied, every effect of
  a directive has run, and every signal that its last run read is up to date and still has the
  version that was read (sec-flush, sec-isdirty). -/
theorem flush_settled (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), Ready g h p → (p.flush g h n).2 = .settled →
    ∀ (j : Nat) (d : Dir V X) (s : DSt V X), (p.flush g h n).1.dirs[j]? = some (d, s) → s.Clean (p.flush g h n).1.m.ds
  | 0, p, _, hs => by simp [Page.flush] at hs
  | n + 1, p, hp, hs => by
    unfold Page.flush at hs ⊢
    dsimp only at hs ⊢
    split at hs
    · simp at hs
    · rename_i hx
      split at hs
      · rename_i hr
        rw [ite_eq_left hr]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := round_ok h hg p hp.good
        intro j d s' hj'
        have hlt : j < p.dirs.length := by rw [← a6]; exact (List.getElem?_eq_some_iff.mp hj').1
        obtain ⟨⟨d0, s⟩, hj⟩ : ∃ y, p.dirs[j]? = some y := ⟨_, List.getElem?_eq_getElem hlt⟩
        obtain ⟨r, _, _, _, x1, x3, x5, x2, x4, x6⟩ := round_mems h hg hp.good hx hj
        have hout := r.out
        rw [hj'] at hout
        cases hout
        have m1 := r.a.before.runs; have m2 := r.a.own.runs; have m3 := r.a.after.runs
        have m4 := r.b.before.runs; have m5 := r.b.own.runs; have m6 := r.b.after.runs
        have m7 := r.c.before.runs; have m8 := r.c.own.runs; have m9 := r.c.after.runs
        have qA := (stepA_ok h hg _ _ _ _ _ r.a.inv r.a.good).quiet (by omega)
        have qB := (stepB_ok h hg p.el _ _ _ _ r.b.inv r.b.good).quiet (by omega)
        have qC := (stepC_ok h hg _ _ _ _ _ r.c.inv r.c.good).quiet (by omega)
        have fA := (r.a.t3.2.2 (by omega)).2
        have fB0 := (r.b.t1.2.2 (by omega)).2
        have fB := (r.b.t3.2.2 (by omega)).2
        have fC0 := (r.c.t1.2.2 (by omega)).2
        have fC := (r.c.t3.2.2 (by omega)).2
        have e1 : p.st1 g h j d s = s := qA.1
        have e2 : p.st2 g h j d s = s := qB.1.trans e1
        have e3 : p.st3 g h j d s = s := qC.1.trans e2
        have cC := stepC_clean h hg r.c.inv r.c.good x5 (by omega)
        have fBC := (fB.trans fC0).trans (qC.2.2.trans fC)
        have fAC := (fA.trans fB0).trans (qB.2.2.trans fBC)
        rw [e3]
        simp only [e2] at cC fC
        match s, r with
        | .use none, _ => exact cC
        | .use (some a), r =>
          refine ⟨CleanL.frame fC _ cC, fun u hu => ?_⟩
          have hg' := r.b.good
          have cB := fun ref pc (hd : d = .use ref (some pc)) => stepB_clean h hg (el := p.el) (i := j) (ref := ref) (pc := pc) (a := a) (u := u) r.b.inv
            (by rw [← hd]; rw [e1] at hg'; exact hg') x3 hu (by rw [← hd]; have : (stepB g h j d (p.st1 g h j d (.use (some a))) (p.memB g h j)).2.runs = (p.memB g h j).runs := (by omega); rw [e1] at this; exact this)
          rw [e1] at hg'
          obtain ⟨ref, pp, h1, h2, h3, h4⟩ := hg'
          obtain ⟨_, pc, h5, _⟩ := h4 u hu
          subst h5
          have := cB ref pc h1
          subst h1
          rw [e1] at fBC
          exact this.frame fBC
        | .att a, r =>
          have hg' := r.a.good
          obtain ⟨e, h1, _⟩ := hg'
          subst h1
          have cA := stepA_clean h hg r.a.inv r.a.good x1 (by omega)
          exact ⟨cA.1, cA.2.frame fAC, fun c hc => (cC c hc).frame fC⟩
      · rename_i hr
        rw [ite_eq_right hr]
        exact flush_settled hg n _ ⟨(pstep_round h hg p hp.good hp.alive).good, hp.alive, hx⟩ hs

/-! ### The signals of the last run -/

/-- The signals that a later run of the update effect reads with Get: those of the parameter expression,
  of the deep read of its value, and of the call of `update`, if it is invoked (step 1.c.iii of
  sec-applyaction). -/
def updReads (g : XGraph V X R) (h : Host V X) (i : Nat) (f : V) (p : Code V X) (u : Upd V X) (m : Mem V X R) : List Sig :=
  let m1 := (killL g h u.kids m).tick
  let o1 := exec g h true true p [] [] m1
  reads (g := g) true true p m1 ++
  match o1.res.toVal with
  | .error _ => []
  | .ok v =>
    let o2 := exec g h true true (h.deep v) o1.acc o1.kids o1.m
    reads (g := g) true true (h.deep v) o1.m ++
    match o2.res.toVal with
    | .error _ => []
    | .ok _ => if h.needs u.prev v then reads (g := g) true true (u.fn v) ((o2.m.push (.param i v)).push (.update i f v)) else []

/-- The signals that the first run of the update effect reads. -/
def initReads (g : XGraph V X R) (h : Host V X) (p : Code V X) (m : Mem V X R) : List Sig :=
  let o1 := exec g h true true p [] [] m
  reads (g := g) true true p m ++
  match o1.res.toVal with
  | .error _ => []
  | .ok v => reads (g := g) true true (h.deep v) o1.m

theorem exec_keeps (hg : g.Acyclic) (tr act : Bool) (c : Code V X) (acc : List (Dep (Except X V))) (ks : List (Eff V X)) (m : Mem V X R)
    (hi : Inv g m.ds) {s : Sig} (hs : ∃ d ∈ acc, d.sig = s) : ∃ d ∈ (exec g h tr act c acc ks m).acc, d.sig = s := by
  obtain ⟨t, ht⟩ := (exec_ok h hg tr act c acc ks m hi).sub
  obtain ⟨d, hd, hd'⟩ := hs
  exact ⟨d, by rw [ht]; exact List.mem_append_left _ hd, hd'⟩

/-- **Every signal read by a run of the update effect is one of its dependencies**, also those read by
  the call of `update` (sec-adddependency). -/
theorem rerunUpd_reads (hg : g.Acyclic) (i : Nat) (f : V) (p : Code V X) (u : Upd V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hk : GoodL m.ds m.next u.kids) : ∀ s ∈ updReads g h i f p u m, ∃ d ∈ (rerunUpd g h i f p u m).1.deps, d.sig = s := by
  intro s hs
  have a1 := (killL_ok h hg u.kids m hi hk).1.inv
  have i1 : Inv g (killL g h u.kids m).tick.ds := a1
  have q1 := exec_ok h hg true true p [] [] (killL g h u.kids m).tick i1
  have r1 := exec_reads h hg true p [] [] (killL g h u.kids m).tick i1
  unfold updReads at hs
  unfold rerunUpd
  dsimp only at hs ⊢
  generalize exec g h true true p [] [] (killL g h u.kids m).tick = O1 at q1 r1 hs ⊢
  cases hv : O1.res.toVal with
  | error x =>
    simp only [hv, List.append_nil] at hs ⊢
    exact r1 s hs
  | ok v =>
    simp only [hv] at hs ⊢
    have q2 := exec_ok h hg true true (h.deep v) O1.acc O1.kids O1.m q1.step.inv
    have r2 := exec_reads h hg true (h.deep v) O1.acc O1.kids O1.m q1.step.inv
    have k2 := fun s hs => exec_keeps h hg true true (h.deep v) O1.acc O1.kids O1.m q1.step.inv (s := s) hs
    generalize exec g h true true (h.deep v) O1.acc O1.kids O1.m = O2 at q2 r2 k2 hs ⊢
    have hs2 : s ∈ reads (g := g) true true p (killL g h u.kids m).tick ++ reads (g := g) true true (h.deep v) O1.m → ∃ d ∈ O2.acc, d.sig = s := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact k2 s (r1 s hm)
      · exact r2 s hm
    rw [← List.append_assoc] at hs
    cases hw : O2.res.toVal with
    | error x =>
      simp only [hw, List.append_nil] at hs ⊢
      exact hs2 hs
    | ok w =>
      simp only [hw] at hs ⊢
      by_cases hn : h.needs u.prev v = true
      · rw [ite_eq_left hn] at hs ⊢
        rcases List.mem_append.mp hs with hs | hs
        · exact exec_keeps h hg true true (u.fn v) O2.acc O2.kids ((O2.m.push (.param i v)).push (.update i f v)) q2.step.inv (hs2 hs)
        · exact exec_reads h hg true (u.fn v) O2.acc O2.kids ((O2.m.push (.param i v)).push (.update i f v)) q2.step.inv s hs
      · rw [ite_eq_right hn] at hs ⊢
        exact hs2 (by simpa using hs)

/-- The same for the first run of the update effect. -/
theorem initUpd_reads (hg : g.Acyclic) (i : Nat) (fn : V → Code V X) (p : Code V X) (m : Mem V X R) (hi : Inv g m.ds)
    {u : Upd V X} (hu : (initUpd g h i fn p m).1 = some u) : ∀ s ∈ initReads g h p m, ∃ d ∈ u.deps, d.sig = s := by
  intro s hs
  have q1 := exec_ok h hg true true p [] [] m hi
  have r1 := exec_reads h hg true p [] [] m hi
  unfold initReads at hs
  unfold initUpd at hu
  dsimp only at hs hu
  generalize exec g h true true p [] [] m = O1 at q1 r1 hs hu
  cases hv : O1.res.toVal with
  | error x => simp [hv] at hu
  | ok v =>
    simp only [hv] at hs hu
    cases hw : (exec g h true true (h.deep v) O1.acc O1.kids O1.m).res.toVal with
    | error x => simp [hw] at hu
    | ok w =>
      simp only [hw, Option.some.injEq] at hu
      subst hu
      rcases List.mem_append.mp hs with hs | hs
      · exact exec_keeps h hg true true (h.deep v) O1.acc O1.kids O1.m q1.step.inv (r1 s hs)
      · exact exec_reads h hg true (h.deep v) O1.acc O1.kids O1.m q1.step.inv s hs

/-- `s` was read by the last run of the update effect `u`, and has changed since: the run ended in `mE`
  and the version of `s` in `d` is another one. -/
def Upd.Changed (g : XGraph V X R) (h : Host V X) (i : Nat) (f : V) (p : Code V X) (u : Upd V X) (s : Sig) (d : DS V X R) : Prop :=
  ∃ m0 : Mem V X R, Inv g m0.ds ∧
    ((∃ fn u1, (initUpd g h i fn p m0).1 = some u1 ∧ u.deps = u1.deps ∧ s ∈ initReads g h p m0 ∧
        VerStep (initUpd g h i fn p m0).2.ds d ∧ d.curVer s ≠ (initUpd g h i fn p m0).2.ds.curVer s) ∨
     (∃ u0, GoodL m0.ds m0.next u0.kids ∧ u.deps = (rerunUpd g h i f p u0 m0).1.deps ∧ s ∈ updReads g h i f p u0 m0 ∧
        VerStep (rerunUpd g h i f p u0 m0).2.ds d ∧ d.curVer s ≠ (rerunUpd g h i f p u0 m0).2.ds.curVer s))

/-- Such a signal is a dependency whose version is not the recorded one. -/
theorem Upd.Changed.dep (hg : g.Acyclic) {i : Nat} {f : V} {p : Code V X} {u : Upd V X} {s : Sig} {d : DS V X R}
    (hc : u.Changed g h i f p s d) : ∃ x ∈ u.deps, d.curVer x.sig ≠ x.ver := by
  obtain ⟨m0, hi, ⟨fn, u1, a1, a2, a3, a4, a5⟩ | ⟨u0, a1, a2, a3, a4, a5⟩⟩ := hc
  · obtain ⟨x, hx, hxs⟩ := initUpd_reads h hg i fn p m0 hi a1 s a3
    obtain ⟨_, _, _, b | ⟨u2, v, b1, _, _, b2, _⟩⟩ := initUpd_ok h hg i fn p m0 hi
    · rw [b.1] at a1; cases a1
    · rw [b1] at a1; cases a1
      refine ⟨x, by rw [a2]; exact hx, fun he => ?_⟩
      have := a4.verFresh s a5
      have := (b2 x hx).1
      rw [hxs] at he; omega
  · obtain ⟨x, hx, hxs⟩ := rerunUpd_reads h hg i f p u0 m0 hi a1 s a3
    have b2 := (rerunUpd_ok h hg i f p u0 m0 hi a1).2.2.2.2.1
    refine ⟨x, by rw [a2]; exact hx, fun he => ?_⟩
    have := a4.verFresh s a5
    have := (b2 x hx).1
    rw [hxs] at he; omega

/-- `s` was read by the last run of code `c` that recorded `deps` as a tracked run, with an active effect
  if `act`, and has changed since. -/
def ReadChanged (g : XGraph V X R) (h : Host V X) (act : Bool) (c : Code V X) (deps : List (Dep (Except X V))) (s : Sig) (d : DS V X R) : Prop :=
  ∃ m0 : Mem V X R, Inv g m0.ds ∧ deps = (exec g h true act c [] [] m0).acc ∧ s ∈ reads (g := g) act true c m0 ∧
    VerStep (exec g h true act c [] [] m0).m.ds d ∧ d.curVer s ≠ (exec g h true act c [] [] m0).m.ds.curVer s

theorem ReadChanged.dep (hg : g.Acyclic) {act : Bool} {c : Code V X} {deps : List (Dep (Except X V))} {s : Sig} {d : DS V X R}
    (hc : ReadChanged g h act c deps s d) : ∃ x ∈ deps, d.curVer x.sig ≠ x.ver := by
  obtain ⟨m0, hi, a1, a2, a3, a4⟩ := hc
  obtain ⟨x, hx, hxs⟩ := exec_reads h hg act c [] [] m0 hi s a2
  have b := (exec_ok h hg true act c [] [] m0 hi).vr (vr_nil _)
  refine ⟨x, by rw [a1]; exact hx, fun he => ?_⟩
  have := a3.verFresh s a4
  have := (b x hx).1
  rw [hxs] at he; omega

/-- Set of a source to a value that is not equal to its value changes its version (sec-internalset). -/
theorem set_changes (d : DS V X R) (hi : Inv g d) (i : Nat) (v : V) (hv : g.srcEquals i v (d.sval i) = false) :
    (XM.setS g i v d).curVer (.src i) ≠ d.curVer (.src i) := by
  have := hi.sverLe i
  simp only [XM.setS, hv, Bool.false_eq_true, ↓reduceIte, DS.curVer, fset]
  omega

/-! ### `$effect` while an effect is active -/

/-- **With an active effect, `$effect` creates an effect** (step 2 of sec-createeffect): no code can
  observe the error `effect_orphan`, whatever it is. -/
theorem exec_active (x : X) (tr : Bool) : ∀ (c : Code V X) (acc : List (Dep (Except X V))) (ks : List (Eff V X)) (m : Mem V X R),
    exec g { h with orphan := x } tr true c acc ks m = exec g h tr true c acc ks m := by
  intro c
  induction c with
  | effect b k _ ih => intro acc ks m; simp only [exec, ↓reduceIte]; exact ih _ _ _
  | get s k ih => intro acc ks m; simp only [exec]; exact ih _ _ _ _
  | peek s k ih => intro acc ks m; simp only [exec]; exact ih _ _ _ _
  | set i v k ih => intro acc ks m; simp only [exec]; exact ih _ _ _
  | tracking k ih => intro acc ks m; simp only [exec]; exact ih _ _ _ _
  | print t k ih => intro acc ks m; simp only [exec]; exact ih _ _ _
  | _ => intro acc ks m; simp only [exec]

/-- Without an active effect `$effect` throws, so the previous theorem depends on the effect. -/
theorem exec_inactive (tr : Bool) (b k : Code V X) (acc : List (Dep (Except X V))) (ks : List (Eff V X)) (m : Mem V X R) :
    (exec g h tr false (.effect b k) acc ks m).res = .throw h.orphan := by simp [exec]

/-- The effects that a run of code creates with `$effect`, in order: their functions. -/
def created (g : XGraph V X R) (tr : Bool) : Code V X → Mem V X R → List (Code V X)
  | .get s k, m => let r := XM.get g s m.ds; created g tr (k r.2) { m with ds := r.1 }
  | .peek s k, m => let r := XM.get g s m.ds; created g tr (k r.2) { m with ds := r.1 }
  | .set i v k, m => created g tr k { m with ds := XM.setS g i v m.ds }
  | .effect b k, m => b :: created g tr k { m with next := m.next + 1 }
  | .tracking k, m => created g tr (k tr) m
  | .print t k, m => created g tr k (m.push (.print t))
  | _, _ => []

/-- Every `$effect` of code that runs with an active effect adds one child, with its function. -/
theorem exec_created (tr : Bool) : ∀ (c : Code V X) (acc : List (Dep (Except X V))) (ks : List (Eff V X)) (m : Mem V X R),
    (exec g h tr true c acc ks m).kids.map Eff.body = ks.map Eff.body ++ created g tr c m := by
  intro c
  induction c with
  | effect b k _ ih =>
    intro acc ks m
    simp only [exec, ↓reduceIte, created, ih, List.map_append, List.map_cons, List.map_nil, Eff.body, List.append_assoc, List.cons_append, List.nil_append]
  | get s k ih => intro acc ks m; simp only [exec, created]; exact ih _ _ _ _
  | peek s k ih => intro acc ks m; simp only [exec, created]; exact ih _ _ _ _
  | set i v k ih => intro acc ks m; simp only [exec, created]; exact ih _ _ _
  | tracking k ih => intro acc ks m; simp only [exec, created]; exact ih _ _ _ _
  | print t k ih => intro acc ks m; simp only [exec, created]; exact ih _ _ _
  | _ => intro acc ks m; simp only [exec, created, List.append_nil]

end SvelteReactivity.Pkg14ElementDirectives06
