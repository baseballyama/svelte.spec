/-
  Annex D.1, package 14-element-directives-06: rounds, flushes and operations of a page, seen from one
  directive. `PStep` collects what any sequence of operations preserves; `Track` is the life of
  one directive during it, as moves (`Moves`), up to the destruction of its effects.

  Clause references: sec-processbatch, sec-flush, sec-handleerror, sec-destroyeffect,
  sec-element-directive-ordering.
-/
import SvelteReactivity.Pkg14ElementDirectives06Facts

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.XSim (VR)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X R} (h : Host V X)

/-! ### A sweep, seen from one directive -/

/-- An event of another directive, or of none. -/
def Not {V X : Type} (j : Nat) (e : Ev V X) : Prop := e.dirOf ≠ some j

/-- Any event. -/
def Any {V X : Type} (_ : Ev V X) : Prop := True

theorem Step.any {E : Ev V X → Prop} {a b : Mem V X R} (hs : Step g E a b) : Step g Any a b := hs.mono (fun _ _ => trivial)

/-- The invariant (`DSt.Good`) of the states of the directives numbered from `i`. -/
def DirsGood (g : XGraph V X R) (h : Host V X) (el i : Nat) (l : Dirs V X) (d : DS V X R) (n : Nat) : Prop :=
  ∀ (k : Nat) (dir : Dir V X) (s : DSt V X), l[k]? = some (dir, s) → s.Good g h el (i + k) dir d n

theorem DirsGood.tail {el i : Nat} {x : Dir V X × DSt V X} {l : Dirs V X} {d : DS V X R} {n : Nat}
    (hd : DirsGood g h el i (x :: l) d n) : DirsGood g h el (i + 1) l d n := by
  intro k dir s hk
  have := hd (k + 1) dir s (by simpa using hk)
  rwa [show i + (k + 1) = i + 1 + k by omega] at this

theorem DirsGood.step {el i : Nat} {l : Dirs V X} {d d' : DS V X R} {n n' : Nat} (hd : DirsGood g h el i l d n)
    (hv : VerStep d d') (hn : n ≤ n') : DirsGood g h el i l d' n' := fun k dir s hk => (hd k dir s hk).step h hv hn

/-- A function that a sweep performs for each directive: it keeps the invariant, makes only events of its
  directive, and relates the memories by `T`. -/
def Sweeps (g : XGraph V X R) (h : Host V X) (el : Nat) (T : Mem V X R → Mem V X R → Prop) (f : Nat → Dir V X → DSt V X → Mem V X R → DSt V X × Mem V X R) : Prop :=
  ∀ i d s m, Inv g m.ds → s.Good g h el i d m.ds m.next →
    Step g (For i) m (f i d s m).2 ∧ (f i d s m).1.Good g h el i d (f i d s m).2.ds (f i d s m).2.next ∧ T m (f i d s m).2

/-- The memory in which a sweep from the directive `i` performs its step for the `k`-th directive. -/
def pre (f : Nat → Dir V X → DSt V X → Mem V X R → DSt V X × Mem V X R) (i : Nat) (l : Dirs V X) (m : Mem V X R) (k : Nat) : Mem V X R :=
  (sweep f i (l.take k) m).2

/-- What a sweep from `m` to `m'` does for directive `j`: the steps of the other directives before and
  after it make no event of `j`. -/
structure At (g : XGraph V X R) (h : Host V X) (el : Nat) (T : Mem V X R → Mem V X R → Prop) (f : Nat → Dir V X → DSt V X → Mem V X R → DSt V X × Mem V X R)
    (j : Nat) (d : Dir V X) (s : DSt V X) (m m1 m' : Mem V X R) : Prop where
  inv : Inv g m1.ds
  good : s.Good g h el j d m1.ds m1.next
  before : Step g (Not j) m m1
  own : Step g (For j) m1 (f j d s m1).2
  after : Step g (Not j) (f j d s m1).2 m'
  t1 : T m m1
  t2 : T m1 (f j d s m1).2
  t3 : T (f j d s m1).2 m'

theorem sweep_ok {el : Nat} {T : Mem V X R → Mem V X R → Prop} {f : Nat → Dir V X → DSt V X → Mem V X R → DSt V X × Mem V X R}
    (hf : Sweeps g h el T f) (hr : ∀ m, Inv g m.ds → T m m) (ht : ∀ a b c, Step g Any a b → Step g Any b c → T a b → T b c → T a c) :
    ∀ (l : Dirs V X) (i : Nat) (m : Mem V X R), Inv g m.ds → DirsGood g h el i l m.ds m.next →
      Step g (fun e => ∀ j, e.dirOf = some j → i ≤ j) m (sweep f i l m).2 ∧ T m (sweep f i l m).2 ∧
      DirsGood g h el i (sweep f i l m).1 (sweep f i l m).2.ds (sweep f i l m).2.next ∧ (sweep f i l m).1.length = l.length ∧
      ∀ k d s, l[k]? = some (d, s) →
        At g h el T f (i + k) d s m (pre f i l m k) (sweep f i l m).2 ∧
        (sweep f i l m).1[k]? = some (d, (f (i + k) d s (pre f i l m k)).1)
  | [], i, m, hi, _ => ⟨Step.refl hi, hr m hi, fun k dir s hk => by simp [sweep] at hk, rfl, fun k d s hk => by simp at hk⟩
  | (d, s) :: l, i, m, hi, hd => by
    have h0 : s.Good g h el i d m.ds m.next := hd 0 d s rfl
    obtain ⟨a1, a2, a3⟩ := hf i d s m hi h0
    obtain ⟨b1, b2, b3, b4, b5⟩ := sweep_ok hf hr ht l (i + 1) (f i d s m).2 a1.inv ((hd.tail h).step h a1.vs a1.next)
    have a1' : Step g (fun e => ∀ j, e.dirOf = some j → i ≤ j) m (f i d s m).2 := a1.mono (fun e he j hj => by
      rcases he with he | he
      · rw [he] at hj; cases hj
      · rw [he] at hj; cases hj; exact Nat.le_refl _)
    have b1' : Step g (fun e => ∀ j, e.dirOf = some j → i ≤ j) (f i d s m).2 (sweep f (i + 1) l (f i d s m).2).2 :=
      b1.mono (fun e he j hj => Nat.le_of_succ_le (he j hj))
    rw [sweep]
    refine ⟨a1'.trans b1', ht _ _ _ a1.any b1.any a3 b2, ?_, by simp [b4], ?_⟩
    · intro k dir x hk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact a2.step h b1.vs b1.next
      | succ k =>
        have := b3 k dir x (by simpa using hk)
        rwa [show i + 1 + k = i + (k + 1) by omega] at this
    · intro k dir x hk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        refine ⟨⟨hi, h0, Step.refl hi, a1, ?_, hr m hi, a3, b2⟩, rfl⟩
        exact b1.mono (fun e he hj => absurd (he _ hj) (by omega))
      | succ k =>
        obtain ⟨c, c'⟩ := b5 k dir x (by simpa using hk)
        have hpre : pre f i ((d, s) :: l) m (k + 1) = pre f (i + 1) l (f i d s m).2 k := by simp [pre, sweep]
        rw [hpre, show i + (k + 1) = i + 1 + k by omega]
        refine ⟨⟨c.inv, c.good, ?_, c.own, c.after, ht _ _ _ a1.any c.before.any a3 c.t1, c.t2, c.t3⟩, by simpa using c'⟩
        refine Step.trans (a1.mono (fun e he hj => ?_)) c.before
        rcases he with he | he
        · rw [he] at hj; cases hj
        · rw [he] at hj; simp only [Option.some.injEq] at hj; omega

theorem At.proj {el : Nat} {T : Mem V X R → Mem V X R → Prop} {f : Nat → Dir V X → DSt V X → Mem V X R → DSt V X × Mem V X R}
    {j : Nat} {d : Dir V X} {s : DSt V X} {m m1 m' : Mem V X R} (ha : At g h el T f j d s m m1 m') :
    proj j (since m m') = proj j (since m1 (f j d s m1).2) := by
  rw [since_trans ha.before (ha.own.any.trans ha.after.any), since_trans ha.own ha.after, proj_append, proj_append,
    proj_none ha.before.since.2, proj_none ha.after.since.2, List.nil_append, List.append_nil]

theorem At.whole {el : Nat} {T : Mem V X R → Mem V X R → Prop} {f : Nat → Dir V X → DSt V X → Mem V X R → DSt V X × Mem V X R}
    {j : Nat} {d : Dir V X} {s : DSt V X} {m m1 m' : Mem V X R} (ha : At g h el T f j d s m m1 m') :
    since m m' = since m m1 ++ since m1 (f j d s m1).2 ++ since (f j d s m1).2 m' := by
  rw [since_trans ha.before (ha.own.any.trans ha.after.any), since_trans ha.own ha.after, List.append_assoc]

/-! ### The phases as sweeps -/

/-- How a phase treats exceptions and the count of runs. -/
def Phase (a b : Mem V X R) : Prop :=
  (b.exc = none → a.exc = none) ∧ (∀ x, a.exc = some x → b.exc = some x) ∧
  (b.runs = a.runs → b.exc = a.exc ∧ Frame a.ds b.ds)

theorem Phase.refl (m : Mem V X R) : Phase m m := ⟨id, fun _ => id, fun _ => ⟨rfl, Frame.refl _⟩⟩

theorem Phase.trans {a b c : Mem V X R} (h1 : Step g Any a b) (h2 : Step g Any b c) (p1 : Phase a b) (p2 : Phase b c) : Phase a c := by
  refine ⟨fun hx => p1.1 (p2.1 hx), fun x hx => p2.2.1 x (p1.2.1 x hx), fun hr => ?_⟩
  have e1 : b.runs = a.runs := Nat.le_antisymm (hr ▸ h2.runs) h1.runs
  obtain ⟨a1, a2⟩ := p1.2.2 e1
  obtain ⟨b1, b2⟩ := p2.2.2 (hr.trans e1.symm)
  exact ⟨b1.trans a1, a2.trans b2⟩

theorem phase_of {el i : Nat} {d : Dir V X} {s s' : DSt V X} {m m' : Mem V X R} (hp : PhaseOK g h el i d s m s' m')
    (hs : ∀ x, m.exc = some x → m'.exc = some x) : Phase m m' :=
  ⟨hp.exc, hs, fun hr => ⟨(hp.quiet hr).2.1, (hp.quiet hr).2.2⟩⟩

theorem sweepsA (hg : g.Acyclic) (el : Nat) : Sweeps g h el Phase (stepA g h el) := fun i d s m hi hs =>
  have q := stepA_ok h hg el i d s m hi hs
  ⟨q.step, q.good, phase_of h q (fun x hx => by rw [stepA_stop h (by simp [hx])]; exact hx)⟩
theorem sweepsB (hg : g.Acyclic) (el : Nat) : Sweeps g h el Phase (stepB g h) := fun i d s m hi hs =>
  have q := stepB_ok h hg el i d s m hi hs
  ⟨q.step, q.good, phase_of h q (fun x hx => by rw [stepB_stop h (by simp [hx])]; exact hx)⟩
theorem sweepsC (hg : g.Acyclic) (el : Nat) : Sweeps g h el Phase (stepC g h el) := fun i d s m hi hs =>
  have q := stepC_ok h hg el i d s m hi hs
  ⟨q.step, q.good, phase_of h q (fun x hx => by rw [stepC_stop h (by simp [hx])]; exact hx)⟩

theorem phase_sweep {el : Nat} {f : Nat → Dir V X → DSt V X → Mem V X R → DSt V X × Mem V X R} (hf : Sweeps g h el Phase f)
    (l : Dirs V X) (i : Nat) (m : Mem V X R) (hi : Inv g m.ds) (hd : DirsGood g h el i l m.ds m.next) :
      Step g (fun e => ∀ j, e.dirOf = some j → i ≤ j) m (sweep f i l m).2 ∧ Phase m (sweep f i l m).2 ∧
      DirsGood g h el i (sweep f i l m).1 (sweep f i l m).2.ds (sweep f i l m).2.next ∧ (sweep f i l m).1.length = l.length ∧
      ∀ k d s, l[k]? = some (d, s) →
        At g h el Phase f (i + k) d s m (pre f i l m k) (sweep f i l m).2 ∧
        (sweep f i l m).1[k]? = some (d, (f (i + k) d s (pre f i l m k)).1) :=
  sweep_ok h hf (fun m _ => Phase.refl m) (fun _ _ _ => Phase.trans) l i m hi hd

/-! ### A round -/

/-- The signals, the effects and the directives of a page satisfy the invariant. -/
def Page.Good (g : XGraph V X R) (h : Host V X) (p : Page V X R) : Prop :=
  Inv g p.m.ds ∧ DirsGood g h p.el 0 p.dirs p.m.ds p.m.next

/-- The result of phase 1 of a round of `p`. -/
def Page.afterA (g : XGraph V X R) (h : Host V X) (p : Page V X R) : Dirs V X × Mem V X R := sweep (stepA g h p.el) 0 p.dirs p.m
/-- The result of phase 2. -/
def Page.afterB (g : XGraph V X R) (h : Host V X) (p : Page V X R) : Dirs V X × Mem V X R := sweep (stepB g h) 0 (p.afterA g h).1 (p.afterA g h).2
/-- The memory when phase 1, 2 or 3 of a round of `p` comes to directive `j`. -/
def Page.memA (g : XGraph V X R) (h : Host V X) (p : Page V X R) (j : Nat) : Mem V X R := pre (stepA g h p.el) 0 p.dirs p.m j
def Page.memB (g : XGraph V X R) (h : Host V X) (p : Page V X R) (j : Nat) : Mem V X R := pre (stepB g h) 0 (p.afterA g h).1 (p.afterA g h).2 j
def Page.memC (g : XGraph V X R) (h : Host V X) (p : Page V X R) (j : Nat) : Mem V X R := pre (stepC g h p.el) 0 (p.afterB g h).1 (p.afterB g h).2 j

/-- The states of directive `j` after the phases of a round of `p`, from the state `s`. -/
def Page.st1 (g : XGraph V X R) (h : Host V X) (p : Page V X R) (j : Nat) (d : Dir V X) (s : DSt V X) : DSt V X := (stepA g h p.el j d s (p.memA g h j)).1
def Page.st2 (g : XGraph V X R) (h : Host V X) (p : Page V X R) (j : Nat) (d : Dir V X) (s : DSt V X) : DSt V X := (stepB g h j d (p.st1 g h j d s) (p.memB g h j)).1
def Page.st3 (g : XGraph V X R) (h : Host V X) (p : Page V X R) (j : Nat) (d : Dir V X) (s : DSt V X) : DSt V X := (stepC g h p.el j d (p.st2 g h j d s) (p.memC g h j)).1

/-- A round, seen from directive `j` with the state `s`. -/
structure RoundAt (g : XGraph V X R) (h : Host V X) (p : Page V X R) (j : Nat) (d : Dir V X) (s : DSt V X) : Prop where
  a : At g h p.el Phase (stepA g h p.el) j d s p.m (p.memA g h j) (p.afterA g h).2
  b : At g h p.el Phase (stepB g h) j d (p.st1 g h j d s) (p.afterA g h).2 (p.memB g h j) (p.afterB g h).2
  c : At g h p.el Phase (stepC g h p.el) j d (p.st2 g h j d s) (p.afterB g h).2 (p.memC g h j) (p.round g h).m
  out : (p.round g h).dirs[j]? = some (d, p.st3 g h j d s)

theorem round_ok (hg : g.Acyclic) (p : Page V X R) (hp : p.Good g h) :
    (p.round g h).Good g h ∧ Step g Any p.m (p.afterA g h).2 ∧ Step g Any (p.afterA g h).2 (p.afterB g h).2 ∧
    Step g Any (p.afterB g h).2 (p.round g h).m ∧ Phase p.m (p.round g h).m ∧ (p.round g h).dirs.length = p.dirs.length ∧
    ∀ j d s, p.dirs[j]? = some (d, s) → RoundAt g h p j d s := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := phase_sweep h (sweepsA h hg p.el) p.dirs 0 p.m hp.1 hp.2
  obtain ⟨b1, b2, b3, b4, b5⟩ := phase_sweep h (sweepsB h hg p.el) _ 0 _ a1.inv a3
  obtain ⟨c1, c2, c3, c4, c5⟩ := phase_sweep h (sweepsC h hg p.el) _ 0 _ b1.inv b3
  refine ⟨⟨c1.inv, c3⟩, a1.any, b1.any, c1.any, (a2.trans a1.any b1.any b2).trans (a1.any.trans b1.any) c1.any c2, c4.trans (b4.trans a4), fun j d s hj => ?_⟩
  obtain ⟨d1, d2⟩ := a5 j d s hj
  obtain ⟨e1, e2⟩ := b5 j d _ d2
  obtain ⟨f1, f2⟩ := c5 j d _ e2
  simp only [Nat.zero_add] at d1 e1 f1 e2 f2 d2
  exact ⟨d1, e1, f1, f2⟩

theorem RoundAt.whole {p : Page V X R} {j : Nat} {d : Dir V X} {s : DSt V X} (hr : RoundAt g h p j d s)  :
    since p.m (p.round g h).m = since p.m (p.afterA g h).2 ++ since (p.afterA g h).2 (p.afterB g h).2 ++ since (p.afterB g h).2 (p.round g h).m := by
  have s1 := (hr.a.before.any.trans hr.a.own.any).trans hr.a.after.any
  have s2 := (hr.b.before.any.trans hr.b.own.any).trans hr.b.after.any
  have s3 := (hr.c.before.any.trans hr.c.own.any).trans hr.c.after.any
  rw [since_trans (s1.trans s2) s3, since_trans s1 s2]

theorem RoundAt.proj {p : Page V X R} {j : Nat} {d : Dir V X} {s : DSt V X} (hr : RoundAt g h p j d s) :
    proj j (since p.m (p.round g h).m) = proj j (since (p.memA g h j) (stepA g h p.el j d s (p.memA g h j)).2) ++
      proj j (since (p.memB g h j) (stepB g h j d (p.st1 g h j d s) (p.memB g h j)).2) ++
      proj j (since (p.memC g h j) (stepC g h p.el j d (p.st2 g h j d s) (p.memC g h j)).2) := by
  rw [hr.whole, proj_append, proj_append, hr.a.proj, hr.b.proj, hr.c.proj]

/-! ### The life of a directive -/

/-- The events of the destruction of the effects of directive `i` on `el`: the invocation of `destroy`, or
  the cleanup and the destruction of the user effect of the attachment. -/
def Vis.ending (i el : Nat) : Vis V X → List (Ev V X)
  | .pend => []
  | .use f _ dd => if dd.isSome then [.destroy i f] else []
  | .att cur c => closing i cur el c

/-- What happened to directive `j`, with the state `s`, between the pages `p` and `p'`. Either the page
  still is as alive as it was: the events are those of moves; every effect is still there or was
  destroyed; and if every signal that the effects of the runtime read has the same version even
  later, there is no event. Or the element was removed: the effects of the directive were destroyed
  after the last move. -/
def Track (h : Host V X) (p p' : Page V X R) (j : Nat) (d : Dir V X) (s : DSt V X) : Prop :=
  (p'.alive = p.alive ∧ ∃ s', p'.dirs[j]? = some (d, s') ∧ Moves h p.el j s.vis (proj j (since p.m p'.m)) s'.vis ∧
    (∀ n ∈ s.ids, n ∈ s'.ids ∨ Killed n (since p.m p'.m)) ∧
    (∀ e, VerStep p'.m.ds e → s.core.Calm e → s'.core = s.core ∧ proj j (since p.m p'.m) = [])) ∨
  (p.alive = true ∧ p'.alive = false ∧ ∃ v l, Moves h p.el j s.vis l v ∧ proj j (since p.m p'.m) = l ++ v.ending j p.el ∧
    ∀ n ∈ s.ids, Killed n (since p.m p'.m))

/-- An event of no directive that is not a run. -/
def Idle {V X : Type} (e : Ev V X) : Prop := e.dirOf = none ∧ ∀ w n, e ≠ .run w n

/-- What operations on a page preserve. After the removal of the element nothing happens but events of
  the code of handlers. -/
structure PStep (g : XGraph V X R) (h : Host V X) (p p' : Page V X R) : Prop where
  good : p'.Good g h
  step : Step g Any p.m p'.m
  el : p'.el = p.el
  boundary : p'.boundary = p.boundary
  len : p'.dirs.length = p.dirs.length
  dead : p.alive = false → p'.alive = false ∧ Step g Idle p.m p'.m
  track : ∀ j d s, p.dirs[j]? = some (d, s) → Track h p p' j d s

theorem PStep.trans {p q r : Page V X R} (h1 : PStep g h p q) (h2 : PStep g h q r) : PStep g h p r := by
  refine ⟨h2.good, h1.step.trans h2.step, h2.el.trans h1.el, h2.boundary.trans h1.boundary, h2.len.trans h1.len, fun hd => ?_, fun j d s hj => ?_⟩
  · obtain ⟨a1, a2⟩ := h1.dead hd
    obtain ⟨b1, b2⟩ := h2.dead a1
    exact ⟨b1, a2.trans b2⟩
  · have hs : proj j (since p.m r.m) = proj j (since p.m q.m) ++ proj j (since q.m r.m) := by rw [since_trans h1.step h2.step, proj_append]
    rcases h1.track j d s hj with ⟨a1, s1, a2, a3, a4, a5⟩ | ⟨a0, a1, v, l, a2, a3, a4⟩
    · rcases h2.track j d s1 a2 with ⟨b1, s2, b2, b3, b4, b5⟩ | ⟨b0, b1, v, l, b2, b3, b4⟩
      · refine Or.inl ⟨b1.trans a1, s2, b2, by rw [hs]; exact a3.trans h (h1.el ▸ b3), fun n hn => ?_, fun e he hc => ?_⟩
        · rw [since_trans h1.step h2.step]
          rcases a4 n hn with hk | hk
          · exact (b4 n hk).imp id Killed.right
          · exact Or.inr hk.left
        · obtain ⟨c1, c2⟩ := a5 e (h2.step.vs.trans he) hc
          obtain ⟨c3, c4⟩ := b5 e he (by rw [c1]; exact hc)
          exact ⟨c3.trans c1, by rw [hs, c2, c4]; rfl⟩
      · refine Or.inr ⟨a1.symm.trans b0, b1, v, _, a3.trans h (h1.el ▸ b2), by rw [hs, b3, h1.el, List.append_assoc], fun n hn => ?_⟩
        rw [since_trans h1.step h2.step]
        rcases a4 n hn with hk | hk
        · exact (b4 n hk).right
        · exact hk.left
    · obtain ⟨b1, b2⟩ := h2.dead a1
      refine Or.inr ⟨a0, b1, v, l, a2, ?_, fun n hn => ?_⟩
      · rw [hs, a3, proj_none (fun e he hj => by rw [(b2.since.2 e he).1] at hj; cases hj), List.append_nil]
      · rw [since_trans h1.step h2.step]; exact (a4 n hn).left

/-- A step of the memory only, without events of directives and without runs. -/
theorem pstep_mem {p : Page V X R} (hp : p.Good g h) {m' : Mem V X R} (hs : Step g Idle p.m m') : PStep g h p { p with m := m' } := by
  have hn : ∀ j, proj j (since p.m m') = [] := fun j => proj_none (fun e he hj => by rw [(hs.since.2 e he).1] at hj; cases hj)
  refine ⟨⟨hs.inv, hp.2.step h hs.vs hs.next⟩, hs.any, rfl, rfl, rfl, fun hd => ⟨hd, hs⟩, fun j d s hj => Or.inl ⟨rfl, s, hj, ?_, fun n hn => Or.inl hn, fun e _ _ => ⟨rfl, hn j⟩⟩⟩
  show Moves h p.el j s.vis (proj j (since p.m m')) s.vis
  rw [hn j]; exact .nil _

theorem pstep_round (hg : g.Acyclic) (p : Page V X R) (hp : p.Good g h) (ha : p.alive = true) : PStep g h p (p.round g h) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := round_ok h hg p hp
  refine ⟨a1, (a2.trans a3).trans a4, rfl, rfl, a6, fun hd => (by rw [ha] at hd; cases hd), fun j d s hj => Or.inl ⟨rfl, _, (a7 j d s hj).out, ?_, ?_, ?_⟩⟩
  · have r := a7 j d s hj
    rw [r.proj]
    exact ((Moves.one h (stepA_ok h hg _ _ _ _ _ r.a.inv r.a.good).move).trans h (Moves.one h (stepB_ok h hg p.el _ _ _ _ r.b.inv r.b.good).move)).trans h
      (Moves.one h (stepC_ok h hg _ _ _ _ _ r.c.inv r.c.good).move)
  · intro n hn
    have r := a7 j d s hj
    rw [r.whole, r.a.whole, r.b.whole, r.c.whole]
    rcases stepA_keeps h hg _ _ _ _ _ r.a.inv r.a.good n hn with k | k
    · rcases stepB_keeps h hg p.el _ _ _ _ r.b.inv r.b.good n k with k | k
      · rcases stepC_keeps h hg _ _ _ _ _ r.c.inv r.c.good n k with k | k
        · exact Or.inl k
        · exact Or.inr (k.right.left.right)
      · exact Or.inr (k.right.left.right.left)
    · exact Or.inr (k.right.left.left.left)
  · intro e he hc
    have r := a7 j d s hj
    have vC : VerStep (stepC g h p.el j d (p.st2 g h j d s) (p.memC g h j)).2.ds e := r.c.after.vs.trans he
    have vB : VerStep (stepB g h j d (p.st1 g h j d s) (p.memB g h j)).2.ds e := ((r.b.after.vs.trans r.c.before.vs).trans r.c.own.vs).trans vC
    have vA : VerStep (stepA g h p.el j d s (p.memA g h j)).2.ds e := ((r.a.after.vs.trans r.b.before.vs).trans r.b.own.vs).trans vB
    obtain ⟨e1, e2⟩ := stepA_calm h hg r.a.inv r.a.good vA hc
    have e1' : p.st1 g h j d s = s := e1
    obtain ⟨f1, f2⟩ := stepB_calm h hg r.b.inv r.b.good vB (by rw [e1']; exact hc)
    have f1' : p.st2 g h j d s = s := f1.trans e1'
    obtain ⟨k1, k2⟩ := stepC_calm h hg r.c.inv r.c.good vC (by rw [f1']; exact hc)
    refine ⟨?_, by rw [r.proj, e2, f2, k2]; rfl⟩
    rw [Page.st3, k1, f1']

/-! ### The removal of the element -/

theorem killDir_ok (hg : g.Acyclic) (el i : Nat) (d : Dir V X) (s : DSt V X) (m : Mem V X R) (hi : Inv g m.ds)
    (hs : s.Good g h el i d m.ds m.next) :
    Step g (For i) m (killDir g h i d s m).2 ∧ (killDir g h i d s m).1.Good g h el i d (killDir g h i d s m).2.ds (killDir g h i d s m).2.next ∧
    ((killDir g h i d s m).2.exc = m.exc ∧ (killDir g h i d s m).2.runs = m.runs) ∧
    (∀ n ∈ s.ids, Killed n (since m (killDir g h i d s m).2)) ∧ proj i (since m (killDir g h i d s m).2) = s.vis.ending i el := by
  have nil : proj i (since m m) = [] := by rw [since_same rfl]; rfl
  match s, hs with
  | .use none, hs => exact ⟨Step.refl hi, hs, ⟨rfl, rfl⟩, fun n hn => by simp [DSt.ids] at hn, nil⟩
  | .use (some a), ⟨ref, p, h1, h2, h3, h4⟩ =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := killApp_ok h hg i a m hi h3
    exact ⟨a1, ⟨ref, p, h1⟩, ⟨a3, a2⟩, a4, a5⟩
  | .att a, ⟨e, h1, h2, h3, h4⟩ =>
    obtain ⟨a1, a2, a3, a4⟩ := killO_ok h hg (el := el) (i := i) (cur := a.cur) a.child m hi h4
    refine ⟨a1, ⟨e, h1, h2.step a1.vs, fun hr => ?_, fun c hc => by cases hc⟩, ⟨a3, a2⟩, fun n hn => ?_, a4⟩
    · obtain ⟨m0, b1, b2, b3⟩ := h3 hr; exact ⟨m0, b1, b2, b3.trans a1.vs⟩
    · cases hch : a.child with
      | none => simp [DSt.ids, hch] at hn
      | some c =>
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h4 c hch
        simp only [killDir, hch, killO]
        exact (kill_ok h hg c m hi c5).2.2.2 n (by simpa [DSt.ids, hch] using hn)

theorem remove_ok (hg : g.Acyclic) (p : Page V X R) (hp : p.Good g h) :
    PStep g h p (p.remove g h) ∧ (p.remove g h).m.exc = p.m.exc ∧ (p.remove g h).alive = false ∧ (p.remove g h).m.runs = p.m.runs := by
  unfold Page.remove
  cases ha : p.alive with
  | false =>
    have := pstep_mem h hp (Step.refl hp.1)
    exact ⟨this, rfl, ha, rfl⟩
  | true =>
    simp only [↓reduceIte]
    have hsw : Sweeps g h p.el (fun a b => b.exc = a.exc ∧ b.runs = a.runs) (killDir g h) := fun i d s m hi hs =>
      have q := killDir_ok h hg p.el i d s m hi hs
      ⟨q.1, q.2.1, q.2.2.1⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := sweep_ok h hsw (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ x y => ⟨y.1.trans x.1, y.2.trans x.2⟩) p.dirs 0 p.m hp.1 hp.2
    refine ⟨⟨⟨a1.inv, a3⟩, a1.any, rfl, rfl, a4, fun hd => (by rw [ha] at hd; cases hd), fun j d s hj => Or.inr ⟨ha, rfl, s.vis, [], .nil _, ?_, ?_⟩⟩, a2.1, trivial, a2.2⟩
    · obtain ⟨b1, _⟩ := a5 j d s hj
      simp only [Nat.zero_add] at b1
      show proj j (since p.m (sweep (killDir g h) 0 p.dirs p.m).2) = _
      rw [b1.proj]
      exact (killDir_ok h hg p.el j d s _ b1.inv b1.good).2.2.2.2
    · obtain ⟨b1, _⟩ := a5 j d s hj
      simp only [Nat.zero_add] at b1
      intro n hn
      show Killed n (since p.m (sweep (killDir g h) 0 p.dirs p.m).2)
      rw [b1.whole]
      exact ((killDir_ok h hg p.el j d s _ b1.inv b1.good).2.2.2.1 n hn).right.left

theorem idle_print {V X : Type} (e : Ev V X) (he : e.isPrint) : Idle e := by
  cases e <;> simp_all [Ev.isPrint, Idle, Ev.dirOf]

theorem idle_push {m : Mem V X R} (hi : Inv g m.ds) {e : Ev V X} (he : Idle e) : Step g Idle m (m.push e) := Step.push hi he

theorem fail_ok (hg : g.Acyclic) (x : X) (p : Page V X R) (hp : p.Good g h) : PStep g h p (p.fail g h x) ∧ (p.fail g h x).m.exc = none ∧
    (p.fail g h x).alive = (p.alive && !p.boundary) := by
  unfold Page.fail
  have q0 : PStep g h p { p with m := { p.m with exc := none } } := pstep_mem h hp (Step.same hp.1 rfl (Nat.le_refl _) (Nat.le_refl _) rfl)
  dsimp only
  by_cases hb : p.boundary = true
  · rw [ite_eq_left hb]
    obtain ⟨r1, r2, r3, _⟩ := remove_ok h hg _ q0.good
    exact ⟨(q0.trans h r1).trans h (pstep_mem h r1.good (idle_push r1.good.1 ⟨rfl, fun _ _ => by simp⟩)), r2, r3.trans (by simp [hb])⟩
  · rw [ite_eq_right hb]
    exact ⟨pstep_mem h hp (Step.trans (Step.same (b := { p.m with exc := none }) hp.1 rfl (Nat.le_refl _) (Nat.le_refl _) rfl) (idle_push (m := { p.m with exc := none }) (e := .uncaught x) hp.1 ⟨rfl, fun _ _ => by simp⟩)), rfl, by simp [hb]⟩

/-! ### Flushes and operations -/

theorem flush_ok (hg : g.Acyclic) : ∀ (n : Nat) (p : Page V X R), p.Good g h → p.alive = true → p.m.exc = none →
    PStep g h p (p.flush g h n).1 ∧ (p.flush g h n).1.m.exc = none
  | 0, p, hp, _, hx => ⟨pstep_mem h hp (Step.refl hp.1), hx⟩
  | n + 1, p, hp, ha, hx => by
    have r := pstep_round h hg p hp ha
    unfold Page.flush
    dsimp only
    split
    · obtain ⟨f1, f2, _⟩ := fail_ok h hg _ (p.round g h) r.good
      exact ⟨r.trans h f1, f2⟩
    · rename_i hx'
      split
      · exact ⟨r, hx'⟩
      · obtain ⟨a1, a2⟩ := flush_ok hg n (p.round g h) r.good ha hx'
        exact ⟨r.trans h a1, a2⟩

theorem step_ok (hg : g.Acyclic) (p : Page V X R) (hp : p.Good g h) (hx : p.m.exc = none) (o : Op V X) :
    PStep g h p (p.step g h o) ∧ (p.step g h o).m.exc = none := by
  cases o with
  | handler c =>
    have q := exec_ok h hg false false c [] [] p.m hp.1
    unfold Page.step
    dsimp only
    split
    · refine ⟨pstep_mem h hp ((q.step.mono idle_print).trans (idle_push q.step.inv ⟨rfl, fun _ _ => by simp⟩)), ?_⟩
      show (exec g h false false c [] [] p.m).m.exc = none
      rw [q.exc]; exact hx
    · exact ⟨pstep_mem h hp (q.step.mono idle_print), by rw [← hx]; exact q.exc⟩
  | flush n =>
    unfold Page.step
    dsimp only
    split
    · rename_i ha; exact flush_ok h hg n p hp ha hx
    · exact ⟨pstep_mem h hp (Step.refl hp.1), hx⟩
  | remove =>
    obtain ⟨a1, a2, _⟩ := remove_ok h hg p hp
    exact ⟨a1, a2.trans hx⟩

/-- **Every sequence of operations** (event handlers with any code, flushes, the removal of the element)
  is a `PStep`. -/
theorem runOps_ok (hg : g.Acyclic) : ∀ (ops : List (Op V X)) (p : Page V X R), p.Good g h → p.m.exc = none →
    PStep g h p (p.runOps g h ops) ∧ (p.runOps g h ops).m.exc = none
  | [], p, hp, hx => ⟨pstep_mem h hp (Step.refl hp.1), hx⟩
  | o :: ops, p, hp, hx => by
    obtain ⟨a1, a2⟩ := step_ok h hg p hp hx o
    obtain ⟨b1, b2⟩ := runOps_ok hg ops _ a1.good a2
    exact ⟨a1.trans h b1, b2⟩

/-- The page before the block effects of its attach tags have run. -/
def blank (h : Host V X) (vals : Nat → V) (dirs : List (Dir V X)) (el : Nat) (boundary : Bool) : Page V X R :=
  ⟨dirs.map (fun d => (d, d.start h)), el, ⟨DS.init vals, 0, [], none, 0⟩, true, boundary⟩

theorem blank_good (vals : Nat → V) (dirs : List (Dir V X)) (el : Nat) (b : Bool) : (blank (R := R) h vals dirs el b).Good g h := by
  refine ⟨init_inv g vals, fun k dir s hk => ?_⟩
  simp only [blank, List.getElem?_map, Option.map_eq_some_iff] at hk
  obtain ⟨d, _, hd⟩ := hk
  cases d with
  | use ref p => cases hd; exact ⟨ref, p, rfl⟩
  | attach e => cases hd; exact ⟨e, rfl, vr_nil _, fun hr => by simp at hr, fun c hc => by simp at hc⟩

/-- The creation of the element. -/
theorem mount_ok (hg : g.Acyclic) (vals : Nat → V) (dirs : List (Dir V X)) (el : Nat) (b : Bool) :
    PStep g h (blank h vals dirs el b) (mount g h vals dirs el b) ∧ (mount g h vals dirs el b).m.exc = none := by
  have hp := blank_good (g := g) h vals dirs el b
  obtain ⟨a1, a2, a3, a4, a5⟩ := phase_sweep h (sweepsA h hg el) _ 0 _ hp.1 hp.2
  have q : PStep g h (blank h vals dirs el b) ((blank (R := R) h vals dirs el b).afterA g h |> fun q => ⟨q.1, el, q.2, true, b⟩) := by
    refine ⟨⟨a1.inv, a3⟩, a1.any, rfl, rfl, a4, fun hd => (by cases hd), fun j d s hj => Or.inl ⟨rfl, _, (a5 j d s hj).2, ?_, ?_, ?_⟩⟩
    all_goals obtain ⟨r, _⟩ := a5 j d s hj
    all_goals simp only [Nat.zero_add] at r ⊢
    · have := r.proj
      simp only [blank, Page.afterA] at this ⊢
      rw [this]
      exact Moves.one h (stepA_ok h hg _ _ _ _ _ r.inv r.good).move
    · intro n hn
      have := r.whole
      simp only [blank, Page.afterA] at this ⊢
      rw [this]
      exact (stepA_keeps h hg _ _ _ _ _ r.inv r.good n hn).imp id (fun k => k.right.left)
    · intro e he hc
      have := r.proj
      simp only [blank, Page.afterA] at this ⊢
      rw [this]
      obtain ⟨e1, e2⟩ := stepA_calm h hg r.inv r.good (r.after.vs.trans he) hc
      exact ⟨congrArg DSt.core e1, e2⟩
  unfold mount
  dsimp only
  split
  · obtain ⟨f1, f2, _⟩ := fail_ok h hg _ _ q.good
    exact ⟨q.trans h f1, f2⟩
  · rename_i hx
    exact ⟨q, hx⟩

end SvelteReactivity.Pkg14ElementDirectives06
