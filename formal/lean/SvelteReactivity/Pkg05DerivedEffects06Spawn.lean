/-
  Annex D.1, package 05-derived-effects-06: the run of an effect that runs when it is created, on
  the extended machine of `MachineEffects.lean` (sec-annex-d-lean-machine-ext).

  * `spawn_runs_now` (req effect.pre.immediate, req effect.root): the call that creates a pre or a
    root effect starts the run of its function at once and, unless an exception propagates, ends it
    before it returns to the function that made the call.
  * `spawn_user_waits` (req effect.pre.immediate, req effect.root): the creation of a user effect
    starts no run and schedules it.
  * `root_creates` (req effect.root): the effects created during the function of a root effect are
    its descendants; the user effects among them are scheduled and not run when the call returns.
  * `root_users_next_flush` (req effect.root): the next flush runs them.

  Clause references: sec-createeffect, sec-updatereaction, sec-flushbatch, sec-effect-root.
-/
import SvelteReactivity.Pkg05DerivedEffects06Machine

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R)

/-! ### Records -/

/-- What an operation that neither creates, runs nor destroys an effect keeps of the effect records
  (sec-reactivity-effect-records): which effects exist, their template, [[Parent]], [[Destroyed]] and
  [[HasRun]]. -/
def Recs (st st' : MS V X R) : Prop :=
  ∀ e, (st.effs e = none → st'.effs e = none) ∧
    ∀ r, st.effs e = some r → ∃ r', st'.effs e = some r' ∧ r'.t = r.t ∧ r'.parent = r.parent ∧
      r'.dead = r.dead ∧ r'.ran = r.ran

omit [Inhabited V] [DecidableEq V] in
theorem recs_effs {st st' : MS V X R} (h : st'.effs = st.effs) : Recs st st' :=
  fun e => ⟨fun hn => by rw [h]; exact hn, fun r hr => ⟨r, by rw [h]; exact hr, rfl, rfl, rfl, rfl⟩⟩

omit [Inhabited V] [DecidableEq V] in
theorem Recs.trans {a b c : MS V X R} (h1 : Recs a b) (h2 : Recs b c) : Recs a c := by
  intro e
  refine ⟨fun hn => (h2 e).1 ((h1 e).1 hn), fun r hr => ?_⟩
  obtain ⟨r1, h1', a1, b1, c1, d1⟩ := (h1 e).2 r hr
  obtain ⟨r2, h2', a2, b2, c2, d2⟩ := (h2 e).2 r1 h1'
  exact ⟨r2, h2', a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1⟩

omit [Inhabited V] [DecidableEq V] in
theorem recs_oset {st st' : MS V X R} {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (h : st'.effs = oset st.effs a r') (h1 : r'.t = r.t) (h2 : r'.parent = r.parent) (h3 : r'.dead = r.dead)
    (h4 : r'.ran = r.ran) : Recs st st' := by
  intro e
  rw [h]
  by_cases hea : e = a
  · subst hea
    exact ⟨fun hn => (by rw [ha] at hn; cases hn), fun q hq => (by
      rw [ha] at hq; cases hq; exact ⟨r', by simp [oset], h1, h2, h3, h4⟩)⟩
  · exact ⟨fun hn => by simp [oset, hea, hn], fun q hq => ⟨q, by simp [oset, hea, hq], rfl, rfl, rfl, rfl⟩⟩

theorem abortE_recs (why : Why) (e : Nat) (st : MS V X R) : Recs st (abortE g why e st) := by
  unfold abortE
  split
  · rename_i r hr
    split
    · exact recs_oset hr (wrList_effs g _ _) rfl rfl rfl rfl
    · exact recs_effs rfl
  · exact recs_effs rfl

theorem teardownE_recs (e : Nat) (st : MS V X R) : Recs st (teardownE g e st) := by
  unfold teardownE
  split
  · rename_i r hr
    split
    · exact recs_oset hr (wrList_effs g _ _) rfl rfl rfl rfl
    · exact recs_effs rfl
  · exact recs_effs rfl

omit [Inhabited V] [DecidableEq V] in
theorem clearKids_recs (e : Nat) (st : MS V X R) : Recs st (clearKids e st) := by
  unfold clearKids
  split
  · rename_i r hr; exact recs_oset hr rfl rfl rfl rfl rfl
  · exact recs_effs rfl

omit [Inhabited V] [DecidableEq V] in
theorem unlink_recs (e : Nat) (st : MS V X R) : Recs st (unlink e st) := by
  unfold unlink
  split
  · split
    · split
      · rename_i rp hp; exact recs_oset hp rfl rfl rfl rfl rfl
      · exact recs_effs rfl
    · exact recs_effs rfl
  · exact recs_effs rfl

omit [Inhabited V] [DecidableEq V] in
theorem attach_recs (par : Option Nat) (c : Nat) (st : MS V X R) : Recs st (attach par c st) := by
  unfold attach
  split
  · split
    · rename_i rp hp; exact recs_oset hp rfl rfl rfl rfl rfl
    · exact recs_effs rfl
  · exact recs_effs rfl

omit [Inhabited V] [DecidableEq V] in
theorem attach_ev (par : Option Nat) (c : Nat) (st : MS V X R) : (attach par c st).ev = st.ev := by
  unfold attach; split <;> (try split) <;> rfl

omit [Inhabited V] [DecidableEq V] in
theorem attach_sched (par : Option Nat) (c : Nat) (st : MS V X R) : (attach par c st).sched = st.sched := by
  unfold attach; split <;> (try split) <;> rfl

theorem startRun_recs (e : Nat) (st : MS V X R) : Recs st (startRun g e st) := by
  unfold startRun
  dsimp only
  split
  · rename_i r hr; exact (abortE_recs g .rerun e st).trans (recs_oset hr rfl rfl rfl rfl rfl)
  · exact abortE_recs g .rerun e st

/-- The first run of a new effect (steps 1 to 5 of sec-updatereaction): no controller is aborted, so
  the start of run 0 is the only event. -/
theorem startRun_new (t : Nat) (st : MS V X R) :
    (startRun g st.next (create t st)).ev = st.ev ++ [MEv.create st.next t (topEff st), MEv.start st.next 0] ∧
      (startRun g st.next (create t st)).stk = ⟨st.next, [], [], false⟩ :: st.stk ∧
      (startRun g st.next (create t st)).sched = st.sched := by
  have h : (create t st).effs st.next = some ⟨t, topEff st, [], [], false, false, false, none, 0, false⟩ := by
    simp [create, oset]
  have ha : abortE g .rerun st.next (create t st) = create t st := by
    unfold abortE; rw [h]; rfl
  unfold startRun
  simp only [ha, h]
  refine ⟨?_, rfl, rfl⟩
  show (st.ev ++ [MEv.create st.next t (topEff st)]) ++ [MEv.start st.next 0] = _
  simp

omit [Inhabited V] [DecidableEq V] in
theorem topEff_map (st : MS V X R) : topEff st = (st.stk.map Fr.e).head? := by
  unfold topEff; rw [← List.head?_map]

/-- The end of a run (step 7 of sec-updatereaction) is recorded in the events. -/
theorem commitRun_stop (td : Option (List (Nat × V))) (st : MS V X R) {f : Fr V X} {fs : List (Fr V X)}
    (hstk : st.stk = f :: fs) (hf : (st.effs f.e).isSome = true) :
    ∃ l, (commitRun g td st).ev = st.ev ++ l ∧ ∃ a b, MEv.stop f.e a b ∈ l := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hf
  unfold commitRun
  simp only [hstk, hr]
  by_cases hd : r.dead = true
  · simp only [hd, ↓reduceIte]
    cases td with
    | some ws =>
      exact ⟨[MEv.stop f.e true f.rq, MEv.teardown f.e], by rw [(wrList_stk g _ _).2]; simp, _, _, by simp; exact ⟨rfl, rfl⟩⟩
    | none => exact ⟨[MEv.stop f.e false f.rq], rfl, _, _, by simp; exact ⟨rfl, rfl⟩⟩
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨[MEv.stop f.e td.isSome f.rq], by unfold schedule; split <;> rfl, _, _, by simp; exact ⟨rfl, rfl⟩⟩
    · exact ⟨[MEv.stop f.e td.isSome f.rq], rfl, _, _, by simp; exact ⟨rfl, rfl⟩⟩

variable (hg : g.x.Acyclic)
include hg

omit hg in
theorem post_exc_false {st st' : MS V X R} (p : Post g st st') (h : st'.exc = false) : st.exc = false := by
  cases hx : st.exc
  · rfl
  · rw [p.exc hx] at h; cases h

/-- The rest of a function, when no exception propagates, runs to the end of the run in progress
  (step 7 of sec-updatereaction): the end of that run is one of its events. -/
theorem exec_stops (n : Nat) : ∀ (p : EP V X) (st : MS V X R) (e : Nat), Good g st → st.stk.map Fr.e = e :: (st.stk.map Fr.e).tail →
    (st.effs e).isSome = true → (go g n (.exec p) st).exc = false →
    ∃ l, (go g n (.exec p) st).ev = st.ev ++ l ∧ ∃ a b, MEv.stop e a b ∈ l := by
  induction n with
  | zero => intro p st e _ _ _ h; exact absurd h (by simp [go])
  | succ n ih =>
    intro p st e hs htop he hx
    have key : ∀ {st1 : MS V X R} (q : EP V X), Post g st st1 → st1.stk.map Fr.e = st.stk.map Fr.e →
        (go g n (.exec q) st1).exc = false →
        ∃ l, (go g n (.exec q) st1).ev = st.ev ++ l ∧ ∃ a b, MEv.stop e a b ∈ l := by
      intro st1 q p1 hst h1
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp he
      obtain ⟨r1, hr1, _⟩ := p1.effs e r hr
      obtain ⟨l, el, a, b, hm⟩ := ih q st1 e p1.good (by rw [hst]; exact htop) (by rw [hr1]; rfl) h1
      obtain ⟨l0, el0, _⟩ := p1.ev
      exact ⟨l0 ++ l, by rw [el, el0, List.append_assoc], a, b, List.mem_append.mpr (.inr hm)⟩
    cases p with
    | done td =>
      rw [go]
      cases hstk : st.stk with
      | nil => rw [hstk] at htop; cases htop
      | cons f fs =>
        rw [hstk] at htop
        have hfe : f.e = e := by simpa using htop
        obtain ⟨l, el, a, b, hm⟩ := commitRun_stop g td st hstk (by rw [hfe]; exact he)
        exact ⟨l, el, a, b, by rw [← hfe]; exact hm⟩
    | throw =>
      rw [go] at hx
      exfalso
      unfold abruptRun at hx
      split at hx
      · cases hx
      · dsimp only at hx
        split at hx
        · cases hx
        · split at hx <;> cases hx
    | read s k =>
      rw [go] at hx ⊢
      have kr := readE_keep g hg hs (tracksTop g st) s
      exact key _ kr.post kr.stk hx
    | readU s k =>
      rw [go] at hx ⊢
      have kr := readE_keep g hg hs false s
      exact key _ kr.post kr.stk hx
    | write i v next =>
      rw [go] at hx ⊢
      have kr := wr_keep g hs (tracksTop g st) i v
      exact key _ kr.post kr.stk hx
    | assign d v next =>
      rw [go] at hx ⊢
      have kr := asgE_keep g hg hs d v
      exact key _ kr.post kr.stk hx
    | spawn t next =>
      rw [go] at hx ⊢
      obtain ⟨p1, sh⟩ := go_post g hg n (.spawn t) hs
      split
      · rename_i h1
        rw [ite_eq_left h1] at hx
        exact absurd ((abruptRun_ok g hg p1.good).1.exc h1) (by rw [hx]; simp)
      · rename_i h1
        rw [ite_eq_right h1] at hx
        exact key _ p1 (sh (by simpa using h1)).2 hx
    | flush next =>
      rw [go] at hx ⊢
      obtain ⟨p1, sh⟩ := go_post g hg n .flush hs
      split
      · rename_i h1
        rw [ite_eq_left h1] at hx
        exact absurd ((abruptRun_ok g hg p1.good).1.exc h1) (by rw [hx]; simp)
      · rename_i h1
        rw [ite_eq_right h1] at hx
        exact key _ p1 (sh (by simpa using h1)).2 hx
    | signal next =>
      rw [go] at hx ⊢
      have kr := setRq_keep g hs
      exact key _ kr.post kr.stk hx
    | tracking k => rw [go] at hx ⊢; exact key _ (Post.refl g hs) rfl hx

/-- **An effect created with `$effect.pre` or `$effect.root` runs in the call that creates it**
  (req effect.pre.immediate, req effect.root; step 5 of sec-createeffect, sec-updatereaction). For
  every well-formed state, whatever runs are in progress (none, that of a pre effect, of a user
  effect, of a root effect, at any depth), the events of the call are the creation of the effect,
  whose parent is the running effect, then at once the start of its first run, and, unless an
  exception propagates out of the call, the end of that run, all before the call returns; the runs in
  progress are then those that were in progress before the call. -/
theorem spawn_runs_now (n t : Nat) {st : MS V X R} (hs : Good g st) (hsv : g.server = false)
    (hk : g.kind t ≠ .user) :
    ∃ l, (go g (n + 1) (.spawn t) st).ev =
        st.ev ++ MEv.create st.next t (topEff st) :: MEv.start st.next 0 :: l ∧
      ((go g (n + 1) (.spawn t) st).exc = false →
        (∃ a b, MEv.stop st.next a b ∈ l) ∧
        (go g (n + 1) (.spawn t) st).stk.map Fr.e = st.stk.map Fr.e ∧
        topEff (go g (n + 1) (.spawn t) st) = topEff st) := by
  obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
    (fun e he => List.mem_range.mpr he)) t
  obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
  obtain ⟨ev3, stk3, _⟩ := startRun_new g t st
  have p4 := (go_post g hg n (.exec (g.prog t)) p3.good).1
  have hsome : ((startRun g st.next (create t st)).effs st.next).isSome = true := by
    obtain ⟨r, hr, _⟩ := create_new t st
    obtain ⟨r', hr', _⟩ := p3.effs _ r hr
    rw [hr']; rfl
  have hgo : go g (n + 1) (.spawn t) st =
      if (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).exc = true
      then go g n (.destroyE st.next) (go g n (.exec (g.prog t)) (startRun g st.next (create t st)))
      else attach (topEff st) st.next (go g n (.exec (g.prog t)) (startRun g st.next (create t st))) := by
    rw [go]
    simp only [hsv, Bool.false_eq_true, ↓reduceIte]
  have hshape := (go_post g hg (n + 1) (.spawn t) hs).2
  rw [hgo] at hshape ⊢
  obtain ⟨l4, el4, _⟩ := p4.ev
  split
  · rename_i hexc
    have p5 := (go_post g hg n (.destroyE st.next) p4.good).1
    obtain ⟨l5, el5, _⟩ := p5.ev
    refine ⟨l4 ++ l5, by rw [el5, el4, ev3]; simp, fun hx => ?_⟩
    rw [p5.exc hexc] at hx; cases hx
  · rename_i hexc
    rw [ite_eq_right hexc] at hshape
    obtain ⟨l, el, a, b, hm⟩ := exec_stops g hg n (g.prog t) _ st.next p3.good (by rw [stk3]; rfl) hsome
      (by simpa using hexc)
    refine ⟨l, by rw [attach_ev, el, ev3]; simp, fun hx => ⟨⟨a, b, hm⟩, (hshape hx).2, ?_⟩⟩
    exact (topEff_map _).trans ((congrArg List.head? (hshape hx).2).trans (topEff_map st).symm)

omit hg in
/-- The creation of a user effect (step 4 of sec-createeffect; req effect.pre.immediate, req
  effect.root) starts no run: its only event is the creation, and the effect is scheduled for the
  next flush. -/
theorem spawn_user_waits (n t : Nat) (st : MS V X R) (hsv : g.server = false) (hk : g.kind t = .user) :
    (go g (n + 1) (.spawn t) st).ev = st.ev ++ [MEv.create st.next t (topEff st)] ∧
      st.next ∈ (go g (n + 1) (.spawn t) st).sched := by
  rw [go]
  simp only [hsv, Bool.false_eq_true, ↓reduceIte, hk]
  obtain ⟨b, hb, _⟩ := ensureBatch_eq (create t st)
  rw [attach_ev, attach_sched, hb]
  constructor
  · unfold schedule; split <;> rfl
  · unfold schedule; split
    · assumption
    · simp

/-! ### The effects that a function creates -/

omit hg [Inhabited V] [DecidableEq V] in
/-- The programs that do not call `flushSync()` (sec-flushsync), themselves or through the functions
  of the pre and root effects that they create, whose templates are in `S`. User effects may be of
  any template: their functions run in the flush (req effect.root). -/
inductive NoFlush (S : Nat → Prop) : EP V X → Prop where
  | done (td) : NoFlush S (.done td)
  | throw : NoFlush S .throw
  | read {s k} (h : ∀ x, NoFlush S (k x)) : NoFlush S (.read s k)
  | readU {s k} (h : ∀ x, NoFlush S (k x)) : NoFlush S (.readU s k)
  | write {i v next} (h : NoFlush S next) : NoFlush S (.write i v next)
  | assign {d v next} (h : NoFlush S next) : NoFlush S (.assign d v next)
  | spawn {t next} (ht : g.kind t ≠ .user → S t) (h : NoFlush S next) : NoFlush S (.spawn t next)
  | signal {next} (h : NoFlush S next) : NoFlush S (.signal next)
  | tracking {k} (h : ∀ b, NoFlush S (k b)) : NoFlush S (.tracking k)

omit hg [Inhabited V] [DecidableEq V] in
/-- What a function that runs outside a flush and calls no flush does to the effect tree, for the
  effects numbered from `c` (req effect.root, sec-createeffect): the only runs that it starts are
  those of pre and root effects; the effects that existed keep their [[Parent]] and are not
  destroyed by it; every effect that it creates has a parent from `c` on, created before it, is not
  destroyed, and, if it is a user effect, is scheduled. -/
structure Grow (c : Nat) (st st' : MS V X R) : Prop where
  ev : ∃ l, st'.ev = st.ev ++ l ∧ ∀ e k, MEv.start e k ∈ l → ∃ r, st'.effs e = some r ∧ g.kind r.t ≠ .user
  old : ∀ e r, st.effs e = some r → ∃ r', st'.effs e = some r' ∧ r'.t = r.t ∧ r'.parent = r.parent ∧ r'.dead = r.dead
  new : ∀ e r, st.effs e = none → st'.effs e = some r → (∃ q, r.parent = some q ∧ c ≤ q ∧ q < e ∧ (st'.effs q).isSome = true) ∧
    r.dead = false ∧
    (g.kind r.t = .user → e ∈ st'.sched)
  sched : ∀ e ∈ st.sched, e ∈ st'.sched

omit hg [Inhabited V] [DecidableEq V] in
theorem Grow.trans {c : Nat} {a b d : MS V X R} (h1 : Grow g c a b) (h2 : Grow g c b d) : Grow g c a d := by
  obtain ⟨l1, e1, s1⟩ := h1.ev
  obtain ⟨l2, e2, s2⟩ := h2.ev
  refine ⟨⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun e k h => ?_⟩, fun e r hr => ?_, fun e r hn hr => ?_,
    fun e he => h2.sched e (h1.sched e he)⟩
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨r, hr, hk⟩ := s1 e k h
      obtain ⟨r', hr', ht, _⟩ := h2.old e r hr
      exact ⟨r', hr', by rw [ht]; exact hk⟩
    · exact s2 e k h
  · obtain ⟨r1, hr1, a1, b1, c1⟩ := h1.old e r hr
    obtain ⟨r2, hr2, a2, b2, c2⟩ := h2.old e r1 hr1
    exact ⟨r2, hr2, a2.trans a1, b2.trans b1, c2.trans c1⟩
  · cases hb : b.effs e with
    | none => exact h2.new e r hb hr
    | some rb =>
      obtain ⟨⟨q, hq, hcq, hqe, hqs⟩, hd, hu⟩ := h1.new e rb hn hb
      obtain ⟨r2, hr2, a2, b2, c2⟩ := h2.old e rb hb
      rw [hr] at hr2; cases hr2
      obtain ⟨rq, hrq⟩ := Option.isSome_iff_exists.mp hqs
      obtain ⟨rq', hrq', _⟩ := h2.old q rq hrq
      exact ⟨⟨q, by rw [b2]; exact hq, hcq, hqe, by rw [hrq']; rfl⟩, by rw [c2]; exact hd, fun hk => h2.sched e (hu (by rw [← a2]; exact hk))⟩

omit hg [Inhabited V] [DecidableEq V] in
theorem grow_recs {c : Nat} {st st' : MS V X R} (hr : Recs st st') (he : ∃ l, st'.ev = st.ev ++ l ∧ ∀ e n, MEv.start e n ∉ l)
    (hs : ∀ e ∈ st.sched, e ∈ st'.sched) : Grow g c st st' := by
  obtain ⟨l, el, sl⟩ := he
  refine ⟨⟨l, el, fun e k h => absurd h (sl e k)⟩, fun e r h => ?_, fun e r hn h => ?_, hs⟩
  · obtain ⟨r', h', a, b, d, _⟩ := (hr e).2 r h; exact ⟨r', h', a, b, d⟩
  · rw [(hr e).1 hn] at h; cases h

omit hg [Inhabited V] [DecidableEq V] in
theorem grow_oset {c : Nat} {st st' : MS V X R} {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (h : st'.effs = oset st.effs a r') (h1 : r'.t = r.t) (h2 : r'.parent = r.parent) (h3 : r'.dead = r.dead)
    (he : ∃ l, st'.ev = st.ev ++ l ∧ ∀ e n, MEv.start e n ∉ l) (hs : ∀ e ∈ st.sched, e ∈ st'.sched) :
    Grow g c st st' := by
  obtain ⟨l, el, sl⟩ := he
  refine ⟨⟨l, el, fun e k h => absurd h (sl e k)⟩, fun e q hq => ?_, fun e q hn hq => ?_, hs⟩
  · rw [h]
    by_cases hea : e = a
    · subst hea; rw [ha] at hq; cases hq; exact ⟨r', by simp [oset], h1, h2, h3⟩
    · exact ⟨q, by simp [oset, hea, hq], rfl, rfl, rfl⟩
  · rw [h] at hq
    by_cases hea : e = a
    · subst hea; rw [ha] at hn; cases hn
    · simp [oset, hea, hn] at hq

omit hg in
theorem Keep.grow {c : Nat} {st st' : MS V X R} (k : Keep g st st') (hr : Recs st st') : Grow g c st st' := by
  obtain ⟨l, el, _, sl⟩ := k.ev
  exact grow_recs g hr ⟨l, el, sl⟩ k.sched

omit hg in
theorem commitRun_grow {c : Nat} (td : Option (List (Nat × V))) {st : MS V X R} (hs : Good g st) :
    Grow g c st (commitRun g td st) := by
  have hev := commitRun_ev g td st
  unfold commitRun at hev ⊢
  split at hev
  · exact ⟨⟨[], by simp, by simp⟩, fun e r h => ⟨r, h, rfl, rfl, rfl⟩, fun e r hn h => by simp_all, fun _ h => h⟩
  · rename_i f fs _
    dsimp only at hev ⊢
    split at hev
    · exact grow_recs g (recs_effs rfl) hev (fun _ h => h)
    · rename_i r hr
      split at hev
      · rename_i hd
        split at hev
        · rename_i ws
          have hs1 : Good g ({ st with stk := passW g f st fs, held := st.held.filter (fun x => x ≠ f.e), ev := st.ev ++ [MEv.stop f.e true f.rq] ++ [MEv.teardown f.e] } : MS V X R) :=
            ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
          simp only [hd, ↓reduceIte]
          exact grow_recs g (recs_effs (wrList_effs g _ _)) hev (fun e h => (wrList_keep g ws hs1).sched e h)
        · simp only [hd, ↓reduceIte]
          exact grow_recs g (recs_effs rfl) hev (fun _ h => h)
      · rename_i hd
        have hd' : r.dead = false := by simpa using hd
        obtain ⟨l, el, sl⟩ := hev
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at el ⊢
        split at el
        · rename_i hdb
          simp only [hdb, ↓reduceIte]
          refine grow_oset g hr (schedule_effs _ _) rfl rfl hd'.symm ⟨l, el, sl⟩ (fun e he => ?_)
          unfold schedule; split
          · exact he
          · exact List.mem_append.mpr (.inl he)
        · rename_i hdb
          simp only [hdb, Bool.false_eq_true, ↓reduceIte]
          exact grow_oset g hr rfl rfl rfl hd'.symm ⟨l, el, sl⟩ (fun _ h => h)

/-- What a function that runs outside a flush, and calls no flush, does to the effect tree
  (req effect.root). -/
theorem exec_grow {S : Nat → Prop} (hS : ∀ t, S t → NoFlush g S (g.prog t)) (hsv : g.server = false) (c : Nat) (n : Nat) :
    (∀ (p : EP V X) (st : MS V X R) (q : Nat), Good g st → NoFlush g S p → topEff st = some q → c ≤ q →
      (st.effs q).isSome = true → (go g n (.exec p) st).exc = false → Grow g c st (go g n (.exec p) st)) ∧
    (∀ (t : Nat) (st : MS V X R) (q : Nat), Good g st → (g.kind t ≠ .user → S t) → topEff st = some q → c ≤ q →
      (st.effs q).isSome = true → (go g n (.spawn t) st).exc = false → Grow g c st (go g n (.spawn t) st)) := by
  induction n with
  | zero => exact ⟨fun p st q _ _ _ _ _ h => by simp [go] at h, fun t st q _ _ _ _ _ h => by simp [go] at h⟩
  | succ n ih =>
    obtain ⟨ihE, ihS⟩ := ih
    have top : ∀ {a b : MS V X R}, b.stk.map Fr.e = a.stk.map Fr.e → topEff b = topEff a := by
      intro a b h; rw [topEff_map, topEff_map a]; exact congrArg List.head? h
    constructor
    · intro p st q hs hp ht hc hq hx
      have key : ∀ {st1 : MS V X R} (r : EP V X), Post g st st1 → Grow g c st st1 → st1.stk.map Fr.e = st.stk.map Fr.e →
          NoFlush g S r → (go g n (.exec r) st1).exc = false → Grow g c st (go g n (.exec r) st1) := by
        intro st1 r p1 g1 hst hr h1
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hq
        obtain ⟨x1, hx1, _⟩ := p1.effs q x hx
        exact g1.trans g (ihE r st1 q p1.good hr (by rw [top hst]; exact ht) hc (by rw [hx1]; rfl) h1)
      cases hp with
      | done td => rw [go]; exact commitRun_grow g td hs
      | throw =>
        rw [go] at hx
        exfalso
        unfold abruptRun at hx
        split at hx
        · cases hx
        · dsimp only at hx
          split at hx
          · cases hx
          · split at hx <;> cases hx
      | @read s _ h =>
        rw [go] at hx ⊢
        have kr := readE_keep g hg hs (tracksTop g st) s
        exact key _ kr.post (Keep.grow g kr (recs_effs (readE_effs g _ _ st))) kr.stk (h _) hx
      | @readU s _ h =>
        rw [go] at hx ⊢
        have kr := readE_keep g hg hs false s
        exact key _ kr.post (Keep.grow g kr (recs_effs (readE_effs g _ _ st))) kr.stk (h _) hx
      | @write i v _ h =>
        rw [go] at hx ⊢
        have kr := wr_keep g hs (tracksTop g st) i v
        exact key _ kr.post (Keep.grow g kr (recs_effs (wr_effs g _ st _ _))) kr.stk h hx
      | @assign d v _ h =>
        rw [go] at hx ⊢
        have kr := asgE_keep g hg hs d v
        exact key _ kr.post (Keep.grow g kr (recs_effs (asgE_effs g _ _ st))) kr.stk h hx
      | @spawn t _ hk h =>
        rw [go] at hx ⊢
        obtain ⟨p1, sh⟩ := go_post g hg n (.spawn t) hs
        split
        · rename_i h1
          rw [ite_eq_left h1] at hx
          exact absurd ((abruptRun_ok g hg p1.good).1.exc h1) (by rw [hx]; simp)
        · rename_i h1
          rw [ite_eq_right h1] at hx
          exact key _ p1 (ihS _ st q hs hk ht hc hq (by simpa using h1)) (sh (by simpa using h1)).2 h hx
      | signal h =>
        rw [go] at hx ⊢
        have kr := setRq_keep g hs
        exact key _ kr.post (Keep.grow g kr (recs_effs (setRq_effs st))) kr.stk h hx
      | tracking h =>
        rw [go] at hx ⊢
        exact key _ (Post.refl g hs) (grow_recs g (recs_effs rfl) ⟨[], by simp, by simp⟩ (fun _ h => h)) rfl (h _) hx
    · intro t st q hs hk ht hc hq hx
      have hnone : st.effs st.next = none := by
        cases h' : st.effs st.next with
        | none => rfl
        | some _ => have := hs.2.1 st.next (by simp [h']); omega
      have hqn : q < st.next := hs.2.1 q hq
      obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
        (fun e he => List.mem_range.mpr he)) t
      by_cases hu : g.kind t = .user
      · obtain ⟨hev, hsch⟩ := spawn_user_waits g n t st hsv hu
        have hrec : Recs (create t st) (go g (n + 1) (.spawn t) st) := by
          rw [go]
          simp only [hsv, Bool.false_eq_true, ↓reduceIte, hu]
          exact ((recs_effs (ensureBatch_effs _)).trans (recs_effs (schedule_effs _ _))).trans (attach_recs _ _ _)
        have hmono : ∀ e ∈ st.sched, e ∈ (go g (n + 1) (.spawn t) st).sched := by
          rw [go]
          simp only [hsv, Bool.false_eq_true, ↓reduceIte, hu]
          rw [attach_sched]
          obtain ⟨b, hb, _⟩ := ensureBatch_eq (create t st)
          rw [hb]
          intro e he
          unfold schedule; split
          · exact he
          · exact List.mem_append.mpr (.inl he)
        refine ⟨⟨_, hev, by simp⟩, fun e r hr => ?_, fun e r hn hr => ?_, hmono⟩
        · have hne : e ≠ st.next := fun h => by rw [h, hnone] at hr; cases hr
          obtain ⟨r', hr', a, b, d, _⟩ := (hrec e).2 r (by simp [create, oset, hne, hr])
          exact ⟨r', hr', a, b, d⟩
        · by_cases hne : e = st.next
          · subst hne
            obtain ⟨r', hr', a, b, d, _⟩ := (hrec st.next).2 ⟨t, topEff st, [], [], false, false, false, none, 0, false⟩ (by simp [create, oset])
            rw [hr] at hr'; cases hr'
            obtain ⟨x, hx1⟩ := Option.isSome_iff_exists.mp hq
            obtain ⟨x', hx', _⟩ := (hrec q).2 x (by simp [create, oset, Nat.ne_of_lt hqn, hx1])
            exact ⟨⟨q, by rw [b]; exact ht, hc, hqn, by rw [hx']; rfl⟩, d, fun _ => hsch⟩
          · rw [(hrec e).1 (by simp [create, oset, hne, hn])] at hr; cases hr
      · obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
        obtain ⟨ev3, stk3, sched3⟩ := startRun_new g t st
        have hgo : go g (n + 1) (.spawn t) st =
            if (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).exc = true
            then go g n (.destroyE st.next) (go g n (.exec (g.prog t)) (startRun g st.next (create t st)))
            else attach (topEff st) st.next (go g n (.exec (g.prog t)) (startRun g st.next (create t st))) := by
          rw [go]
          simp only [hsv, Bool.false_eq_true, ↓reduceIte]
        rw [hgo] at hx ⊢
        have p4 := (go_post g hg n (.exec (g.prog t)) p3.good).1
        split
        · rename_i hexc
          rw [ite_eq_left hexc] at hx
          rw [(go_post g hg n (.destroyE st.next) p4.good).1.exc hexc] at hx; cases hx
        · rename_i hexc
          have hrec := startRun_recs g st.next (create t st)
          obtain ⟨rc, hrc, a, b, d, _⟩ := (hrec st.next).2 ⟨t, topEff st, [], [], false, false, false, none, 0, false⟩ (by simp [create, oset])
          have g3 : Grow g c st (startRun g st.next (create t st)) := by
            refine ⟨⟨_, ev3, fun e k h => ?_⟩, fun e r hr => ?_, fun e r hn hr => ?_, fun e he => by rw [sched3]; exact he⟩
            · have he : e = st.next := by simp at h; exact h.1
              subst he
              exact ⟨rc, hrc, by rw [a]; exact hu⟩
            · have hne : e ≠ st.next := fun h => by rw [h, hnone] at hr; cases hr
              obtain ⟨r', hr', a, b, d, _⟩ := (hrec e).2 r (by simp [create, oset, hne, hr])
              exact ⟨r', hr', a, b, d⟩
            · by_cases hne : e = st.next
              · subst hne
                rw [hr] at hrc; cases hrc
                obtain ⟨x, hx1⟩ := Option.isSome_iff_exists.mp hq
                obtain ⟨x', hx', _⟩ := (hrec q).2 x (by simp [create, oset, Nat.ne_of_lt hqn, hx1])
                exact ⟨⟨q, by rw [b]; exact ht, hc, hqn, by rw [hx']; rfl⟩, d, fun hk' => absurd (by rw [a] at hk'; exact hk') hu⟩
              · rw [(hrec e).1 (by simp [create, oset, hne, hn])] at hr; cases hr
          have g4 := ihE (g.prog t) _ st.next p3.good (hS t (hk hu)) (by unfold topEff; rw [stk3]; rfl) (by omega)
            (by rw [hrc]; rfl) (by simpa using hexc)
          exact (g3.trans g g4).trans g (grow_recs g (attach_recs _ _ _) ⟨[], by rw [attach_ev]; simp, by simp⟩
            (fun e he => by rw [attach_sched]; exact he))

omit hg [Inhabited V] [DecidableEq V] in
/-- Effect `e` is effect `c` or one of its descendants in the effect tree, following [[Parent]]
  (sec-reactivity-effect-records). -/
inductive Under (st : MS V X R) (c : Nat) : Nat → Prop where
  | refl : Under st c c
  | step {e p : Nat} {r : ER V X} (hr : st.effs e = some r) (hp : r.parent = some p) (h : Under st c p) : Under st c e

/-! ### The first run of the user effects of a root -/

omit hg [Inhabited V] [DecidableEq V] in
/-- A run of `e` has started (sec-runeffect). -/
def HasStart (e : Nat) (ev : List (MEv R)) : Prop := ∃ k, MEv.start e k ∈ ev

omit hg [Inhabited V] [DecidableEq V] in
/-- The invariant of first runs: an effect whose dependencies were recorded ([[HasRun]],
  sec-reactivity-effect-records) and an effect whose run is in progress have a start among the
  events; an effect held by a dropped batch exists. -/
structure Started (st : MS V X R) : Prop where
  ran : ∀ e r, st.effs e = some r → r.ran = true → HasStart e st.ev
  stk : ∀ e ∈ st.stk.map Fr.e, HasStart e st.ev
  held : ∀ e ∈ st.held, (st.effs e).isSome = true

omit hg in
theorem Started.post {st st' : MS V X R} (h : Started st) (p : Post g st st')
    (hr : ∀ e r', st'.effs e = some r' → r'.ran = true → ∃ r, st.effs e = some r ∧ (r.ran = true ∨ e ∈ st.stk.map Fr.e))
    (hk : ∀ e ∈ st'.stk.map Fr.e, e ∈ st.stk.map Fr.e) : Started st' := by
  obtain ⟨l, el, _⟩ := p.ev
  have up : ∀ {e}, HasStart e st.ev → HasStart e st'.ev := by
    intro e ⟨k, hk⟩; exact ⟨k, by rw [el]; exact List.mem_append.mpr (.inl hk)⟩
  refine ⟨fun e r' hr' hran => ?_, fun e he => up (h.stk e (hk e he)), fun e he => ?_⟩
  · obtain ⟨r, h1, h2⟩ := hr e r' hr' hran
    rcases h2 with h2 | h2
    · exact up (h.ran e r h1 h2)
    · exact up (h.stk e h2)
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (h.held e (p.held e he))
    obtain ⟨r', hr', _⟩ := p.effs e r hr
    rw [hr']; rfl

omit hg [Inhabited V] [DecidableEq V] in
theorem recs_ran {st st' : MS V X R} (h : Recs st st') (P : Nat → Prop) :
    ∀ e r', st'.effs e = some r' → r'.ran = true → ∃ r, st.effs e = some r ∧ (r.ran = true ∨ P e) := by
  intro e r' hr' hran
  cases hr : st.effs e with
  | none => rw [(h e).1 hr] at hr'; cases hr'
  | some r =>
    obtain ⟨r1, h1, _, _, _, h2⟩ := (h e).2 r hr
    rw [hr'] at h1; cases h1
    exact ⟨r, rfl, .inl (by rw [← h2]; exact hran)⟩

omit hg in
theorem Started.keep {st st' : MS V X R} (h : Started st) (k : Keep g st st') (hr : Recs st st') : Started st' :=
  h.post g k.post (recs_ran hr _) (fun e he => by rw [← k.stk]; exact he)

omit hg [Inhabited V] [DecidableEq V] in
theorem oset_ran {st st' : MS V X R} {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (h : st'.effs = oset st.effs a r') (P : Nat → Prop) (hp : r'.ran = r.ran ∨ P a) :
    ∀ e q', st'.effs e = some q' → q'.ran = true → ∃ q, st.effs e = some q ∧ (q.ran = true ∨ P e) := by
  intro e q' hq hran
  rw [h] at hq
  by_cases hea : e = a
  · subst hea
    simp only [oset, ↓reduceIte, Option.some.injEq] at hq
    subst hq
    exact ⟨r, ha, hp.imp (fun h => by rw [← h]; exact hran) id⟩
  · exact ⟨q', by simpa [oset, hea] using hq, .inl hran⟩

theorem commitRun_started (td : Option (List (Nat × V))) {st : MS V X R} (hs : Good g st) (h : Started st) :
    Started (commitRun g td st) := by
  obtain ⟨p, _, _, hstk⟩ := commitRun_ok g hg hs (gi_all g hs (E := List.range st.next)
    (fun e he => List.mem_range.mpr he)) td
  refine h.post g p ?_ (fun e he => by rw [hstk] at he; exact List.mem_of_mem_tail he)
  unfold commitRun
  split
  · exact recs_ran (recs_effs rfl) _
  · rename_i f fs hf
    dsimp only
    split
    · exact recs_ran (recs_effs rfl) _
    · rename_i r hr
      split
      · split
        · exact recs_ran (recs_effs (wrList_effs g _ _)) _
        · exact recs_ran (recs_effs rfl) _
      · split
        · exact oset_ran hr (schedule_effs _ _) _ (.inr (by rw [hf]; simp))
        · exact oset_ran hr rfl _ (.inr (by rw [hf]; simp))

theorem abruptRun_started {st : MS V X R} (hs : Good g st) (h : Started st) : Started (abruptRun st) := by
  have p := (abruptRun_ok g hg hs).1
  refine h.post g p ?_ ?_
  · unfold abruptRun
    split
    · exact recs_ran (recs_effs rfl) _
    · rename_i f fs hf
      dsimp only
      split
      · exact recs_ran (recs_effs rfl) _
      · rename_i r hr
        split
        · exact recs_ran (recs_effs rfl) _
        · exact oset_ran hr rfl _ (.inr (by rw [hf]; simp))
  · unfold abruptRun
    split
    · exact fun _ h => h
    · rename_i f fs hf
      have : ∀ e ∈ fs.map Fr.e, e ∈ st.stk.map Fr.e := fun e he => by rw [hf]; exact List.mem_cons_of_mem _ he
      dsimp only
      split
      · exact this
      · split <;> exact this

theorem startRun_started {st : MS V X R} (hs : Good g st) (h : Started st) {e : Nat} (hl : st.live e = true) :
    Started (startRun g e st) := by
  have k1 := abortE_keep g hs .rerun e
  have h1 := h.keep g k1 (abortE_recs g .rerun e st)
  obtain ⟨p3, _, _, hstk, _⟩ := startRun_ok g hg hs hl (E := List.range st.next)
    (gi_all g hs (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
  obtain ⟨r0, hr0, _⟩ := live_some hl
  obtain ⟨r1, hr1, _⟩ := abortE_rec g .rerun e st hr0
  have hev : ∃ l, (startRun g e st).ev = st.ev ++ l ∧ HasStart e l := by
    obtain ⟨l, el, _⟩ := k1.ev
    refine ⟨l ++ [MEv.start e r1.runs], ?_, r1.runs, by simp⟩
    unfold startRun
    simp only [hr1, el, List.append_assoc]
  obtain ⟨l, el, k, hk⟩ := hev
  have hse : HasStart e (startRun g e st).ev := ⟨k, by rw [el]; exact List.mem_append.mpr (.inr hk)⟩
  have up : ∀ {x}, HasStart x st.ev → HasStart x (startRun g e st).ev := by
    intro x ⟨k, hk⟩; exact ⟨k, by rw [el]; exact List.mem_append.mpr (.inl hk)⟩
  refine ⟨fun x r' hr' hran => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, h2⟩ := recs_ran (startRun_recs g e st) (fun _ => False) x r' hr' hran
    exact up (h.ran x r hr (by simpa using h2))
  · rw [hstk] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]; exact hse
    · exact up (h.stk x hx)
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (h.held x (p3.held x hx))
    obtain ⟨r', hr', _⟩ := p3.effs x r hr
    rw [hr']; rfl

/-- Every task keeps the invariant of first runs (sec-annex-d-lean-machine-ext). -/
theorem go_started (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → Started st → Started (go g n t st) := by
  induction n with
  | zero => intro t st _ h; exact ⟨h.ran, h.stk, h.held⟩
  | succ n ih =>
    intro t st hs h
    cases t with
    | runE e =>
      rw [go]
      split
      · exact h
      · rename_i r hr
        split
        · exact h
        · have k0 := clearKids_keep g hs e
          have h0 := h.keep g k0 (clearKids_recs e st)
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          have h1 := ih (.destroyKids r.kids) _ k0.good h0
          have k2 := teardownE_keep g p1.good e
          have h2 := h1.keep g k2 (teardownE_recs g e _)
          dsimp only
          split
          · exact h2
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            obtain ⟨p3, _, _⟩ := startRun_ok g hg k2.good hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g k2.good (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            exact ih _ _ p3.good (startRun_started g hg k2.good h2 hl)
    | exec p =>
      cases p with
      | done td => rw [go]; exact commitRun_started g hg td hs h
      | throw => rw [go]; exact abruptRun_started g hg hs h
      | read s k =>
        rw [go]
        have kr := readE_keep g hg hs (tracksTop g st) s
        exact ih _ _ kr.good (h.keep g kr (recs_effs (readE_effs g _ s st)))
      | readU s k =>
        rw [go]
        have kr := readE_keep g hg hs false s
        exact ih _ _ kr.good (h.keep g kr (recs_effs (readE_effs g _ s st)))
      | write i v next =>
        rw [go]
        have kr := wr_keep g hs (tracksTop g st) i v
        exact ih _ _ kr.good (h.keep g kr (recs_effs (wr_effs g _ st i v)))
      | assign d v next =>
        rw [go]
        have kr := asgE_keep g hg hs d v
        exact ih _ _ kr.good (h.keep g kr (recs_effs (asgE_effs g d v st)))
      | spawn t next =>
        rw [go]
        have p1 := (go_post g hg n (.spawn t) hs).1
        have h1 := ih (.spawn t) st hs h
        split
        · exact abruptRun_started g hg p1.good h1
        · exact ih _ _ p1.good h1
      | flush next =>
        rw [go]
        have p1 := (go_post g hg n .flush hs).1
        have h1 := ih .flush st hs h
        split
        · exact abruptRun_started g hg p1.good h1
        · exact ih _ _ p1.good h1
      | signal next =>
        rw [go]
        have kr := setRq_keep g hs
        exact ih _ _ kr.good (h.keep g kr (recs_effs (setRq_effs st)))
      | tracking k => rw [go]; exact ih _ _ hs h
    | spawn t =>
      rw [go]
      split
      · exact h
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        dsimp only
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        have h1 : Started (create t st) := by
          refine h.post g p1 (fun e r' hr' hran => ?_) (fun e he => he)
          by_cases hne : e = st.next
          · subst hne; simp only [create, oset, ↓reduceIte, Option.some.injEq] at hr'; subst hr'; cases hran
          · exact ⟨r', by simpa [create, oset, hne] using hr', .inl hran⟩
        split
        · have kb := ensureBatch_keep g p1.good
          have ks := schedule_keep g kb.good st.next
          have ka := attach_keep g hg ks.good (topEff st) st.next
          exact ((h1.keep g kb (recs_effs (ensureBatch_effs _))).keep g ks (recs_effs (schedule_effs _ _))).keep g ka
            (attach_recs _ _ _)
        · obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
          have h3 := startRun_started g hg p1.good h1 hl1
          have p4 := (go_post g hg n (.exec (g.prog t)) p3.good).1
          have h4 := ih (.exec (g.prog t)) _ p3.good h3
          split
          · exact ih _ _ p4.good h4
          · exact h4.keep g (attach_keep g hg p4.good (topEff st) st.next) (attach_recs _ _ _)
    | destroyE e =>
      rw [go]
      split
      · exact h
      · rename_i r hr
        split
        · exact h
        · have k0 := clearKids_keep g hs e
          have h0 := h.keep g k0 (clearKids_recs e st)
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          have h1 := ih (.destroyKids r.kids) _ k0.good h0
          have k2 := teardownE_keep g p1.good e
          have h2 := h1.keep g k2 (teardownE_recs g e _)
          have k3 := unlink_keep g hg k2.good e
          have h3 := h2.keep g k3 (unlink_recs e _)
          have k4 := kill_keep g hg k3.good e
          refine h3.post g k4.post ?_ (fun x hx => by rw [← k4.stk]; exact hx)
          show ∀ x r', (kill e (unlink e (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))))).effs x = some r' → _
          unfold kill
          split
          · rename_i q hq; exact oset_ran (r' := { q with dead := true }) hq rfl _ (.inl rfl)
          · exact recs_ran (recs_effs rfl) _
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact h
      | cons a cs =>
        rw [go]
        have k1 := abortE_keep g hs .destroy a
        have h1 := h.keep g k1 (abortE_recs g .destroy a st)
        split
        · rename_i rc hc
          split
          · have k2 := detach_keep g k1.good a
            refine ih _ _ k2.good (h1.post g k2.post ?_ (fun x hx => by rw [← k2.stk]; exact hx))
            unfold detach
            split
            · rename_i q hq; exact oset_ran (r' := { q with parent := none }) hq rfl _ (.inl rfl)
            · exact recs_ran (recs_effs rfl) _
          · have p2 := (go_post g hg n (.destroyE a) k1.good).1
            exact ih _ _ p2.good (ih (.destroyE a) _ k1.good h1)
        · exact ih _ _ k1.good h1
    | flush =>
      rw [go]
      split
      · exact h
      split
      · exact h
      split
      · exact ⟨h.ran, h.stk, h.held⟩
      split
      · exact ⟨h.ran, h.stk, h.held⟩
      · have hq : Good g ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
          ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
        have p1 := (go_post g hg n .round hq).1
        exact ih _ _ p1.good (ih .round _ hq ⟨h.ran, h.stk, h.held⟩)
    | round =>
      rw [go]
      split
      · exact h
      split
      · exact h
      · exact ⟨h.ran, h.stk, h.held⟩
      · rename_i e es fs _
        have hq : Good g ({ st with frames := es :: fs } : MS V X R) := ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
        have h0 : Started ({ st with frames := es :: fs } : MS V X R) := ⟨h.ran, h.stk, h.held⟩
        dsimp only
        split
        · have kd := (isDirtyE_ok g hg hq e).1
          have hd := h0.keep g kd (recs_effs (isDirtyE_effs g e _))
          split
          · have p2 := (go_post g hg n (.runE e) kd.good).1
            exact ih _ _ p2.good (ih _ _ kd.good hd)
          · exact ih _ _ kd.good hd
        · exact ih _ _ hq h0

omit hg in
theorem wrList_held (ws : List (Nat × V)) : ∀ (st : MS V X R), (wrList g ws st).held = st.held := by
  induction ws with
  | nil => intro st; rfl
  | cons p ws ih =>
    intro st
    show (wrList g ws (wr g false st p.1 p.2)).held = st.held
    rw [ih]
    rcases wr_cases g false st p.1 p.2 with h | ⟨_, h⟩ | ⟨l', stk', b, h, _⟩ <;> rw [h] <;> rfl

omit hg in
theorem settle_started {st : MS V X R} (h : Started st) : Started (settle st) := by
  unfold settle
  split
  · refine ⟨h.ran, fun e he => by simp [drop] at he, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact h.held e he
    · have := (List.mem_filter.mp he).2
      simp only [Bool.and_eq_true] at this
      obtain ⟨r, hr, _⟩ := live_some this.1
      show (st.effs e).isSome = true
      rw [hr]; rfl
  · exact ⟨h.ran, h.stk, h.held⟩

/-- The invariant of first runs holds in every reachable state. -/
theorem mreach_started {st : MS V X R} (h : MReach g st) : Started st := by
  induction h with
  | init vals => exact ⟨fun e r hr => by simp [MS.init] at hr, fun e he => by simp [MS.init] at he, fun e he => by simp [MS.init] at he⟩
  | step op hr ih =>
    rename_i st
    have hs := (mreach_inv g hg hr).1
    cases op with
    | set i v => exact ih.keep g (wr_keep g hs false i v) (recs_effs (wr_effs g false st i v))
    | assign d v => exact ih.keep g (asgE_keep g hg hs d v) (recs_effs (asgE_effs g d v st))
    | get s => exact ih.keep g (readE_keep g hg hs false s) (recs_effs (readE_effs g false s st))
    | flush fuel => exact settle_started (go_started g hg fuel _ st hs ih)
    | mount t fuel => exact settle_started (go_started g hg fuel _ st hs ih)
    | destroy e fuel => exact settle_started (go_started g hg fuel _ st hs ih)
    | disconnect k =>
      show Started (if affected st (.der k) = [] then drainD g { st with d := disconnectD g.x k st.d } else st)
      split
      · have he : (drainD g { st with d := disconnectD g.x k st.d }).effs = st.effs := drainD_effs g _
        have h2 : (drainD g { st with d := disconnectD g.x k st.d }).stk = st.stk ∧
          (drainD g { st with d := disconnectD g.x k st.d }).ev = st.ev := wrList_stk g _ _
        have hh := (mreach_inv g hg (MReach.step (TopOp.disconnect k) hr))
        have h3 : (drainD g { st with d := disconnectD g.x k st.d }).held = st.held := by
          unfold drainD
          exact wrList_held g _ _
        exact ⟨fun e r hr hran => by rw [h2.2]; exact ih.ran e r (by rw [← he]; exact hr) hran,
          fun e hx => by rw [h2.2]; exact ih.stk e (by rw [← h2.1]; exact hx),
          fun e hx => by rw [he]; exact ih.held e (by rw [← h3]; exact hx)⟩
      · exact ih

/-! ### Effect roots -/

omit hg in
theorem live_of {st : MS V X R} {e : Nat} {r : ER V X} (h : st.effs e = some r) (hd : r.dead = false) :
    st.live e = true := by unfold MS.live; rw [h]; simp [hd]

/-- **`$effect.root(fn)` outside any effect** (req effect.root; sec-createeffect, sec-effect-root).
  In every reachable state (no run is in progress: the call is made by an event handler or by the
  top level of a module), the call that creates a root effect whose function `fn` is that of
  template `t`:

  * creates the root, without parent, and calls `fn` at once: the first events are the creation and
    the start of the only run; if no exception propagates, the end of that run is among the events
    of the call, and no effect is active when the call returns;
  * if `fn` does not call `flushSync()` (`NoFlush`: neither itself nor through the functions of pre
    and root effects that it creates), every effect created meanwhile is a descendant of the root
    and is not destroyed, and every user effect among them is scheduled, and no run of it has
    started. -/
theorem root_creates {S : Nat → Prop} (hS : ∀ t, S t → NoFlush g S (g.prog t)) {st : MS V X R} (h : MReach g st)
    (hsv : g.server = false) {t : Nat} (hk : g.kind t = .root) (n : Nat) :
    (∃ l, (go g (n + 1) (.spawn t) st).ev =
        st.ev ++ MEv.create st.next t none :: MEv.start st.next 0 :: l ∧
      ((go g (n + 1) (.spawn t) st).exc = false → ∃ a b, MEv.stop st.next a b ∈ l)) ∧
    topEff ((TopOp.mount t (n + 1)).run g st) = none ∧
    ((go g (n + 1) (.spawn t) st).exc = false → S t →
      ∀ e r, ((TopOp.mount t (n + 1)).run g st).effs e = some r → st.next ≤ e →
        Under ((TopOp.mount t (n + 1)).run g st) st.next e ∧
        ((TopOp.mount t (n + 1)).run g st).live e = true ∧
        (g.kind r.t = .user → e ∈ ((TopOp.mount t (n + 1)).run g st).sched ∧
          ¬ HasStart e ((TopOp.mount t (n + 1)).run g st).ev)) := by
  have hR := MReach.step (TopOp.mount t (n + 1)) h
  obtain ⟨hs, hstk, _⟩ := mreach_inv g hg h
  have hku : g.kind t ≠ .user := by rw [hk]; simp
  have htop : topEff st = none := by unfold topEff; rw [hstk]; rfl
  obtain ⟨l, el, hl⟩ := spawn_runs_now g hg n t hs hsv hku
  rw [htop] at el
  refine ⟨⟨l, el, fun hx => (hl hx).1⟩, by unfold topEff; rw [(mreach_inv g hg hR).2.1]; rfl, fun hx hSt => ?_⟩
  -- the state in which `fn` starts
  have hold : ∀ e, st.next ≤ e → st.effs e = none := by
    intro e he
    cases h' : st.effs e with
    | none => rfl
    | some _ => have := hs.2.1 e (by simp [h']); omega
  obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
    (fun e he => List.mem_range.mpr he)) t
  obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
  obtain ⟨ev3, stk3, sched3⟩ := startRun_new g t st
  have hrec := startRun_recs g st.next (create t st)
  obtain ⟨rc, hrc, hct, _, hcd, _⟩ := (hrec st.next).2 ⟨t, topEff st, [], [], false, false, false, none, 0, false⟩
    (by simp [create, oset])
  have hgo : go g (n + 1) (.spawn t) st =
      if (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).exc = true
      then go g n (.destroyE st.next) (go g n (.exec (g.prog t)) (startRun g st.next (create t st)))
      else go g n (.exec (g.prog t)) (startRun g st.next (create t st)) := by
    rw [go]
    simp only [hsv, Bool.false_eq_true, ↓reduceIte, hk, htop]
    rfl
  have hrun : (TopOp.mount t (n + 1)).run g st = { go g (n + 1) (.spawn t) st with count := 0 } := by
    show settle _ = _
    unfold settle; simp [hx]
  have hexc : (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).exc = false := by
    have p4 := (go_post g hg n (.exec (g.prog t)) p3.good).1
    cases hc : (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).exc
    · rfl
    · rw [hgo, ite_eq_left hc, (go_post g hg n (.destroyE st.next) p4.good).1.exc hc] at hx; cases hx
  have gr := (exec_grow g hg hS hsv st.next n).1 (g.prog t) _ st.next p3.good (hS t hSt)
    (by unfold topEff; rw [stk3]; rfl) (Nat.le_refl _) (by rw [hrc]; rfl) hexc
  rw [hgo, ite_eq_right (by simp [hexc])] at hrun
  -- the effects numbered from `st.next`: the root, and those that `fn` created
  have h3 : ∀ e, st.next < e → (startRun g st.next (create t st)).effs e = none := by
    intro e he
    exact (hrec e).1 (by simp [create, oset, Nat.ne_of_gt he, hold e (by omega)])
  rw [hrun]
  obtain ⟨rt, hrt, htt, _, htd⟩ := gr.old st.next rc hrc
  have under : ∀ (k e : Nat), e ≤ k → st.next ≤ e → ∀ r, (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).effs e = some r →
      Under ({ go g n (.exec (g.prog t)) (startRun g st.next (create t st)) with count := 0 } : MS V X R) st.next e := by
    intro k
    induction k with
    | zero =>
      intro e hek he r _
      have : e = st.next := by omega
      rw [this]; exact .refl
    | succ k ihk =>
      intro e hek he r hr
      by_cases heq : e = st.next
      · rw [heq]; exact .refl
      · obtain ⟨⟨q, hq, hcq, hqe, hqs⟩, _⟩ := gr.new e r (h3 e (by omega)) hr
        obtain ⟨rq, hrq⟩ := Option.isSome_iff_exists.mp hqs
        exact .step (r := r) hr hq (ihk q (by omega) hcq rq hrq)
  intro e r hr he
  have hr' : (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).effs e = some r := hr
  refine ⟨under e e (Nat.le_refl _) he r hr', ?_, fun hu => ?_⟩
  · by_cases heq : e = st.next
    · subst heq
      rw [hrt] at hr'; cases hr'
      exact live_of hr (by rw [htd, hcd])
    · exact live_of hr (gr.new e r (h3 e (by omega)) hr').2.1
  · have hne : e ≠ st.next := fun h' => by
      subst h'; rw [hrt] at hr'; cases hr'
      rw [htt, hct, hk] at hu; cases hu
    refine ⟨(gr.new e r (h3 e (by omega)) hr').2.2 hu, ?_⟩
    rintro ⟨k, hkm⟩
    obtain ⟨l4, el4, sl4⟩ := gr.ev
    have hkm' : MEv.start e k ∈ (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).ev := hkm
    rw [el4, ev3] at hkm'
    rcases List.mem_append.mp hkm' with h1 | h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · have h0 := (mreach_rs g hg h).2.1 e (hold e he)
        unfold starts at h0
        rw [List.countP_eq_zero] at h0
        simpa using h0 _ h1
      · simp at h1; exact hne h1.1
    · obtain ⟨r2, hr2, hk2⟩ := sl4 e k h1
      rw [hr'] at hr2; cases hr2
      exact hk2 hu

/-- **The user effects of an effect root run at the next flush** (req effect.root, sec-flushbatch):
  in every reachable state, a flush that ends without an exception starts a run of every effect of
  which no run had started before and that is not destroyed when the flush ends (the flush may destroy it first because an ancestor re-runs). With
  `root_creates`, this gives the runs of the user effects created by the function of a root. -/
theorem flush_starts {st : MS V X R} (h : MReach g st) (fuel : Nat) (hx : (go g fuel .flush st).exc = false)
    {e : Nat} (hn : ¬ HasStart e st.ev) (hnh : e ∉ st.held)
    (hl : ((TopOp.flush fuel).run g st).live e = true) :
    ∃ l, ((TopOp.flush fuel).run g st).ev = st.ev ++ l ∧ HasStart e l := by
  have hs := (mreach_inv g hg h).1
  have p := (go_post g hg fuel .flush hs).1
  have hrun : (TopOp.flush fuel).run g st = { go g fuel .flush st with count := 0 } := by
    show settle _ = _
    unfold settle; simp [hx]
  obtain ⟨r, hr, _, hran, _⟩ := flush_settles g hg h fuel e hl (by
    rw [hrun]; exact fun hh => hnh (p.held e hh))
  obtain ⟨k, hk⟩ := (mreach_started g hg (MReach.step (TopOp.flush fuel) h)).ran e r hr hran
  obtain ⟨l, el, _⟩ := p.ev
  have hev : ((TopOp.flush fuel).run g st).ev = st.ev ++ l := by rw [hrun]; exact el
  rw [hev] at hk
  refine ⟨l, hev, k, ?_⟩
  rcases List.mem_append.mp hk with h1 | h1
  · exact absurd ⟨k, h1⟩ hn
  · exact h1

/-- **The two parts of effect.root together** (req effect.root). `$effect.root(fn)` is called outside
  any effect in a reachable state (`root_creates`, with its hypothesis that `fn` calls no
  `flushSync()`), and the next operation is a flush that ends without an exception. Every user effect
  that was created during the call has no run before that flush, and the flush starts its first run,
  unless it destroys the effect. -/
theorem root_user_effects_run {S : Nat → Prop} (hS : ∀ t, S t → NoFlush g S (g.prog t)) {st : MS V X R}
    (h : MReach g st) (hsv : g.server = false) {t : Nat} (hk : g.kind t = .root) (n fuel : Nat)
    (hx : (go g (n + 1) (.spawn t) st).exc = false) (hSt : S t)
    (hf : (go g fuel .flush ((TopOp.mount t (n + 1)).run g st)).exc = false) {e : Nat} {r : ER V X}
    (hr : ((TopOp.mount t (n + 1)).run g st).effs e = some r) (he : st.next ≤ e) (hu : g.kind r.t = .user) :
    ¬ HasStart e ((TopOp.mount t (n + 1)).run g st).ev ∧
    (((TopOp.flush fuel).run g ((TopOp.mount t (n + 1)).run g st)).live e = true →
      ∃ l, ((TopOp.flush fuel).run g ((TopOp.mount t (n + 1)).run g st)).ev =
        ((TopOp.mount t (n + 1)).run g st).ev ++ l ∧ HasStart e l) := by
  have hno := (((root_creates g hg hS h hsv hk n).2.2 hx hSt e r hr he).2.2 hu).2
  refine ⟨hno, fun hl => flush_starts g hg (MReach.step (TopOp.mount t (n + 1)) h) fuel hf hno (fun hh => ?_) hl⟩
  -- an effect that an earlier flush dropped existed before the call
  have hs := (mreach_inv g hg h).1
  have hrun : (TopOp.mount t (n + 1)).run g st = { go g (n + 1) (.spawn t) st with count := 0 } := by
    show settle _ = _
    unfold settle; simp [hx]
  rw [hrun] at hh
  have h1 := (mreach_started g hg h).held e ((go_post g hg (n + 1) (.spawn t) hs).1.held e hh)
  have := hs.2.1 e h1
  omega

end SvelteReactivity.Pkg05DerivedEffects06
