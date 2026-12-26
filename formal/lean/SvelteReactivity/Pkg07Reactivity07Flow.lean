/-
  Annex D.1, package 07-reactivity-07: what happens in a batch to an effect that waits in it (`due_visit`, `due_user`), and
  what is in the log of a traversal and of the user effects (`trace_log`, `uturns_log`).

  Clause references: sec-processbatch, sec-traverseeffecttree, sec-runusereffects.
-/
import SvelteReactivity.Pkg07Reactivity07Dom

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type}

/-- From `s` to `t`, the function of effect `v` is not called. -/
def NR (v : Nat) (s t : St V X) : Prop := ∃ l, t.log = s.log ++ l ∧ Ev.run v ∉ l

/-- From `s` to `t`, the function of effect `v` is called. -/
def RunIn (v : Nat) (s t : St V X) : Prop := ∃ l, t.log = s.log ++ l ∧ Ev.run v ∈ l

theorem NR.refl (v : Nat) (s : St V X) : NR v s s := ⟨[], (List.append_nil _).symm, fun h => nomatch h⟩
theorem NR.trans {v : Nat} {a b c : St V X} (h1 : NR v a b) (h2 : NR v b c) : NR v a c := by
  obtain ⟨l, x, y⟩ := h1
  obtain ⟨l', x', y'⟩ := h2
  exact ⟨l ++ l', by rw [x', x, List.append_assoc], fun h => (List.mem_append.mp h).elim y y'⟩
theorem NR.of {v : Nat} {a b c : St V X} (h1 : NR v a b) (h2 : c.log = b.log) : NR v a c := by
  obtain ⟨l, x, y⟩ := h1; exact ⟨l, h2.trans x, y⟩
theorem NR.not {v : Nat} {s t : St V X} (h : NR v s t) : ¬ RunIn v s t := by
  rintro ⟨l, x, y⟩
  obtain ⟨l', x', y'⟩ := h
  exact y' (List.append_cancel_left (x'.symm.trans x) ▸ y)

variable [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

theorem Fr.nr {E : Nat → Prop} {s t : St V X} (h : Fr g E s t) {v : Nat} (h1 : ¬ E v) (h2 : v < s.next ∨ (t.effs v).kind = .user) : NR v s t := by
  obtain ⟨l, x, y, _⟩ := h.log
  refine ⟨l, x, fun hv => ?_⟩
  rcases y v hv with h | ⟨a, _, b⟩
  · exact h1 h
  · rcases h2 with h2 | h2
    · omega
    · exact b h2

/-! ### The log of a visit -/

theorem prep_log (e : Nat) (s : St V X) : ∃ l, (prep g e s).log = s.log ++ l ∧ ∀ v, Ev.run v ∉ l := by
  unfold prep
  dsimp only
  split
  · exact ⟨_, rfl, fun v => tdLog_say _ _ v⟩
  · refine ⟨_, List.append_assoc _ _ _, fun v h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · obtain ⟨c, _, h⟩ := List.mem_flatMap.mp h
      exact tdLog_say _ _ v h
    · exact tdLog_say _ _ v h

/-- The run of an existing effect: the teardowns, then the call of its function, then what the function does. -/
theorem rerun_log (hg : g.Acyclic) {e : Nat} {s : St V X} (w : WF s) (he : Live s e) :
    ∃ l0 l1, (rerun g e s).log = s.log ++ (l0 ++ Ev.run e :: l1) ∧ (∀ v, Ev.run v ∉ l0) ∧
      ∀ v, Ev.run v ∈ l1 → v = e ∨ (s.next ≤ v ∧ v < (rerun g e s).next ∧ ((rerun g e s).effs v).kind ≠ .user) := by
  obtain ⟨l0, h0, h0'⟩ := prep_log (g := g) e s
  have h1 := prep_go (g := g) e w he
  have h2 := (soft_begin (g := g) (E := (· = e)) (prep g e s) e rfl).go h1.2
  have hl := h2.live (h1.live he)
  have h3 := exec_go hg (s.effs e).fn e (Run.new (prep g e s)) _ h2.2 hl
  have h4 := (soft_finish (g := g) (E := (· = e)) _ e (exec g (s.effs e).fn e (Run.new (prep g e s)) (begin e (prep g e s))).2 rfl
    (h3.live hl).1).go h3.2
  obtain ⟨l1, x, y, _⟩ := (h3.seq h2.2 h4 hl).1.log
  rw [rerun_eq]
  refine ⟨l0, l1, ?_, h0', fun v hv => ?_⟩
  · rw [x]
    show ((prep g e s).log ++ [Ev.run e]) ++ l1 = _
    rw [h0]; simp
  · refine (y v hv).imp id (fun h => ⟨?_, h.2⟩)
    have : s.next ≤ (begin e (prep g e s)).next := Nat.le_trans h1.1.next h2.1.next
    exact Nat.le_trans this h.1

/-- What the visit of `e` in the state `s` of a traversal adds to the log. -/
def vlog (g : XGraph V X Unit) (e : Nat) (s : St V X) : List (Ev V) := (tstep g ([e], s)).2.log.drop s.log.length

theorem tstep_snd (e : Nat) (w w' : List Nat) (s : St V X) : (tstep g (e :: w, s)).2 = (tstep g (e :: w', s)).2 := by
  unfold tstep
  dsimp only
  split
  · rfl
  · split
    · split <;> rfl
    · rfl
    · rfl

theorem vlog_eq (hg : g.Acyclic) {e : Nat} {w : List Nat} {s : St V X} (wf : WF s) (he : e < s.next) :
    (tstep g (e :: w, s)).2.log = s.log ++ vlog g e s := by
  obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := w) wf he
  obtain ⟨l, x, _⟩ := h.go.1.log
  unfold vlog
  rw [tstep_snd e [] w, heq, x, List.drop_left]

/-- **The visit of an effect calls its function if and only if IsDirty says so** (and the effect is not destroyed, and is
  a block, render or pre effect); besides, only functions of effects that are created then are called, after it. -/
theorem vlog_run (hg : g.Acyclic) {e : Nat} {s : St V X} (wf : WF s) (he : e < s.next) :
    (¬ Runs g e s → vlog g e s = []) ∧
    (Runs g e s → ∃ l0 l1, vlog g e s = l0 ++ Ev.run e :: l1 ∧ (∀ v, Ev.run v ∉ l0) ∧
      ∀ v, Ev.run v ∈ l1 → v = e ∨ (s.next ≤ v ∧ v < (aft g e s).next ∧ ((aft g e s).effs v).kind ≠ .user)) := by
  obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := []) wf he
  constructor
  · intro hr
    unfold vlog; rw [heq, (h.norun hr).2.1, List.drop_length]
  · intro hr
    have w1 := (isDirty_soft hg e s).go wf
    obtain ⟨l0, l1, a, b, c⟩ := rerun_log hg w1.2 (w1.live ⟨he, hr.1⟩)
    refine ⟨l0, l1, ?_, b, fun v hv => (c v hv).imp id (fun h => ⟨by rw [← (isDirty_same (g := g) e s).1]; exact h.1, h.2⟩)⟩
    unfold vlog
    rw [heq]
    show t.log.drop _ = _
    rw [h.run hr, a, (isDirty_same (g := g) e s).2.1, List.drop_left]

/-- **The log of a traversal is that of its visits, in their order.** -/
theorem trace_log (hg : g.Acyclic) : ∀ (n : Nat) (w : List Nat) (s : St V X), TI w s →
    (trav g n (w, s)).2.log = s.log ++ (trace g n (w, s)).flatMap (fun p => vlog g p.1 p.2)
  | 0, _, _, _ => (List.append_nil _).symm
  | n + 1, [], _, _ => (List.append_nil _).symm
  | n + 1, e :: w, s, i => by
    have he := i.lt e List.mem_cons_self
    obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := w) i.wf he
    have hl := vlog_eq hg (w := w) i.wf he
    rw [heq] at hl
    rw [trav_cons, trace_cons, heq, trace_log hg n _ _ (h.ti i), hl, List.flatMap_cons, List.append_assoc]

/-! ### Waiting effects -/

/-- A source on which `v` depended in its last run has got another value since. -/
def Stl (g : XGraph V X Unit) (v : Nat) (s : St V X) : Prop := Inv g s.ds ∧
  ∃ p ∈ (s.effs v).deps, ∃ i, p.sig = .src i ∧ p.ver < s.ds.sver i

theorem Stl.fr {E : Nat → Prop} {v : Nat} {s t : St V X} (h : Stl g v s) (fr : Fr g E s t) (hv : v < s.next) (he : ¬ E v) : Stl g v t := by
  obtain ⟨hi, p, hp, i, hs, hl⟩ := h
  obtain ⟨a, _, b, _⟩ := fr.ds hi
  exact ⟨a, p, by rw [fr.deps v hv he]; exact hp, i, hs, Nat.lt_of_lt_of_le hl (b i)⟩

theorem Stl.of {v : Nat} {s t : St V X} (h : Stl g v s) (hd : (t.effs v).deps = (s.effs v).deps) (hs : t.ds = s.ds) : Stl g v t := by
  unfold Stl; rw [hd, hs]; exact h

/-- `v` is not `clean`, has kind `k`, and has what `Q` and `D` say: a source has changed, its status is `dirty`. -/
structure Wt (g : XGraph V X Unit) (Q D : Prop) (k : Kd) (v : Nat) (s : St V X) : Prop where
  lt : v < s.next
  kind : (s.effs v).kind = k
  nc : (s.effs v).status ≠ .clean
  stl : Q → Stl g v s
  drt : D → (s.effs v).status = .dirty

theorem Wt.fr {E : Nat → Prop} {Q D : Prop} {k : Kd} {v : Nat} {s t : St V X} (h : Wt g Q D k v s) (fr : Fr g E s t) (he : ¬ E v) : Wt g Q D k v t :=
  ⟨Nat.lt_of_lt_of_le h.lt fr.next, (fr.stat v h.lt).kind.trans h.kind, fr.ncl v h.lt he h.nc, fun q => (h.stl q).fr fr h.lt he,
    fun d => fr.drt v h.lt he (h.drt d)⟩

theorem Wt.of {Q D : Prop} {k : Kd} {v : Nat} {s t : St V X} (h : Wt g Q D k v s) (hn : t.next = s.next) (hk : (t.effs v).kind = (s.effs v).kind)
    (hs : (t.effs v).status = (s.effs v).status) (hd : (t.effs v).deps = (s.effs v).deps) (hds : t.ds = s.ds) : Wt g Q D k v t :=
  ⟨by rw [hn]; exact h.lt, hk.trans h.kind, by rw [hs]; exact h.nc, fun q => (h.stl q).of hd hds, fun d => hs.trans (h.drt d)⟩

/-- IsDirty is true for an effect that waits, if its status is `dirty` or a source has changed. -/
theorem Wt.dirty (hg : g.Acyclic) {Q D : Prop} {k : Kd} {v : Nat} {s : St V X} (h : Wt g Q D k v s) (hq : Q ∨ D) : (isDirty g v s).1 = true := by
  rcases hq with q | d
  · obtain ⟨hi, p, hp, i, hs, hl⟩ := h.stl q
    exact isDirty_stale hg hi h.nc hp hs (Nat.ne_of_gt hl)
  · unfold isDirty; rw [h.drt d]

theorem Wt.resolve {Q D : Prop} {k : Kd} {v : Nat} {s : St V X} (i : RJ g s) (h : Wt g Q D k v s) (hk : k ≠ .branch) : Wt g Q D k v (resolve s) := by
  have m := resolve_mk i
  refine h.of (by rw [m.next]) (m.same v).kind ?_ (m.deps v) (by rw [m.eq])
  exact (m.st v).resolve_right (fun x => hk (h.kind.symm.trans x.1))

/-! ### The place of a visit in a traversal -/

/-- A visit splits a traversal: the traversal up to it, the visit, and the rest. -/
theorem trace_split : ∀ (n : Nat) (w : List Nat) (s : St V X) {e : Nat} {sv : St V X}, (e, sv) ∈ trace g n (w, s) →
    ∃ a b w', trav g a (w, s) = (e :: w', sv) ∧ trace g n (w, s) = trace g a (w, s) ++ (e, sv) :: trace g b (tstep g (e :: w', sv)) ∧
      trav g n (w, s) = trav g b (tstep g (e :: w', sv))
  | 0, _, _, _, _, h => nomatch h
  | n + 1, [], _, _, _, h => nomatch h
  | n + 1, x :: w, s, e, sv, h => by
    rw [trace_cons] at h
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨0, n, w, rfl, rfl, rfl⟩
    · obtain ⟨a, b, w', h1, h2, h3⟩ := trace_split n (tstep g (x :: w, s)).1 (tstep g (x :: w, s)).2 h
      refine ⟨a + 1, b, w', h1, ?_, h3⟩
      rw [trace_cons, trace_cons]
      exact congrArg (_ :: ·) h2

/-- `trace_split`, with what holds then: `v` has not been visited before the visit of `v`. -/
theorem trace_at (hg : g.Acyclic) {n : Nat} {w : List Nat} {s : St V X} (i : TI w s) {e : Nat} {sv : St V X} (h : (e, sv) ∈ trace g n (w, s)) :
    ∃ a b w' ks t, TI (e :: w') sv ∧ Vis g e sv ks t ∧ TI (ks ++ w') t ∧
      trace g n (w, s) = trace g a (w, s) ++ (e, sv) :: trace g b (ks ++ w', t) ∧ trav g n (w, s) = trav g b (ks ++ w', t) ∧
      Go g (fun v => v ≠ e ∧ ∃ sv', (v, sv') ∈ trace g a (w, s) ∧ (sv'.effs v).kind ≠ .user ∧ (sv'.effs v).dead = false) s sv ∧
      Go g (fun v => v ≠ e ∧ Vd g b (ks ++ w', t) v) t (trav g n (w, s)).2 := by
  obtain ⟨a, b, w', h1, h2, h3⟩ := trace_split n w s h
  have ho := trace_order hg n w s i
  have i1 := (trav_ind hg (P := fun _ _ => True) (Q := fun _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) a w s i trivial).1
  have g1 := trav_go hg a w s i
  rw [h1] at i1 g1
  obtain ⟨ks, t, heq, hv⟩ := tstep_vis hg (w := w') i1.wf (i1.lt e List.mem_cons_self)
  rw [heq] at h2 h3
  rw [h2] at ho
  have hst := trace_stat hg i h
  refine ⟨a, b, w', ks, t, i1, hv, hv.ti i1, h2, h3, ⟨?_, g1.2⟩, ?_⟩
  · refine g1.1.weaken (fun v => fun ⟨sv', x, y⟩ => ⟨fun hh => ?_, sv', x, y⟩)
    subst hh
    have h4 := (List.pairwise_append.mp ho).2.2 _ x _ List.mem_cons_self
    -- `sv'` comes before `sv`: the position is the same
    obtain ⟨a', b', w'', q1, q2, q3⟩ := trace_split a w s x
    have i2 := (trav_ind hg (P := fun _ _ => True) (Q := fun _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) a' w s i trivial).1
    rw [q1] at i2
    obtain ⟨ks', t', heq', hv'⟩ := tstep_vis hg (w := w'') i2.wf (i2.lt v List.mem_cons_self)
    have g2 := trav_go hg b' _ _ (hv'.ti i2)
    rw [heq'] at q3
    rw [← q3, h1] at g2
    have hlt := i2.lt v List.mem_cons_self
    have e1 := (hv'.go.1.stat v hlt).path
    have e2 := (g2.1.stat v (Nat.lt_of_lt_of_le hlt hv'.go.1.next)).path
    dsimp only at h4 e2
    rw [e2, e1] at h4
    exact Prec.irrefl _ h4
  · have g2 := trav_go hg b _ _ (hv.ti i1)
    rw [h3]
    refine ⟨g2.1.weaken (fun v => fun hh => ⟨fun h5 => ?_, hh⟩), g2.2⟩
    subst h5
    obtain ⟨sv', x, _⟩ := hh
    have h4 := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 _ x
    have hs := trace_stat hg (hv.ti i1) x
    have hlt := i1.lt v List.mem_cons_self
    have e1 := (hv.go.1.stat v hlt).path
    have e2 := (hs.2.2.2 v (Nat.lt_of_lt_of_le hlt hv.go.1.next)).1.path
    dsimp only at h4 e2
    rw [e2, e1] at h4
    exact Prec.irrefl _ h4

/-- An effect that waits still waits when the traversal visits it. -/
theorem visit_wt (hg : g.Acyclic) {n : Nat} {w : List Nat} {s : St V X} (i : TI w s) {Q D : Prop} {k : Kd} {v : Nat} (h : Wt g Q D k v s)
    {sv : St V X} (hv : (v, sv) ∈ trace g n (w, s)) : Wt g Q D k v sv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g1, _⟩ := trace_at hg i hv
  exact h.fr g1.1 (fun h => h.1 rfl)

/-! ### One round -/

/-- `v` waits at the start of a round, or need not run. -/
def Wh (s : St V X) (v : Nat) : Prop := v ∈ s.sched ∨ Hid s v ∨ (s.effs v).dead = true

theorem round_effs (n : Nat) (s : St V X) : (round g n s).effs = (rtrav g n s).2.effs ∧ (round g n s).acts = (rtrav g n s).2.acts ∧
    (round g n s).next = (rtrav g n s).2.next ∧ (round g n s).ds = (rtrav g n s).2.ds ∧ (round g n s).log = (rtrav g n s).2.log ∧
    (round g n s).upds = (rtrav g n s).2.upds := by
  rw [round_eq]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem round_wt (hg : g.Acyclic) (n : Nat) {s : St V X} (i : RI g s) (hw : (rtrav g n s).1 = []) {Q D : Prop} {k : Kd} (hk : k ≠ .branch) {v : Nat}
    (h : Wt g Q D k v s) (hs : Wh s v) :
    (∃ sv, (v, sv) ∈ rtrace g n s ∧ Live sv v ∧ Wt g Q D k v sv) ∨ ((round g n s).effs v).dead = true ∨ Hid (round g n s) v := by
  rcases round_visit hg n i hw h.lt hs h.nc (P := fun s => Wt g Q D k v s) (fun _ fr he _ hp => hp.fr fr he) (h.resolve i.toRJ hk) with
    ⟨sv, a, b, _, _, c⟩ | c | c
  · exact Or.inl ⟨sv, a, b, c⟩
  · right; left; rw [(round_effs n s).1]; exact c
  · right; right; exact Hid.of (round_effs n s).1 (round_effs n s).2.1 c

theorem round_next (hg : g.Acyclic) (n : Nat) {s : St V X} (i : RJ g s) : s.next ≤ (round g n s).next := by
  rw [(round_effs n s).2.2.1]
  have := (rtrav_go hg n i).2.1.next
  rwa [(resolve_mk i).next] at this

theorem rounds_next (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RJ g s → s.next ≤ (rounds g n m s).next
  | 0, s, _ => by unfold rounds; exact Nat.le_refl _
  | m + 1, s, i => by
    unfold rounds; split
    · exact Nat.le_refl _
    · exact Nat.le_trans (round_next hg n i) (rounds_next hg n m _ (round_rj hg n i))

/-- What a round that continues needs. -/
theorem rounds_cont (hg : g.Acyclic) (n m : Nat) {s : St V X} (i : RI g s) (hs : (rounds g n (m + 1) s).stuck = false) (hn : ¬ s.sched.isEmpty = true) :
    rounds g n (m + 1) s = rounds g n m (round g n s) ∧ starts g n (m + 1) s = s :: starts g n m (round g n s) ∧
      (rtrav g n s).1 = [] ∧ RI g (round g n s) ∧ (rounds g n m (round g n s)).stuck = false := by
  have e1 : rounds g n (m + 1) s = rounds g n m (round g n s) := by rw [rounds, ite_eq_right hn]
  have e2 : starts g n (m + 1) s = s :: starts g n m (round g n s) := by rw [starts, ite_eq_right hn]
  rw [e1] at hs
  have hr : (round g n s).stuck = false := by
    cases h : (round g n s).stuck with
    | false => rfl
    | true => rw [rounds_stuck hg n m _ (round_rj hg n i.toRJ) h] at hs; exact absurd hs (by decide)
  rw [round_stuck] at hr
  have hw : (rtrav g n s).1 = [] := by
    have := (Bool.or_eq_false_iff.mp hr).2
    simpa using this
  exact ⟨e1, e2, hw, round_ri hg n i hw, hs⟩

/-- **A block, render or pre effect that waits is visited in a round of the batch while it is not `clean`**, or it is
  destroyed, or it is in a skipped branch at the end. -/
theorem rounds_visit (hg : g.Acyclic) (n : Nat) {Q D : Prop} {k : Kd} (hk : k ≠ .branch) {v : Nat} : ∀ (m : Nat) (s : St V X), RI g s →
    (rounds g n m s).stuck = false → Wt g Q D k v s → Wh s v →
    (∃ r ∈ starts g n m s, ∃ sv, (v, sv) ∈ rtrace g n r ∧ Live sv v ∧ Wt g Q D k v sv) ∨
      ((rounds g n m s).effs v).dead = true ∨ Hid (rounds g n m s) v := by
  intro m
  induction m with
  | zero =>
    intro s i hs h hw
    unfold rounds at hs ⊢
    have : s.sched = [] := by simpa using (Bool.or_eq_false_iff.mp hs).2
    rcases hw with hw | hw | hw
    · rw [this] at hw; exact nomatch hw
    · exact Or.inr (Or.inr (by refine Hid.of ?_ ?_ hw <;> rfl))
    · exact Or.inr (Or.inl hw)
  | succ m ih =>
    intro s i hs h hw
    by_cases hn : s.sched.isEmpty = true
    · rw [rounds, ite_eq_left hn]
      rcases hw with hw | hw | hw
      · rw [List.isEmpty_iff.mp hn] at hw; exact nomatch hw
      · exact Or.inr (Or.inr hw)
      · exact Or.inr (Or.inl hw)
    · obtain ⟨e1, e2, e3, e4, e5⟩ := rounds_cont hg n m i hs hn
      rw [e1, e2]
      obtain ⟨ti, gg⟩ := rtrav_go hg n i.toRJ
      have hr := h.resolve i.toRJ hk
      by_cases hvd : Vd g n ([0], resolve s) v
      · obtain ⟨sv, a, _, b⟩ := hvd
        have := visit_wt hg ti hr a
        exact Or.inl ⟨s, List.mem_cons_self, sv, a, ⟨this.lt, b⟩, this⟩
      · by_cases hv : ∃ sv, (v, sv) ∈ rtrace g n s ∧ Live sv v ∧ Wt g Q D k v sv
        · obtain ⟨sv, hv⟩ := hv
          exact Or.inl ⟨s, List.mem_cons_self, sv, hv⟩
        · have hh := (round_wt hg n i e3 hk h hw).resolve_left hv
          have re := round_effs (g := g) n s
          have h2 : Wt g Q D k v (round g n s) :=
            (hr.fr gg.1 hvd).of re.2.2.1 (by rw [re.1]) (by rw [re.1]) (by rw [re.1]) re.2.2.2.1
          rcases ih _ e4 e5 h2 (Or.inr hh.symm) with ⟨r, h, h'⟩ | h
          · exact Or.inl ⟨r, List.mem_cons_of_mem _ h, h'⟩
          · exact Or.inr h

/-! ### User effects -/

/-- **A user effect that waits is collected by the last round of the batch**, or it is destroyed, or it is in a skipped
  branch at the end. -/
theorem rounds_user (hg : g.Acyclic) (n : Nat) {Q D : Prop} {v : Nat} : ∀ (m : Nat) (s : St V X), RI g s → (rounds g n m s).stuck = false →
    Wt g Q D .user v s → (Wh s v ∨ v ∈ s.coll.getD []) →
    Wt g Q D .user v (rounds g n m s) ∧ (v ∈ (rounds g n m s).coll.getD [] ∨ ((rounds g n m s).effs v).dead = true ∨ Hid (rounds g n m s) v) := by
  intro m
  induction m with
  | zero =>
    intro s i hs h hw
    unfold rounds at hs ⊢
    have h0 : s.sched = [] := by simpa using (Bool.or_eq_false_iff.mp hs).2
    refine ⟨h.of rfl rfl rfl rfl rfl, ?_⟩
    rcases hw with (hw | hw | hw) | hw
    · rw [h0] at hw; exact nomatch hw
    · exact Or.inr (Or.inr (by refine Hid.of ?_ ?_ hw <;> rfl))
    · exact Or.inr (Or.inl hw)
    · exact Or.inl hw
  | succ m ih =>
    intro s i hs h hw
    by_cases hn : s.sched.isEmpty = true
    · rw [rounds, ite_eq_left hn]
      refine ⟨h, ?_⟩
      rcases hw with (hw | hw | hw) | hw
      · rw [List.isEmpty_iff.mp hn] at hw; exact nomatch hw
      · exact Or.inr (Or.inr hw)
      · exact Or.inr (Or.inl hw)
      · exact Or.inl hw
    · obtain ⟨e1, e2, e3, e4, e5⟩ := rounds_cont hg n m i hs hn
      rw [e1]
      have hn' : s.sched ≠ [] := fun h => hn (List.isEmpty_iff.mpr h)
      have hw : Wh s v := hw.resolve_right (by rw [i.sc hn']; exact fun h => nomatch h)
      obtain ⟨ti, gg⟩ := rtrav_go hg n i.toRJ
      have hr := h.resolve i.toRJ (fun h => nomatch h)
      have re := round_effs (g := g) n s
      have hnv : ¬ Vd g n ([0], resolve s) v := by
        rintro ⟨sv, a, b, _⟩
        exact b (visit_wt hg ti hr a).kind
      have hT := hr.fr gg.1 hnv
      have h2 : Wt g Q D .user v (round g n s) := hT.of re.2.2.1 (by rw [re.1]) (by rw [re.1]) (by rw [re.1]) re.2.2.2.1
      refine ih _ e4 e5 h2 ?_
      rcases round_wt hg n i e3 (k := .user) (by decide) h hw with ⟨sv, a, b, c⟩ | hh | hh
      · -- collected by its visit
        obtain ⟨_, m', w', ks, t, i1, vis, i2, _, q2, _, g2⟩ := trace_at hg ti a
        have hc := vis.user b.2 c.kind
        have hcs : ∃ l, sv.coll = some l := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, g1, _⟩ := trace_at hg ti a
          obtain ⟨l, x⟩ := g1.1.coll
          obtain ⟨l0, y⟩ := i.coll
          have : (resolve s).coll = s.coll := by rw [resolve_eq i.toRJ]
          rw [this, y] at x
          exact ⟨_, x⟩
        obtain ⟨l0, hcs⟩ := hcs
        rw [hcs, Option.map_some] at hc
        have hin : ∃ l1, t.coll = some l1 ∧ v ∈ l1 := by
          refine ⟨_, hc, ?_⟩
          split
          · rename_i hh; exact List.contains_iff_mem.mp hh
          · exact List.mem_append_right _ (List.mem_singleton_self _)
        obtain ⟨l1, x1, x2⟩ := hin
        obtain ⟨l2, x3⟩ := g2.1.coll
        rw [x1] at x3
        have hfin : v ∈ (rtrav g n s).2.coll.getD [] := by
          show v ∈ (trav g n ([0], resolve s)).2.coll.getD []
          rw [x3]; exact List.mem_append_left _ x2
        rw [round_eq]
        split
        · exact Or.inr hfin
        · exact Or.inl (Or.inl (List.mem_append_right _ hfin))
      · exact Or.inl (Or.inr (Or.inr hh))
      · exact Or.inl (Or.inr (Or.inl hh))

/-! ### A batch -/

/-- `v` waits in the current batch: it is in [[Unprocessed]], or it is scheduled and not `clean`. -/
def Due (s : St V X) (v : Nat) : Prop := v < s.next ∧ (v ∈ keys s.unproc ∨ (v ∈ s.sched ∧ (s.effs v).status ≠ .clean))

theorem openB_wt {s : St V X} (i : PI g s) {v : Nat} (h : Due s v) :
    Wt g (Stl g v s) ((s.effs v).status = .dirty) (s.effs v).kind v (openB s) ∧ v ∈ (openB s).sched := by
  have hsm := openB_same s v
  constructor
  · refine ⟨h.1, hsm.1.kind, ?_, fun q => q.of hsm.2 rfl, fun d => ?_⟩
    · by_cases hk : v ∈ keys s.unproc
      · exact openB_un i.ust hk
      · have hs := (h.2.resolve_left hk).2
        rcases openB_status s v with x | ⟨p, a, b, _⟩
        · rw [x]; exact hs
        · exact absurd (List.mem_map.mpr ⟨p, a, b⟩) hk
    · unfold openB
      dsimp only
      split
      · exact d
      · rw [ite_eq_left d]; exact d
  · show v ∈ s.sched ++ s.unproc.map (·.1)
    rcases h.2 with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h.1

/-- An effect in a branch that the batch still skips after its traversals is destroyed when the batch commits. -/
theorem commit_dead (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) {v : Nat} (hv : v < (afterTrav g n s).next)
    (h : ((afterTrav g n s).effs v).dead = true ∨ skipped (afterTrav g n s) v = true) :
    ((commitB g (afterTrav g n s)).effs v).dead = true := by
  have rj := rounds_rj hg n n _ (openB_rj i).1
  have w : WF (closeB (afterTrav g n s)) := rj.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
  obtain ⟨g1, _, h3⟩ := acts_foldl (g := g) (afterTrav g n s).acts (closeB (afterTrav g n s)) w rj.acl
  have g1 : Go g _ (closeB (afterTrav g n s)) (commitB g (afterTrav g n s)) := g1
  rcases h with h | h
  · exact g1.1.dead v hv h
  · obtain ⟨a, ha, hs⟩ := (skipped_iff rj.wf hv).mp h
    obtain ⟨_, x, hx, hp, hk⟩ := isSkip_iff.mp hs
    have hal : a < (afterTrav g n s).next := Nat.lt_of_le_of_lt (ha.le rj.wf hv) hv
    have hd : ((commitB g (afterTrav g n s)).effs a).dead = true := h3 x hx a hal hp hk
    have hva : Anc (closeB (afterTrav g n s)) a v := by
      refine Anc.of (s := afterTrav g n s) ?_ ha; rfl
    have hva : Anc (commitB g (afterTrav g n s)) a v := (Anc.congr w (fun u hu => (g1.1.stat u hu).parent) hv).mpr hva
    cases hvd : ((commitB g (afterTrav g n s)).effs v).dead with
    | true => rfl
    | false =>
      have := hva.live g1.2 ⟨Nat.lt_of_lt_of_le hv g1.1.next, hvd⟩
      exact absurd (hd.symm.trans this.2) (by decide)

/-- **A block, render or pre effect that waits in a batch is visited by a traversal of the batch, which runs it if IsDirty
  says so**; otherwise it is destroyed when the batch commits. -/
theorem due_visit (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hs : (process g n s).stuck = false) {v : Nat} (h : Due s v)
    (hb : (s.effs v).kind ≠ .branch) (hu : (s.effs v).kind ≠ .user) :
    (∃ r ∈ starts g n n (openB s), ∃ sv, (v, sv) ∈ rtrace g n r ∧ (Runs g v sv ↔ (isDirty g v sv).1 = true) ∧ (sv.effs v).status ≠ .clean ∧
      (Stl g v s ∨ (s.effs v).status = .dirty → Runs g v sv)) ∨ ((commitB g (afterTrav g n s)).effs v).dead = true := by
  obtain ⟨h1, h2⟩ := openB_wt i h
  obtain ⟨_, _, _, _, _, _, sp⟩ := process_spec hg n i
  obtain ⟨s1, _, _, ri⟩ := sp hs
  rcases rounds_visit hg n hb n _ ri s1 h1 (Or.inl h2) with ⟨r, hr, sv, a, b, c⟩ | hh
  · refine Or.inl ⟨r, hr, sv, a, ⟨fun x => x.2.2.2, fun x => ⟨b.2, by rw [c.kind]; exact hb, by rw [c.kind]; exact hu, x⟩⟩, c.nc, fun hq => ?_⟩
    exact ⟨b.2, by rw [c.kind]; exact hb, by rw [c.kind]; exact hu, c.dirty hg hq⟩
  · right
    have rj := rounds_rj hg n n _ ri.toRJ
    have hlt : v < (afterTrav g n s).next := by
      by_cases hd : v < (afterTrav g n s).next
      · exact hd
      · exact absurd (Nat.lt_of_lt_of_le h1.lt (rounds_next hg n n _ ri.toRJ)) hd
    refine commit_dead hg n i hlt (hh.imp id (fun ⟨k, x, y⟩ => (skipped_iff rj.wf hlt).mpr ⟨k, y.1, x⟩))

/-! ### The user effects of a batch -/

theorem commitB_deps (s : St V X) (v : Nat) : ((commitB g s).effs v).deps = (s.effs v).deps := by
  have : ∀ (l : List (Act V)) (t : St V X), ((l.foldl (applyAct g) t).effs v).deps = (t.effs v).deps := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih =>
      intro t
      rw [List.foldl_cons, ih]
      unfold applyAct
      split
      · rfl
      · exact applySel_deps (g := g) _ _ { t with ov := a.ov } v
  exact this _ _

/-- Until the turn of effect `u`, the user effects that run do not change what is known of it. -/
theorem uturn_at (hg : g.Acyclic) (n : Nat) {l : List Nat} {s : St V X} (i : UI g s) (hl : ∀ e ∈ l, e < s.next) {e : Nat} {se : St V X}
    (h : (e, se) ∈ uturns g n l s) : UI g se ∧ e < se.next ∧ ∃ l1 l2, l = l1 ++ e :: l2 ∧ se = l1.foldl (userVisit g n) s ∧
      Go g (Eu (· ∈ l1) se) (nz s) (nz se) ∧
      l.foldl (userVisit g n) s = l2.foldl (userVisit g n) (userVisit g n se e) := by
  obtain ⟨a, b, l1, l2, c, d, f⟩ := (uturns_spec hg n l s i hl).2 e se h
  refine ⟨a, b, l1, l2, c, d, ?_, f⟩
  have := (users_go hg n l1 s i (fun x hx => hl x (by rw [c]; exact List.mem_append_left _ hx))).2.1
  rw [d]; exact this

theorem mem_uturns (n : Nat) {e : Nat} {l2 : List Nat} : ∀ (l1 : List Nat) (s : St V X),
    (e, l1.foldl (userVisit g n) s) ∈ uturns g n (l1 ++ e :: l2) s
  | [], _ => List.mem_cons_self
  | _ :: l1, _ => List.mem_cons_of_mem _ (mem_uturns n l1 _)

theorem first_split {u : Nat} : ∀ {l : List Nat}, u ∈ l → ∃ l1 l2, l = l1 ++ u :: l2 ∧ u ∉ l1
  | a :: l, h => by
    by_cases ha : a = u
    · subst ha; exact ⟨[], l, rfl, fun h => nomatch h⟩
    · obtain ⟨l1, l2, x, y⟩ := first_split ((List.mem_cons.mp h).resolve_left (fun h => ha h.symm))
      exact ⟨a :: l1, l2, by rw [x]; rfl, fun hh => (List.mem_cons.mp hh).elim (fun h => ha h.symm) y⟩

/-- The turn of a collected user effect that waits. -/
theorem turn_of (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) {Q D : Prop} {u : Nat} (h : Wt g Q D .user u (afterTrav g n s))
    (hc : u ∈ collected g n s) : ∃ l1 l2 su, collected g n s = l1 ++ u :: l2 ∧ u ∉ l1 ∧
      su = l1.foldl (userVisit g n) (commitB g (afterTrav g n s)) ∧ (u, su) ∈ uturns g n (collected g n s) (commitB g (afterTrav g n s)) ∧
      (su.effs u).status ≠ .clean ∧ ((su.effs u).dead = true ∨ skipped su u = true ∨
        ((URuns g u su ↔ (isDirty g u su).1 = true) ∧ (Q ∨ D → URuns g u su))) := by
  obtain ⟨l1, l2, h1, h2⟩ := first_split hc
  obtain ⟨rj, ui, lt, _⟩ := process_spec hg n i
  have w : WF (closeB (afterTrav g n s)) := rj.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
  obtain ⟨g1, st, _⟩ := acts_foldl (g := g) (afterTrav g n s).acts (closeB (afterTrav g n s)) w rj.acl
  have g1 : Go g _ (closeB (afterTrav g n s)) (commitB g (afterTrav g n s)) := g1
  have hC : Wt g Q D .user u (commitB g (afterTrav g n s)) := by
    refine ⟨Nat.lt_of_lt_of_le h.lt g1.1.next, (g1.1.stat u h.lt).kind.trans h.kind, ?_, fun q => ?_, fun d => (st u).trans (h.drt d)⟩
    · exact fun hh => h.nc ((st u).symm.trans hh)
    · obtain ⟨a, p, b, j, c, d⟩ := h.stl q
      obtain ⟨x, _, y, _⟩ := g1.1.ds a
      exact ⟨x, p, by rw [commitB_deps]; exact b, j, c, Nat.lt_of_lt_of_le d (y j)⟩
  refine ⟨l1, l2, _, h1, h2, rfl, by rw [h1]; exact mem_uturns n l1 _, ?_⟩
  suffices h5 : Wt g Q D .user u (l1.foldl (userVisit g n) (commitB g (afterTrav g n s))) by
    refine ⟨h5.nc, ?_⟩
    generalize l1.foldl (userVisit g n) (commitB g (afterTrav g n s)) = su at h5 ⊢
    cases hd : (su.effs u).dead with
    | true => exact Or.inl rfl
    | false =>
      cases hs : skipped su u with
      | true => exact Or.inr (Or.inl rfl)
      | false => exact Or.inr (Or.inr ⟨⟨fun h => h.2.2, fun h => ⟨hd, hs, h⟩⟩, fun hq => ⟨hd, hs, h5.dirty hg hq⟩⟩)
  have g2 := (users_go hg n l1 _ ui (fun x hx => lt x (by rw [h1]; exact List.mem_append_left _ hx))).2.1
  generalize l1.foldl (userVisit g n) (commitB g (afterTrav g n s)) = su at g2 ⊢
  have h3 : Wt g Q D .user u (nz (commitB g (afterTrav g n s))) := hC.of rfl rfl rfl rfl rfl
  have h4 : Wt g Q D .user u (nz su) := h3.fr g2.1 (fun hh => by
    rcases hh with hh | hh
    · exact h2 hh
    · have : (su.effs u).kind = .user := (g2.1.stat u hC.lt).kind.trans hC.kind
      exact absurd (this.symm.trans hh.2) (by decide))
  exact h4.of rfl rfl rfl rfl rfl

/-- **A user effect that waits in a batch has its turn after the traversals of the batch**, not `clean`: it runs then if IsDirty says
  so, and in any case if it is `dirty` or a source on which it depends has changed; otherwise it is destroyed, or in a branch
  that is no longer selected. -/
theorem due_user_any (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hs : (process g n s).stuck = false) {u : Nat} (h : Due s u)
    (hu : (s.effs u).kind = .user) :
    ((commitB g (afterTrav g n s)).effs u).dead = true ∨ ∃ l1 l2 su, collected g n s = l1 ++ u :: l2 ∧ u ∉ l1 ∧
      su = l1.foldl (userVisit g n) (commitB g (afterTrav g n s)) ∧ (u, su) ∈ uturns g n (collected g n s) (commitB g (afterTrav g n s)) ∧
      (su.effs u).status ≠ .clean ∧ ((su.effs u).dead = true ∨ skipped su u = true ∨
        ((URuns g u su ↔ (isDirty g u su).1 = true) ∧ (Stl g u s ∨ (s.effs u).status = .dirty → URuns g u su))) := by
  obtain ⟨h1, h2⟩ := openB_wt i h
  rw [hu] at h1
  obtain ⟨_, _, _, _, _, _, sp⟩ := process_spec hg n i
  obtain ⟨s1, _, _, ri⟩ := sp hs
  obtain ⟨hT, hh⟩ := rounds_user hg n n _ ri s1 h1 (Or.inl (Or.inl h2))
  rcases hh with hh | hh
  · exact Or.inr (turn_of hg n i hT hh)
  · left
    have rj := rounds_rj hg n n _ ri.toRJ
    exact commit_dead hg n i hT.lt (hh.imp id (fun ⟨k, x, y⟩ => (skipped_iff rj.wf hT.lt).mpr ⟨k, y.1, x⟩))

/-- `due_user_any` for an effect that is `dirty`, or of which a source has changed. -/
theorem due_user (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hs : (process g n s).stuck = false) {u : Nat} (h : Due s u)
    (hu : (s.effs u).kind = .user) (hq : Stl g u s ∨ (s.effs u).status = .dirty) :
    ((commitB g (afterTrav g n s)).effs u).dead = true ∨ ∃ l1 l2 su, collected g n s = l1 ++ u :: l2 ∧ u ∉ l1 ∧
      su = l1.foldl (userVisit g n) (commitB g (afterTrav g n s)) ∧ (u, su) ∈ uturns g n (collected g n s) (commitB g (afterTrav g n s)) ∧
      ((su.effs u).dead = true ∨ skipped su u = true ∨ URuns g u su) := by
  rcases due_user_any hg n i hs h hu with h | ⟨l1, l2, su, a, b, c, d, _, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨l1, l2, su, a, b, c, d, e.imp id (Or.imp id (fun h => h.2 hq))⟩

/-! ### What a write invalidates -/

/-- An effect that MarkReactions has reached stays reached. -/
theorem Fr.got {E : Nat → Prop} {s t : St V X} (h : Fr g E s t) {v : Nat} (hv : v < s.next) (he : ¬ E v) (hG : Got s v) : Got t v :=
  hG.mono h.upds h.sched (h.un v) h.comm h.eag (h.ncl v hv he) (h.stat v hv).kind

/-- **A write reaches every effect that depends on the source, directly or through deriveds** (sec-markreactions): `reachB` follows the
  dependencies of the deriveds. The active effect and effects that are `dirty` already are the only exceptions. -/
theorem write_reaches (act : Option Nat) (i : Nat) (v : V) {s : St V X} (hq : g.srcEquals i v (s.ds.sval i) = false) {x : Nat} (hx : x < s.next)
    (hd : (s.effs x).dead = false) (ha : some x ≠ act) (hs : (s.effs x).status ≠ .dirty)
    (hr : ∃ p ∈ (s.effs x).deps, reachB (setS g i v s.ds) (.src i) p.sig = true) : Got (write g act i v s) x := by
  rw [write_eq hq]
  refine (mark_got act i _ x).1 (mem_marked.mpr ⟨hx, hd, ha, hs, ?_⟩)
  obtain ⟨p, hp, h⟩ := hr
  exact List.any_eq_true.mpr ⟨p, hp, h⟩

/-! ### The log of a user effect's turn -/

/-- A run of a user effect calls its function. -/
theorem uvisit_log (hg : g.Acyclic) (n : Nat) {s : St V X} (i : UI g s) {e : Nat} (he : e < s.next) :
    (URuns g e s → RunIn e s (userVisit g n s e)) ∧ (¬ URuns g e s → (userVisit g n s e).log = s.log ∧ (userVisit g n s e).next = s.next) := by
  constructor
  · intro hr
    rw [userVisit_run hr]
    dsimp only
    obtain ⟨h1, h2, h3, h4, _⟩ := urun_spec hg i he hr.1
    obtain ⟨l0, l1, a, _, _⟩ := rerun_log hg h3 (h1.live ⟨he, hr.1⟩)
    have b : (urun g e s).log = s.log ++ (l0 ++ Ev.run e :: l1) := by
      refine Eq.trans a ?_
      show (isDirty g e s).2.log ++ _ = _
      rw [(isDirty_same (g := g) e s).2.1]
    have w2 := h2.2
    have en : (urun g e s).eag ≠ none := by
      obtain ⟨l, x, _⟩ := h2.1.eag.2 [] [] rfl
      rw [x]; exact fun h => nomatch h
    generalize urun g e s = u at b h4 w2 en ⊢
    have gl := (eagerLoop_go hg (P := fun _ => False) n { u with dfr := some s.early }
      (w2.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)) h4 en (fun _ h => h.elim)).1
    obtain ⟨l2, x, _⟩ := gl.1.log
    have x : (eagerLoop g n { u with dfr := some s.early }).log = u.log ++ l2 := x
    refine ⟨(l0 ++ Ev.run e :: l1) ++ l2, ?_, by simp⟩
    show (eagerLoop g n { u with dfr := some s.early }).log = _
    rw [x, b, List.append_assoc]
  · intro hr
    unfold userVisit
    split
    · exact ⟨rfl, rfl⟩
    · rename_i hd
      have hd' : (s.effs e).dead = false ∧ skipped s e = false := by simpa using hd
      dsimp only
      rw [ite_eq_right (fun h => hr ⟨hd'.1, hd'.2, h⟩)]
      exact ⟨(isDirty_same (g := g) e s).2.1, (isDirty_same (g := g) e s).1⟩

end SvelteReactivity.Pkg07Reactivity07
