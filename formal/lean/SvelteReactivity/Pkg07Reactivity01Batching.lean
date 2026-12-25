/-
  Annex D.1, package 07-reactivity-01: batching (req reactivity.inv.batching) on the host.

  * `write_runs_nothing`: a write runs no effect, wherever it is made;
  * `burst_one_batch`: the writes between two flushes form one batch, for which one microtask is queued,
    and which holds every effect that they made dirty;
  * `flushNow_once`: the flush runs each effect at most once, and the sources keep the final values;
  * `read_after_write`: a value is visible to every read as soon as the write returns.
-/
import SvelteReactivity.Pkg07Reactivity01Reqs
import SvelteReactivity.Rows0507OnceExt

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity01

open SvelteReactivity SvelteReactivity.XM

/-! ### Writes and the batch that records them -/

section machine
variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- **A write runs no effect** (req reactivity.inv.batching), wherever it is made: outside effects or by
  the function of an effect (`inRun`), with any runs, rounds and batches in progress. It leaves the
  effects, the runs in progress and the events as they are; it changes the source, and schedules
  effects. -/
theorem write_runs_nothing (inRun : Bool) (st : MS V X R) (i : Nat) (v : V) :
    (wr g inRun st i v).ev = st.ev ∧ (wr g inRun st i v).effs = st.effs ∧ (wr g inRun st i v).frames = st.frames ∧
      (wr g inRun st i v).stk.map Fr.e = st.stk.map Fr.e ∧ ∀ e ∈ st.sched, e ∈ (wr g inRun st i v).sched := by
  rcases wr_cases g inRun st i v with h | ⟨_, h⟩ | ⟨l', stk', b, h, hstk, _, _⟩ <;> rw [h]
  · exact ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩
  · exact ⟨rfl, rfl, rfl, hstk, fun e he => List.mem_append_left _ he⟩

/-- What the operations between two flushes record: the writes (`bws`) grow, and every new one is
  recorded with the batch that is current after the operation. -/
def Rec (a b : MS V X R) : Prop := SameB a b ∧ ∃ l, b.bws = a.bws ++ l ∧ ∀ x ∈ l, b.bopen = true ∧ x.1 = b.bid

theorem Rec.refl (a : MS V X R) : Rec a a := ⟨.refl a, [], by simp, by simp⟩

theorem Rec.trans {a b d : MS V X R} (h1 : Rec a b) (h2 : Rec b d) : Rec a d := by
  obtain ⟨s1, l1, e1, r1⟩ := h1
  obtain ⟨s2, l2, e2, r2⟩ := h2
  refine ⟨s1.trans s2, l1 ++ l2, by rw [e2, e1, List.append_assoc], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨ho, hb⟩ := r1 x hx
    rcases s2 with ⟨h1, h2⟩ | ⟨h1, _, _⟩
    · exact ⟨by rw [h2, ho], by rw [h1, hb]⟩
    · rw [ho] at h1; cases h1
  · exact r2 x hx

theorem Rec.of {a b : MS V X R} (h : SameB a b) (hw : b.bws = a.bws) : Rec a b := ⟨h, [], by simp [hw], by simp⟩

theorem foldl_bws (l : List Nat) (st : MS V X R) : (l.foldl schedule st).bws = st.bws ∧ (l.foldl schedule st).bid = st.bid ∧
    (l.foldl schedule st).bopen = st.bopen := by
  obtain ⟨l', h, _⟩ := foldl_schedule_eq l st; rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem wr_rec (hsv : g.server = false) (st : MS V X R) (i : Nat) (v : V) : Rec st (wr g false st i v) := by
  refine ⟨wr_b g false st i v, ?_⟩
  unfold wr
  split
  · exact ⟨[], by simp, by simp⟩
  · simp only [hsv, Bool.false_eq_true, ↓reduceIte]
    unfold markAll
    obtain ⟨h1, h2, h3⟩ := foldl_bws (affected ({ ensureBatch st with d := setS g.x i v (ensureBatch st).d, bws := (ensureBatch st).bws ++ [((ensureBatch st).bid, i, v)] } : MS V X R) (.src i))
      { ensureBatch st with d := setS g.x i v (ensureBatch st).d, bws := (ensureBatch st).bws ++ [((ensureBatch st).bid, i, v)] }
    refine ⟨[((ensureBatch st).bid, i, v)], ?_, fun x hx => ?_⟩
    · rw [h1]; obtain ⟨b, hb, _⟩ := ensureBatch_eq st; rw [hb]
    · rw [h2, h3]; simp at hx; subst hx; exact ⟨ensureBatch_open st, rfl⟩

theorem wrList_rec (hsv : g.server = false) (ws : List (Nat × V)) : ∀ st : MS V X R, Rec st (wrList g ws st) := by
  induction ws with
  | nil => intro st; exact .refl st
  | cons p ws ih => intro st; exact (wr_rec g hsv st p.1 p.2).trans (ih _)

theorem drainD_rec (hsv : g.server = false) (st : MS V X R) : Rec st (drainD g st) :=
  (Rec.of (.of_eq rfl rfl) rfl : Rec st { st with d := { st.d with lw := [] } }).trans (wrList_rec g hsv _ _)

theorem readE_rec (hsv : g.server = false) (s : Sig) (st : MS V X R) : Rec st (readE g false s st).1 := by
  unfold readE
  exact (Rec.of (.of_eq rfl rfl) rfl : Rec st { st with d := (get g.x s st.d).1 }).trans (drainD_rec g hsv _)

theorem asgE_rec (hsv : g.server = false) (d : Nat) (v : V) (st : MS V X R) : Rec st (asgE g d v st) := by
  unfold asgE
  dsimp only
  refine Rec.trans ?_ (drainD_rec g hsv _)
  split
  · exact .of (.of_eq rfl rfl) rfl
  · unfold markRun
    obtain ⟨h1, h2, h3⟩ := foldl_bws ((affected (ensureBatch { st with d := assignStep g.x (upd g.x d st.d) d v }) (.der d)).filter
      (fun e => topEff (ensureBatch { st with d := assignStep g.x (upd g.x d st.d) d v }) != some e)) (ensureBatch { st with d := assignStep g.x (upd g.x d st.d) d v })
    refine .of ?_ ?_
    · refine (ensureBatch_b { st with d := assignStep g.x (upd g.x d st.d) d v } : SameB _ _).trans (.of_eq h2 h3) |> fun h => ?_
      exact h
    · rw [h1]; obtain ⟨b, hb, _⟩ := ensureBatch_eq { st with d := assignStep g.x (upd g.x d st.d) d v }; rw [hb]

end machine

variable {V X R J : Type} [Inhabited V] [DecidableEq V] (c : Cfg V X R J)

/-- The operations that a program makes between two flushes: a write of a source, an assignment to a
  derived, a read. -/
inductive Wri (V : Type) where
  | set (i : Nat) (v : V)
  | assign (d : Nat) (v : V)
  | get (s : Sig)

/-- The program that makes the operations `l` and then does `next`. -/
def burst : List (Wri V) → HP V X J → HP V X J
  | [], next => next
  | .set i v :: l, next => .set i v (burst l next)
  | .assign d v :: l, next => .assign d v (burst l next)
  | .get s :: l, next => .get s (fun _ => burst l next)

/-- What a burst has done so far, from a state `a` with no batch: nothing was queued, or one batch exists
  and one microtask, its flush, was queued. -/
structure Burst (a w : W V X R J) : Prop where
  inv : Inv c w
  sync : w.sync = a.sync
  rec' : Rec a.m w.m
  q : (w.m.bopen = false ∧ w.q = a.q) ∨ (w.m.bopen = true ∧ w.m.bid = a.m.bid + 1 ∧ w.q = a.q ++ [.batch (a.m.bid + 1)])
  ev : ∃ l, w.m.ev = a.m.ev ++ l ∧ ∀ e k, MEv.start e k ∉ l
  proms : w.proms = a.proms
  settled : w.settled = a.settled

theorem Burst.op {a w : W V X R J} (h : Burst c a w) (hy : a.sync = false) {m' : MS V X R} (hk : Keep c.g w.m m')
    (hb : SameB w.m m') (hs : Sch m') (hr : Rec w.m m') : Burst c a (commit c true m' w) := by
  have hm := mop_keep c h.inv.top h.inv.cnt hk hb hs
  obtain ⟨i, _, y⟩ := commit_ok' c h.inv hm true
  obtain ⟨l1, e1, n1⟩ := h.ev
  obtain ⟨l2, e2, _, n2⟩ := hk.ev
  have hev : ∃ l, (commit c true m' w).m.ev = a.m.ev ++ l ∧ ∀ e k, MEv.start e k ∉ l :=
    ⟨l1 ++ l2, by show m'.ev = _; rw [e2, e1, List.append_assoc], fun e k hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact n1 e k hx
      · exact n2 e k hx⟩
  have hsy : w.sync = false := h.sync.trans hy
  -- no batch ends, so [[Settled]] is untouched and at most the microtask of a new batch is queued
  have key : (commit c true m' w).proms = w.proms ∧ (commit c true m' w).settled = w.settled ∧
      (commit c true m' w).q = if m'.bopen && !w.m.bopen then w.q ++ [.batch m'.bid] else w.q := by
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · unfold commit sameBatch
      rw [h1, h2]
      cases w.m.bopen <;> simp [hsy]
    · unfold commit sameBatch
      simp [h1, h2, hsy]
  refine ⟨i, y.trans h.sync, h.rec'.trans hr, ?_, hev, key.1.trans h.proms, key.2.1.trans h.settled⟩
  rw [key.2.2]
  show (m'.bopen = false ∧ _) ∨ (m'.bopen = true ∧ m'.bid = _ ∧ _)
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2]
    rcases h.q with ⟨q1, q2⟩ | ⟨q1, q2, q3⟩
    · exact .inl ⟨q1, by simp [q1, q2]⟩
    · exact .inr ⟨q1, q2, by simp [q1, q3]⟩
  · rcases h.q with ⟨q1, q2⟩ | ⟨q1, _, _⟩
    · have hbid : w.m.bid = a.m.bid := by
        rcases h.rec'.1 with ⟨r1, _⟩ | ⟨_, r2, _⟩
        · exact r1
        · rw [q1] at r2; cases r2
      exact .inr ⟨h2, by rw [h3, hbid], by simp [h1, h2, h3, hbid, q2]⟩
    · rw [h1] at q1; cases q1

theorem burst_ok (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {a : W V X R J} (ha : a.m.bopen = false) (hy : a.sync = false) :
    ∀ (l : List (Wri V)) {w : W V X R J}, Burst c a w →
      ∃ w1 : W V X R J, (∀ next, exec c (burst l next) w = exec c next w1) ∧ Burst c a w1
  | [], w, h => ⟨w, fun _ => rfl, h⟩
  | .set i v :: l, w, h => by
    obtain ⟨w1, e, h1⟩ := burst_ok hg hsv ha hy l (h.op c hy (wr_keep c.g h.inv.top.1 false i v) (wr_b c.g false _ i v)
      (wr_sch c.g false h.inv.sch i v) (wr_rec c.g hsv _ i v))
    exact ⟨w1, fun next => by rw [burst, exec]; exact e next, h1⟩
  | .assign d v :: l, w, h => by
    obtain ⟨w1, e, h1⟩ := burst_ok hg hsv ha hy l (h.op c hy (asgE_keep c.g hg h.inv.top.1 d v) (asgE_b c.g d v _)
      (asgE_sch c.g d v h.inv.sch) (asgE_rec c.g hsv d v _))
    exact ⟨w1, fun next => by rw [burst, exec]; exact e next, h1⟩
  | .get s :: l, w, h => by
    obtain ⟨w1, e, h1⟩ := burst_ok hg hsv ha hy l (h.op c hy (readE_keep c.g hg h.inv.top.1 false s) (readE_b c.g false s _)
      (readE_sch c.g s h.inv.sch) (readE_rec c.g hsv s _))
    exact ⟨w1, fun next => by rw [burst, exec]; exact e next, h1⟩

/-- **All writes made between two flushes form one batch** (req reactivity.inv.batching,
  req batch.microtask). From a state with no batch (the state that every flush leaves), any list of
  writes, assignments to deriveds and reads by the program ends in a state `w1` in which:
  * every write that was made is recorded with one and the same batch, the current one;
  * the queue has exactly one new microtask, the flush of that batch, if there is one, and none
    otherwise;
  * no effect has started a run;
  * every live effect that is not up to date waits in the batch, or was dropped by an exception. -/
theorem burst_one_batch (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Inv c w) (hb : w.m.bopen = false)
    (hy : w.sync = false) (l : List (Wri V)) :
    ∃ w1 : W V X R J, (∀ next, exec c (burst l next) w = exec c next w1) ∧ Inv c w1 ∧
      (∃ ws, w1.m.bws = w.m.bws ++ ws ∧ ∀ x ∈ ws, w1.m.bopen = true ∧ x.1 = w.m.bid + 1) ∧
      ((w1.m.bopen = false ∧ w1.q = w.q) ∨
        (w1.m.bopen = true ∧ w1.m.bid = w.m.bid + 1 ∧ w1.q = w.q ++ [.batch (w.m.bid + 1)])) ∧
      (∃ t, w1.m.ev = w.m.ev ++ t ∧ ∀ e k, MEv.start e k ∉ t) ∧
      ∀ e, w1.m.live e = true → ¬ UpToDate w1.m e → e ∈ w1.m.sched ∨ e ∈ w1.m.held := by
  obtain ⟨w1, e, b⟩ := burst_ok c hg hsv hb hy l (w := w)
    ⟨h, rfl, .refl _, .inl ⟨hb, rfl⟩, ⟨[], by simp, by simp⟩, rfl, rfl⟩
  refine ⟨w1, e, b.inv, ?_, b.q, b.ev, fun e hl hn => dirty_pending c b.inv hl hn⟩
  obtain ⟨_, ws, e1, h1⟩ := b.rec'
  refine ⟨ws, e1, fun x hx => ?_⟩
  obtain ⟨h2, h3⟩ := h1 x hx
  rcases b.q with ⟨q1, _⟩ | ⟨_, q2, _⟩
  · rw [h2] at q1; cases q1
  · exact ⟨h2, by rw [h3, q2]⟩

/-! ### Each effect runs once -/

section values
variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R) (hC : NoWritesC g) (hg : g.x.Acyclic)
include hC hg

/-- A round and a flush start with no run in progress. -/
def Idle : Task V X → MS V X R → Prop
  | .round, st => st.exc = false → st.stk = []
  | .flush, st => st.exc = false → st.stk = []
  | _, _ => True

theorem go_nwc (n : Nat) (t : Task V X) {st : MS V X R} (hs : Good g st) (h : NW st) (ht : TaskC t) (hi : Idle t st) :
    NW (go g n t st) := by
  refine (go_oncec g hC hg st n t st hs h ht (OI.refl st) ?_).1
  cases t <;> first | exact hi | trivial | exact Nat.eq_zero_of_not_pos (by simp [cnt, starts])

theorem startRun_nwc {st : MS V X R} (hs : Good g st) (h : NW st) (e : Nat) :
    NW (startRun g e st) ∧ (startRun g e st).d.sval = st.d.sval := by
  refine ⟨(startRun_nw (progless g) (progless_nw g hC) hg h e).1, ?_⟩
  have k1 := (abortE_stepC g hC hs h .rerun e).frame.sval
  unfold startRun; dsimp only; split <;> exact k1

/-- **When no function writes, the sources keep their values** (req reactivity.inv.batching): no task of a
  flush, and no creation or destruction of an effect, changes the value of a source. -/
theorem go_sval (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → NW st → TaskC t → Idle t st →
    (go g n t st).d.sval = st.d.sval := by
  have hN := progless_nw g hC
  induction n with
  | zero => intro t st _ _ _ _; rw [go]
  | succ n ih =>
    intro t st hs h ht hp
    cases t with
    | runE e =>
      rw [go]
      split
      · rfl
      · rename_i r hr
        split
        · rfl
        · have k0 := clearKids_stepC g hs h e
          have g0 := (clearKids_keep g hs e).good
          have n1 := go_nwc g hC hg n (.destroyKids r.kids) g0 k0.nw trivial trivial
          have p1 := (go_post g hg n (.destroyKids r.kids) g0).1
          have k2 := teardownE_stepC g hC p1.good n1 e
          have g2 := (teardownE_keep g p1.good e).good
          have e2 := (k2.frame.sval.trans (ih (.destroyKids r.kids) _ g0 k0.nw trivial trivial)).trans k0.frame.sval
          dsimp only
          split
          · exact e2
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            obtain ⟨n3, e3⟩ := startRun_nwc g hC hg g2 k2.nw e
            obtain ⟨p3, _, _⟩ := startRun_ok g hg g2 hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g g2 (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            exact (ih (.exec (g.prog r.t)) _ p3.good n3 (hC.prog r.t) trivial).trans (e3.trans e2)
    | exec p =>
      cases p with
      | done td => rw [go]; exact (commitRun_eok (progless g) hN hg h td ht).frame.sval
      | throw => rw [go]; exact (abruptRun_eok h).frame.sval
      | read s k =>
        rw [go]
        have k1 := readE_stepC g hC hg hs h (tracksTop g st) s
        exact (ih (.exec (k _)) _ (readE_keep g hg hs _ s).good k1.nw (ht _) trivial).trans k1.frame.sval
      | readU s k =>
        rw [go]
        have k1 := readE_stepC g hC hg hs h false s
        exact (ih (.exec (k _)) _ (readE_keep g hg hs _ s).good k1.nw (ht _) trivial).trans k1.frame.sval
      | write i v next => exact absurd ht id
      | assign d v next => exact absurd ht id
      | flush next => exact absurd ht id
      | spawn t next =>
        rw [go]
        have n1 := go_nwc g hC hg n (.spawn t) hs h trivial trivial
        have e1 := ih (.spawn t) st hs h trivial trivial
        have p1 := (go_post g hg n (.spawn t) hs).1
        split
        · exact (abruptRun_eok n1).frame.sval.trans e1
        · exact (ih (.exec next) _ p1.good n1 ht trivial).trans e1
      | signal next =>
        rw [go]
        have k1 := setRq_stepC g hs h
        exact (ih (.exec next) _ (setRq_keep g hs).good k1.nw ht trivial).trans k1.frame.sval
      | tracking k =>
        rw [go]
        exact ih (.exec (k _)) _ hs h (ht _) trivial
    | spawn t =>
      rw [go]
      split
      · rfl
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        dsimp only
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        have kc := create_stepC g hs h t
        split
        · have k1 := ensureBatch_stepC kc.nw
          have k2 := schedule_stepC k1.nw st.next
          have gs : Good g (schedule (ensureBatch (create t st)) st.next) := by
            obtain ⟨b, hb, hbb⟩ := ensureBatch_eq (create t st)
            obtain ⟨l, hl, _⟩ := schedule_eq (ensureBatch (create t st)) st.next
            rw [hl, hb]
            exact ⟨p1.good.1, p1.good.2.1, fun x hx => Nat.le_trans (p1.good.2.2.1 x hx) hbb, p1.good.2.2.2⟩
          have k3 := attach_stepC g hg gs k2.nw (topEff st) st.next
          exact (((k3.frame.sval).trans k2.frame.sval).trans k1.frame.sval).trans kc.frame.sval
        · obtain ⟨n2, e2⟩ := startRun_nwc g hC hg p1.good kc.nw st.next
          obtain ⟨p2, _, _⟩ := startRun_ok g hg p1.good hl1 g1
          have n3 := go_nwc g hC hg n (.exec (g.prog t)) p2.good n2 (hC.prog t) trivial
          have e3 := (ih (.exec (g.prog t)) _ p2.good n2 (hC.prog t) trivial).trans (e2.trans kc.frame.sval)
          have p3 := (go_post g hg n (.exec (g.prog t)) p2.good).1
          split
          · exact (ih (.destroyE st.next) _ p3.good n3 trivial trivial).trans e3
          · exact (attach_stepC g hg p3.good n3 (topEff st) st.next).frame.sval.trans e3
    | destroyE e =>
      rw [go]
      split
      · rfl
      · rename_i r hr
        split
        · rfl
        · have k0 := clearKids_stepC g hs h e
          have g0 := (clearKids_keep g hs e).good
          have n1 := go_nwc g hC hg n (.destroyKids r.kids) g0 k0.nw trivial trivial
          have p1 := (go_post g hg n (.destroyKids r.kids) g0).1
          have k2 := teardownE_stepC g hC p1.good n1 e
          have k3 := markDead_stepC g hg (teardownE_keep g p1.good e).good k2.nw e
          exact ((k3.frame.sval.trans k2.frame.sval).trans (ih (.destroyKids r.kids) _ g0 k0.nw trivial trivial)).trans k0.frame.sval
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]
      | cons c cs =>
        rw [go]
        have k1 := abortE_stepC g hC hs h .destroy c
        have g1 := (abortE_keep g hs .destroy c).good
        split
        · split
          · have k2 := detach_stepC g g1 k1.nw c
            exact ((ih (.destroyKids cs) _ (detach_keep g g1 c).good k2.nw trivial trivial).trans k2.frame.sval).trans k1.frame.sval
          · have n2 := go_nwc g hC hg n (.destroyE c) g1 k1.nw trivial trivial
            have p2 := (go_post g hg n (.destroyE c) g1).1
            exact ((ih (.destroyKids cs) _ p2.good n2 trivial trivial).trans (ih (.destroyE c) _ g1 k1.nw trivial trivial)).trans k1.frame.sval
        · exact (ih (.destroyKids cs) _ g1 k1.nw trivial trivial).trans k1.frame.sval
    | flush =>
      rw [go]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · rename_i hx _ _
              have hs0 : Good g ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
                ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
              have h0 : NW ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
                nw_cong h rfl rfl rfl
              have hstk : st.stk = [] := hp (by simpa using hx)
              have n1 := go_nwc g hC hg n .round hs0 h0 trivial (fun _ => hstk)
              have p1 := go_post g hg n .round hs0
              exact (ih .flush _ p1.1.good n1 trivial (fun hx' => stk_nil_of_map (p1.2 hx').2 hstk)).trans
                (ih .round _ hs0 h0 trivial (fun _ => hstk))
    | round =>
      rw [go]
      split
      · rfl
      · rename_i hx
        have hstk : st.stk = [] := hp (by simpa using hx)
        split
        · rfl
        · rfl
        · rename_i e es fs hf
          have hs1 := good_frames g hs (es :: fs)
          have h1 : NW ({ st with frames := es :: fs } : MS V X R) := nw_cong h rfl rfl rfl
          dsimp only
          split
          · have kd := isDirtyE_stepC g hC hg hs1 h1 e
            have kk := (isDirtyE_ok g hg hs1 e).1
            have hsd : (isDirtyE g e { st with frames := es :: fs }).2.stk = [] :=
              stk_nil_of_map kk.stk (l := st.stk) hstk
            split
            · have n2 := go_nwc g hC hg n (.runE e) kk.good kd.nw trivial trivial
              have p2 := go_post g hg n (.runE e) kk.good
              exact ((ih .round _ p2.1.good n2 trivial (fun hx2 => stk_nil_of_map (p2.2 hx2).2 hsd)).trans
                (ih (.runE e) _ kk.good kd.nw trivial trivial)).trans kd.frame.sval
            · exact (ih .round _ kk.good kd.nw trivial (fun _ => hsd)).trans kd.frame.sval
          · exact ih .round _ hs1 h1 trivial (fun _ => hstk)

end values

theorem endOp_ri (a : MS V X R) {S : MS V X R} (h : RIC S) : RIC (endOp c a S) := by
  have hn : ∀ {m : MS V X R}, RIC m → RIC (norm m) := by
    intro m hm; unfold norm; split
    · exact hm
    · obtain ⟨b, hb, _⟩ := ensureBatch_eq m; rw [hb]; exact hm
  unfold endOp
  refine hn ?_
  split
  · split
    · exact h
    · exact h
  · exact h

theorem ric_go (hC : NoWritesC c.g) (hg : c.g.x.Acyclic) {m : MS V X R} (ti : TopInv c.g m) (hr : RIC m) (n : Nat) (t : Task V X) (ht : TaskC t) :
    RIC (go c.g n t m) := by
  have := go_nwc c.g hC hg n t ti.1 (hr.nw ti.2.1) ht (by cases t <;> first | trivial | exact fun _ => ti.2.1)
  exact ⟨this.1, this.2.2⟩

theorem flushNow_ri (hC : NoWritesC c.g) (hg : c.g.x.Acyclic) {w : W V X R J} (h : TopInv c.g w.m) (hr : RIC w.m) : RIC (flushNow c w).1.m := by
  unfold flushNow
  split
  · exact ric_settle (ric_go c hC hg h hr c.fuel .flush trivial)
  · exact hr

theorem flushCall_ri (hC : NoWritesC c.g) (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {call : W V X R J → W V X R J × Except J J}
    (hk : ∀ w, Inv c w → Ok c w (call w).1) (hcall : ∀ w, Inv c w → RIC w.m → RIC (call w).1.m) {w : W V X R J} (h : Inv c w) (hr : RIC w.m) :
    RIC (flushCall c call w).1.m := by
  have h0 : Inv c { w with sync := true } := inv_sync c h true (fun _ h => by cases h)
  obtain ⟨⟨i1, _, _⟩, _⟩ := flushNow_ok c hg hsv h0
  have r1 := flushNow_ri c hC hg (w := { w with sync := true }) h.top hr
  have r2 := hcall _ i1 r1
  have hq : ∀ w : W V X R J, (requeue w).m = w.m := by intro w; unfold requeue; split <;> rfl
  unfold flushCall
  dsimp only
  split
  · exact r1
  · split
    · rw [hq]; exact r2
    · exact flushNow_ri c hC hg (hk _ i1).1.top r2

/-- When no function of an effect writes, no teardown writes and no write of a listener waits, in every
  state of the host. -/
theorem exec_ri (hC : NoWritesC c.g) (hg : c.g.x.Acyclic) (hsv : c.g.server = false) (h : HP V X J) : ∀ (w : W V X R J), Inv c w → RIC w.m →
    RIC (exec c h w).1.m := by
  induction h with
  | ret v => intro w _ hr; exact hr
  | throw x => intro w _ hr; exact hr
  | log v next ih =>
    intro w hw hr
    have i := (exec_ok c hg hsv (.log v (.ret c.undef)) w hw).1
    rw [exec] at i ⊢
    exact ih _ i hr
  | set i v next ih =>
    intro w hw hr; rw [exec]
    refine ih _ (commit_ok' c hw (mop_keep c hw.top hw.cnt (wr_keep c.g hw.top.1 false i v) (wr_b c.g false _ i v) (wr_sch c.g false hw.sch i v)) _).1 ?_
    refine ⟨by show (wr c.g false w.m i v).d.lw = []; rw [wr_lw]; exact hr.1, fun e r hr' => hr.2 e r ?_⟩
    rw [← (write_runs_nothing c.g false w.m i v).2.1]; exact hr'
  | assign d v next ih =>
    intro w hw hr; rw [exec]
    refine ih _ (commit_ok' c hw (mop_keep c hw.top hw.cnt (asgE_keep c.g hg hw.top.1 d v) (asgE_b c.g d v _) (asgE_sch c.g d v hw.sch)) _).1 ?_
    show RIC (asgE c.g d v w.m)
    unfold asgE
    refine drainD_ric c.g _ (fun e r hr' => hr.2 e r ?_)
    dsimp only at hr'
    split at hr'
    · exact hr'
    · rw [markRun_effs, ensureBatch_effs] at hr'; exact hr'
  | get s k ih =>
    intro w hw hr; rw [exec]
    have k1 := readE_stepC c.g hC hg hw.top.1 (hr.nw hw.top.2.1) false s
    exact ih _ _ (commit_ok' c hw (mop_keep c hw.top hw.cnt (readE_keep c.g hg hw.top.1 false s) (readE_b c.g false s _) (readE_sch c.g s hw.sch)) _).1
      ⟨k1.nw.1, k1.nw.2.2⟩
  | mount t k ih =>
    intro w hw hr; rw [exec]
    exact ih _ _ (commit_ok' c hw (mop_eff c hg hsv hw.top hw.cnt (.spawn t) (.inl ⟨t, rfl⟩)) _).1
      (endOp_ri c _ (ric_go c hC hg hw.top hr c.fuel (.spawn t) trivial))
  | destroy e next ih =>
    intro w hw hr; rw [exec]
    exact ih _ (commit_ok' c hw (mop_eff c hg hsv hw.top hw.cnt (.destroyE e) (.inr ⟨e, rfl⟩)) _).1
      (endOp_ri c _ (ric_go c hC hg hw.top hr c.fuel (.destroyE e) trivial))
  | flushSync a k ih =>
    intro w hw hr; rw [exec]
    refine ih _ _ (flushArg_ok c hg hsv a hw).1 ?_
    unfold flushArg
    split
    · exact flushCall_ri c hC hg hsv (call := fun w1 => (w1, .error c.typeErr)) (fun w hw => ⟨hw, .refl c hw, rfl⟩) (fun _ _ h => h) hw hr
    · exact flushNow_ri c hC hg (w := { w with sync := true }) hw.top hr
  | flushSyncFn fn k ihf ih =>
    intro w hw hr; rw [exec]
    exact ih _ _ (flushCall_ok c hg hsv (exec_ok c hg hsv fn) hw).1 (flushCall_ri c hC hg hsv (exec_ok c hg hsv fn) ihf hw hr)
  | micro job next _ ih =>
    intro w hw hr
    have i := (exec_ok c hg hsv (.micro job (.ret c.undef)) w hw).1
    rw [exec] at i ⊢
    exact ih _ i hr
  | resolved v k ih =>
    intro w hw hr
    have i := (exec_ok c hg hsv (.resolved v (fun _ => .ret c.undef)) w hw).1
    rw [exec] at i ⊢
    exact ih _ _ i hr
  | tick k ih =>
    intro w hw hr; rw [exec]
    refine ih _ _ (tickW_ok c hw).1 ?_
    have : (tickW c w).m = w.m := by unfold tickW newP; split <;> rfl
    rw [this]; exact hr
  | settled k ih =>
    intro w hw hr; rw [exec]
    refine ih _ _ (settledW_ok c hw).1.1 ?_
    rw [(settledW_ok c hw).2.2]
    obtain ⟨b, hb, _⟩ := ensureBatch_eq w.m; rw [hb]; exact hr
  | then_ p f next _ ih =>
    intro w hw hr; rw [exec]
    refine ih _ (thenW_ok c hw p f).1 ?_
    have : (thenW p f w).m = w.m := by unfold thenW; split <;> rfl
    rw [this]; exact hr

theorem reach_ri (hC : NoWritesC c.g) (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Reach c w) : RIC w.m := by
  have tk : ∀ (h : HP V X J) {w : W V X R J}, Inv c w → RIC w.m → RIC (task c h w).m := by
    intro h w hw hr; unfold task; rw [report_m]; exact exec_ri c hC hg hsv h w hw hr
  have sp : ∀ (p : Nat) (r : Except J J) (w : W V X R J), (settleP p r w).m = w.m := by intro p r w; unfold settleP; split <;> rfl
  induction h with
  | init vals => exact mreach_ric c.g hC hg (.init vals)
  | task h hr ih => exact tk h (reach_inv c hg hsv hr).1 ih
  | frame i hr ih => rw [(frame_ok c (reach_inv c hg hsv hr).1 i).2.2.2.1]; exact ih
  | @microtask w hr ih =>
    have hi := (reach_inv c hg hsv hr).1
    cases hq : w.q with
    | nil => rw [show microtask c w = w by unfold microtask; rw [hq]]; exact ih
    | cons t q =>
      have fl : RIC (flushNow c ({ w with q := q } : W V X R J)).1.m := flushNow_ri c hC hg (w := { w with q := q }) hi.top ih
      rw [show microtask c w = runMT c t { w with q := q } by unfold microtask; rw [hq]]
      cases t with
      | job j => exact tk j (tail_inv c hi hq (fun _ _ => by simp)) ih
      | tickGo p => show RIC (settleP _ _ _).m; rw [sp]; exact fl
      | batch b =>
        show RIC (if _ then _ else _ : W V X R J).m
        split
        · rw [report_m]; exact fl
        · exact ih

/-- **The effects of the batch run once and see the final values** (req reactivity.inv.batching). When no
  function, teardown or abort listener of an effect writes, and no effect calls `flushSync()`, a flush
  of a state that the host reaches starts at most one run of each effect (effects may create effects at
  any depth), and leaves every source with the value that the last write of the batch gave it; when
  it returns normally, every effect that was scheduled has had its turn, and every live effect that was
  not dropped before is up to date with those values (`UpToDate`: its last run read the current version
  of each of its dependencies). An effect that writes makes a further change, which the same flush
  applies in a further round; `flushNow_applies` covers it. -/
theorem flushNow_once (hC : NoWritesC c.g) (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Reach c w) :
    (∃ l, (flushNow c w).1.m.ev = w.m.ev ++ l ∧ ∀ x, starts x l ≤ 1) ∧ (flushNow c w).1.m.d.sval = w.m.d.sval ∧
      ((flushNow c w).2 = .ok c.undef →
        (∀ e, (flushNow c w).1.m.live e = true → e ∉ w.m.held → UpToDate (flushNow c w).1.m e) ∧
        (∀ e ∈ w.m.sched, ∃ n, HadTurn c.g e (roundStart c.g w.m) (go c.g n .round (roundStart c.g w.m)))) := by
  have hi := (reach_inv c hg hsv h).1
  have ti := hi.top
  have hnw : NW w.m := (reach_ri c hC hg hsv h).nw ti.2.1
  refine ⟨?_, ?_, fun hr => ⟨(flushNow_applies c hg hsv hi hr).2.1, fun e he => ?_⟩⟩
  · unfold flushNow
    split
    · show ∃ l, (settle (go c.g c.fuel .flush w.m)).ev = _ ∧ _
      have es : (settle (go c.g c.fuel .flush w.m)).ev = (go c.g c.fuel .flush w.m).ev := by unfold settle; split <;> rfl
      rw [es]
      obtain ⟨_, o, _⟩ := go_oncec c.g hC hg w.m c.fuel .flush w.m ti.1 hnw trivial (OI.refl w.m) (fun _ => ti.2.1)
      obtain ⟨l, hl⟩ := o.pre
      refine ⟨l, hl.symm, fun x => ?_⟩
      have := o.le x
      unfold cnt at this; rw [← hl, List.drop_left] at this; exact this
    · exact ⟨[], by simp, fun _ => Nat.zero_le _⟩
  · unfold flushNow
    split
    · show (settle (go c.g c.fuel .flush w.m)).d.sval = _
      have es : (settle (go c.g c.fuel .flush w.m)).d = (go c.g c.fuel .flush w.m).d := by unfold settle; split <;> rfl
      rw [es]
      exact go_sval c.g hC hg c.fuel .flush w.m ti.1 hnw trivial (fun _ => ti.2.1)
    · rfl
  · have hb : w.m.bopen = true := hi.sch (by intro h0; rw [h0] at he; cases he)
    have hx : (go c.g c.fuel .flush w.m).exc = false := by
      unfold flushNow at hr
      rw [ite_eq_left hb] at hr
      dsimp only at hr
      split at hr
      · cases hr
      · rename_i hx; simpa using hx
    exact sched_visited c hg hi (firstRound_of_ok c hg hsv ti.1 hx) e he

/-! ### Reads after writes -/

/-- **The new value is visible as soon as the write returns** (req reactivity.inv.batching): a read of the
  source that follows its write gives the written value, or, when [[Equals]] relates the two, the value
  that the source kept; the batch is not flushed in between. -/
theorem read_after_write (hsv : c.g.server = false) (w : W V X R J) (i : Nat) (v : V) (k : Except X V → HP V X J) :
    ∃ w1 : W V X R J, exec c (.set i v (.get (.src i) k)) w = exec c (k (.ok (if c.g.x.srcEquals i v (w.m.d.sval i) then w.m.d.sval i else v))) w1 := by
  have e : (readE c.g false (.src i) (wr c.g false w.m i v)).2 = .ok (if c.g.x.srcEquals i v (w.m.d.sval i) then w.m.d.sval i else v) := by
    show Except.ok ((wr c.g false w.m i v).d.sval i) = _
    rcases wr_cases c.g false w.m i v with h | ⟨h', _⟩ | ⟨l', stk', b, h, _⟩
    · by_cases he : c.g.x.srcEquals i v (w.m.d.sval i) = true
      · rw [h, ite_eq_left he]
      · -- a write that changes the value opens a batch and stores it
        have : (wr c.g false w.m i v).d.sval i = v := by
          unfold wr
          simp only [he, hsv, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨l2, h2, _⟩ := markAll_eq ({ ensureBatch w.m with d := setS c.g.x i v (ensureBatch w.m).d, bws := (ensureBatch w.m).bws ++ [((ensureBatch w.m).bid, i, v)] } : MS V X R) (.src i)
          rw [h2]
          obtain ⟨b, hb, _⟩ := ensureBatch_eq w.m
          rw [hb]
          simp [setS, he, fset]
        rw [this, ite_eq_right he]
    · rw [hsv] at h'; cases h'
    · rw [h]
      show Except.ok ((setS c.g.x i v w.m.d).sval i) = _
      unfold setS
      split <;> simp [fset]
  exact ⟨_, by rw [exec, exec]; rw [show (commit c true (wr c.g false w.m i v) w).m = wr c.g false w.m i v from rfl, e]⟩

/-- The same for deriveds (req reactivity.inv.batching): a read brings the derived up to date with the
  current values, whatever writes were made before it, without a flush, and gives the value or the
  error of that state. -/
theorem read_fresh (hg : c.g.x.Acyclic) {w : W V X R J} (h : Inv c w) (s : Sig) (k : Except X V → HP V X J) :
    ∃ w1 : W V X R J, exec c (.get s k) w = exec c (k ((get c.g.x s w.m.d).1.cur s)) w1 ∧
      fresh (get c.g.x s w.m.d).1 s ∧ (get c.g.x s w.m.d).1.sval = w.m.d.sval ∧
      ∃ l, w1.m.ev = w.m.ev ++ l ∧ ∀ e n, MEv.start e n ∉ l := by
  have hk := readE_keep c.g hg h.top.1 false s
  refine ⟨commit c true (readE c.g false s w.m).1 w, ?_, ?_, (get_frame c.g hg h.top.1.1 s).sval, ?_⟩
  · rw [exec]
    have : (readE c.g false s w.m).2 = (get c.g.x s w.m.d).1.cur s := by
      show (get c.g.x s w.m.d).2 = _
      cases s <;> rfl
    rw [this]
  · cases s with
    | src i => rw [fresh]; trivial
    | der j => exact (upd_ok c.g.x hg j w.m.d (dreach_inv c.g.x hg h.top.1.1).1).fresh
  · obtain ⟨l, e, _, n⟩ := hk.ev; exact ⟨l, e, n⟩

end SvelteReactivity.Pkg07Reactivity01
