/-
  Annex D.1, package 07-reactivity-01: each effect of a batch runs at most once when no effect writes,
  also when effects create effects at any depth and call `flushSync()` (req reactivity.inv.batching).

  `XM.flush_once` allows effects to call `flushSync()` but not to create effects, and
  `XM.flush_once_nested` the converse. Here both are allowed (`NoWritesF`), and the machine is that of
  the host. The proof is that of `go_oncec` (`Rows0507OnceExt.lean`); what a nested flush needs besides is
  that it does not visit a running effect (`Ord`): an effect that is running, or that waits in a round, is
  not scheduled, since only writes schedule an effect that exists, and the traversal does not reach
  running effects (`pullE`).

  Clause references: sec-flushbatch, sec-processbatch, sec-createeffect, sec-runeffect, sec-isdirty.
-/
import SvelteReactivity.Pkg07Reactivity01Values

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity01

open SvelteReactivity SvelteReactivity.XM

section machine
variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- A function of an effect that writes nothing: no Set, no AssignDerived, and a teardown, if any, that
  writes nothing. It may read, create effects, call `flushSync()`, `getAbortSignal()` and
  `$effect.tracking()`, and throw. -/
def NoWriteF : EP V X → Prop
  | .done td => ∀ ws, td = some ws → ws = []
  | .throw => True
  | .read _ k => ∀ r, NoWriteF (k r)
  | .readU _ k => ∀ r, NoWriteF (k r)
  | .write _ _ _ => False
  | .assign _ _ _ => False
  | .spawn _ next => NoWriteF next
  | .flush next => NoWriteF next
  | .signal next => NoWriteF next
  | .tracking k => ∀ b, NoWriteF (k b)

/-- No function of an effect and no abort listener writes. -/
structure NoWritesF (g : MG V X R) : Prop where
  prog : ∀ t, NoWriteF (g.prog t)
  listenE : ∀ t n, g.listenE t n = []
  listenD : ∀ k n, g.x.listenD k n = []

variable {g} in
theorem NoWritesF.flat (h : NoWritesF g) : NoWritesC (progless g) :=
  ⟨fun _ ws h => (by cases h), h.listenE, h.listenD⟩

variable {g} in
theorem NoWritesF.flatN (h : NoWritesF g) : NoWrites (progless g) :=
  ⟨fun _ ws h => (by cases h), h.listenE, h.listenD⟩

/-- The tasks of such functions. -/
def TaskF : Task V X → Prop
  | .exec p => NoWriteF p
  | _ => True

/-- The order of a flush that writes nothing: an effect that is running or waits in a round is not
  scheduled, and all these effects exist. -/
structure Ord (st : MS V X R) : Prop where
  run : ∀ e, st.running e = true → e < st.next ∧ e ∉ st.sched
  frames : ∀ l ∈ st.frames, ∀ x ∈ l, x < st.next ∧ x ∉ st.sched
  sched : ∀ x ∈ st.sched, x < st.next

variable {g} in
theorem Ord.keep {a b : MS V X R} (h : Ord a) (k : Keep g a b) (hs : b.sched = a.sched) : Ord b := by
  refine ⟨fun e he => ?_, fun l hl x hx => ?_, fun x hx => ?_⟩
  · rw [k.next, hs]; exact h.run e (by rw [← running_map k.stk]; exact he)
  · rw [k.next, hs]; exact h.frames l (by rw [← k.frames]; exact hl) x hx
  · rw [k.next]; exact h.sched x (by rw [← hs]; exact hx)

/-- The end of a run: fewer effects are running. -/
theorem Ord.pop {a b : MS V X R} (h : Ord a) (h1 : ∀ e, b.running e = true → a.running e = true) (h2 : b.frames = a.frames)
    (h3 : b.sched = a.sched) (h4 : b.next = a.next) : Ord b := by
  refine ⟨fun e he => ?_, fun l hl x hx => ?_, fun x hx => ?_⟩
  · rw [h4, h3]; exact h.run e (h1 e he)
  · rw [h4, h3]; exact h.frames l (by rw [← h2]; exact hl) x hx
  · rw [h4]; exact h.sched x (by rw [← h3]; exact hx)

theorem Ord.create {a : MS V X R} (h : Ord a) (t : Nat) : Ord (create t a) ∧
    (create t a).running a.next = false ∧ (∀ l ∈ (create t a).frames, a.next ∉ l) ∧ a.next ∉ (create t a).sched := by
  refine ⟨⟨fun e he => ⟨Nat.lt_succ_of_lt (h.run e he).1, (h.run e he).2⟩,
    fun l hl x hx => ⟨Nat.lt_succ_of_lt (h.frames l hl x hx).1, (h.frames l hl x hx).2⟩, fun x hx => Nat.lt_succ_of_lt (h.sched x hx)⟩, ?_, ?_, ?_⟩
  · cases hr : (XM.create t a).running a.next with
    | false => rfl
    | true => exact absurd (h.run a.next hr).1 (Nat.lt_irrefl _)
  · exact fun l hl hx => absurd (h.frames l hl _ hx).1 (Nat.lt_irrefl _)
  · exact fun hx => absurd (h.sched _ hx) (Nat.lt_irrefl _)

theorem Ord.schedule {a : MS V X R} (h : Ord a) {e : Nat} (hlt : e < a.next) (hr : a.running e = false) (hf : ∀ l ∈ a.frames, e ∉ l) :
    Ord (schedule a e) := by
  unfold XM.schedule
  split
  · exact h
  · refine ⟨fun x hx => ⟨(h.run x hx).1, fun hm => ?_⟩, fun l hl x hx => ⟨(h.frames l hl x hx).1, fun hm => ?_⟩, fun x hx => ?_⟩
    · rcases List.mem_append.mp hm with hm | hm
      · exact (h.run x hx).2 hm
      · simp at hm; subst hm; rw [show a.running x = true from hx] at hr; cases hr
    · rcases List.mem_append.mp hm with hm | hm
      · exact (h.frames l hl x hx).2 hm
      · simp at hm; subst hm; exact hf l hl hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact h.sched x hx
      · simp at hx; subst hx; exact hlt

theorem Ord.start {a : MS V X R} (hs : Good g a) (h : Ord a) {e : Nat} (hlt : e < a.next) (hn : e ∉ a.sched)
    (hsc : (abortE g .rerun e a).sched = a.sched) : Ord (startRun g e a) := by
  have h1 := h.keep (abortE_keep g hs .rerun e) hsc
  have hn1 : (abortE g .rerun e a).next = a.next := (abortE_keep g hs .rerun e).next
  unfold startRun
  dsimp only
  split
  · refine ⟨fun x hx => ?_, h1.frames, h1.sched⟩
    simp only [MS.running, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx | hx
    · subst hx; exact ⟨by show e < (abortE g .rerun e a).next; rw [hn1]; exact hlt, by show e ∉ (abortE g .rerun e a).sched; rw [hsc]; exact hn⟩
    · exact h1.run x hx
  · exact h1

/-- What a task needs: RunEffect an effect that has not run in the flush and is not scheduled; a round,
  that the effects that wait in it are not running. -/
def PreF (st0 : MS V X R) : Task V X → MS V X R → Prop
  | .runE e, st => cnt st0 st e = 0 ∧ e ∉ st.sched
  | .round, st => st.exc = false → ∀ es fs, st.frames = es :: fs → ∀ x ∈ es, st.running x = false
  | _, _ => True

theorem commitRun_ord (hF : NoWritesF g) (hg : g.x.Acyclic) {st : MS V X R} (h : NW st) (ho : Ord st) (td : Option (List (Nat × V)))
    (htd : ∀ ws, td = some ws → ws = []) : Ord (commitRun g td st) := by
  have hsc : (commitRun g td st).sched = st.sched := (commitRun_eok (progless g) hF.flatN hg h td htd).sched
  have key : (commitRun g td st).frames = st.frames ∧ (commitRun g td st).next = st.next ∧
      ∀ e, (commitRun g td st).running e = true → st.running e = true := by
    have hp : ∀ (f : Fr V X) (fs : List (Fr V X)) (S : MS V X R), st.stk = f :: fs → S.stk = passW g f st fs →
        ∀ e, S.running e = true → st.running e = true := by
      intro f fs S h1 h2 e he
      have hws : f.ws = [] := (h.2.1 f (by rw [h1]; simp)).1
      unfold MS.running at he ⊢
      rw [h2, passW_ws g f st hws] at he; rw [h1]; simp [he]
    unfold commitRun
    split
    · exact ⟨rfl, rfl, fun _ h => h⟩
    · rename_i f fs hstk
      dsimp only
      split
      · exact ⟨rfl, rfl, hp f fs _ hstk rfl⟩
      · split
        · split
          · rename_i ws; rw [htd ws rfl, wrList_nil]; exact ⟨rfl, rfl, hp f fs _ hstk rfl⟩
          · exact ⟨rfl, rfl, hp f fs _ hstk rfl⟩
        · split
          · unfold schedule; split <;> exact ⟨rfl, rfl, hp f fs _ hstk rfl⟩
          · exact ⟨rfl, rfl, hp f fs _ hstk rfl⟩
  exact ho.pop key.2.2 key.1 hsc key.2.1

theorem abruptRun_ord {st : MS V X R} (ho : Ord st) : Ord (abruptRun st) := by
  have hp : ∀ (f : Fr V X) (fs : List (Fr V X)) (S : MS V X R), st.stk = f :: fs → S.stk = fs →
      ∀ e, S.running e = true → st.running e = true := by
    intro f fs S h1 h2 e he
    unfold MS.running at he ⊢
    rw [h2] at he; rw [h1]; simp [he]
  unfold abruptRun
  split
  · exact ⟨ho.run, ho.frames, ho.sched⟩
  · rename_i f fs hstk
    dsimp only
    split
    · exact ho.pop (hp f fs _ hstk rfl) rfl rfl rfl
    · split <;> exact ho.pop (hp f fs _ hstk rfl) rfl rfl rfl

variable (hF : NoWritesF g) (hg : g.x.Acyclic)
include hF hg

/-- DestroyEffectChildren schedules nothing (no teardown and no listener writes). -/
theorem go_destroy_sched (n : Nat) : ∀ (t : Task V X) (st : MS V X R), QuietT t → Good g st → NW st →
    NW (go g n t st) ∧ (go g n t st).sched = st.sched := by
  have hC := hF.flat
  have hN := hF.flatN
  induction n with
  | zero => intro t st _ _ h; exact ⟨nw_cong h rfl rfl rfl, rfl⟩
  | succ n ih =>
    intro t st ht hs h
    cases t with
    | destroyE e =>
      rw [go]
      split
      · exact ⟨h, rfl⟩
      · rename_i r hr
        split
        · exact ⟨h, rfl⟩
        · have k0 := clearKids_eok h e
          have g0 := (clearKids_keep g hs e).good
          obtain ⟨n1, s1⟩ := ih (.destroyKids r.kids) _ trivial g0 k0.nw
          have k2 := teardownE_eok (progless g) hN n1 e
          have k3 := markDead_eok k2.nw e
          exact ⟨k3.nw, ((k3.sched.trans k2.sched).trans s1).trans k0.sched⟩
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact ⟨h, rfl⟩
      | cons c cs =>
        rw [go]
        have k1 := abortE_eok (progless g) hN h .destroy c
        have g1 := (abortE_keep g hs .destroy c).good
        split
        · split
          · have k2 := detach_eok k1.nw c
            obtain ⟨n3, s3⟩ := ih (.destroyKids cs) _ trivial (detach_keep g g1 c).good k2.nw
            exact ⟨n3, (s3.trans k2.sched).trans k1.sched⟩
          · obtain ⟨n2, s2⟩ := ih (.destroyE c) _ trivial g1 k1.nw
            obtain ⟨n3, s3⟩ := ih (.destroyKids cs) _ trivial (go_post g hg n (.destroyE c) g1).1.good n2
            exact ⟨n3, (s3.trans s2).trans k1.sched⟩
        · obtain ⟨n3, s3⟩ := ih (.destroyKids cs) _ trivial g1 k1.nw
          exact ⟨n3, s3.trans k1.sched⟩
    | _ => exact absurd ht id

theorem go_kids_sched (n : Nat) (cs : List Nat) {st : MS V X R} (hs : Good g st) (h : NW st) :
    (go g n (.destroyKids cs) st).sched = st.sched := (go_destroy_sched g hF hg n _ st (by trivial) hs h).2

omit hF hg [Inhabited V] [DecidableEq V] in
theorem attach_sched (p : Option Nat) (c : Nat) (st : MS V X R) : (attach p c st).sched = st.sched := by
  unfold attach; split
  · split <;> rfl
  · rfl

/-- **Every task of a flush in which no function writes keeps the invariant** `OI`: each effect starts at
  most one run, and one that has run cannot run again. -/
theorem go_oncef (st0 : MS V X R) (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → NW st → TaskF t →
    OI st0 st → Ord st → PreF st0 t st →
    NW (go g n t st) ∧ OI st0 (go g n t st) ∧ Ord (go g n t st) ∧ (QuietT t → Q st (go g n t st)) := by
  have hC := hF.flat
  have hN := hF.flatN
  induction n with
  | zero =>
    intro t st _ h _ ho hq _
    rw [go]
    exact ⟨nw_cong h rfl rfl rfl, ho.exc (l := []) (by simp) (fun _ => rfl) (Nat.le_refl _) rfl, ⟨hq.run, hq.frames, hq.sched⟩,
      fun _ => ⟨[], by simp, fun _ => rfl⟩⟩
  | succ n ih =>
    intro t st hs h ht ho hq hp
    cases t with
    | runE e =>
      rw [go]
      split
      · exact ⟨h, ho, hq, False.elim⟩
      · rename_i r hr
        split
        · exact ⟨h, ho, hq, False.elim⟩
        · have k0 := clearKids_stepC g hs h e
          have g0 := (clearKids_keep g hs e).good
          have r0 := hq.keep (clearKids_keep g hs e) (clearKids_eok h e).sched
          obtain ⟨n1, o1, r1, q1⟩ := ih (.destroyKids r.kids) _ g0 k0.nw trivial (ho.step k0) r0 trivial
          have p1 := (go_post g hg n (.destroyKids r.kids) g0).1
          have r2 := r1.keep (teardownE_keep g p1.good e) (teardownE_eok (progless g) hN n1 e).sched
          have k2 : StepC _ (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))) := teardownE_stepC (progless g) hC p1.good n1 e
          have o2 := o1.step k2
          have g2 := (teardownE_keep g p1.good e).good
          dsimp only
          split
          · exact ⟨k2.nw, o2, r2, False.elim⟩
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            have hc0 : cnt st0 (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))) e = 0 := by
              rw [cnt_q o1 k2.q, cnt_q (ho.step k0) (q1 trivial), cnt_q ho k0.q]; exact hp.1
            obtain ⟨n3, o3⟩ : NW (startRun g e _) ∧ OI st0 (startRun g e _) := startRun_oi (progless g) hC hg g2 k2.nw o2 hc0 hl
            obtain ⟨p3, _, _⟩ := startRun_ok g hg g2 hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g g2 (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            have hsn : e ∉ (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).sched := by
              have e2 : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).sched = (go g n (.destroyKids r.kids) (clearKids e st)).sched :=
                (teardownE_eok (progless g) hN n1 e).sched
              rw [e2, go_kids_sched g hF hg n _ g0 k0.nw,
                (clearKids_eok h e).sched]
              exact hp.2
            have hlt2 : e < (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next := by
              obtain ⟨r', hr', _⟩ := live_some hl; exact g2.2.1 e (by simp [hr'])
            have r3 := Ord.start g g2 r2 hlt2 hsn (abortE_eok (progless g) hN k2.nw .rerun e).sched
            obtain ⟨n4, o4, r4, _⟩ := ih (.exec (g.prog r.t)) _ p3.good n3 (hF.prog r.t) o3 r3 trivial
            exact ⟨n4, o4, r4, False.elim⟩
    | exec p =>
      cases p with
      | done td =>
        rw [go]
        obtain ⟨n1, o1⟩ : NW (commitRun g td st) ∧ OI st0 (commitRun g td st) := commitRun_oi (progless g) hC hg h ho td ht
        exact ⟨n1, o1, commitRun_ord g hF hg h hq td ht, False.elim⟩
      | throw =>
        rw [go]
        obtain ⟨n1, o1⟩ := abruptRun_oi h ho
        exact ⟨n1, o1, abruptRun_ord hq, False.elim⟩
      | read s k =>
        rw [go]
        have k1 : StepC st (readE g (tracksTop g st) s st).1 := readE_stepC (progless g) hC hg hs h (tracksTop g st) s
        obtain ⟨n1, o1, r1, _⟩ := ih (.exec (k _)) _ (readE_keep g hg hs _ s).good k1.nw (ht _) (ho.step k1) (hq.keep (readE_keep g hg hs _ s) (readE_eok (progless g) hN hg hs h (tracksTop g st) s).sched) trivial
        exact ⟨n1, o1, r1, False.elim⟩
      | readU s k =>
        rw [go]
        have k1 : StepC st (readE g false s st).1 := readE_stepC (progless g) hC hg hs h false s
        obtain ⟨n1, o1, r1, _⟩ := ih (.exec (k _)) _ (readE_keep g hg hs _ s).good k1.nw (ht _) (ho.step k1) (hq.keep (readE_keep g hg hs _ s) (readE_eok (progless g) hN hg hs h false s).sched) trivial
        exact ⟨n1, o1, r1, False.elim⟩
      | write i v next => exact absurd ht id
      | assign d v next => exact absurd ht id
      | flush next =>
        rw [go]
        obtain ⟨n1, o1, r1, _⟩ := ih .flush st hs h trivial ho hq trivial
        have p1 := (go_post g hg n .flush hs).1
        split
        · obtain ⟨n2, o2⟩ := abruptRun_oi n1 o1
          exact ⟨n2, o2, abruptRun_ord r1, False.elim⟩
        · obtain ⟨n2, o2, r2, _⟩ := ih (.exec next) _ p1.good n1 ht o1 r1 trivial
          exact ⟨n2, o2, r2, False.elim⟩
      | spawn t next =>
        rw [go]
        obtain ⟨n1, o1, r1, _⟩ := ih (.spawn t) st hs h trivial ho hq trivial
        have p1 := (go_post g hg n (.spawn t) hs).1
        split
        · obtain ⟨n2, o2⟩ := abruptRun_oi n1 o1
          exact ⟨n2, o2, abruptRun_ord r1, False.elim⟩
        · obtain ⟨n2, o2, r2, _⟩ := ih (.exec next) _ p1.good n1 ht o1 r1 trivial
          exact ⟨n2, o2, r2, False.elim⟩
      | signal next =>
        rw [go]
        have k1 := setRq_stepC g hs h
        obtain ⟨n1, o1, r1, _⟩ := ih (.exec next) _ (setRq_keep g hs).good k1.nw ht (ho.step k1) (hq.keep (setRq_keep g hs) (setRq_eok h).sched) trivial
        exact ⟨n1, o1, r1, False.elim⟩
      | tracking k =>
        rw [go]
        obtain ⟨n1, o1, r1, _⟩ := ih (.exec (k _)) _ hs h (ht _) ho hq trivial
        exact ⟨n1, o1, r1, False.elim⟩
    | spawn t =>
      rw [go]
      split
      · exact ⟨h, ho, hq, False.elim⟩
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        dsimp only
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        have kc := create_stepC g hs h t
        have oc := ho.step kc
        obtain ⟨rc, c1, c2, c3⟩ := hq.create t
        have hcc : cnt st0 (create t st) st.next = 0 := by
          rw [cnt_q ho kc.q]; exact ho.fresh _ (Nat.le_refl _)
        split
        · have k1 := ensureBatch_stepC kc.nw
          have k2 := schedule_stepC k1.nw st.next
          have gs : Good g (schedule (ensureBatch (create t st)) st.next) := by
            obtain ⟨b, hb, hbb⟩ := ensureBatch_eq (create t st)
            obtain ⟨l, hl, _⟩ := schedule_eq (ensureBatch (create t st)) st.next
            rw [hl, hb]
            exact ⟨p1.good.1, p1.good.2.1, fun x hx => Nat.le_trans (p1.good.2.2.1 x hx) hbb, p1.good.2.2.2⟩
          have re : Ord (ensureBatch (create t st)) := rc.keep (ensureBatch_keep g p1.good) (by unfold ensureBatch; split <;> rfl)
          have rs := re.schedule (e := st.next) (by rw [(ensureBatch_keep g p1.good).next]; exact Nat.lt_succ_self _)
            (by rw [running_map (ensureBatch_keep g p1.good).stk]; exact c1) (by rw [(ensureBatch_keep g p1.good).frames]; exact c2)
          have k3 := attach_stepC g hg gs k2.nw (topEff st) st.next
          exact ⟨k3.nw, ((oc.step k1).step k2).step k3, rs.keep (attach_keep g hg gs _ _) (attach_sched _ _ _), False.elim⟩
        · obtain ⟨n2, o2⟩ : NW (startRun g st.next (create t st)) ∧ OI st0 (startRun g st.next (create t st)) := startRun_oi (progless g) hC hg p1.good kc.nw oc hcc hl1
          obtain ⟨p2, _, _⟩ := startRun_ok g hg p1.good hl1 g1
          have r2 := Ord.start g p1.good rc (Nat.lt_succ_self _) c3 (abortE_eok (progless g) hN kc.nw .rerun st.next).sched
          obtain ⟨n3, o3, r3, _⟩ := ih (.exec (g.prog t)) _ p2.good n2 (hF.prog t) o2 r2 trivial
          have p3 := (go_post g hg n (.exec (g.prog t)) p2.good).1
          split
          · obtain ⟨n4, o4, r4, _⟩ := ih (.destroyE st.next) _ p3.good n3 trivial o3 r3 trivial
            exact ⟨n4, o4, r4, False.elim⟩
          · have k4 := attach_stepC g hg p3.good n3 (topEff st) st.next
            exact ⟨k4.nw, o3.step k4, r3.keep (attach_keep g hg p3.good _ _) (attach_sched _ _ _), False.elim⟩
    | destroyE e =>
      rw [go]
      split
      · exact ⟨h, ho, hq, fun _ => Q.refl st⟩
      · rename_i r hr
        split
        · exact ⟨h, ho, hq, fun _ => Q.refl st⟩
        · have k0 := clearKids_stepC g hs h e
          have g0 := (clearKids_keep g hs e).good
          have r0 := hq.keep (clearKids_keep g hs e) (clearKids_eok h e).sched
          obtain ⟨n1, o1, r1, q1⟩ := ih (.destroyKids r.kids) _ g0 k0.nw trivial (ho.step k0) r0 trivial
          have p1 := (go_post g hg n (.destroyKids r.kids) g0).1
          have r2 := r1.keep (teardownE_keep g p1.good e) (teardownE_eok (progless g) hN n1 e).sched
          have k2 : StepC _ (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))) := teardownE_stepC (progless g) hC p1.good n1 e
          have k3 := markDead_stepC g hg (teardownE_keep g p1.good e).good k2.nw e
          exact ⟨k3.nw, (o1.step k2).step k3, r2.keep (markDead_keep g hg (teardownE_keep g p1.good e).good e) (markDead_eok k2.nw e).sched, fun _ => ((k0.q.trans (q1 trivial)).trans k2.q).trans k3.q⟩
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact ⟨h, ho, hq, fun _ => Q.refl st⟩
      | cons c cs =>
        rw [go]
        have k1 : StepC st (abortE g .destroy c st) := abortE_stepC (progless g) hC hs h .destroy c
        have g1 := (abortE_keep g hs .destroy c).good
        have o1 := ho.step k1
        have r1 := hq.keep (abortE_keep g hs .destroy c) (abortE_eok (progless g) hN h .destroy c).sched
        split
        · split
          · have k2 := detach_stepC g g1 k1.nw c
            obtain ⟨n3, o3, r3, q3⟩ := ih (.destroyKids cs) _ (detach_keep g g1 c).good k2.nw trivial (o1.step k2) (r1.keep (detach_keep g g1 c) (detach_eok k1.nw c).sched) trivial
            exact ⟨n3, o3, r3, fun _ => (k1.q.trans k2.q).trans (q3 trivial)⟩
          · obtain ⟨n2, o2, r2, q2⟩ := ih (.destroyE c) _ g1 k1.nw trivial o1 r1 trivial
            have p2 := (go_post g hg n (.destroyE c) g1).1
            obtain ⟨n3, o3, r3, q3⟩ := ih (.destroyKids cs) _ p2.good n2 trivial o2 r2 trivial
            exact ⟨n3, o3, r3, fun _ => (k1.q.trans (q2 trivial)).trans (q3 trivial)⟩
        · obtain ⟨n3, o3, r3, q3⟩ := ih (.destroyKids cs) _ g1 k1.nw trivial o1 r1 trivial
          exact ⟨n3, o3, r3, fun _ => k1.q.trans (q3 trivial)⟩
    | flush =>
      rw [go]
      split
      · exact ⟨h, ho, hq, False.elim⟩
      split
      · exact ⟨h, ho, hq, False.elim⟩
      split
      · exact ⟨nw_cong h rfl rfl rfl, ho.step (stepC_same h rfl rfl rfl rfl rfl rfl), ⟨hq.run, hq.frames, hq.sched⟩, False.elim⟩
      split
      · exact ⟨nw_cong h rfl rfl rfl, ho.exc (l := []) (by simp) (fun _ => rfl) (Nat.le_refl _) rfl, ⟨hq.run, hq.frames, hq.sched⟩, False.elim⟩
      · have hs0 : Good g ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
          ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
        have k0 : StepC st ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
          stepC_same h rfl rfl rfl rfl rfl rfl
        have hp : ∀ x ∈ pullE g st, (∃ l ∈ st.frames, x ∈ l) ∧ st.running x = false := by
          intro x hx
          unfold pullE at hx
          rw [List.mem_eraseDups, List.mem_filter] at hx
          obtain ⟨h1, h2⟩ := hx
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
          obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp h1
          exact ⟨⟨l, hl, hxl⟩, h2.1.1.2⟩
        have r0 : Ord ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) := by
          refine ⟨fun e he => ⟨(hq.run e he).1, by simp⟩, fun l hl x hx => ⟨?_, by simp⟩, fun x hx => by cases hx⟩
          rcases List.mem_cons.mp hl with hl | hl
          · subst hl
            rcases List.mem_append.mp hx with hx | hx
            · exact hq.sched x hx
            · obtain ⟨⟨l, hl, hxl⟩, _⟩ := hp x hx; exact (hq.frames l hl x hxl).1
          · exact (hq.frames l hl x hx).1
        obtain ⟨n1, o1, r1, _⟩ := ih .round _ hs0 k0.nw trivial (ho.step k0) r0 (fun _ es fs hf x hx => by
          simp only [List.cons.injEq] at hf
          rw [← hf.1] at hx
          show st.running x = false
          rcases List.mem_append.mp hx with hx | hx
          · cases hr : st.running x with
            | false => rfl
            | true => exact absurd hx (hq.run x hr).2
          · exact (hp x hx).2)
        have p1 := go_post g hg n .round hs0
        obtain ⟨n2, o2, r2, _⟩ := ih .flush _ p1.1.good n1 trivial o1 r1 trivial
        exact ⟨n2, o2, r2, False.elim⟩
    | round =>
      rw [go]
      split
      · exact ⟨h, ho, hq, False.elim⟩
      · rename_i hx
        have hx' : st.exc = false := by simpa using hx
        split
        · exact ⟨h, ho, hq, False.elim⟩
        · rename_i fs hf
          exact ⟨nw_cong h rfl rfl rfl, ho.step (stepC_same h rfl rfl rfl rfl rfl rfl),
            ⟨hq.run, fun l hl => hq.frames l (by rw [hf]; exact List.mem_cons_of_mem _ hl), hq.sched⟩, False.elim⟩
        · rename_i e es fs hf
          have hnr : ∀ x ∈ e :: es, st.running x = false := hp hx' (e :: es) fs hf
          have hs1 := good_frames g hs (es :: fs)
          have k1 : StepC st ({ st with frames := es :: fs } : MS V X R) := stepC_same h rfl rfl rfl rfl rfl rfl
          have o1 := ho.step k1
          have r1 : Ord ({ st with frames := es :: fs } : MS V X R) := by
            refine ⟨hq.run, fun l hl x hx => ?_, hq.sched⟩
            rcases List.mem_cons.mp hl with hl | hl
            · rw [hl] at hx; exact hq.frames (e :: es) (by rw [hf]; simp) x (List.mem_cons_of_mem _ hx)
            · exact hq.frames l (by rw [hf]; exact List.mem_cons_of_mem _ hl) x hx
          have hen : e ∉ st.sched := (hq.frames (e :: es) (by rw [hf]; simp) e (by simp)).2
          dsimp only
          split
          · rename_i hl
            have kd := isDirtyE_stepC (progless g) hC hg hs1 k1.nw e
            rw [pl_isDirtyE] at kd
            have kk := (isDirtyE_ok g hg hs1 e).1
            have ed := isDirtyE_eok (progless g) hN hg hs1 k1.nw e
            rw [pl_isDirtyE] at ed
            have od := o1.step kd
            have rd := r1.keep kk ed.sched
            have hnd : ∀ x ∈ es, (isDirtyE g e { st with frames := es :: fs }).2.running x = false := fun x hx => by
              rw [running_map kk.stk]; exact hnr x (List.mem_cons_of_mem _ hx)
            split
            · rename_i hdirty
              have hc0 : cnt st0 (isDirtyE g e { st with frames := es :: fs }).2 e = 0 := by
                rw [cnt_q o1 kd.q]
                rcases Nat.eq_zero_or_pos (cnt st0 ({ st with frames := es :: fs } : MS V X R) e) with h0 | h0
                · exact h0
                · exfalso
                  obtain ⟨r, hr, hrd⟩ := live_some hl
                  rcases o1.cl e h0 with c | c | c | c
                  · simp [hx'] at c
                  · have := live_dead hl; rw [this] at c; cases c
                  · have := hnr e (by simp); rw [show st.running e = true from c] at this; cases this
                  · have := isDirtyE_clean g c (by have hr' : st.effs e = some r := hr; simp [hr'])
                    rw [this] at hdirty; cases hdirty
              obtain ⟨n2, o2, r2, _⟩ := ih (.runE e) _ kk.good kd.nw trivial od rd ⟨hc0, by rw [ed.sched]; exact hen⟩
              have p2 := go_post g hg n (.runE e) kk.good
              obtain ⟨n3, o3, r3, _⟩ := ih .round _ p2.1.good n2 trivial o2 r2 (fun hx2 es' fs' hf' x hx => by
                obtain ⟨s1, s2⟩ := p2.2 hx2
                rw [s1, kk.frames] at hf'
                simp only [List.cons.injEq] at hf'
                rw [running_map s2]; exact hnd x (by rw [hf'.1]; exact hx))
              exact ⟨n3, o3, r3, False.elim⟩
            · obtain ⟨n3, o3, r3, _⟩ := ih .round _ kk.good kd.nw trivial od rd (fun _ es' fs' hf' x hx => by
                rw [kk.frames] at hf'
                simp only [List.cons.injEq] at hf'
                exact hnd x (by rw [hf'.1]; exact hx))
              exact ⟨n3, o3, r3, False.elim⟩
          · obtain ⟨n3, o3, r3, _⟩ := ih .round _ hs1 k1.nw trivial o1 r1 (fun _ es' fs' hf' x hx => by
              simp only [List.cons.injEq] at hf'
              exact hnr x (List.mem_cons_of_mem _ (by rw [hf'.1]; exact hx)))
            exact ⟨n3, o3, r3, False.elim⟩

end machine

/-! ### Properties that the operations of the machine keep -/

section host
variable {V X R J : Type} [Inhabited V] [DecidableEq V] (c : Cfg V X R J)

/-- The operations that a program makes on the machine keep `P`. -/
structure Pres (P : MS V X R → Prop) : Prop where
  init : ∀ vals, P (MS.init vals)
  set : ∀ {m}, TopInv c.g m → P m → ∀ i v, P (wr c.g false m i v)
  assign : ∀ {m}, TopInv c.g m → P m → ∀ d v, P (asgE c.g d v m)
  get : ∀ {m}, TopInv c.g m → P m → ∀ s, P (readE c.g false s m).1
  batch : ∀ {m}, P m → P (ensureBatch m)
  op : ∀ {m}, TopInv c.g m → P m → ∀ t, ((∃ k, t = .spawn k) ∨ ∃ e, t = .destroyE e) → P (endOp c m (go c.g c.fuel t m))
  flush : ∀ {m}, TopInv c.g m → P m → P (settle (go c.g c.fuel .flush m))

variable {P : MS V X R → Prop} (hP : Pres c P) (hg : c.g.x.Acyclic) (hsv : c.g.server = false)
include hg

include hP in
theorem flushNow_pres {w : W V X R J} (h : Inv c w) (hv : P w.m) : P (flushNow c w).1.m := by
  unfold flushNow; split
  · exact hP.flush h.top hv
  · exact hv

include hsv hP in
theorem flushCall_pres {call : W V X R J → W V X R J × Except J J} (hk : ∀ w, Inv c w → Ok c w (call w).1)
    (hcall : ∀ w, Inv c w → P w.m → P (call w).1.m) {w : W V X R J} (h : Inv c w) (hv : P w.m) : P (flushCall c call w).1.m := by
  have h0 : Inv c { w with sync := true } := inv_sync c h true (fun _ h => by cases h)
  obtain ⟨⟨i1, _, _⟩, _⟩ := flushNow_ok c hg hsv h0
  have r1 := flushNow_pres c hP hg h0 hv
  have r2 := hcall _ i1 r1
  have hq : ∀ w : W V X R J, (requeue w).m = w.m := by intro w; unfold requeue; split <;> rfl
  unfold flushCall
  dsimp only
  split
  · exact r1
  · split
    · rw [hq]; exact r2
    · exact flushNow_pres c hP hg (hk _ i1).1 r2

include hsv hP in
theorem exec_pres (h : HP V X J) : ∀ (w : W V X R J), Inv c w → P w.m → P (exec c h w).1.m := by
  induction h with
  | ret v => intro w _ hr; exact hr
  | throw x => intro w _ hr; exact hr
  | log v next ih =>
    intro w hw hr
    have i := (exec_ok c hg hsv (.log v (.ret c.undef)) w hw).1
    rw [exec] at i ⊢; exact ih _ i hr
  | set i v next ih =>
    intro w hw hr
    have i1 := (exec_ok c hg hsv (.set i v (.ret c.undef)) w hw).1
    rw [exec] at i1 ⊢; exact ih _ i1 (hP.set hw.top hr i v)
  | assign d v next ih =>
    intro w hw hr
    have i1 := (exec_ok c hg hsv (.assign d v (.ret c.undef)) w hw).1
    rw [exec] at i1 ⊢; exact ih _ i1 (hP.assign hw.top hr d v)
  | get s k ih =>
    intro w hw hr
    have i1 := (exec_ok c hg hsv (.get s (fun _ => .ret c.undef)) w hw).1
    rw [exec] at i1 ⊢; exact ih _ _ i1 (hP.get hw.top hr s)
  | mount t k ih =>
    intro w hw hr
    have i1 := (exec_ok c hg hsv (.mount t (fun _ => .ret c.undef)) w hw).1
    rw [exec] at i1 ⊢; exact ih _ _ i1 (hP.op hw.top hr _ (.inl ⟨t, rfl⟩))
  | destroy e next ih =>
    intro w hw hr
    have i1 := (exec_ok c hg hsv (.destroy e (.ret c.undef)) w hw).1
    rw [exec] at i1 ⊢; exact ih _ i1 (hP.op hw.top hr _ (.inr ⟨e, rfl⟩))
  | flushSync a k ih =>
    intro w hw hr; rw [exec]
    refine ih _ _ (flushArg_ok c hg hsv a hw).1 ?_
    unfold flushArg
    split
    · exact flushCall_pres c hP hg hsv (call := fun w1 => (w1, .error c.typeErr)) (fun w hw => ⟨hw, .refl c hw, rfl⟩) (fun _ _ h => h) hw hr
    · exact flushNow_pres c hP hg (inv_sync c hw true (fun _ h => by cases h)) hr
  | flushSyncFn fn k ihf ih =>
    intro w hw hr; rw [exec]
    exact ih _ _ (flushCall_ok c hg hsv (exec_ok c hg hsv fn) hw).1 (flushCall_pres c hP hg hsv (exec_ok c hg hsv fn) ihf hw hr)
  | micro job next _ ih =>
    intro w hw hr
    have i := (exec_ok c hg hsv (.micro job (.ret c.undef)) w hw).1
    rw [exec] at i ⊢; exact ih _ i hr
  | resolved v k ih =>
    intro w hw hr
    have i := (exec_ok c hg hsv (.resolved v (fun _ => .ret c.undef)) w hw).1
    rw [exec] at i ⊢; exact ih _ _ i hr
  | tick k ih =>
    intro w hw hr; rw [exec]
    refine ih _ _ (tickW_ok c hw).1 ?_
    have : (tickW c w).m = w.m := by unfold tickW newP; split <;> rfl
    rw [this]; exact hr
  | settled k ih =>
    intro w hw hr; rw [exec]
    refine ih _ _ (settledW_ok c hw).1.1 ?_
    rw [(settledW_ok c hw).2.2]
    exact hP.batch hr
  | then_ p f next _ ih =>
    intro w hw hr; rw [exec]
    refine ih _ (thenW_ok c hw p f).1 ?_
    have : (thenW p f w).m = w.m := by unfold thenW; split <;> rfl
    rw [this]; exact hr

include hsv hP in
/-- **A property of the machine that its operations keep holds in every state of the host.** -/
theorem reach_pres {w : W V X R J} (h : Reach c w) : P w.m := by
  have tk : ∀ (h : HP V X J) {w : W V X R J}, Inv c w → P w.m → P (task c h w).m := by
    intro h w hw hr; unfold task; rw [report_m]; exact exec_pres c hP hg hsv h w hw hr
  have sp : ∀ (p : Nat) (r : Except J J) (w : W V X R J), (settleP p r w).m = w.m := by intro p r w; unfold settleP; split <;> rfl
  induction h with
  | init vals => exact hP.init vals
  | task h hr ih => exact tk h (reach_inv c hg hsv hr).1 ih
  | frame i hr ih => rw [(frame_ok c (reach_inv c hg hsv hr).1 i).2.2.2.1]; exact ih
  | @microtask w hr ih =>
    have hi := (reach_inv c hg hsv hr).1
    cases hq : w.q with
    | nil => rw [show microtask c w = w by unfold microtask; rw [hq]]; exact ih
    | cons t q =>
      have fl : P (flushNow c ({ w with q := q } : W V X R J)).1.m := by
        unfold flushNow; split
        · exact hP.flush hi.top ih
        · exact ih
      rw [show microtask c w = runMT c t { w with q := q } by unfold microtask; rw [hq]]
      cases t with
      | job j => exact tk j (tail_inv c hi hq (fun _ _ => by simp)) ih
      | tickGo p => show P (settleP _ _ _).m; rw [sp]; exact fl
      | batch b =>
        show P (if _ then _ else _ : W V X R J).m
        split
        · rw [report_m]; exact fl
        · exact ih


end host

/-! ### Scheduled effects exist -/

section sched
variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- Every scheduled effect has been created. -/
def SN (st : MS V X R) : Prop := ∀ x ∈ st.sched, x < st.next

theorem foldl_schedule_sn : ∀ (l : List Nat) (st : MS V X R), (∀ e ∈ l, e < st.next) → SN st → SN (l.foldl schedule st)
  | [], _, _, h => h
  | e :: l, st, hl, h => by
    have h1 := (schedule_same st e).1
    refine foldl_schedule_sn l (schedule st e) (fun x hx => by rw [h1]; exact hl x (List.mem_cons_of_mem _ hx)) (fun x hx => ?_)
    rw [h1]
    unfold schedule at hx
    split at hx
    · exact h x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · simp at hx; subst hx; exact hl x (by simp)

theorem affected_lt (st : MS V X R) (x : Sig) : ∀ e ∈ affected st x, e < st.next := by
  intro e he; unfold affected at he; exact List.mem_range.mp (List.mem_filter.mp he).1

theorem ensureBatch_sn {st : MS V X R} (h : SN st) : SN (ensureBatch st) := by
  unfold ensureBatch; split <;> exact h

theorem wr_sn {st : MS V X R} (h : SN st) (i : Nat) (v : V) : SN (wr g false st i v) := by
  unfold wr
  split
  · exact h
  split
  · exact h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact foldl_schedule_sn _ _ (affected_lt _ _) (ensureBatch_sn h)

theorem drainD_sn {st : MS V X R} (h : SN st) : SN (drainD g st) := by
  have : ∀ (ws : List (Nat × V)) (st : MS V X R), SN st → SN (wrList g ws st) := by
    intro ws
    induction ws with
    | nil => intro st h; exact h
    | cons p ws ih => intro st h; exact ih _ (wr_sn g h p.1 p.2)
  exact this _ _ h

theorem asgE_sn {st : MS V X R} (h : SN st) (d : Nat) (v : V) : SN (asgE g d v st) := by
  unfold asgE
  refine drainD_sn g ?_
  dsimp only
  split
  · exact h
  · exact foldl_schedule_sn _ _ (fun e he => affected_lt _ _ e (List.mem_filter.mp he).1)
      (ensureBatch_sn (st := { st with d := assignStep g.x (upd g.x d st.d) d v }) h)

end sched

/-! ### The theorem -/

section once
variable {V X R J : Type} [Inhabited V] [DecidableEq V] (c : Cfg V X R J)

/-- Between operations: no teardown and no waiting listener writes, and every scheduled effect exists. -/
def RF (m : MS V X R) : Prop := RIC m ∧ SN m

theorem RF.ord {m : MS V X R} (h : RF m) (ht : TopInv c.g m) : Ord m :=
  ⟨fun e he => (by simp [MS.running, ht.2.1] at he), fun l hl => (by rw [ht.2.2.1] at hl; cases hl), h.2⟩

theorem rf_go (hF : NoWritesF c.g) (hg : c.g.x.Acyclic) {m : MS V X R} (ht : TopInv c.g m) (h : RF m) (n : Nat) (t : Task V X)
    (hT : TaskF t) (hp : PreF m t m) : RF (go c.g n t m) := by
  obtain ⟨n1, _, o1, _⟩ := go_oncef c.g hF hg m n t m ht.1 (h.1.nw ht.2.1) hT (OI.refl m) (h.ord c ht) hp
  exact ⟨⟨n1.1, n1.2.2⟩, o1.sched⟩

theorem rf_pres (hF : NoWritesF c.g) (hg : c.g.x.Acyclic) : Pres c (RF : MS V X R → Prop) := by
  have hC := hF.flat
  refine ⟨fun vals => ⟨mreach_ric (progless c.g) hC hg (.init vals), fun x hx => by cases hx⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m ht h i v
    refine ⟨⟨by rw [wr_lw]; exact h.1.1, fun e r hr => h.1.2 e r ?_⟩, wr_sn c.g h.2 i v⟩
    rw [← (write_runs_nothing c.g false m i v).2.1]; exact hr
  · intro m ht h d v
    refine ⟨?_, asgE_sn c.g h.2 d v⟩
    unfold asgE
    refine drainD_ric c.g _ (fun e r hr => h.1.2 e r ?_)
    dsimp only at hr
    split at hr
    · exact hr
    · rw [markRun_effs, ensureBatch_effs] at hr; exact hr
  · intro m ht h s
    have k1 : StepC m (readE c.g false s m).1 := readE_stepC (progless c.g) hC hg ht.1 (h.1.nw ht.2.1) false s
    exact ⟨⟨k1.nw.1, k1.nw.2.2⟩, drainD_sn c.g (st := { m with d := (get c.g.x s m.d).1 }) h.2⟩
  · intro m h
    obtain ⟨b, hb, _⟩ := ensureBatch_eq m
    rw [hb]; exact ⟨h.1, h.2⟩
  · intro m ht h t htk
    have k := rf_go c hF hg ht h c.fuel t (by rcases htk with ⟨k, h⟩ | ⟨k, h⟩ <;> subst h <;> trivial)
      (by rcases htk with ⟨k, h⟩ | ⟨k, h⟩ <;> subst h <;> trivial)
    have hn : ∀ {m : MS V X R}, RF m → RF (norm m) := by
      intro m hm; unfold norm; split
      · exact hm
      · obtain ⟨b, hb, _⟩ := ensureBatch_eq m; rw [hb]; exact hm
    unfold endOp
    refine hn ?_
    split
    · split
      · exact ⟨k.1, fun x hx => by cases hx⟩
      · exact ⟨k.1, k.2⟩
    · exact ⟨k.1, k.2⟩
  · intro m ht h
    have k := rf_go c hF hg ht h c.fuel .flush trivial trivial
    refine ⟨ric_settle k.1, ?_⟩
    unfold settle; split
    · exact fun x hx => by cases hx
    · exact k.2

/-- **The effects of a batch run at most once unless an effect writes** (req reactivity.inv.batching).
  When no function, teardown or abort listener of an effect writes, a flush of any state that the host
  reaches starts at most one run of each effect. The effects may create effects of any kind at any
  depth, and may call `flushSync()`. With `flushNow_once`, `sched_visited` and `clean_values`: every
  scheduled effect has its turn, and has then read the final values. -/
theorem flushNow_at_most_once (hF : NoWritesF c.g) (hg : c.g.x.Acyclic) (hsv : c.g.server = false) {w : W V X R J} (h : Reach c w) :
    ∃ l, (flushNow c w).1.m.ev = w.m.ev ++ l ∧ ∀ x, starts x l ≤ 1 := by
  have ht := (reach_inv c hg hsv h).1.top
  have hr : RF w.m := reach_pres c (rf_pres c hF hg) hg hsv h
  unfold flushNow
  split
  · show ∃ l, (settle (go c.g c.fuel .flush w.m)).ev = _ ∧ _
    have es : (settle (go c.g c.fuel .flush w.m)).ev = (go c.g c.fuel .flush w.m).ev := by unfold settle; split <;> rfl
    rw [es]
    obtain ⟨_, o, _⟩ := go_oncef c.g hF hg w.m c.fuel .flush w.m ht.1 (hr.1.nw ht.2.1) trivial (OI.refl w.m) (hr.ord c ht) trivial
    obtain ⟨l, hl⟩ := o.pre
    refine ⟨l, hl.symm, fun x => ?_⟩
    have := o.le x
    unfold cnt at this; rw [← hl, List.drop_left] at this; exact this
  · exact ⟨[], by simp, fun _ => Nat.zero_le _⟩

end once

end SvelteReactivity.Pkg07Reactivity01
