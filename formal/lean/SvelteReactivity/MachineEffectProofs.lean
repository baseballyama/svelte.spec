/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-ext): the invariants of the machine of
  `MachineEffects.lean`, re-proved over the dynamic effect tree, nested flushes, abort signals,
  several batches, writable deriveds, untracked reads and exceptions.

  Clause references: sec-reactivity-invariant-no-lost-updates, sec-flushbatch, sec-processbatch,
  sec-runeffect, sec-updatereaction, sec-createeffect, sec-destroyeffect,
  sec-destroyeffectchildren, sec-reactivity-abort-runs, sec-markreactions, sec-internalset,
  sec-isdirty, sec-reactivity-server, sec-effect-tracking.
-/
import SvelteReactivity.MachineEffects
import SvelteReactivity.MachineDerivedProofs

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XM

open SvelteReactivity

variable {V X R : Type}

section derived
variable [Inhabited V] [DecidableEq V]

/-- `freshB` decides `fresh` (sec-isdirty). -/
theorem freshB_iff (st : DS V X R) : ∀ s, freshB st s = true ↔ fresh st s
  | .src _ => by rw [freshB, fresh]; simp
  | .der j => by
    rw [freshB, fresh_der]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun d hd => ?_⟩
      obtain ⟨hv, hm⟩ := h3 d hd
      refine ⟨hv, fun m hs => ?_⟩
      revert hm; rw [hs]; intro hm
      simp only at hm
      split at hm
      · rename_i hmj; exact ⟨hmj, (freshB_iff st (.der m)).1 hm⟩
      · cases hm
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun d hd => ?_⟩
      obtain ⟨hv, hm⟩ := h3 d hd
      refine ⟨hv, ?_⟩
      cases hs : d.sig with
      | src _ => rfl
      | der m =>
        obtain ⟨hmj, hfm⟩ := hm m hs
        simp only [hmj, ↓reduceDIte]
        exact (freshB_iff st (.der m)).2 hfm
termination_by s => sigRank s
decreasing_by all_goals simp [sigRank]; omega

/-- **What a change does not reach stays up to date** (sec-markreactions, in closed form). If a
  state differs from another only in the source or derived `x` (the dependencies being the same),
  every up-to-date signal that does not reach `x` through its recorded dependencies stays up to
  date and keeps its version. -/
theorem fresh_keep {st st' : DS V X R} (x : Sig) (hdeps : st'.deps = st.deps)
    (hsv : ∀ i, Sig.src i ≠ x → st'.sver i = st.sver i)
    (hder : ∀ m, Sig.der m ≠ x → st'.dval m = st.dval m ∧ st'.dver m = st.dver m ∧ st'.force m = st.force m) :
    ∀ s, fresh st s → reachB st x s = false → fresh st' s ∧ st'.curVer s = st.curVer s
  | .src i, _, hr => by
    have : Sig.src i ≠ x := by rw [reachB] at hr; simpa using hr
    exact ⟨by rw [fresh]; trivial, by simp [DS.curVer, hsv i this]⟩
  | .der j, hf, hr => by
    rw [reachB] at hr
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false] at hr
    obtain ⟨hx, hall⟩ := hr
    have hj := hder j hx
    have hf' := hf
    rw [fresh_der] at hf'
    obtain ⟨h1, h2, h3⟩ := hf'
    refine ⟨?_, by simp [DS.curVer, hj.2.1]⟩
    rw [fresh_der, hdeps, hj.1, hj.2.2]
    refine ⟨h1, h2, fun d hd => ?_⟩
    obtain ⟨hv, hm⟩ := h3 d hd
    have hnd := hall d hd
    cases hs : d.sig with
    | src i =>
      rw [hs] at hnd hv
      have hne : Sig.src i ≠ x := by simpa using hnd
      refine ⟨by simp only [DS.curVer] at hv ⊢; rw [hsv i hne]; exact hv, fun m hm' => by cases hm'⟩
    | der m =>
      obtain ⟨hmj, hfm⟩ := hm m hs
      rw [hs] at hnd hv
      have hnr : reachB st x (.der m) = false := by simpa [hmj] using hnd
      have ih := fresh_keep x hdeps hsv hder (.der m) hfm hnr
      refine ⟨by rw [ih.2]; exact hv, fun m' he => ?_⟩
      cases he
      exact ⟨hmj, ih.1⟩
termination_by s => sigRank s
decreasing_by all_goals simp [sigRank]; omega

/-- `reachB` depends only on the dependencies. -/
theorem reachB_congr {st st' : DS V X R} (h : st'.deps = st.deps) (x : Sig) :
    ∀ s, reachB st' x s = reachB st x s
  | .src _ => by rw [reachB, reachB]
  | .der j => by
    rw [reachB, reachB, h]
    congr 1
    congr 1
    funext d
    split
    · rfl
    · split
      · rename_i m _ hmj; exact reachB_congr h x (.der m)
      · rfl
termination_by s => sigRank s
decreasing_by all_goals simp [sigRank]; omega

/-- The dependencies of an effect are up to date with their recorded versions (IsDirty of the
  effect would return false, sec-isdirty). -/
def CleanDeps (st : DS V X R) (l : List (Dep (Except X V))) : Prop :=
  ∀ dp ∈ l, st.curVer dp.sig = dp.ver ∧ fresh st dp.sig

theorem CleanDeps.frame {st st' : DS V X R} {l : List (Dep (Except X V))} (hF : Frame st st')
    (h : CleanDeps st l) : CleanDeps st' l := fun dp hdp => by
  obtain ⟨hv, hf⟩ := h dp hdp
  exact ⟨(frame_cur hF hf).2.trans hv, fresh_frame hF _ hf⟩

theorem CleanDeps.keep {st st' : DS V X R} (x : Sig) (hdeps : st'.deps = st.deps)
    (hsv : ∀ i, Sig.src i ≠ x → st'.sver i = st.sver i)
    (hder : ∀ m, Sig.der m ≠ x → st'.dval m = st.dval m ∧ st'.dver m = st.dver m ∧ st'.force m = st.force m)
    {l : List (Dep (Except X V))} (h : CleanDeps st l) (hr : ∀ dp ∈ l, reachB st x dp.sig = false) :
    CleanDeps st' l := fun dp hdp => by
  obtain ⟨hv, hf⟩ := h dp hdp
  have := fresh_keep x hdeps hsv hder dp.sig hf (hr dp hdp)
  exact ⟨this.2.trans hv, this.1⟩

end derived

section ms
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

/-! ### Well-formed states -/

/-- Whether effect `e` exists and is destroyed. -/
def MS.dead (st : MS V X R) (e : Nat) : Bool :=
  match st.effs e with
  | some r => r.dead
  | none => false

/-- The well-formed states: the sources and deriveds are reachable (`DReach`, so they satisfy the
  invariant of `MachineDerivedProofs.lean`), every effect has a number below `next`, every write
  is recorded with a batch that exists or existed, and on the server no effect exists. -/
def Good (st : MS V X R) : Prop :=
  DReach g.x st.d ∧ (∀ e, (st.effs e).isSome = true → e < st.next) ∧ (∀ b ∈ st.bws, b.1 ≤ st.bid) ∧
    (g.server = true → ∀ e, st.effs e = none)

/-- Effect records persist; a destroyed effect stays destroyed; its template does not change. -/
def EffMono (st st' : MS V X R) : Prop :=
  ∀ e r, st.effs e = some r → ∃ r', st'.effs e = some r' ∧ r'.t = r.t ∧ (r.dead = true → r'.dead = true)

theorem EffMono.refl (st : MS V X R) : EffMono st st := fun _ r h => ⟨r, h, rfl, id⟩

theorem EffMono.trans {a b c : MS V X R} (h1 : EffMono a b) (h2 : EffMono b c) : EffMono a c := by
  intro e r h
  obtain ⟨r1, h1', t1, d1⟩ := h1 e r h
  obtain ⟨r2, h2', t2, d2⟩ := h2 e r1 h1'
  exact ⟨r2, h2', t2.trans t1, fun hd => d2 (d1 hd)⟩

theorem EffMono.dead {a b : MS V X R} (h : EffMono a b) {e : Nat} (hd : a.dead e = true) : b.dead e = true := by
  unfold MS.dead at hd ⊢
  cases ha : a.effs e with
  | none => rw [ha] at hd; cases hd
  | some r =>
    rw [ha] at hd
    obtain ⟨r', h', _, hdd⟩ := h e r ha
    rw [h']; exact hdd hd

theorem live_dead {st : MS V X R} {e : Nat} (h : st.live e = true) : st.dead e = false := by
  unfold MS.live at h; unfold MS.dead
  cases he : st.effs e with
  | none => simp [he] at h
  | some r => simp [he] at h; simp [h]

/-- IsDirty of an effect is false exactly when its status is clean, it has run, and its
  dependencies are up to date with the recorded versions (sec-isdirty). -/
theorem dirtyB_false_iff {st : MS V X R} {e : Nat} {r : ER V X} (h : st.effs e = some r) :
    st.dirtyB e = false ↔ r.forced = false ∧ r.ran = true ∧ CleanDeps st.d r.deps := by
  unfold MS.dirtyB
  rw [h]
  cases hf : r.forced <;> cases hr : r.ran <;> simp [CleanDeps, List.all_eq_true, freshB_iff, hf, hr]

theorem dirtyB_none {st : MS V X R} {e : Nat} (h : st.effs e = none) : st.dirtyB e = false := by
  unfold MS.dirtyB; rw [h]

/-- A step that keeps the effects and is a frame of the deriveds makes no effect dirty. -/
theorem dirtyB_frame {st st' : MS V X R} (he : st'.effs = st.effs) (hF : Frame st.d st'.d) (e : Nat)
    (h : st'.dirtyB e = true) : st.dirtyB e = true := by
  cases hr : st.effs e with
  | none =>
    have : st'.effs e = none := by rw [he]; exact hr
    rw [dirtyB_none this] at h; cases h
  | some r =>
    cases hc : st.dirtyB e
    · rw [dirtyB_false_iff hr] at hc
      have hr' : st'.effs e = some r := by rw [he]; exact hr
      have := (dirtyB_false_iff hr').2 ⟨hc.1, hc.2.1, hc.2.2.frame hF⟩
      rw [this] at h; cases h
    · rfl

/-- Records of effects updated without changing what IsDirty reads. -/
theorem dirtyB_oset {st st' : MS V X R} {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (he : st'.effs = oset st.effs a r') (hdd : st'.d = st.d)
    (hf : r'.forced = r.forced) (hr : r'.ran = r.ran) (hd : r'.deps = r.deps) (e : Nat) :
    st'.dirtyB e = st.dirtyB e := by
  unfold MS.dirtyB
  rw [he, hdd]
  simp only [oset]
  by_cases h : e = a
  · subst h; simp [ha, hf, hr, hd]
  · simp [h]

theorem live_oset {st st' : MS V X R} {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (he : st'.effs = oset st.effs a r') (hd : r'.dead = r.dead) (e : Nat) :
    st'.live e = st.live e := by
  unfold MS.live
  rw [he]
  simp only [oset]
  by_cases h : e = a
  · subst h; simp [ha, hd]
  · simp [h]

theorem effMono_oset {st : MS V X R} {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (ht : r'.t = r.t) (hd : r.dead = true → r'.dead = true) :
    EffMono st { st with effs := oset st.effs a r' } := by
  intro e q hq
  by_cases h : e = a
  · subst h; rw [ha] at hq; cases hq
    exact ⟨r', by simp [oset], ht, hd⟩
  · exact ⟨q, by simp [oset, h, hq], rfl, id⟩

/-- The effects that are waiting to be visited: scheduled, in a round in progress, or held by a
  dropped batch. -/
def Pending (st : MS V X R) (e : Nat) : Prop :=
  e ∈ st.sched ∨ (∃ f ∈ st.frames, e ∈ f) ∨ e ∈ st.held

/-- **The invariant of no lost updates** (req reactivity.inv.no-lost-updates), during a flush:
  unless an exception propagates, every live effect that is not running, is not in `E` (the effect
  that is about to run), and is dirty, is waiting to be visited. -/
def GI (E : List Nat) (st : MS V X R) : Prop :=
  st.exc = false → ∀ e, e ∉ E → st.live e = true → st.running e = false → st.dirtyB e = true → Pending st e

/-- What the elementary operations guarantee. -/
structure Keep (st st' : MS V X R) : Prop where
  good : Good g st'
  sched : ∀ e ∈ st.sched, e ∈ st'.sched
  frames : st'.frames = st.frames
  held : st'.held = st.held
  stk : st'.stk.map Fr.e = st.stk.map Fr.e
  exc : st'.exc = st.exc
  live : ∀ e, st'.live e = true → st.live e = true
  dirty : ∀ e, st'.live e = true → st'.running e = false → st'.dirtyB e = true → st.dirtyB e = true ∨ e ∈ st'.sched
  ev : ∃ t, st'.ev = st.ev ++ t ∧ (∀ a, MEv.abort a ∈ t → a.reason = g.x.stale) ∧ (∀ e n, MEv.start e n ∉ t)
  effs : EffMono st st'
  count : st'.count = st.count
  bid : st.bid ≤ st'.bid
  next : st'.next = st.next

theorem Keep.refl {st : MS V X R} (hs : Good g st) : Keep g st st :=
  ⟨hs, fun _ h => h, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => .inl h, ⟨[], by simp, by simp, by simp⟩,
   EffMono.refl st, rfl, Nat.le_refl _, rfl⟩

theorem running_of_stk {st st' : MS V X R} (h : st'.stk.map Fr.e = st.stk.map Fr.e) (e : Nat) :
    st'.running e = st.running e := by
  have k : ∀ l : List (Fr V X), (l.any fun f => decide (f.e = e)) = ((l.map Fr.e).any fun x => decide (x = e)) := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp [List.any_cons, ih]
  unfold MS.running; rw [k, k, h]

theorem Keep.trans {a b c : MS V X R} (h1 : Keep g a b) (h2 : Keep g b c) : Keep g a c := by
  refine ⟨h2.good, fun e h => h2.sched e (h1.sched e h), h2.frames.trans h1.frames, h2.held.trans h1.held,
    h2.stk.trans h1.stk, h2.exc.trans h1.exc, fun e h => h1.live e (h2.live e h), fun e hl hr hd => ?_, ?_,
    h1.effs.trans h2.effs, h2.count.trans h1.count, Nat.le_trans h1.bid h2.bid, h2.next.trans h1.next⟩
  · rcases h2.dirty e hl hr hd with h | h
    · rcases h1.dirty e (h2.live e hl) (by rw [← running_of_stk h2.stk]; exact hr) h with h' | h'
      · exact .inl h'
      · exact .inr (h2.sched e h')
    · exact .inr h
  · obtain ⟨t1, e1, a1, s1⟩ := h1.ev
    obtain ⟨t2, e2, a2, s2⟩ := h2.ev
    refine ⟨t1 ++ t2, by rw [e2, e1, List.append_assoc], fun x hx => ?_, fun e n hx => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact a1 x hx
      · exact a2 x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact s1 e n hx
      · exact s2 e n hx

theorem Keep.gi {st st' : MS V X R} {E : List Nat} (hk : Keep g st st') (h : GI E st) : GI E st' := by
  intro hx e hE hl hr hd
  rw [hk.exc] at hx
  rcases hk.dirty e hl hr hd with h' | h'
  · rw [running_of_stk hk.stk] at hr
    rcases h hx e hE (hk.live e hl) hr h' with h1 | h1 | h1
    · exact .inl (hk.sched e h1)
    · exact .inr (.inl (by rw [hk.frames]; exact h1))
    · exact .inr (.inr (by rw [hk.held]; exact h1))
  · exact .inl h'

/-! ### Elementary operations -/

theorem schedule_eq (st : MS V X R) (e : Nat) :
    ∃ l, schedule st e = { st with sched := st.sched ++ l } ∧ e ∈ st.sched ++ l := by
  unfold schedule
  split
  · rename_i h; exact ⟨[], by cases st; simp, by simpa using h⟩
  · exact ⟨[e], rfl, by simp⟩

theorem foldl_schedule_eq (l : List Nat) : ∀ (st : MS V X R),
    ∃ l', l.foldl schedule st = { st with sched := st.sched ++ l' } ∧ ∀ e ∈ l, e ∈ st.sched ++ l' := by
  induction l with
  | nil => intro st; exact ⟨[], by cases st; simp, by simp⟩
  | cons a l ih =>
    intro st
    obtain ⟨l1, e1, m1⟩ := schedule_eq st a
    obtain ⟨l2, e2, m2⟩ := ih (schedule st a)
    refine ⟨l1 ++ l2, ?_, fun e he => ?_⟩
    · simp only [List.foldl_cons]; rw [e2, e1]; simp
    · rcases List.mem_cons.mp he with he | he
      · subst he; simp only [List.mem_append] at m1 ⊢; rcases m1 with h | h <;> simp [h]
      · have := m2 e he; rw [e1] at this; simp only [List.mem_append] at this ⊢
        rcases this with (h | h) | h <;> simp [h]

theorem markAll_eq (st : MS V X R) (x : Sig) :
    ∃ l', markAll st x = { st with sched := st.sched ++ l' } ∧ ∀ e ∈ affected st x, e ∈ st.sched ++ l' :=
  foldl_schedule_eq _ st

/-- MarkReactions of a write of the run in progress schedules every invalidated effect but the
  running one (step 1.a of sec-markreactions). -/
theorem markRun_eq (st : MS V X R) (x : Sig) :
    ∃ l', markRun st x = { st with sched := st.sched ++ l' } ∧
      ∀ e ∈ affected st x, st.running e = false → e ∈ st.sched ++ l' := by
  obtain ⟨l', h, hm⟩ := foldl_schedule_eq ((affected st x).filter (fun e => topEff st != some e)) st
  refine ⟨l', h, fun e he hr => hm e (List.mem_filter.mpr ⟨he, ?_⟩)⟩
  unfold topEff
  unfold MS.running at hr
  cases hs : st.stk with
  | nil => simp
  | cons f fs => rw [hs] at hr; simp at hr; simp [hr.1]

theorem mem_affected {st : MS V X R} {x : Sig} {e : Nat} {r : ER V X} (he : st.effs e = some r)
    (hn : e < st.next) (hd : r.dead = false) {dp : Dep (Except X V)} (hdp : dp ∈ r.deps)
    (hr : reachB st.d x dp.sig = true) : e ∈ affected st x := by
  unfold affected
  simp only [List.mem_filter, List.mem_range]
  refine ⟨hn, ?_⟩
  rw [he]
  simp only [hd, Bool.not_false, Bool.true_and, List.any_eq_true]
  exact ⟨dp, hdp, hr⟩

theorem ensureBatch_eq (st : MS V X R) :
    ∃ b, ensureBatch st = { st with bopen := true, bid := b } ∧ st.bid ≤ b := by
  unfold ensureBatch
  split
  · rename_i h; exact ⟨st.bid, by cases st; simp_all, Nat.le_refl _⟩
  · exact ⟨st.bid + 1, rfl, Nat.le_succ _⟩

theorem addWrite_eq (st : MS V X R) (i : Nat) :
    ∃ stk', addWrite st i = { st with stk := stk' } ∧ stk'.map Fr.e = st.stk.map Fr.e := by
  unfold addWrite
  split
  · rename_i h; exact ⟨st.stk, by cases st; simp_all, rfl⟩
  · rename_i f fs h; exact ⟨_, rfl, by simp [h]⟩

/-- The state after a Set that changes source `i`, recorded with batch `b`. -/
def wrSt (st : MS V X R) (i : Nat) (v : V) (b : Nat) (l' : List Nat) (stk' : List (Fr V X)) : MS V X R :=
  { st with d := setS g.x i v st.d, bws := st.bws ++ [(b, i, v)], bid := b, bopen := true, sched := st.sched ++ l', stk := stk' }

/-- The three cases of a Set made by the machine (sec-internalset): no change; on the server, the
  change only; otherwise the change, recorded with the current batch, with every live effect whose
  dependencies reach the source scheduled (MarkReactions), except the running effect when its own
  function writes. -/
theorem wr_cases (inRun : Bool) (st : MS V X R) (i : Nat) (v : V) :
    wr g inRun st i v = st ∨
    (g.server = true ∧ wr g inRun st i v = { st with d := setS g.x i v st.d }) ∨
    ∃ l' stk' b, wr g inRun st i v = wrSt g st i v b l' stk' ∧ stk'.map Fr.e = st.stk.map Fr.e ∧ st.bid ≤ b ∧
      (∀ e r, st.effs e = some r → e < st.next → st.running e = false → r.dead = false → ∀ dp ∈ r.deps,
        reachB st.d (.src i) dp.sig = true → e ∈ st.sched ++ l') := by
  unfold wr
  split
  · exact .inl rfl
  split
  · rename_i h; exact .inr (.inl ⟨h, rfl⟩)
  right; right
  obtain ⟨b, hb, hle⟩ := ensureBatch_eq st
  simp only [hb]
  let S : MS V X R :=
    { st with bopen := true, bid := b, d := setS g.x i v st.d, bws := st.bws ++ [(b, i, v)] }
  have hmem : ∀ e r, st.effs e = some r → e < st.next → r.dead = false → ∀ dp ∈ r.deps,
      reachB st.d (.src i) dp.sig = true → e ∈ affected S (.src i) := by
    intro e r he hn hd dp hdp hr
    refine mem_affected (r := r) (x := .src i) (st := S) he hn hd hdp ?_
    show reachB (setS g.x i v st.d) (.src i) dp.sig = true
    rw [reachB_congr (st := st.d) (by unfold setS; split <;> rfl)]
    exact hr
  split
  · obtain ⟨l', e', hm⟩ := markRun_eq S (.src i)
    obtain ⟨stk', e2, hs⟩ := addWrite_eq ({ S with sched := S.sched ++ l' } : MS V X R) i
    exact ⟨l', stk', b, by show addWrite (markRun S (.src i)) i = _; rw [e', e2]; rfl, hs, hle,
      fun e r he hn hrn hd dp hdp hr => hm e (hmem e r he hn hd dp hdp hr) hrn⟩
  · obtain ⟨l', e', hm⟩ := markAll_eq S (.src i)
    exact ⟨l', st.stk, b, by show markAll S (.src i) = _; rw [e']; rfl, rfl, hle,
      fun e r he hn _ hd dp hdp hr => hm e (hmem e r he hn hd dp hdp hr)⟩

/-- A change of `x` makes dirty only the effects whose dependencies reach `x`. -/
theorem dirty_change {st st' : MS V X R} (x : Sig) (he : st'.effs = st.effs) (hdeps : st'.d.deps = st.d.deps)
    (hsv : ∀ i, Sig.src i ≠ x → st'.d.sver i = st.d.sver i)
    (hder : ∀ m, Sig.der m ≠ x → st'.d.dval m = st.d.dval m ∧ st'.d.dver m = st.d.dver m ∧
      st'.d.force m = st.d.force m) (e : Nat) (h : st'.dirtyB e = true) :
    st.dirtyB e = true ∨ ∃ r, st.effs e = some r ∧ ∃ dp ∈ r.deps, reachB st.d x dp.sig = true := by
  cases hr : st.effs e with
  | none =>
    have : st'.effs e = none := by rw [he]; exact hr
    rw [dirtyB_none this] at h; cases h
  | some r =>
    cases hc : st.dirtyB e
    · rw [dirtyB_false_iff hr] at hc
      by_cases hx : ∃ dp ∈ r.deps, reachB st.d x dp.sig = true
      · exact .inr ⟨r, rfl, hx⟩
      · exfalso
        have hn : ∀ dp ∈ r.deps, reachB st.d x dp.sig = false := by
          intro dp hdp
          cases hq : reachB st.d x dp.sig
          · rfl
          · exact absurd ⟨dp, hdp, hq⟩ hx
        have hr' : st'.effs e = some r := by rw [he]; exact hr
        have := (dirtyB_false_iff hr').2 ⟨hc.1, hc.2.1, hc.2.2.keep x hdeps hsv hder hn⟩
        rw [this] at h; cases h
    · exact .inl rfl

theorem setS_fields (i : Nat) (v : V) (st : DS V X R) :
    (setS g.x i v st).deps = st.deps ∧ (∀ i', Sig.src i' ≠ .src i → (setS g.x i v st).sver i' = st.sver i') ∧
    (∀ m, (setS g.x i v st).dval m = st.dval m ∧ (setS g.x i v st).dver m = st.dver m ∧
      (setS g.x i v st).force m = st.force m) := by
  unfold setS
  split
  · exact ⟨rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨rfl, fun i' hi => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    have : i' ≠ i := fun h => hi (by rw [h])
    simp [fset, this]

theorem live_eq {st st' : MS V X R} (h : st'.effs = st.effs) (e : Nat) : st'.live e = st.live e := by
  unfold MS.live; rw [h]

/-- **Set** (sec-set, sec-internalset) is an elementary operation: it schedules every live effect
  that the change makes dirty (req reactivity.set.schedules). -/
theorem wr_keep {st : MS V X R} (hs : Good g st) (inRun : Bool) (i : Nat) (v : V) :
    Keep g st (wr g inRun st i v) := by
  rcases wr_cases g inRun st i v with h | ⟨hsv, h⟩ | ⟨l', stk', b, h, hstk, hle, hmem⟩ <;> rw [h]
  · exact Keep.refl g hs
  · refine ⟨⟨DReach.set i v hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, fun _ h => h, rfl, rfl, rfl, rfl,
      fun _ h => h, fun e hl _ _ => ?_, ⟨[], by simp, by simp, by simp⟩, EffMono.refl st, rfl, Nat.le_refl _, rfl⟩
    exfalso
    have : st.effs e = none := hs.2.2.2 hsv e
    unfold MS.live at hl; simp [this] at hl
  · obtain ⟨hdeps, hsv', hder⟩ := setS_fields g i v st.d
    refine ⟨⟨DReach.set i v hs.1, hs.2.1, fun x hx => ?_, fun hsr => hs.2.2.2 hsr⟩,
      fun e h => by simp [wrSt, h], rfl, rfl, hstk, rfl, fun e h => h, fun e hl hrn hd => ?_,
      ⟨[], by simp [wrSt], by simp, by simp⟩, EffMono.refl st, rfl, hle, rfl⟩
    · simp only [wrSt, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact Nat.le_trans (hs.2.2.1 x hx) hle
      · rw [hx]; exact Nat.le_refl _
    · rcases dirty_change (st := st) (st' := wrSt g st i v b l' stk') (.src i) rfl hdeps hsv' (fun m _ => hder m) e hd
        with h1 | ⟨r, hr, dp, hdp, hre⟩
      · exact .inl h1
      · refine .inr (hmem e r hr (hs.2.1 e (by simp [hr])) (by rw [← hrn]; exact (running_of_stk (st := st) (st' := wrSt g st i v b l' stk') hstk e).symm) ?_ dp hdp hre)
        have := hl; unfold MS.live at this; simp only [wrSt] at this; rw [hr] at this; simpa using this

theorem wrList_keep (ws : List (Nat × V)) : ∀ {st : MS V X R}, Good g st →
    Keep g st (wrList g ws st) := by
  induction ws with
  | nil => intro st hs; exact Keep.refl g hs
  | cons p ws ih =>
    intro st hs
    have h1 := wr_keep g hs false p.1 p.2
    exact h1.trans g (ih h1.good)

/-- A step of the deriveds that is a frame (UpdateDerived, the queue of listener writes emptied). -/
theorem keep_dframe {st : MS V X R} (hs : Good g st) (d' : DS V X R) (hr : DReach g.x d') (hF : Frame st.d d') :
    Keep g st { st with d := d' } :=
  ⟨⟨hr, hs.2.1, hs.2.2.1, hs.2.2.2⟩, fun _ h => h, rfl, rfl, rfl, rfl, fun _ h => h,
   fun e _ _ hd => .inl (dirtyB_frame (st := st) (st' := { st with d := d' }) rfl hF e hd),
   ⟨[], by simp, by simp, by simp⟩, EffMono.refl st, rfl,
   Nat.le_refl _, rfl⟩

theorem frame_lw (d : DS V X R) : Frame d { d with lw := [] } := ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The writes of abort listeners of deriveds are Sets made with ActiveReaction null
  (req reactivity.abort.listener-writes). -/
theorem drainD_keep {st : MS V X R} (hs : Good g st) : Keep g st (drainD g st) := by
  unfold drainD
  have h1 := keep_dframe g hs { st.d with lw := [] } (DReach.drain hs.1) (frame_lw st.d)
  exact h1.trans g (wrList_keep g _ h1.good)

/-- A change of the records of the runs in progress that keeps their effects. -/
theorem keep_stk {st : MS V X R} (hs : Good g st) (stk' : List (Fr V X)) (h : stk'.map Fr.e = st.stk.map Fr.e) :
    Keep g st { st with stk := stk' } :=
  ⟨hs, fun _ h => h, rfl, rfl, h, rfl, fun _ h => h, fun _ _ _ h => .inl h, ⟨[], by simp, by simp, by simp⟩,
   EffMono.refl st, rfl, Nat.le_refl _, rfl⟩

theorem recordTop_keep {st : MS V X R} (hs : Good g st) (s : Sig) (ver : Nat) (x : Except X V) :
    Keep g st (recordTop st s ver x) := by
  unfold recordTop
  split
  · exact Keep.refl g hs
  · rename_i f fs h; exact keep_stk g hs _ (by simp [h])

theorem setRq_keep {st : MS V X R} (hs : Good g st) : Keep g st (setRq st) := by
  unfold setRq
  split
  · exact Keep.refl g hs
  · rename_i f fs h; exact keep_stk g hs _ (by simp [h])

/-- A change of the record of an effect that keeps what IsDirty reads, with events appended. -/
theorem keep_oset {st : MS V X R} (hs : Good g st) {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (hf : r'.forced = r.forced) (hr : r'.ran = r.ran) (hd : r'.deps = r.deps) (hdd : r'.dead = r.dead)
    (ht : r'.t = r.t) (t : List (MEv R)) (hab : ∀ x, MEv.abort x ∈ t → x.reason = g.x.stale)
    (hst : ∀ e n, MEv.start e n ∉ t) :
    Keep g st { st with effs := oset st.effs a r', ev := st.ev ++ t } := by
  refine ⟨⟨hs.1, fun e he => ?_, hs.2.2.1, fun hsv e => ?_⟩, fun _ h => h, rfl, rfl, rfl, rfl,
    fun e h => ?_, fun e _ _ h => .inl ?_, ⟨t, rfl, hab, hst⟩, ?_, rfl, Nat.le_refl _, rfl⟩
  · simp only [oset] at he
    split at he
    · rename_i h; subst h; exact hs.2.1 _ (by simp [ha])
    · exact hs.2.1 e he
  · have := hs.2.2.2 hsv a; rw [ha] at this; cases this
  · rw [← live_oset (st := st) (st' := { st with effs := oset st.effs a r', ev := st.ev ++ t }) ha rfl hdd e]
    exact h
  · rw [← dirtyB_oset (st := st) (st' := { st with effs := oset st.effs a r', ev := st.ev ++ t }) ha rfl rfl hf hr hd e]
    exact h
  · intro e q hq
    by_cases h : e = a
    · subst h; rw [ha] at hq; cases hq
      exact ⟨r', by simp [oset], ht, fun h => by rw [hdd]; exact h⟩
    · exact ⟨q, by simp [oset, h, hq], rfl, id⟩

theorem keep_oset' {st : MS V X R} (hs : Good g st) {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (hf : r'.forced = r.forced) (hr : r'.ran = r.ran) (hd : r'.deps = r.deps) (hdd : r'.dead = r.dead)
    (ht : r'.t = r.t) : Keep g st { st with effs := oset st.effs a r' } := by
  have := keep_oset g hs ha hf hr hd hdd ht [] (by simp) (by simp)
  simpa using this

theorem clearKids_keep {st : MS V X R} (hs : Good g st) (e : Nat) : Keep g st (clearKids e st) := by
  unfold clearKids
  split
  · rename_i r h; exact keep_oset' g hs h rfl rfl rfl rfl rfl
  · exact Keep.refl g hs

theorem detach_keep {st : MS V X R} (hs : Good g st) (e : Nat) : Keep g st (detach e st) := by
  unfold detach
  split
  · rename_i r h; exact keep_oset' g hs h rfl rfl rfl rfl rfl
  · exact Keep.refl g hs

/-- The abort of the controller of a run of an effect (sec-reactivity-abort-runs): the abort carries
  the stale reaction error, and the writes of the listeners are Sets made with ActiveReaction null. -/
theorem abortE_keep {st : MS V X R} (hs : Good g st) (why : Why) (e : Nat) : Keep g st (abortE g why e st) := by
  unfold abortE
  split
  · rename_i r h
    split
    · have h1 := keep_oset g hs h (r' := { r with req := false }) rfl rfl rfl rfl rfl
        [MEv.abort ⟨.eff e, r.runs - 1, why, g.x.stale⟩]
        (fun x hx => by simp at hx; rw [hx]) (fun e n hx => by simp at hx)
      exact h1.trans g (wrList_keep g _ h1.good)
    · exact Keep.refl g hs
  · exact Keep.refl g hs

/-- RunTeardown (sec-runteardown): [[Teardown]] is cleared before the teardown is called, and its
  writes are Sets made with ActiveReaction null. -/
theorem teardownE_keep {st : MS V X R} (hs : Good g st) (e : Nat) : Keep g st (teardownE g e st) := by
  unfold teardownE
  split
  · rename_i r h
    split
    · have h1 := keep_oset g hs h (r' := { r with td := none }) rfl rfl rfl rfl rfl [MEv.teardown e]
        (fun x hx => by simp at hx) (fun e n hx => by simp at hx)
      exact h1.trans g (wrList_keep g _ h1.good)
    · exact Keep.refl g hs
  · exact Keep.refl g hs

variable (hg : g.x.Acyclic)
include hg

theorem get_frame {d : DS V X R} (hd : DReach g.x d) (s : Sig) : Frame d (get g.x s d).1 := by
  cases s with
  | src i => exact Frame.refl d
  | der j => exact (upd_ok g.x hg j d (dreach_inv g.x hg hd).1).mono.frame

/-- **Get** made by the machine (sec-get) is an elementary operation: UpdateDerived makes no
  effect dirty, the read is recorded in the run in progress, and the writes of abort listeners are
  made. -/
theorem readE_keep {st : MS V X R} (hs : Good g st) (tracked : Bool) (s : Sig) :
    Keep g st (readE g tracked s st).1 := by
  unfold readE
  have h1 := keep_dframe g hs _ (DReach.get s hs.1) (get_frame g hg hs.1 s)
  have h2 : Keep g st (if tracked then recordTop { st with d := (get g.x s st.d).1 } s
      ((get g.x s st.d).1.curVer s) (get g.x s st.d).2 else { st with d := (get g.x s st.d).1 }) := by
    split
    · exact h1.trans g (recordTop_keep g h1.good _ _ _)
    · exact h1
  exact h2.trans g (drainD_keep g h2.good)

theorem assignStep_cases (d1 : DS V X R) (d : Nat) (w : V) :
    assignStep g.x d1 d w = d1 ∨ assignStep g.x d1 d w = ovr d1 d w := by
  unfold assignStep
  split
  · split
    · exact .inl rfl
    · exact .inr rfl
  · exact .inr rfl

/-- **AssignDerived** made by the machine (sec-assignderived) is an elementary operation: if the
  derived changes, every live effect whose dependencies reach it is scheduled, except the running one
  (req derived.override). -/
theorem asgE_keep {st : MS V X R} (hs : Good g st) (d : Nat) (w : V) : Keep g st (asgE g d w st) := by
  unfold asgE
  have h1 := keep_dframe g hs (upd g.x d st.d) (DReach.get (.der d) hs.1) (get_frame g hg hs.1 (.der d))
  have hR2 : DReach g.x (assignStep g.x (upd g.x d st.d) d w) := DReach.assign d w hs.1
  have hI1 := (dreach_inv g.x hg h1.good.1).1
  have h2 : Keep g st (if (assignStep g.x (upd g.x d st.d) d w).dver d = (upd g.x d st.d).dver d then
      ({ st with d := assignStep g.x (upd g.x d st.d) d w } : MS V X R)
      else markRun (ensureBatch ({ st with d := assignStep g.x (upd g.x d st.d) d w } : MS V X R)) (.der d)) := by
    split
    · rename_i heq
      rcases assignStep_cases g hg (upd g.x d st.d) d w with h | h
      · rw [h]; exact h1
      · exfalso; rw [h] at heq; simp [ovr] at heq; have := hI1.dverLe d; simp at this; omega
    · rename_i hne
      rcases assignStep_cases g hg (upd g.x d st.d) d w with h | h
      · exact absurd (by rw [h]) hne
      rw [h] at hR2 ⊢
      obtain ⟨b, hb, hle⟩ := ensureBatch_eq ({ st with d := ovr (upd g.x d st.d) d w } : MS V X R)
      rw [hb]
      obtain ⟨l', e', hm⟩ := markRun_eq
        ({ st with d := ovr (upd g.x d st.d) d w, bopen := true, bid := b } : MS V X R) (.der d)
      show Keep g st (markRun ({ st with d := ovr (upd g.x d st.d) d w, bopen := true, bid := b } : MS V X R) (.der d))
      rw [e']
      refine h1.trans g ⟨⟨hR2, hs.2.1, fun x hx => Nat.le_trans (hs.2.2.1 x hx) hle, hs.2.2.2⟩,
        fun e h => by simp [h], rfl, rfl, rfl, rfl, fun e h => h, fun e hl hrn hd => ?_,
        ⟨[], by simp, by simp, by simp⟩, EffMono.refl _, rfl, hle, rfl⟩
      have hsv : ∀ i, Sig.src i ≠ Sig.der d → (ovr (upd g.x d st.d) d w).sver i = (upd g.x d st.d).sver i :=
        fun _ _ => rfl
      have hder : ∀ m, Sig.der m ≠ Sig.der d → (ovr (upd g.x d st.d) d w).dval m = (upd g.x d st.d).dval m ∧
          (ovr (upd g.x d st.d) d w).dver m = (upd g.x d st.d).dver m ∧
          (ovr (upd g.x d st.d) d w).force m = (upd g.x d st.d).force m := by
        intro m hm
        have : m ≠ d := fun h => hm (by rw [h])
        simp [ovr, fset, this]
      rcases dirty_change (st := { st with d := upd g.x d st.d })
        (st' := { ({ st with d := ovr (upd g.x d st.d) d w, bopen := true, bid := b } : MS V X R) with
          sched := st.sched ++ l' }) (.der d) rfl rfl hsv hder e hd
        with h3 | ⟨r, hr, dp, hdp, hre⟩
      · exact .inl h3
      · have hr0 : st.effs e = some r := hr
        refine .inr (hm e (mem_affected (r := r)
          (st := ({ st with d := ovr (upd g.x d st.d) d w, bopen := true, bid := b } : MS V X R))
          hr0 (hs.2.1 e (by simp [hr0])) ?_ hdp ?_) hrn)
        · have := hl; unfold MS.live at this; simp only at this; rw [hr0] at this; simpa using this
        · show reachB (ovr (upd g.x d st.d) d w) (.der d) dp.sig = true
          rw [reachB_congr (st := upd g.x d st.d) (st' := ovr (upd g.x d st.d) d w) rfl]; exact hre
  exact h2.trans g (drainD_keep g h2.good)

/-- IsDirty of an effect (sec-isdirty) brings its derived dependencies up to date, in order, and is
  false only when every dependency is up to date with its recorded version. -/
theorem checkDepsE_ok (l : List (Dep (Except X V))) : ∀ (d : DS V X R), DReach g.x d →
    DReach g.x (checkDepsE g l d).2 ∧ Frame d (checkDepsE g l d).2 ∧
      ((checkDepsE g l d).1 = false → CleanDeps (checkDepsE g l d).2 l) := by
  induction l with
  | nil => intro d hd; exact ⟨hd, Frame.refl d, fun _ dp hdp => by cases hdp⟩
  | cons dp rest ih =>
    intro d hd
    cases hs : dp.sig with
    | src i =>
      by_cases hv : d.sver i = dp.ver
      · have e : checkDepsE g (dp :: rest) d = checkDepsE g rest d := by simp [checkDepsE, hs, hv]
        rw [e]
        obtain ⟨h1, h2, h3⟩ := ih d hd
        refine ⟨h1, h2, fun hc dp' hdp' => ?_⟩
        rcases List.mem_cons.mp hdp' with h | h
        · subst h
          refine ⟨?_, by rw [hs, fresh]; trivial⟩
          rw [hs]; simp only [DS.curVer]; rw [h2.sver]; exact hv
        · exact h3 hc dp' h
      · have e : checkDepsE g (dp :: rest) d = (true, d) := by simp [checkDepsE, hs, hv]
        rw [e]; exact ⟨hd, Frame.refl d, fun h => by cases h⟩
    | der j =>
      have hu := upd_ok g.x hg j d (dreach_inv g.x hg hd).1
      have hR : DReach g.x (upd g.x j d) := DReach.get (.der j) hd
      by_cases hv : (upd g.x j d).dver j = dp.ver
      · have e : checkDepsE g (dp :: rest) d = checkDepsE g rest (upd g.x j d) := by
          simp [checkDepsE, hs, hv]
        rw [e]
        obtain ⟨h1, h2, h3⟩ := ih _ hR
        refine ⟨h1, hu.mono.frame.trans h2, fun hc dp' hdp' => ?_⟩
        rcases List.mem_cons.mp hdp' with h | h
        · subst h
          rw [hs]
          refine ⟨?_, fresh_frame h2 _ hu.fresh⟩
          rw [(frame_cur h2 hu.fresh).2]; exact hv
        · exact h3 hc dp' h
      · have e : checkDepsE g (dp :: rest) d = (true, upd g.x j d) := by simp [checkDepsE, hs, hv]
        rw [e]; exact ⟨hR, hu.mono.frame, fun h => by cases h⟩

/-- IsDirty of an effect made by a round (sec-isdirty): an elementary operation; when it returns
  false, the effect is clean or scheduled again by a write of an abort listener. -/
theorem isDirtyE_ok {st : MS V X R} (hs : Good g st) (e : Nat) :
    Keep g st (isDirtyE g e st).2 ∧ ((isDirtyE g e st).1 = false → (isDirtyE g e st).2.live e = true →
      (isDirtyE g e st).2.running e = false → (isDirtyE g e st).2.dirtyB e = true → e ∈ (isDirtyE g e st).2.sched) := by
  unfold isDirtyE
  split
  · rename_i r hr
    split
    · exact ⟨Keep.refl g hs, fun h => by cases h⟩
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := checkDepsE_ok g hg r.deps st.d hs.1
      have k1 := keep_dframe g hs _ h1 h2
      have k2 := drainD_keep g k1.good
      refine ⟨k1.trans g k2, fun hb hl hrn hd => ?_⟩
      have hcl : ({ st with d := (checkDepsE g r.deps st.d).2 } : MS V X R).dirtyB e = false := by
        rw [dirtyB_false_iff (st := { st with d := (checkDepsE g r.deps st.d).2 }) hr]
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
        exact ⟨by simpa using hc.1, by simpa using hc.2, h3 hb⟩
      rcases k2.dirty e hl hrn hd with h | h
      · rw [hcl] at h; cases h
      · exact h
  · rename_i hr
    refine ⟨Keep.refl g hs, fun _ hl => ?_⟩
    unfold MS.live at hl; simp [hr] at hl

/-- Step 6 of DestroyEffect: the removal from the [[Children]] of the parent is an elementary
  operation. -/
theorem unlink_keep {st : MS V X R} (hs : Good g st) (e : Nat) : Keep g st (unlink e st) := by
  unfold unlink
  split
  · split
    · split
      · rename_i rp hp; exact keep_oset' g hs hp rfl rfl rfl rfl rfl
      · exact Keep.refl g hs
    · exact Keep.refl g hs
  · exact Keep.refl g hs

theorem kill_keep {st : MS V X R} (hs : Good g st) (e : Nat) : Keep g st (kill e st) := by
  unfold kill
  split
  · rename_i r ha
    refine ⟨⟨hs.1, fun x hx => ?_, hs.2.2.1, fun hsv x => ?_⟩, fun _ h => h, rfl, rfl, rfl, rfl,
      fun x h => ?_, fun x _ _ h => .inl ?_, ⟨[MEv.destroy e], rfl, by simp, by simp⟩, ?_, rfl, Nat.le_refl _, rfl⟩
    · simp only [oset] at hx
      split at hx
      · rename_i h; subst h; exact hs.2.1 _ (by simp [ha])
      · exact hs.2.1 x hx
    · have := hs.2.2.2 hsv e; rw [ha] at this; cases this
    · unfold MS.live at h ⊢
      by_cases hxe : x = e
      · subst hxe; simp [oset] at h
      · simpa [oset, hxe] using h
    · unfold MS.dirtyB at h ⊢
      by_cases hxe : x = e
      · subst hxe; simpa [oset, ha] using h
      · simpa [oset, hxe] using h
    · intro x q hq
      by_cases h : x = e
      · subst h; rw [ha] at hq; cases hq
        exact ⟨{ r with dead := true }, by simp [oset], rfl, fun _ => rfl⟩
      · exact ⟨q, by simp [oset, h, hq], rfl, id⟩
  · exact Keep.refl g hs

/-- Step 6 of DestroyEffect: an elementary operation. -/
theorem markDead_keep {st : MS V X R} (hs : Good g st) (e : Nat) : Keep g st (markDead e st) :=
  let k0 := unlink_keep g hg hs e
  k0.trans g (kill_keep g hg k0.good e)

omit hg in
/-- What every step of the machine guarantees: well-formedness; an exception keeps propagating;
  events are only appended, every abort carries the stale reaction error
  (req reactivity.abort.reason), and no run of a destroyed effect starts
  (req reactivity.effect.destroyed-not-run); effect records persist and a destroyed effect stays
  destroyed; the round counter does not decrease and does not exceed the limit by more than one (step 5.a
  of sec-processbatch checks the counter before the increment, req batch.depth-limit); batch numbers
  do not decrease; an effect is held only if it was held before (the batch is dropped only at the top
  level, `settle`). -/
structure Post (st st' : MS V X R) : Prop where
  good : Good g st'
  exc : st.exc = true → st'.exc = true
  ev : ∃ t, st'.ev = st.ev ++ t ∧ (∀ a, MEv.abort a ∈ t → a.reason = g.x.stale) ∧
    (∀ e n, MEv.start e n ∈ t → st.dead e = false)
  effs : EffMono st st'
  cnt : st.count ≤ st'.count
  lim : st.count ≤ g.limit + 1 → st'.count ≤ g.limit + 1
  bid : st.bid ≤ st'.bid
  held : ∀ e ∈ st'.held, e ∈ st.held

omit hg in
theorem Post.refl {st : MS V X R} (hs : Good g st) : Post g st st :=
  ⟨hs, id, ⟨[], by simp, by simp, by simp⟩, EffMono.refl st, Nat.le_refl _, id, Nat.le_refl _, fun _ h => h⟩

omit hg in
theorem Post.trans {a b c : MS V X R} (h1 : Post g a b) (h2 : Post g b c) : Post g a c := by
  refine ⟨h2.good, fun h => h2.exc (h1.exc h), ?_, h1.effs.trans h2.effs, Nat.le_trans h1.cnt h2.cnt,
    fun h => h2.lim (h1.lim h), Nat.le_trans h1.bid h2.bid, fun e h => h1.held e (h2.held e h)⟩
  obtain ⟨t1, e1, a1, s1⟩ := h1.ev
  obtain ⟨t2, e2, a2, s2⟩ := h2.ev
  refine ⟨t1 ++ t2, by rw [e2, e1, List.append_assoc], fun x hx => ?_, fun e n hx => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact a1 x hx
    · exact a2 x hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact s1 e n hx
    · have := s2 e n hx
      cases hd : a.dead e
      · rfl
      · rw [h1.effs.dead hd] at this; cases this

omit hg in
theorem Keep.post {st st' : MS V X R} (h : Keep g st st') : Post g st st' := by
  refine ⟨h.good, fun e => by rw [h.exc]; exact e, ?_, h.effs, by rw [h.count]; exact Nat.le_refl _,
    fun e => by rw [h.count]; exact e, h.bid, fun e he => by rw [← h.held]; exact he⟩
  obtain ⟨t, et, a, s⟩ := h.ev
  exact ⟨t, et, a, fun e n hx => absurd hx (s e n)⟩

omit hg in
theorem post_exc {st : MS V X R} (hs : Good g st) : Post g st { st with exc := true } :=
  ⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, fun _ => rfl, ⟨[], by simp, by simp, by simp⟩, EffMono.refl st,
   Nat.le_refl _, id, Nat.le_refl _, fun _ h => h⟩

omit hg in
theorem gi_exc (E : List Nat) (st : MS V X R) : GI E { st with exc := true } := fun h => by cases h

omit hg in
theorem gi_ev {E : List Nat} {st : MS V X R} (h : GI E st) (l : List (MEv R)) : GI E { st with ev := l } := h

omit hg in
theorem gi_cons {E : List Nat} {st : MS V X R} (h : GI E st) (e : Nat) : GI (e :: E) st :=
  fun hx e' he' => h hx e' (fun h' => he' (List.mem_cons_of_mem _ h'))

omit hg in
theorem gi_uncons {E : List Nat} {st : MS V X R} {e : Nat} (h : GI (e :: E) st)
    (he : st.exc = false → st.live e = true → st.running e = false → st.dirtyB e = true → Pending st e) :
    GI E st := by
  intro hx e' hE hl hr hd
  by_cases h' : e' = e
  · subst h'; exact he hx hl hr hd
  · exact h hx e' (by simp [h', hE]) hl hr hd

omit hg in
theorem live_none {st : MS V X R} {e : Nat} (h : st.effs e = none) : st.live e = false := by
  unfold MS.live; rw [h]

omit hg in
theorem live_dead' {st : MS V X R} {e : Nat} {r : ER V X} (h : st.effs e = some r) (hd : r.dead = true) :
    st.live e = false := by
  unfold MS.live; rw [h]; simp [hd]

omit hg in
theorem live_some {st : MS V X R} {e : Nat} (h : st.live e = true) : ∃ r, st.effs e = some r ∧ r.dead = false := by
  unfold MS.live at h
  cases he : st.effs e with
  | none => rw [he] at h; cases h
  | some r => rw [he] at h; exact ⟨r, rfl, by simpa using h⟩

omit hg in
theorem dirtyB_oset_ne {st st' : MS V X R} {a : Nat} {r' : ER V X} (he : st'.effs = oset st.effs a r')
    (hdd : st'.d = st.d) {e : Nat} (hne : e ≠ a) : st'.dirtyB e = st.dirtyB e := by
  unfold MS.dirtyB; rw [he, hdd]; simp [oset, hne]

omit hg in
theorem live_oset_ne {st st' : MS V X R} {a : Nat} {r' : ER V X} (he : st'.effs = oset st.effs a r')
    {e : Nat} (hne : e ≠ a) : st'.live e = st.live e := by
  unfold MS.live; rw [he]; simp [oset, hne]

omit hg in
theorem running_push {st st' : MS V X R} {f : Fr V X} (h : st'.stk = f :: st.stk) {e : Nat} (hne : f.e ≠ e) :
    st'.running e = st.running e := by
  unfold MS.running; rw [h]; simp [hne]

omit hg in
theorem pending_of {st st' : MS V X R} (h1 : ∀ e ∈ st.sched, e ∈ st'.sched) (h2 : st'.frames = st.frames)
    (h3 : ∀ e ∈ st.held, e ∈ st'.held) {e : Nat} (h : Pending st e) : Pending st' e := by
  rcases h with h | h | h
  · exact .inl (h1 e h)
  · exact .inr (.inl (by rw [h2]; exact h))
  · exact .inr (.inr (h3 e h))

omit hg in
theorem wr_effs (inRun : Bool) (st : MS V X R) (i : Nat) (v : V) : (wr g inRun st i v).effs = st.effs := by
  rcases wr_cases g inRun st i v with h | ⟨_, h⟩ | ⟨l', stk', b, h, _⟩ <;> rw [h] <;> rfl

omit hg in
theorem wrList_effs (ws : List (Nat × V)) : ∀ (st : MS V X R), (wrList g ws st).effs = st.effs := by
  induction ws with
  | nil => intro st; rfl
  | cons p ws ih => intro st; show (wrList g ws (wr g false st p.1 p.2)).effs = st.effs; rw [ih, wr_effs]

omit hg in
/-- The abort of a controller changes only the request mark of the record of the effect. -/
theorem abortE_rec (why : Why) (e : Nat) (st : MS V X R) {r : ER V X} (h : st.effs e = some r) :
    ∃ r', (abortE g why e st).effs e = some r' ∧ r'.t = r.t ∧ r'.dead = r.dead ∧ r'.forced = r.forced ∧
      r'.ran = r.ran ∧ r'.deps = r.deps ∧ r'.runs = r.runs ∧ r'.td = r.td := by
  unfold abortE
  simp only [h]
  split
  · refine ⟨{ r with req := false }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [wrList_effs]; simp [oset]
  · exact ⟨r, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Steps 5 and 6 of RunEffect and steps 1 to 5 of UpdateReaction (sec-runeffect,
  sec-updatereaction): the signal of the previous run is aborted, then the run starts. -/
theorem startRun_ok {st : MS V X R} {E : List Nat} (hs : Good g st) {e : Nat} (hl : st.live e = true)
    (hgi : GI (e :: E) st) :
    Post g st (startRun g e st) ∧ GI E (startRun g e st) ∧ (startRun g e st).frames = st.frames ∧
      (startRun g e st).stk.map Fr.e = e :: st.stk.map Fr.e ∧ (startRun g e st).exc = st.exc := by
  have k1 := abortE_keep g hs .rerun e
  have g1 := k1.gi g hgi
  obtain ⟨r0, hr0, hd0⟩ := live_some hl
  obtain ⟨r1, hr1, _, hdd1, _⟩ := abortE_rec g .rerun e st hr0
  have hd1 : r1.dead = false := by rw [hdd1]; exact hd0
  generalize hS1 : abortE g .rerun e st = S1 at k1 g1 hr1
  unfold startRun
  rw [hS1]
  simp only [hr1]
  have hne : ∀ x, (st.effs x).isSome = true → x < st.next := hs.2.1
  have hlt : e < S1.next := k1.good.2.1 e (by simp [hr1])
  obtain ⟨t1, et1, at1, st1⟩ := k1.ev
  refine ⟨⟨⟨k1.good.1, fun x hx => ?_, k1.good.2.2.1, fun hsv x => ?_⟩, fun h => by simpa [k1.exc] using h,
    ⟨t1 ++ [MEv.start e r1.runs], by simp [et1], fun a ha => ?_, fun x n hx => ?_⟩, ?_, by simp [k1.count],
    fun h => by simpa [k1.count] using h, k1.bid, fun x h => by rw [← k1.held]; exact h⟩, ?_, k1.frames, by simp [k1.stk], k1.exc⟩
  · simp only [oset] at hx
    split at hx
    · rename_i h; subst h; exact hlt
    · exact k1.good.2.1 x hx
  · have := k1.good.2.2.2 hsv e; rw [hr1] at this; cases this
  · rcases List.mem_append.mp ha with ha | ha
    · exact at1 a ha
    · simp at ha
  · rcases List.mem_append.mp hx with hx | hx
    · exact absurd hx (st1 x n)
    · simp at hx; rw [hx.1]; exact live_dead hl
  · exact k1.effs.trans (effMono_oset hr1 rfl (fun h => h))
  · intro hx x hE hlx hrx hdx
    let S : MS V X R :=
      { S1 with effs := oset S1.effs e { r1 with forced := false, runs := r1.runs + 1 }, stk := ⟨e, [], [], false⟩ :: S1.stk, ev := S1.ev ++ [MEv.start e r1.runs] }
    by_cases hxe : x = e
    · subst hxe; simp [MS.running] at hrx
    · have hl' : S1.live x = true := by rw [← live_oset_ne (st := S1) (st' := S) rfl hxe]; exact hlx
      have hr' : S1.running x = false := by
        rw [← running_push (st := S1) (st' := S) (f := ⟨e, [], [], false⟩) rfl (Ne.symm hxe)]; exact hrx
      have hd' : S1.dirtyB x = true := by rw [← dirtyB_oset_ne (st := S1) (st' := S) rfl rfl hxe]; exact hdx
      exact pending_of (st := S1) (fun _ h => h) rfl (fun _ h => h)
        (g1 (by simpa using hx) x (by simp [hxe, hE]) hl' hr' hd')

omit hg in
theorem post_ev {st : MS V X R} (hs : Good g st) (t : List (MEv R)) (hab : ∀ a, MEv.abort a ∈ t → a.reason = g.x.stale)
    (hst : ∀ e n, MEv.start e n ∉ t) : Post g st { st with ev := st.ev ++ t } :=
  ⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, id, ⟨t, rfl, hab, fun e n h => absurd h (hst e n)⟩, EffMono.refl st,
   Nat.le_refl _, id, Nat.le_refl _, fun _ h => h⟩

omit hg in
theorem post_oset {st : MS V X R} (hs : Good g st) {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (ht : r'.t = r.t) (hdd : r'.dead = r.dead) (t : List (MEv R))
    (hab : ∀ x, MEv.abort x ∈ t → x.reason = g.x.stale) (hst : ∀ e n, MEv.start e n ∉ t) :
    Post g st { st with effs := oset st.effs a r', ev := st.ev ++ t } := by
  refine ⟨⟨hs.1, fun e he => ?_, hs.2.2.1, fun hsv e => ?_⟩, id, ⟨t, rfl, hab, fun e n h => absurd h (hst e n)⟩,
    effMono_oset ha ht (fun h => by rw [hdd]; exact h), Nat.le_refl _, id, Nat.le_refl _, fun _ h => h⟩
  · simp only [oset] at he
    split at he
    · rename_i h; subst h; exact hs.2.1 _ (by simp [ha])
    · exact hs.2.1 e he
  · have := hs.2.2.2 hsv a; rw [ha] at this; cases this

omit hg in
theorem schedule_keep {st : MS V X R} (hs : Good g st) (e : Nat) : Keep g st (schedule st e) := by
  obtain ⟨l, h, _⟩ := schedule_eq st e
  rw [h]
  exact ⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, fun _ h => by simp [h], rfl, rfl, rfl, rfl, fun _ h => h,
    fun _ _ _ h => .inl h, ⟨[], by simp, by simp, by simp⟩, EffMono.refl st, rfl, Nat.le_refl _, rfl⟩

omit hg in
theorem ensureBatch_keep {st : MS V X R} (hs : Good g st) : Keep g st (ensureBatch st) := by
  obtain ⟨b, h, hle⟩ := ensureBatch_eq st
  rw [h]
  exact ⟨⟨hs.1, hs.2.1, fun x hx => Nat.le_trans (hs.2.2.1 x hx) hle, hs.2.2.2⟩, fun _ h => h, rfl, rfl, rfl, rfl,
    fun _ h => h, fun _ _ _ h => .inl h, ⟨[], by simp, by simp, by simp⟩, EffMono.refl st, rfl, hle, rfl⟩

omit hg in
/-- Step 7.f of UpdateReaction keeps the effects of the runs in progress. -/
@[simp] theorem passW_map (f : Fr V X) (st : MS V X R) (fs : List (Fr V X)) :
    (passW g f st fs).map Fr.e = fs.map Fr.e := by
  cases fs with
  | nil => rfl
  | cons f' fs => simp only [passW]; split <;> simp

omit hg in
/-- The end of a run removes its record; its effect is no longer exempt. -/
theorem gi_pop {st : MS V X R} {E : List Nat} (h : GI E st) {f : Fr V X} {fs : List (Fr V X)}
    (hstk : st.stk = f :: fs) (fs' : List (Fr V X)) (hm : fs'.map Fr.e = fs.map Fr.e) :
    GI (f.e :: E) { st with stk := fs', held := st.held.filter (fun x => x ≠ f.e) } := by
  intro hx e he hl hr hd
  have hne : e ≠ f.e := fun h' => he (by simp [h'])
  have hr0 : ({ st with stk := fs } : MS V X R).running e = false := by
    rw [← running_of_stk (st := ({ st with stk := fs } : MS V X R))
      (st' := ({ st with stk := fs', held := st.held.filter (fun x => x ≠ f.e) } : MS V X R)) hm e]
    exact hr
  have hr' : st.running e = false := by
    unfold MS.running at hr0 ⊢; rw [hstk]; simp only at hr0; simp [hr0, Ne.symm hne]
  rcases h hx e (fun h' => he (List.mem_cons_of_mem _ h')) hl hr' hd with h1 | h1 | h1
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (by simp [h1, hne]))

omit hg in
theorem gi_oset_cons {st : MS V X R} {E : List Nat} {a : Nat} (h : GI (a :: E) st) (r' : ER V X)
    (l : List (MEv R)) : GI (a :: E) { st with effs := oset st.effs a r', ev := l } := by
  intro hx e he hl hr hd
  have hne : e ≠ a := fun h' => he (by simp [h'])
  have hl' := live_oset_ne (st := st) (st' := { st with effs := oset st.effs a r', ev := l }) rfl hne
  have hd' := dirtyB_oset_ne (st := st) (st' := { st with effs := oset st.effs a r', ev := l }) rfl rfl hne
  rw [hl'] at hl; rw [hd'] at hd
  exact h hx e he hl hr hd

/-- The end of a run that completes normally (steps 7 and 8 of sec-runeffect, step 7 of
  sec-updatereaction, sec-commitdependencies): the effect is scheduled again if it is not clean
  (steps 7.c and 7.d), so no change that the run made or saw is lost. -/
theorem commitRun_ok {st : MS V X R} {E : List Nat} (hs : Good g st) (hgi : GI E st) (td : Option (List (Nat × V))) :
    Post g st (commitRun g td st) ∧ GI E (commitRun g td st) ∧ (commitRun g td st).frames = st.frames ∧
      (commitRun g td st).stk.map Fr.e = (st.stk.map Fr.e).tail := by
  unfold commitRun
  split
  · rename_i h; exact ⟨Post.refl g hs, hgi, rfl, by simp [h]⟩
  · rename_i f fs hstk
    have gp := gi_pop hgi hstk _ (passW_map g f st fs)
    have hs0 : Good g { st with stk := passW g f st fs, held := st.held.filter (fun x => x ≠ f.e) } :=
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
    have pp : Post g st { st with stk := passW g f st fs, held := st.held.filter (fun x => x ≠ f.e) } :=
      ⟨hs0, id, ⟨[], by simp, by simp, by simp⟩, EffMono.refl st, Nat.le_refl _, id, Nat.le_refl _,
       fun _ h => (List.mem_filter.mp h).1⟩
    dsimp only
    split
    · rename_i hn
      exact ⟨pp, gi_uncons gp (fun _ hl => absurd hl (by simp [MS.live, hn])), rfl, by simp [hstk]⟩
    · rename_i r hr
      split
      · rename_i hdd
        have g0 := gi_uncons gp (fun _ hl => absurd hl (by simp [MS.live, hr, hdd]))
        have p1 := pp.trans g (post_ev g hs0 [MEv.stop f.e td.isSome f.rq] (by simp) (by simp))
        split
        · rename_i ws
          have p2 := p1.trans g (post_ev g p1.good [MEv.teardown f.e] (by simp) (by simp))
          have k := wrList_keep g ws p2.good
          exact ⟨p2.trans g k.post, k.gi g (fun hx e he hl hr hd => g0 hx e he hl hr hd), k.frames,
            by rw [k.stk]; simp [hstk]⟩
        · exact ⟨p1, fun hx e he hl hr hd => g0 hx e he hl hr hd, rfl, by simp [hstk]⟩
      · rename_i hdd
        let r' : ER V X :=
          { r with deps := f.acc, ran := true, td := td, req := f.rq, forced := f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i))) }
        have p1 := pp.trans g (post_oset g hs0 hr (r' := r') rfl rfl [MEv.stop f.e td.isSome f.rq] (by simp) (by simp))
        have g1 := gi_oset_cons gp r' (st.ev ++ [MEv.stop f.e td.isSome f.rq])
        split
        · rename_i hdir
          have k := schedule_keep g p1.good f.e
          refine ⟨p1.trans g k.post, gi_uncons (k.gi g g1) (fun _ _ _ _ => .inl ?_), k.frames, by rw [k.stk]; simp [hstk]⟩
          let S : MS V X R :=
            { st with stk := passW g f st fs, held := st.held.filter (fun x => x ≠ f.e), effs := oset st.effs f.e r', ev := st.ev ++ [MEv.stop f.e td.isSome f.rq] }
          obtain ⟨l, e1, m1⟩ := schedule_eq S f.e
          show f.e ∈ (schedule S f.e).sched
          rw [e1]; exact m1
        · rename_i hdir
          refine ⟨p1, gi_uncons g1 (fun _ _ _ hd => ?_), rfl, by simp [hstk]⟩
          simp only [Bool.not_eq_true] at hdir
          rw [hdir] at hd; cases hd

/-- The end of a run that throws (step 8 of sec-updatereaction): the exception propagates. -/
theorem abruptRun_ok {st : MS V X R} (hs : Good g st) : Post g st (abruptRun st) ∧ (abruptRun st).exc = true := by
  unfold abruptRun
  split
  · exact ⟨post_exc g hs, rfl⟩
  · rename_i f fs hstk
    have hs0 : Good g { st with stk := fs, exc := true, ev := st.ev ++ [MEv.stop f.e false f.rq] } :=
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
    have pp : Post g st { st with stk := fs, exc := true, ev := st.ev ++ [MEv.stop f.e false f.rq] } :=
      ⟨hs0, fun _ => rfl, ⟨[MEv.stop f.e false f.rq], rfl, by simp, by simp⟩, EffMono.refl st, Nat.le_refl _, id,
       Nat.le_refl _, fun _ h => h⟩
    dsimp only
    split
    · exact ⟨pp, rfl⟩
    · rename_i r hr
      split
      · exact ⟨pp, rfl⟩
      · have := post_oset g hs0 hr (r' := { r with deps := f.acc, ran := true, req := f.rq }) rfl rfl [] (by simp) (by simp)
        simp only [List.append_nil] at this
        exact ⟨pp.trans g this, rfl⟩

omit hg in
theorem create_effs (t : Nat) (st : MS V X R) (e : Nat) (hne : e ≠ st.next) :
    (create t st).effs e = st.effs e := by
  simp [create, oset, hne]

omit hg in
theorem create_new (t : Nat) (st : MS V X R) :
    ∃ rc, (create t st).effs st.next = some rc ∧ rc.t = t ∧ rc.dead = false ∧ rc.ran = false ∧ rc.req = false :=
  ⟨⟨t, topEff st, [], [], false, false, false, none, 0, false⟩, by simp [create, oset], rfl, rfl, rfl, rfl⟩

omit hg in
theorem create_same (t : Nat) (st : MS V X R) (e : Nat) (hne : e ≠ st.next) :
    (create t st).live e = st.live e ∧ (create t st).dirtyB e = st.dirtyB e := by
  have h := create_effs t st e hne
  constructor
  · unfold MS.live; rw [h]
  · unfold MS.dirtyB; rw [h]; rfl

omit hg in
/-- Steps 1 to 3 of CreateEffect (sec-createeffect): the new effect is live and has not run; nothing
  else changes. -/
theorem create_ok {st : MS V X R} {E : List Nat} (hs : Good g st) (hsv : g.server = false) (hgi : GI E st)
    (t : Nat) :
    Post g st (create t st) ∧ GI (st.next :: E) (create t st) ∧ (create t st).live st.next = true ∧
      (create t st).dirtyB st.next = true := by
  obtain ⟨rc, hc, _, hdc, hrc, _⟩ := create_new t st
  have hlt : ∀ e r, st.effs e = some r → e ≠ st.next := fun e r h he => by
    have := hs.2.1 e (by simp [h]); omega
  refine ⟨⟨⟨hs.1, fun e he => ?_, hs.2.2.1, fun h => by rw [hsv] at h; cases h⟩, id,
    ⟨[MEv.create st.next t (topEff st)], rfl, by simp, by simp⟩, fun e r h => ?_, Nat.le_refl _, id, Nat.le_refl _, fun _ h => h⟩,
    fun hx e he hl hr hd => ?_, by unfold MS.live; rw [hc]; simp [hdc], by unfold MS.dirtyB; rw [hc]; simp [hrc]⟩
  · show e < st.next + 1
    by_cases h : e = st.next
    · omega
    · rw [create_effs t st e h] at he; have := hs.2.1 e he; omega
  · exact ⟨r, by rw [create_effs t st e (hlt e r h), h], rfl, id⟩
  · have hne : e ≠ st.next := fun h => he (by simp [h])
    obtain ⟨e1, e2⟩ := create_same t st e hne
    rw [e1] at hl; rw [e2] at hd
    exact hgi hx e (fun h => he (List.mem_cons_of_mem _ h)) hl hr hd

/-- Step 6.a of CreateEffect (sec-createeffect): appending to the [[Children]] of the parent is an
  elementary operation. -/
theorem attach_keep {st : MS V X R} (hs : Good g st) (par : Option Nat) (c : Nat) :
    Keep g st (attach par c st) := by
  unfold attach
  split
  · split
    · rename_i rp hp; exact keep_oset' g hs hp rfl rfl rfl rfl rfl
    · exact Keep.refl g hs
  · exact Keep.refl g hs

omit hg in
/-- Step 5.a of ProcessBatch (sec-processbatch): a new round starts with the scheduled effects;
  the round counter is incremented, within the limit. -/
theorem flushStep_ok {st : MS V X R} {E : List Nat} (hs : Good g st) (hlt : st.count ≤ g.limit) (hgi : GI E st) :
    Post g st { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } ∧
      GI E { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } := by
  refine ⟨⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, id, ⟨[], by simp, by simp, by simp⟩, EffMono.refl st,
    Nat.le_succ _, fun _ => Nat.succ_le_succ hlt, Nat.le_refl _, fun _ h => h⟩, fun hx e he hl hr hd => ?_⟩
  rcases hgi hx e he hl hr hd with h | h | h
  · exact .inr (.inl ⟨st.sched ++ pullE g st, by simp, List.mem_append_left _ h⟩)
  · obtain ⟨f, hf, hef⟩ := h; exact .inr (.inl ⟨f, by simp [hf], hef⟩)
  · exact .inr (.inr h)

omit hg in
theorem roundPop_ok {st : MS V X R} {E : List Nat} (hs : Good g st) (hgi : GI E st) {e : Nat} {es : List Nat}
    {fs : List (List Nat)} (hf : st.frames = (e :: es) :: fs) :
    Post g st { st with frames := es :: fs } ∧ GI (e :: E) { st with frames := es :: fs } := by
  refine ⟨⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, id, ⟨[], by simp, by simp, by simp⟩, EffMono.refl st,
    Nat.le_refl _, id, Nat.le_refl _, fun _ h => h⟩, fun hx x hx' hl hr hd => ?_⟩
  have hne : x ≠ e := fun h => hx' (by simp [h])
  rcases hgi hx x (fun h => hx' (List.mem_cons_of_mem _ h)) hl hr hd with h | h | h
  · exact .inl h
  · obtain ⟨f, hf', hef⟩ := h
    rw [hf] at hf'
    rcases List.mem_cons.mp hf' with h1 | h1
    · subst h1; rcases List.mem_cons.mp hef with h2 | h2
      · exact absurd h2 hne
      · exact .inr (.inl ⟨es, by simp, h2⟩)
    · exact .inr (.inl ⟨f, by simp [h1], hef⟩)
  · exact .inr (.inr h)

omit hg in
theorem roundPopNil_ok {st : MS V X R} {E : List Nat} (hs : Good g st) (hgi : GI E st)
    {fs : List (List Nat)} (hf : st.frames = [] :: fs) :
    Post g st { st with frames := fs } ∧ GI E { st with frames := fs } := by
  refine ⟨⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, id, ⟨[], by simp, by simp, by simp⟩, EffMono.refl st,
    Nat.le_refl _, id, Nat.le_refl _, fun _ h => h⟩, fun hx x hx' hl hr hd => ?_⟩
  rcases hgi hx x hx' hl hr hd with h | h | h
  · exact .inl h
  · obtain ⟨f, hf', hef⟩ := h
    rw [hf] at hf'
    rcases List.mem_cons.mp hf' with h1 | h1
    · subst h1; cases hef
    · exact .inr (.inl ⟨f, h1, hef⟩)
  · exact .inr (.inr h)

omit hg in
theorem gi_of_exc {st : MS V X R} (E : List Nat) (h : st.exc = true) : GI E st := fun hx => by rw [h] at hx; cases hx

omit hg in
theorem excF {a b : MS V X R} (p : Post g a b) (h : b.exc = false) : a.exc = false := by
  cases ha : a.exc
  · rfl
  · rw [p.exc ha] at h; cases h

omit hg in
/-- The effect exempted from the invariant on entry to a task: the effect that RunEffect is about
  to run. -/
def preE : Task V X → List Nat → List Nat
  | .runE e, E => e :: E
  | _, E => E

omit hg in
/-- The discipline of rounds and runs: a run removes its own record, a round removes its own list of
  effects, and every other task leaves both as they were. -/
def Shape : Task V X → MS V X R → MS V X R → Prop
  | .exec _, st, st' => st'.frames = st.frames ∧ st'.stk.map Fr.e = (st.stk.map Fr.e).tail
  | .round, st, st' => st'.frames = st.frames.tail ∧ st'.stk.map Fr.e = st.stk.map Fr.e
  | _, st, st' => st'.frames = st.frames ∧ st'.stk.map Fr.e = st.stk.map Fr.e

/-- **The machine keeps its invariants** (sec-annex-d-lean-machine-ext). For every amount of fuel,
  every task and every well-formed state in which every live, dirty effect that is not running
  (other than the effect about to run) is waiting to be visited, the step is a `Post` step, the
  result has the same property, and, unless an exception propagates, the task follows the
  discipline of rounds and runs. -/
theorem go_ok (n : Nat) : ∀ (t : Task V X) (st : MS V X R) (E : List Nat), Good g st → GI (preE t E) st →
    Post g st (go g n t st) ∧ GI E (go g n t st) ∧ ((go g n t st).exc = false → Shape t st (go g n t st)) := by
  induction n with
  | zero =>
    intro t st E hs _
    exact ⟨post_exc g hs, gi_exc E st, fun h => by cases h⟩
  | succ n ih =>
    intro t st E hs hgi
    cases t with
    | runE e =>
      rw [go]
      split
      · rename_i hn
        exact ⟨Post.refl g hs, gi_uncons hgi (fun _ hl => absurd hl (by simp [MS.live, hn])), fun _ => ⟨rfl, rfl⟩⟩
      · rename_i r hr
        split
        · rename_i hdd
          exact ⟨Post.refl g hs, gi_uncons hgi (fun _ hl => absurd hl (by simp [MS.live, hr, hdd])),
            fun _ => ⟨rfl, rfl⟩⟩
        · have k0 := clearKids_keep g hs e
          obtain ⟨p1, g1, s1⟩ := ih (.destroyKids r.kids) (clearKids e st) (e :: E) k0.good (k0.gi g hgi)
          have k2 := teardownE_keep g p1.good e
          have g2 := k2.gi g g1
          have p2 := (k0.post.trans g p1).trans g k2.post
          dsimp only
          split
          · rename_i hc
            refine ⟨p2, gi_uncons g2 (fun hx hl => by simp [hx, hl] at hc), fun hx => ?_⟩
            have hx1 := excF g k2.post hx
            obtain ⟨f1, t1⟩ := s1 hx1
            exact ⟨k2.frames.trans (f1.trans k0.frames), k2.stk.trans (t1.trans k0.stk)⟩
          · rename_i hc
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
            obtain ⟨p3, g3, f3, s3, _⟩ := startRun_ok g hg p2.good (by simpa using hc.2) g2
            obtain ⟨p4, g4, sh4⟩ := ih (.exec (g.prog r.t)) _ E p3.good g3
            refine ⟨(p2.trans g p3).trans g p4, g4, fun hx => ?_⟩
            obtain ⟨f4, t4⟩ := sh4 hx
            have hx1 := excF g k2.post (excF g p3 (excF g p4 hx))
            obtain ⟨f1, t1⟩ := s1 hx1
            refine ⟨f4.trans (f3.trans (k2.frames.trans (f1.trans k0.frames))), ?_⟩
            rw [t4, s3]
            exact k2.stk.trans (t1.trans k0.stk)
    | exec p =>
      cases p with
      | done td =>
        rw [go]
        obtain ⟨p1, g1, f1, s1⟩ := commitRun_ok g hg hs hgi td
        exact ⟨p1, g1, fun _ => ⟨f1, s1⟩⟩
      | throw =>
        rw [go]
        obtain ⟨p1, x1⟩ := abruptRun_ok g hg hs
        exact ⟨p1, gi_of_exc E x1, fun hx => by rw [x1] at hx; cases hx⟩
      | read s k =>
        rw [go]
        have k1 := readE_keep g hg hs (tracksTop g st) s
        obtain ⟨p2, g2, sh2⟩ := ih (.exec (k (readE g (tracksTop g st) s st).2)) _ E k1.good (k1.gi g hgi)
        refine ⟨k1.post.trans g p2, g2, fun hx => ?_⟩
        obtain ⟨f2, t2⟩ := sh2 hx
        exact ⟨f2.trans k1.frames, by rw [t2, k1.stk]⟩
      | readU s k =>
        rw [go]
        have k1 := readE_keep g hg hs false s
        obtain ⟨p2, g2, sh2⟩ := ih (.exec (k (readE g false s st).2)) _ E k1.good (k1.gi g hgi)
        refine ⟨k1.post.trans g p2, g2, fun hx => ?_⟩
        obtain ⟨f2, t2⟩ := sh2 hx
        exact ⟨f2.trans k1.frames, by rw [t2, k1.stk]⟩
      | write i v next =>
        rw [go]
        have k1 := wr_keep g hs (tracksTop g st) i v
        obtain ⟨p2, g2, sh2⟩ := ih (.exec next) _ E k1.good (k1.gi g hgi)
        refine ⟨k1.post.trans g p2, g2, fun hx => ?_⟩
        obtain ⟨f2, t2⟩ := sh2 hx
        exact ⟨f2.trans k1.frames, by rw [t2, k1.stk]⟩
      | assign d v next =>
        rw [go]
        have k1 := asgE_keep g hg hs d v
        obtain ⟨p2, g2, sh2⟩ := ih (.exec next) _ E k1.good (k1.gi g hgi)
        refine ⟨k1.post.trans g p2, g2, fun hx => ?_⟩
        obtain ⟨f2, t2⟩ := sh2 hx
        exact ⟨f2.trans k1.frames, by rw [t2, k1.stk]⟩
      | signal next =>
        rw [go]
        have k1 := setRq_keep g hs
        obtain ⟨p2, g2, sh2⟩ := ih (.exec next) _ E k1.good (k1.gi g hgi)
        refine ⟨k1.post.trans g p2, g2, fun hx => ?_⟩
        obtain ⟨f2, t2⟩ := sh2 hx
        exact ⟨f2.trans k1.frames, by rw [t2, k1.stk]⟩
      | tracking k =>
        rw [go]
        exact ih (.exec (k (tracksTop g st))) st E hs hgi
      | spawn t next =>
        rw [go]
        obtain ⟨p1, g1, sh1⟩ := ih (.spawn t) st E hs hgi
        split
        · rename_i hx1
          obtain ⟨p2, x2⟩ := abruptRun_ok g hg p1.good
          exact ⟨p1.trans g p2, gi_of_exc E x2, fun hx => by rw [x2] at hx; cases hx⟩
        · rename_i hx1
          obtain ⟨p2, g2, sh2⟩ := ih (.exec next) _ E p1.good g1
          refine ⟨p1.trans g p2, g2, fun hx => ?_⟩
          obtain ⟨f2, t2⟩ := sh2 hx
          obtain ⟨f1, t1⟩ := sh1 (by simpa using hx1)
          exact ⟨f2.trans f1, by rw [t2, t1]⟩
      | flush next =>
        rw [go]
        obtain ⟨p1, g1, sh1⟩ := ih .flush st E hs hgi
        split
        · rename_i hx1
          obtain ⟨p2, x2⟩ := abruptRun_ok g hg p1.good
          exact ⟨p1.trans g p2, gi_of_exc E x2, fun hx => by rw [x2] at hx; cases hx⟩
        · rename_i hx1
          obtain ⟨p2, g2, sh2⟩ := ih (.exec next) _ E p1.good g1
          refine ⟨p1.trans g p2, g2, fun hx => ?_⟩
          obtain ⟨f2, t2⟩ := sh2 hx
          obtain ⟨f1, t1⟩ := sh1 (by simpa using hx1)
          exact ⟨f2.trans f1, by rw [t2, t1]⟩
    | spawn t =>
      rw [go]
      split
      · exact ⟨Post.refl g hs, hgi, fun _ => ⟨rfl, rfl⟩⟩
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv hgi t
        dsimp only
        split
        · have k1 := ensureBatch_keep g p1.good
          have k2 := schedule_keep g k1.good st.next
          have k3 := attach_keep g hg k2.good (topEff st) st.next
          refine ⟨((p1.trans g k1.post).trans g k2.post).trans g k3.post,
            k3.gi g (gi_uncons (k2.gi g (k1.gi g g1)) (fun _ _ _ _ => .inl ?_)),
            fun _ => ⟨k3.frames.trans (k2.frames.trans k1.frames), k3.stk.trans (k2.stk.trans k1.stk)⟩⟩
          obtain ⟨l, e1, m1⟩ := schedule_eq (ensureBatch (create t st)) st.next
          rw [e1]; exact m1
        · obtain ⟨p3, g3, f3, s3, _⟩ := startRun_ok g hg p1.good hl1 g1
          obtain ⟨p4, g4, sh4⟩ := ih (.exec (g.prog t)) _ E p3.good g3
          have p34 := (p1.trans g p3).trans g p4
          split
          · rename_i hx4
            obtain ⟨p5, g5, _⟩ := ih (.destroyE st.next) _ E p4.good (gi_of_exc _ hx4)
            exact ⟨p34.trans g p5, g5, fun hx => by rw [p5.exc hx4] at hx; cases hx⟩
          · rename_i hx4
            simp only [Bool.not_eq_true] at hx4
            have k5 := attach_keep g hg p4.good (topEff st) st.next
            refine ⟨p34.trans g k5.post, k5.gi g g4, fun _ => ?_⟩
            obtain ⟨f4, t4⟩ := sh4 hx4
            refine ⟨k5.frames.trans (f4.trans f3), ?_⟩
            rw [k5.stk, t4, s3]; rfl
    | destroyE e =>
      rw [go]
      split
      · exact ⟨Post.refl g hs, hgi, fun _ => ⟨rfl, rfl⟩⟩
      · rename_i r hr
        split
        · exact ⟨Post.refl g hs, hgi, fun _ => ⟨rfl, rfl⟩⟩
        · have k0 := clearKids_keep g hs e
          obtain ⟨p1, g1, s1⟩ := ih (.destroyKids r.kids) (clearKids e st) E k0.good (k0.gi g hgi)
          have k2 := teardownE_keep g p1.good e
          have k3 := markDead_keep g hg k2.good e
          refine ⟨((k0.post.trans g p1).trans g k2.post).trans g k3.post, k3.gi g (k2.gi g g1), fun hx => ?_⟩
          have hx1 := excF g k2.post (excF g k3.post hx)
          obtain ⟨f1, t1⟩ := s1 hx1
          exact ⟨k3.frames.trans (k2.frames.trans (f1.trans k0.frames)),
            k3.stk.trans (k2.stk.trans (t1.trans k0.stk))⟩
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact ⟨Post.refl g hs, hgi, fun _ => ⟨rfl, rfl⟩⟩
      | cons c cs =>
        rw [go]
        have k1 := abortE_keep g hs .destroy c
        have g1 := k1.gi g hgi
        split
        · rename_i rc hrc
          split
          · have k2 := detach_keep g k1.good c
            obtain ⟨p3, g3, sh3⟩ := ih (.destroyKids cs) _ E k2.good (k2.gi g g1)
            refine ⟨(k1.post.trans g k2.post).trans g p3, g3, fun hx => ?_⟩
            obtain ⟨f3, t3⟩ := sh3 hx
            exact ⟨f3.trans (k2.frames.trans k1.frames), t3.trans (k2.stk.trans k1.stk)⟩
          · obtain ⟨p2, g2, sh2⟩ := ih (.destroyE c) _ E k1.good g1
            obtain ⟨p3, g3, sh3⟩ := ih (.destroyKids cs) _ E p2.good g2
            refine ⟨(k1.post.trans g p2).trans g p3, g3, fun hx => ?_⟩
            obtain ⟨f3, t3⟩ := sh3 hx
            obtain ⟨f2, t2⟩ := sh2 (excF g p3 hx)
            exact ⟨f3.trans (f2.trans k1.frames), t3.trans (t2.trans k1.stk)⟩
        · obtain ⟨p3, g3, sh3⟩ := ih (.destroyKids cs) _ E k1.good g1
          refine ⟨k1.post.trans g p3, g3, fun hx => ?_⟩
          obtain ⟨f3, t3⟩ := sh3 hx
          exact ⟨f3.trans k1.frames, t3.trans k1.stk⟩
    | flush =>
      rw [go]
      split
      · exact ⟨Post.refl g hs, hgi, fun _ => ⟨rfl, rfl⟩⟩
      split
      · exact ⟨Post.refl g hs, hgi, fun _ => ⟨rfl, rfl⟩⟩
      split
      · exact ⟨⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, id, ⟨[], by simp, by simp, by simp⟩, EffMono.refl st,
          Nat.le_refl _, id, Nat.le_refl _, fun _ h => h⟩, hgi, fun _ => ⟨rfl, rfl⟩⟩
      split
      · exact ⟨post_exc g hs, gi_exc E st, fun h => by cases h⟩
      · rename_i hlim
        obtain ⟨p1, g1⟩ := flushStep_ok g hs (by omega) hgi
        obtain ⟨p2, g2, sh2⟩ := ih .round _ E p1.good g1
        obtain ⟨p3, g3, sh3⟩ := ih .flush _ E p2.good g2
        refine ⟨(p1.trans g p2).trans g p3, g3, fun hx => ?_⟩
        obtain ⟨f3, t3⟩ := sh3 hx
        obtain ⟨f2, t2⟩ := sh2 (excF g p3 hx)
        refine ⟨f3.trans ?_, t3.trans t2⟩
        rw [f2]; rfl
    | round =>
      rw [go]
      split
      · exact ⟨Post.refl g hs, hgi, fun hx => by rename_i h; rw [h] at hx; cases hx⟩
      split
      · rename_i hf
        exact ⟨Post.refl g hs, hgi, fun _ => ⟨by rw [hf]; rfl, rfl⟩⟩
      · rename_i fs hf
        obtain ⟨p1, g1⟩ := roundPopNil_ok g hs hgi hf
        exact ⟨p1, g1, fun _ => ⟨by rw [hf]; rfl, rfl⟩⟩
      · rename_i e es fs hf
        obtain ⟨p1, g1⟩ := roundPop_ok g hs hgi hf
        have hft : st.frames.tail = fs := by rw [hf]; rfl
        dsimp only
        split
        · rename_i hl
          obtain ⟨k2, hd2⟩ := isDirtyE_ok g hg p1.good e
          have g2 := k2.gi g g1
          split
          · rename_i hb
            obtain ⟨p3, g3, sh3⟩ := ih (.runE e) _ E k2.good g2
            obtain ⟨p4, g4, sh4⟩ := ih .round _ E p3.good g3
            refine ⟨((p1.trans g k2.post).trans g p3).trans g p4, g4, fun hx => ?_⟩
            obtain ⟨f4, t4⟩ := sh4 hx
            obtain ⟨f3, t3⟩ := sh3 (excF g p4 hx)
            refine ⟨?_, t4.trans (t3.trans k2.stk)⟩
            rw [f4, f3, k2.frames, hft]; rfl
          · rename_i hb
            simp only [Bool.not_eq_true] at hb
            have g2' := gi_uncons g2 (fun _ hl' hr' hd' => .inl (hd2 hb hl' hr' hd'))
            obtain ⟨p4, g4, sh4⟩ := ih .round _ E k2.good g2'
            refine ⟨(p1.trans g k2.post).trans g p4, g4, fun hx => ?_⟩
            obtain ⟨f4, t4⟩ := sh4 hx
            refine ⟨?_, t4.trans k2.stk⟩
            rw [f4, k2.frames, hft]; rfl
        · rename_i hl
          simp only [Bool.not_eq_true] at hl
          have g1' := gi_uncons g1 (fun _ hl' => by rw [hl] at hl'; cases hl')
          obtain ⟨p4, g4, sh4⟩ := ih .round _ E p1.good g1'
          refine ⟨p1.trans g p4, g4, fun hx => ?_⟩
          obtain ⟨f4, t4⟩ := sh4 hx
          refine ⟨?_, t4⟩
          rw [f4, hft]; rfl

/-! ### Operations from outside any reaction -/

omit hg in
theorem wr_false_stk (st : MS V X R) (i : Nat) (v : V) : (wr g false st i v).stk = st.stk ∧ (wr g false st i v).ev = st.ev := by
  unfold wr
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨rfl, rfl⟩
  obtain ⟨b, hb, _⟩ := ensureBatch_eq st
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨l', e', _⟩ := markAll_eq
    ({ st with bopen := true, bid := b, d := setS g.x i v st.d, bws := st.bws ++ [(b, i, v)] } : MS V X R) (.src i)
  rw [e']
  exact ⟨rfl, rfl⟩

omit hg in
theorem wrList_stk (ws : List (Nat × V)) : ∀ (st : MS V X R), (wrList g ws st).stk = st.stk ∧ (wrList g ws st).ev = st.ev := by
  induction ws with
  | nil => intro st; exact ⟨rfl, rfl⟩
  | cons p ws ih =>
    intro st
    show (wrList g ws (wr g false st p.1 p.2)).stk = st.stk ∧ (wrList g ws (wr g false st p.1 p.2)).ev = st.ev
    rw [(ih _).1, (ih _).2, (wr_false_stk g st p.1 p.2).1, (wr_false_stk g st p.1 p.2).2]
    exact ⟨rfl, rfl⟩

omit hg in
/-- The listeners of an aborted signal write with ActiveReaction null (sec-reactivity-abort-runs): the
  records of the runs in progress, and so their [[Writes]], are unchanged. This holds by the
  definition of `abortE`, which makes the writes with `wr g false`. The machine has no CheckMutation,
  so nothing is proved here about `state_unsafe_mutation`; that the writes are flushed like those
  of an event handler (req reactivity.abort.listener-writes) is part of `go_ok` and `flush_settles`,
  through `wr_keep`. -/
theorem abortE_stk (why : Why) (e : Nat) (st : MS V X R) : (abortE g why e st).stk = st.stk := by
  unfold abortE
  split
  · split
    · exact (wrList_stk g _ _).1
    · rfl
  · rfl

omit hg in
/-- **Abort on re-run** (step 5 of sec-updatereaction, req reactivity.abort.reason): when a run of an
  effect starts and its previous run requested an abort signal, that signal is aborted with the stale
  reaction error, and the abort is recorded immediately before the start of the run. -/
theorem rerun_aborts (st : MS V X R) {e : Nat} {r : ER V X} (h : st.effs e = some r) (hq : r.req = true) :
    (startRun g e st).ev = st.ev ++ [MEv.abort ⟨.eff e, r.runs - 1, .rerun, g.x.stale⟩, MEv.start e r.runs] := by
  unfold startRun abortE
  simp only [h, hq, ↓reduceIte]
  have e1 := (wrList_stk g (g.listenE r.t (r.runs - 1))
    ({ st with effs := oset st.effs e { r with req := false }, ev := st.ev ++ [MEv.abort ⟨.eff e, r.runs - 1, .rerun, g.x.stale⟩] } : MS V X R)).2
  rw [wrList_effs]
  simp [oset, e1]

/-- **Abort on destruction** (step 2.a of sec-destroyeffectchildren, req reactivity.abort.reason):
  when the children of an effect are destroyed, the signal of the last run of each child that
  requested one is aborted with the stale reaction error. -/
theorem destroy_aborts (n : Nat) (c : Nat) (cs : List Nat) {st : MS V X R} {E : List Nat} (hs : Good g st) (hgi : GI E st)
    {r : ER V X} (h : st.effs c = some r) (hq : r.req = true) :
    MEv.abort ⟨.eff c, r.runs - 1, .destroy, g.x.stale⟩ ∈ (go g (n + 1) (.destroyKids (c :: cs)) st).ev := by
  have e1 : (abortE g .destroy c st).ev = st.ev ++ [MEv.abort ⟨.eff c, r.runs - 1, .destroy, g.x.stale⟩] := by
    unfold abortE
    simp only [h, hq, ↓reduceIte]
    exact (wrList_stk g _ _).2
  obtain ⟨p, _, _⟩ := go_ok g hg (n + 1) (.destroyKids (c :: cs)) st E hs hgi
  rw [go] at p ⊢
  have k1 := abortE_keep g hs .destroy c
  have hP : ∀ S, Post g (abortE g .destroy c st) S →
      MEv.abort ⟨.eff c, r.runs - 1, .destroy, g.x.stale⟩ ∈ S.ev := by
    intro S hp
    obtain ⟨t, et, _, _⟩ := hp.ev
    rw [et, e1]; simp
  have hgi1 := k1.gi g hgi
  apply hP
  split
  · rename_i rc hrc
    split
    · have k2 := detach_keep g k1.good c
      exact k2.post.trans g (go_ok g hg n (.destroyKids cs) _ E k2.good (k2.gi g hgi1)).1
    · have q := go_ok g hg n (.destroyE c) _ E k1.good hgi1
      exact q.1.trans g (go_ok g hg n (.destroyKids cs) _ E q.1.good q.2.1).1
  · exact (go_ok g hg n (.destroyKids cs) _ E k1.good hgi1).1

omit hg in
/-- A flush that ends without an exception ends with nothing scheduled and no current batch
  (step 4 of sec-flushbatch, step 5 of sec-processbatch). -/
theorem flush_done (n : Nat) : ∀ (st : MS V X R), g.server = false → (go g n .flush st).exc = false →
    (go g n .flush st).sched = [] ∧ (go g n .flush st).bopen = false := by
  induction n with
  | zero => intro st _ h; cases h
  | succ n ih =>
    intro st hsv hx
    rw [go] at hx ⊢
    simp only [hsv, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    by_cases h1 : st.exc = true
    · simp [h1] at hx
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      by_cases h2 : st.sched = []
      · simp [h2]
      · simp only [h2, ↓reduceIte] at hx ⊢
        by_cases h3 : g.limit < st.count
        · simp [h3] at hx
        · simp only [h3, ↓reduceIte] at hx ⊢; exact ih _ hsv hx

omit hg in
/-- The numbering of batches (instrumentation: no transition reads `bid`, `bopen` or `bws`). After a
  `flushSync()` called by an effect returns normally, there is no current batch, so the next Set
  that changes a source is recorded with a new number, greater than that of every write recorded so
  far. The machine has one set of scheduled effects; it does not model several batches (steps 6 to
  11 of sec-processbatch). -/
theorem nested_flush_new_batch (n : Nat) {st : MS V X R} (hsv : g.server = false)
    (hx : (go g n .flush st).exc = false) (hgood : Good g (go g n .flush st)) (inRun : Bool) (i : Nat) (v : V)
    (hch : g.x.srcEquals i v ((go g n .flush st).d.sval i) = false) :
    ∃ b, (wr g inRun (go g n .flush st) i v).bws = (go g n .flush st).bws ++ [(b, i, v)] ∧
      ∀ w ∈ (go g n .flush st).bws, w.1 < b := by
  have hc := (flush_done g n st hsv hx).2
  generalize go g n .flush st = S at hc hgood hch
  refine ⟨S.bid + 1, ?_, fun w hw => Nat.lt_succ_of_le (hgood.2.2.1 w hw)⟩
  unfold wr
  simp only [hch, hsv, Bool.false_eq_true, ↓reduceIte]
  have hb : ensureBatch S = { S with bopen := true, bid := S.bid + 1 } := by unfold ensureBatch; simp [hc]
  rw [hb]
  split
  · obtain ⟨l', e', _⟩ := markRun_eq
      ({ S with bopen := true, bid := S.bid + 1, d := setS g.x i v S.d, bws := S.bws ++ [(S.bid + 1, i, v)] } : MS V X R) (.src i)
    rw [e']
    obtain ⟨stk', e2, _⟩ := addWrite_eq
      ({ S with bopen := true, bid := S.bid + 1, d := setS g.x i v S.d, bws := S.bws ++ [(S.bid + 1, i, v)], sched := S.sched ++ l' } : MS V X R) i
    rw [e2]
  · obtain ⟨l', e', _⟩ := markAll_eq
      ({ S with bopen := true, bid := S.bid + 1, d := setS g.x i v S.d, bws := S.bws ++ [(S.bid + 1, i, v)] } : MS V X R) (.src i)
    rw [e']

omit hg in
/-- The round counter fields of `Post` (see `rounds_bounded`). -/
theorem rounds_shared {st st' : MS V X R} (p : Post g st st') :
    st.count ≤ st'.count ∧ (st.count ≤ g.limit + 1 → st'.count ≤ g.limit + 1) := ⟨p.cnt, p.lim⟩

/-- **A destroyed effect never runs again** (req reactivity.effect.destroyed-not-run): no step of the
  machine starts a run of an effect that was destroyed before the step. (An effect destroyed during
  the step, after it was scheduled, is not run either, since RunEffect checks [[Destroyed]] first,
  but this theorem states only the weaker form.) -/
theorem destroyed_never_runs (n : Nat) (t : Task V X) {st : MS V X R} {E : List Nat} (hs : Good g st)
    (hgi : GI (preE t E) st) {e : Nat} (hd : st.dead e = true) :
    ∃ l, (go g n t st).ev = st.ev ++ l ∧ ∀ k, MEv.start e k ∉ l := by
  obtain ⟨t', et, _, hst⟩ := (go_ok g hg n t st E hs hgi).1.ev
  exact ⟨t', et, fun k hk => by rw [hst e k hk] at hd; cases hd⟩

omit hg in
theorem unlink_ev (e : Nat) (st : MS V X R) : (unlink e st).ev = st.ev := by
  unfold unlink
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

omit hg in
/-- The removal from the [[Children]] of the parent changes only the [[Children]] of the parent. -/
theorem unlink_some (e x : Nat) (st : MS V X R) {q : ER V X} (h : st.effs x = some q) :
    ∃ q', (unlink e st).effs x = some q' ∧ q'.dead = q.dead ∧ q'.t = q.t ∧ q'.td = q.td ∧ q'.parent = q.parent := by
  unfold unlink
  cases he : st.effs e with
  | none => exact ⟨q, h, rfl, rfl, rfl, rfl⟩
  | some r =>
    simp only
    cases hpr : r.parent with
    | none => exact ⟨q, h, rfl, rfl, rfl, rfl⟩
    | some p =>
      simp only
      cases hrp : st.effs p with
      | none => exact ⟨q, h, rfl, rfl, rfl, rfl⟩
      | some rp =>
        simp only
        by_cases hx : x = p
        · subst hx; rw [hrp] at h; cases h
          exact ⟨{ q with kids := q.kids.filter (fun y => y ≠ e) }, by simp [oset], rfl, rfl, rfl, rfl⟩
        · exact ⟨q, by simp [oset, hx, h], rfl, rfl, rfl, rfl⟩

omit hg in
theorem markDead_ev {st : MS V X R} {e : Nat} {r : ER V X} (h : st.effs e = some r) :
    (markDead e st).ev = st.ev ++ [MEv.destroy e] := by
  obtain ⟨q', hq', _⟩ := unlink_some e e st h
  unfold markDead kill; rw [hq']; simp [unlink_ev]

omit hg in
/-- Step 6 of DestroyEffect destroys the effect. -/
theorem markDead_dead {st : MS V X R} {e : Nat} {r : ER V X} (h : st.effs e = some r) :
    (markDead e st).dead e = true := by
  obtain ⟨q', hq', _⟩ := unlink_some e e st h
  unfold markDead kill; rw [hq']; simp [MS.dead, oset]

/-- DestroyEffect of a live effect records its destruction last (step 6 of sec-destroyeffect). The
  order of the teardowns is `destroy_teardown_last`. -/
theorem destroy_last (n : Nat) {st : MS V X R} {E : List Nat} (hs : Good g st) (hgi : GI E st) {e : Nat}
    {r : ER V X} (h : st.effs e = some r) (hd : r.dead = false) :
    ∃ pre, (go g (n + 1) (.destroyE e) st).ev = pre ++ [MEv.destroy e] := by
  rw [go]
  simp only [h, hd, Bool.false_eq_true, ↓reduceIte]
  have k0 := clearKids_keep g hs e
  have p1 := (go_ok g hg n (.destroyKids r.kids) (clearKids e st) E k0.good (k0.gi g hgi)).1
  have k2 := teardownE_keep g p1.good e
  obtain ⟨r', h', _⟩ := (k0.effs.trans p1.effs |>.trans k2.effs) e r h
  exact ⟨_, markDead_ev h'⟩

omit hg in
/-- `$effect.tracking()` inside a run (sec-effect-tracking): the machine answers `$effect.tracking()`
  and decides whether a Get records a dependency with the same predicate `tracksTop` (the running
  effect is not a root effect), so a read is recorded exactly when `$effect.tracking()` would return
  true. This holds by construction; it is a check of the definitions, not a formalization of
  req effect.tracking, which is tested. -/
theorem tracking_iff_recorded (st : MS V X R) (s : Sig) {f : Fr V X} {fs : List (Fr V X)} (hstk : st.stk = f :: fs) :
    ∃ f', (readE g (tracksTop g st) s st).1.stk = f' :: fs ∧ f'.e = f.e ∧
      (tracksTop g st = true → (lookup f'.acc s).isSome = true) ∧ (tracksTop g st = false → f'.acc = f.acc) := by
  unfold readE
  have hd := fun S : MS V X R => (wrList_stk g S.d.lw { S with d := { S.d with lw := [] } }).1
  cases ht : tracksTop g st
  · refine ⟨f, ?_, rfl, (fun h => by cases h), fun _ => rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold drainD; rw [hd]; exact hstk
  · refine ⟨{ f with acc := recordX f.acc s ((get g.x s st.d).1.curVer s) (get g.x s st.d).2 }, ?_, rfl,
      fun _ => lookup_isSome_recordX _ _ _ _, fun h => by cases h⟩
    simp only [↓reduceIte]
    unfold drainD; rw [hd]
    unfold recordTop
    simp [hstk]

omit hg in
/-- The disconnection of a derived on which no live effect depends (sec-reactivity-connection) is an
  elementary operation. -/
theorem disconnect_keep {st : MS V X R} (hs : Good g st) (k : Nat) (ha : affected st (.der k) = []) :
    Keep g st { st with d := disconnectD g.x k st.d } := by
  have hf : (disconnectD g.x k st.d).deps = st.d.deps ∧ (disconnectD g.x k st.d).sver = st.d.sver ∧
      ∀ m, Sig.der m ≠ Sig.der k → (disconnectD g.x k st.d).dval m = st.d.dval m ∧
        (disconnectD g.x k st.d).dver m = st.d.dver m ∧ (disconnectD g.x k st.d).force m = st.d.force m := by
    rcases disconnectD_cases g.x k st.d with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
    · exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    · refine ⟨rfl, rfl, fun m hm => ⟨rfl, rfl, ?_⟩⟩
      have : m ≠ k := fun h => hm (by rw [h])
      simp [fset, this]
  refine ⟨⟨DReach.disconnect k hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, fun _ h => h, rfl, rfl, rfl, rfl, fun _ h => h,
    fun e hl _ hd => ?_, ⟨[], by simp, by simp, by simp⟩, EffMono.refl st, rfl, Nat.le_refl _, rfl⟩
  rcases dirty_change (st := st) (st' := { st with d := disconnectD g.x k st.d }) (.der k) rfl hf.1
    (fun i _ => by simp [hf.2.1]) hf.2.2 e hd with h | ⟨r, hr, dp, hdp, hre⟩
  · exact .inl h
  · exfalso
    obtain ⟨r', hr', hd'⟩ := live_some hl
    have hr0 : st.effs e = some r' := hr'
    rw [hr0] at hr; cases hr
    have := mem_affected (st := st) (x := .der k) hr0 (hs.2.1 e (by simp [hr0])) hd' hdp hre
    rw [ha] at this; cases this

omit hg in
/-- The states between operations from outside any reaction: well-formed, no run and no round in
  progress, no exception propagating, every live dirty effect scheduled or held, every abort so far
  with the stale reaction error. -/
def TopInv (st : MS V X R) : Prop :=
  Good g st ∧ st.stk = [] ∧ st.frames = [] ∧ st.exc = false ∧ GI [] st ∧
    (∀ a, MEv.abort a ∈ st.ev → a.reason = g.x.stale)

omit hg in
theorem TopInv.keep {st st' : MS V X R} (h : TopInv g st) (k : Keep g st st') : TopInv g st' := by
  obtain ⟨_, h2, h3, h4, h5, h6⟩ := h
  refine ⟨k.good, ?_, by rw [k.frames, h3], by rw [k.exc, h4], k.gi g h5, fun a ha => ?_⟩
  · have := k.stk; rw [h2] at this; simpa using this
  · obtain ⟨t, et, at', _⟩ := k.ev
    rw [et] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h6 a ha
    · exact at' a ha

omit hg in
theorem settle_inv {st S : MS V X R} (h : TopInv g st) (p : Post g st S) (hgi : GI [] S)
    (hsh : S.exc = false → S.frames = st.frames ∧ S.stk.map Fr.e = st.stk.map Fr.e) : TopInv g (settle S) := by
  obtain ⟨_, h2, h3, _, _, h6⟩ := h
  have hab : ∀ a, MEv.abort a ∈ S.ev → a.reason = g.x.stale := by
    intro a ha
    obtain ⟨t, et, at', _⟩ := p.ev
    rw [et] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h6 a ha
    · exact at' a ha
  have hg' := p.good
  unfold settle
  split
  · refine ⟨⟨hg'.1, hg'.2.1, hg'.2.2.1, hg'.2.2.2⟩, rfl, rfl, rfl, fun _ e _ hl _ hd => .inr (.inr ?_), hab⟩
    simp only [drop, List.mem_append, List.mem_filter, List.mem_range]
    refine .inr ⟨hg'.2.1 e ?_, ?_⟩
    · obtain ⟨r, hr, _⟩ := live_some hl; have hr' : S.effs e = some r := hr; simp [hr']
    · simp only [Bool.and_eq_true]; exact ⟨hl, hd⟩
  · rename_i hx
    simp only [Bool.not_eq_true] at hx
    obtain ⟨hf, hs'⟩ := hsh hx
    refine ⟨⟨hg'.1, hg'.2.1, hg'.2.2.1, hg'.2.2.2⟩, ?_, by simp [hf, h3], hx, fun hx' => hgi hx', hab⟩
    rw [h2] at hs'; simpa using hs'

/-- The states reachable by operations from outside any reaction, from an initial state. -/
inductive MReach (g : MG V X R) : MS V X R → Prop
  | init (vals : Nat → V) : MReach g (MS.init vals)
  | step {st : MS V X R} (op : TopOp V) : MReach g st → MReach g (op.run g st)

/-- **The invariant of the extended machine** (sec-annex-d-lean-machine-ext): every reachable state
  satisfies `TopInv`. -/
theorem mreach_inv {st : MS V X R} (h : MReach g st) : TopInv g st := by
  induction h with
  | init vals =>
    refine ⟨⟨DReach.init vals, fun e he => by simp [MS.init] at he, fun b hb => by simp [MS.init] at hb,
      fun _ e => rfl⟩, rfl, rfl, rfl, fun _ e _ hl => ?_, fun a ha => by simp [MS.init] at ha⟩
    simp [MS.live, MS.init] at hl
  | step op _ ih =>
    rename_i st _
    cases op with
    | set i v => exact ih.keep g (wr_keep g ih.1 false i v)
    | assign d v => exact ih.keep g (asgE_keep g hg ih.1 d v)
    | get s => exact ih.keep g (readE_keep g hg ih.1 false s)
    | disconnect k =>
      show TopInv g (if affected st (.der k) = [] then drainD g { st with d := disconnectD g.x k st.d } else st)
      split
      · rename_i ha
        have k1 := disconnect_keep g ih.1 k ha
        exact ih.keep g (k1.trans g (drainD_keep g k1.good))
      · exact ih
    | flush fuel =>
      obtain ⟨p, gi, sh⟩ := go_ok g hg fuel .flush st [] ih.1 ih.2.2.2.2.1
      exact settle_inv g ih p gi sh
    | mount t fuel =>
      obtain ⟨p, gi, sh⟩ := go_ok g hg fuel (.spawn t) st [] ih.1 ih.2.2.2.2.1
      exact settle_inv g ih p gi sh
    | destroy e fuel =>
      obtain ⟨p, gi, sh⟩ := go_ok g hg fuel (.destroyE e) st [] ih.1 ih.2.2.2.2.1
      exact settle_inv g ih p gi sh

/-- **No lost updates between operations** (req reactivity.inv.no-lost-updates): in every reachable
  state, every live effect that is dirty (sec-isdirty) is scheduled or held by a batch that an
  exception dropped. -/
theorem no_lost_updates {st : MS V X R} (h : MReach g st) (e : Nat) (hl : st.live e = true)
    (hd : st.dirtyB e = true) : e ∈ st.sched ∨ e ∈ st.held := by
  obtain ⟨_, h2, h3, h4, h5, _⟩ := mreach_inv g hg h
  have hr : st.running e = false := by simp [MS.running, h2]
  rcases h5 h4 e (by simp) hl hr hd with h | ⟨f, hf, _⟩ | h
  · exact .inl h
  · rw [h3] at hf; cases hf
  · exact .inr h

/-- After `flushSync()` from outside any reaction, with any amount of fuel, every live effect that
  is not held is clean: its status is clean, it has run, and every signal its last run read outside
  `untrack` is up to date with the version that run saw. When an exception, the round limit or the
  lack of fuel ended the flush, every dirty effect is held (`drop`), so this says nothing about that
  case; `flush_returns_clean` states the case of a flush that returns normally. -/
theorem flush_settles {st : MS V X R} (h : MReach g st) (fuel : Nat) (e : Nat)
    (hl : ((TopOp.flush fuel).run g st).live e = true) (hnh : e ∉ ((TopOp.flush fuel).run g st).held) :
    ∃ r, ((TopOp.flush fuel).run g st).effs e = some r ∧ r.forced = false ∧ r.ran = true ∧
      CleanDeps ((TopOp.flush fuel).run g st).d r.deps := by
  have hR := MReach.step (TopOp.flush fuel) h
  obtain ⟨r, hr, _⟩ := live_some hl
  refine ⟨r, hr, (dirtyB_false_iff hr).1 ?_⟩
  cases hd : ((TopOp.flush fuel).run g st).dirtyB e
  · rfl
  · exfalso
    rcases no_lost_updates g hg hR e hl hd with hs | hs
    · -- nothing is scheduled after a flush
      have hsv : g.server = false := by
        cases hsv : g.server
        · rfl
        · have := (mreach_inv g hg hR).1.2.2.2 hsv e; rw [hr] at this; cases this
      show False
      revert hs
      show e ∉ (settle (go g fuel .flush st)).sched
      unfold settle
      split
      · simp [drop]
      · rename_i hx
        simp only [Bool.not_eq_true] at hx
        rw [(flush_done g fuel st hsv hx).1]; simp
    · exact hnh hs

omit hg in
/-- Scheduling on the server (sec-reactivity-server): the machine with `server` set has the trivial
  behavior that its definition gives it, `flushSync()` does nothing, no effect is created, a Set
  schedules nothing. This is a check of the definitions, not a formalization of
  req reactivity.server.flushsync or req effect.server, which are tested. -/
theorem server_inert (hsv : g.server = true) (n : Nat) (st : MS V X R) (t : Nat) (inRun : Bool) (i : Nat) (v : V) :
    go g (n + 1) .flush st = st ∧ go g (n + 1) (.spawn t) st = st ∧
      (wr g inRun st i v).sched = st.sched ∧ (wr g inRun st i v).effs = st.effs ∧
      (wr g inRun st i v).bws = st.bws ∧ (wr g inRun st i v).stk = st.stk := by
  refine ⟨by rw [go]; simp [hsv], by rw [go]; simp [hsv], ?_⟩
  unfold wr
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp

/-- In every reachable state of the machine with `server` set, no effect exists and no run is in
  progress (`Good` requires the first; a check of the definitions). -/
theorem server_no_effects (hsv : g.server = true) {st : MS V X R} (h : MReach g st) :
    (∀ e, st.effs e = none) ∧ tracksTop g st = false := by
  obtain ⟨hs, h2, _⟩ := mreach_inv g hg h
  exact ⟨hs.2.2.2 hsv, by simp [tracksTop, h2]⟩

/-- DestroyEffect (sec-destroyeffect) destroys the effect, unless an exception propagates. -/
theorem destroyE_dead (n : Nat) {S : MS V X R} {E : List Nat} (hs : Good g S) (hgi : GI E S) {c : Nat} {r : ER V X}
    (h : S.effs c = some r) : (go g n (.destroyE c) S).dead c = true ∨ (go g n (.destroyE c) S).exc = true := by
  cases n with
  | zero => exact .inr rfl
  | succ n =>
    rw [go]
    simp only [h]
    split
    · rename_i hd; left; simp [MS.dead, h, hd]
    · have k0 := clearKids_keep g hs c
      have p1 := (go_ok g hg n (.destroyKids r.kids) (clearKids c S) E k0.good (k0.gi g hgi)).1
      have k2 := teardownE_keep g p1.good c
      obtain ⟨r', h', _⟩ := (k0.effs.trans p1.effs |>.trans k2.effs) c r h
      exact .inl (markDead_dead h')

/-- **The children of an effect are destroyed before it re-runs or is destroyed**
  (step 2 of sec-destroyeffectchildren, req reactivity.effect.children-destroyed-first,
  req reactivity.effect.root-independent): DestroyEffectChildren destroys every child that is not a
  root effect, unless an exception propagates. -/
theorem destroyKids_kills (n : Nat) : ∀ (cs : List Nat) (st : MS V X R) (E : List Nat), Good g st → GI E st →
    ∀ c ∈ cs, ∀ rc, st.effs c = some rc → g.kind rc.t ≠ .root →
      (go g n (.destroyKids cs) st).dead c = true ∨ (go g n (.destroyKids cs) st).exc = true := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _; exact .inr rfl
  | succ n ih =>
    intro cs st E hs hgi c hc rc hrc hk
    cases cs with
    | nil => cases hc
    | cons c' cs =>
      rw [go]
      have k1 := abortE_keep g hs .destroy c'
      have hgi1 := k1.gi g hgi
      -- the state after the first child
      have step : ∀ S2 : MS V X R, Post g (abortE g .destroy c' st) S2 → GI E S2 →
          (c = c' → S2.dead c = true ∨ S2.exc = true) →
          (go g n (.destroyKids cs) S2).dead c = true ∨ (go g n (.destroyKids cs) S2).exc = true := by
        intro S2 p2 g2 hfirst
        have q := go_ok g hg n (.destroyKids cs) S2 E p2.good g2
        by_cases hcc : c = c'
        · rcases hfirst hcc with h | h
          · exact .inl (q.1.effs.dead h)
          · exact .inr (q.1.exc h)
        · have hcs : c ∈ cs := by simpa [hcc] using hc
          obtain ⟨r2, h2, ht2, _⟩ := (k1.effs.trans p2.effs) c rc hrc
          exact ih cs S2 E p2.good g2 c hcs r2 h2 (by rw [ht2]; exact hk)
      split
      · rename_i rc1 hrc1
        split
        · rename_i hroot
          have k2 := detach_keep g k1.good c'
          refine step _ k2.post (k2.gi g hgi1) (fun hcc => ?_)
          subst hcc
          obtain ⟨r1, h1, ht1, _⟩ := abortE_rec g .destroy c st hrc
          rw [h1] at hrc1; cases hrc1
          exact absurd (by rw [← ht1]; exact hroot) hk
        · have q := go_ok g hg n (.destroyE c') _ E k1.good hgi1
          refine step _ q.1 q.2.1 (fun hcc => ?_)
          subst hcc
          exact destroyE_dead g hg n k1.good hgi1 hrc1
      · rename_i hn
        refine step _ (Post.refl g k1.good) hgi1 (fun hcc => ?_)
        subst hcc
        obtain ⟨r1, h1, _⟩ := abortE_rec g .destroy c st hrc
        rw [h1] at hn; cases hn

omit hg in
/-- **The effect tree** (steps 1 and 2 of sec-createeffect, req reactivity.effect.children): an
  effect created while another effect runs is a new effect, not destroyed and not run yet, whose
  parent is the running effect. -/
theorem create_child (t : Nat) (st : MS V X R) :
    ∃ rc, (create t st).effs st.next = some rc ∧ rc.t = t ∧ rc.dead = false ∧ rc.ran = false ∧
      rc.parent = topEff st :=
  ⟨⟨t, topEff st, [], [], false, false, false, none, 0, false⟩, by simp [create, oset], rfl, rfl, rfl, rfl⟩

/-- **The position in the tree** (step 6.a of sec-createeffect, req reactivity.effect.tree-position,
  req reactivity.effect.children): when CreateEffect, called while effect `p` runs, returns
  normally, the new effect is the last of the [[Children]] of `p`: an effect that runs when it is
  created is appended after its first run, so after the children that were appended to `p` during
  that run. -/
theorem spawn_last_child (n : Nat) (t : Nat) {st : MS V X R} {E : List Nat} (hs : Good g st) (hgi : GI E st)
    (hsv : g.server = false) {p : Nat} (hp : topEff st = some p) {rp : ER V X} (hr : st.effs p = some rp)
    (hx : (go g (n + 1) (.spawn t) st).exc = false) :
    ∃ rp', (go g (n + 1) (.spawn t) st).effs p = some rp' ∧ rp'.kids.getLast? = some st.next := by
  have hpn : p ≠ st.next := by have := hs.2.1 p (by simp [hr]); omega
  have hat : ∀ S : MS V X R, ∀ q, S.effs p = some q →
      ∃ rp', (attach (topEff st) st.next S).effs p = some rp' ∧ rp'.kids.getLast? = some st.next := by
    intro S q hq
    refine ⟨{ q with kids := q.kids ++ [st.next] }, ?_, by simp⟩
    simp [attach, hp, hq, oset]
  rw [go] at hx ⊢
  simp only [hsv, Bool.false_eq_true, ↓reduceIte] at hx ⊢
  obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv hgi t
  have hc : (create t st).effs p = some rp := by rw [create_effs t st p hpn, hr]
  split
  · apply hat
    obtain ⟨l, e1, _⟩ := schedule_eq (ensureBatch (create t st)) st.next
    obtain ⟨b, e2, _⟩ := ensureBatch_eq (create t st)
    rw [e1, e2]; exact hc
  · obtain ⟨p3, g3, _⟩ := startRun_ok g hg p1.good hl1 g1
    have q4 := go_ok g hg n (.exec (g.prog t)) _ E p3.good g3
    by_cases hx4 : (go g n (.exec (g.prog t)) (startRun g st.next (create t st))).exc = true
    · have := (go_ok g hg n (.destroyE st.next) _ E q4.1.good (gi_of_exc _ hx4)).1.exc hx4
      simp only [hx4, ↓reduceIte] at hx; rw [this] at hx; cases hx
    · simp only [Bool.not_eq_true] at hx4
      simp only [hx4, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨q, hq, _⟩ := (p3.effs.trans q4.1.effs) p rp hc
      exact hat _ q hq

/-! ### Teardowns, aborts and flushes that return normally -/

omit hg in
/-- RunTeardown (sec-runteardown): if the effect has a teardown, it is called (one event) and
  cleared (step 3) before its writes are made; otherwise nothing happens. -/
theorem teardownE_ev (e : Nat) {st : MS V X R} {q : ER V X} (h : st.effs e = some q) :
    (teardownE g e st).ev = st.ev ++ (if q.td.isSome then [MEv.teardown e] else []) ∧
      (teardownE g e st).effs e = some { q with td := none } := by
  obtain ⟨t, par, kids, deps, forced, ran, dead, td, runs, req⟩ := q
  unfold teardownE
  rw [h]
  cases td with
  | none => simp [h]
  | some ws =>
    refine ⟨?_, ?_⟩
    · simpa using (wrList_stk g ws _).2
    · simp only; rw [wrList_effs]; simp [oset]

/-- **Teardown on destruction** (sec-destroyeffect, req reactivity.effect.teardown-on-destroy,
  req reactivity.effect.children-destroyed-first, req reactivity.effect.teardown-cleared).
  DestroyEffect of a live effect `e` first destroys its children (all the events of their
  destruction, `S.ev`, come first), then calls the teardown of `e` if it has one, then records the
  destruction of `e`; afterwards `e` is destroyed and has no teardown, so its teardown is never
  called again. -/
theorem destroy_teardown_last (n : Nat) {st : MS V X R} {E : List Nat} (hs : Good g st) (hgi : GI E st)
    {e : Nat} {r : ER V X} (h : st.effs e = some r) (hd : r.dead = false) :
    ∃ q, (go g n (.destroyKids r.kids) (clearKids e st)).effs e = some q ∧
      (∃ l, (go g n (.destroyKids r.kids) (clearKids e st)).ev = st.ev ++ l) ∧
      (go g (n + 1) (.destroyE e) st).ev = (go g n (.destroyKids r.kids) (clearKids e st)).ev ++
        (if q.td.isSome then [MEv.teardown e] else []) ++ [MEv.destroy e] ∧
      (go g (n + 1) (.destroyE e) st).dead e = true ∧
      ∃ q', (go g (n + 1) (.destroyE e) st).effs e = some q' ∧ q'.td = none := by
  have k0 := clearKids_keep g hs e
  have p1 := (go_ok g hg n (.destroyKids r.kids) (clearKids e st) E k0.good (k0.gi g hgi)).1
  obtain ⟨q, hq, _⟩ := (k0.effs.trans p1.effs) e r h
  obtain ⟨e1, e2⟩ := teardownE_ev g e hq
  obtain ⟨l0, el0, _⟩ := k0.post.trans g p1 |>.ev
  rw [go]
  simp only [h, hd, Bool.false_eq_true, ↓reduceIte]
  refine ⟨q, hq, ⟨l0, el0⟩, by rw [markDead_ev e2, e1], markDead_dead e2, ?_⟩
  obtain ⟨q1, hq1, _, _, htd, _⟩ := unlink_some e e (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))) e2
  refine ⟨{ q1 with dead := true }, by unfold markDead kill; rw [hq1]; simp [oset], ?_⟩
  simpa using htd

/-- **Teardown before the next run** (sec-runeffect, req reactivity.effect.teardown-before-rerun,
  req reactivity.effect.children-destroyed-first, req reactivity.inv.teardown-once). When RunEffect
  of a live effect `e` runs, its children are destroyed first (the events `S.ev`), then its
  teardown, if it has one, is called and cleared, and every later event, in particular the start
  of the run, comes after. -/
theorem rerun_teardown_first (n : Nat) {st : MS V X R} {E : List Nat} {e : Nat} (hs : Good g st) (hgi : GI (e :: E) st)
    {r : ER V X} (h : st.effs e = some r) (hd : r.dead = false) :
    ∃ q, (go g n (.destroyKids r.kids) (clearKids e st)).effs e = some q ∧
      (∃ l, (go g n (.destroyKids r.kids) (clearKids e st)).ev = st.ev ++ l) ∧
      ∃ l, (go g (n + 1) (.runE e) st).ev = (go g n (.destroyKids r.kids) (clearKids e st)).ev ++
        (if q.td.isSome then [MEv.teardown e] else []) ++ l := by
  have k0 := clearKids_keep g hs e
  obtain ⟨p1, g1, _⟩ := go_ok g hg n (.destroyKids r.kids) (clearKids e st) (e :: E) k0.good (k0.gi g hgi)
  obtain ⟨q, hq, _⟩ := (k0.effs.trans p1.effs) e r h
  obtain ⟨e1, _⟩ := teardownE_ev g e hq
  obtain ⟨l0, el0, _⟩ := k0.post.trans g p1 |>.ev
  refine ⟨q, hq, ⟨l0, el0⟩, ?_⟩
  have k2 := teardownE_keep g p1.good e
  have g2 := k2.gi g g1
  rw [go]
  simp only [h, hd, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨[], by rw [e1]; simp⟩
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨p3, g3, _⟩ := startRun_ok g hg k2.good (by simpa using hc.2) g2
    obtain ⟨p4, _⟩ := go_ok g hg n (.exec (g.prog r.t)) _ E p3.good g3
    obtain ⟨l, el, _⟩ := (p3.trans g p4).ev
    exact ⟨l, by rw [el, e1, List.append_assoc]⟩

/-- **The reason of every abort is an `Error`** (req reactivity.abort.reason). If the stale
  reaction error is an instance of `Error` (sec-reactivity-abort-runs defines it so; `isError` is
  the oracle of `reason instanceof Error`), then in every reachable state every abort recorded so
  far, of a run of an effect or of a derived, has a reason for which `reason instanceof Error` is
  true. -/
theorem abort_reason_error (hstale : g.x.isError g.x.stale = true) {st : MS V X R} (h : MReach g st) :
    (∀ a, MEv.abort a ∈ st.ev → g.x.isError a.reason = true) ∧
      (∀ a ∈ st.d.aborts, g.x.isError a.reason = true) := by
  obtain ⟨hs, _, _, _, _, h6⟩ := mreach_inv g hg h
  refine ⟨fun a ha => by rw [h6 a ha]; exact hstale, fun a ha => ?_⟩
  rw [(dreach_inv g.x hg hs.1).2 a ha]; exact hstale

/-- **Nested flushes share the round counter** (sec-flushbatch, req reactivity.inv.termination):
  no task of the machine, in particular no `flushSync()` called by an effect (a nested FlushBatch,
  which does not reset the counter), decreases the round counter, and none takes it beyond the
  limit plus one (step 5.a of sec-processbatch fails a round when the counter before the increment
  is greater than the limit), so the rounds of nested flushes count towards the limit of the
  outermost flush. -/
theorem rounds_bounded (n : Nat) (t : Task V X) {st : MS V X R} {E : List Nat} (hs : Good g st)
    (hgi : GI (preE t E) st) :
    st.count ≤ (go g n t st).count ∧ (st.count ≤ g.limit + 1 → (go g n t st).count ≤ g.limit + 1) :=
  let p := (go_ok g hg n t st E hs hgi).1
  ⟨p.cnt, p.lim⟩

/-- **A flush that returns normally leaves every effect clean** (req batch.inv.flush-completeness,
  req reactivity.inv.no-lost-updates). When `flushSync()` from outside any reaction returns
  normally (no exception, the round limit not reached, enough fuel), every live effect that was not
  held before the flush by a batch that an exception dropped has clean status, has run, and every
  signal its last run read outside `untrack` is up to date with the version that run saw. This
  includes nested flushes, abort listeners, teardowns, writable deriveds and the effects created
  and destroyed during the flush. -/
theorem flush_returns_clean {st : MS V X R} (h : MReach g st) (fuel : Nat) (hx : (go g fuel .flush st).exc = false)
    (e : Nat) (hl : ((TopOp.flush fuel).run g st).live e = true) (hnh : e ∉ st.held) :
    ∃ r, ((TopOp.flush fuel).run g st).effs e = some r ∧ r.forced = false ∧ r.ran = true ∧
      CleanDeps ((TopOp.flush fuel).run g st).d r.deps := by
  refine flush_settles g hg h fuel e hl (fun hh => hnh ?_)
  obtain ⟨hs, _, _, _, hgi, _⟩ := mreach_inv g hg h
  have p := (go_ok g hg fuel .flush st [] hs hgi).1
  have : ((TopOp.flush fuel).run g st).held = (go g fuel .flush st).held := by
    show (settle (go g fuel .flush st)).held = _
    unfold settle; simp [hx]
  rw [this] at hh
  exact p.held e hh

/-- DestroyEffect (sec-destroyeffect) with at least one unit of fuel destroys the effect, also
  when an exception propagates (it runs step 6 whatever its children do). -/
theorem destroyE_dead_succ (n : Nat) {S : MS V X R} {E : List Nat} (hs : Good g S) (hgi : GI E S) {c : Nat}
    {r : ER V X} (h : S.effs c = some r) : (go g (n + 1) (.destroyE c) S).dead c = true := by
  rw [go]
  simp only [h]
  split
  · rename_i hd; simp [MS.dead, h, hd]
  · have k0 := clearKids_keep g hs c
    have p1 := (go_ok g hg n (.destroyKids r.kids) (clearKids c S) E k0.good (k0.gi g hgi)).1
    have k2 := teardownE_keep g p1.good c
    obtain ⟨r', h', _⟩ := (k0.effs.trans p1.effs |>.trans k2.effs) c r h
    exact markDead_dead h'

/-- **An effect whose first run throws is destroyed** (step 5.c of sec-createeffect,
  req reactivity.error.creation, req reactivity.effect.destroyed-not-run): when an effect that runs
  when it is created (not a user effect) throws in its first run, CreateEffect destroys it before
  the exception propagates, so (`destroyed_never_runs`) it never runs again, and the effects that
  its run created are destroyed with it (`destroyKids_kills`). -/
theorem spawn_throw_destroyed (n : Nat) (t : Nat) {st : MS V X R} {E : List Nat} (hs : Good g st) (hgi : GI E st)
    (hsv : g.server = false) (hk : g.kind t ≠ .user)
    (hx : (go g (n + 1) (.exec (g.prog t)) (startRun g st.next (create t st))).exc = true) :
    (go g (n + 2) (.spawn t) st).dead st.next = true ∧ (go g (n + 2) (.spawn t) st).exc = true := by
  obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv hgi t
  obtain ⟨p3, g3, _⟩ := startRun_ok g hg p1.good hl1 g1
  have p4 := (go_ok g hg (n + 1) (.exec (g.prog t)) _ E p3.good g3).1
  obtain ⟨rc, hc, _⟩ := create_new t st
  obtain ⟨r4, h4, _⟩ := (p3.effs.trans p4.effs) st.next rc hc
  have hgo : go g (n + 2) (.spawn t) st =
      go g (n + 1) (.destroyE st.next) (go g (n + 1) (.exec (g.prog t)) (startRun g st.next (create t st))) := by
    rw [go]
    simp only [hsv, Bool.false_eq_true, ↓reduceIte]
    cases hkt : g.kind t with
    | user => exact absurd hkt hk
    | sync => simp [hx]
    | root => simp [hx]
  rw [hgo]
  exact ⟨destroyE_dead_succ g hg n (E := E) p4.good (gi_of_exc _ hx) h4,
    (go_ok g hg (n + 1) (.destroyE st.next) _ E p4.good (gi_of_exc _ hx)).1.exc hx⟩

end ms

end SvelteReactivity.XM
