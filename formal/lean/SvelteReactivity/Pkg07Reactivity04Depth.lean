/-
  Annex D.1, package 07-reactivity-04: the round limit.

  * `rounds_ok`: the round counter of a flush is the number of rounds since the outermost FlushBatch in
    progress started, those of nested flushes included, and `effect_update_depth_exceeded` is created only
    after more than `limit` complete rounds (req batch.depth-limit, req reactivity.inv.termination);
  * `limit_free` (req batch.depth-limit): a flush whose rounds stay within the limit does what it does with any
    larger limit;
  * `depth_boundary` (req batch.depth-exceeded-boundary), `depth_unhandled`, `depth_hard`, `never_settles`
    (req batch.depth-exceeded).

  Clause references: sec-flushbatch, sec-processbatch, sec-reactivity-update-depth, sec-flush.
-/
import SvelteReactivity.Pkg07Reactivity04Keep

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity04

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type}

/-- The number of rounds since the last start of a FlushBatch that is not inside another one. -/
def rounds (l : List (BE X)) : Nat :=
  l.foldl (fun n e => match e with | .batch => 0 | .round => n + 1 | _ => n) 0

theorem rounds_snoc (l : List (BE X)) (e : BE X) :
    rounds (l ++ [e]) = match e with | .batch => 0 | .round => rounds l + 1 | _ => rounds l := by
  unfold rounds; rw [List.foldl_append]; rfl

/-- Every `effect_update_depth_exceeded` in the log comes after more than `n` complete rounds of the same
  outermost flush (the round that creates it is the one after them). -/
def LogOK (n : Nat) (l : List (BE X)) : Prop := ∀ l1 l2, l = l1 ++ .exceeded :: l2 → n + 1 < rounds l1

theorem logOK_snoc {n : Nat} {l : List (BE X)} {e : BE X} (h : LogOK n l) (he : e = .exceeded → n + 1 < rounds l) : LogOK n (l ++ [e]) := by
  intro l1 l2 h1
  rcases List.eq_nil_or_concat l2 with h2 | ⟨l3, x, h2⟩
  · subst h2
    have := List.append_inj' h1 rfl
    obtain ⟨h3, h4⟩ := this
    simp at h4; subst h3; exact he h4
  · subst h2
    rw [List.concat_eq_append] at h1
    have h1' : l ++ [e] = (l1 ++ .exceeded :: l3) ++ [x] := by rw [h1]; simp
    exact h l1 l3 (List.append_inj' h1' rfl).1

variable [Inhabited V] [DecidableEq V] {g : BG V X R}

/-- The counter outside the rounds: 0 if no FlushBatch is in progress. -/
def CI (st : BS V X R) : Prop := (st.m.frames = [] → st.m.count = 0) ∧ (st.m.frames ≠ [] → st.m.count = rounds st.log)

/-- The tasks of a FlushBatch itself. -/
def Lp : T V X → Prop
  | .flush | .round | .visits _ _ => True
  | _ => False

/-- The tasks of a destruction and of the search of a boundary, which start no round. -/
def Dt : T V X → Prop
  | .invoke _ _ | .up _ _ | .handle _ _ | .tear _ | .kids _ | .destroy _ => True
  | _ => False

/-- A step without rounds. -/
structure CQ (g : BG V X R) (st s : BS V X R) : Prop where
  count : s.m.count = st.m.count
  frames : s.m.frames = st.m.frames
  rounds : rounds s.log = rounds st.log
  log : LogOK g.limit st.log → LogOK g.limit s.log

theorem CQ.trans {a b c : BS V X R} (h : CQ g a b) (k : CQ g b c) : CQ g a c :=
  ⟨k.count.trans h.count, k.frames.trans h.frames, k.rounds.trans h.rounds, fun x => k.log (h.log x)⟩

def CJ (t : T V X) (st : BS V X R) : Prop := (Lp t → st.m.count = rounds st.log) ∧ (¬ Lp t ∧ ¬ Dt t → CI st)

/-- The counter is exact (`CI`, or for the tasks of a FlushBatch without condition), it does not decrease
  during a flush, and the runtime error is created only after more than `limit` rounds. -/
def CK (g : BG V X R) (t : T V X) (st s : BS V X R) : Prop :=
  (Lp t → s.m.count = rounds s.log) ∧ (¬ Lp t ∧ ¬ Dt t → CI s) ∧ (Lp t ∨ st.m.frames ≠ [] → st.m.count ≤ s.m.count) ∧
    (LogOK g.limit st.log → LogOK g.limit s.log) ∧ (Dt t → CQ g st s)

theorem dt_lp {t : T V X} (h : Dt t) (h' : Lp t) : False := by
  cases t <;> first | exact h | exact h'

/-- What the parts of a task outside the rounds guarantee together. -/
structure CE (g : BG V X R) (st s : BS V X R) : Prop where
  ci : CI s
  fr : s.m.frames = st.m.frames
  le : st.m.frames ≠ [] → st.m.count ≤ s.m.count
  log : LogOK g.limit st.log → LogOK g.limit s.log

theorem CE.trans {a b c : BS V X R} (h : CE g a b) (k : CE g b c) : CE g a c :=
  ⟨k.ci, k.fr.trans h.fr, fun hf => Nat.le_trans (h.le hf) (k.le (by rw [h.fr]; exact hf)), fun hl => k.log (h.log hl)⟩

theorem CE.of {st s : BS V X R} (hc : CI st) (h1 : s.m.count = st.m.count) (h2 : s.m.frames = st.m.frames) (h3 : rounds s.log = rounds st.log)
    (h4 : LogOK g.limit st.log → LogOK g.limit s.log) : CE g st s :=
  ⟨⟨fun h => h1.trans (hc.1 (h2 ▸ h)), fun h => by rw [h1, h3]; exact hc.2 (h2 ▸ h)⟩, h2, fun _ => Nat.le_of_eq h1.symm, h4⟩

theorem CE.k {t : T V X} {st s : BS V X R} (h : CE g st s) (ht : ¬ Lp t ∧ ¬ Dt t) : CK g t st s :=
  ⟨fun h' => absurd h' ht.1, fun _ => h.ci, fun h' => h.le (h'.resolve_left ht.1), h.log, fun h' => absurd h' ht.2⟩

theorem CQ.k {t : T V X} {st s : BS V X R} (h : CQ g st s) (ht : Dt t) : CK g t st s :=
  ⟨fun h' => (dt_lp ht h').elim, fun h' => absurd ht h'.2, fun _ => Nat.le_of_eq h.count.symm, h.log, fun _ => h⟩

theorem post_frames {t : T V X} {st s : BS V X R} (ht : ¬ Lp t ∨ t = .flush) (h : Post g t st s) : s.m.frames = st.m.frames := by
  cases t with
  | visits _ _ => rcases ht with h' | h'; exact absurd trivial h'; cases h'
  | round => rcases ht with h' | h'; exact absurd trivial h'; cases h'
  | exec p => exact h.2.2.2.1
  | run e => exact h.2.2.1
  | _ => exact Sm.frames h

theorem CK.ce {t : T V X} {st s : BS V X R} (hc : CI st) (ht : ¬ Lp t) (hp : Post g t st s) (h : CK g t st s) : CE g st s := by
  by_cases hd : Dt t
  · have k := h.2.2.2.2 hd; exact .of hc k.count k.frames k.rounds k.log
  · exact ⟨h.2.1 ⟨ht, hd⟩, post_frames (.inl ht) hp, fun hf => h.2.2.1 (.inr hf), h.2.2.2.1⟩

theorem ce_emit {st : BS V X R} {e : BE X} (h3 : e ≠ .batch) (h4 : e ≠ .round) (h5 : e ≠ .exceeded) : rounds (st.log ++ [e]) = rounds st.log ∧ (LogOK g.limit st.log → LogOK g.limit (st.log ++ [e])) :=
  ⟨by rw [rounds_snoc]; cases e <;> simp_all, fun h => logOK_snoc h (fun h => absurd h h5)⟩

theorem commitRun_count (td : Option (List (Nat × V))) (m : MS V X R) (hw : ∀ ws, td = some ws → ∀ f fs, m.stk = f :: fs → m.dead f.e = false) :
    (commitRun g.mg td m).count = m.count ∧ (commitRun g.mg td m).frames = m.frames := by
  unfold commitRun
  cases hs : m.stk with
  | nil => exact ⟨rfl, rfl⟩
  | cons f fs =>
    dsimp only
    cases hr : m.effs f.e with
    | none => exact ⟨rfl, rfl⟩
    | some r =>
      dsimp only
      cases hd : r.dead with
      | true =>
        cases td with
        | none => exact ⟨rfl, rfl⟩
        | some ws => have := hw ws rfl f fs hs; unfold MS.dead at this; rw [hr] at this; simp [hd] at this
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold schedule
        split
        · split <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩

theorem popRun_count (m : MS V X R) : (popRun m).count = m.count ∧ (popRun m).frames = m.frames := by
  unfold popRun abruptRun
  cases m.stk with
  | nil => exact ⟨rfl, rfl⟩
  | cons f fs => dsimp only; split
                 · exact ⟨rfl, rfl⟩
                 · split <;> exact ⟨rfl, rfl⟩

theorem setRan_count (c : Nat) (b : Bool) (m : MS V X R) : (setRan c b m).count = m.count ∧ (setRan c b m).frames = m.frames := by
  unfold setRan; split <;> exact ⟨rfl, rfl⟩

theorem attachB_count (c : Nat) (m : MS V X R) : (attachB c m).count = m.count ∧ (attachB c m).frames = m.frames := by
  unfold attachB attach; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem sched_count (c : Nat) (m : MS V X R) : (schedule (ensureBatch m) c).count = m.count ∧ (schedule (ensureBatch m) c).frames = m.frames := by
  unfold schedule ensureBatch; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem clearKids_count (e : Nat) (m : MS V X R) : (clearKids e m).count = m.count ∧ (clearKids e m).frames = m.frames := by
  unfold clearKids; split <;> exact ⟨rfl, rfl⟩

theorem detach_count (e : Nat) (m : MS V X R) : (detach e m).count = m.count ∧ (detach e m).frames = m.frames := by
  unfold detach; split <;> exact ⟨rfl, rfl⟩

theorem markDead_count (e : Nat) (m : MS V X R) : (markDead e m).count = m.count ∧ (markDead e m).frames = m.frames := by
  unfold markDead kill unlink; repeat' split
  all_goals exact ⟨rfl, rfl⟩

variable (hg : g.x.Acyclic)
include hg

theorem startRun_count (e : Nat) {m : MS V X R} (hs : Good g.mg m) : (startRun g.mg e m).count = m.count ∧ (startRun g.mg e m).frames = m.frames := by
  have k := abortE_keep g.mg hs .rerun e
  unfold startRun; dsimp only; split
  · exact ⟨k.count, k.frames⟩
  · exact ⟨k.count, k.frames⟩

theorem step_count (t : T V X) (st : BS V X R) (hj : Bs g st ∧ Pre t st) (hj' : CJ t st) :
    (stepB g t st).All CJ (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ CK g t st s) (CK g t st) := by
  obtain ⟨hb, hp⟩ := hj
  -- the parts of a task outside the rounds
  have em : ∀ {s : BS V X R} {st0 : BS V X R}, CI st0 → s.m.count = st0.m.count ∧ s.m.frames = st0.m.frames → s.log = st0.log → CE g st0 s := by
    intro s st0 hc h1 h2
    exact .of hc h1.1 h1.2 (by rw [h2]) (by rw [h2]; exact id)
  have emE : ∀ {s : BS V X R} {st0 : BS V X R} (e : BE X), CI st0 → s.m.count = st0.m.count ∧ s.m.frames = st0.m.frames → s.log = st0.log ++ [e] →
      e ≠ .batch → e ≠ .round → e ≠ .exceeded → CE g st0 s := by
    intro s st0 e hc h1 h2 h3 h4 h5
    obtain ⟨k1, k2⟩ := ce_emit (g := g) (st := st0) h3 h4 h5
    exact .of hc h1.1 h1.2 (by rw [h2]; exact k1) (by rw [h2]; exact k2)
  have call : ∀ {t' : T V X} {st1 : BS V X R}, ¬ Lp t ∧ ¬ Dt t → ¬ Lp t' → CE g st st1 →
      (perform t' st1).All CJ (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ CK g t st s) (fun s => CE g st s) := by
    intro t' st1 _ ht' h1
    exact ⟨⟨fun h => absurd h ht', fun _ => h1.ci⟩, fun s ⟨_, p, _, k⟩ => h1.trans (k.ce h1.ci ht' p)⟩
  have last : ∀ {t' : T V X} {st1 : BS V X R}, ¬ Lp t ∧ ¬ Dt t → ¬ Lp t' → CE g st st1 →
      (perform t' st1).All CJ (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ CK g t st s) (CK g t st) :=
    fun h1 h2 h3 => (call h1 h2 h3).mono (fun s h => h.k h1)
  -- the parts of a destruction
  have callQ : ∀ {t' : T V X} {st1 : BS V X R}, Dt t' → CQ g st st1 →
      (perform t' st1).All CJ (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ CK g t st s) (fun s => CQ g st s) := by
    intro t' st1 ht' h1
    exact ⟨⟨fun h => (dt_lp ht' h).elim, fun h => absurd ht' h.2⟩, fun s ⟨_, _, _, k⟩ => h1.trans (k.2.2.2.2 ht')⟩
  have lastQ : ∀ {t' : T V X} {st1 : BS V X R}, Dt t → Dt t' → CQ g st st1 →
      (perform t' st1).All CJ (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ CK g t st s) (CK g t st) :=
    fun h1 h2 h3 => (callQ h2 h3).mono (fun s h => h.k h1)
  have thrQ : ∀ {s : BS V X R} {x : Option (Err X)}, CQ g st s → CQ g st (s.throwing x) := fun h => ⟨h.count, h.frames, h.rounds, h.log⟩
  have emQ : ∀ {s st0 : BS V X R}, s.m.count = st0.m.count ∧ s.m.frames = st0.m.frames → s.log = st0.log → CQ g st0 s :=
    fun h1 h2 => ⟨h1.1, h1.2, by rw [h2], by rw [h2]; exact id⟩
  have emQE : ∀ {s st0 : BS V X R} (e : BE X), s.m.count = st0.m.count ∧ s.m.frames = st0.m.frames → s.log = st0.log ++ [e] →
      e ≠ .batch → e ≠ .round → e ≠ .exceeded → CQ g st0 s := fun e h1 h2 h3 h4 h5 =>
    ⟨h1.1, h1.2, by rw [h2, rounds_snoc]; cases e <;> simp_all, by rw [h2]; exact fun h => logOK_snoc h (fun h => absurd h h5)⟩
  have thr : ∀ {s : BS V X R} {x : Option (Err X)}, CE g st s → CE g st (s.throwing x) := fun h => ⟨h.ci, h.fr, h.le, h.log⟩
  -- in a FlushBatch
  have hl := hj'.1
  have hc := hj'.2
  cases t with
  | invoke x a =>
    have hn : Dt (.invoke x a : T V X) := trivial
    have r0 : CQ g st st := emQ ⟨rfl, rfl⟩ rfl
    rw [step_invoke]; split
    · exact lastQ hn (by trivial) r0
    · split
      · exact r0.k hn
      · exact lastQ hn (by trivial) r0
  | up x a =>
    have hn : Dt (.up x a : T V X) := trivial
    have r0 : CQ g st st := emQ ⟨rfl, rfl⟩ rfl
    rw [step_up]; split
    · exact (thrQ r0).k hn
    · split
      · split
        · rw [all_bind]
          refine (callQ (by trivial) r0).mono (fun s h => ?_)
          split
          · exact h.k hn
          · exact lastQ hn (by trivial) (thrQ h)
        · exact (thrQ r0).k hn
      · exact lastQ hn (by trivial) r0
  | handle b x =>
    have hn : Dt (.handle b x : T V X) := trivial
    rw [step_handle]; dsimp only
    have h1 : CQ g st ((st.emit (.pass b x)).up (clearKids b)) := emQE (.pass b x) (clearKids_count _ _) rfl (by simp) (by simp) (by simp)
    have fail : CK g (.handle b x) st ((st.emit (.pass b x)).throwing (some x)) :=
      CQ.k (thrQ (emQE (s := st.emit (.pass b x)) (.pass b x) ⟨rfl, rfl⟩ rfl (by simp) (by simp) (by simp))) hn
    split
    · split
      · rw [all_seqE]
        exact (callQ (by trivial) h1).mono (fun s h => ⟨fun _ => h.k hn, fun _ => CQ.k (t := .handle b x) ⟨h.count, h.frames, h.rounds, h.log⟩ hn⟩)
      · exact fail
    · exact fail
  | tear e =>
    have hn : Dt (.tear e : T V X) := trivial
    have r0 : CQ g st st := emQ ⟨rfl, rfl⟩ rfl
    rw [step_tear]; split
    · exact r0.k hn
    · dsimp only; split
      · have k := teardownE_keep g.mg hb.good e
        have h1 : CQ g st ((st.up (teardownE g.mg e)).emit (.td e)) := emQE (.td e) ⟨k.count, k.frames⟩ rfl (by simp) (by simp) (by simp)
        split
        · exact lastQ hn (by trivial) h1
        · exact h1.k hn
      · exact r0.k hn
  | kids cs =>
    have hn : Dt (.kids cs : T V X) := trivial
    have r0 : CQ g st st := emQ ⟨rfl, rfl⟩ rfl
    rw [step_kids]; split
    · exact r0.k hn
    · split
      · exact lastQ hn (by trivial) (by exact emQ (detach_count _ _) rfl)
      · rw [all_seqE]
        exact (callQ (by trivial) r0).mono (fun s h => ⟨fun _ => h.k hn, fun _ => lastQ hn (by trivial) h⟩)
  | destroy e =>
    have hn : Dt (.destroy e : T V X) := trivial
    have r0 : CQ g st st := emQ ⟨rfl, rfl⟩ rfl
    rw [step_destroy]; split
    · rw [all_seqE]
      refine (callQ (by trivial) (by exact emQ (clearKids_count _ _) rfl)).mono (fun s h => ⟨fun _ => h.k hn, fun _ => ?_⟩)
      rw [all_seqE]
      refine (callQ (by trivial) h).mono (fun s h => ⟨fun _ => h.k hn, fun _ => ?_⟩)
      exact (h.trans (emQ (s := s.up (markDead e)) (markDead_count _ _) rfl)).k hn
    · exact r0.k hn
  | run e =>
    have hn : ¬ Lp (.run e : T V X) ∧ ¬ Dt (.run e : T V X) := ⟨by simp [Lp], by simp [Dt]⟩
    have r0 : CE g st st := em (hc hn) ⟨rfl, rfl⟩ rfl
    rw [step_run]; split
    · rw [all_seqE]
      refine (call hn (by simp [Lp]) (by exact em (hc hn) (clearKids_count _ _) rfl)).mono (fun s h => ⟨fun _ => h.k hn, fun _ => ?_⟩)
      simp only [all_seqE, all_perform]
      refine ⟨⟨fun h => (nomatch h), fun _ => h.ci⟩, fun s' ⟨_, p1, ⟨b1, _⟩, k1⟩ => ?_⟩
      have h1 := h.trans (k1.ce h.ci (by simp [Lp]) p1)
      refine ⟨fun _ => h1.k hn, fun _ => ?_⟩
      split
      · exact h1.k hn
      · split
        · exact h1.k hn
        · exact last hn (by simp [Lp]) (by exact h1.trans (emE (.run e) h1.ci (startRun_count hg e (Sm.pg p1).good) rfl (by simp) (by simp) (by simp)))
    · exact r0.k hn
  | exec p =>
    have hn : ¬ Lp (.exec p : T V X) ∧ ¬ Dt (.exec p : T V X) := ⟨by simp [Lp], by simp [Dt]⟩
    have r0 : CE g st st := em (hc hn) ⟨rfl, rfl⟩ rfl
    cases p with
    | ret td tx =>
      rw [step_ret]; split
      · exact r0.k hn
      · rename_i f fs hs
        split
        · have h1 : CE g st (st.up (commitRun g.mg none)) := em (hc hn) (commitRun_count none st.m (fun _ h => by cases h)) rfl
          have hgd : Good g.mg (commitRun g.mg none st.m) := by
            obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hb.stk f.e (by rw [hs]; simp))
            exact (commitRun_pg hg hb.good hb.vi hb.ti hs hr none (fun _ => rfl) st.log).1.good
          split
          · exact h1.k hn
          · rename_i ws
            have k := wrList_keep g.mg ws hgd
            have h2 : CE g st (((st.up (commitRun g.mg none)).up (wrList g.mg ws)).emit (.td f.e)) :=
              h1.trans (emE (.td f.e) h1.ci ⟨k.count, k.frames⟩ rfl (by simp) (by simp) (by simp))
            split
            · exact last hn (by simp [Lp]) h2
            · exact h2.k hn
        · rename_i hd
          exact (em (hc hn) (commitRun_count td st.m (fun _ _ f' fs' h' => by rw [hs] at h'; cases h'; simpa using hd)) rfl : CE g st { st with m := commitRun g.mg td st.m, tx := fset st.tx f.e (if td.isSome then tx else none) }).k hn
    | throw x =>
      have h1 : CE g st (st.up popRun) := em (hc hn) (popRun_count _) rfl
      rw [step_throw]; split
      · exact (thr r0).k hn
      · split
        · exact last hn (by simp [Lp]) h1
        · exact (thr h1).k hn
    | read s k => have k := readE_keep g.mg hg hb.good (tracksTop g.mg st.m) s; rw [step_read]; exact last hn (by simp [Lp]) (by exact em (hc hn) ⟨k.count, k.frames⟩ rfl)
    | readU s k => have k := readE_keep g.mg hg hb.good false s; rw [step_readU]; exact last hn (by simp [Lp]) (by exact em (hc hn) ⟨k.count, k.frames⟩ rfl)
    | write i v n => have k := wr_keep g.mg hb.good (tracksTop g.mg st.m) i v; rw [step_write]; exact last hn (by simp [Lp]) (by exact em (hc hn) ⟨k.count, k.frames⟩ rfl)
    | assign i v n => have k := asgE_keep g.mg hg hb.good i v; rw [step_assign]; exact last hn (by simp [Lp]) (by exact em (hc hn) ⟨k.count, k.frames⟩ rfl)
    | spawn t k => rw [step_exec_spawn, all_bind]; exact (call hn (by simp [Lp]) r0).mono (fun s h => last hn (by simp [Lp]) (thr h))
    | destroy t k => rw [step_exec_destroy, all_bind]; exact (call hn (by simp [Lp]) r0).mono (fun s h => last hn (by simp [Lp]) (thr h))
    | flush k => rw [step_exec_flush, all_bind]; exact (call hn (by simp [Lp]) r0).mono (fun s h => last hn (by simp [Lp]) (thr h))
  | spawn par t =>
    have hn : ¬ Lp (.spawn par t : T V X) ∧ ¬ Dt (.spawn par t : T V X) := ⟨by simp [Lp], by simp [Dt]⟩
    rw [step_spawn]; dsimp only
    have h1 : CE g st (st.up (createP par t)) := em (hc hn) ⟨rfl, rfl⟩ rfl
    have at1 : ∀ {s : BS V X R}, CE g st s → CK g (.spawn par t) st (s.up (attachB st.m.next)) := fun {s} h => (h.trans (em (s := s.up (attachB st.m.next)) h.ci (attachB_count _ _) rfl)).k hn
    split
    · have h2 : CE g st ((st.up (createP par t)).up (fun m => schedule (ensureBatch m) st.m.next)) := h1.trans (em h1.ci (sched_count _ _) rfl)
      exact at1 h2
    · have hgd := (createP_pg hg hb.good hb.vi hb.ti par t (fun p h => by subst h; exact hp) st.log).1.good
      rw [all_bind]
      refine (call hn (by simp [Lp]) (by exact h1.trans (emE (.run st.m.next) h1.ci (startRun_count hg _ hgd) rfl (by simp) (by simp) (by simp)))).mono (fun s h => ?_)
      split
      · exact at1 h
      · split
        · rw [all_bind]
          refine (call hn (by simp [Lp]) (by exact (thr h).trans (em (thr h).ci (setRan_count _ _ _) rfl))).mono (fun s h => ?_)
          split
          · exact at1 (h.trans (em (s := s.up (setRan st.m.next true)) h.ci (setRan_count _ _ _) rfl))
          · rw [all_bind]; exact (call hn (by simp [Lp]) (thr h)).mono (fun s h => (thr h).k hn)
        · rw [all_bind]; exact (call hn (by simp [Lp]) (thr h)).mono (fun s h => (thr h).k hn)
  | tasks =>
    have hn : ¬ Lp (.tasks : T V X) ∧ ¬ Dt (.tasks : T V X) := ⟨by simp [Lp], by simp [Dt]⟩
    have r0 : CE g st st := em (hc hn) ⟨rfl, rfl⟩ rfl
    rw [step_tasks]; split
    · exact r0.k hn
    · rename_i b x ts _
      dsimp only
      have r1 : CE g st { st with tasks := ts } := em (hc hn) ⟨rfl, rfl⟩ rfl
      split
      · exact last hn (by simp [Lp]) r1
      · split
        · exact last hn (by simp [Lp]) r1
        · rename_i r hr _
          have failed : ∀ s : BS V X R, CE g st s →
              Pr.All CJ (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ CK g t st s) (CK g .tasks st) (match (g.handler r.t).failed with
                | none => perform .tasks s
                | some t =>
                  if !s.m.live b || s.dying b then perform .tasks s else
                  Pr.bind (perform (.spawn (some b) t) s) (fun s => match s.err with
                    | none => perform .tasks s
                    | some y => Pr.seqE (perform (.invoke y (parentOf s.m b)) (s.throwing none)) (perform .tasks))) := by
            intro s h
            split
            · exact last hn (by simp [Lp]) h
            · split
              · exact last hn (by simp [Lp]) h
              · rw [all_bind]
                refine (call hn (by simp [Lp]) h).mono (fun s h => ?_)
                split
                · exact last hn (by simp [Lp]) h
                · rw [all_seqE]
                  exact (call hn (by simp [Lp]) (thr h)).mono (fun s h => ⟨fun _ => h.k hn, fun _ => last hn (by simp [Lp]) h⟩)
          split
          · exact failed _ r1
          · rename_i f _
            have k := wrList_keep g.mg (f x).1 hb.good
            have h1 : CE g st ((({ st with tasks := ts } : BS V X R).emit (.onerror b x)).up (wrList g.mg (f x).1)) :=
              emE (.onerror b x) (hc hn) ⟨k.count, k.frames⟩ rfl (by simp) (by simp) (by simp)
            split
            · exact failed _ h1
            · rw [all_seqE]
              exact (call hn (by simp [Lp]) h1).mono (fun s h => ⟨fun _ => h.k hn, fun _ => failed s h⟩)
  | sync =>
    have hn : ¬ Lp (.sync : T V X) ∧ ¬ Dt (.sync : T V X) := ⟨by simp [Lp], by simp [Dt]⟩
    have r0 : CE g st st := em (hc hn) ⟨rfl, rfl⟩ rfl
    rw [step_sync, all_seqE]
    refine (call hn (by simp [Lp]) r0).mono (fun s h => ⟨fun _ => h.k hn, fun _ => ?_⟩)
    split
    · exact h.k hn
    · simp only [all_bind, all_perform, all_seqE, all_done]
      have sb : (startBatch s).m = s.m ∧ s.m.count = rounds (startBatch s).log ∧ (LogOK g.limit s.log → LogOK g.limit (startBatch s).log) := by
        unfold startBatch; split
        · rename_i hf; exact ⟨rfl, (h.ci.1 hf).trans (by simp [BS.emit, rounds_snoc]), fun h => logOK_snoc h (by simp)⟩
        · rename_i hf; exact ⟨rfl, h.ci.2 hf, id⟩
      refine ⟨⟨fun _ => by rw [sb.1]; exact sb.2.1, fun h => absurd trivial h.1⟩, fun s2 ⟨_, p, _, k⟩ => ?_⟩
      have hf : s2.m.frames = s.m.frames := (post_frames (.inr rfl) p).trans (by rw [sb.1])
      have h2 : CE g s (endBatch s2) := by
        unfold endBatch; split
        · rename_i h0
          exact ⟨⟨fun _ => rfl, fun h => absurd h0 h⟩, hf, fun h => absurd (hf ▸ h0) h, fun h => k.2.2.2.1 (sb.2.2 h)⟩
        · rename_i h0
          exact ⟨⟨fun h => absurd h h0, fun _ => k.1 trivial⟩, hf, fun _ => by have := k.2.2.1 (.inl trivial); rw [sb.1] at this; exact this, fun h => k.2.2.2.1 (sb.2.2 h)⟩
      have h3 := h.trans h2
      exact ⟨fun _ => h3.k hn, fun _ => last hn (by simp [Lp]) h3⟩
  | visits es fs =>
    have hv := hl (by trivial)
    have r0 : CK g (.visits es fs) st st := ⟨fun _ => hv, fun h => absurd trivial h.1, fun _ => Nat.le_refl _, id, fun h => (nomatch h)⟩
    rw [step_visits]; cases es with
    | nil => exact ⟨fun _ => hv, fun h => absurd trivial h.1, fun _ => Nat.le_refl _, id, fun h => (nomatch h)⟩
    | cons e es =>
      dsimp only
      have go : ∀ s : BS V X R, s.m.count = rounds s.log → st.m.count ≤ s.m.count → (LogOK g.limit st.log → LogOK g.limit s.log) →
          (perform (.visits es fs) s).All CJ (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ CK g t st s) (CK g (.visits (e :: es) fs) st) :=
        fun s h1 h2 h3 => ⟨⟨fun _ => h1, fun h => absurd trivial h.1⟩, fun s' ⟨_, _, _, k⟩ => ⟨k.1, fun h => absurd trivial h.1, fun _ => Nat.le_trans h2 (k.2.2.1 (.inl trivial)), fun h => k.2.2.2.1 (h3 h), fun h => (nomatch h)⟩⟩
      split
      · have hgd : Good g.mg ({ st.m with frames := es :: fs } : MS V X R) := ⟨hb.good.1, hb.good.2.1, hb.good.2.2.1, hb.good.2.2.2⟩
        have k := (isDirtyE_ok g.mg hg hgd e).1
        split
        · simp only [all_seqE, all_perform]
          have hfr : (isDirtyE g.mg e { st.m with frames := es :: fs }).2.frames ≠ [] := by rw [k.frames]; simp
          refine ⟨⟨fun h => (nomatch h), fun _ => ⟨fun h => absurd h hfr, fun _ => k.count.trans hv⟩⟩, fun s ⟨_, p, _, k1⟩ => ?_⟩
          have hf2 := post_frames (.inl (by simp [Lp])) p
          have c1 : s.m.count = rounds s.log := (k1.2.1 ⟨by simp [Lp], by simp [Dt]⟩).2 (by rw [hf2]; exact hfr)
          have c2 : st.m.count ≤ s.m.count := Nat.le_trans (Nat.le_of_eq k.count.symm) (k1.2.2.1 (.inr hfr))
          exact ⟨fun _ => ⟨fun _ => c1, fun h => absurd trivial h.1, fun _ => c2, k1.2.2.2.1, fun h => (nomatch h)⟩, fun _ => go s c1 c2 k1.2.2.2.1⟩
        · exact go _ (k.count.trans hv) (Nat.le_of_eq k.count.symm) id
      · exact go _ hv (Nat.le_refl _) id
  | round =>
    have hl := hl (by trivial)
    rw [step_round]; dsimp only
    simp only [all_seqE, all_perform]
    refine ⟨⟨fun _ => hl, fun h => absurd trivial h.1⟩, fun s ⟨_, _, _, k⟩ => ?_⟩
    have kk : CK g .round st s := ⟨fun _ => k.1 trivial, fun h => absurd trivial h.1, fun _ => k.2.2.1 (.inl trivial), k.2.2.2.1, fun h => (nomatch h)⟩
    refine ⟨fun _ => kk, fun _ => ?_⟩
    split
    · exact ⟨⟨fun _ => k.1 trivial, fun h => absurd trivial h.1⟩, fun s' ⟨_, _, _, k'⟩ =>
        ⟨k'.1, fun h => absurd trivial h.1, fun _ => Nat.le_trans (kk.2.2.1 (.inl trivial)) (k'.2.2.1 (.inl trivial)), fun h => k'.2.2.2.1 (k.2.2.2.1 h), fun h => (nomatch h)⟩⟩
    · exact ⟨fun _ => k.1 trivial, fun h => absurd trivial h.1, kk.2.2.1, k.2.2.2.1, fun h => (nomatch h)⟩
  | flush =>
    have hl := hl (by trivial)
    rw [step_flush]; dsimp only
    -- the state after the start of a round
    have stop : ∀ s : BS V X R, s.m.count = rounds s.log → st.m.count ≤ s.m.count → (LogOK g.limit st.log → LogOK g.limit s.log) → CK g .flush st (dropB st.m.frames s) := by
      intro s h1 h2 h3
      exact ⟨fun _ => by simp only [dropB, rounds_snoc]; exact h1, fun h => absurd trivial h.1, fun _ => h2, fun h => logOK_snoc (h3 h) (by simp), fun h => (nomatch h)⟩
    have loop : ∀ s : BS V X R, s.m.count = rounds s.log → st.m.count ≤ s.m.count → (LogOK g.limit st.log → LogOK g.limit s.log) →
        Pr.All CJ (fun t st s => run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ CK g t st s) (CK g .flush st) ((perform .round s).bind (fun s =>
          if s.err.isSome then .done (dropB st.m.frames s) else perform .flush s)) := by
      intro s h1 h2 h3
      simp only [all_bind, all_perform]
      refine ⟨⟨fun _ => h1, fun h => absurd trivial h.1⟩, fun s1 ⟨_, _, _, k⟩ => ?_⟩
      have c1 := k.1 trivial
      have c2 := Nat.le_trans h2 (k.2.2.1 (.inl trivial))
      have c3 := fun h => k.2.2.2.1 (h3 h)
      split
      · exact stop s1 c1 c2 c3
      · exact ⟨⟨fun _ => c1, fun h => absurd trivial h.1⟩, fun s2 ⟨_, _, _, k2⟩ => ⟨k2.1, fun h => absurd trivial h.1, fun _ => Nat.le_trans c2 (k2.2.2.1 (.inl trivial)), fun h => k2.2.2.2.1 (c3 h), fun h => (nomatch h)⟩⟩
    split
    · exact ⟨fun _ => hl, fun h => absurd trivial h.1, fun _ => Nat.le_refl _, id, fun h => (nomatch h)⟩
    split
    · rename_i hlim
      have c1 : ((tick st).emit .exceeded).m.count = rounds ((tick st).emit .exceeded).log := by
        simp only [tick, BS.emit, rounds_snoc]; rw [hl]
      have c3 : LogOK g.limit st.log → LogOK g.limit ((tick st).emit .exceeded).log := by
        intro h
        refine logOK_snoc (logOK_snoc h (by simp)) (fun _ => ?_)
        show _ < rounds (st.log ++ [.round]); rw [rounds_snoc]; show _ < rounds st.log + 1; omega
      have hf : ((tick st).emit .exceeded).m.frames = st.m.frames := rfl
      split
      · exact stop _ c1 (Nat.le_succ _) c3
      · simp only [all_bind, all_perform]
        refine ⟨⟨fun h => (nomatch h), fun h => absurd trivial h.2⟩, fun s ⟨_, _, _, k⟩ => ?_⟩
        have q := k.2.2.2.2 trivial
        have d1 : s.m.count = rounds s.log := by rw [q.count, q.rounds]; exact c1
        have d2 : st.m.count ≤ s.m.count := by rw [q.count]; exact Nat.le_succ _
        have d3 := fun h => q.log (c3 h)
        split
        · exact stop s d1 d2 d3
        · exact loop s d1 d2 d3
    · exact loop (tick st) (by simp only [tick, rounds_snoc]; rw [hl]) (Nat.le_succ _) (fun h => logOK_snoc h (by simp))

/-- `step_count` for evaluations. -/
theorem count_ok {t : T V X} {st s : BS V X R} (h : run g t st = some s) (hb : Bs g st) (hp : Pre t st) (hc : CJ t st) : CK g t st s :=
  hoare_add2 (step_ok hg) (step_count hg) h ⟨hb, hp⟩ hc

omit hg in
/-- A flush starts with the counter 0, whatever the flushes before it did (step 4 of sec-flushbatch). -/
theorem start_count {st : BS V X R} (hi : Idle g st) (h : How) : CJ (h.task : T V X) (h.start st) := by
  cases h with
  | micro =>
    refine ⟨fun _ => ?_, fun h => absurd trivial h.1⟩
    show (startBatch st).m.count = rounds (startBatch st).log
    unfold startBatch; rw [ite_eq_left (by exact hi.frames)]
    simp only [BS.emit, rounds_snoc]; exact hi.count
  | _ => exact ⟨fun h => (nomatch h), fun _ => ⟨fun _ => hi.count, fun h => absurd hi.frames h⟩⟩

/-- **req batch.depth-limit**, for every operation and every flush: whatever happened before, the runtime error
  `effect_update_depth_exceeded` is created only after more than `limit` complete rounds since the outermost
  FlushBatch in progress started (`LogOK`, `rounds`); the command has `limit = 1000` (`Cmd.graph_limit`). The
  rounds of nested flushes count, because only an outermost FlushBatch writes `batch`. -/
theorem reach_limit {st : BS V X R} (h : Reach g st) : LogOK g.limit st.log := by
  induction h with
  | init vals =>
    intro l1 l2 h
    have : ([] : List (BE X)) = l1 ++ .exceeded :: l2 := h
    cases l1 <;> cases this
  | @step st s o fuel op h0 hr ih =>
    have hi := reach_idle hg h0
    have quiet : ∀ {t : T V X} {s1 : BS V X R}, ¬ Lp t → Pre t st → run g t st = some s1 → LogOK g.limit s1.log := fun ht hp h1 =>
      (count_ok hg h1 hi.bs hp ⟨fun h => absurd h ht, fun _ => ⟨fun _ => hi.count, fun h => absurd hi.frames h⟩⟩).2.2.2.1 ih
    cases op with
    | set i v => cases hr; exact ih
    | assign d v => cases hr; exact ih
    | get sg => cases hr; exact ih
    | flush w =>
      obtain ⟨s1, h1, h2, _⟩ := runOp_flush' hr
      subst h2
      have hb := start_bs hi.bs w
      have k := (count_ok hg h1 hb (by cases w <;> trivial) (start_count hi w)).2.2.2.1
      refine k ?_
      cases w with
      | micro => show LogOK g.limit (startBatch st).log; unfold startBatch; split
                 · exact logOK_snoc ih (by simp)
                 · exact ih
      | _ => exact ih
    | mount t =>
      simp only [runOp, Option.map_eq_some_iff] at hr
      obtain ⟨s1, h1, h2⟩ := hr; cases h2
      exact quiet (s1 := s1) (by simp [Lp]) (by trivial) (run_goB g h1)
    | destroy e =>
      simp only [runOp, Option.map_eq_some_iff] at hr
      obtain ⟨s1, h1, h2⟩ := hr; cases h2
      exact quiet (s1 := s1) (by simp [Lp]) (by trivial) (run_goB g h1)

/-! ### A flush within the limit -/

omit hg in
theorem isDirtyE_limit (L : Nat) (e : Nat) (m : MS V X R) : isDirtyE ({ g with limit := L } : BG V X R).mg e m = isDirtyE g.mg e m := by
  have h : ∀ (l : List (Dep (Except X V))) (d : DS V X R), checkDepsE ({ g with limit := L } : BG V X R).mg l d = checkDepsE g.mg l d := by
    intro l; induction l with
    | nil => exact fun _ => rfl
    | cons dp l ih =>
      intro d
      unfold checkDepsE
      split
      · split
        · exact ih d
        · rfl
      · dsimp only
        show (if (upd g.x _ d).dver _ = dp.ver then checkDepsE ({ g with limit := L } : BG V X R).mg l (upd g.x _ d) else (true, upd g.x _ d)) = _
        rw [ih]; rfl
  unfold isDirtyE
  split
  · split
    · rfl
    · rw [h]; rfl
  · rfl

omit hg in
/-- Only FlushBatch reads the round limit. -/
theorem stepB_limit (L : Nat) (t : T V X) (ht : t ≠ .flush) (st : BS V X R) : stepB { g with limit := L } t st = stepB g t st := by
  cases t with
  | flush => exact absurd rfl ht
  | exec p => cases p <;> rfl
  | visits es fs =>
    rw [step_visits, step_visits]
    cases es with
    | nil => rfl
    | cons e es => dsimp only; rw [isDirtyE_limit]
  | _ => rfl

omit hg in
theorem interp_congr {g' : BG V X R} {r : T V X → BS V X R → Option (BS V X R)} (hrun : ∀ t st s, r t st = some s → run g' t st = some s) :
    ∀ {p : Pr V X R} {s : BS V X R}, (∀ c k, PCall g' p c k → ∀ a, r c.1 c.2 = some a → run g c.1 c.2 = some a) →
      p.interp r = some s → p.interp (run g) = some s
  | .done _, _, _, h => h
  | .call t st k, s, hc, h => by
    simp only [Pr.interp, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, h1, h2⟩ := h
    exact ⟨a, hc _ _ (.head t st k) a h1, interp_congr hrun (fun c k' h' => hc c k' (.tail (hrun _ _ _ h1) h')) h2⟩

omit hg in
/-- **req batch.depth-limit**: "a flush in which effects re-run fewer than 1000 times in a row completes
  normally". Let the task `t` (a flush, or any operation) end in `s` on the machine with a round limit `L`,
  as large as you like, and let no round of it start after more than `limit` rounds of the same outermost
  flush (`Path … (.flush, h)` are all the states at the start of a round, those of nested flushes included,
  and `h.m.count` is the number of rounds before, `count_ok`). Then it ends in the same state with the limit
  `limit`: the limit changes nothing, and `s` has an exception only if the effects threw one. -/
theorem limit_free (L : Nat) (hL : g.limit ≤ L) {t : T V X} {st s : BS V X R} (h : run { g with limit := L } t st = some s)
    (hw : ∀ h, Path { g with limit := L } (fun _ _ => True) (t, st) (.flush, h) → h.m.sched ≠ [] → h.m.count ≤ g.limit) :
    run g t st = some s := by
  obtain ⟨n, hn⟩ := (run_iff _).1 h
  clear h
  induction n generalizing t st s with
  | zero => simp [goB] at hn
  | succ n ih =>
    rw [goB] at hn
    have hstep : stepB { g with limit := L } t st = stepB g t st := by
      by_cases ht : t = .flush
      · subst ht
        rw [step_flush, step_flush]
        by_cases hs : st.m.sched = []
        · simp only [hs, ↓reduceIte]
        · have h1 := hw st (.refl _) hs
          have h2 : ¬ g.limit < st.m.count := by omega
          have h3 : ¬ L < st.m.count := by omega
          simp only [hs, ↓reduceIte, h2, h3]
      · exact stepB_limit L t ht st
    rw [run_eq, ← hstep]
    exact interp_congr (g' := { g with limit := L }) (fun _ _ _ h => run_goB _ h)
      (fun c k hc a ha => ih (fun h hp hs => hw h (.step trivial ⟨k, hc⟩ hp) hs) ha) hn

/-! ### Exceeding the limit -/

/-- A task only appends to the log. -/
theorem log_ok {t : T V X} {st s : BS V X R} (h : run g t st = some s) (hb : Bs g st) (hp : Pre t st) : ∃ l, s.log = st.log ++ l := by
  have p := task_ok hg h hb hp
  cases t with
  | run e => exact p.1.log
  | exec e => exact p.1.log
  | visits es fs => exact p.1.log
  | round => exact p.1.log
  | _ => exact (Sm.pg p).log

/-- InvokeErrorBoundary throws, if at all, the exception that it was given: a boundary that takes the
  exception does not fail (`handled`), and one that has neither `onerror` nor `failed` passes it on. -/
theorem up_err {x : Err X} : ∀ (n : Nat) {a : Option Nat} {st s : BS V X R}, (∀ e, a = some e → e < n) → Bs g st →
    run g (.up x a) st = some s → s.err = none ∨ s.err = some x := by
  intro n
  induction n with
  | zero =>
    intro a st s ha hb h
    cases a with
    | none => rw [up_none x .root] at h; cases h; exact .inr rfl
    | some e => exact absurd (ha e rfl) (Nat.not_lt_zero _)
  | succ n ih =>
    intro a st s ha hb h
    cases a with
    | none => rw [up_none x .root] at h; cases h; exact .inr rfl
    | some e =>
      have hp : ∀ p, parentOf st.m e = some p → p < n := by
        intro p hp
        unfold parentOf at hp
        cases hr : st.m.effs e with
        | none => rw [hr] at hp; cases hp
        | some r => rw [hr] at hp; have := (hb.ti.lt e r p hr hp).1; have := ha e rfl; omega
      cases hl : liveB g st e with
      | false =>
        rw [run_eq, step_up] at h; simp only [hl, Bool.false_eq_true, ↓reduceIte, interp_perform] at h
        exact ih hp hb h
      | true =>
        rw [up_live x hl] at h
        split at h
        · rename_i hr
          by_cases ha : ableB g st.m e = true
          · rw [Option.bind_eq_some_iff] at h
            obtain ⟨s1, h1, h2⟩ := h
            have he := (handled hg h1 hb ⟨hl, hr, ha⟩).1
            rw [he] at h2; cases h2; exact .inl he
          · have h1 : run g (.handle e x) st = some ((st.emit (.pass e x)).throwing (some x)) := by
              rw [run_eq, step_handle]; dsimp only
              have : ¬ (match st.m.effs e with | some r => (g.handler r.t).able | none => false) = true := ha
              rw [ite_eq_right (by exact this)]; rfl
            rw [h1] at h
            rw [Option.bind_some] at h
            exact ih (st := ((st.emit (.pass e x)).throwing (some x)).throwing none) hp ⟨hb.good, hb.vi, hb.ti, hb.stk, rfl⟩ h
        · cases h; exact .inr rfl

/-- The same for InvokeErrorBoundary; its result is `none` if the starting effect is destroyed. -/
theorem invoke_err {x : Err X} {a : Option Nat} {st s : BS V X R} (hb : Bs g st) (h : run g (.invoke x a) st = some s) :
    s.err = none ∨ s.err = some x := by
  rw [run_eq, step_invoke] at h
  cases a with
  | none => rw [interp_perform] at h; exact up_err hg 0 (a := none) (by simp) hb h
  | some e =>
    dsimp only at h
    split at h
    · cases h; exact .inl hb.err
    · rw [interp_perform] at h; exact up_err hg (e + 1) (a := some e) (fun _ h => by cases h; exact Nat.lt_succ_self _) hb h

omit hg in
/-- **req batch.depth-exceeded** (last sentence): above the hard limit the flush ends at once with
  `effect_update_depth_exceeded`, and no boundary gets it: the only events are the round, the creation of the
  error and the end of the batch. -/
theorem depth_hard {st : BS V X R} (hs : st.m.sched ≠ []) (hl : g.limit < st.m.count) (hh : g.hard < st.m.count) :
    ∃ s, run g .flush st = some s ∧ s.err = some .depth ∧ s.log = st.log ++ [.round, .exceeded, .dropped] ∧ s.m.sched = [] ∧ s.tasks = st.tasks := by
  refine ⟨dropB st.m.frames (((tick st).emit .exceeded).throwing (some .depth)), ?_, rfl, by simp [dropB, tick, BS.emit, BS.throwing], rfl, rfl⟩
  rw [run_eq, step_flush]; simp only [hs, hl, hh, ↓reduceIte]; rfl

omit hg in
/-- Below the hard limit the flush performs InvokeErrorBoundary with the last scheduled effect (step 5.a.iii
  of sec-processbatch); it ends if that throws, and otherwise goes on with the round. -/
theorem depth_step {st : BS V X R} (hs : st.m.sched ≠ []) (hl : g.limit < st.m.count) (hh : ¬ g.hard < st.m.count) :
    run g .flush st = (run g (.invoke .depth (some (st.m.sched.getLast hs))) ((tick st).emit .exceeded)).bind (fun s =>
      if s.err.isSome then some (dropB st.m.frames s) else (run g .round s).bind (fun s =>
        if s.err.isSome then some (dropB st.m.frames s) else run g .flush s)) := by
  rw [run_eq, step_flush]; simp only [hs, hl, hh, ↓reduceIte]
  rw [interp_bind, interp_perform, List.getLast?_eq_some_getLast hs]
  congr 1; funext s; split
  · rfl
  · rw [interp_bind, interp_perform]; congr 1; funext s; split
    · rfl
    · rw [interp_perform]

/-- **req batch.depth-exceeded-boundary.** Between the round limit and the hard limit, the error of a flush
  goes to the nearest live boundary `b` of the effect scheduled last (`Nearest`, `Nearest.spec`): the next
  event after the creation of the error is that `b` gets it. If `b` has an `onerror` or a `failed` snippet
  (`ableB`), it handles the error, its boundary task is queued, and the flush goes on with the round. -/
theorem depth_boundary {st s : BS V X R} (hb : Bs g st) (hs : st.m.sched ≠ []) (hl : g.limit < st.m.count) (hh : ¬ g.hard < st.m.count)
    {b : Nat} (hd : st.m.dead (st.m.sched.getLast hs) = false) (hn : Nearest g st (some (st.m.sched.getLast hs)) b) (hr : ranB st.m b = true)
    (h : run g .flush st = some s) :
    (∃ l, s.log = st.log ++ [.round, .exceeded, .pass b .depth] ++ l) ∧
    (ableB g st.m b = true → ∃ s1, run g (.handle b .depth) ((tick st).emit .exceeded) = some s1 ∧ s1.err = none ∧
      (∃ ts, s1.tasks = ts ++ [(b, .depth)]) ∧ run g .flush st = (run g .round s1).bind (fun s => if s.err.isSome then some (dropB st.m.frames s) else run g .flush s)) := by
  have hb1 : Bs g ((tick st).emit .exceeded) := ⟨⟨hb.good.1, hb.good.2.1, hb.good.2.2.1, hb.good.2.2.2⟩, ⟨hb.vi.1, hb.vi.2⟩, ⟨hb.ti.lt, hb.ti.kid⟩, hb.stk, hb.err⟩
  have hn1 : Nearest g ((tick st).emit .exceeded) (some (st.m.sched.getLast hs)) b := hn.congr (st := st) (st' := (tick st).emit .exceeded) (fun _ => rfl) (fun _ => rfl)
  have hinv := invoke_nearest (g := g) (st := (tick st).emit .exceeded) .depth hd hn1 hr
  have h0 := h
  rw [depth_step hs hl hh, Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, h2⟩ := h
  have h1' := h1
  rw [hinv, Option.bind_eq_some_iff] at h1
  obtain ⟨s2, h3, h4⟩ := h1
  obtain ⟨l2, hl2⟩ := handle_log hg h3 hb1
  have p2 := task_ok hg h3 hb1 trivial
  have b2 : Bs g (s2.throwing none) := Sm.bs (s := s2.throwing none) p2 hb1 rfl
  have q1 := task_ok hg h1' hb1 trivial
  constructor
  · have e1 : ∃ l, s1.log = s2.log ++ l := by
      split at h4
      · cases h4; exact ⟨[], by simp⟩
      · exact log_ok hg (st := s2.throwing none) h4 b2 trivial
    have e2 : ∃ l, s.log = s1.log ++ l := by
      split at h2
      · cases h2; exact ⟨[.dropped], rfl⟩
      · rename_i he
        have he : s1.err = none := by simpa using he
        rw [Option.bind_eq_some_iff] at h2
        obtain ⟨s3, h5, h6⟩ := h2
        have b1 := Sm.bs q1 hb1 he
        obtain ⟨l3, hl3⟩ := log_ok hg h5 b1 trivial
        split at h6
        · cases h6; exact ⟨l3 ++ [.dropped], by simp [dropB, hl3]⟩
        · rename_i he3
          have p := task_ok hg h5 b1 trivial
          obtain ⟨l4, hl4⟩ := log_ok hg h6 (Bs.of b1 p.1 (fun x hx => by rw [← sk_e p.2.1]; exact hx) (by simpa using he3)) trivial
          exact ⟨l3 ++ l4, by rw [hl4, hl3, List.append_assoc]⟩
    obtain ⟨l3, hl3⟩ := e1; obtain ⟨l4, hl4⟩ := e2
    exact ⟨l2 ++ l3 ++ l4, by rw [hl4, hl3, hl2]; simp [tick, BS.emit]⟩
  · intro ha
    obtain ⟨he, _, hts⟩ := handled hg h3 hb1 ⟨hn1.spec.1, hr, ha⟩
    refine ⟨s2, h3, he, hts, ?_⟩
    rw [depth_step hs hl hh, hinv, h3]; simp [he]

/-- Without a live boundary the error ends the flush. -/
theorem depth_unhandled {st : BS V X R} (hs : st.m.sched ≠ []) (hl : g.limit < st.m.count) (hd : st.m.dead (st.m.sched.getLast hs) = false)
    (hn : NoLive g st (some (st.m.sched.getLast hs))) :
    ∃ s, run g .flush st = some s ∧ s.err = some .depth ∧ s.log = st.log ++ [.round, .exceeded, .dropped] ∧ s.m.sched = [] ∧ s.tasks = st.tasks := by
  by_cases hh : g.hard < st.m.count
  · exact depth_hard hs hl hh
  · have hn1 : NoLive g ((tick st).emit .exceeded) (some (st.m.sched.getLast hs)) := hn.congr (st := st) (st' := (tick st).emit .exceeded) (fun _ => rfl) (fun _ => rfl)
    refine ⟨dropB st.m.frames (((tick st).emit .exceeded).throwing (some .depth)), ?_, rfl, by simp [dropB, tick, BS.emit, BS.throwing], rfl, rfl⟩
    rw [depth_step hs hl hh, invoke_none .depth (fun p hp => by cases hp; exact hd) hn1]; rfl

/-- One FlushBatch goes on with the next round. -/
def Rounds : T V X → T V X → Prop := fun a b => a = .flush ∧ b = .flush

/-- "Effects keep invalidating each other or themselves": before every round that the flush reaches, an effect
  is scheduled, and no round ends with an unhandled exception of a function. -/
structure Unsettled (g : BG V X R) (st : BS V X R) : Prop where
  pending : ∀ h, Path g Rounds (.flush, st) (.flush, h) → h.m.sched ≠ []
  quiet : ∀ h h1 h2, Path g Rounds (.flush, st) (.flush, h) → DCall g (.flush, h) (.round, h1) → run g .round h1 = some h2 → h2.err = none

/-- **req batch.depth-exceeded** (first sentence): a flush that never settles ends by throwing
  `effect_update_depth_exceeded`, whether boundaries handled the error before or not. `flush_total`
  (`Pkg07Reactivity04Term.lean`) shows that it ends (the hypothesis `h`), and `depth_thrown` that the
  operation that performed the flush throws the error. -/
theorem never_settles {st s : BS V X R} (hb : Bs g st) (hu : Unsettled g st) (h : run g .flush st = some s) :
    s.err = some .depth ∧ .exceeded ∈ s.log ∧ s.m.sched = [] := by
  have main : s.err = some .depth ∧ .exceeded ∈ s.log := by
    obtain ⟨n, hn⟩ := (run_iff _).1 h
    clear h
    induction n generalizing st with
    | zero => simp [goB] at hn
    | succ n ih =>
      have hs := hu.pending st (.refl _)
      have key : ∀ p : Pr V X R, (∀ c k, PCall g p c k → DCall g (.flush, st) c) → ∀ s1 : BS V X R, Bs g s1 →
          p = (perform .round s1).bind (fun s => if s.err.isSome then .done (dropB st.m.frames s) else perform .flush s) →
          p.interp (goB g n) = some s → s.err = some .depth ∧ .exceeded ∈ s.log := by
        intro p hc s1 hb1 hp h
        subst hp
        rw [interp_bind, interp_perform, Option.bind_eq_some_iff] at h
        obtain ⟨s2, h2, h3⟩ := h
        have h2 := run_goB g h2
        have he := hu.quiet st s1 s2 (.refl _) (hc _ _ (.head _ _ _)) h2
        have hd2 : DCall g (.flush, st) (.flush, s2) := hc _ (fun s => .done s) (.tail h2 (by
          show PCall g (if s2.err.isSome then _ else _) _ _; rw [he]; exact .head _ _ _))
        rw [he] at h3
        have p := task_ok hg h2 hb1 trivial
        exact ih (Bs.of hb1 p.1 (fun x hx => by rw [← sk_e p.2.1]; exact hx) he)
          ⟨fun h hp => hu.pending h (.step ⟨rfl, rfl⟩ hd2 hp), fun h h1 h2 hp => hu.quiet h h1 h2 (.step ⟨rfl, rfl⟩ hd2 hp)⟩ (by simpa using h3)
      have hcall : ∀ c k, PCall g (stepB g .flush st) c k → DCall g (.flush, st) c := fun c k h => ⟨k, h⟩
      rw [goB] at hn
      rw [step_flush] at hn hcall
      simp only [hs, ↓reduceIte] at hn hcall
      have hb1 : Bs g ((tick st).emit .exceeded) := ⟨⟨hb.good.1, hb.good.2.1, hb.good.2.2.1, hb.good.2.2.2⟩, ⟨hb.vi.1, hb.vi.2⟩, ⟨hb.ti.lt, hb.ti.kid⟩, hb.stk, hb.err⟩
      split at hn
      · rename_i hl
        simp only [hl, ↓reduceIte] at hcall
        split at hn
        · cases hn; exact ⟨rfl, by simp [dropB, BS.emit, BS.throwing]⟩
        · rename_i hh
          simp only [hh, ↓reduceIte] at hcall
          rw [interp_bind, interp_perform, Option.bind_eq_some_iff] at hn
          obtain ⟨s1, h1, h2⟩ := hn
          have h1 := run_goB g h1
          have p1 := task_ok hg h1 hb1 trivial
          rcases invoke_err hg hb1 h1 with he | he
          · rw [he] at h2
            exact key _ (fun c k h => hcall c k (.tail h1 (by show PCall g (if s1.err.isSome then _ else _) _ _; rw [he]; exact h))) s1 (Sm.bs p1 hb1 he) rfl h2
          · rw [he] at h2; cases h2
            obtain ⟨l, hl⟩ := (Sm.pg p1).log
            exact ⟨he, by simp [dropB, hl, BS.emit]⟩
      · rename_i hl
        simp only [hl, ↓reduceIte] at hcall
        exact key _ hcall (tick st) ⟨⟨hb.good.1, hb.good.2.1, hb.good.2.2.1, hb.good.2.2.2⟩, ⟨hb.vi.1, hb.vi.2⟩, ⟨hb.ti.lt, hb.ti.kid⟩, hb.stk, hb.err⟩ rfl hn
  exact ⟨main.1, main.2, (flush_drops hg h (by rw [main.1]; simp) hb).1⟩

end SvelteReactivity.Pkg07Reactivity04
