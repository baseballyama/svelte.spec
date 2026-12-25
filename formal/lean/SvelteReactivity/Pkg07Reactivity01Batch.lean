/-
  Annex D.1, package 07-reactivity-01: the batch that a write creates and the flush that ends it, on
  the extended machine (req batch.microtask, req batch.settled, req reactivity.inv.batching).

  * `Gone b st`: the batch with number `b` is not the current batch any more, and never is again
    (`go_batch`).
  * `go_quiet`: an operation in progress runs an effect that existed before it only in a round of a
    flush; `go_closes`: a flush that returns normally ends the batch.
  * `round_visits`: a round that ends without an exception has run every effect that waited in it,
    unless the effect was destroyed or IsDirty found it clean when its turn came.

  Clause references: sec-ensurebatch, sec-flushbatch, sec-processbatch, sec-runusereffects.
-/
import SvelteReactivity.Pkg07Reactivity01Nested

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity01

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- The batch with number `b` existed and is no longer the current batch (sec-currentbatch): a flush
  has processed it or dropped it. -/
def Gone (b : Nat) (st : MS V X R) : Prop := b < st.bid ∨ (b ≤ st.bid ∧ st.bopen = false)

/-- What an elementary operation does to the current batch: nothing, or EnsureBatch
  (sec-ensurebatch). -/
def SameB (st S : MS V X R) : Prop :=
  (S.bid = st.bid ∧ S.bopen = st.bopen) ∨ (st.bopen = false ∧ S.bopen = true ∧ S.bid = st.bid + 1)

theorem SameB.refl (st : MS V X R) : SameB st st := .inl ⟨rfl, rfl⟩

theorem SameB.of_eq {st S : MS V X R} (h1 : S.bid = st.bid) (h2 : S.bopen = st.bopen) : SameB st S := .inl ⟨h1, h2⟩

theorem SameB.trans {a b c : MS V X R} (h1 : SameB a b) (h2 : SameB b c) : SameB a c := by
  unfold SameB at *
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1', h1''⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2', h2''⟩
  · exact .inl ⟨by omega, by rw [h2', h1']⟩
  · exact .inr ⟨by rw [← h1', h2], h2', by omega⟩
  · exact .inr ⟨h1, by rw [h2', h1'], by omega⟩
  · rw [h1'] at h2; cases h2

theorem SameB.gone {st S : MS V X R} (h : SameB st S) {b : Nat} (hb : Gone b st) : Gone b S := by
  unfold Gone at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2]; exact hb
  · left; rcases hb with h | ⟨h, _⟩ <;> omega

theorem ensureBatch_b (st : MS V X R) : SameB st (ensureBatch st) := by
  unfold ensureBatch
  split
  · exact .refl st
  · rename_i h; exact .inr ⟨by simpa using h, rfl, rfl⟩

theorem schedule_b (st : MS V X R) (e : Nat) : SameB st (schedule st e) := by
  obtain ⟨l, h, _⟩ := schedule_eq st e; rw [h]; exact .of_eq rfl rfl

theorem markAll_b (st : MS V X R) (x : Sig) : SameB st (markAll st x) := by
  obtain ⟨l, h, _⟩ := markAll_eq st x; rw [h]; exact .of_eq rfl rfl

theorem markRun_b (st : MS V X R) (x : Sig) : SameB st (markRun st x) := by
  obtain ⟨l, h, _⟩ := markRun_eq st x; rw [h]; exact .of_eq rfl rfl

theorem addWrite_b (st : MS V X R) (i : Nat) : SameB st (addWrite st i) := by
  obtain ⟨l, h, _⟩ := addWrite_eq st i; rw [h]; exact .of_eq rfl rfl

theorem wr_b (b : Bool) (st : MS V X R) (i : Nat) (v : V) : SameB st (wr g b st i v) := by
  unfold wr
  split
  · exact .refl st
  split
  · exact .of_eq rfl rfl
  dsimp only
  have h1 : SameB st ({ ensureBatch st with d := setS g.x i v (ensureBatch st).d, bws := (ensureBatch st).bws ++ [((ensureBatch st).bid, i, v)] } : MS V X R) :=
    (ensureBatch_b st).trans (.of_eq rfl rfl)
  split
  · exact (h1.trans (markRun_b _ _)).trans (addWrite_b _ _)
  · exact h1.trans (markAll_b _ _)

theorem wrList_b (ws : List (Nat × V)) : ∀ st : MS V X R, SameB st (wrList g ws st) := by
  induction ws with
  | nil => intro st; exact .refl st
  | cons p ws ih => intro st; exact (wr_b g false st p.1 p.2).trans (ih _)

theorem drainD_b (st : MS V X R) : SameB st (drainD g st) :=
  (SameB.of_eq (S := { st with d := { st.d with lw := [] } }) rfl rfl).trans (wrList_b g _ _)

theorem readE_b (t : Bool) (s : Sig) (st : MS V X R) : SameB st (readE g t s st).1 := by
  unfold readE
  refine SameB.trans ?_ (drainD_b g _)
  split
  · unfold recordTop; split <;> exact .of_eq rfl rfl
  · exact .of_eq rfl rfl

theorem asgE_b (d : Nat) (w : V) (st : MS V X R) : SameB st (asgE g d w st) := by
  unfold asgE
  refine SameB.trans ?_ (drainD_b g _)
  dsimp only
  split
  · exact .of_eq rfl rfl
  · exact (SameB.of_eq (S := { st with d := assignStep g.x (upd g.x d st.d) d w }) rfl rfl).trans
      ((ensureBatch_b _).trans (markRun_b _ _))

theorem abortE_b (why : Why) (e : Nat) (st : MS V X R) : SameB st (abortE g why e st) := by
  unfold abortE
  split
  · split
    · exact (SameB.of_eq (S := { st with effs := _, ev := _ }) rfl rfl).trans (wrList_b g _ _)
    · exact .refl st
  · exact .refl st

theorem teardownE_b (e : Nat) (st : MS V X R) : SameB st (teardownE g e st) := by
  unfold teardownE
  split
  · split
    · exact (SameB.of_eq (S := { st with effs := _, ev := _ }) rfl rfl).trans (wrList_b g _ _)
    · exact .refl st
  · exact .refl st

theorem startRun_b (e : Nat) (st : MS V X R) : SameB st (startRun g e st) := by
  unfold startRun
  dsimp only
  split
  · exact (abortE_b g .rerun e st).trans (.of_eq rfl rfl)
  · exact abortE_b g .rerun e st

theorem commitRun_b (td : Option (List (Nat × V))) (st : MS V X R) : SameB st (commitRun g td st) := by
  unfold commitRun
  split
  · exact .refl st
  · dsimp only
    split
    · exact .of_eq rfl rfl
    · split
      · split
        · exact (SameB.of_eq (S := { st with stk := _, held := _, ev := _ }) rfl rfl).trans (wrList_b g _ _)
        · exact .of_eq rfl rfl
      · split
        · exact (SameB.of_eq (S := { st with stk := _, held := _, ev := _, effs := _ }) rfl rfl).trans (schedule_b _ _)
        · exact .of_eq rfl rfl

theorem abruptRun_b (st : MS V X R) : SameB st (abruptRun st) := by
  unfold abruptRun
  split
  · exact .of_eq rfl rfl
  · dsimp only
    split
    · exact .of_eq rfl rfl
    · split <;> exact .of_eq rfl rfl

theorem setRq_b (st : MS V X R) : SameB st (setRq st) := by unfold setRq; split <;> exact .of_eq rfl rfl
theorem attach_b (p : Option Nat) (c : Nat) (st : MS V X R) : SameB st (attach p c st) := by
  unfold attach
  split
  · split <;> exact .of_eq rfl rfl
  · exact .refl st
theorem clearKids_b (e : Nat) (st : MS V X R) : SameB st (clearKids e st) := by unfold clearKids; split <;> exact .of_eq rfl rfl
theorem detach_b (e : Nat) (st : MS V X R) : SameB st (detach e st) := by unfold detach; split <;> exact .of_eq rfl rfl
theorem unlink_b (e : Nat) (st : MS V X R) : SameB st (unlink e st) := by
  unfold unlink
  split
  · split
    · split <;> exact .of_eq rfl rfl
    · exact .refl st
  · exact .refl st
theorem kill_b (e : Nat) (st : MS V X R) : SameB st (kill e st) := by unfold kill; split <;> exact .of_eq rfl rfl
theorem markDead_b (e : Nat) (st : MS V X R) : SameB st (markDead e st) := (unlink_b e st).trans (kill_b e _)

theorem isDirtyE_b (e : Nat) (st : MS V X R) : SameB st (isDirtyE g e st).2 := by
  unfold isDirtyE
  split
  · split
    · exact .refl st
    · exact (SameB.of_eq (S := { st with d := _ }) rfl rfl).trans (drainD_b g _)
  · exact .refl st

/-- **A batch that is gone stays gone** (sec-currentbatch, sec-ensurebatch): no task of the machine makes
  a batch current again; EnsureBatch creates a batch with a new number. -/
theorem go_batch (n : Nat) : ∀ (t : Task V X) (st : MS V X R) (b : Nat), Gone b st → Gone b (go g n t st) := by
  induction n with
  | zero => intro t st b h; exact h
  | succ n ih =>
    intro t st b h
    cases t with
    | runE e =>
      rw [go]
      split
      · exact h
      · rename_i r _
        split
        · exact h
        · have h2 := (teardownE_b g e _).gone (ih (.destroyKids r.kids) _ b ((clearKids_b e st).gone h))
          dsimp only
          split
          · exact h2
          · exact ih _ _ b ((startRun_b g e _).gone h2)
    | exec p =>
      cases p with
      | done td => rw [go]; exact (commitRun_b g td st).gone h
      | throw => rw [go]; exact (abruptRun_b st).gone h
      | read s k => rw [go]; exact ih _ _ b ((readE_b g _ s st).gone h)
      | readU s k => rw [go]; exact ih _ _ b ((readE_b g _ s st).gone h)
      | write i v next => rw [go]; exact ih _ _ b ((wr_b g _ st i v).gone h)
      | assign d v next => rw [go]; exact ih _ _ b ((asgE_b g d v st).gone h)
      | signal next => rw [go]; exact ih _ _ b ((setRq_b st).gone h)
      | tracking k => rw [go]; exact ih _ _ b h
      | spawn t next =>
        rw [go]
        have h1 := ih (.spawn t) st b h
        split
        · exact (abruptRun_b _).gone h1
        · exact ih _ _ b h1
      | flush next =>
        rw [go]
        have h1 := ih .flush st b h
        split
        · exact (abruptRun_b _).gone h1
        · exact ih _ _ b h1
    | spawn t =>
      rw [go]
      split
      · exact h
      · have h1 : Gone b (create t st) := h
        dsimp only
        split
        · exact (attach_b _ _ _).gone ((schedule_b _ _).gone ((ensureBatch_b _).gone h1))
        · have h2 := ih (.exec (g.prog t)) _ b ((startRun_b g st.next _).gone h1)
          split
          · exact ih _ _ b h2
          · exact (attach_b _ _ _).gone h2
    | destroyE e =>
      rw [go]
      split
      · exact h
      · split
        · exact h
        · exact (markDead_b e _).gone ((teardownE_b g e _).gone (ih _ _ b ((clearKids_b e st).gone h)))
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact h
      | cons c cs =>
        rw [go]
        have h1 := (abortE_b g .destroy c st).gone h
        split
        · split
          · exact ih _ _ b ((detach_b c _).gone h1)
          · exact ih _ _ b (ih _ _ b h1)
        · exact ih _ _ b h1
    | flush =>
      rw [go]
      split
      · exact h
      split
      · exact h
      split
      · rcases h with h | h
        · exact .inl h
        · exact .inr ⟨h.1, rfl⟩
      split
      · exact h
      · exact ih _ _ b (ih _ _ b h)
    | round =>
      rw [go]
      split
      · exact h
      split
      · exact h
      · exact h
      · dsimp only
        split
        · split
          · exact ih _ _ b (ih _ _ b ((isDirtyE_b g _ _).gone h))
          · exact ih _ _ b ((isDirtyE_b g _ _).gone h)
        · exact ih _ _ b h

theorem schedule_same (st : MS V X R) (e : Nat) :
    (schedule st e).next = st.next ∧ (schedule st e).count = st.count ∧ (schedule st e).ev = st.ev := by
  unfold schedule; split <;> exact ⟨rfl, rfl, rfl⟩

/-- The end of a run (steps 7 and 8 of sec-runeffect) creates no effect, makes no round and starts no
  run. -/
theorem commitRun_same (td : Option (List (Nat × V))) {st : MS V X R} (hs : Good g st) :
    (commitRun g td st).next = st.next ∧ (commitRun g td st).count = st.count ∧
      ∃ l, (commitRun g td st).ev = st.ev ++ l ∧ ∀ e k, MEv.start e k ∉ l := by
  unfold commitRun
  split
  · exact ⟨rfl, rfl, [], by simp, by simp⟩
  · rename_i f fs _
    dsimp only
    split
    · exact ⟨rfl, rfl, [], by simp, by simp⟩
    · split
      · split
        · rename_i ws
          have k := wrList_keep g ws (st := { st with stk := passW g f st fs, held := st.held.filter (fun x => x ≠ f.e), ev := st.ev ++ [MEv.stop f.e true f.rq] ++ [MEv.teardown f.e] }) ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
          refine ⟨k.next, k.count, [MEv.stop f.e true f.rq, MEv.teardown f.e], ?_, by simp⟩
          exact ((wrList_stk g ws _).2).trans (by simp)
        · exact ⟨rfl, rfl, [_], rfl, by simp⟩
      · split
        · exact ⟨(schedule_same _ _).1, (schedule_same _ _).2.1, [_], (schedule_same _ _).2.2, by simp⟩
        · exact ⟨rfl, rfl, [_], rfl, by simp⟩

/-- The tasks other than a round and the re-run of an effect, which a round makes. -/
def outside : Task V X → Bool
  | .runE _ => false
  | .round => false
  | _ => true

/-- What `go_quiet` says: a round of a flush was made, or only new effects started a run
  (req batch.microtask). -/
def Quiet (a b : MS V X R) : Prop :=
  ∃ l, b.ev = a.ev ++ l ∧ (a.count < b.count ∨ (a.next ≤ b.next ∧ ∀ e k, MEv.start e k ∈ l → a.next ≤ e))

/-- **Effects run in rounds** (req batch.microtask, req reactivity.inv.batching): while a function runs,
  an effect is created or destroyed, or a flush is performed, an effect that existed before starts a
  run only in a round of a flush, which the round counter counts. -/
theorem go_quiet (hg : g.x.Acyclic) (n : Nat) : ∀ (t : Task V X) (st : MS V X R), outside t = true → Good g st →
    Quiet st (go g n t st) := by
  induction n with
  | zero => intro t st _ _; exact ⟨[], by simp [go], .inr ⟨Nat.le_refl _, by simp⟩⟩
  | succ n ih =>
    -- an elementary operation, then the rest
    have refl : ∀ st : MS V X R, Quiet st st :=
      fun st => ⟨[], by simp, .inr ⟨Nat.le_refl _, by simp⟩⟩
    have trans : ∀ {a b c : MS V X R}, Post g b c → Quiet a b → Quiet b c → a.count ≤ b.count → Quiet a c := by
      intro a b c hp h1 h2 hab
      obtain ⟨l1, e1, s1⟩ := h1
      obtain ⟨l2, e2, s2⟩ := h2
      refine ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], ?_⟩
      rcases s1 with s1 | ⟨n1, s1⟩
      · exact .inl (Nat.lt_of_lt_of_le s1 hp.cnt)
      rcases s2 with s2 | ⟨n2, s2⟩
      · exact .inl (Nat.lt_of_le_of_lt hab s2)
      · refine .inr ⟨Nat.le_trans n1 n2, fun e k h => ?_⟩
        rcases List.mem_append.mp h with h | h
        · exact s1 e k h
        · exact Nat.le_trans n1 (s2 e k h)
    have keep : ∀ {a b : MS V X R}, Keep g a b → Quiet a b :=
      fun k => ⟨k.ev.choose, k.ev.choose_spec.1,
        .inr ⟨by rw [k.next]; exact Nat.le_refl _, fun e n h => absurd h (k.ev.choose_spec.2.2 e n)⟩⟩
    have abr : ∀ {b : MS V X R}, Good g b → Quiet b (abruptRun b) := by
      intro b _
      unfold abruptRun
      split
      · exact ⟨[], by simp, .inr ⟨Nat.le_refl _, by simp⟩⟩
      · dsimp only
        split
        · exact ⟨[_], rfl, .inr ⟨Nat.le_refl _, by simp⟩⟩
        · split <;> exact ⟨[_], rfl, .inr ⟨Nat.le_refl _, by simp⟩⟩
    -- the first run of a new effect
    intro t st ho hs
    have pst := go_post g hg
    cases t with
    | runE e => cases ho
    | round => cases ho
    | exec p =>
      have op : ∀ (next : EP V X) (S : MS V X R), Keep g st S → Quiet st (go g n (.exec next) S) := fun next S k =>
        trans (pst n (.exec next) k.good).1 (keep k) (ih (.exec next) S rfl k.good) (by rw [k.count]; exact Nat.le_refl _)
      cases p with
      | done td =>
        rw [go]
        obtain ⟨h1, _, l, h2, h3⟩ := commitRun_same g td hs
        exact ⟨l, h2, .inr ⟨Nat.le_of_eq h1.symm, fun e k h => absurd h (h3 e k)⟩⟩
      | throw => rw [go]; exact abr hs
      | read s k => rw [go]; exact op _ _ (readE_keep g hg hs _ s)
      | readU s k => rw [go]; exact op _ _ (readE_keep g hg hs _ s)
      | write i v next => rw [go]; exact op _ _ (wr_keep g hs _ i v)
      | assign d v next => rw [go]; exact op _ _ (asgE_keep g hg hs d v)
      | signal next => rw [go]; exact op _ _ (setRq_keep g hs)
      | tracking k => rw [go]; exact ih _ st rfl hs
      | spawn t next =>
        rw [go]
        have p1 := (pst n (.spawn t) hs).1
        have h1 := ih (.spawn t) st rfl hs
        split
        · exact trans (abruptRun_ok g hg p1.good).1 h1 (abr p1.good) p1.cnt
        · exact trans (pst n (.exec next) p1.good).1 h1 (ih _ _ rfl p1.good) p1.cnt
      | flush next =>
        rw [go]
        have p1 := (pst n .flush hs).1
        have h1 := ih .flush st rfl hs
        split
        · exact trans (abruptRun_ok g hg p1.good).1 h1 (abr p1.good) p1.cnt
        · exact trans (pst n (.exec next) p1.good).1 h1 (ih _ _ rfl p1.good) p1.cnt
    | spawn t =>
      rw [go]
      split
      · exact refl st
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        obtain ⟨p1, _, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he)) t
        have h1 : Quiet st (create t st) := ⟨[_], rfl, .inr ⟨Nat.le_succ _, by simp⟩⟩
        dsimp only
        split
        · have k1 := ensureBatch_keep g p1.good
          have k2 := schedule_keep g k1.good st.next
          have k3 := attach_keep g hg k2.good (topEff st) st.next
          have k := (k1.trans g k2).trans g k3
          exact trans k.post h1 (keep k) (Nat.le_refl _)
        · have p3 := startRun_ok g hg p1.good hl1 (gi_all g p1.good (E := st.next :: List.range (create t st).next) (fun e he => List.mem_cons_of_mem _ (List.mem_range.mpr he)))
          have h3 : Quiet st (startRun g st.next (create t st)) := by
            have k1 := abortE_keep g p1.good .rerun st.next
            obtain ⟨l1, e1, s1⟩ := trans k1.post h1 (keep k1) (Nat.le_refl _)
            unfold startRun
            dsimp only
            split
            · rename_i r1 _
              refine ⟨l1 ++ [MEv.start st.next r1.runs], by rw [← List.append_assoc, ← e1], ?_⟩
              rcases s1 with s1 | ⟨n1, s1⟩
              · exact .inl s1
              · refine .inr ⟨n1, fun e k h => ?_⟩
                rcases List.mem_append.mp h with h | h
                · exact s1 e k h
                · simp at h; exact Nat.le_of_eq h.1.symm
            · exact ⟨l1, e1, s1⟩
          have p4 := (pst n (.exec (g.prog t)) p3.1.good).1
          have h4 := trans p4 h3 (ih (.exec (g.prog t)) _ rfl p3.1.good) (Nat.le_trans p1.cnt p3.1.cnt)
          have c4 := Nat.le_trans (Nat.le_trans p1.cnt p3.1.cnt) p4.cnt
          split
          · exact trans (pst n (.destroyE st.next) p4.good).1 h4 (ih _ _ rfl p4.good) c4
          · have k5 := attach_keep g hg p4.good (topEff st) st.next
            exact trans k5.post h4 (keep k5) c4
    | destroyE e =>
      rw [go]
      split
      · exact refl st
      · rename_i r hr
        split
        · exact refl st
        · have k0 := clearKids_keep g hs e
          have p1 := (pst n (.destroyKids r.kids) k0.good).1
          have h1 := trans p1 (keep k0) (ih (.destroyKids r.kids) _ rfl k0.good) (by rw [k0.count]; exact Nat.le_refl _)
          have k2 := teardownE_keep g p1.good e
          have k3 := markDead_keep g hg k2.good e
          exact trans (k2.trans g k3).post h1 (keep (k2.trans g k3)) (Nat.le_trans k0.post.cnt p1.cnt)
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact refl st
      | cons c cs =>
        rw [go]
        have k1 := abortE_keep g hs .destroy c
        split
        · split
          · have k2 := detach_keep g k1.good c
            exact trans (pst n (.destroyKids cs) k2.good).1 (keep (k1.trans g k2)) (ih _ _ rfl k2.good) (k1.trans g k2).post.cnt
          · have p2 := (pst n (.destroyE c) k1.good).1
            have h2 := trans p2 (keep k1) (ih (.destroyE c) _ rfl k1.good) k1.post.cnt
            exact trans (pst n (.destroyKids cs) p2.good).1 h2 (ih _ _ rfl p2.good) (Nat.le_trans k1.post.cnt p2.cnt)
        · exact trans (pst n (.destroyKids cs) k1.good).1 (keep k1) (ih _ _ rfl k1.good) k1.post.cnt
    | flush =>
      by_cases hc : g.server = true ∨ st.exc = true ∨ st.sched = [] ∨ g.limit < st.count
      · have : (go g (n + 1) .flush st).ev = st.ev ∧ (go g (n + 1) .flush st).next = st.next := by
          rw [go]
          split
          · exact ⟨rfl, rfl⟩
          split
          · exact ⟨rfl, rfl⟩
          split
          · exact ⟨rfl, rfl⟩
          split
          · exact ⟨rfl, rfl⟩
          · simp_all
        exact ⟨[], by simp [this.1], .inr ⟨Nat.le_of_eq this.2.symm, by simp⟩⟩
      · simp only [not_or, Bool.not_eq_true] at hc
        have pw := (pst (n + 1) .flush hs).1
        rw [flush_step g n hc.1 hc.2.1 hc.2.2.1 hc.2.2.2] at pw ⊢
        have hall := gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he)
        have p1 : Post g st (roundStart g st) := (flushStep_ok g hs (by omega) hall).1
        have p2 := (pst n .round p1.good).1
        have p3 := (pst n .flush p2.good).1
        obtain ⟨l, el, _⟩ := pw.ev
        refine ⟨l, el, .inl ?_⟩
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans p2.cnt p3.cnt)

/-- What `go_closes` says: no round was made, or no batch that existed is current any more
  (sec-flushbatch). -/
def Closes (a S : MS V X R) : Prop := S.count = a.count ∨ ∀ b, b ≤ a.bid → Gone b S

/-- **A flush that returns normally ends the batch** (req batch.microtask, sec-flushbatch step 4), also a
  flush that an effect performs while it is created: if the operation made a round and no exception
  propagates out of it, every batch that existed before it has been flushed. -/
theorem go_closes (hg : g.x.Acyclic) (hsv : g.server = false) (n : Nat) : ∀ (t : Task V X) (st : MS V X R),
    outside t = true → Good g st → (go g n t st).exc = false → Closes st (go g n t st) := by
  induction n with
  | zero => intro t st _ _ h; rw [go] at h; cases h
  | succ n ih =>
    have trans : ∀ {a b c : MS V X R}, Closes a b → Closes b c → (∀ x, Gone x b → Gone x c) → a.bid ≤ b.bid → Closes a c := by
      intro a b c h1 h2 hG hb
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact .inl (h2.trans h1)
        · exact .inr (fun x hx => h2 x (Nat.le_trans hx hb))
      · exact .inr (fun x hx => hG x (h1 x hx))
    have keep : ∀ {a b : MS V X R}, Keep g a b → Closes a b := fun k => .inl k.count
    intro t st ho hs hx
    have pst := go_post g hg
    cases t with
    | runE e => cases ho
    | round => cases ho
    | exec p =>
      have op : ∀ (next : EP V X) (S : MS V X R), Keep g st S → (go g n (.exec next) S).exc = false →
          Closes st (go g n (.exec next) S) := fun next S k h =>
        trans (keep k) (ih (.exec next) S rfl k.good h) (fun x => go_batch g n _ _ x) k.bid
      cases p with
      | done td =>
        rw [go]
        exact .inl (commitRun_same g td hs).2.1
      | throw => rw [go] at hx; rw [(abruptRun_ok g hg hs).2] at hx; cases hx
      | read s k => rw [go] at hx ⊢; exact op _ _ (readE_keep g hg hs _ s) hx
      | readU s k => rw [go] at hx ⊢; exact op _ _ (readE_keep g hg hs _ s) hx
      | write i v next => rw [go] at hx ⊢; exact op _ _ (wr_keep g hs _ i v) hx
      | assign d v next => rw [go] at hx ⊢; exact op _ _ (asgE_keep g hg hs d v) hx
      | signal next => rw [go] at hx ⊢; exact op _ _ (setRq_keep g hs) hx
      | tracking k => rw [go] at hx ⊢; exact ih _ st rfl hs hx
      | spawn t next =>
        rw [go] at hx ⊢
        have p1 := (pst n (.spawn t) hs).1
        cases h1 : (go g n (.spawn t) st).exc with
        | true => simp only [h1, ↓reduceIte] at hx; rw [(abruptRun_ok g hg p1.good).2] at hx; cases hx
        | false =>
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          exact trans (ih (.spawn t) st rfl hs h1) (ih _ _ rfl p1.good hx) (fun x => go_batch g n _ _ x) p1.bid
      | flush next =>
        rw [go] at hx ⊢
        have p1 := (pst n .flush hs).1
        cases h1 : (go g n .flush st).exc with
        | true => simp only [h1, ↓reduceIte] at hx; rw [(abruptRun_ok g hg p1.good).2] at hx; cases hx
        | false =>
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          exact trans (ih .flush st rfl hs h1) (ih _ _ rfl p1.good hx) (fun x => go_batch g n _ _ x) p1.bid
    | spawn t =>
      rw [go, ite_eq_right (by simp [hsv])] at hx ⊢
      obtain ⟨p1, _, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he)) t
      dsimp only at hx ⊢
      split at hx
      · have k1 := ensureBatch_keep g p1.good
        have k2 := schedule_keep g k1.good st.next
        have k3 := attach_keep g hg k2.good (topEff st) st.next
        exact .inl ((k1.trans g k2).trans g k3).count
      · have p3 := startRun_ok g hg p1.good hl1 (gi_all g p1.good (E := st.next :: List.range (create t st).next) (fun e he => List.mem_cons_of_mem _ (List.mem_range.mpr he)))
        have h3 : Closes st (startRun g st.next (create t st)) := by
          refine .inl ?_
          have k1 := abortE_keep g p1.good .rerun st.next
          unfold startRun
          dsimp only
          split <;> exact k1.count
        have p4 := (pst n (.exec (g.prog t)) p3.1.good).1
        split at hx
        · rename_i hx4
          rw [(pst n (.destroyE st.next) p4.good).1.exc hx4] at hx; cases hx
        · rename_i hx4
          simp only [Bool.not_eq_true] at hx4
          rw [ite_eq_right (by simp [hx4])]
          have h4 := trans h3 (ih (.exec (g.prog t)) _ rfl p3.1.good hx4) (fun x => go_batch g n _ _ x) (Nat.le_trans p1.bid p3.1.bid)
          have k5 := attach_keep g hg p4.good (topEff st) st.next
          exact trans h4 (keep k5) (fun x => (attach_b _ _ _).gone) (Nat.le_trans (Nat.le_trans p1.bid p3.1.bid) p4.bid)
    | destroyE e =>
      rw [go] at hx ⊢
      split at hx
      · exact .inl rfl
      · rename_i r hr
        split at hx
        · rename_i hd; rw [ite_eq_left hd]; exact .inl rfl
        · rename_i hd
          rw [ite_eq_right hd]
          have k0 := clearKids_keep g hs e
          have p1 := (pst n (.destroyKids r.kids) k0.good).1
          have k2 := teardownE_keep g p1.good e
          have k3 := markDead_keep g hg k2.good e
          have h1 := excF g (k2.trans g k3).post hx
          have c1 := trans (keep k0) (ih (.destroyKids r.kids) _ rfl k0.good h1) (fun x => go_batch g n _ _ x) k0.bid
          exact trans c1 (keep (k2.trans g k3)) (fun x h => (markDead_b e _).gone ((teardownE_b g e _).gone h)) (Nat.le_trans k0.bid p1.bid)
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact .inl rfl
      | cons c cs =>
        rw [go] at hx ⊢
        have k1 := abortE_keep g hs .destroy c
        split
        · rename_i rc hrc
          simp only [hrc] at hx
          split
          · rename_i hk
            rw [ite_eq_left hk] at hx
            have k2 := detach_keep g k1.good c
            exact trans (keep (k1.trans g k2)) (ih _ _ rfl k2.good hx) (fun x => go_batch g n _ _ x) (k1.trans g k2).bid
          · rename_i hk
            rw [ite_eq_right hk] at hx
            have p2 := (pst n (.destroyE c) k1.good).1
            have h2 := excF g (pst n (.destroyKids cs) p2.good).1 hx
            have c2 := trans (keep k1) (ih (.destroyE c) _ rfl k1.good h2) (fun x => go_batch g n _ _ x) k1.bid
            exact trans c2 (ih _ _ rfl p2.good hx) (fun x => go_batch g n _ _ x) (Nat.le_trans k1.bid p2.bid)
        · rename_i hrc
          simp only [hrc] at hx
          exact trans (keep k1) (ih _ _ rfl k1.good hx) (fun x => go_batch g n _ _ x) k1.bid
    | flush =>
      have p := (pst (n + 1) .flush hs).1
      exact .inr (fun b hb => .inr ⟨Nat.le_trans hb p.bid, (flush_done g (n + 1) st hsv hx).2⟩)

/-! ### What a round runs -/

/-- Effect `e` has had its turn in the part of a round from `st` to `S` (step 2 of
  sec-traverseeffecttree, step 1 of sec-runusereffects): in a state `s` in between, the effect did
  not exist any more, or IsDirty found it clean, or its re-run began, which destroyed it or started
  its function. -/
def HadTurn (e : Nat) (st S : MS V X R) : Prop :=
  ∃ s, Post g st s ∧ Post g s S ∧
    (s.live e = false ∨ (isDirtyE g e s).1 = false ∨ S.dead e = true ∨ ∃ l k, S.ev = s.ev ++ l ∧ MEv.start e k ∈ l)

theorem HadTurn.mono {e : Nat} {a b c d : MS V X R} (h : HadTurn g e b c) (h1 : Post g a b) (h2 : Post g c d) :
    HadTurn g e a d := by
  obtain ⟨s, p1, p2, h⟩ := h
  refine ⟨s, h1.trans g p1, p2.trans g h2, ?_⟩
  rcases h with h | h | h | ⟨l, k, h, hk⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (h2.effs.dead h)))
  · obtain ⟨l2, e2, _⟩ := h2.ev
    exact .inr (.inr (.inr ⟨l ++ l2, k, by rw [e2, h, List.append_assoc], List.mem_append_left _ hk⟩))

/-- RunEffect of an effect that exists starts a run of it, unless the destruction of its children or
  its teardown destroys it (steps 1 to 6 of sec-runeffect). -/
theorem runE_starts (hg : g.x.Acyclic) (n : Nat) {st : MS V X R} (hs : Good g st) {e : Nat} (hl : st.live e = true)
    (hx : (go g n (.runE e) st).exc = false) :
    (go g n (.runE e) st).dead e = true ∨ ∃ l k, (go g n (.runE e) st).ev = st.ev ++ l ∧ MEv.start e k ∈ l := by
  cases n with
  | zero => rw [go] at hx; cases hx
  | succ n =>
    obtain ⟨r, hr, hd⟩ := live_some hl
    have eq : go g (n + 1) (.runE e) st =
        (if ((teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).exc || !(teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e) = true
          then teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))
          else go g n (.exec (g.prog r.t)) (startRun g e (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))))) := by
      rw [go]; simp only [hr, hd, Bool.false_eq_true, ↓reduceIte]
    rw [eq] at hx ⊢
    have k0 := clearKids_keep g hs e
    have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
    have k2 := teardownE_keep g p1.good e
    have p := (k0.post.trans g p1).trans g k2.post
    generalize teardownE g e (go g n (.destroyKids r.kids) (clearKids e st)) = S at hx k2 p ⊢
    split at hx
    · rename_i hc
      rw [ite_eq_left hc]
      left
      obtain ⟨r', hr', _⟩ := p.effs e r hr
      have hl' : S.live e = false := by simpa [hx] using hc
      unfold MS.live at hl'; unfold MS.dead; simp only [hr'] at hl' ⊢; simpa using hl'
    · rename_i hc
      rw [ite_eq_right hc]
      right
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      have hlS : S.live e = true := by simpa using hc.2
      have p3 := startRun_ok g hg k2.good hlS (gi_all g k2.good (E := e :: List.range S.next) (fun e he => List.mem_cons_of_mem _ (List.mem_range.mpr he)))
      have p4 := (go_post g hg n (.exec (g.prog r.t)) p3.1.good).1
      obtain ⟨l1, e1, _⟩ := p.ev
      obtain ⟨l4, e4, _⟩ := p4.ev
      have h3 : ∃ l k, (startRun g e S).ev = S.ev ++ l ∧ MEv.start e k ∈ l := by
        obtain ⟨r0, hr0, _⟩ := live_some hlS
        obtain ⟨r1, hr1, _⟩ := abortE_rec g .rerun e S hr0
        obtain ⟨t1, et1, _⟩ := (abortE_keep g k2.good .rerun e).ev
        refine ⟨t1 ++ [MEv.start e r1.runs], r1.runs, ?_, by simp⟩
        unfold startRun
        simp only [hr1, et1, List.append_assoc]
      obtain ⟨l3, k, e3, hk⟩ := h3
      exact ⟨l1 ++ l3 ++ l4, k, by rw [e4, e3, e1]; simp, by simp [hk]⟩

/-- **A round runs its effects** (req batch.settled, req batch.flushsync.applies): when a round ends
  without an exception, every effect that waited in it has had its turn. -/
theorem round_visits (hg : g.x.Acyclic) (n : Nat) : ∀ (st : MS V X R) (es : List Nat) (fs : List (List Nat)),
    Good g st → st.frames = es :: fs → (go g n .round st).exc = false → ∀ e ∈ es, HadTurn g e st (go g n .round st) := by
  induction n with
  | zero => intro st es fs _ _ hx; rw [go] at hx; cases hx
  | succ n ih =>
    intro st es fs hs hf hx x hm
    cases es with
    | nil => cases hm
    | cons e es =>
      have hxs : st.exc = false := excF g (go_post g hg (n + 1) .round hs).1 hx
      let S1 : MS V X R := { st with frames := es :: fs }
      have hs1 : Good g S1 := good_sf g hs _
      have p1 : Post g st S1 := ⟨hs1, id, ⟨[], by simp [S1], by simp, by simp⟩, EffMono.refl st, Nat.le_refl _, id, Nat.le_refl _, fun _ h => h⟩
      have eq : go g (n + 1) .round st = (if S1.live e = true then
          (if (isDirtyE g e S1).1 = true then go g n .round (go g n (.runE e) (isDirtyE g e S1).2) else go g n .round (isDirtyE g e S1).2)
          else go g n .round S1) := by
        rw [go, ite_eq_right (by simp [hxs])]; simp only [hf]; rfl
      rw [eq] at hx ⊢
      by_cases hl : S1.live e = true
      · rw [ite_eq_left hl] at hx ⊢
        have k2 := (isDirtyE_ok g hg hs1 e).1
        by_cases hd : (isDirtyE g e S1).1 = true
        · rw [ite_eq_left hd] at hx ⊢
          obtain ⟨p3, s3⟩ := go_post g hg n (.runE e) k2.good
          have p4 := (go_post g hg n .round p3.good).1
          have hx3 := excF g p4 hx
          rcases List.mem_cons.mp hm with h | h
          · subst h
            refine HadTurn.mono g (b := S1) (c := go g n (.runE x) (isDirtyE g x S1).2) ?_ p1 p4
            refine ⟨S1, Post.refl g hs1, k2.post.trans g p3, .inr (.inr ?_)⟩
            by_cases hl2 : (isDirtyE g x S1).2.live x = true
            · rcases runE_starts g hg n k2.good hl2 hx3 with h | ⟨l, k, e1, hk⟩
              · exact .inl h
              · obtain ⟨l0, e0, _⟩ := k2.ev
                exact .inr ⟨l0 ++ l, k, by rw [e1, e0, List.append_assoc], List.mem_append_right _ hk⟩
            · left
              obtain ⟨r, hr, _⟩ := live_some hl
              obtain ⟨r', hr', _⟩ := k2.effs x r hr
              refine p3.effs.dead ?_
              unfold MS.live at hl2; unfold MS.dead; simp only [hr'] at hl2 ⊢; simpa using hl2
          · have hf3 : (go g n (.runE e) (isDirtyE g e S1).2).frames = es :: fs := by rw [(s3 hx3).1, k2.frames]
            exact (ih _ es fs p3.good hf3 hx x h).mono g ((p1.trans g k2.post).trans g p3) (Post.refl g p4.good)
        · rw [ite_eq_right hd] at hx ⊢
          have p4 := (go_post g hg n .round k2.good).1
          rcases List.mem_cons.mp hm with h | h
          · subst h
            exact ⟨S1, p1, k2.post.trans g p4, .inr (.inl (by simpa using hd))⟩
          · exact (ih _ es fs k2.good (by rw [k2.frames]) hx x h).mono g (p1.trans g k2.post) (Post.refl g p4.good)
      · rw [ite_eq_right hl] at hx ⊢
        have p4 := (go_post g hg n .round hs1).1
        rcases List.mem_cons.mp hm with h | h
        · subst h
          exact ⟨S1, p1, p4, .inl (by simpa using hl)⟩
        · exact (ih _ es fs hs1 rfl hx x h).mono g p1 (Post.refl g p4.good)

end SvelteReactivity.Pkg07Reactivity01
