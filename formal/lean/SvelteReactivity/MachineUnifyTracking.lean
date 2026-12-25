/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-unify): `$effect.tracking()` and the
  functions of root effects.

  `$effect.tracking()` returns false in the function of `$effect.root` (req effect.tracking), and
  the reads made by such a function do not become dependencies (req untrack.inv.untracked: "the
  functions of branch and root effects MUST NOT become dependencies or cause a re-run"). The machine
  answers `$effect.tracking()` and decides whether a read is recorded with the same predicate
  (`tracking_iff_recorded`, a check of the definitions). Here the consequence is proved as an
  invariant of every reachable state: no root effect has a dependency, so no write ever schedules
  a root effect (`root_untracked`), whatever the effects that its function creates and the
  `flushSync()` calls, nested runs and exceptions in between. The run records of root effects keep
  no reads either while they run (`RootInv`).

  Clause references: sec-effect-tracking-runtime-client, sec-updatereaction, sec-get, sec-adddependency,
  sec-commitdependencies, sec-markreactions, sec-createeffect, sec-reactivity-untracked.
-/
import SvelteReactivity.MachineUnifyFuel

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XM

open SvelteReactivity

variable {V X R : Type}

section tracking
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- The invariant of root effects (sec-effect-tracking-runtime-client, req untrack.inv.untracked): every run in
  progress is the run of an existing effect, the run of a root effect has recorded no read, and no
  root effect has a dependency. -/
def RootInv (st : MS V X R) : Prop :=
  (∀ f ∈ st.stk, (st.effs f.e).isSome = true ∧ (isRootB g st f.e = true → f.acc = [])) ∧
    ∀ e r, st.effs e = some r → g.kind r.t = .root → r.deps = []

/-- A step that keeps the reads of the runs in progress, the templates and dependencies of the
  effects, and every effect. -/
structure RK (st st' : MS V X R) : Prop where
  stk : st'.stk.map (fun f => (f.e, f.acc)) = st.stk.map (fun f => (f.e, f.acc))
  recs : ∀ e r', st'.effs e = some r' → ∃ r, st.effs e = some r ∧ r'.t = r.t ∧ r'.deps = r.deps
  per : ∀ e r, st.effs e = some r → ∃ r', st'.effs e = some r'

theorem RK.refl (st : MS V X R) : RK st st :=
  ⟨rfl, fun _ r h => ⟨r, h, rfl, rfl⟩, fun _ r h => ⟨r, h⟩⟩

theorem RK.trans {a b c : MS V X R} (h1 : RK a b) (h2 : RK b c) : RK a c := by
  refine ⟨h2.stk.trans h1.stk, fun e r h => ?_, fun e r h => ?_⟩
  · obtain ⟨r1, h1', t1, d1⟩ := h2.recs e r h
    obtain ⟨r0, h0, t0, d0⟩ := h1.recs e r1 h1'
    exact ⟨r0, h0, t1.trans t0, d1.trans d0⟩
  · obtain ⟨r1, h1'⟩ := h1.per e r h
    exact h2.per e r1 h1'

theorem rk_eq {st st' : MS V X R} (he : st'.effs = st.effs) (hs : st'.stk = st.stk) : RK st st' := by
  refine ⟨by rw [hs], fun e r h => ⟨r, by rw [← he]; exact h, rfl, rfl⟩, fun e r h => ⟨r, by rw [he]; exact h⟩⟩

theorem rk_oset {st st' : MS V X R} {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (he : st'.effs = oset st.effs a r') (hs : st'.stk = st.stk) (ht : r'.t = r.t) (hd : r'.deps = r.deps) :
    RK st st' := by
  refine ⟨by rw [hs], fun e q h => ?_, fun e q h => ?_⟩
  · rw [he] at h; simp only [oset] at h
    split at h
    · rename_i hea; subst hea; cases h; exact ⟨r, ha, ht, hd⟩
    · exact ⟨q, h, rfl, rfl⟩
  · rw [he]; simp only [oset]
    split
    · exact ⟨r', rfl⟩
    · exact ⟨q, h⟩

theorem RootInv.rk {st st' : MS V X R} (hi : RootInv g st) (k : RK st st') : RootInv g st' := by
  refine ⟨fun f hf => ?_, fun e r' h hk => ?_⟩
  · have hm : (f.e, f.acc) ∈ st'.stk.map (fun f => (f.e, f.acc)) := List.mem_map_of_mem hf
    rw [k.stk] at hm
    obtain ⟨f0, hf0, hfe⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at hfe
    obtain ⟨h1, h2⟩ := hi.1 f0 hf0
    refine ⟨?_, fun hr => ?_⟩
    · rw [← hfe.1]
      obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨r', h'⟩ := k.per _ r0 hr0
      simp [h']
    · rw [← hfe.2]
      apply h2
      unfold isRootB at hr ⊢
      rw [← hfe.1] at hr
      split at hr
      · rename_i r' h'
        obtain ⟨r0, h0, ht, _⟩ := k.recs _ r' h'
        simp only [h0]; rw [← ht]; exact hr
      · cases hr
  · obtain ⟨r, h0, ht, hd⟩ := k.recs e r' h
    rw [hd]; exact hi.2 e r h0 (by rw [← ht]; exact hk)

/-! ### Elementary operations -/

theorem schedule_rk (st : MS V X R) (e : Nat) : RK st (schedule st e) := by
  obtain ⟨l, h, _⟩ := schedule_eq st e; rw [h]; exact rk_eq (by rfl) (by rfl)

theorem markAll_rk (st : MS V X R) (x : Sig) : RK st (markAll st x) := by
  obtain ⟨l, h, _⟩ := markAll_eq st x; rw [h]; exact rk_eq (by rfl) (by rfl)

theorem markRun_rk (st : MS V X R) (x : Sig) : RK st (markRun st x) := by
  obtain ⟨l, h, _⟩ := markRun_eq st x; rw [h]; exact rk_eq (by rfl) (by rfl)

theorem ensureBatch_rk (st : MS V X R) : RK st (ensureBatch st) := by
  obtain ⟨b, h, _⟩ := ensureBatch_eq st; rw [h]; exact rk_eq (by rfl) (by rfl)

theorem addWrite_rk (st : MS V X R) (i : Nat) : RK st (addWrite st i) := by
  unfold addWrite
  split
  · exact RK.refl st
  · rename_i f fs h
    exact ⟨by simp [h], fun _ r h' => ⟨r, h', rfl, rfl⟩, fun _ r h' => ⟨r, h'⟩⟩

theorem wr_rk (inRun : Bool) (st : MS V X R) (i : Nat) (v : V) : RK st (wr g inRun st i v) := by
  unfold wr
  split
  · exact RK.refl st
  split
  · exact rk_eq (by rfl) (by rfl)
  dsimp only
  split
  · exact (((ensureBatch_rk st).trans (rk_eq (by rfl) (by rfl))).trans (markRun_rk _ _)).trans (addWrite_rk _ i)
  · exact ((ensureBatch_rk st).trans (rk_eq (by rfl) (by rfl))).trans (markAll_rk _ _)

theorem wrList_rk (ws : List (Nat × V)) : ∀ (st : MS V X R), RK st (wrList g ws st) := by
  induction ws with
  | nil => intro st; exact RK.refl st
  | cons p ws ih => intro st; exact (wr_rk g false st p.1 p.2).trans (ih _)

theorem drainD_rk (st : MS V X R) : RK st (drainD g st) := by
  unfold drainD; exact (rk_eq (by rfl) (by rfl)).trans (wrList_rk g _ _)

theorem asgE_rk (d : Nat) (w : V) (st : MS V X R) : RK st (asgE g d w st) := by
  unfold asgE
  refine RK.trans ?_ (drainD_rk g _)
  split
  · exact rk_eq (by rfl) (by rfl)
  · exact (rk_eq (st := st) (by rfl) (by rfl)).trans ((ensureBatch_rk _).trans (markRun_rk _ _))

theorem abortE_rk (why : Why) (e : Nat) (st : MS V X R) : RK st (abortE g why e st) := by
  unfold abortE
  split
  · rename_i r h
    split
    · dsimp only
      exact (rk_oset (r' := { r with req := false }) h (by rfl) (by rfl) rfl rfl).trans (wrList_rk g _ _)
    · exact RK.refl st
  · exact RK.refl st

theorem teardownE_rk (e : Nat) (st : MS V X R) : RK st (teardownE g e st) := by
  unfold teardownE
  split
  · rename_i r h
    split
    · exact (rk_oset (r' := { r with td := none }) h (by rfl) (by rfl) rfl rfl).trans (wrList_rk g _ _)
    · exact RK.refl st
  · exact RK.refl st

theorem clearKids_rk (e : Nat) (st : MS V X R) : RK st (clearKids e st) := by
  unfold clearKids
  split
  · rename_i r h; exact rk_oset h rfl rfl rfl rfl
  · exact RK.refl st

theorem detach_rk (e : Nat) (st : MS V X R) : RK st (detach e st) := by
  unfold detach
  split
  · rename_i r h; exact rk_oset h rfl rfl rfl rfl
  · exact RK.refl st

theorem unlink_rk (e : Nat) (st : MS V X R) : RK st (unlink e st) := by
  unfold unlink
  split
  · split
    · split
      · rename_i rp hp; exact rk_oset hp rfl rfl rfl rfl
      · exact RK.refl st
    · exact RK.refl st
  · exact RK.refl st

theorem kill_rk (e : Nat) (st : MS V X R) : RK st (kill e st) := by
  unfold kill
  split
  · rename_i r h; exact rk_oset h rfl rfl rfl rfl
  · exact RK.refl st

theorem markDead_rk (e : Nat) (st : MS V X R) : RK st (markDead e st) :=
  (unlink_rk e st).trans (kill_rk e _)

theorem attach_rk (par : Option Nat) (c : Nat) (st : MS V X R) : RK st (attach par c st) := by
  unfold attach
  split
  · split
    · rename_i rp hp; exact rk_oset hp rfl rfl rfl rfl
    · exact RK.refl st
  · exact RK.refl st

theorem setRq_rk (st : MS V X R) : RK st (setRq st) := by
  unfold setRq
  split
  · exact RK.refl st
  · rename_i f fs h
    exact ⟨by simp [h], fun _ r h' => ⟨r, h', rfl, rfl⟩, fun _ r h' => ⟨r, h'⟩⟩

theorem isDirtyE_rk (e : Nat) (st : MS V X R) : RK st (isDirtyE g e st).2 := by
  unfold isDirtyE
  split
  · split
    · exact RK.refl st
    · exact (rk_eq (st := st) (by rfl) (by rfl)).trans (drainD_rk g _)
  · exact RK.refl st

theorem drop_rk (st : MS V X R) : RootInv g st → RootInv g (drop st) := by
  intro hi
  refine ⟨fun f hf => by simp [drop] at hf, fun e r h hk => hi.2 e r h hk⟩

/-! ### The operations that change the runs in progress -/

theorem tracksTop_true {st : MS V X R} (h : tracksTop g st = true) :
    ∃ f fs r, st.stk = f :: fs ∧ st.effs f.e = some r ∧ g.kind r.t ≠ .root := by
  unfold tracksTop at h
  split at h
  · cases h
  · rename_i f fs hs
    split at h
    · rename_i r hr; exact ⟨f, fs, r, hs, hr, by simpa using h⟩
    · cases h

/-- A Get made by a run (sec-get, step 4: AddDependency only when the read is tracked, that is when
  the running effect is not a root effect). -/
theorem readE_root {st : MS V X R} (hi : RootInv g st) (s : Sig) :
    RootInv g (readE g (tracksTop g st) s st).1 := by
  unfold readE
  refine RootInv.rk g ?_ (drainD_rk g _)
  have h1 : RootInv g ({ st with d := (get g.x s st.d).1 } : MS V X R) := hi.rk g (rk_eq (by rfl) (by rfl))
  cases ht : tracksTop g st with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact h1
  | true =>
    obtain ⟨f, fs, r, hstk, hr, hk⟩ := tracksTop_true g ht
    simp only [↓reduceIte]
    unfold recordTop
    simp only [hstk]
    refine ⟨fun f' hf' => ?_, h1.2⟩
    rcases List.mem_cons.mp hf' with hf' | hf'
    · subst hf'
      refine ⟨by simp [hr], fun hrt => ?_⟩
      exfalso; apply hk
      unfold isRootB at hrt; simp only [hr] at hrt; simpa using hrt
    · exact hi.1 f' (by rw [hstk]; exact List.mem_cons_of_mem _ hf')

/-- Steps 5 and 6 of RunEffect and steps 1 to 5 of UpdateReaction: the new run record has no
  read. -/
theorem startRun_root {st : MS V X R} (hi : RootInv g st) (e : Nat) (he : (st.effs e).isSome = true) :
    RootInv g (startRun g e st) := by
  have k1 := abortE_rk g .rerun e st
  have hi1 := hi.rk g k1
  obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨r1, hr1⟩ := k1.per e r0 hr0
  unfold startRun
  simp only [hr1]
  have k2 := rk_oset (st := abortE g .rerun e st)
    (st' := { abortE g .rerun e st with effs := oset (abortE g .rerun e st).effs e { r1 with forced := false, runs := r1.runs + 1 } })
    (r' := { r1 with forced := false, runs := r1.runs + 1 }) hr1 rfl rfl rfl rfl
  have hi2 := hi1.rk g k2
  refine ⟨fun f hf => ?_, hi2.2⟩
  rcases List.mem_cons.mp hf with hf | hf
  · subst hf; exact ⟨by simp [oset], fun _ => rfl⟩
  · exact hi2.1 f hf

theorem passW_acc (f : Fr V X) (st : MS V X R) :
    ∀ fs, (passW g f st fs).map (fun f => (f.e, f.acc)) = fs.map (fun f => (f.e, f.acc))
  | [] => rfl
  | f' :: fs => by simp only [passW]; split <;> simp

/-- The end of a run: its record is removed, and the dependencies of its effect, if they change,
  become the reads it recorded. -/
theorem root_pop {st S : MS V X R} {f : Fr V X} {fs : List (Fr V X)} (hi : RootInv g st)
    (hstk : st.stk = f :: fs) (hS : S.stk.map (fun f => (f.e, f.acc)) = fs.map (fun f => (f.e, f.acc)))
    (he : S.effs = st.effs ∨ ∃ r r', st.effs f.e = some r ∧ S.effs = oset st.effs f.e r' ∧ r'.t = r.t ∧
      r'.deps = f.acc) : RootInv g S := by
  have hf := hi.1 f (by rw [hstk]; simp)
  -- the record of an effect in `S`, from its record in `st`
  have hrec : ∀ e q, S.effs e = some q → ∃ q0, st.effs e = some q0 ∧ q.t = q0.t ∧ (q.deps = q0.deps ∨ (e = f.e ∧ q.deps = f.acc)) := by
    intro e q hq
    rcases he with he | ⟨r, r', hr, he, ht, hd⟩
    · rw [he] at hq; exact ⟨q, hq, rfl, .inl rfl⟩
    · rw [he] at hq; simp only [oset] at hq
      split at hq
      · rename_i hef; cases hq; subst hef; exact ⟨r, hr, ht, .inr ⟨rfl, hd⟩⟩
      · exact ⟨q, hq, rfl, .inl rfl⟩
  have hsome : ∀ e, (st.effs e).isSome = true → (S.effs e).isSome = true := by
    intro e h
    rcases he with he | ⟨r, r', hr, he, _, _⟩
    · rw [he]; exact h
    · rw [he]; simp only [oset]; split
      · rfl
      · exact h
  have hroot : ∀ e, isRootB g S e = true → isRootB g st e = true := by
    intro e h
    unfold isRootB at h ⊢
    split at h
    · rename_i q hq
      obtain ⟨q0, hq0, ht, _⟩ := hrec e q hq
      simp only [hq0]; rw [← ht]; exact h
    · cases h
  refine ⟨fun f' hf' => ?_, fun e q hq hk => ?_⟩
  · have hm : (f'.e, f'.acc) ∈ S.stk.map (fun f => (f.e, f.acc)) := List.mem_map_of_mem hf'
    rw [hS] at hm
    obtain ⟨f0, hf0, hfe⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at hfe
    obtain ⟨h1, h2⟩ := hi.1 f0 (by rw [hstk]; exact List.mem_cons_of_mem _ hf0)
    rw [← hfe.1, ← hfe.2]
    exact ⟨hsome _ h1, fun hr => h2 (hroot _ hr)⟩
  · obtain ⟨q0, hq0, ht, hd⟩ := hrec e q hq
    rcases hd with hd | ⟨hef, hd⟩
    · rw [hd]; exact hi.2 e q0 hq0 (by rw [← ht]; exact hk)
    · rw [hd]; apply hf.2
      subst hef; unfold isRootB; simp only [hq0]; rw [← ht]; simpa using hk

/-- The end of a run that returns (steps 7 and 8 of sec-runeffect): the dependencies of a root effect
  are the reads its run recorded, none. -/
theorem commitRun_root {st : MS V X R} (hi : RootInv g st) (td : Option (List (Nat × V))) :
    RootInv g (commitRun g td st) := by
  cases hstk : st.stk with
  | nil => unfold commitRun; simp only [hstk]; exact hi
  | cons f fs =>
    have hp := passW_acc g f st fs
    unfold commitRun
    simp only [hstk]
    cases hr : st.effs f.e with
    | none => exact root_pop g hi hstk hp (.inl rfl)
    | some r =>
      by_cases hd : r.dead = true
      · simp only [hd, ↓reduceIte]
        split
        · exact (root_pop g hi hstk (by exact hp) (.inl (by rfl))).rk g (wrList_rk g _ _)
        · exact root_pop g hi hstk hp (.inl rfl)
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        split
        · exact (root_pop g hi hstk (by exact hp) (.inr ⟨r, _, hr, by rfl, by rfl, by rfl⟩)).rk g (schedule_rk _ _)
        · exact root_pop g hi hstk hp (.inr ⟨r, _, hr, by rfl, by rfl, by rfl⟩)

/-- The end of a run that throws (step 8 of sec-updatereaction). -/
theorem abruptRun_root {st : MS V X R} (hi : RootInv g st) : RootInv g (abruptRun st) := by
  cases hstk : st.stk with
  | nil => unfold abruptRun; simp only [hstk]; exact hi.rk g (rk_eq (by rfl) (by simp [hstk]))
  | cons f fs =>
    unfold abruptRun
    simp only [hstk]
    cases hr : st.effs f.e with
    | none => exact root_pop g hi hstk rfl (.inl rfl)
    | some r =>
      by_cases hd : r.dead = true
      · simp only [hd, ↓reduceIte]; exact root_pop g hi hstk rfl (.inl rfl)
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        exact root_pop g hi hstk rfl (.inr ⟨r, _, hr, by rfl, by rfl, by rfl⟩)

/-- Steps 1 to 3 of CreateEffect: the new effect has no dependency. -/
theorem create_root {st : MS V X R} (hs : Good g st) (hi : RootInv g st) (t : Nat) :
    RootInv g (create t st) := by
  have hnone : st.effs st.next = none := by
    cases h : st.effs st.next with
    | none => rfl
    | some _ => have := hs.2.1 st.next (by simp [h]); omega
  refine ⟨fun f hf => ?_, fun e q hq hk => ?_⟩
  · obtain ⟨h1, h2⟩ := hi.1 f hf
    have hne : f.e ≠ st.next := fun h => by rw [h, hnone] at h1; cases h1
    refine ⟨by simp [create, oset, hne, h1], fun hr => h2 ?_⟩
    unfold isRootB at hr ⊢; simpa [create, oset, hne] using hr
  · simp only [create, oset] at hq
    split at hq
    · cases hq; rfl
    · exact hi.2 e q hq hk

variable (hg : g.x.Acyclic)
include hg

omit hg in
theorem good_frames {st : MS V X R} (hs : Good g st) (l : List (List Nat)) :
    Good g ({ st with frames := l } : MS V X R) := ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-- **The invariant of root effects is kept by every task** (sec-effect-tracking-runtime-client). -/
theorem go_root (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → RootInv g st →
    RootInv g (go g n t st) := by
  induction n with
  | zero => intro t st _ hi; exact hi.rk g (rk_eq (by rfl) (by rfl))
  | succ n ih =>
    intro t st hs hi
    cases t with
    | runE e =>
      rw [go]
      split
      · exact hi
      · rename_i r hr
        split
        · exact hi
        · have k0 := clearKids_keep g hs e
          have i0 := hi.rk g (clearKids_rk e st)
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          have i1 := ih (.destroyKids r.kids) _ k0.good i0
          have k2 := teardownE_keep g p1.good e
          have i2 := i1.rk g (teardownE_rk g e _)
          dsimp only
          split
          · exact i2
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            obtain ⟨q, hq, _⟩ := live_some hl
            obtain ⟨p3, _, _⟩ := startRun_ok g hg k2.good hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g k2.good (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            exact ih _ _ p3.good (startRun_root g i2 e (by rw [hq]; rfl))
    | exec p =>
      cases p with
      | done td => rw [go]; exact commitRun_root g hi td
      | throw => rw [go]; exact abruptRun_root g hi
      | read s k =>
        rw [go]
        exact ih _ _ (readE_keep g hg hs _ s).good (readE_root g hi s)
      | readU s k =>
        rw [go]
        exact ih _ _ (readE_keep g hg hs false s).good (hi.rk g ((rk_eq (by rfl) (by rfl)).trans (drainD_rk g _)))
      | write i v next => rw [go]; exact ih _ _ (wr_keep g hs _ i v).good (hi.rk g (wr_rk g _ st i v))
      | assign d v next => rw [go]; exact ih _ _ (asgE_keep g hg hs d v).good (hi.rk g (asgE_rk g d v st))
      | spawn t next =>
        rw [go]
        have p1 := (go_post g hg n (.spawn t) hs).1
        have i1 := ih (.spawn t) st hs hi
        split
        · exact abruptRun_root g i1
        · exact ih _ _ p1.good i1
      | flush next =>
        rw [go]
        have p1 := (go_post g hg n .flush hs).1
        have i1 := ih .flush st hs hi
        split
        · exact abruptRun_root g i1
        · exact ih _ _ p1.good i1
      | signal next => rw [go]; exact ih _ _ (setRq_keep g hs).good (hi.rk g (setRq_rk st))
      | tracking k => rw [go]; exact ih _ _ hs hi
    | spawn t =>
      rw [go]
      split
      · exact hi
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        dsimp only
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        have i1 := create_root g hs hi t
        split
        · exact i1.rk g (((ensureBatch_rk _).trans (schedule_rk _ _)).trans (attach_rk _ _ _))
        · obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
          obtain ⟨q, hq, _⟩ := live_some hl1
          have i3 := startRun_root g i1 st.next (by rw [hq]; rfl)
          have p4 := (go_post g hg n (.exec (g.prog t)) p3.good).1
          have i4 := ih (.exec (g.prog t)) _ p3.good i3
          split
          · exact ih _ _ p4.good i4
          · exact i4.rk g (attach_rk _ _ _)
    | destroyE e =>
      rw [go]
      split
      · exact hi
      · rename_i r hr
        split
        · exact hi
        · have k0 := clearKids_keep g hs e
          have i1 := ih (.destroyKids r.kids) _ k0.good (hi.rk g (clearKids_rk e st))
          exact i1.rk g ((teardownE_rk g e _).trans (markDead_rk e _))
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact hi
      | cons c cs =>
        rw [go]
        have k1 := abortE_keep g hs .destroy c
        have i1 := hi.rk g (abortE_rk g .destroy c st)
        split
        · rename_i rc hc
          split
          · exact ih _ _ (detach_keep g k1.good c).good (i1.rk g (detach_rk c _))
          · have p2 := (go_post g hg n (.destroyE c) k1.good).1
            exact ih _ _ p2.good (ih _ _ k1.good i1)
        · exact ih _ _ k1.good i1
    | flush =>
      rw [go]
      split
      · exact hi
      · split
        · exact hi
        · split
          · exact hi.rk g (rk_eq (by rfl) (by rfl))
          · split
            · exact hi.rk g (rk_eq (by rfl) (by rfl))
            · rename_i hsv hx hsc hlim
              have hle : st.count ≤ g.limit := by omega
              have q0 := flushStep_ok g hs hle (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he))
              have i0 := hi.rk g (rk_eq (st' := { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] }) (by rfl) (by rfl))
              have p1 := (go_post g hg n .round q0.1.good).1
              exact ih _ _ p1.good (ih _ _ q0.1.good i0)
    | round =>
      rw [go]
      split
      · exact hi
      · split
        · exact hi
        · exact hi.rk g (rk_eq (by rfl) (by rfl))
        · rename_i e es fs hf
          have hs1 := good_frames g hs (es :: fs)
          have i1 := hi.rk g (rk_eq (st' := { st with frames := es :: fs }) (by rfl) (by rfl))
          dsimp only
          split
          · have kd := (isDirtyE_ok g hg hs1 e).1
            have id := i1.rk g (isDirtyE_rk g e _)
            split
            · have p2 := (go_post g hg n (.runE e) kd.good).1
              exact ih _ _ p2.good (ih _ _ kd.good id)
            · exact ih _ _ kd.good id
          · exact ih _ _ hs1 i1

/-- Every reachable state satisfies the invariant of root effects. -/
theorem mreach_root {st : MS V X R} (h : MReach g st) : RootInv g st := by
  induction h with
  | init vals => exact ⟨fun f hf => by simp [MS.init] at hf, fun e r h => by simp [MS.init] at h⟩
  | step op hr ih =>
    rename_i st
    have hs := (mreach_inv g hg hr).1
    cases op with
    | set i v => exact ih.rk g (wr_rk g false st i v)
    | assign d v => exact ih.rk g (asgE_rk g d v st)
    | get s => exact ih.rk g ((rk_eq (st' := { st with d := (get g.x s st.d).1 }) (by rfl) (by rfl)).trans (drainD_rk g _))
    | disconnect k =>
      show RootInv g (if affected st (.der k) = [] then drainD g { st with d := disconnectD g.x k st.d } else st)
      split
      · exact ih.rk g ((rk_eq (by rfl) (by rfl)).trans (drainD_rk g _))
      · exact ih
    | flush fuel =>
      show RootInv g (settle (go g fuel .flush st))
      have i1 := go_root g hg fuel .flush st hs ih
      unfold settle; split
      · exact drop_rk g _ i1
      · exact i1.rk g (rk_eq (by rfl) (by rfl))
    | mount t fuel =>
      show RootInv g (settle (go g fuel (.spawn t) st))
      have i1 := go_root g hg fuel (.spawn t) st hs ih
      unfold settle; split
      · exact drop_rk g _ i1
      · exact i1.rk g (rk_eq (by rfl) (by rfl))
    | destroy e fuel =>
      show RootInv g (settle (go g fuel (.destroyE e) st))
      have i1 := go_root g hg fuel (.destroyE e) st hs ih
      unfold settle; split
      · exact drop_rk g _ i1
      · exact i1.rk g (rk_eq (by rfl) (by rfl))

/-- **The function of `$effect.root` is untracked** (req effect.tracking,
  req untrack.inv.untracked, sec-effect-tracking-runtime-client). In every reachable state, a root effect has no
  dependency, so no change of any signal invalidates it (`affected`, MarkReactions): its function,
  in which `$effect.tracking()` returns false, never runs again because of a read it made, whatever
  the effects it created, the `flushSync()` calls and the exceptions. -/
theorem root_untracked {st : MS V X R} (h : MReach g st) {e : Nat} {r : ER V X} (he : st.effs e = some r)
    (hk : g.kind r.t = .root) : r.deps = [] ∧ ∀ x, e ∉ affected st x := by
  have hd := (mreach_root g hg h).2 e r he hk
  refine ⟨hd, fun x hx => ?_⟩
  unfold affected at hx
  rw [List.mem_filter] at hx
  have := hx.2
  simp [he, hd] at this

end tracking

end SvelteReactivity.XM
