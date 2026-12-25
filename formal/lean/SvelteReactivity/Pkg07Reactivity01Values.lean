/-
  Annex D.1, package 07-reactivity-01: what an effect that is up to date has seen, as values
  (req reactivity.inv.batching, req batch.inv.flush-completeness, req batch.microtask).

  `UpToDate` speaks of versions: the last run of the effect recorded the version that each of its
  dependencies has now. Here it is proved that a recorded version stands for the recorded value in
  every state of the host (`reach_vi`), so an effect that is up to date read exactly the values that
  its dependencies have now (`upToDate_values`), and after a flush every live effect, a render effect
  included, has last run with the final values (`flushNow_values`).

  Clause references: sec-newversion, sec-get, sec-adddependency, sec-commitdependencies, sec-isdirty.
-/
import SvelteReactivity.Pkg07Reactivity01Batching
import SvelteReactivity.MachineSimExt

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity01

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.XSim (VR setS_vs get_vs get_val verStep_lw)

section machine
variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- In every effect record and in every run in progress, a dependency that still has the recorded
  version still has the recorded value (sec-newversion, sec-commitdependencies). -/
def VI (st : MS V X R) : Prop :=
  (∀ e r, st.effs e = some r → VR st.d r.deps) ∧ ∀ f ∈ st.stk, VR st.d f.acc

/-- A step after which versions still identify values, and that records no read. -/
structure VS (a b : MS V X R) : Prop where
  d : VerStep a.d b.d
  effs : ∀ e r', b.effs e = some r' → r'.deps = [] ∨ ∃ r, a.effs e = some r ∧ r'.deps = r.deps
  stk : ∀ f' ∈ b.stk, f'.acc = [] ∨ ∃ f ∈ a.stk, f'.acc = f.acc

theorem VS.trans {a b c : MS V X R} (h1 : VS a b) (h2 : VS b c) : VS a c := by
  refine ⟨h1.d.trans h2.d, fun e r' hr => ?_, fun f' hf => ?_⟩
  · rcases h2.effs e r' hr with h | ⟨r, hr1, h⟩
    · exact .inl h
    · rcases h1.effs e r hr1 with h' | ⟨r0, hr0, h'⟩
      · exact .inl (h.trans h')
      · exact .inr ⟨r0, hr0, h.trans h'⟩
  · rcases h2.stk f' hf with h | ⟨f, hf1, h⟩
    · exact .inl h
    · rcases h1.stk f hf1 with h' | ⟨f0, hf0, h'⟩
      · exact .inl (h.trans h')
      · exact .inr ⟨f0, hf0, h.trans h'⟩

theorem vr_nil (d : DS V X R) : VR d ([] : List (Dep (Except X V))) := fun _ h => by cases h

theorem VS.vi {a b : MS V X R} (h : VS a b) (hv : VI a) : VI b := by
  refine ⟨fun e r' hr => ?_, fun f' hf => ?_⟩
  · rcases h.effs e r' hr with h' | ⟨r, hr1, h'⟩ <;> rw [h']
    · exact vr_nil _
    · exact (hv.1 e r hr1).step h.d
  · rcases h.stk f' hf with h' | ⟨f, hf1, h'⟩ <;> rw [h']
    · exact vr_nil _
    · exact (hv.2 f hf1).step h.d

variable (hg : g.x.Acyclic)
include hg

theorem vs_self {st : MS V X R} (hs : Good g st) : VerStep st.d st.d := VerStep.refl (curVer_le (dreach_inv g.x hg hs.1).1)

/-- A step that keeps the records of effects and the reads of the runs in progress. -/
theorem vs_same {a b : MS V X R} (hd : VerStep a.d b.d) (he : b.effs = a.effs) (hk : b.stk.map Fr.acc = a.stk.map Fr.acc) : VS a b := by
  refine ⟨hd, fun e r' h => .inr ⟨r', by rw [← he]; exact h, rfl⟩, fun f h => .inr ?_⟩
  have : f.acc ∈ a.stk.map Fr.acc := by rw [← hk]; exact List.mem_map_of_mem h
  obtain ⟨f0, h0, h1⟩ := List.mem_map.mp this
  exact ⟨f0, h0, h1.symm⟩

theorem vs_refl {st : MS V X R} (hs : Good g st) : VS st st := vs_same g hg (vs_self g hg hs) rfl rfl

/-- A step that changes one record and keeps its dependencies. -/
theorem vs_oset {a b : MS V X R} (hs : Good g a) (hd : b.d = a.d) {e : Nat} {r r' : ER V X} (hr : a.effs e = some r)
    (he : b.effs = oset a.effs e r') (hdp : r'.deps = r.deps) (hk : b.stk = a.stk) : VS a b := by
  refine ⟨by rw [hd]; exact vs_self g hg hs, fun x q hq => ?_, fun f h => .inr ⟨f, by rw [← hk]; exact h, rfl⟩⟩
  rw [he] at hq; unfold oset at hq
  split at hq
  · rename_i hx; subst hx; cases hq; exact .inr ⟨r, hr, hdp⟩
  · exact .inr ⟨q, hq, rfl⟩

theorem schedule_vs {st : MS V X R} (hs : Good g st) (e : Nat) : VS st (schedule st e) := by
  obtain ⟨l, h, _⟩ := schedule_eq st e; rw [h]; exact vs_same g hg (vs_self g hg hs) rfl rfl

theorem ensureBatch_vs {st : MS V X R} (hs : Good g st) : VS st (ensureBatch st) := by
  unfold ensureBatch; split <;> exact vs_same g hg (vs_self g hg hs) rfl rfl

omit [Inhabited V] [DecidableEq V] hg in
theorem addWrite_acc (st : MS V X R) (i : Nat) :
    (addWrite st i).stk.map Fr.acc = st.stk.map Fr.acc ∧ (addWrite st i).d = st.d ∧ (addWrite st i).effs = st.effs := by
  unfold addWrite; split
  · exact ⟨rfl, rfl, rfl⟩
  · rename_i h; exact ⟨by simp [h], rfl, rfl⟩

theorem wr_vs {st : MS V X R} (hs : Good g st) (b : Bool) (i : Nat) (v : V) : VS st (wr g b st i v) := by
  have hv := setS_vs g (dreach_inv g.x hg hs.1).1 i v
  have key : (wr g b st i v).d = st.d ∨ (wr g b st i v).d = setS g.x i v st.d := by
    rcases wr_cases g b st i v with h | ⟨_, h⟩ | ⟨l', stk', b', h, _⟩ <;> rw [h]
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
  refine vs_same g hg ?_ (wr_effs g b st i v) ?_
  · rcases key with h | h <;> rw [h]
    · exact vs_self g hg hs
    · exact hv
  · unfold wr
    split
    · rfl
    split
    · rfl
    obtain ⟨b', hb, _⟩ := ensureBatch_eq st
    simp only [hb]
    split
    · rw [(addWrite_acc _ i).1]
      obtain ⟨l, h, _⟩ := markRun_eq ({ st with bopen := true, bid := b', d := setS g.x i v st.d, bws := st.bws ++ [(b', i, v)] } : MS V X R) (.src i)
      rw [h]
    · obtain ⟨l, h, _⟩ := markAll_eq ({ st with bopen := true, bid := b', d := setS g.x i v st.d, bws := st.bws ++ [(b', i, v)] } : MS V X R) (.src i)
      rw [h]

theorem wrList_vs (ws : List (Nat × V)) : ∀ {st : MS V X R}, Good g st → VS st (wrList g ws st) := by
  induction ws with
  | nil => intro st hs; exact vs_refl g hg hs
  | cons p ws ih => intro st hs; exact (wr_vs g hg hs false p.1 p.2).trans (ih (wr_keep g hs false p.1 p.2).good)

theorem drainD_vs {st : MS V X R} (hs : Good g st) : VS st (drainD g st) :=
  (vs_same g hg (b := { st with d := { st.d with lw := [] } }) (verStep_lw (curVer_le (dreach_inv g.x hg hs.1).1)) rfl rfl).trans
    (wrList_vs g hg _ (keep_dframe g hs _ (DReach.drain hs.1) (frame_lw st.d)).good)

/-- Get (sec-get): the recorded version and value are those of the signal after the read. -/
theorem readE_vi {st : MS V X R} (hs : Good g st) (h : VI st) (tracked : Bool) (s : Sig) : VI (readE g tracked s st).1 := by
  have h1 : VS st ({ st with d := (get g.x s st.d).1 } : MS V X R) := vs_same g hg (get_vs g hg hs.1 s) rfl rfl
  have g1 := (keep_dframe g hs _ (DReach.get s hs.1) (get_frame g hg hs.1 s)).good
  have v1 := h1.vi h
  unfold readE
  dsimp only
  refine VS.vi (drainD_vs g hg ?_) ?_
  · split
    · exact (recordTop_keep g g1 _ _ _).good
    · exact g1
  split
  · unfold recordTop
    split
    · exact v1
    · rename_i f fs hstk
      refine ⟨v1.1, fun f' hf => ?_⟩
      rcases List.mem_cons.mp hf with hf | hf
      · subst hf
        intro dp hdp
        rcases mem_recordX hdp with hdp | hdp
        · exact v1.2 f (by show f ∈ st.stk; rw [show st.stk = f :: fs from hstk]; simp) dp hdp
        · subst hdp
          exact ⟨curVer_le (dreach_inv g.x hg g1.1).1 s, fun _ => (get_val g s st.d).symm⟩
      · exact v1.2 f' (by show f' ∈ st.stk; rw [show st.stk = f :: fs from hstk]; exact List.mem_cons_of_mem _ hf)
  · exact v1

theorem ovr_vs {d : DS V X R} (hi : XM.Inv g.x d) (k : Nat) (w : V) : VerStep d (ovr d k w) := by
  refine ⟨curVer_le hi, Nat.le_succ _, fun s hs => ?_, fun s hs => ?_⟩
  · cases s with
    | src i => rfl
    | der m =>
      by_cases hm : m = k
      · subst hm; have := hi.dverLe m; simp [ovr, DS.curVer, fset] at hs; omega
      · simp [ovr, DS.cur, fset, hm]
  · cases s with
    | src i => exact absurd rfl hs
    | der m =>
      by_cases hm : m = k
      · subst hm; simp [ovr, DS.curVer, fset]
      · exact absurd (by simp [ovr, DS.curVer, fset, hm]) hs

theorem asgE_vs {st : MS V X R} (hs : Good g st) (d : Nat) (w : V) : VS st (asgE g d w st) := by
  have hu : VerStep st.d (upd g.x d st.d) := (upd_ok g.x hg d st.d (dreach_inv g.x hg hs.1).1).mono.vs
  have i1 := (dreach_inv g.x hg (DReach.get (g := g.x) (.der d) hs.1)).1
  have h1 : VerStep st.d (assignStep g.x (upd g.x d st.d) d w) := by
    rcases assignStep_cases g hg (upd g.x d st.d) d w with h | h <;> rw [h]
    · exact hu
    · exact hu.trans (ovr_vs g hg i1 d w)
  have hR : DReach g.x (assignStep g.x (upd g.x d st.d) d w) := DReach.assign d w hs.1
  have gd : ∀ (S : MS V X R), S.d = assignStep g.x (upd g.x d st.d) d w → S.effs = st.effs → S.stk = st.stk → S.next = st.next →
      (∀ b ∈ S.bws, b.1 ≤ S.bid) → VS st (drainD g S) := fun S e1 e2 e3 e4 e5 =>
    (vs_same g hg (by rw [e1]; exact h1) e2 (by rw [e3])).trans
      (drainD_vs g hg ⟨by rw [e1]; exact hR, by rw [e2, e4]; exact hs.2.1, e5, by rw [e2]; exact hs.2.2.2⟩)
  unfold asgE
  dsimp only
  split
  · exact gd _ rfl rfl rfl rfl hs.2.2.1
  · obtain ⟨b, hb, hle⟩ := ensureBatch_eq ({ st with d := assignStep g.x (upd g.x d st.d) d w } : MS V X R)
    rw [hb]
    obtain ⟨l, hl, _⟩ := markRun_eq ({ st with d := assignStep g.x (upd g.x d st.d) d w, bopen := true, bid := b } : MS V X R) (.der d)
    rw [hl]
    exact gd _ rfl rfl rfl rfl (fun x hx => Nat.le_trans (hs.2.2.1 x hx) hle)

theorem checkDepsE_vs' (l : List (Dep (Except X V))) : ∀ (d : DS V X R), DReach g.x d → VerStep d (checkDepsE g l d).2 := by
  induction l with
  | nil => intro d hd; exact VerStep.refl (curVer_le (dreach_inv g.x hg hd).1)
  | cons dp rest ih =>
    intro d hd
    unfold checkDepsE
    split
    · split
      · exact ih d hd
      · exact VerStep.refl (curVer_le (dreach_inv g.x hg hd).1)
    · rename_i j _
      have hu := (upd_ok g.x hg j d (dreach_inv g.x hg hd).1).mono.vs
      dsimp only
      split
      · exact hu.trans (ih _ (DReach.get (.der j) hd))
      · exact hu

theorem isDirtyE_vs {st : MS V X R} (hs : Good g st) (e : Nat) : VS st (isDirtyE g e st).2 := by
  unfold isDirtyE
  split
  · rename_i r _
    split
    · exact vs_refl g hg hs
    · obtain ⟨h1, _⟩ := checkDepsE_ok g hg r.deps st.d hs.1
      exact (vs_same g hg (b := { st with d := (checkDepsE g r.deps st.d).2 }) (checkDepsE_vs' g hg _ _ hs.1) rfl rfl).trans
        (drainD_vs g hg ⟨h1, hs.2.1, hs.2.2.1, hs.2.2.2⟩)
  · exact vs_refl g hg hs

theorem abortE_vs {st : MS V X R} (hs : Good g st) (why : Why) (e : Nat) : VS st (abortE g why e st) := by
  unfold abortE
  split
  · rename_i r hr
    split
    · have k := keep_oset' g hs hr (r' := { r with req := false })
      refine (vs_oset g hg (b := { st with effs := oset st.effs e { r with req := false }, ev := st.ev ++ [MEv.abort ⟨.eff e, r.runs - 1, why, g.x.stale⟩] }) hs rfl hr rfl rfl rfl).trans
        (wrList_vs g hg _ ?_)
      refine ⟨hs.1, fun x hx => ?_, hs.2.2.1, fun h x => ?_⟩
      · by_cases hxe : x = e
        · subst hxe; exact hs.2.1 x (by simp [hr])
        · refine hs.2.1 x ?_; simpa [oset, hxe] using hx
      · have := hs.2.2.2 h e; rw [hr] at this; cases this
    · exact vs_refl g hg hs
  · exact vs_refl g hg hs

theorem teardownE_vs {st : MS V X R} (hs : Good g st) (e : Nat) : VS st (teardownE g e st) := by
  unfold teardownE
  split
  · rename_i r hr
    split
    · rename_i ws _
      refine (vs_oset g hg (b := { st with effs := oset st.effs e { r with td := none }, ev := st.ev ++ [MEv.teardown e] }) hs rfl hr rfl rfl rfl).trans
        (wrList_vs g hg _ ?_)
      refine ⟨hs.1, fun x hx => ?_, hs.2.2.1, fun h x => ?_⟩
      · by_cases hxe : x = e
        · subst hxe; exact hs.2.1 x (by simp [hr])
        · refine hs.2.1 x ?_; simpa [oset, hxe] using hx
      · have := hs.2.2.2 h e; rw [hr] at this; cases this
    · exact vs_refl g hg hs
  · exact vs_refl g hg hs

/-- A run starts with no read recorded (step 3 of sec-updatereaction). -/
theorem startRun_vs {st : MS V X R} (hs : Good g st) (e : Nat) : VS st (startRun g e st) := by
  have h1 := abortE_vs g hg hs .rerun e
  have g1 := (abortE_keep g hs .rerun e).good
  unfold startRun
  dsimp only
  split
  · rename_i r hr
    refine h1.trans ⟨vs_self g hg g1, fun x q hq => ?_, fun f hf => ?_⟩
    · simp only [oset] at hq
      split at hq
      · rename_i hx; subst hx; cases hq; exact .inr ⟨r, hr, rfl⟩
      · exact .inr ⟨q, hq, rfl⟩
    · rcases List.mem_cons.mp hf with hf | hf
      · subst hf; exact .inl rfl
      · exact .inr ⟨f, hf, rfl⟩
  · exact h1

theorem setRq_vs {st : MS V X R} (hs : Good g st) : VS st (setRq st) := by
  unfold setRq
  split
  · exact vs_refl g hg hs
  · rename_i h; exact vs_same g hg (vs_self g hg hs) rfl (by simp [h])

theorem attach_vs {st : MS V X R} (hs : Good g st) (p : Option Nat) (c : Nat) : VS st (attach p c st) := by
  unfold attach
  split
  · split
    · rename_i hr; exact vs_oset g hg hs rfl hr rfl rfl rfl
    · exact vs_refl g hg hs
  · exact vs_refl g hg hs

theorem clearKids_vs {st : MS V X R} (hs : Good g st) (e : Nat) : VS st (clearKids e st) := by
  unfold clearKids
  split
  · rename_i hr; exact vs_oset g hg hs rfl hr rfl rfl rfl
  · exact vs_refl g hg hs

theorem detach_vs {st : MS V X R} (hs : Good g st) (e : Nat) : VS st (detach e st) := by
  unfold detach
  split
  · rename_i hr; exact vs_oset g hg hs rfl hr rfl rfl rfl
  · exact vs_refl g hg hs

theorem markDead_vs {st : MS V X R} (hs : Good g st) (e : Nat) : VS st (markDead e st) := by
  have h1 : VS st (unlink e st) := by
    unfold unlink
    split
    · split
      · split
        · rename_i hr; exact vs_oset g hg hs rfl hr rfl rfl rfl
        · exact vs_refl g hg hs
      · exact vs_refl g hg hs
    · exact vs_refl g hg hs
  have g1 := (unlink_keep g hg hs e).good
  refine h1.trans ?_
  unfold markDead kill
  split
  · rename_i hr; exact vs_oset g hg g1 rfl hr rfl rfl rfl
  · exact vs_refl g hg g1

theorem create_vs {st : MS V X R} (hs : Good g st) (t : Nat) : VS st (create t st) := by
  refine ⟨vs_self g hg hs, fun e r' h => ?_, fun f h => .inr ⟨f, h, rfl⟩⟩
  by_cases he : e = st.next
  · subst he
    simp [create, oset] at h; subst h; exact .inl rfl
  · exact .inr ⟨r', by simpa [create, oset, he] using h, rfl⟩

omit [Inhabited V] [DecidableEq V] hg in
theorem passW_acc (f : Fr V X) (st : MS V X R) (fs : List (Fr V X)) : (passW g f st fs).map Fr.acc = fs.map Fr.acc := by
  unfold passW; split
  · rfl
  · split <;> rfl

/-- CommitDependencies (sec-commitdependencies): the reads of the run become the dependencies. -/
theorem commitRun_vi {st : MS V X R} (hs : Good g st) (h : VI st) (td : Option (List (Nat × V))) : VI (commitRun g td st) := by
  unfold commitRun
  split
  · exact h
  · rename_i f fs hstk
    have hf : VR st.d f.acc := h.2 f (by rw [hstk]; simp)
    have hfs : ∀ f' ∈ passW g f st fs, VR st.d f'.acc := by
      intro f' hf'
      have : f'.acc ∈ fs.map Fr.acc := by rw [← passW_acc g f st fs]; exact List.mem_map_of_mem hf'
      obtain ⟨f0, h0, h1⟩ := List.mem_map.mp this
      rw [← h1]; exact h.2 f0 (by rw [hstk]; exact List.mem_cons_of_mem _ h0)
    dsimp only
    split
    · exact ⟨h.1, hfs⟩
    · rename_i r hr
      split
      · split
        · exact VS.vi (wrList_vs g hg _ ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩) ⟨h.1, hfs⟩
        · exact ⟨h.1, hfs⟩
      · have key : ∀ (S : MS V X R) (r' : ER V X), S.d = st.d → S.effs = oset st.effs f.e r' → r'.deps = f.acc →
            S.stk = passW g f st fs → VI S := by
          intro S r' e1 e2 e3 e4
          refine ⟨fun x q hq => ?_, by rw [e1, e4]; exact hfs⟩
          rw [e2] at hq; unfold oset at hq; rw [e1]
          split at hq
          · cases hq; rw [e3]; exact hf
          · exact h.1 x q hq
        split
        · unfold schedule; split <;> exact key _ _ rfl rfl rfl rfl
        · exact key _ _ rfl rfl rfl rfl

omit hg in
theorem abruptRun_vi {st : MS V X R} (h : VI st) : VI (abruptRun st) := by
  unfold abruptRun
  split
  · exact h
  · rename_i f fs hstk
    have hf : VR st.d f.acc := h.2 f (by rw [hstk]; simp)
    have hfs : ∀ f' ∈ fs, VR st.d f'.acc := fun f' h' => h.2 f' (by rw [hstk]; exact List.mem_cons_of_mem _ h')
    dsimp only
    split
    · exact ⟨h.1, hfs⟩
    · split
      · exact ⟨h.1, hfs⟩
      · refine ⟨fun x q hq => ?_, hfs⟩
        simp only [oset] at hq
        split at hq
        · cases hq; exact hf
        · exact h.1 x q hq

/-- **Versions stand for values** (sec-newversion) through every task of the machine: `VI` is
  kept by flushes, runs, creations and destructions, nested to any depth. -/
theorem go_vi (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → VI st → VI (go g n t st) := by
  induction n with
  | zero => intro t st _ h; exact h
  | succ n ih =>
    intro t st hs h
    have pst := fun (t : Task V X) {st : MS V X R} (hs : Good g st) => (go_post g hg n t hs).1.good
    cases t with
    | runE e =>
      rw [go]
      split
      · exact h
      · rename_i r _
        split
        · exact h
        · have g0 := (clearKids_keep g hs e).good
          have v1 := ih (.destroyKids r.kids) _ g0 ((clearKids_vs g hg hs e).vi h)
          have g1 := pst (.destroyKids r.kids) g0
          have v2 := (teardownE_vs g hg g1 e).vi v1
          have g2 := (teardownE_keep g g1 e).good
          dsimp only
          split
          · exact v2
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            have p3 := startRun_ok g hg g2 hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g g2 (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            exact ih _ _ p3.1.good ((startRun_vs g hg g2 e).vi v2)
    | exec p =>
      cases p with
      | done td => rw [go]; exact commitRun_vi g hg hs h td
      | throw => rw [go]; exact abruptRun_vi h
      | read s k => rw [go]; exact ih _ _ (readE_keep g hg hs _ s).good (readE_vi g hg hs h _ s)
      | readU s k => rw [go]; exact ih _ _ (readE_keep g hg hs _ s).good (readE_vi g hg hs h _ s)
      | write i v next => rw [go]; exact ih _ _ (wr_keep g hs _ i v).good ((wr_vs g hg hs _ i v).vi h)
      | assign d v next => rw [go]; exact ih _ _ (asgE_keep g hg hs d v).good ((asgE_vs g hg hs d v).vi h)
      | signal next => rw [go]; exact ih _ _ (setRq_keep g hs).good ((setRq_vs g hg hs).vi h)
      | tracking k => rw [go]; exact ih _ _ hs h
      | spawn t next =>
        rw [go]
        have v1 := ih (.spawn t) st hs h
        split
        · exact abruptRun_vi v1
        · exact ih _ _ (pst _ hs) v1
      | flush next =>
        rw [go]
        have v1 := ih .flush st hs h
        split
        · exact abruptRun_vi v1
        · exact ih _ _ (pst _ hs) v1
    | spawn t =>
      rw [go]
      split
      · exact h
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he)) t
        have v1 := (create_vs g hg hs t).vi h
        dsimp only
        split
        · have k1 := ensureBatch_keep g p1.good
          have k2 := schedule_keep g k1.good st.next
          exact (attach_vs g hg k2.good _ _).vi ((schedule_vs g hg k1.good _).vi ((ensureBatch_vs g hg p1.good).vi v1))
        · obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
          have v3 := ih (.exec (g.prog t)) _ p3.good ((startRun_vs g hg p1.good _).vi v1)
          have g3 := pst (.exec (g.prog t)) p3.good
          split
          · exact ih _ _ g3 v3
          · exact (attach_vs g hg g3 _ _).vi v3
    | destroyE e =>
      rw [go]
      split
      · exact h
      · rename_i r _
        split
        · exact h
        · have g0 := (clearKids_keep g hs e).good
          have v1 := ih (.destroyKids r.kids) _ g0 ((clearKids_vs g hg hs e).vi h)
          have g1 := pst (.destroyKids r.kids) g0
          exact (markDead_vs g hg (teardownE_keep g g1 e).good e).vi ((teardownE_vs g hg g1 e).vi v1)
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact h
      | cons c cs =>
        rw [go]
        have v1 := (abortE_vs g hg hs .destroy c).vi h
        have g1 := (abortE_keep g hs .destroy c).good
        split
        · split
          · exact ih _ _ (detach_keep g g1 c).good ((detach_vs g hg g1 c).vi v1)
          · exact ih _ _ (pst _ g1) (ih _ _ g1 v1)
        · exact ih _ _ g1 v1
    | flush =>
      rw [go]
      split
      · exact h
      split
      · exact h
      split
      · exact h
      split
      · exact h
      · have g0 : Good g ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
          ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
        exact ih _ _ (pst _ g0) (ih _ _ g0 h)
    | round =>
      rw [go]
      split
      · exact h
      split
      · exact h
      · exact h
      · rename_i e es fs _
        have g0 : Good g ({ st with frames := es :: fs } : MS V X R) := ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
        have v0 : VI ({ st with frames := es :: fs } : MS V X R) := h
        dsimp only
        split
        · have k := (isDirtyE_ok g hg g0 e).1
          have v1 := (isDirtyE_vs g hg g0 e).vi v0
          split
          · exact ih _ _ (pst _ k.good) (ih _ _ k.good v1)
          · exact ih _ _ k.good v1
        · exact ih _ _ g0 v0

omit hg in
/-- **An effect that is up to date has read the current values** (req reactivity.inv.no-lost-updates):
  every signal that its last run read outside `untrack` is up to date, and has now the value, or the
  error, that the run read. -/
theorem upToDate_values {st : MS V X R} (h : VI st) {e : Nat} (hu : UpToDate st e) :
    ∃ r, st.effs e = some r ∧ r.ran = true ∧ ∀ dp ∈ r.deps, fresh st.d dp.sig ∧ st.d.cur dp.sig = dp.val := by
  obtain ⟨r, hr, _, h2, h3⟩ := hu
  exact ⟨r, hr, h2, fun dp hd => ⟨(h3 dp hd).2, ((h.1 e r hr) dp hd).2 (h3 dp hd).1⟩⟩

end machine

/-! ### In every state of the host -/

section host
variable {V X R J : Type} [Inhabited V] [DecidableEq V] (c : Cfg V X R J) (hg : c.g.x.Acyclic) (hsv : c.g.server = false)
include hg

theorem settle_vi {S : MS V X R} (h : VI S) : VI (settle S) := by
  unfold settle; split
  · exact ⟨h.1, fun f hf => by cases hf⟩
  · exact h

theorem flushNow_vi {w : W V X R J} (h : Inv c w) (hv : VI w.m) : VI (flushNow c w).1.m := by
  unfold flushNow; split
  · exact settle_vi c hg (go_vi c.g hg c.fuel .flush _ h.top.1 hv)
  · exact hv

theorem effOp_vi {w : W V X R J} (h : Inv c w) (hv : VI w.m) (t : Task V X) : VI (effOp c t w).1.m := by
  have v1 := go_vi c.g hg c.fuel t _ h.top.1 hv
  show VI (endOp c w.m (go c.g c.fuel t w.m))
  have hn : ∀ {m : MS V X R}, VI m → VI (norm m) := by
    intro m hm; unfold norm; split
    · exact hm
    · obtain ⟨b, hb, _⟩ := ensureBatch_eq m; rw [hb]; exact hm
  unfold endOp
  refine hn ?_
  split
  · split <;> exact ⟨v1.1, fun f hf => by cases hf⟩
  · exact v1

include hsv in
theorem flushCall_vi {call : W V X R J → W V X R J × Except J J} (hk : ∀ w, Inv c w → Ok c w (call w).1)
    (hcall : ∀ w, Inv c w → VI w.m → VI (call w).1.m) {w : W V X R J} (h : Inv c w) (hv : VI w.m) : VI (flushCall c call w).1.m := by
  have h0 : Inv c { w with sync := true } := inv_sync c h true (fun _ h => by cases h)
  obtain ⟨⟨i1, _, _⟩, _⟩ := flushNow_ok c hg hsv h0
  have r1 := flushNow_vi c hg h0 hv
  have r2 := hcall _ i1 r1
  have hq : ∀ w : W V X R J, (requeue w).m = w.m := by intro w; unfold requeue; split <;> rfl
  unfold flushCall
  dsimp only
  split
  · exact r1
  · split
    · rw [hq]; exact r2
    · exact flushNow_vi c hg (hk _ i1).1 r2

include hsv in
theorem exec_vi (h : HP V X J) : ∀ (w : W V X R J), Inv c w → VI w.m → VI (exec c h w).1.m := by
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
    rw [exec] at i1 ⊢; exact ih _ i1 ((wr_vs c.g hg hw.top.1 false i v).vi hr)
  | assign d v next ih =>
    intro w hw hr
    have i1 := (exec_ok c hg hsv (.assign d v (.ret c.undef)) w hw).1
    rw [exec] at i1 ⊢; exact ih _ i1 ((asgE_vs c.g hg hw.top.1 d v).vi hr)
  | get s k ih =>
    intro w hw hr
    have i1 := (exec_ok c hg hsv (.get s (fun _ => .ret c.undef)) w hw).1
    rw [exec] at i1 ⊢; exact ih _ _ i1 (readE_vi c.g hg hw.top.1 hr false s)
  | mount t k ih =>
    intro w hw hr
    have i1 := (exec_ok c hg hsv (.mount t (fun _ => .ret c.undef)) w hw).1
    rw [exec] at i1 ⊢; exact ih _ _ i1 (effOp_vi c hg hw hr _)
  | destroy e next ih =>
    intro w hw hr
    have i1 := (exec_ok c hg hsv (.destroy e (.ret c.undef)) w hw).1
    rw [exec] at i1 ⊢; exact ih _ i1 (effOp_vi c hg hw hr _)
  | flushSync a k ih =>
    intro w hw hr; rw [exec]
    refine ih _ _ (flushArg_ok c hg hsv a hw).1 ?_
    unfold flushArg
    split
    · exact flushCall_vi c hg hsv (call := fun w1 => (w1, .error c.typeErr)) (fun w hw => ⟨hw, .refl c hw, rfl⟩) (fun _ _ h => h) hw hr
    · exact flushNow_vi c hg (inv_sync c hw true (fun _ h => by cases h)) hr
  | flushSyncFn fn k ihf ih =>
    intro w hw hr; rw [exec]
    exact ih _ _ (flushCall_ok c hg hsv (exec_ok c hg hsv fn) hw).1 (flushCall_vi c hg hsv (exec_ok c hg hsv fn) ihf hw hr)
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
    obtain ⟨b, hb, _⟩ := ensureBatch_eq w.m; rw [hb]; exact hr
  | then_ p f next _ ih =>
    intro w hw hr; rw [exec]
    refine ih _ (thenW_ok c hw p f).1 ?_
    have : (thenW p f w).m = w.m := by unfold thenW; split <;> rfl
    rw [this]; exact hr

include hsv in
/-- **In every state of the host a recorded version stands for the recorded value** (sec-newversion). -/
theorem reach_vi {w : W V X R J} (h : Reach c w) : VI w.m := by
  have tk : ∀ (h : HP V X J) {w : W V X R J}, Inv c w → VI w.m → VI (task c h w).m := by
    intro h w hw hr; unfold task; rw [report_m]; exact exec_vi c hg hsv h w hw hr
  have sp : ∀ (p : Nat) (r : Except J J) (w : W V X R J), (settleP p r w).m = w.m := by intro p r w; unfold settleP; split <;> rfl
  induction h with
  | init vals => exact ⟨fun e r h => (by cases h), fun f h => (by cases h)⟩
  | task h hr ih => exact tk h (reach_inv c hg hsv hr).1 ih
  | frame i hr ih => rw [(frame_ok c (reach_inv c hg hsv hr).1 i).2.2.2.1]; exact ih
  | @microtask w hr ih =>
    have hi := (reach_inv c hg hsv hr).1
    cases hq : w.q with
    | nil => rw [show microtask c w = w by unfold microtask; rw [hq]]; exact ih
    | cons t q =>
      have fl : VI (flushNow c ({ w with q := q } : W V X R J)).1.m := by
        unfold flushNow; split
        · exact settle_vi c hg (go_vi c.g hg c.fuel .flush _ hi.top.1 ih)
        · exact ih
      rw [show microtask c w = runMT c t { w with q := q } by unfold microtask; rw [hq]]
      cases t with
      | job j => exact tk j (tail_inv c hi hq (fun _ _ => by simp)) ih
      | tickGo p => show VI (settleP _ _ _).m; rw [sp]; exact fl
      | batch b =>
        show VI (if _ then _ else _ : W V X R J).m
        split
        · rw [report_m]; exact fl
        · exact ih

include hsv in
/-- **When nothing is pending, the effects have seen the current values** (req batch.inv.flush-completeness,
  req reactivity.inv.batching): in every state of the host with no current batch (the state that every
  flush leaves, `flushNow_applies`, `flushSync_callback`, `tick_settles`, `batch_flushed`), the last run of
  every live effect that no exception dropped read, outside `untrack`, exactly the values that the
  signals have now. For a render effect these are the values from which it made the DOM. -/
theorem clean_values {w : W V X R J} (h : Reach c w) (hb : w.m.bopen = false) {e : Nat} (hl : w.m.live e = true) (hn : e ∉ w.m.held) :
    ∃ r, w.m.effs e = some r ∧ r.ran = true ∧ ∀ dp ∈ r.deps, fresh w.m.d dp.sig ∧ w.m.d.cur dp.sig = dp.val :=
  upToDate_values (reach_vi c hg hsv h) ((clean_of c (reach_inv c hg hsv h).1 hb).2.2 e hl hn)

include hsv in
/-- The same for a flush in the middle of a program (req batch.inv.flush-completeness), for example by the
  callback of an enclosing `flushSync`: `w` is any state between operations in which versions stand for
  values (`reach_vi`, kept by `exec_vi`). -/
theorem flushNow_values {w : W V X R J} (h : Inv c w) (hv : VI w.m) (hr : (flushNow c w).2 = .ok c.undef) {e : Nat}
    (hl : (flushNow c w).1.m.live e = true) (hn : e ∉ w.m.held) :
    ∃ r, (flushNow c w).1.m.effs e = some r ∧ r.ran = true ∧
      ∀ dp ∈ r.deps, fresh (flushNow c w).1.m.d dp.sig ∧ (flushNow c w).1.m.d.cur dp.sig = dp.val :=
  upToDate_values (flushNow_vi c hg h hv) ((flushNow_applies c hg hsv h hr).2.1 e hl hn)

end host

end SvelteReactivity.Pkg07Reactivity01
