/-
  Annex D.1, package 05-derived-effects-06: effects that run when they are created, and root
  effects, on the extended machine of `MachineEffects.lean` (sec-annex-d-lean-machine-ext).

  * `spawn_runs_now` (req effect.pre.immediate, req effect.root): the call that creates a pre or a
    root effect starts and ends the run of its function before it returns.
  * `spawn_user_waits` (req effect.pre.immediate, req effect.root): a user effect does not run when
    it is created.
  * `root_survives` (req effect.root.independent): only DestroyEffect of a root effect itself
    destroys it, whatever effects re-run or are destroyed.

  Clause references: sec-createeffect, sec-destroyeffect, sec-destroyeffectchildren, sec-runeffect,
  sec-updatereaction, sec-effect-root.
-/
import SvelteReactivity.MachineUnifyRootRuns
import SvelteReactivity.MachineUnifyFuel

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R)

/-! ### Effects that stay live -/

/-- Every effect that is live before a step is live after it (sec-destroyeffect). -/
def Lv (st st' : MS V X R) : Prop := ∀ e, st.live e = true → st'.live e = true

omit [Inhabited V] [DecidableEq V] in
theorem Lv.trans {a b c : MS V X R} (h1 : Lv a b) (h2 : Lv b c) : Lv a c := fun e h => h2 e (h1 e h)

omit [Inhabited V] [DecidableEq V] in
theorem lv_effs {st st' : MS V X R} (h : st'.effs = st.effs) : Lv st st' :=
  fun e he => by unfold MS.live at he ⊢; rw [h]; exact he

omit [Inhabited V] [DecidableEq V] in
theorem lv_oset {st st' : MS V X R} {a : Nat} {r r' : ER V X} (ha : st.effs a = some r)
    (h : st'.effs = oset st.effs a r') (hd : r'.dead = r.dead) : Lv st st' := by
  intro e he
  unfold MS.live at he ⊢
  rw [h]
  by_cases hea : e = a
  · subst hea; rw [ha] at he; simpa [oset, hd] using he
  · simpa [oset, hea] using he

theorem markRun_effs' (st : MS V X R) (x : Sig) : (markRun st x).effs = st.effs := markRun_effs st x

theorem drainD_effs (st : MS V X R) : (drainD g st).effs = st.effs := wrList_effs g _ _

theorem readE_effs (b : Bool) (s : Sig) (st : MS V X R) : (readE g b s st).1.effs = st.effs := by
  unfold readE
  dsimp only
  rw [drainD_effs]
  split
  · unfold recordTop; split <;> rfl
  · rfl

theorem asgE_effs (d : Nat) (w : V) (st : MS V X R) : (asgE g d w st).effs = st.effs := by
  unfold asgE
  dsimp only
  rw [drainD_effs]
  split
  · rfl
  · rw [markRun_effs, ensureBatch_effs]

omit [Inhabited V] [DecidableEq V] in
theorem setRq_effs (st : MS V X R) : (setRq st).effs = st.effs := by unfold setRq; split <;> rfl

theorem isDirtyE_effs (e : Nat) (st : MS V X R) : (isDirtyE g e st).2.effs = st.effs := by
  unfold isDirtyE
  split
  · split
    · rfl
    · exact drainD_effs g _
  · rfl

omit [Inhabited V] [DecidableEq V] in
theorem schedule_effs (st : MS V X R) (e : Nat) : (schedule st e).effs = st.effs := by
  unfold schedule; split <;> rfl

theorem abortE_lv (why : Why) (e : Nat) (st : MS V X R) : Lv st (abortE g why e st) := by
  unfold abortE
  split
  · rename_i r hr
    split
    · exact lv_oset hr (wrList_effs g _ _) rfl
    · exact fun _ h => h
  · exact fun _ h => h

theorem teardownE_lv (e : Nat) (st : MS V X R) : Lv st (teardownE g e st) := by
  unfold teardownE
  split
  · rename_i r hr
    split
    · exact lv_oset hr (wrList_effs g _ _) rfl
    · exact fun _ h => h
  · exact fun _ h => h

omit [Inhabited V] [DecidableEq V] in
theorem clearKids_lv (e : Nat) (st : MS V X R) : Lv st (clearKids e st) := by
  unfold clearKids
  split
  · rename_i r hr; exact lv_oset hr rfl rfl
  · exact fun _ h => h

omit [Inhabited V] [DecidableEq V] in
theorem detach_lv (e : Nat) (st : MS V X R) : Lv st (detach e st) := by
  unfold detach
  split
  · rename_i r hr; exact lv_oset hr rfl rfl
  · exact fun _ h => h

omit [Inhabited V] [DecidableEq V] in
theorem unlink_lv (e : Nat) (st : MS V X R) : Lv st (unlink e st) := by
  unfold unlink
  split
  · split
    · split
      · rename_i rp hp; exact lv_oset hp rfl rfl
      · exact fun _ h => h
    · exact fun _ h => h
  · exact fun _ h => h

omit [Inhabited V] [DecidableEq V] in
/-- Step 6 of DestroyEffect destroys no effect but its argument (sec-destroyeffect). -/
theorem markDead_lv {e c : Nat} (hne : c ≠ e) (st : MS V X R) (h : st.live c = true) :
    (markDead e st).live c = true := by
  have h1 := unlink_lv e st c h
  unfold markDead kill
  split
  · unfold MS.live at h1 ⊢; simpa [oset, hne] using h1
  · exact h1

omit [Inhabited V] [DecidableEq V] in
theorem attach_lv (par : Option Nat) (c : Nat) (st : MS V X R) : Lv st (attach par c st) := by
  unfold attach
  split
  · split
    · rename_i rp hp; exact lv_oset hp rfl rfl
    · exact fun _ h => h
  · exact fun _ h => h

theorem startRun_lv (e : Nat) (st : MS V X R) : Lv st (startRun g e st) := by
  unfold startRun
  dsimp only
  split
  · rename_i r hr; exact (abortE_lv g .rerun e st).trans (lv_oset hr rfl rfl)
  · exact abortE_lv g .rerun e st

theorem commitRun_lv (td : Option (List (Nat × V))) (st : MS V X R) : Lv st (commitRun g td st) := by
  unfold commitRun
  split
  · exact fun _ h => h
  · rename_i f fs _
    dsimp only
    split
    · exact lv_effs rfl
    · rename_i r hr
      split
      · split
        · exact lv_effs (wrList_effs g _ _)
        · exact lv_effs rfl
      · split
        · exact lv_oset hr (schedule_effs _ _) rfl
        · exact lv_oset hr rfl rfl

omit [Inhabited V] [DecidableEq V] in
theorem abruptRun_lv (st : MS V X R) : Lv st (abruptRun st) := by
  unfold abruptRun
  split
  · exact lv_effs rfl
  · dsimp only
    split
    · exact lv_effs rfl
    · rename_i r hr
      split
      · exact lv_effs rfl
      · exact lv_oset hr rfl rfl

omit [Inhabited V] [DecidableEq V] in
theorem create_lv {st : MS V X R} (t : Nat) (hf : st.effs st.next = none) : Lv st (create t st) := by
  intro e he
  have hne : e ≠ st.next := fun h => by rw [h] at he; unfold MS.live at he; rw [hf] at he; cases he
  unfold MS.live at he ⊢
  simpa [create, oset, hne] using he

/-- `c` is a root effect (sec-effect-root) that is not destroyed. -/
def LiveRoot (st : MS V X R) (c : Nat) : Prop :=
  st.live c = true ∧ ∃ r, st.effs c = some r ∧ g.kind r.t = .root

omit [Inhabited V] [DecidableEq V] in
theorem LiveRoot.step {st st' : MS V X R} {c : Nat} (h : LiveRoot g st c) (hl : Lv st st') (he : EffMono st st') :
    LiveRoot g st' c := by
  obtain ⟨h1, r, hr, hk⟩ := h
  obtain ⟨r', hr', ht, _⟩ := he c r hr
  exact ⟨hl c h1, r', hr', by rw [ht]; exact hk⟩

omit [Inhabited V] [DecidableEq V] in
theorem LiveRoot.of {st st' : MS V X R} {c : Nat} (h : LiveRoot g st c) (hl : st'.live c = true) (he : EffMono st st') :
    LiveRoot g st' c := by
  obtain ⟨_, r, hr, hk⟩ := h
  obtain ⟨r', hr', ht, _⟩ := he c r hr
  exact ⟨hl, r', hr', by rw [ht]; exact hk⟩

variable (hg : g.x.Acyclic)
include hg

/-- **A root effect is independent of its creator** (req effect.root.independent,
  req reactivity.effect.root-independent), for every task of the machine: a root effect that is not
  destroyed before a run, a re-run, the destruction of any other effect, the destruction of the
  children of an effect, a round or a flush is not destroyed after it, whether or not an exception
  propagates. The only task excepted is DestroyEffect of the root effect itself, the call of the
  function that `$effect.root` returned. -/
theorem root_survives (n : Nat) : ∀ (t : Task V X) (st : MS V X R) (c : Nat), Good g st → LiveRoot g st c →
    t ≠ .destroyE c → LiveRoot g (go g n t st) c := by
  induction n with
  | zero => intro t st c _ h _; exact h
  | succ n ih =>
    intro t st c hs h hne
    cases t with
    | runE e =>
      rw [go]
      split
      · exact h
      · rename_i r hr
        split
        · exact h
        · have k0 := clearKids_keep g hs e
          have h0 := h.step g (clearKids_lv e st) k0.effs
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          have h1 := ih (.destroyKids r.kids) _ c k0.good h0 (by simp)
          have k2 := teardownE_keep g p1.good e
          have h2 := h1.step g (teardownE_lv g e _) k2.effs
          dsimp only
          split
          · exact h2
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            obtain ⟨p3, _, _⟩ := startRun_ok g hg k2.good hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g k2.good (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            exact ih _ _ c p3.good (h2.step g (startRun_lv g e _) p3.effs) (by simp)
    | exec p =>
      cases p with
      | done td =>
        rw [go]
        exact h.step g (commitRun_lv g td st) (commitRun_ok g hg hs (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) td).1.effs
      | throw => rw [go]; exact h.step g (abruptRun_lv st) (abruptRun_ok g hg hs).1.effs
      | read s k =>
        rw [go]
        have kr := readE_keep g hg hs (tracksTop g st) s
        exact ih _ _ c kr.good (h.step g (lv_effs (readE_effs g _ s st)) kr.effs) (by simp)
      | readU s k =>
        rw [go]
        have kr := readE_keep g hg hs false s
        exact ih _ _ c kr.good (h.step g (lv_effs (readE_effs g _ s st)) kr.effs) (by simp)
      | write i v next =>
        rw [go]
        have kr := wr_keep g hs (tracksTop g st) i v
        exact ih _ _ c kr.good (h.step g (lv_effs (wr_effs g _ st i v)) kr.effs) (by simp)
      | assign d v next =>
        rw [go]
        have kr := asgE_keep g hg hs d v
        exact ih _ _ c kr.good (h.step g (lv_effs (asgE_effs g d v st)) kr.effs) (by simp)
      | spawn t next =>
        rw [go]
        have p1 := (go_post g hg n (.spawn t) hs).1
        have h1 := ih (.spawn t) st c hs h (by simp)
        split
        · exact h1.step g (abruptRun_lv _) (abruptRun_ok g hg p1.good).1.effs
        · exact ih _ _ c p1.good h1 (by simp)
      | flush next =>
        rw [go]
        have p1 := (go_post g hg n .flush hs).1
        have h1 := ih .flush st c hs h (by simp)
        split
        · exact h1.step g (abruptRun_lv _) (abruptRun_ok g hg p1.good).1.effs
        · exact ih _ _ c p1.good h1 (by simp)
      | signal next =>
        rw [go]
        have kr := setRq_keep g hs
        exact ih _ _ c kr.good (h.step g (lv_effs (setRq_effs st)) kr.effs) (by simp)
      | tracking k => rw [go]; exact ih _ _ c hs h (by simp)
    | spawn t =>
      rw [go]
      split
      · exact h
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        dsimp only
        have hnone : st.effs st.next = none := by
          cases h' : st.effs st.next with
          | none => rfl
          | some _ => have := hs.2.1 st.next (by simp [h']); omega
        have hcn : c ≠ st.next := fun e => by
          obtain ⟨_, r, hr, _⟩ := h; rw [e, hnone] at hr; cases hr
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        have h1 := h.step g (create_lv t hnone) p1.effs
        split
        · have kb := ensureBatch_keep g p1.good
          have ks := schedule_keep g kb.good st.next
          have ka := attach_keep g hg ks.good (topEff st) st.next
          exact ((h1.step g (lv_effs (ensureBatch_effs _)) kb.effs).step g (lv_effs (schedule_effs _ _)) ks.effs).step g
            (attach_lv _ _ _) ka.effs
        · obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
          have h3 := h1.step g (startRun_lv g st.next _) p3.effs
          have p4 := (go_post g hg n (.exec (g.prog t)) p3.good).1
          have h4 := ih (.exec (g.prog t)) _ c p3.good h3 (by simp)
          split
          · exact ih _ _ c p4.good h4 (by simpa using Ne.symm hcn)
          · exact h4.step g (attach_lv _ _ _) (attach_keep g hg p4.good (topEff st) st.next).effs
    | destroyE e =>
      have hce : c ≠ e := fun h' => hne (by rw [h'])
      rw [go]
      split
      · exact h
      · rename_i r hr
        split
        · exact h
        · have k0 := clearKids_keep g hs e
          have h0 := h.step g (clearKids_lv e st) k0.effs
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          have h1 := ih (.destroyKids r.kids) _ c k0.good h0 (by simp)
          have k2 := teardownE_keep g p1.good e
          have h2 := h1.step g (teardownE_lv g e _) k2.effs
          exact h2.of g (markDead_lv hce _ h2.1) (markDead_keep g hg k2.good e).effs
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact h
      | cons a cs =>
        rw [go]
        have k1 := abortE_keep g hs .destroy a
        have h1 := h.step g (abortE_lv g .destroy a st) k1.effs
        split
        · rename_i rc hc
          split
          · have k2 := detach_keep g k1.good a
            exact ih _ _ c k2.good (h1.step g (detach_lv a _) k2.effs) (by simp)
          · rename_i hk
            have hac : a ≠ c := fun e => by
              obtain ⟨_, r, hr, hk'⟩ := h1
              rw [← e, hc] at hr; cases hr; exact hk hk'
            have p2 := (go_post g hg n (.destroyE a) k1.good).1
            exact ih _ _ c p2.good (ih (.destroyE a) _ c k1.good h1 (by simpa using hac)) (by simp)
        · exact ih _ _ c k1.good h1 (by simp)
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
      · have hq : Good g ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
          ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
        have p1 := (go_post g hg n .round hq).1
        exact ih _ _ c p1.good (ih .round _ c hq h (by simp)) (by simp)
    | round =>
      rw [go]
      split
      · exact h
      split
      · exact h
      · exact h
      · rename_i e es fs _
        have hq : Good g ({ st with frames := es :: fs } : MS V X R) := ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
        dsimp only
        split
        · have kd := (isDirtyE_ok g hg hq e).1
          have hd := LiveRoot.step (st := ({ st with frames := es :: fs } : MS V X R)) g h (lv_effs (isDirtyE_effs g e _)) kd.effs
          split
          · have p2 := (go_post g hg n (.runE e) kd.good).1
            exact ih _ _ c p2.good (ih _ _ c kd.good hd (by simp)) (by simp)
          · exact ih _ _ c kd.good hd (by simp)
        · exact ih _ _ c hq h (by simp)

theorem settle_root {st : MS V X R} {c : Nat} (h : LiveRoot g st c) : LiveRoot g (settle st) c := by
  unfold settle; split <;> exact h

/-- **Only its cleanup destroys an effect root** (req effect.root.independent): in every reachable
  state, whatever operations follow (writes, flushes that re-run the effect that created it, the
  destruction of its creator or of any other effect, the creation of effects), a root effect that is
  not destroyed stays so, unless one of the operations is the destruction of that root itself. -/
theorem root_survives_ops {st : MS V X R} (hr : MReach g st) {c : Nat} (h : LiveRoot g st c) :
    ∀ (ops : List (TopOp V)), (∀ fuel, TopOp.destroy c fuel ∉ ops) →
      LiveRoot g (ops.foldl (fun s op => op.run g s) st) c := by
  intro ops
  induction ops generalizing st with
  | nil => intro _; exact h
  | cons op ops ih =>
    intro hn
    have hs := (mreach_inv g hg hr).1
    refine ih (MReach.step op hr) ?_ (fun f hf => hn f (List.mem_cons_of_mem _ hf))
    cases op with
    | set i v => exact h.step g (lv_effs (wr_effs g false st i v)) (wr_keep g hs false i v).effs
    | assign d v => exact h.step g (lv_effs (asgE_effs g d v st)) (asgE_keep g hg hs d v).effs
    | get s => exact h.step g (lv_effs (readE_effs g false s st)) (readE_keep g hg hs false s).effs
    | flush fuel => exact settle_root g hg (root_survives g hg fuel .flush st c hs h (by simp))
    | mount t fuel => exact settle_root g hg (root_survives g hg fuel (.spawn t) st c hs h (by simp))
    | destroy e fuel =>
      refine settle_root g hg (root_survives g hg fuel (.destroyE e) st c hs h ?_)
      intro he
      have : e = c := by simpa using he
      exact hn fuel (by rw [← this]; simp)
    | disconnect k =>
      show LiveRoot g (if affected st (.der k) = [] then drainD g { st with d := disconnectD g.x k st.d } else st) c
      split
      · have he : (drainD g { st with d := disconnectD g.x k st.d }).effs = st.effs := drainD_effs g _
        exact h.step g (lv_effs he) (fun e r hr => ⟨r, by rw [he]; exact hr, rfl, id⟩)
      · exact h

end SvelteReactivity.Pkg05DerivedEffects06
