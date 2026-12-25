/-
  Annex D.1, package 07-reactivity-03: no update is lost in the machine `goO`, also for the effects below a root
  effect that outlived its creator, and the function and the teardown of a root effect.

  `goO_ok` carries the invariants of `MachineEffectProofs.lean` (`Good`, `GI`, `Post`) and of
  `MachineUnifyTracking.lean` (`RootInv`) through the tasks of `goO`, which add the effects that the evaluation of a
  derived creates and the values that effects return. Consequences:

  * `flush_settles_o`: after a flush that returns normally, every live effect is up to date;
  * `keeps_running` (req reactivity.effect.root-independent): an effect whose last run read a signal that has changed
    runs in the next flush that completes, or is destroyed;
  * `root_teardown_kept` (req reactivity.effect.root-independent): no operation but the destruction of the root effect
    itself calls its teardown or runs its function again.

  Clause references: sec-flushbatch, sec-processbatch, sec-isdirty, sec-scheduleeffect, sec-executederived,
  sec-updatereaction, sec-effect-root, sec-destroyeffectchildren.
-/
import SvelteReactivity.Pkg07Reactivity03Abort
import SvelteReactivity.Pkg07Reactivity01Values

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity03

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.XSim (VR get_vs verStep_lw)
open SvelteReactivity.Pkg07Reactivity01 (VI VS vr_nil vs_self vs_refl vs_oset readE_vi commitRun_vi abruptRun_vi startRun_vs)

variable {V X R : Type} [Inhabited V] [DecidableEq V]

/-! ### Root effects have no dependency and no pending re-run -/

/-- A step that creates no effect and keeps the template and the mark `forced` of every effect. -/
def Fo (a b : MS V X R) : Prop :=
  ∀ e r', b.effs e = some r' → ∃ r, a.effs e = some r ∧ r'.t = r.t ∧ r'.forced = r.forced

theorem Fo.refl (a : MS V X R) : Fo a a := fun _ r h => ⟨r, h, rfl, rfl⟩

theorem Fo.trans {a b c : MS V X R} (h : Fo a b) (k : Fo b c) : Fo a c := by
  intro e r hr
  obtain ⟨r1, h1, h2, h3⟩ := k e r hr
  obtain ⟨r2, k1, k2, k3⟩ := h e r1 h1
  exact ⟨r2, k1, h2.trans k2, h3.trans k3⟩

theorem Fo.eq {a b : MS V X R} (h : b.effs = a.effs) : Fo a b := fun _ r hr => ⟨r, by rw [← h]; exact hr, rfl, rfl⟩

theorem Fo.oset {a b : MS V X R} {x : Nat} {r r' : ER V X} (hr : a.effs x = some r) (hb : b.effs = oset a.effs x r')
    (ht : r'.t = r.t) (hf : r'.forced = r.forced) : Fo a b := by
  intro e q hq
  rw [hb] at hq; simp only [XM.oset] at hq
  split at hq
  · rename_i h; subst h; cases hq; exact ⟨r, hr, ht, hf⟩
  · exact ⟨q, hq, rfl, rfl⟩

/-- The invariant of root effects: `RootInv` (a root effect has no dependency), and no root effect is marked for an
  unconditional re-run (step 7.c of sec-updatereaction needs a read); and versions stand for values (`VI`,
  sec-newversion). -/
structure RV (g : MG V X R) (st : MS V X R) : Prop where
  root : RootInv g st
  forced : ∀ e r, st.effs e = some r → g.kind r.t = .root → r.forced = false
  vi : VI st

theorem RV.step {g : MG V X R} {a b : MS V X R} (h : RV g a) (k : RK a b) (f : Fo a b) (v : VI b) : RV g b := by
  refine ⟨h.1.rk g k, fun e r hr hk => ?_, v⟩
  obtain ⟨r0, h1, h2, h3⟩ := f e r hr
  rw [h3]; exact h.2 e r0 h1 (by rw [← h2]; exact hk)

theorem RV.q {g : MG V X R} {a b : MS V X R} (h : RV g a) (hr : RootInv g b) (he : b.effs = a.effs) (v : VI b) : RV g b :=
  ⟨hr, fun e r h1 hk => h.2 e r (by rw [← he]; exact h1) hk, v⟩

/-- A step that changes neither the signals, the records nor the runs in progress. -/
theorem RV.same {g : MG V X R} {a b : MS V X R} (h : RV g a) (hd : b.d = a.d) (he : b.effs = a.effs) (hs : b.stk = a.stk) : RV g b :=
  h.step (rk_eq he hs) (Fo.eq he) ⟨fun e r hr => by rw [hd]; exact h.vi.1 e r (by rw [← he]; exact hr),
    fun f hf => by rw [hd]; exact h.vi.2 f (by rw [← hs]; exact hf)⟩

/-- An elementary operation, for the three invariants. -/
structure El (g : MG V X R) (a b : MS V X R) : Prop where
  keep : Keep g a b
  rv : RV g a → RV g b
  ver : VerStep a.d b.d

theorem El.trans {g : MG V X R} {a b c : MS V X R} (h : El g a b) (k : El g b c) : El g a c :=
  ⟨h.keep.trans g k.keep, fun r => k.rv (h.rv r), h.ver.trans k.ver⟩

section elem
variable (g : MG V X R) (hg : g.x.Acyclic)
include hg

theorem clearKids_el {st : MS V X R} (hs : Good g st) (e : Nat) : El g st (clearKids e st) := by
  refine ⟨clearKids_keep g hs e, fun h => h.step (clearKids_rk e st) ?_ ((Pkg07Reactivity01.clearKids_vs g hg hs e).vi h.vi), (Pkg07Reactivity01.clearKids_vs g hg hs e).d⟩
  unfold clearKids; split
  · rename_i r hr; exact Fo.oset hr rfl rfl rfl
  · exact Fo.refl _

theorem detach_el {st : MS V X R} (hs : Good g st) (e : Nat) : El g st (detach e st) := by
  refine ⟨detach_keep g hs e, fun h => h.step (detach_rk e st) ?_ ((Pkg07Reactivity01.detach_vs g hg hs e).vi h.vi), (Pkg07Reactivity01.detach_vs g hg hs e).d⟩
  unfold detach; split
  · rename_i r hr; exact Fo.oset hr rfl rfl rfl
  · exact Fo.refl _

theorem attach_el {st : MS V X R} (hs : Good g st) (p : Option Nat) (c : Nat) : El g st (attach p c st) := by
  refine ⟨attach_keep g hg hs p c, fun h => h.step (attach_rk p c st) ?_ ((Pkg07Reactivity01.attach_vs g hg hs p c).vi h.vi), (Pkg07Reactivity01.attach_vs g hg hs p c).d⟩
  unfold attach; split
  · split
    · rename_i r hr; exact Fo.oset hr rfl rfl rfl
    · exact Fo.refl _
  · exact Fo.refl _

omit hg in
theorem abortE_fo (w : Why) (e : Nat) (st : MS V X R) : Fo st (abortE g w e st) := by
  rcases abortE_form g w e st with ⟨h, _⟩ | ⟨r, hr, _, h⟩
  · rw [h]; exact Fo.refl _
  · exact Fo.oset (r' := { r with req := false }) hr h.effs rfl rfl

theorem abortE_el {st : MS V X R} (hs : Good g st) (w : Why) (e : Nat) : El g st (abortE g w e st) :=
  ⟨abortE_keep g hs w e, fun h => h.step (abortE_rk g w e st) (abortE_fo g w e st) ((Pkg07Reactivity01.abortE_vs g hg hs w e).vi h.vi), (Pkg07Reactivity01.abortE_vs g hg hs w e).d⟩

theorem teardownE_el {st : MS V X R} (hs : Good g st) (e : Nat) : El g st (teardownE g e st) := by
  refine ⟨teardownE_keep g hs e, fun h => h.step (teardownE_rk g e st) ?_ ((Pkg07Reactivity01.teardownE_vs g hg hs e).vi h.vi), (Pkg07Reactivity01.teardownE_vs g hg hs e).d⟩
  rcases teardownE_form g e st with ⟨h', _⟩ | ⟨r, hr, _, h'⟩
  · rw [h']; exact Fo.refl _
  · exact Fo.oset (r' := { r with td := none }) hr h'.effs rfl rfl

theorem markDead_el {st : MS V X R} (hs : Good g st) (e : Nat) : El g st (markDead e st) := by
  refine ⟨markDead_keep g hg hs e, fun h => h.step (markDead_rk e st) ?_ ((Pkg07Reactivity01.markDead_vs g hg hs e).vi h.vi), (Pkg07Reactivity01.markDead_vs g hg hs e).d⟩
  have h1 : Fo st (unlink e st) := by
    unfold unlink; split
    · split
      · split
        · rename_i r hr; exact Fo.oset hr rfl rfl rfl
        · exact Fo.refl _
      · exact Fo.refl _
    · exact Fo.refl _
  refine h1.trans ?_
  unfold markDead kill; split
  · rename_i r hr; exact Fo.oset hr rfl rfl rfl
  · exact Fo.refl _

theorem setReq_el {st : MS V X R} (hs : Good g st) (e : Nat) (b : Bool) : El g st (setReq e b st) := by
  rcases setReq_form e b st with h | ⟨r, hr, h⟩
  · rw [h]; exact ⟨Keep.refl g hs, id, vs_self g hg hs⟩
  · rw [h]
    have v : VS st ({ st with effs := oset st.effs e { r with req := b } } : MS V X R) := vs_oset g hg hs rfl hr rfl rfl rfl
    refine ⟨keep_oset' g hs (r' := { r with req := b }) hr rfl rfl rfl rfl rfl, fun h' => h'.step ?_ ?_ (v.vi h'.vi), v.d⟩
    · exact rk_oset (r' := { r with req := b }) hr rfl rfl rfl rfl
    · exact Fo.oset (r' := { r with req := b }) hr rfl rfl rfl

theorem markReq_el {st : MS V X R} (hs : Good g st) : El g st (markReq st) := by
  unfold markReq; split
  · exact ⟨Keep.refl g hs, id, vs_self g hg hs⟩
  · exact setReq_el g hg hs _ _

theorem setRq_el {st : MS V X R} (hs : Good g st) : El g st (setRq st) :=
  ⟨setRq_keep g hs, fun h => h.step (setRq_rk st) (Fo.eq (setRq_q st).effs) ((Pkg07Reactivity01.setRq_vs g hg hs).vi h.vi), (Pkg07Reactivity01.setRq_vs g hg hs).d⟩

theorem wr_el {st : MS V X R} (hs : Good g st) (b : Bool) (i : Nat) (v : V) : El g st (wr g b st i v) :=
  ⟨wr_keep g hs b i v, fun h => h.step (wr_rk g b st i v) (Fo.eq (wr_q g b st i v).effs) ((Pkg07Reactivity01.wr_vs g hg hs b i v).vi h.vi), (Pkg07Reactivity01.wr_vs g hg hs b i v).d⟩

theorem ensureBatch_el {st : MS V X R} (hs : Good g st) : El g st (ensureBatch st) :=
  ⟨ensureBatch_keep g hs, fun h => h.step (ensureBatch_rk st) (Fo.eq (ensureBatch_q st).effs) ((Pkg07Reactivity01.ensureBatch_vs g hg hs).vi h.vi), (Pkg07Reactivity01.ensureBatch_vs g hg hs).d⟩

theorem schedule_el {st : MS V X R} (hs : Good g st) (e : Nat) : El g st (schedule st e) :=
  ⟨schedule_keep g hs e, fun h => h.step (schedule_rk st e) (Fo.eq (schedule_q st e).effs) ((Pkg07Reactivity01.schedule_vs g hg hs e).vi h.vi), (Pkg07Reactivity01.schedule_vs g hg hs e).d⟩


theorem asgE_el {st : MS V X R} (hs : Good g st) (d : Nat) (v : V) : El g st (asgE g d v st) :=
  ⟨asgE_keep g hg hs d v, fun h => h.step (asgE_rk g d v st) (Fo.eq (asgE_q g d v st).effs) ((Pkg07Reactivity01.asgE_vs g hg hs d v).vi h.vi), (Pkg07Reactivity01.asgE_vs g hg hs d v).d⟩

theorem readE_ver {st : MS V X R} (hs : Good g st) (b : Bool) (s : Sig) : VerStep st.d (readE g b s st).1.d := by
  have g1 := (keep_dframe g hs _ (DReach.get s hs.1) (get_frame g hg hs.1 s)).good
  unfold readE
  dsimp only
  refine VerStep.trans (get_vs g hg hs.1 s) ?_
  have h : ∀ S : MS V X R, Good g S → S.d = (get g.x s st.d).1 → VerStep (get g.x s st.d).1 (drainD g S).d := by
    intro S hS hd; rw [← hd]; exact (Pkg07Reactivity01.drainD_vs g hg hS).d
  split
  · refine h _ (recordTop_keep g g1 _ _ _).good ?_
    unfold recordTop; split <;> rfl
  · exact h _ g1 rfl

theorem readT_el {st : MS V X R} (hs : Good g st) (s : Sig) : El g st (readE g (tracksTop g st) s st).1 :=
  ⟨readE_keep g hg hs _ s, fun h => h.q (readE_root g h.1 s) (readE_q g _ s st).effs (readE_vi g hg hs h.vi _ s), readE_ver g hg hs _ s⟩

theorem readU_el {st : MS V X R} (hs : Good g st) (s : Sig) : El g st (readE g false s st).1 :=
  ⟨readE_keep g hg hs false s, fun h => h.q (h.1.rk g ((rk_eq (by rfl) (by rfl)).trans (drainD_rk g _))) (readE_q g _ s st).effs (readE_vi g hg hs h.vi _ s), readE_ver g hg hs _ s⟩

theorem isDirtyE_el {st : MS V X R} (hs : Good g st) (e : Nat) : El g st (isDirtyE g e st).2 :=
  ⟨(isDirtyE_ok g hg hs e).1, fun h => h.step (isDirtyE_rk g e st) (Fo.eq (isDirtyE_q g e st).effs) ((Pkg07Reactivity01.isDirtyE_vs g hg hs e).vi h.vi), (Pkg07Reactivity01.isDirtyE_vs g hg hs e).d⟩

end elem

/-! ### Every task -/

/-- What a task guarantees: `Post`, the invariant `GI` for the exempt effects `E`, the invariant of root effects, and,
  unless an exception propagates, the runs and rounds that it leaves (`stk`, `frames`). -/
structure Done (g : MG V X R) (E : List Nat) (a b : MS V X R) (fr : List (List Nat)) (sk : List Nat) : Prop where
  post : Post g a b
  gi : GI E b
  rv : RV g b
  shape : b.exc = false → b.frames = fr ∧ b.stk.map Fr.e = sk
  ver : VerStep a.d b.d

/-- The exempt effect on entry to a task. -/
def prO : OT V X → List Nat → List Nat
  | .runE e, E => e :: E
  | _, E => E

/-- The rounds in progress after a task. -/
def frO : OT V X → MS V X R → List (List Nat)
  | .round, a => a.frames.tail
  | _, a => a.frames

/-- The runs in progress after a task. -/
def skO : OT V X → MS V X R → List Nat
  | .exec _, a => (a.stk.map Fr.e).tail
  | _, a => a.stk.map Fr.e

section tasks
variable (g : MG V X R) (hg : g.x.Acyclic)
include hg

theorem Done.same {E : List Nat} {a : MS V X R} (hs : Good g a) (h : GI E a) (r : RV g a) :
    Done g E a a a.frames (a.stk.map Fr.e) := ⟨Post.refl g hs, h, r, fun _ => ⟨rfl, rfl⟩, vs_self g hg hs⟩

theorem Done.el {E : List Nat} {a b : MS V X R} (k : El g a b) (h : GI E a) (r : RV g a) :
    Done g E a b a.frames (a.stk.map Fr.e) := ⟨k.keep.post, k.keep.gi g h, k.rv r, fun _ => ⟨k.keep.frames, k.keep.stk⟩, k.ver⟩

omit hg in
/-- A task after which an exception propagates. -/
theorem Done.exc {E : List Nat} {a b : MS V X R} (p : Post g a b) (r : RV g b) (hx : b.exc = true)
    (v : VerStep a.d b.d) (fr : List (List Nat)) (sk : List Nat) : Done g E a b fr sk :=
  ⟨p, gi_of_exc E hx, r, fun h => (by rw [hx] at h; cases h), v⟩

theorem raise_done {E : List Nat} {a : MS V X R} (hs : Good g a) (r : RV g a) (fr : List (List Nat)) (sk : List Nat) :
    Done g E a (raise a) fr sk := .exc g (post_exc g hs) (r.same rfl rfl rfl) rfl (vs_self g hg hs) _ _

omit hg in
/-- One task after another: the runs and rounds of the second start from those of the first. -/
theorem Done.seq {E E' : List Nat} {a b c : MS V X R} {fr fr' : List (List Nat)} {sk sk' : List Nat} (h : Done g E a b fr sk)
    (k : Done g E' b c fr' sk') {fr2 : List (List Nat)} {sk2 : List Nat}
    (hh : b.frames = fr → b.stk.map Fr.e = sk → fr' = fr2 ∧ sk' = sk2) : Done g E' a c fr2 sk2 := by
  refine ⟨h.post.trans g k.post, k.gi, k.rv, fun hx => ?_, h.ver.trans k.ver⟩
  obtain ⟨h1, h2⟩ := h.shape (excF g k.post hx)
  obtain ⟨k1, k2⟩ := k.shape hx
  obtain ⟨e1, e2⟩ := hh h1 h2
  exact ⟨k1.trans e1, k2.trans e2⟩

theorem createP_ok {st : MS V X R} {E : List Nat} (hs : Good g st) (hsv : g.server = false) (hgi : GI E st) (hr : RV g st)
    (par : Option Nat) (t : Nat) :
    Done g (st.next :: E) st (createP par t st) st.frames (st.stk.map Fr.e) ∧ (createP par t st).live st.next = true := by
  have hc : (createP par t st).effs st.next = some ⟨t, par, [], [], false, false, false, none, 0, false⟩ := by simp [createP, oset]
  have hne : ∀ e, e ≠ st.next → (createP par t st).effs e = st.effs e := fun e h => by simp [createP, oset, h]
  have hlt : ∀ e r, st.effs e = some r → e ≠ st.next := fun e r h he => by
    have := hs.2.1 e (by simp [h]); omega
  refine ⟨⟨⟨⟨hs.1, fun e he => ?_, hs.2.2.1, fun h => by rw [show g.server = true from h] at hsv; cases hsv⟩, id,
    ⟨[MEv.create st.next t par], rfl, by simp, by simp⟩, fun e r h => ⟨r, by rw [hne e (hlt e r h), h], rfl, id⟩,
    Nat.le_refl _, id, Nat.le_refl _, fun _ h => h⟩, fun hx e he hl hrn hd => ?_, ⟨⟨fun f hf => ?_, fun e q hq hk => ?_⟩, fun e q hq hk => ?_, ⟨fun e q hq => ?_, hr.vi.2⟩⟩,
    fun _ => ⟨rfl, rfl⟩, vs_self g hg hs⟩, by unfold MS.live; rw [hc]; rfl⟩
  · show e < st.next + 1
    by_cases h : e = st.next
    · omega
    · rw [hne e h] at he; have := hs.2.1 e he; omega
  · have h1 : e ≠ st.next := fun h => he (by simp [h])
    have e1 : (createP par t st).live e = st.live e := by unfold MS.live; rw [hne e h1]
    have e2 : (createP par t st).dirtyB e = st.dirtyB e := by unfold MS.dirtyB; rw [hne e h1]; rfl
    rw [e1] at hl; rw [e2] at hd
    exact hgi hx e (fun h => he (List.mem_cons_of_mem _ h)) hl hrn hd
  · obtain ⟨h1, h2⟩ := hr.1.1 f hf
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h1
    have h3 := hne f.e (hlt _ q hq)
    exact ⟨by rw [h3]; exact h1, fun hrt => h2 (by unfold isRootB at *; rw [h3] at hrt; exact hrt)⟩
  · by_cases h : e = st.next
    · subst h; rw [hc] at hq; cases hq; rfl
    · rw [hne e h] at hq; exact hr.1.2 e q hq hk
  · by_cases h : e = st.next
    · subst h; rw [hc] at hq; cases hq; rfl
    · rw [hne e h] at hq; exact hr.2 e q hq hk
  · by_cases h : e = st.next
    · subst h; rw [hc] at hq; cases hq; exact vr_nil _
    · rw [hne e h] at hq; exact hr.vi.1 e q hq

theorem startRun_done {st : MS V X R} {E : List Nat} (hs : Good g st) {e : Nat} (hl : st.live e = true)
    (hgi : GI (e :: E) st) (hr : RV g st) :
    Done g E st (startRun g e st) st.frames (e :: st.stk.map Fr.e) := by
  obtain ⟨p, g1, f1, s1, _⟩ := startRun_ok g hg hs hl hgi
  obtain ⟨r, h1, _⟩ := live_some hl
  refine ⟨p, g1, ⟨startRun_root g hr.1 e (by rw [h1]; rfl), ?_, (startRun_vs g hg hs e).vi hr.vi⟩, fun _ => ⟨f1, s1⟩, (startRun_vs g hg hs e).d⟩
  have ha := ((abortE_el g hg hs .rerun e).rv hr).forced
  unfold startRun; dsimp only; split
  · intro x q hq hk
    simp only [oset] at hq
    split at hq
    · cases hq; rfl
    · exact ha x q hq hk
  · exact ha

theorem commitRun_ver {st : MS V X R} (hs : Good g st) (td : Option (List (Nat × V))) : VerStep st.d (commitRun g td st).d := by
  have h0 := vs_self g hg hs
  unfold commitRun; split
  · exact h0
  · dsimp only; split
    · exact h0
    · split
      · split
        · rename_i ws
          have h : ∀ S : MS V X R, Good g S → S.d = st.d → VerStep st.d (wrList g ws S).d := by
            intro S hS hd; rw [← hd]; exact (Pkg07Reactivity01.wrList_vs g hg ws hS).d
          exact h _ ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩ rfl
        · exact h0
      · split
        · unfold schedule; split <;> exact h0
        · exact h0

theorem commitR_done {st : MS V X R} {E : List Nat} (hs : Good g st) (hgi : GI E st) (hr : RV g st) (td : Option (List (Nat × V))) :
    Done g E st (commitR g td st) st.frames (st.stk.map Fr.e).tail := by
  have h1 : Done g E st (commitRun g td st) st.frames (st.stk.map Fr.e).tail := by
    obtain ⟨p, g1, f1, s1⟩ := commitRun_ok g hg hs hgi td
    refine ⟨p, g1, ⟨commitRun_root g hr.1 td, ?_, commitRun_vi g hg hs hr.vi td⟩, fun _ => ⟨f1, s1⟩, commitRun_ver g hg hs td⟩
    unfold commitRun
    split
    · exact hr.2
    · rename_i f fs hstk
      have hf := (hr.1.1 f (by rw [hstk]; simp)).2
      dsimp only
      split
      · exact hr.2
      · rename_i r hre
        split
        · split
          · intro x q hq hk; rw [(wrList_q g _ _).effs] at hq; exact hr.2 x q hq hk
          · exact hr.2
        · let r' : ER V X :=
            { r with deps := f.acc, ran := true, td := td, req := f.rq, forced := f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i))) }
          have key : ∀ x q, oset st.effs f.e r' x = some q → g.kind q.t = .root → q.forced = false := by
            intro x q hq hk
            simp only [oset] at hq
            split at hq
            · cases hq
              have : f.acc = [] := hf (by
                have hre' : st.effs f.e = some r := hre
                unfold isRootB; rw [hre']; simpa using hk)
              simp [r', this]
            · exact hr.2 x q hq hk
          split
          · intro x q hq hk; rw [(schedule_q _ _).effs] at hq; exact key x q hq hk
          · exact key
  unfold commitR; split
  · exact h1
  · refine h1.seq g (Done.el g hg (setReq_el g hg h1.post.good _ _) h1.gi h1.rv) (fun a b => ⟨a, b⟩)

theorem abruptR_done {st : MS V X R} {E : List Nat} (hs : Good g st) (hr : RV g st) (fr : List (List Nat)) (sk : List Nat) :
    Done g E st (abruptR st) fr sk := by
  obtain ⟨p, x⟩ := abruptRun_ok g hg hs
  have h1 : RV g (abruptRun st) := by
    refine ⟨abruptRun_root g hr.1, ?_, abruptRun_vi hr.vi⟩
    unfold abruptRun; split
    · exact hr.2
    · dsimp only; split
      · exact hr.2
      · rename_i r hre
        split
        · exact hr.2
        · intro y q hq hk
          simp only [oset] at hq
          split at hq
          · rename_i hy; cases hq; exact hr.2 _ r hre hk
          · exact hr.2 y q hq hk
  have v : VerStep st.d (abruptRun st).d := by
    have h0 := vs_self g hg hs
    unfold abruptRun; split
    · exact h0
    · dsimp only; split
      · exact h0
      · split <;> exact h0
  unfold abruptR; split
  · exact .exc g p h1 x v _ _
  · have k := setReq_el g hg p.good (‹Fr V X›).e (reqOf st (‹Fr V X›).e)
    exact .exc g (p.trans g k.keep.post) (k.rv h1) (k.keep.exc.trans x) (v.trans k.ver) _ _

end tasks

section machine
variable {g : OG V X R}

theorem tearO_done (hg : g.x.Acyclic) {st : OS V X R} {E : List Nat} (hs : Good g.mg st.m) (hgi : GI E st.m) (hr : RV g.mg st.m) (e : Nat) :
    Done g.mg E st.m (tearO g e st).m st.m.frames (st.m.stk.map Fr.e) := by
  unfold tearO; split
  · exact raise_done g.mg hg hs hr _ _
  · exact Done.el g.mg hg (teardownE_el g.mg hg hs e) hgi hr

theorem commitO_done (hg : g.x.Acyclic) {st : OS V X R} {E : List Nat} (hs : Good g.mg st.m) (hgi : GI E st.m) (hr : RV g.mg st.m)
    (v : Rv V) : Done g.mg E st.m (commitO g v st).m st.m.frames (st.m.stk.map Fr.e).tail := by
  have h := commitR_done g.mg hg hs hgi hr v.callee
  unfold commitO; split
  · rename_i hn; exact ⟨Post.refl g.mg hs, hgi, hr, fun _ => ⟨rfl, by rw [hn]; rfl⟩, vs_self g.mg hg hs⟩
  · dsimp only; split
    · split
      · exact h.seq g.mg (raise_done (E := E) g.mg hg h.post.good h.rv _ _) (fun _ _ => ⟨rfl, rfl⟩)
      · exact h
    · exact h

/-- **The machine `goO` keeps the invariants** (sec-processbatch, sec-executederived): for every amount of fuel, every task
  and every state in which every live, dirty effect that is not running waits to be visited, the result has the same
  property, no root effect gets a dependency, and, unless an exception propagates, the task leaves the runs and
  rounds in progress that `frO` and `skO` say. -/
theorem goO_ok (hg : g.x.Acyclic) (n : Nat) : ∀ (t : OT V X) (st : OS V X R) (E : List Nat), Good g.mg st.m → GI (prO t E) st.m → RV g.mg st.m →
    Done g.mg E st.m (goO g n t st).m (frO t st.m) (skO t st.m) := by
  induction n with
  | zero => intro t st E hs _ hr; exact raise_done g.mg hg hs hr _ _
  | succ n ih =>
    intro t st E hs hgi hr
    -- a task and then the end of the run by an exception, or the rest of the run
    have rest : ∀ {a : OS V X R} (b : OS V X R) (next : OP V X), Done g.mg E a.m b.m a.m.frames (a.m.stk.map Fr.e) →
        Done g.mg E a.m (if b.m.exc then b.up abruptR else goO g n (.exec next) b).m a.m.frames (a.m.stk.map Fr.e).tail := by
      intro a b next h
      split
      · exact h.seq g.mg (abruptR_done (E := E) g.mg hg h.post.good h.rv _ _) (fun _ _ => ⟨rfl, rfl⟩)
      · exact h.seq g.mg (ih (.exec next) b E h.post.good h.gi h.rv) (fun x y => ⟨x, by simp only [skO]; rw [y]⟩)
    cases t with
    | runE e =>
      rw [goO]
      split
      · rename_i hn
        exact Done.same g.mg hg hs (gi_uncons hgi (fun _ hl => absurd hl (by simp [MS.live, hn]))) hr
      · rename_i r hre
        split
        · rename_i hdd
          exact Done.same g.mg hg hs (gi_uncons hgi (fun _ hl => absurd hl (by simp [MS.live, hre, hdd]))) hr
        · have d0 : Done g.mg (e :: E) st.m (st.up (clearKids e)).m st.m.frames (st.m.stk.map Fr.e) :=
            Done.el g.mg hg (clearKids_el g.mg hg hs e) hgi hr
          have d1 := d0.seq g.mg (ih (.destroyKids r.kids) _ (e :: E) d0.post.good d0.gi d0.rv) (fun x y => ⟨x, y⟩)
          have d2 := d1.seq g.mg (tearO_done (g := g) hg d1.post.good d1.gi d1.rv e) (fun x y => ⟨x, y⟩)
          dsimp only
          split
          · rename_i hc
            exact ⟨d2.post, gi_uncons d2.gi (fun hx hl => by simp [hx, hl] at hc), d2.rv, d2.shape, d2.ver⟩
          · rename_i hc
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
            have d3 := d2.seq g.mg (startRun_done g.mg hg d2.post.good (by simpa using hc.2) d2.gi d2.rv)
              (fun x y => ⟨x, by rw [y]⟩)
            exact d3.seq g.mg (ih (.exec (g.prog r.t)) ((tearO g e (goO g n (.destroyKids r.kids) (st.up (clearKids e)))).up (startRun g.mg e))
              E d3.post.good d3.gi d3.rv) (fun x y => ⟨x, by simp only [skO]; exact (congrArg List.tail y)⟩)
    | exec p =>
      cases p with
      | ret v => rw [goO]; exact commitO_done hg hs hgi hr v
      | throw => rw [goO]; exact abruptR_done g.mg hg hs hr _ _
      | read s k =>
        rw [goO]
        have d1 := Done.el g.mg hg (readT_el g.mg hg hs s) hgi hr
        exact rest _ _ (d1.seq g.mg (ih (.evals (evald st.m.d (readE g.mg (tracksTop g.mg st.m) s st.m).1.d (sigB s)))
          { st with m := (readE g.mg (tracksTop g.mg st.m) s st.m).1 } E d1.post.good d1.gi d1.rv) (fun x y => ⟨x, y⟩))
      | readU s k =>
        rw [goO]
        have d1 := Done.el g.mg hg (readU_el g.mg hg hs s) hgi hr
        exact rest _ _ (d1.seq g.mg (ih (.evals (evald st.m.d (readE g.mg false s st.m).1.d (sigB s)))
          { st with m := (readE g.mg false s st.m).1 } E d1.post.good d1.gi d1.rv) (fun x y => ⟨x, y⟩))
      | write i v next =>
        rw [goO]
        have d1 := Done.el g.mg hg (wr_el g.mg hg hs (tracksTop g.mg st.m) i v) hgi hr
        exact d1.seq g.mg (ih (.exec next) (st.up (fun m => wr g.mg (tracksTop g.mg m) m i v)) E d1.post.good d1.gi d1.rv)
          (fun x y => ⟨x, congrArg List.tail y⟩)
      | assign d v next =>
        rw [goO]
        have d1 := Done.el g.mg hg (asgE_el g.mg hg hs d v) hgi hr
        exact rest _ _ (d1.seq g.mg (ih (.evals (evald st.m.d (asgE g.mg d v st.m).d (d + 1)))
          { st with m := asgE g.mg d v st.m } E d1.post.good d1.gi d1.rv) (fun x y => ⟨x, y⟩))
      | spawn t next => rw [goO]; exact rest _ _ (ih (.spawn (topEff st.m) t) st E hs hgi hr)
      | flush next => rw [goO]; exact rest _ _ (ih .flush st E hs hgi hr)
      | signal next =>
        rw [goO]
        have k1 := markReq_el g.mg hg hs
        have d1 := Done.el g.mg hg (k1.trans (setRq_el g.mg hg k1.keep.good)) hgi hr
        exact d1.seq g.mg (ih (.exec next) (st.up (fun m => setRq (markReq m))) E d1.post.good d1.gi d1.rv)
          (fun x y => ⟨x, congrArg List.tail y⟩)
      | tracking k => rw [goO]; exact ih (.exec (k (tracksTop g.mg st.m))) st E hs hgi hr
    | spawn par t =>
      rw [goO]
      split
      · exact Done.same g.mg hg hs hgi hr
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        obtain ⟨d1, hl1⟩ := createP_ok g.mg hg hs hsv hgi hr par t
        dsimp only
        split
        · have k1 := ensureBatch_el g.mg hg d1.post.good
          have k2 := schedule_el g.mg hg k1.keep.good st.m.next
          have k3 := attach_el g.mg hg k2.keep.good par st.m.next
          have gs : GI E (schedule (ensureBatch (createP par t st.m)) st.m.next) :=
            gi_uncons (k2.keep.gi g.mg (k1.keep.gi g.mg d1.gi)) (fun _ _ _ _ => .inl (by
              obtain ⟨l, e1, m1⟩ := schedule_eq (ensureBatch (createP par t st.m)) st.m.next
              rw [e1]; exact m1))
          have d3 : Done g.mg E st.m (schedule (ensureBatch (createP par t st.m)) st.m.next) st.m.frames (st.m.stk.map Fr.e) :=
            ⟨(d1.post.trans g.mg k1.keep.post).trans g.mg k2.keep.post, gs, k2.rv (k1.rv d1.rv),
              fun _ => ⟨k2.keep.frames.trans k1.keep.frames, k2.keep.stk.trans k1.keep.stk⟩, (d1.ver.trans k1.ver).trans k2.ver⟩
          exact d3.seq g.mg (Done.el g.mg hg k3 d3.gi d3.rv) (fun x y => ⟨x, y⟩)
        · have d3 := d1.seq g.mg (startRun_done g.mg hg d1.post.good hl1 d1.gi d1.rv) (fun x y => ⟨x, by rw [y]⟩)
          have d4 := d3.seq g.mg (ih (.exec (g.prog t)) (st.up (fun m => startRun g.mg st.m.next (createP par t m))) E
            d3.post.good d3.gi d3.rv) (fun x y => ⟨x, congrArg List.tail y⟩)
          split
          · rename_i hx4
            exact d4.seq g.mg (ih (.destroyE st.m.next) _ E d4.post.good d4.gi d4.rv) (fun x y => ⟨x, y⟩)
          · exact d4.seq g.mg (Done.el g.mg hg (attach_el g.mg hg d4.post.good par st.m.next) d4.gi d4.rv) (fun x y => ⟨x, y⟩)
    | destroyE e =>
      rw [goO]
      split
      · exact Done.same g.mg hg hs hgi hr
      · rename_i r hre
        split
        · exact Done.same g.mg hg hs hgi hr
        · have d0 : Done g.mg E st.m (st.up (clearKids e)).m st.m.frames (st.m.stk.map Fr.e) :=
            Done.el g.mg hg (clearKids_el g.mg hg hs e) hgi hr
          have d1 := d0.seq g.mg (ih (.destroyKids r.kids) _ E d0.post.good d0.gi d0.rv) (fun x y => ⟨x, y⟩)
          have d2 := d1.seq g.mg (tearO_done (g := g) hg d1.post.good d1.gi d1.rv e) (fun x y => ⟨x, y⟩)
          exact d2.seq g.mg (Done.el g.mg hg (markDead_el g.mg hg d2.post.good e) d2.gi d2.rv) (fun x y => ⟨x, y⟩)
    | destroyKids cs =>
      cases cs with
      | nil => rw [goO]; exact Done.same g.mg hg hs hgi hr
      | cons c cs =>
        rw [goO]
        have d1 : Done g.mg E st.m (st.up (abortE g.mg .destroy c)).m st.m.frames (st.m.stk.map Fr.e) :=
          Done.el g.mg hg (abortE_el g.mg hg hs .destroy c) hgi hr
        split
        · split
          · have d2 : Done g.mg E st.m ((st.up (abortE g.mg .destroy c)).up (detach c)).m st.m.frames (st.m.stk.map Fr.e) :=
              d1.seq g.mg (Done.el g.mg hg (detach_el g.mg hg d1.post.good c) d1.gi d1.rv) (fun x y => ⟨x, y⟩)
            exact d2.seq g.mg (ih (.destroyKids cs) _ E d2.post.good d2.gi d2.rv) (fun x y => ⟨x, y⟩)
          · have d2 := d1.seq g.mg (ih (.destroyE c) _ E d1.post.good d1.gi d1.rv) (fun x y => ⟨x, y⟩)
            exact d2.seq g.mg (ih (.destroyKids cs) _ E d2.post.good d2.gi d2.rv) (fun x y => ⟨x, y⟩)
        · exact d1.seq g.mg (ih (.destroyKids cs) _ E d1.post.good d1.gi d1.rv) (fun x y => ⟨x, y⟩)
    | destroyAll cs =>
      cases cs with
      | nil => rw [goO]; exact Done.same g.mg hg hs hgi hr
      | cons c cs =>
        rw [goO]
        have d1 := ih (.destroyE c) st E hs hgi hr
        exact d1.seq g.mg (ih (.destroyAll cs) _ E d1.post.good d1.gi d1.rv) (fun x y => ⟨x, y⟩)
    | evals ks =>
      cases ks with
      | nil => rw [goO]; exact Done.same g.mg hg hs hgi hr
      | cons k ks =>
        rw [goO]
        split
        · have d1 := ih (.destroyAll (st.owned k)) { st with owned := fset st.owned k [] } E hs hgi hr
          have d2 := d1.seq g.mg (ih (.spawnD k (g.body k (st.m.d.runs k - 1))) _ E d1.post.good d1.gi d1.rv) (fun x y => ⟨x, y⟩)
          exact d2.seq g.mg (ih (.evals ks) _ E d2.post.good d2.gi d2.rv) (fun x y => ⟨x, y⟩)
        · exact ih (.evals ks) st E hs hgi hr
    | spawnD k ts =>
      cases ts with
      | nil => rw [goO]; exact Done.same g.mg hg hs hgi hr
      | cons t ts =>
        rw [goO]
        split
        · exact Done.same g.mg hg hs hgi hr
        split
        · exact Done.same g.mg hg hs hgi hr
        split
        · exact raise_done g.mg hg hs hr _ _
        have d1 := ih (.spawn (g.owner k) t) st E hs hgi hr
        dsimp only
        split
        · exact d1
        split
        · exact d1.seq g.mg (ih (.spawnD k ts) _ E d1.post.good d1.gi d1.rv) (fun x y => ⟨x, y⟩)
        · exact d1.seq g.mg (ih (.spawnD k ts) { goO g n (.spawn (g.owner k) t) st with
            owned := fset (goO g n (.spawn (g.owner k) t) st).owned k ((goO g n (.spawn (g.owner k) t) st).owned k ++ [st.m.next]) }
            E d1.post.good d1.gi d1.rv) (fun x y => ⟨x, y⟩)
    | flush =>
      rw [goO]
      split
      · exact Done.same g.mg hg hs hgi hr
      split
      · exact Done.same g.mg hg hs hgi hr
      split
      · exact ⟨⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, id, ⟨[], by simp [OS.up], by simp, by simp⟩, EffMono.refl st.m,
          Nat.le_refl _, id, Nat.le_refl _, fun _ h => h⟩, hgi, hr.same rfl rfl rfl, fun _ => ⟨rfl, rfl⟩, vs_self g.mg hg hs⟩
      split
      · exact raise_done g.mg hg hs hr _ _
      · rename_i hlim
        obtain ⟨p1, g1⟩ := flushStep_ok g.mg hs (by show st.m.count ≤ g.limit; omega) hgi
        have r1 : RV g.mg ({ st.m with count := st.m.count + 1, frames := (st.m.sched ++ pullE g.mg st.m) :: st.m.frames, sched := [] } : MS V X R) :=
          hr.same rfl rfl rfl
        have d1 : Done g.mg E st.m ({ st.m with count := st.m.count + 1, frames := (st.m.sched ++ pullE g.mg st.m) :: st.m.frames, sched := [] } : MS V X R)
            ((st.m.sched ++ pullE g.mg st.m) :: st.m.frames) (st.m.stk.map Fr.e) := ⟨p1, g1, r1, fun _ => ⟨rfl, rfl⟩, vs_self g.mg hg hs⟩
        have d2 := d1.seq g.mg (ih .round (st.up (fun m => { m with count := m.count + 1, frames := (m.sched ++ pullE g.mg m) :: m.frames, sched := [] }))
          E p1.good g1 r1) (fun _ _ => ⟨rfl, rfl⟩)
        exact d2.seq g.mg (ih .flush _ E d2.post.good d2.gi d2.rv) (fun x y => ⟨x, y⟩)
    | round =>
      rw [goO]
      split
      · rename_i hx; exact ⟨Post.refl g.mg hs, hgi, hr, fun h => (by rw [hx] at h; cases h), vs_self g.mg hg hs⟩
      split
      · rename_i hf
        exact ⟨Post.refl g.mg hs, hgi, hr, fun _ => ⟨by simp only [frO]; rw [hf]; rfl, rfl⟩, vs_self g.mg hg hs⟩
      · rename_i fs hf
        obtain ⟨p1, g1⟩ := roundPopNil_ok g.mg hs hgi hf
        exact ⟨p1, g1, hr.same rfl rfl rfl, fun _ => ⟨by simp only [frO]; rw [hf]; rfl, rfl⟩, vs_self g.mg hg hs⟩
      · rename_i e es fs hf
        obtain ⟨p1, g1⟩ := roundPop_ok g.mg hs hgi hf
        have r1 : RV g.mg ({ st.m with frames := es :: fs } : MS V X R) := hr.same rfl rfl rfl
        have hft : frO (X := X) (.round : OT V X) st.m = fs := by simp only [frO]; rw [hf]; rfl
        rw [hft]
        have d1 : Done g.mg (e :: E) st.m ({ st.m with frames := es :: fs } : MS V X R) (es :: fs) (st.m.stk.map Fr.e) :=
          ⟨p1, g1, r1, fun _ => ⟨rfl, rfl⟩, vs_self g.mg hg hs⟩
        have last : ∀ (b : OS V X R), Done g.mg E st.m b.m (es :: fs) (st.m.stk.map Fr.e) →
            Done g.mg E st.m (goO g n .round b).m fs (st.m.stk.map Fr.e) := fun b h =>
          h.seq g.mg (ih .round b E h.post.good h.gi h.rv) (fun x y => ⟨by simp only [frO]; rw [x]; rfl, y⟩)
        dsimp only
        split
        · rename_i hl
          have kd := isDirtyE_el g.mg hg p1.good e
          have hd2 := (isDirtyE_ok g.mg hg p1.good e).2
          have d2 := d1.seq g.mg (Done.el g.mg hg kd g1 r1) (fun x y => ⟨x, y⟩)
          split
          · have d3 := d2.seq g.mg (ih (.evals (evald st.m.d (isDirtyE g.mg e { st.m with frames := es :: fs }).2.d (depB { st.m with frames := es :: fs } e)))
              { st.up (fun m => { m with frames := es :: fs }) with m := (isDirtyE g.mg e { st.m with frames := es :: fs }).2 }
              (e :: E) d2.post.good d2.gi d2.rv) (fun x y => ⟨x, y⟩)
            exact last _ (d3.seq g.mg (ih (.runE e) _ E d3.post.good d3.gi d3.rv) (fun x y => ⟨x, y⟩))
          · rename_i hb
            simp only [Bool.not_eq_true] at hb
            have g2 : GI E (isDirtyE g.mg e { st.m with frames := es :: fs }).2 :=
              gi_uncons d2.gi (fun _ hl' hr' hd' => .inl (hd2 hb hl' hr' hd'))
            exact last _ (d2.seq g.mg (ih (.evals (evald st.m.d (isDirtyE g.mg e { st.m with frames := es :: fs }).2.d (depB { st.m with frames := es :: fs } e)))
              { st.up (fun m => { m with frames := es :: fs }) with m := (isDirtyE g.mg e { st.m with frames := es :: fs }).2 }
              E d2.post.good g2 d2.rv) (fun x y => ⟨x, y⟩))
        · rename_i hl
          simp only [Bool.not_eq_true] at hl
          exact last (st.up (fun m => { m with frames := es :: fs })) ⟨p1, gi_uncons g1 (fun _ hl' => by
            have h' : (st.up (fun m => { m with frames := es :: fs })).m.live e = true := hl'
            rw [hl] at h'; cases h'), r1, fun _ => ⟨rfl, rfl⟩, vs_self g.mg hg hs⟩

/-! ### Between operations -/

theorem settle_done {a S : MS V X R} (h : TopInv g.mg a) (hd : Done g.mg [] a S a.frames (a.stk.map Fr.e)) :
    TopInv g.mg (settle S) ∧ RV g.mg (settle S) ∧ VerStep a.d (settle S).d := by
  refine ⟨settle_inv g.mg h hd.post hd.gi hd.shape, ?_, ?_⟩
  · unfold settle; split
    · exact ⟨drop_rk g.mg S hd.rv.root, hd.rv.forced, hd.rv.vi.1, fun f hf => by cases hf⟩
    · exact hd.rv.same rfl rfl rfl
  · unfold settle; split <;> exact hd.ver

/-- An operation from outside keeps the invariants, and versions stand for values. -/
theorem runOp_top (hg : g.x.Acyclic) {st : OS V X R} (h : TopInv g.mg st.m) (r : RV g.mg st.m) (fuel : Nat) (op : TopOp V) :
    TopInv g.mg (runOp g fuel op st).m ∧ RV g.mg (runOp g fuel op st).m ∧ VerStep st.m.d (runOp g fuel op st).m.d := by
  have el : ∀ {b : MS V X R}, El g.mg st.m b → TopInv g.mg b ∧ RV g.mg b ∧ VerStep st.m.d b.d := fun k =>
    ⟨h.keep g.mg k.keep, k.rv r, k.ver⟩
  have gi := h.2.2.2.2.1
  cases op with
  | set i v => exact el (wr_el g.mg hg h.1 false i v)
  | assign d v =>
    have d1 := Done.el g.mg hg (asgE_el g.mg hg h.1 d v) gi r
    exact settle_done h (d1.seq g.mg (goO_ok hg fuel (.evals (evald st.m.d (asgE g.mg d v st.m).d (d + 1)))
      { st with m := asgE g.mg d v st.m } [] d1.post.good d1.gi d1.rv) (fun x y => ⟨x, y⟩))
  | get s =>
    have d1 := Done.el g.mg hg (readU_el g.mg hg h.1 s) gi r
    exact settle_done h (d1.seq g.mg (goO_ok hg fuel (.evals (evald st.m.d (readE g.mg false s st.m).1.d (sigB s)))
      { st with m := (readE g.mg false s st.m).1 } [] d1.post.good d1.gi d1.rv) (fun x y => ⟨x, y⟩))
  | flush n => exact settle_done h (goO_ok hg n .flush st [] h.1 gi r)
  | mount t n => exact settle_done h (goO_ok hg n (.spawn (topEff st.m) t) st [] h.1 gi r)
  | destroy e n => exact settle_done h (goO_ok hg n (.destroyE e) st [] h.1 gi r)
  | disconnect k =>
    show TopInv g.mg (if affected st.m (.der k) = [] then drainD g.mg { st.m with d := disconnectD g.x k st.m.d } else st.m) ∧
      RV g.mg (if affected st.m (.der k) = [] then drainD g.mg { st.m with d := disconnectD g.x k st.m.d } else st.m) ∧
      VerStep st.m.d (if affected st.m (.der k) = [] then drainD g.mg { st.m with d := disconnectD g.x k st.m.d } else st.m).d
    split
    · rename_i ha
      have k1 := disconnect_keep g.mg h.1 k ha
      have v0 := vs_self g.mg hg h.1
      have hv : VerStep st.m.d (disconnectD g.x k st.m.d) := by
        rcases disconnectD_cases g.x k st.m.d with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
        · exact ⟨v0.srcLe, v0.wv, fun s _ => by cases s <;> rfl, fun s hs => absurd (by cases s <;> rfl) hs⟩
        · exact ⟨v0.srcLe, v0.wv, fun s _ => by cases s <;> rfl, fun s hs => absurd (by cases s <;> rfl) hs⟩
      have v1 : VS st.m ({ st.m with d := disconnectD g.x k st.m.d } : MS V X R) :=
        ⟨hv, fun e q hq => .inr ⟨q, hq, rfl⟩, fun f hf => .inr ⟨f, hf, rfl⟩⟩
      have v2 := Pkg07Reactivity01.drainD_vs g.mg hg k1.good
      have r1 : RV g.mg ({ st.m with d := disconnectD g.x k st.m.d } : MS V X R) := r.step (rk_eq rfl rfl) (Fo.eq rfl) (v1.vi r.vi)
      exact el ⟨k1.trans g.mg (drainD_keep g.mg k1.good), fun _ => r1.step (drainD_rk g.mg _) (Fo.eq (drainD_q g.mg _).effs) (v2.vi r1.vi),
        v1.d.trans v2.d⟩
    · exact ⟨h, r, vs_self g.mg hg h.1⟩

/-- The invariants hold in every reachable state. -/
theorem oreach_top (hg : g.x.Acyclic) {st : OS V X R} (h : OReach g st) : TopInv g.mg st.m ∧ RV g.mg st.m := by
  induction h with
  | init vals =>
    refine ⟨mreach_inv g.mg hg (.init vals), ⟨⟨fun f hf => (by cases hf), fun e r hr => (by cases hr)⟩, fun e r hr => (by cases hr),
      ⟨fun e r hr => (by cases hr), fun f hf => (by cases hf)⟩⟩⟩
  | step fuel op _ ih => exact ⟨(runOp_top hg ih.1 ih.2 fuel op).1, (runOp_top hg ih.1 ih.2 fuel op).2.1⟩

/-- Versions only grow: over any operations, a signal keeps its version and value, or gets a version that no signal
  had before. -/
theorem ops_ver (hg : g.x.Acyclic) (ops : List (Nat × TopOp V)) : ∀ {st : OS V X R}, OReach g st →
    OReach g (ops.foldl (fun s op => runOp g op.1 op.2 s) st) ∧
      VerStep st.m.d (ops.foldl (fun s op => runOp g op.1 op.2 s) st).m.d := by
  induction ops with
  | nil => intro st h; exact ⟨h, vs_self g.mg hg (oreach_top hg h).1.1⟩
  | cons op ops ih =>
    intro st h
    have h1 := oreach_top hg h
    have k := ih (OReach.step op.1 op.2 h)
    exact ⟨k.1, (runOp_top hg h1.1 h1.2 op.1 op.2).2.2.trans k.2⟩

/-! ### No update is lost -/

/-- A flush that ends without an exception leaves nothing scheduled (sec-flushbatch). -/
theorem goO_flush_empty (n : Nat) : ∀ (st : OS V X R), g.server = false → (goO g n .flush st).m.exc = false →
    (goO g n .flush st).m.sched = [] := by
  induction n with
  | zero => intro st _ h; cases h
  | succ n ih =>
    intro st hsv hx
    rw [goO] at hx ⊢
    simp only [hsv, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    by_cases h1 : st.m.exc = true
    · simp [h1] at hx
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      by_cases h2 : st.m.sched = []
      · simp only [h2, ↓reduceIte] at hx ⊢; exact h2
      · simp only [h2, ↓reduceIte] at hx ⊢
        by_cases h3 : g.limit < st.m.count
        · simp [h3, OS.up, raise] at hx
        · simp only [h3, ↓reduceIte] at hx ⊢; exact ih _ hsv hx

/-- **After a flush that returns normally, every live effect is up to date** (req reactivity.inv.no-lost-updates for the
  machine `goO`): it has run, and every signal that its last run read has the version that the run saw. An effect
  that a batch dropped by an exception left (`held`) is not covered. -/
theorem flush_settles_o (hg : g.x.Acyclic) {st : OS V X R} (h : OReach g st) (fuel n : Nat) (hx : (goO g n .flush st).m.exc = false)
    {x : Nat} (hh : x ∉ st.m.held) {r : ER V X} (hr : (runOp g fuel (.flush n) st).m.effs x = some r) (hd : r.dead = false) :
    r.ran = true ∧ CleanDeps (runOp g fuel (.flush n) st).m.d r.deps := by
  obtain ⟨h1, h2⟩ := oreach_top hg h
  obtain ⟨k1, _, _⟩ := runOp_top hg h1 h2 fuel (.flush n)
  have hS : (runOp g fuel (.flush n) st).m = settle (goO g n .flush st).m := rfl
  have hl : (runOp g fuel (.flush n) st).m.live x = true := by unfold MS.live; rw [hr]; simp [hd]
  have hrun : (runOp g fuel (.flush n) st).m.running x = false := by unfold MS.running; rw [k1.2.1]; rfl
  have hsv : g.server = false := by
    cases hsv : g.server
    · rfl
    · have := k1.1.2.2.2 hsv x; rw [hr] at this; cases this
  have hdirty : (runOp g fuel (.flush n) st).m.dirtyB x = false := by
    cases hdb : (runOp g fuel (.flush n) st).m.dirtyB x
    · rfl
    · exfalso
      rcases k1.2.2.2.2.1 k1.2.2.2.1 x (by simp) hl hrun hdb with h' | ⟨f, hf, _⟩ | h'
      · rw [hS] at h'; unfold settle at h'
        simp only [hx, Bool.false_eq_true, ↓reduceIte] at h'
        rw [goO_flush_empty n st hsv hx] at h'; cases h'
      · rw [k1.2.2.1] at hf; cases hf
      · rw [hS] at h'; unfold settle at h'
        simp only [hx, Bool.false_eq_true, ↓reduceIte] at h'
        exact hh ((goO_ok hg n .flush st [] h1.1 h1.2.2.2.2.1 h2).post.held x h')
  have := (dirtyB_false_iff hr).1 hdirty
  exact ⟨this.2.1, this.2.2⟩

/-- An operation that keeps the dependencies of `e` and starts no run of it. -/
def Dk (e : Nat) (a b : MS V X R) : Prop :=
  (∃ m, b.ev = a.ev ++ m) ∧ (runsOf a e = 0 → runsOf b e = 0) ∧
    ∀ r, a.effs e = some r → ∃ r', b.effs e = some r' ∧ r'.deps = r.deps

theorem Ke.dk {e : Nat} {a b : MS V X R} (h : Ke e a b) : Dk e a b := by
  obtain ⟨h1, h2, m, h3, _⟩ := h
  refine ⟨⟨m, h3⟩, h2, fun r hr => ?_⟩
  obtain ⟨r', k1, _, _, _, _, k2⟩ := h1 r hr
  exact ⟨r', k1, k2⟩

theorem Dk.trans {e : Nat} {a b c : MS V X R} (h : Dk e a b) (k : Dk e b c) : Dk e a c := by
  obtain ⟨⟨m, h1⟩, h2, h3⟩ := h
  obtain ⟨⟨m', k1⟩, k2, k3⟩ := k
  refine ⟨⟨m ++ m', by rw [k1, h1, List.append_assoc]⟩, k2 ∘ h2, fun r hr => ?_⟩
  obtain ⟨r1, a1, a2⟩ := h3 r hr
  obtain ⟨r2, b1, b2⟩ := k3 r1 a1
  exact ⟨r2, b1, b2.trans a2⟩

theorem teardownE_dk (g : MG V X R) (x e : Nat) (a : MS V X R) : Dk e a (teardownE g x a) := by
  rcases teardownE_form g x a with ⟨h, _⟩ | ⟨r, hr, _, h⟩
  · rw [h]; exact (Ke.refl _ _).dk
  · refine Dk.trans (b := { a with effs := oset a.effs x { r with td := none }, ev := a.ev ++ [MEv.teardown x] }) ?_ (h.ke e).dk
    refine ⟨⟨_, rfl⟩, id, fun q hq => ?_⟩
    by_cases hx : e = x
    · subst hx; rw [hr] at hq; cases hq; exact ⟨{ r with td := none }, by simp [oset], rfl⟩
    · exact ⟨q, by simp [oset, hx, hq], rfl⟩

theorem kill_dk (x e : Nat) (a : MS V X R) : Dk e a (kill x a) := by
  unfold kill; split
  · rename_i r hr
    refine ⟨⟨_, rfl⟩, id, fun q hq => ?_⟩
    by_cases hx : e = x
    · subst hx; rw [hr] at hq; cases hq; exact ⟨{ r with dead := true }, by simp [oset], rfl⟩
    · exact ⟨q, by simp [oset, hx, hq], rfl⟩
  · exact (Ke.refl _ _).dk

/-- Since the events `ev0`, a run of `e` started, or `e` has the dependencies `D` that it had. -/
def Same (e : Nat) (D : List (Dep (Except X V))) (ev0 : List (MEv R)) (st : MS V X R) : Prop :=
  ∃ l, st.ev = ev0 ++ l ∧ ((∃ k, MEv.start e k ∈ l) ∨ (runsOf st e = 0 ∧ ∃ r, st.effs e = some r ∧ r.deps = D))

/-- An operation that keeps the dependencies of `e` if no run of `e` is in progress. -/
theorem Same.dk {e : Nat} {D : List (Dep (Except X V))} {ev0 : List (MEv R)} {a b : MS V X R} (h : Same e D ev0 a)
    (hev : ∃ m, b.ev = a.ev ++ m) (k : runsOf a e = 0 → (∃ r, a.effs e = some r) → Dk e a b) : Same e D ev0 b := by
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨m, hm⟩ := hev
  refine ⟨l ++ m, by rw [hm, h1, List.append_assoc], ?_⟩
  rcases h2 with ⟨j, hj⟩ | ⟨h2, r, h3, h4⟩
  · exact .inl ⟨j, List.mem_append_left _ hj⟩
  · obtain ⟨_, k1, k2⟩ := k h2 ⟨r, h3⟩
    obtain ⟨r', b1, b2⟩ := k2 r h3
    exact .inr ⟨k1 h2, r', b1, b2.trans h4⟩

theorem Same.dk' {e : Nat} {D : List (Dep (Except X V))} {ev0 : List (MEv R)} {a b : MS V X R} (h : Same e D ev0 a) (k : Dk e a b) :
    Same e D ev0 b := h.dk k.1 (fun _ _ => k)

theorem startRun_ev' (g : MG V X R) (x : Nat) (a : MS V X R) :
    (∃ m, (startRun g x a).ev = a.ev ++ m ∧ ((∃ r, a.effs x = some r) → ∃ k, MEv.start x k ∈ m)) := by
  obtain ⟨_, _, m, hm, _⟩ := abortE_ke g .rerun x x a
  unfold startRun; dsimp only; split
  · rename_i r hr; exact ⟨m ++ [MEv.start x r.runs], by simp [hm], fun _ => ⟨r.runs, by simp⟩⟩
  · rename_i hn
    refine ⟨m, hm, fun ⟨r, hr⟩ => ?_⟩
    obtain ⟨r', h', _⟩ := (abortE_ke g .rerun x x a).1 r hr
    rw [hn] at h'; cases h'

theorem Same.startRun {e x : Nat} {D : List (Dep (Except X V))} {ev0 : List (MEv R)} {a : MS V X R} (g : MG V X R) (h : Same e D ev0 a) :
    Same e D ev0 (startRun g x a) := by
  obtain ⟨m, h1, h2⟩ := startRun_ev' g x a
  by_cases hx : x = e
  · subst hx
    obtain ⟨l, k1, k2⟩ := h
    refine ⟨l ++ m, by rw [h1, k1, List.append_assoc], .inl ?_⟩
    rcases k2 with ⟨j, hj⟩ | ⟨_, r, k3, _⟩
    · exact ⟨j, List.mem_append_left _ hj⟩
    · obtain ⟨k, hk⟩ := h2 ⟨r, k3⟩; exact ⟨k, List.mem_append_right _ hk⟩
  · exact h.dk' (startRun_ke g hx a).dk

theorem same_stable (hg : g.Std) (e : Nat) (D : List (Dep (Except X V))) (ev0 : List (MEv R)) :
    Stable g (fun st => NB st ∧ Same e D ev0 st.m) (fun _ => True) (fun _ => True) := by
  constructor
  case q => intro st m' hq h; exact ⟨h.1, h.2.dk' (hq.ke e).dk⟩
  case exc => intro st h; exact ⟨h.1, h.2.dk' ⟨⟨[], by simp [OS.up, raise]⟩, id, fun r hr => ⟨r, hr, rfl⟩⟩⟩
  case clear => intro st x h; exact ⟨h.1, h.2.dk' (clearKids_ke x e _).dk⟩
  case attach => intro st p c h; exact ⟨h.1, h.2.dk' (attach_ke p c e _).dk⟩
  case detach => intro st c h; exact ⟨h.1, h.2.dk' (detach_ke c e _).dk⟩
  case abort => intro st c h; exact ⟨h.1, h.2.dk' (abortE_ke g.mg _ c e _).dk⟩
  case tear => intro st x _ h; rw [tearO_nb h.1]; exact ⟨h.1, h.2.dk' (teardownE_dk g.mg x e _)⟩
  case start => intro st x _ h _ _; rw [tearO_nb h.1]; exact ⟨h.1, (h.2.dk' (teardownE_dk g.mg x e _)).startRun g.mg⟩
  case kill =>
    intro st x _ h _
    rw [tearO_nb h.1]
    exact ⟨h.1, h.2.dk' ((teardownE_dk g.mg x e _).trans ((unlink_ke x e _).dk.trans (kill_dk x e _)))⟩
  case sig => intro st h; exact ⟨h.1, h.2.dk' (markReq_ke e _).dk⟩
  case commit => intro st v h; rw [commitO_nb hg]; exact ⟨h.1, h.2.dk (commitR_ev g.mg _ _) (fun h0 _ => (commitR_ke g.mg _ _ h0).dk)⟩
  case abrupt => intro st h; exact ⟨h.1, h.2.dk (abruptR_ev _) (fun h0 _ => (abruptR_ke _ h0).dk)⟩
  case user => intro st p t hw _ h; exact ⟨h.1, h.2.dk ⟨_, rfl⟩ (fun _ ⟨r, hr⟩ => (createP_ke p t _ (hw.lt hr)).dk)⟩
  case sync =>
    intro st p t hw _ h
    have h1 : Same e D ev0 (createP p t st.m) := h.2.dk ⟨_, rfl⟩ (fun _ ⟨r, hr⟩ => (createP_ke p t _ (hw.lt hr)).dk)
    exact ⟨h.1, h1.startRun g.mg⟩
  case ownNil => intro st k h; exact h
  case ownAdd => intro st k c r _ _ h; exact h
  all_goals intros; trivial

/-- **The effects of a surviving root effect keep running** (req reactivity.effect.root-independent): let `x` be an
  effect that is not destroyed, for example below a root effect whose creator re-ran or was destroyed, and `rx`
  its record. Whatever operations `ops` and flush that returns normally follow, a run of `x` starts, or `x` is
  destroyed, or no signal that its last run read has changed: each has the version and the value that the run saw,
  after `ops` and after the flush. So a change of a source or a derived that `x` reads runs it, in the next flush at
  the latest. (`held`: a batch that an exception dropped left `x` pending.) -/
theorem keeps_running (hs : g.Std) (hg : g.x.Acyclic) {st : OS V X R} (h : OReach g st) {x : Nat} {rx : ER V X}
    (hr : st.m.effs x = some rx) (ops : List (Nat × TopOp V)) (fuel n : Nat)
    (hh : x ∉ (ops.foldl (fun s op => runOp g op.1 op.2 s) st).m.held)
    (hx : (goO g n .flush (ops.foldl (fun s op => runOp g op.1 op.2 s) st)).m.exc = false) :
    let s := ops.foldl (fun s op => runOp g op.1 op.2 s) st
    let f := runOp g fuel (.flush n) s
    ∃ l, f.m.ev = st.m.ev ++ l ∧ ((∃ k, MEv.start x k ∈ l) ∨ (∃ r, f.m.effs x = some r ∧ r.dead = true) ∨
      ∀ d ∈ rx.deps, s.m.d.curVer d.sig = d.ver ∧ f.m.d.curVer d.sig = d.ver ∧ f.m.d.cur d.sig = d.val) := by
  intro s f
  have hst : ∀ b : OS V X R, NB b ∧ Same x rx.deps st.m.ev b.m → NB (b.up settle) ∧ Same x rx.deps st.m.ev (b.up settle).m := by
    rintro b ⟨h1, h2⟩
    obtain ⟨s1, s2, _, _, s5⟩ := settle_ev b.m
    refine ⟨h1, h2.dk' ⟨⟨[], by show (settle b.m).ev = _; rw [s1]; simp⟩, fun h0 => ?_, fun r hr => ⟨r, by show (settle b.m).effs x = _; rw [s2]; exact hr, rfl⟩⟩⟩
    show runsOf (settle b.m) x = 0
    rcases s5 with s5 | s5 <;> unfold runsOf at *
    · rw [s5]; rfl
    · rw [s5]; exact h0
  have key : ∀ (ops : List (Nat × TopOp V)) (b : OS V X R), OReach g b → (NB b ∧ Same x rx.deps st.m.ev b.m) →
      NB (ops.foldl (fun s op => runOp g op.1 op.2 s) b) ∧ Same x rx.deps st.m.ev (ops.foldl (fun s op => runOp g op.1 op.2 s) b).m := by
    intro ops
    induction ops with
    | nil => exact fun _ _ h => h
    | cons op ops ih =>
      intro b hb hq
      exact ih _ (.step op.1 op.2 hb) (runOp_inv (same_stable hs x rx.deps st.m.ev) hst op.1 op.2 b (oreach_wf hb) hq (fun _ _ _ => trivial)).2.2
  have h0 : runsOf st.m x = 0 := by unfold runsOf; rw [(oreach_top hg h).1.2.1]; rfl
  obtain ⟨rs, _⟩ := ops_ver hg ops h
  have hsame := key (ops ++ [(fuel, .flush n)]) st h ⟨(h.ok hs).nb, [], by simp, .inr ⟨h0, rx, hr, rfl⟩⟩
  rw [List.foldl_append] at hsame
  obtain ⟨_, l, h1, h2⟩ := hsame
  refine ⟨l, h1, ?_⟩
  rcases h2 with h2 | ⟨_, r, h3, h4⟩
  · exact .inl h2
  · cases hd : r.dead with
    | true => exact .inr (.inl ⟨r, h3, hd⟩)
    | false =>
      refine .inr (.inr fun d hdm => ?_)
      have hc := (flush_settles_o hg rs fuel n hx hh h3 hd).2
      rw [h4] at hc
      obtain ⟨c1, _⟩ := hc d hdm
      have rv := (oreach_top hg (OReach.step fuel (.flush n) rs)).2.vi.1 x r h3
      rw [h4] at rv
      have rv0 := (oreach_top hg h).2.vi.1 x rx hr d hdm
      obtain ⟨_, v1⟩ := ops_ver hg ops h
      obtain ⟨_, _, v2⟩ := runOp_top hg (oreach_top hg rs).1 (oreach_top hg rs).2 fuel (.flush n)
      refine ⟨?_, c1, (rv d hdm).2 c1⟩
      by_cases hv : f.m.d.curVer d.sig = s.m.d.curVer d.sig
      · exact hv.symm.trans c1
      · have := v2.verFresh d.sig hv
        have h5 := v1.wv
        have h6 := rv0.1
        rw [show f.m.d.curVer d.sig = d.ver from c1] at this
        omega

/-- `keeps_running` for one write: a write that changes a source that the last run of `x` read runs `x` in the next
  flush that returns normally, unless `x` is destroyed first (req reactivity.effect.root-independent). -/
theorem write_runs (hs : g.Std) (hg : g.x.Acyclic) {st : OS V X R} (h : OReach g st) {x i : Nat} {rx : ER V X}
    (hr : st.m.effs x = some rx) {d : Dep (Except X V)} (hm : d ∈ rx.deps) (hi : d.sig = .src i) {v : V}
    (hne : g.x.srcEquals i v (st.m.d.sval i) = false) (fuel n : Nat)
    (hh : x ∉ (runOp g fuel (.set i v) st).m.held) (hx : (goO g n .flush (runOp g fuel (.set i v) st)).m.exc = false) :
    ∃ l, (runOp g fuel (.flush n) (runOp g fuel (.set i v) st)).m.ev = st.m.ev ++ l ∧ ((∃ k, MEv.start x k ∈ l) ∨
      ∃ r, (runOp g fuel (.flush n) (runOp g fuel (.set i v) st)).m.effs x = some r ∧ r.dead = true) := by
  obtain ⟨l, h1, h2⟩ := keeps_running hs hg h hr [(fuel, .set i v)] fuel n hh hx
  refine ⟨l, h1, ?_⟩
  rcases h2 with h2 | h2 | h2
  · exact .inl h2
  · exact .inr h2
  · exfalso
    have hv := (h2 d hm).1
    have hle := ((oreach_top hg h).2.vi.1 x rx hr d hm).1
    have : (runOp g fuel (.set i v) st).m.d.sver i = st.m.d.wv + 1 := by
      show (wr g.mg false st.m i v).d.sver i = _
      rcases wr_cases g.mg false st.m i v with e | ⟨_, e⟩ | ⟨l', stk', b', e, _⟩
      · exfalso
        have e1 := congrArg (fun S : MS V X R => S.d.wv) e
        unfold wr at e1
        rw [show g.mg.x.srcEquals i v (st.m.d.sval i) = false from hne] at e1
        simp only [Bool.false_eq_true, ↓reduceIte] at e1
        split at e1
        · unfold setS at e1; rw [show g.mg.x.srcEquals i v (st.m.d.sval i) = false from hne] at e1; simp at e1
        · obtain ⟨b, hb, _⟩ := ensureBatch_eq st.m
          rw [hb] at e1
          obtain ⟨l, hl, _⟩ := markAll_eq ({ st.m with bopen := true, bid := b, d := setS g.x i v st.m.d, bws := st.m.bws ++ [(b, i, v)] } : MS V X R) (.src i)
          change (markAll ({ st.m with bopen := true, bid := b, d := setS g.x i v st.m.d, bws := st.m.bws ++ [(b, i, v)] } : MS V X R) (.src i)).d.wv = _ at e1
          rw [hl] at e1; unfold setS at e1; rw [show g.x.srcEquals i v (st.m.d.sval i) = false from hne] at e1; simp at e1
      · rw [e]; show (setS g.x i v st.m.d).sver i = _; unfold setS; rw [hne]; simp [fset]
      · rw [e]; show (setS g.x i v st.m.d).sver i = _; unfold setS; rw [hne]; simp [fset]
    rw [hi] at hv
    have hv' : (runOp g fuel (.set i v) st).m.d.sver i = d.ver := hv
    omega

/-! ### Root effects -/

/-- **A root effect that has run has no dependency** (sec-reactivity-effect-kinds: ActiveReaction is null while it runs),
  in every reachable state. (`ran` is false only if the fuel of the machine ended during its run.) -/
theorem root_no_deps (hg : g.x.Acyclic) {st : OS V X R} (h : OReach g st) {c : Nat} {r : ER V X} (hr : st.m.effs c = some r)
    (hd : r.dead = false) (hk : g.kind r.t = .root) (hn : r.ran = true) : NoDeps st.m c := by
  obtain ⟨h1, h2⟩ := oreach_top hg h
  exact ⟨by unfold runsOf; rw [h1.2.1]; rfl, r, hr, hd, hn, h2.forced c r hr hk, h2.root.2 c r hr hk⟩

/-- **The teardown of a root effect runs only when the root effect is destroyed** (req reactivity.effect.root-independent):
  whatever operations follow, except the destruction of the root effect `c` itself, no teardown of `c` is called,
  its function does not run again, and it keeps the teardown that its function returned. -/
theorem root_teardown_kept (hs : g.Std) (hg : g.x.Acyclic) {st : OS V X R} (h : OReach g st) {c : Nat} {r : ER V X}
    (hr : st.m.effs c = some r) (hd : r.dead = false) (hk : g.kind r.t = .root) (hn : r.ran = true)
    (ops : List (Nat × TopOp V)) (hno : ∀ f n, (f, TopOp.destroy c n) ∉ ops) :
    ∃ l r', (ops.foldl (fun s op => runOp g op.1 op.2 s) st).m.ev = st.m.ev ++ l ∧ Silent c l ∧
      (ops.foldl (fun s op => runOp g op.1 op.2 s) st).m.effs c = some r' ∧ r'.dead = false ∧ r'.td = r.td := by
  obtain ⟨r0, l, h1, h2, _, h4⟩ := no_dependencies hs h (root_no_deps hg h hr hd hk hn) ops
  rw [hr] at h1; cases h1
  rcases h4 with ⟨h4, r', k1, k2, k3⟩ | ⟨_, r', k1, k2⟩
  · exact ⟨l, r', h2, h4, k1, k2, k3⟩
  · exfalso
    obtain ⟨q, q1, q2, _⟩ := root_not_destroyed h ⟨r, hr, hd, hk⟩ ops hno
    rw [k1] at q1; cases q1; rw [k2] at q2; cases q2

/-! ### The children of an effect that re-runs -/

/-- An occurrence of `b` that is not in the end of a list is in its beginning. -/
theorem Before.left {α : Type} {a b : α} {l m : List α} (h : Before a b (l ++ m)) (hb : b ∉ m) : Before a b l := by
  obtain ⟨l1, l2, l3, h⟩ := h
  rcases List.append_eq_append_iff.mp h with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
  · exact absurd (by rw [h2]; simp) hb
  · cases k with
    | nil => exact absurd (by rw [show m = b :: l3 by simpa using h2.symm]; simp) hb
    | cons c k => simp only [List.cons_append, List.cons.injEq] at h2; exact ⟨l1, l2, k, by rw [h1, h2.1]⟩

/-- **The teardowns of the children of an effect that re-runs** (req reactivity.inv.teardown-once, with `rerun_order`,
  which says that their events are `kidsEv` and come before the teardown of `e` and the start of the run): the
  teardowns called are those of the descendants of `e` that no root effect separates from it and that have one, each
  once; the teardown of a descendant of `y` comes before that of `y`; and if `c1` comes before `c2` in the
  [[Children]] of `y` (`e` itself included), the teardowns of `c1` and its descendants come before those of `c2` and its
  descendants. -/
theorem rerun_teardowns {st : OS V X R} (h : Ok st) {e : Nat} {re : ER V X} (hre : st.m.effs e = some re) (hde : re.dead = false) :
    (∀ x, MEv.teardown x ∈ kidsEv g.mg st.m re.kids ↔ x ≠ e ∧ Under g.mg st.m e x ∧ HasTd st.m x) ∧
    (tds (kidsEv g.mg st.m re.kids)).Nodup ∧
    ∀ y r, Under g.mg st.m e y → st.m.effs y = some r →
      (∀ x, y ≠ e → Under g.mg st.m y x → x ≠ y → HasTd st.m x → HasTd st.m y →
        Before (MEv.teardown x) (MEv.teardown y) (kidsEv g.mg st.m re.kids)) ∧
      (∀ l1 l2 l3 c1 c2, r.kids = l1 ++ c1 :: l2 ++ c2 :: l3 → isRootB g.mg st.m c1 = false → isRootB g.mg st.m c2 = false →
        ∀ x1 x2, Under g.mg st.m c1 x1 → Under g.mg st.m c2 x2 → HasTd st.m x1 → HasTd st.m x2 →
        Before (MEv.teardown x1) (MEv.teardown x2) (kidsEv g.mg st.m re.kids)) := by
  have hE := destroyEv_eq (g := g.mg) h.wf h.ti hre hde
  have hle : ∀ {a b : Nat}, Under g.mg st.m a b → a ≤ b := by
    intro a b hu
    induction hu with
    | self => exact Nat.le_refl _
    | kid h1 _ h3 _ _ ih => exact Nat.le_trans (Nat.le_of_lt (h.wf.kids _ _ _ h1 h3)) ih
  have hlt : ∀ {a : Nat}, Under g.mg st.m e a → a ≠ e → e < a := fun hu hn => by have := hle hu; omega
  have inkids : ∀ x, MEv.teardown x ∈ kidsEv g.mg st.m re.kids → e < x := by
    intro x hm
    obtain ⟨c, hc, _, hu, _⟩ := (mem_kidsEv (g := g) h.wf h.ti _ x).mp hm
    have := hle hu; have := h.wf.kids e re c hre hc; omega
  have tail : ∀ {x : Nat}, x ≠ e → MEv.teardown x ∉ (if re.td.isSome then [(MEv.teardown e : MEv R)] else []) ++ [MEv.destroy e] := by
    intro x hx; split <;> simp [hx]
  rw [List.append_assoc] at hE
  refine ⟨fun x => ⟨fun hm => ?_, fun ⟨hx, hu, ht⟩ => ?_⟩, ?_, fun y r hy hr => ⟨fun x hye hx hne tx ty => ?_, fun l1 l2 l3 c1 c2 hk k1 k2 x1 x2 u1 u2 t1 t2 => ?_⟩⟩
  · have h1 := inkids x hm
    have := (mem_destroy (g := g) h.wf h.ti e x).mp (by rw [hE]; exact List.mem_append_left _ hm)
    exact ⟨by omega, this⟩
  · have := (mem_destroy (g := g) h.wf h.ti e x).mpr ⟨hu, ht⟩
    rw [hE] at this
    rcases List.mem_append.mp this with h1 | h1
    · exact h1
    · exact absurd h1 (tail hx)
  · have := destroyEv_nodup (g := g) h.wf h.ti _ e (Nat.le_refl _)
    rw [hE] at this
    unfold tds at this ⊢; rw [List.filterMap_append] at this
    exact (List.nodup_append.mp this).1
  · have := (teardown_order (g := g) h hy hr).1 x hx hne tx ty
    rw [hE] at this; exact this.left (tail hye)
  · have := (teardown_order (g := g) h hy hr).2 l1 l2 l3 c1 c2 hk k1 k2 x1 x2 u1 u2 t1 t2
    rw [hE] at this
    refine this.left (tail ?_)
    have a1 := hle hy; have a2 := h.wf.kids y r c2 hr (by rw [hk]; simp); have a3 := hle u2; omega

end machine

end SvelteReactivity.Pkg07Reactivity03
