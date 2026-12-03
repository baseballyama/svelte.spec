/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-unify): flushes in which no effect
  writes, with effects created by root effects.

  `flush_once` of `MachineUnifyOnce.lean` assumes that no function of an effect creates an effect.
  In Svelte every effect is created by a root effect or by an effect below one (a component is
  mounted by a root effect, and `$effect` outside an effect is an error, req effect.orphan), so that
  hypothesis leaves out the programs that matter. Here it is weakened (`NoWritesR`): the functions
  of root effects may create effects and call `flushSync()`, the functions of the other effects are
  as in `NoWrites`, and no function, teardown or abort listener writes a source or assigns a
  derived. The conclusion is the same: from every reachable state, a flush takes at most one round
  and starts at most one run of each effect (`flush_once_roots`).

  The proof combines three results. The invariant `RI` of `MachineUnifyOnce.lean` holds in every
  reachable state also when root effects create effects (`mreach_ri_roots`, through the invariant
  `NW` of every task, `go_nws`). A flush never runs the function of a root effect, since no root
  effect is ever scheduled (`MachineUnifyRootRuns.lean`), so the flush of the machine gives the same
  result as the flush of the machine in which the functions of root effects are replaced by
  functions that do nothing (`rootless`, `go_rl`). That machine satisfies `NoWrites`, so
  `flush_once` applies to it (`flush_once_of`).

  Clause references: sec-reactivity-invariant-termination, sec-createeffect, sec-flushbatch,
  sec-processbatch, sec-scheduleeffect, sec-updatereaction, sec-runeffect.
-/
import SvelteReactivity.MachineUnifyRootRuns

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XM

open SvelteReactivity

variable {V X R : Type}

section onceroots
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- A function of a root effect that writes nothing (sec-reactivity-invariant-termination): no Set
  and no AssignDerived, and a teardown, if any, that writes nothing; unlike `NoWrite`, it may
  create effects (CreateEffect, sec-createeffect). -/
def NoWriteS : EP V X → Prop
  | .done td => ∀ ws, td = some ws → ws = []
  | .throw => True
  | .read _ k => ∀ r, NoWriteS (k r)
  | .readU _ k => ∀ r, NoWriteS (k r)
  | .write _ _ _ => False
  | .assign _ _ _ => False
  | .spawn _ next => NoWriteS next
  | .flush next => NoWriteS next
  | .signal next => NoWriteS next
  | .tracking k => ∀ b, NoWriteS (k b)

theorem noWriteS_of : ∀ p : EP V X, NoWrite p → NoWriteS p
  | .done _, h => h
  | .throw, _ => trivial
  | .read _ k, h => fun r => noWriteS_of (k r) (h r)
  | .readU _ k, h => fun r => noWriteS_of (k r) (h r)
  | .write _ _ _, h => h.elim
  | .assign _ _ _, h => h.elim
  | .spawn _ _, h => h.elim
  | .flush next, h => noWriteS_of next h
  | .signal next, h => noWriteS_of next h
  | .tracking k, h => fun b => noWriteS_of (k b) (h b)

/-- No effect writes a source (req reactivity.inv.termination), while root effects may create
  effects: the functions of root effects satisfy `NoWriteS`, the functions of the other effects
  `NoWrite`, and the abort listeners of effects and of deriveds write nothing. -/
structure NoWritesR (g : MG V X R) : Prop where
  prog : ∀ t, g.kind t ≠ .root → NoWrite (g.prog t)
  root : ∀ t, g.kind t = .root → NoWriteS (g.prog t)
  listenE : ∀ t n, g.listenE t n = []
  listenD : ∀ k n, g.x.listenD k n = []

/-- The machine in which the function of every root effect does nothing (sec-createeffect): the
  functions of root effects run only when they are created, never in a flush. -/
def rootless (g : MG V X R) : MG V X R :=
  { g with prog := fun t => if g.kind t = .root then .done none else g.prog t }

theorem NoWritesR.progS {g : MG V X R} (hR : NoWritesR g) (t : Nat) : NoWriteS (g.prog t) := by
  by_cases hk : g.kind t = .root
  · exact hR.root t hk
  · exact noWriteS_of _ (hR.prog t hk)

theorem rootless_nw (hR : NoWritesR g) : NoWrites (rootless g) := by
  refine ⟨fun t => ?_, hR.listenE, hR.listenD⟩
  show NoWrite (if g.kind t = .root then .done none else g.prog t)
  split
  · intro ws h; cases h
  · rename_i hk; exact hR.prog t hk

section rl

theorem rl_prog (t : Nat) : (rootless g).prog t = if g.kind t = .root then .done none else g.prog t := rfl
theorem rl_server : (rootless g).server = g.server := rfl
theorem rl_kind : (rootless g).kind = g.kind := rfl
theorem rl_limit : (rootless g).limit = g.limit := rfl
theorem rl_readE (b : Bool) (s : Sig) (st : MS V X R) : readE (rootless g) b s st = readE g b s st := rfl
theorem rl_tracksTop (st : MS V X R) : tracksTop (rootless g) st = tracksTop g st := rfl
theorem rl_startRun (e : Nat) (st : MS V X R) : startRun (rootless g) e st = startRun g e st := rfl
theorem rl_teardownE (e : Nat) (st : MS V X R) : teardownE (rootless g) e st = teardownE g e st := rfl
theorem rl_abortE (why : Why) (e : Nat) (st : MS V X R) : abortE (rootless g) why e st = abortE g why e st := rfl
theorem rl_pullE (st : MS V X R) : pullE (rootless g) st = pullE g st := rfl
theorem rl_checkDepsE (l : List (Dep (Except X V))) :
    ∀ d : DS V X R, checkDepsE (rootless g) l d = checkDepsE g l d := by
  induction l with
  | nil => intro d; rfl
  | cons dp rest ih =>
    intro d
    cases h : dp.sig with
    | src i => simp only [checkDepsE, h, ih]
    | der j => simp only [checkDepsE, h, ih]; rfl
theorem rl_isDirtyE (e : Nat) (st : MS V X R) : isDirtyE (rootless g) e st = isDirtyE g e st := by
  unfold isDirtyE
  split
  · split
    · rfl
    · rw [rl_checkDepsE]; rfl
  · rfl

end rl

/-! ### The invariant of reachable states when root effects create effects -/

/-- The tasks that a function of a root effect that writes nothing can start (`NoWriteS`). -/
def TaskS : Task V X → Prop
  | .exec p => NoWriteS p
  | _ => True

theorem nw_cong {st st' : MS V X R} (h : NW st) (hd : st'.d = st.d) (hs : st'.stk = st.stk)
    (he : st'.effs = st.effs) : NW st' := by
  refine ⟨by rw [hd]; exact h.1, fun f hf => ?_, fun e r hr => h.2.2 e r (by rw [← he]; exact hr)⟩
  rw [hs] at hf; rw [hd]; exact h.2.1 f hf

theorem nw_create {st : MS V X R} (h : NW st) (t : Nat) : NW (create t st) := by
  refine ⟨h.1, h.2.1, fun e r hr ws hw => ?_⟩
  simp only [create, oset] at hr
  split at hr
  · cases hr; cases hw
  · exact h.2.2 e r hr ws hw

theorem nw_attach {st : MS V X R} (h : NW st) (p : Option Nat) (c : Nat) : NW (attach p c st) := by
  unfold attach
  split
  · split
    · rename_i rp hp; exact (eok_oset (r' := { rp with kids := rp.kids ++ [c] }) h hp (.inl rfl)).nw
    · exact h
  · exact h

theorem nodup_schedule {st : MS V X R} (h : st.sched.Nodup) (e : Nat) : (schedule st e).sched.Nodup := by
  unfold schedule
  split
  · exact h
  · rename_i he
    exact List.nodup_append.mpr ⟨h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
      fun a ha b hb => by simp at hb; subst hb; intro hab; subst hab; exact he ha⟩

theorem attach_sched (p : Option Nat) (c : Nat) (st : MS V X R) : (attach p c st).sched = st.sched := by
  unfold attach; split <;> (try split) <;> rfl

variable (hR : NoWritesR g) (hg : g.x.Acyclic)
include hR hg

/-- **No task writes when no function writes, even when root effects create effects**: every task
  keeps the invariant `NW` and keeps the scheduled effects without duplicates
  (step 2 of sec-scheduleeffect). -/
theorem go_nws (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → NW st → st.sched.Nodup → TaskS t →
    NW (go g n t st) ∧ (go g n t st).sched.Nodup := by
  have hN := rootless_nw g hR
  induction n with
  | zero => intro t st _ h hd _; rw [go]; exact ⟨nw_cong h rfl rfl rfl, hd⟩
  | succ n ih =>
    intro t st hs h hd ht
    cases t with
    | runE e =>
      rw [go]
      split
      · exact ⟨h, hd⟩
      · rename_i r hr
        split
        · exact ⟨h, hd⟩
        · have k0 := clearKids_keep g hs e
          have e0 := clearKids_eok h e
          obtain ⟨n1, d1⟩ := ih (.destroyKids r.kids) _ k0.good e0.nw (by rw [e0.sched]; exact hd) trivial
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          have e2 : EOK _ (teardownE g e _) := teardownE_eok (rootless g) hN n1 e
          have k2 := teardownE_keep g p1.good e
          dsimp only
          split
          · exact ⟨e2.nw, by rw [e2.sched]; exact d1⟩
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            obtain ⟨p3, _, _⟩ := startRun_ok g hg k2.good hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g k2.good (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            obtain ⟨s1, _, s3, _⟩ := startRun_nw (rootless g) hN hg e2.nw e
            exact ih _ _ p3.good s1 (by rw [rl_startRun] at s3; rw [s3, e2.sched]; exact d1) (hR.progS r.t)
    | exec p =>
      cases p with
      | done td =>
        rw [go]
        have e1 : EOK st (commitRun g td st) := commitRun_eok (rootless g) hN hg h td ht
        exact ⟨e1.nw, by rw [e1.sched]; exact hd⟩
      | throw =>
        rw [go]
        have e1 := abruptRun_eok h
        exact ⟨e1.nw, by rw [e1.sched]; exact hd⟩
      | read s k =>
        rw [go]
        have e1 : EOK st (readE g (tracksTop g st) s st).1 := readE_eok (rootless g) hN hg hs h _ s
        exact ih _ _ (readE_keep g hg hs _ s).good e1.nw (by rw [e1.sched]; exact hd) (ht _)
      | readU s k =>
        rw [go]
        have e1 : EOK st (readE g false s st).1 := readE_eok (rootless g) hN hg hs h false s
        exact ih _ _ (readE_keep g hg hs _ s).good e1.nw (by rw [e1.sched]; exact hd) (ht _)
      | write i v next => exact absurd ht id
      | assign d v next => exact absurd ht id
      | spawn t next =>
        rw [go]
        obtain ⟨n1, d1⟩ := ih (.spawn t) st hs h hd trivial
        have p1 := (go_post g hg n (.spawn t) hs).1
        split
        · have e1 := abruptRun_eok n1
          exact ⟨e1.nw, by rw [e1.sched]; exact d1⟩
        · exact ih _ _ p1.good n1 d1 ht
      | flush next =>
        rw [go]
        obtain ⟨n1, d1⟩ := ih .flush st hs h hd trivial
        have p1 := (go_post g hg n .flush hs).1
        split
        · have e1 := abruptRun_eok n1
          exact ⟨e1.nw, by rw [e1.sched]; exact d1⟩
        · exact ih _ _ p1.good n1 d1 ht
      | signal next =>
        rw [go]
        have e1 := setRq_eok h
        exact ih _ _ (setRq_keep g hs).good e1.nw (by rw [e1.sched]; exact hd) ht
      | tracking k => rw [go]; exact ih _ _ hs h hd (ht _)
    | spawn t =>
      rw [go]
      split
      · exact ⟨h, hd⟩
      · rename_i hsv
        simp only [Bool.not_eq_true] at hsv
        dsimp only
        obtain ⟨p1, g1, hl1, _⟩ := create_ok g hs hsv (gi_all g hs (E := List.range st.next)
          (fun e he => List.mem_range.mpr he)) t
        have n1 := nw_create h t
        have d1 : (create t st).sched.Nodup := hd
        split
        · obtain ⟨b, hb, _⟩ := ensureBatch_eq (create t st)
          have n2 : NW (ensureBatch (create t st)) := by rw [hb]; exact nw_cong n1 rfl rfl rfl
          have d2 : (ensureBatch (create t st)).sched.Nodup := by rw [hb]; exact d1
          obtain ⟨l, hl, _⟩ := schedule_eq (ensureBatch (create t st)) st.next
          have n3 : NW (schedule (ensureBatch (create t st)) st.next) := by rw [hl]; exact nw_cong n2 rfl rfl rfl
          exact ⟨nw_attach n3 _ _, by rw [attach_sched]; exact nodup_schedule d2 _⟩
        · obtain ⟨p3, _, _⟩ := startRun_ok g hg p1.good hl1 g1
          obtain ⟨s1, _, s3, _⟩ := startRun_nw (rootless g) hN hg n1 st.next
          have d3 : (startRun g st.next (create t st)).sched.Nodup := by rw [rl_startRun] at s3; rw [s3]; exact d1
          obtain ⟨n4, d4⟩ := ih (.exec (g.prog t)) _ p3.good s1 d3 (hR.progS t)
          have p4 := (go_post g hg n (.exec (g.prog t)) p3.good).1
          split
          · exact ih _ _ p4.good n4 d4 trivial
          · exact ⟨nw_attach n4 _ _, by rw [attach_sched]; exact d4⟩
    | destroyE e =>
      rw [go]
      split
      · exact ⟨h, hd⟩
      · rename_i r hr
        split
        · exact ⟨h, hd⟩
        · have k0 := clearKids_keep g hs e
          have e0 := clearKids_eok h e
          obtain ⟨n1, d1⟩ := ih (.destroyKids r.kids) _ k0.good e0.nw (by rw [e0.sched]; exact hd) trivial
          have e2 : EOK _ (teardownE g e _) := teardownE_eok (rootless g) hN n1 e
          have e3 := markDead_eok e2.nw e
          exact ⟨e3.nw, by rw [e3.sched, e2.sched]; exact d1⟩
    | destroyKids cs =>
      cases cs with
      | nil => rw [go]; exact ⟨h, hd⟩
      | cons c cs =>
        rw [go]
        have k1 := abortE_keep g hs .destroy c
        have e1 : EOK st (abortE g .destroy c st) := abortE_eok (rootless g) hN h .destroy c
        have d1 : (abortE g .destroy c st).sched.Nodup := by rw [e1.sched]; exact hd
        split
        · split
          · have e2 := detach_eok e1.nw c
            exact ih _ _ (detach_keep g k1.good c).good e2.nw (by rw [e2.sched]; exact d1) trivial
          · obtain ⟨n2, d2⟩ := ih (.destroyE c) _ k1.good e1.nw d1 trivial
            have p2 := (go_post g hg n (.destroyE c) k1.good).1
            exact ih _ _ p2.good n2 d2 trivial
        · exact ih _ _ k1.good e1.nw d1 trivial
    | flush =>
      rw [go]
      split
      · exact ⟨h, hd⟩
      · split
        · exact ⟨h, hd⟩
        · split
          · exact ⟨nw_cong h rfl rfl rfl, hd⟩
          · split
            · exact ⟨nw_cong h rfl rfl rfl, hd⟩
            · have hs0 : Good g ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
                ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
              obtain ⟨n1, d1⟩ := ih .round _ hs0 (nw_cong h rfl rfl rfl) List.nodup_nil trivial
              have p1 := (go_post g hg n .round hs0).1
              exact ih _ _ p1.good n1 d1 trivial
    | round =>
      rw [go]
      split
      · exact ⟨h, hd⟩
      · split
        · exact ⟨h, hd⟩
        · exact ⟨nw_cong h rfl rfl rfl, hd⟩
        · rename_i e es fs hf
          have hs1 := good_frames g hs (es :: fs)
          have h1 : NW ({ st with frames := es :: fs } : MS V X R) := nw_cong h rfl rfl rfl
          dsimp only
          split
          · have kd := (isDirtyE_ok g hg hs1 e).1
            have ed : EOK ({ st with frames := es :: fs } : MS V X R) (isDirtyE g e { st with frames := es :: fs }).2 := by
              have := isDirtyE_eok (rootless g) hN hg hs1 h1 e
              rwa [rl_isDirtyE] at this
            have dd : (isDirtyE g e { st with frames := es :: fs }).2.sched.Nodup := by rw [ed.sched]; exact hd
            split
            · obtain ⟨n2, d2⟩ := ih (.runE e) _ kd.good ed.nw dd trivial
              have p2 := (go_post g hg n (.runE e) kd.good).1
              exact ih _ _ p2.good n2 d2 trivial
            · exact ih _ _ kd.good ed.nw dd trivial
          · exact ih _ _ hs1 h1 hd trivial

/-- **The invariant of reachable states when root effects create effects**: in every reachable
  state, no write of an abort listener is queued, no teardown writes, and no effect is scheduled
  twice (step 2 of sec-scheduleeffect). -/
theorem mreach_ri_roots {st : MS V X R} (h : MReach g st) : RI st := by
  have hN := rootless_nw g hR
  induction h with
  | init vals => exact ⟨rfl, ⟨fun _ _ h => by simp [MS.init] at h, List.nodup_nil⟩⟩
  | step op hr ih =>
    rename_i st
    have ti := mreach_inv g hg hr
    have hnw : NW st := ih.nw ti.2.1
    have fin : ∀ (t : Task V X) (fuel : Nat), TaskS t → RI (settle (go g fuel t st)) := by
      intro t fuel ht
      obtain ⟨n1, d1⟩ := go_nws g hR hg fuel t st ti.1 hnw ih.2.2 ht
      exact ri_settle ⟨n1.1, n1.2.2, d1⟩
    cases op with
    | set i v => exact ri_wr (rootless g) hN ih i v
    | assign d v => exact ri_asgE (rootless g) hN ih d v
    | get s =>
      have e1 : EOK st (readE g false s st).1 := readE_eok (rootless g) hN hg ti.1 hnw false s
      exact ri_of_nw ih e1.nw (.inl e1.sched)
    | disconnect k =>
      show RI (if affected st (.der k) = [] then drainD g { st with d := disconnectD g.x k st.d } else st)
      split
      · refine ri_drainD (rootless g) hN (ri_cong ih ?_ rfl rfl)
        show (disconnectD g.x k st.d).lw = st.d.lw
        unfold disconnectD; dsimp only; split
        · exact abortD_lw g.x hR.listenD k .disconnect _
        · rfl
      · exact ih
    | flush fuel => exact fin .flush fuel trivial
    | mount t fuel => exact fin (.spawn t) fuel trivial
    | destroy e fuel => exact fin (.destroyE e) fuel trivial

/-! ### A flush does not run the functions of root effects -/

/-- The tasks of a flush (sec-flushbatch): RunEffect only of an effect that is not a root effect, the
  rest of a function that writes nothing and creates no effect (`NoWrite`), and no CreateEffect. -/
def TPreF : Task V X → MS V X R → Prop
  | .runE e, st => ∀ r, st.effs e = some r → g.kind r.t ≠ .root
  | .exec p, _ => NoWrite p
  | .spawn _, _ => False
  | _, _ => True

omit hR hg in
theorem tpre_of {t : Task V X} {st : MS V X R} (h : TPreF g t st) : TPre g t st := by
  cases t <;> first | exact h | trivial

/-- **A flush runs no function of a root effect** (sec-flushbatch, sec-processbatch,
  req effect.root.untracked). In every state of the invariants of `MachineUnifyRootRuns.lean`, the
  tasks of a flush give the same result in the machine and in the machine `rootless g`, whose root
  effects have functions that do nothing. -/
theorem go_rl (n : Nat) : ∀ (t : Task V X) (st : MS V X R), Good g st → RootInv g st → NRS g st →
    StartInv g st → TPreF g t st → go g n t st = go (rootless g) n t st := by
  induction n with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ n ih =>
    intro t st hs hi h s ht
    cases t with
    | runE e =>
      rw [go, go]
      cases hr : st.effs e with
      | none => rfl
      | some r =>
        dsimp only
        by_cases hd : r.dead = true
        · rw [ite_eq_left hd, ite_eq_left hd]
        · rw [ite_eq_right hd, ite_eq_right hd]
          have k0 := clearKids_keep g hs e
          have n0 := nrs_keep g h k0 (by unfold clearKids; split <;> rfl)
          have i0 := hi.rk g (clearKids_rk e st)
          have p1 := (go_post g hg n (.destroyKids r.kids) k0.good).1
          obtain ⟨n1, s1⟩ := go_rs g hg n (.destroyKids r.kids) _ k0.good i0 n0 (k0.si g s) trivial
          have i1 := go_root g hg n (.destroyKids r.kids) _ k0.good i0
          have k2 := teardownE_keep g p1.good e
          rw [← ih (.destroyKids r.kids) (clearKids e st) k0.good i0 n0 (k0.si g s) trivial, rl_teardownE,
            rl_startRun, rl_prog]
          have hnr : ¬ g.kind r.t = .root := ht r hr
          rw [ite_eq_right hnr]
          split
          · rfl
          · rename_i hc
            have hl : (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).live e = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc; exact hc.2
            obtain ⟨q, hq, _⟩ := live_some hl
            obtain ⟨r', hr', ht', _⟩ := (k0.effs.trans p1.effs |>.trans k2.effs) e r hr
            rw [hq] at hr'; cases hr'
            obtain ⟨p3, _, _⟩ := startRun_ok g hg k2.good hl (E := List.range (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))).next)
              (gi_all g k2.good (fun x hx => List.mem_cons_of_mem _ (List.mem_range.mpr hx)))
            have n2 : NRS g (teardownE g e (go g n (.destroyKids r.kids) (clearKids e st))) := by
              unfold teardownE
              split
              · rename_i q hq
                split
                · exact nrs_wrList g _ _ (rd_rk g i1 (rk_oset (r' := { q with td := none }) hq rfl rfl rfl rfl))
                    (nrs_add g n1 (fun x hx => .inl hx) rfl (effMono_oset hq rfl id))
                · exact n1
              · exact n1
            have i2 := i1.rk g (teardownE_rk g e _)
            have hnr' : g.kind q.t ≠ .root := by rw [ht']; exact hnr
            obtain ⟨n3, s3⟩ := startRun_rs g k2.good i2 n2 (k2.si g s1) hq (fun hk => absurd hk hnr')
            exact ih _ _ p3.good (startRun_root g i2 e (by rw [hq]; rfl)) n3 s3 (hR.prog r.t hnr)
    | exec p =>
      cases p with
      | done td => rfl
      | throw => rfl
      | read s' k =>
        rw [go, go, rl_tracksTop, rl_readE]
        have kr := readE_keep g hg hs (tracksTop g st) s'
        exact ih _ _ kr.good (readE_root g hi s') (nrs_readE g hi.2 h _ s') (kr.si g s) (ht _)
      | readU s' k =>
        rw [go, go, rl_readE]
        have kr := readE_keep g hg hs false s'
        exact ih _ _ kr.good (hi.rk g ((rk_eq (by rfl) (by rfl)).trans (drainD_rk g _))) (nrs_readE g hi.2 h _ s')
          (kr.si g s) (ht _)
      | write i v next => exact absurd ht id
      | assign d v next => exact absurd ht id
      | spawn t next => exact absurd ht id
      | flush next =>
        rw [go, go, ← ih .flush st hs hi h s trivial]
        by_cases hx1 : (go g n .flush st).exc = true
        · rw [ite_eq_left hx1, ite_eq_left hx1]
        · rw [ite_eq_right hx1, ite_eq_right hx1]
          have p1 := (go_post g hg n .flush hs).1
          obtain ⟨n1, s1⟩ := go_rs g hg n .flush st hs hi h s trivial
          exact ih _ _ p1.good (go_root g hg n .flush st hs hi) n1 s1 ht
      | signal next =>
        rw [go, go]
        have kr := setRq_keep g hs
        exact ih _ _ kr.good (hi.rk g (setRq_rk st)) (nrs_keep g h kr (by unfold setRq; split <;> rfl)) (kr.si g s) ht
      | tracking k =>
        rw [go, go, rl_tracksTop]
        exact ih _ _ hs hi h s (ht _)
    | spawn t => exact absurd ht id
    | destroyE e =>
      rw [go, go]
      cases hr : st.effs e with
      | none => rfl
      | some r =>
        dsimp only
        by_cases hd : r.dead = true
        · rw [ite_eq_left hd, ite_eq_left hd]
        · rw [ite_eq_right hd, ite_eq_right hd]
          have k0 := clearKids_keep g hs e
          have n0 := nrs_keep g h k0 (by unfold clearKids; split <;> rfl)
          have i0 := hi.rk g (clearKids_rk e st)
          rw [← ih (.destroyKids r.kids) (clearKids e st) k0.good i0 n0 (k0.si g s) trivial, rl_teardownE]
    | destroyKids cs =>
      cases cs with
      | nil => rfl
      | cons c cs =>
        rw [go, go, rl_abortE]
        have k1 := abortE_keep g hs .destroy c
        have n1 : NRS g (abortE g .destroy c st) := by
          unfold abortE
          split
          · rename_i q hq
            split
            · exact nrs_wrList g _ _ (rd_rk g hi (rk_oset (r' := { q with req := false }) hq rfl rfl rfl rfl))
                (nrs_add g h (fun x hx => .inl hx) rfl (effMono_oset hq rfl id))
            · exact h
          · exact h
        have i1 := hi.rk g (abortE_rk g .destroy c st)
        have s1 := k1.si g s
        cases hc : (abortE g .destroy c st).effs c with
        | none => rw [← ih (.destroyKids cs) _ k1.good i1 n1 s1 trivial]
        | some rc =>
          dsimp only
          rw [rl_kind]
          by_cases hroot : g.kind rc.t = .root
          · rw [ite_eq_left hroot, ite_eq_left hroot]
            have k2 := detach_keep g k1.good c
            rw [← ih (.destroyKids cs) _ k2.good (i1.rk g (detach_rk c _))
              (nrs_keep g n1 k2 (by unfold detach; split <;> rfl)) (k2.si g s1) trivial]
          · rw [ite_eq_right hroot, ite_eq_right hroot]
            have p2 := (go_post g hg n (.destroyE c) k1.good).1
            obtain ⟨n2, s2⟩ := go_rs g hg n (.destroyE c) _ k1.good i1 n1 s1 trivial
            rw [← ih (.destroyE c) _ k1.good i1 n1 s1 trivial,
              ← ih (.destroyKids cs) _ p2.good (go_root g hg n (.destroyE c) _ k1.good i1) n2 s2 trivial]
    | flush =>
      rw [go, go, rl_server, rl_limit, rl_pullE]
      have hs0 : Good g ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
        ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
      have i0 := hi.rk g (rk_eq (st' := { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] }) (by rfl) (by rfl))
      have n0 := nrs_flushStep g h
      have p1 := (go_post g hg n .round hs0).1
      obtain ⟨n1, s1⟩ := go_rs g hg n .round _ hs0 i0 n0 s trivial
      rw [← ih .round _ hs0 i0 n0 s trivial,
        ← ih .flush _ p1.good (go_root g hg n .round _ hs0 i0) n1 s1 trivial]
    | round =>
      rw [go, go]
      cases hf : st.frames with
      | nil => rfl
      | cons l fs =>
        cases l with
        | nil => rfl
        | cons e es =>
          dsimp only
          rw [rl_isDirtyE]
          have hs1 := good_frames g hs (es :: fs)
          have hin : ∃ r, st.effs e = some r ∧ g.kind r.t ≠ .root := h e (.inr ⟨e :: es, by rw [hf]; simp, by simp⟩)
          have n1 : NRS g ({ st with frames := es :: fs } : MS V X R) := by
            intro x hx
            apply h x
            rcases hx with h1 | ⟨l, hl, hel⟩
            · exact .inl h1
            · simp only [List.mem_cons] at hl
              rcases hl with hl | hl
              · rw [hl] at hel; exact .inr ⟨e :: es, by rw [hf]; simp, List.mem_cons_of_mem _ hel⟩
              · exact .inr ⟨l, by rw [hf]; exact List.mem_cons_of_mem _ hl, hel⟩
          have i1 := hi.rk g (rk_eq (st' := { st with frames := es :: fs }) (by rfl) (by rfl))
          have kd := (isDirtyE_ok g hg hs1 e).1
          have nd : NRS g (isDirtyE g e { st with frames := es :: fs }).2 := by
            unfold isDirtyE
            split
            · split
              · exact n1
              · exact nrs_drainD g hi.2 (nrs_same g n1 rfl rfl rfl)
            · exact n1
          have id := i1.rk g (isDirtyE_rk g e _)
          have sd := kd.si g s
          obtain ⟨r0, hr0, hk0⟩ := hin
          obtain ⟨r1, hr1, ht1, _⟩ := kd.effs e r0 hr0
          have tp : TPreF g (.runE e) (isDirtyE g e { st with frames := es :: fs }).2 := by
            intro q hq; rw [hr1] at hq; cases hq; rw [ht1]; exact hk0
          have p2 := (go_post g hg n (.runE e) kd.good).1
          obtain ⟨n2, s2⟩ := go_rs g hg n (.runE e) _ kd.good id nd sd (tpre_of g tp)
          rw [← ih (.runE e) _ kd.good id nd sd tp,
            ← ih .round _ p2.good (go_root g hg n (.runE e) _ kd.good id) n2 s2 trivial,
            ← ih .round _ kd.good id nd sd trivial, ← ih .round _ hs1 i1 n1 s trivial]

omit hR in
/-- `flush_once`, from the invariants it uses instead of reachability. -/
theorem flush_once_of (hN : NoWrites g) {st : MS V X R} (hs : Good g st) (hstk : st.stk = [])
    (hfr : st.frames = []) (ri : RI st) (fuel : Nat) :
    (go g fuel .flush st).count ≤ st.count + 1 ∧
      ∃ l, (go g fuel .flush st).ev = st.ev ++ l ∧ ∀ x, starts x l ≤ 1 := by
  have hnw : NW st := ri.nw hstk
  cases fuel with
  | zero => rw [go]; exact ⟨Nat.le_succ _, [], by simp, fun _ => Nat.zero_le _⟩
  | succ n =>
    rw [go]
    split
    · exact ⟨Nat.le_succ _, [], by simp, fun _ => Nat.zero_le _⟩
    split
    · exact ⟨Nat.le_succ _, [], by simp, fun _ => Nat.zero_le _⟩
    split
    · exact ⟨Nat.le_succ _, [], by simp, fun _ => Nat.zero_le _⟩
    split
    · exact ⟨Nat.le_succ _, [], by simp, fun _ => Nat.zero_le _⟩
    rename_i hlim
    have hpull : pullE g st = [] := by unfold pullE; rw [hfr]; rfl
    have hle : st.count ≤ g.limit := by omega
    have q0 := flushStep_ok g hs hle (gi_all g hs (E := List.range st.next) (fun e he => List.mem_range.mpr he))
    have h0 : NW ({ st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] } : MS V X R) :=
      ⟨hnw.1, hnw.2.1, hnw.2.2⟩
    have r1 := go_nw g hN hg n .round _ q0.1.good h0 trivial
    have p1 := (go_post g hg n .round q0.1.good).1
    have hs1 : (go g n .round { st with count := st.count + 1, frames := (st.sched ++ pullE g st) :: st.frames, sched := [] }).sched = [] := by
      rcases r1.sched with h' | h' <;> rw [h']
    have r2 := go_nw g hN hg n .flush _ p1.good r1.nw trivial
    obtain ⟨c1, l1, e1, s1⟩ := r1.quiet rfl
    obtain ⟨c2, l2, e2, s2⟩ := r2.quiet hs1
    refine ⟨Nat.le_of_eq (c2.trans c1), l1 ++ l2, by rw [e2, e1, List.append_assoc], fun x => ?_⟩
    have b1 := s1 x
    have b2 := s2 x
    simp only [bound, List.headD_cons, hpull, List.append_nil] at b1 b2
    rw [starts_append]
    have := List.nodup_iff_count.mp ri.2.2 x
    omega

/-- **A flush runs each effect at most once when no effect writes, even when root effects create
  effects** (req reactivity.inv.termination: "If no effect writes a source, each effect runs at
  most once per flush"; req reactivity.inv.batching). In every reachable state, if no function,
  teardown or abort listener writes a source or assigns a derived, and only the functions of root
  effects create effects (`NoWritesR`), then `flushSync()` (with any fuel) takes at most one round,
  and in it every effect starts at most one run. -/
theorem flush_once_roots {st : MS V X R} (h : MReach g st) (fuel : Nat) :
    (go g fuel .flush st).count ≤ st.count + 1 ∧
      ∃ l, (go g fuel .flush st).ev = st.ev ++ l ∧ ∀ x, starts x l ≤ 1 := by
  have ti := mreach_inv g hg h
  obtain ⟨n0, s0⟩ := mreach_rs g hg h
  rw [go_rl g hR hg fuel .flush st ti.1 (mreach_root g hg h) n0 s0 trivial]
  exact flush_once_of (rootless g) hg (rootless_nw g hR) ti.1 ti.2.1 ti.2.2.1 (mreach_ri_roots g hR hg h) fuel

/-- **`flushSync()` runs each effect at most once when no effect writes, even when root effects
  create effects** (req reactivity.inv.termination): the operation `flushSync()` from outside any
  reaction, in any reachable state. -/
theorem flushSync_once_roots {st : MS V X R} (h : MReach g st) (fuel : Nat) :
    ∃ l, ((TopOp.flush fuel).run g st).ev = st.ev ++ l ∧ ∀ x, starts x l ≤ 1 := by
  obtain ⟨_, l, e, s⟩ := flush_once_roots g hR hg h fuel
  refine ⟨l, ?_, s⟩
  show (settle (go g fuel .flush st)).ev = _
  unfold settle; split <;> exact e

end onceroots

end SvelteReactivity.XM
