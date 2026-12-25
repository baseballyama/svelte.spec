/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-unify): scheduling on the server
  (sec-effects-runtime-server).

  The machine with `server` set is the reactivity of the server build of the runtime: no effect
  runs and writes schedule nothing. The server mode is defined by the server cases of CreateEffect,
  FlushBatch and Set in `go` and `wr` (`MachineEffects.lean`), which do nothing; `server_inert` and
  `server_no_effects` of `MachineEffectProofs.lean` check them (the second already over all reachable
  states: no effect exists and `$effect.tracking()` is false). Here these cases are carried through
  every state reachable by any sequence of operations from outside any reaction (writes,
  assignments of writable deriveds, reads, `flushSync()`, the creation and destruction of effect roots, disconnections): no effect is
  ever created, so none runs, none is torn down and no signal of an effect is aborted
  (req effect.server); nothing is ever scheduled and no batch is ever flushed; `flushSync()` leaves
  the state unchanged (req reactivity.server.flushsync); and `$effect.tracking()` is false, since no
  reaction ever runs (sec-effect-tracking-runtime-server). These results transcribe the definition of
  the server mode; they are not derived from the client algorithms. AssignDerived has no server case
  and opens a batch (`bopen`, `bid`, instrumentation only) that no flush closes.

  Clause references: sec-effects-runtime-server, sec-effect-tracking-runtime-server, sec-flush,
  sec-internalset, sec-createeffect.
-/
import SvelteReactivity.MachineUnifyTracking

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XM

open SvelteReactivity

variable {V X R : Type}

section server
variable [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- The states of the server (sec-effects-runtime-server): no event of an effect, nothing scheduled or
  held, no run or round in progress, no exception, the round counter at zero, and no effect. -/
def ServerInv (st : MS V X R) : Prop :=
  st.ev = [] ∧ st.sched = [] ∧ st.held = [] ∧ st.stk = [] ∧ st.frames = [] ∧ st.count = 0 ∧
    st.exc = false ∧ ∀ e, st.effs e = none

/-- What a write, a read or the bookkeeping of batches may change on the server: the sources and
  deriveds, and the instrumentation of batches. -/
def SrvSame (st st' : MS V X R) : Prop :=
  st'.ev = st.ev ∧ st'.sched = st.sched ∧ st'.held = st.held ∧ st'.stk = st.stk ∧
    st'.frames = st.frames ∧ st'.count = st.count ∧ st'.exc = st.exc ∧ st'.effs = st.effs

theorem SrvSame.refl (st : MS V X R) : SrvSame st st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SrvSame.trans {a b c : MS V X R} (h1 : SrvSame a b) (h2 : SrvSame b c) : SrvSame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

theorem ServerInv.same {st st' : MS V X R} (h : ServerInv st) (k : SrvSame st st') : ServerInv st' := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := k
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4, k5.trans h5, k6.trans h6, k7.trans h7,
    fun e => by rw [k8]; exact h8 e⟩

variable (hsv : g.server = true)
include hsv

/-- A Set on the server (sec-internalset): the source changes, and nothing is scheduled. -/
theorem wr_srv (inRun : Bool) (st : MS V X R) (i : Nat) (v : V) : SrvSame st (wr g inRun st i v) := by
  unfold wr
  split
  · exact SrvSame.refl st
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem wrList_srv (ws : List (Nat × V)) : ∀ (st : MS V X R), SrvSame st (wrList g ws st) := by
  induction ws with
  | nil => intro st; exact SrvSame.refl st
  | cons p ws ih => intro st; exact (wr_srv g hsv false st p.1 p.2).trans (ih _)

theorem drainD_srv (st : MS V X R) : SrvSame st (drainD g st) := by
  unfold drainD; exact (SrvSame.refl st).trans (wrList_srv g hsv _ _)

omit hsv in
/-- With no effect, a change invalidates nothing (MarkReactions). -/
theorem markAll_none {st : MS V X R} (h : ∀ e, st.effs e = none) (x : Sig) : markAll st x = st := by
  have : affected st x = [] := by
    unfold affected
    rw [List.filter_eq_nil_iff]
    intro e _
    simp [h e]
  unfold markAll; rw [this]; rfl

omit hsv in
theorem markRun_none {st : MS V X R} (h : ∀ e, st.effs e = none) (x : Sig) : markRun st x = st := by
  have : affected st x = [] := by
    unfold affected
    rw [List.filter_eq_nil_iff]
    intro e _
    simp [h e]
  unfold markRun; rw [this]; rfl

omit hsv in
theorem ensureBatch_srv (st : MS V X R) : SrvSame st (ensureBatch st) := by
  obtain ⟨b, h, _⟩ := ensureBatch_eq st; rw [h]; exact SrvSame.refl st

theorem asgE_srv (d : Nat) (w : V) {st : MS V X R} (hn : ∀ e, st.effs e = none) :
    SrvSame st (asgE g d w st) := by
  unfold asgE
  refine SrvSame.trans ?_ (drainD_srv g hsv _)
  split
  · exact SrvSame.refl st
  · rw [markRun_none (fun e => by rw [(ensureBatch_srv _).2.2.2.2.2.2.2]; exact hn e)]
    exact (SrvSame.refl st).trans (ensureBatch_srv _)

omit hsv in
theorem drop_srv {st : MS V X R} (h1 : st.ev = []) (h3 : st.held = []) (h8 : ∀ e, st.effs e = none) :
    ServerInv (drop st) := by
  refine ⟨h1, rfl, ?_, rfl, rfl, rfl, rfl, h8⟩
  simp only [drop, h3, List.nil_append, List.filter_eq_nil_iff]
  intro e _
  simp [MS.live, h8 e]

omit hsv in
theorem settle_srv {st : MS V X R} (h : ServerInv st) : settle st = st := by
  obtain ⟨_, _, _, _, _, h6, h7, _⟩ := h
  unfold settle
  simp only [h7, Bool.false_eq_true, ↓reduceIte]
  cases st; simp only at h6 h7 ⊢; rw [h6, h7]

omit hsv in
theorem live_srv {st : MS V X R} (h : ServerInv st) (e : Nat) : st.live e = false := by
  unfold MS.live; rw [h.2.2.2.2.2.2.2 e]

/-- An operation from outside any reaction on the server keeps the states of the server. -/
theorem op_srv {st : MS V X R} (h : ServerInv st) (op : TopOp V) : ServerInv (op.run g st) := by
  have hn := h.2.2.2.2.2.2.2
  have hexc : ({ st with exc := true } : MS V X R) = { st with exc := true } := rfl
  cases op with
  | set i v => exact h.same (wr_srv g hsv false st i v)
  | assign d v => exact h.same (asgE_srv g hsv d v hn)
  | get s => exact h.same ((SrvSame.refl st).trans (drainD_srv g hsv _))
  | disconnect k =>
    show ServerInv (if affected st (.der k) = [] then drainD g { st with d := disconnectD g.x k st.d } else st)
    split
    · exact h.same ((SrvSame.refl st).trans (drainD_srv g hsv _))
    · exact h
  | flush fuel =>
    show ServerInv (settle (go g fuel .flush st))
    cases fuel with
    | zero =>
      rw [go]; unfold settle; simp only [↓reduceIte]
      exact drop_srv h.1 h.2.2.1 hn
    | succ n => rw [go]; simp only [hsv, ↓reduceIte]; rw [settle_srv h]; exact h
  | mount t fuel =>
    show ServerInv (settle (go g fuel (.spawn t) st))
    cases fuel with
    | zero =>
      rw [go]; unfold settle; simp only [↓reduceIte]
      exact drop_srv h.1 h.2.2.1 hn
    | succ n => rw [go]; simp only [hsv, ↓reduceIte]; rw [settle_srv h]; exact h
  | destroy e fuel =>
    show ServerInv (settle (go g fuel (.destroyE e) st))
    cases fuel with
    | zero =>
      rw [go]; unfold settle; simp only [↓reduceIte]
      exact drop_srv h.1 h.2.2.1 hn
    | succ n => rw [go]; simp only [hn e]; rw [settle_srv h]; exact h

/-- **Scheduling on the server** (sec-effects-runtime-server, req effect.server). On the server, in every
  state reachable by any sequence of operations from outside any reaction, no effect exists, so no
  effect function has ever run, no teardown has been called and no signal of an effect has been
  aborted (no event at all); nothing is scheduled or held, so no write has scheduled anything; and
  no run or round is in progress. -/
theorem server_reach {st : MS V X R} (h : MReach g st) : ServerInv st := by
  induction h with
  | init vals => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | step op _ ih => exact op_srv g hsv ih op

/-- **`flushSync()` does nothing on the server** (req reactivity.server.flushsync). In every
  reachable state of the server, `flushSync()` (with at least one unit of fuel, which the server
  never consumes beyond the first) returns the state unchanged. -/
theorem server_flushSync {st : MS V X R} (h : MReach g st) (n : Nat) :
    (TopOp.flush (n + 1)).run g st = st := by
  show settle (go g (n + 1) .flush st) = st
  rw [go]; simp only [hsv, ↓reduceIte]
  exact settle_srv (server_reach g hsv h)

/-- **No reaction runs on the server, so `$effect.tracking()` is false** (sec-effect-tracking-runtime-server,
  req effect.server). In every reachable state of the server no effect function has started a run,
  and no read would be tracked. -/
theorem server_untracked {st : MS V X R} (h : MReach g st) :
    (∀ e n, MEv.start e n ∉ st.ev) ∧ tracksTop g st = false := by
  obtain ⟨h1, _, _, h4, _⟩ := server_reach g hsv h
  refine ⟨fun e n => by rw [h1]; simp, by simp [tracksTop, h4]⟩

end server

end SvelteReactivity.XM
