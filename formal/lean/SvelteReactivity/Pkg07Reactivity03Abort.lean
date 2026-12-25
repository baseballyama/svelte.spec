/-
  Annex D.1, package 07-reactivity-03: a signal that a run requested stays requested until its controller is
  aborted (req reactivity.abort.destroy). `signal_requested`: `getAbortSignal()` puts the running effect into the
  state `Asked`; `signal_kept`: the effect stays in it, whatever follows, until the controller of that run is
  aborted; `abort_before_teardowns` (`Pkg07Reactivity03Reqs.lean`): the destruction as a child of an effect in that
  state aborts the controller first.

  Clause references: sec-getabortsignal, sec-reactivity-abort-runs, sec-destroyeffectchildren.
-/
import SvelteReactivity.Pkg07Reactivity03Roots

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity03

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V]

/-- Run number `k` of effect `c`, its last one, requested a signal whose controller is not aborted. -/
def Asked (c k : Nat) (st : MS V X R) : Prop := ∃ r, st.effs c = some r ∧ r.req = true ∧ r.runs = k + 1

/-- An operation that keeps the controller of `c` and starts no run of it. -/
def Kr (c : Nat) (a b : MS V X R) : Prop :=
  (∃ l, b.ev = a.ev ++ l) ∧ ∀ r, a.effs c = some r → ∃ r', b.effs c = some r' ∧ r'.req = r.req ∧ r'.runs = r.runs

theorem Kr.refl (c : Nat) (a : MS V X R) : Kr c a a := ⟨⟨[], by simp⟩, fun r h => ⟨r, h, rfl, rfl⟩⟩

theorem Kr.trans {c : Nat} {a b d : MS V X R} (h : Kr c a b) (k : Kr c b d) : Kr c a d := by
  obtain ⟨⟨l, h1⟩, h2⟩ := h
  obtain ⟨⟨m, k1⟩, k2⟩ := k
  refine ⟨⟨l ++ m, by rw [k1, h1, List.append_assoc]⟩, fun r hr => ?_⟩
  obtain ⟨r1, a1, a2, a3⟩ := h2 r hr
  obtain ⟨r2, b1, b2, b3⟩ := k2 r1 a1
  exact ⟨r2, b1, b2.trans a2, b3.trans a3⟩

theorem Q.kr {a b : MS V X R} (h : Q a b) (c : Nat) : Kr c a b :=
  ⟨⟨[], by rw [h.ev]; simp⟩, fun r hr => ⟨r, by rw [h.effs]; exact hr, rfl, rfl⟩⟩

/-- Replacing one record: that of another effect, or with the same controller and number of runs. -/
theorem Kr.rec {c x : Nat} {a b : MS V X R} {r r' : ER V X} (hr : a.effs x = some r) (hb : b.effs = oset a.effs x r')
    {l : List (MEv R)} (hl : b.ev = a.ev ++ l) (he : x = c → r'.req = r.req ∧ r'.runs = r.runs) : Kr c a b := by
  refine ⟨⟨l, hl⟩, fun q hq => ?_⟩
  by_cases h : c = x
  · subst h; rw [hr] at hq; cases hq; exact ⟨r', by simp [hb, oset], he rfl⟩
  · exact ⟨q, by simp [hb, oset, h, hq], rfl, rfl⟩

theorem teardownE_kr (g : MG V X R) (x c : Nat) (a : MS V X R) : Kr c a (teardownE g x a) := by
  rcases teardownE_form g x a with ⟨h, _⟩ | ⟨r, hr, _, h⟩
  · rw [h]; exact Kr.refl _ _
  · refine Kr.trans ?_ (h.kr c)
    refine Kr.rec hr rfl rfl ?_; exact fun _ => ⟨rfl, rfl⟩

theorem setReq_kr {x c : Nat} (b : Bool) (a : MS V X R) (h : ∀ r, a.effs c = some r → x = c → b = r.req) : Kr c a (setReq x b a) := by
  rcases setReq_form x b a with h' | ⟨r, hr, h'⟩ <;> rw [h']
  · exact Kr.refl _ _
  · refine Kr.rec (l := []) hr rfl (by simp) ?_
    exact fun hx => ⟨h r (hx ▸ hr) hx, rfl⟩

theorem commitRun_kr (g : MG V X R) (td : Option (List (Nat × V))) (c : Nat) (a : MS V X R) {f : Fr V X} {fs : List (Fr V X)}
    (hs : a.stk = f :: fs) : (∃ l, (commitRun g td a).ev = a.ev ++ l) ∧
    ∀ r, a.effs c = some r → ∃ r', (commitRun g td a).effs c = some r' ∧ r'.runs = r.runs ∧ (f.e ≠ c → r'.req = r.req) := by
  refine ⟨(commitRun_ev g td a).imp (fun _ h => h.1), fun r hr => ?_⟩
  unfold commitRun; rw [hs]; dsimp only
  split
  · exact ⟨r, hr, rfl, fun _ => rfl⟩
  · rename_i q hq
    split
    · split
      · rw [(wrList_q g _ _).effs]; exact ⟨r, hr, rfl, fun _ => rfl⟩
      · exact ⟨r, hr, rfl, fun _ => rfl⟩
    · have key : ∀ (q' : ER V X), q'.runs = q.runs → ∃ r', oset a.effs f.e q' c = some r' ∧ r'.runs = r.runs ∧ (f.e ≠ c → r'.req = r.req) := by
        intro q' hq'
        by_cases hc : c = f.e
        · have : q = r := by rw [hc] at hr; exact Option.some.inj (hq.symm.trans hr)
          subst this
          exact ⟨q', by simp [oset, hc], hq', fun h => absurd hc.symm h⟩
        · exact ⟨r, by simp [oset, hc, hr], rfl, fun _ => rfl⟩
      split
      · rw [(schedule_q _ _).effs]; exact key _ rfl
      · exact key _ rfl

theorem abruptRun_kr (c : Nat) (a : MS V X R) {f : Fr V X} {fs : List (Fr V X)}
    (hs : a.stk = f :: fs) : (∃ l, (abruptRun a).ev = a.ev ++ l) ∧
    ∀ r, a.effs c = some r → ∃ r', (abruptRun a).effs c = some r' ∧ r'.runs = r.runs ∧ (f.e ≠ c → r'.req = r.req) := by
  refine ⟨(abruptRun_ev a).imp (fun _ h => h.1), fun r hr => ?_⟩
  unfold abruptRun; rw [hs]; dsimp only
  split
  · exact ⟨r, hr, rfl, fun _ => rfl⟩
  · rename_i q hq
    split
    · exact ⟨r, hr, rfl, fun _ => rfl⟩
    · by_cases hc : c = f.e
      · have : q = r := by rw [hc] at hr; exact Option.some.inj (hq.symm.trans hr)
        subst this
        exact ⟨{ q with deps := f.acc, ran := true, req := f.rq }, by simp [oset, hc], rfl, fun h => absurd hc.symm h⟩
      · exact ⟨r, by simp [oset, hc, hr], rfl, fun _ => rfl⟩

theorem markDead_kr (x c : Nat) (m : MS V X R) : Kr c m (markDead x m) := by
  show Kr c m (kill x (unlink x m))
  have h1 : Kr c m (unlink x m) := by
    unfold unlink; split
    · split
      · split
        · rename_i r hr; refine Kr.rec (l := []) hr rfl (by simp) ?_; exact fun _ => ⟨rfl, rfl⟩
        · exact Kr.refl _ _
      · exact Kr.refl _ _
    · exact Kr.refl _ _
  refine h1.trans ?_
  unfold kill; split
  · rename_i r hr; refine Kr.rec hr rfl rfl ?_; exact fun _ => ⟨rfl, rfl⟩
  · exact Kr.refl _ _

/-- The end of a run keeps the controller: the run is popped, then `setReq` puts back what was there. -/
theorem restore_kr {c : Nat} {a b : MS V X R} {f : Fr V X} (h : (∃ l, b.ev = a.ev ++ l) ∧
    ∀ r, a.effs c = some r → ∃ r', b.effs c = some r' ∧ r'.runs = r.runs ∧ (f.e ≠ c → r'.req = r.req)) :
    Kr c a (setReq f.e (reqOf a f.e) b) := by
  obtain ⟨⟨l, h1⟩, h2⟩ := h
  refine ⟨⟨l, by rw [(setReq_same _ _ _).1]; exact h1⟩, fun r hr => ?_⟩
  obtain ⟨r', k1, k2, k3⟩ := h2 r hr
  unfold setReq
  by_cases hc : f.e = c
  · subst hc
    rw [k1]
    exact ⟨{ r' with req := reqOf a f.e }, by simp [oset], by simp [reqOf, hr], k2⟩
  · split
    · exact ⟨r', by simp [oset, Ne.symm hc, k1], k3 hc, k2⟩
    · exact ⟨r', k1, k3 hc, k2⟩

section
variable {g : OG V X R}

/-- Since the events `ev0`, the controller of run `k` of `c` was aborted, or it is still there. -/
def Kept (g : OG V X R) (c k : Nat) (ev0 : List (MEv R)) (st : MS V X R) : Prop :=
  ∃ l, st.ev = ev0 ++ l ∧ ((∃ w, MEv.abort ⟨.eff c, k, w, g.x.stale⟩ ∈ l) ∨ Asked c k st)

theorem Kept.kr {c k : Nat} {ev0 : List (MEv R)} {a b : MS V X R} (h : Kept g c k ev0 a) (q : Kr c a b) : Kept g c k ev0 b := by
  obtain ⟨l, h1, h2⟩ := h
  obtain ⟨⟨m, q1⟩, q2⟩ := q
  refine ⟨l ++ m, by rw [q1, h1, List.append_assoc], ?_⟩
  rcases h2 with ⟨w, h2⟩ | ⟨r, h2, h3, h4⟩
  · exact .inl ⟨w, List.mem_append_left _ h2⟩
  · obtain ⟨r', k1, k2, k3⟩ := q2 r h2
    exact .inr ⟨r', k1, k2.trans h3, k3.trans h4⟩

theorem Kept.abort {c k : Nat} {ev0 : List (MEv R)} {a : MS V X R} (h : Kept g c k ev0 a) (w : Why) (x : Nat) :
    Kept g c k ev0 (abortE g.mg w x a) := by
  rcases abortE_form g.mg w x a with ⟨h', _⟩ | ⟨r, hr, _, h'⟩
  · rw [h']; exact h
  · refine Kept.kr ?_ (h'.kr c)
    by_cases hx : x = c
    · subst hx
      obtain ⟨l, h1, h2⟩ := h
      refine ⟨l ++ [MEv.abort ⟨.eff x, r.runs - 1, w, g.mg.x.stale⟩], by show a.ev ++ _ = _; rw [h1, List.append_assoc], .inl ?_⟩
      rcases h2 with ⟨w', h2⟩ | ⟨r', h2, _, h4⟩
      · exact ⟨w', List.mem_append_left _ h2⟩
      · rw [hr] at h2; cases h2
        refine ⟨w, List.mem_append_right _ ?_⟩
        rw [h4]; exact List.mem_singleton.mpr rfl
    · refine h.kr ?_
      refine Kr.rec hr rfl rfl ?_; exact fun h => absurd h hx

/-- UpdateReaction of `x` aborts the controller of its previous run before it starts the next. -/
theorem Kept.start {c k : Nat} {ev0 : List (MEv R)} {a : MS V X R} (h : Kept g c k ev0 a) (x : Nat) :
    Kept g c k ev0 (startRun g.mg x a) := by
  have h1 := h.abort .rerun x
  have h2 : x = c → ∀ r, (abortE g.mg .rerun x a).effs c = some r → r.req = false := by
    rintro rfl r hr
    rcases abortE_form g.mg .rerun x a with ⟨h', h''⟩ | ⟨r0, _, _, h'⟩
    · rw [h'] at hr; exact h'' r hr
    · rw [h'.effs] at hr; simp [oset] at hr; subst hr; rfl
  unfold startRun; dsimp only; split
  · rename_i r hr
    by_cases hx : x = c
    · obtain ⟨l, k1, k2⟩ := h1
      rcases k2 with ⟨w, k2⟩ | ⟨r', k2, k3, _⟩
      · exact ⟨l ++ [MEv.start x r.runs], by show (abortE g.mg .rerun x a).ev ++ _ = _; rw [k1, List.append_assoc],
          .inl ⟨w, List.mem_append_left _ k2⟩⟩
      · rw [h2 hx r' k2] at k3; cases k3
    · refine h1.kr ?_
      refine Kr.rec hr rfl rfl ?_; exact fun h => absurd h hx
  · exact h1

theorem kept_stable (hg : g.Std) (c k : Nat) (ev0 : List (MEv R)) :
    Stable g (fun st => NB st ∧ Kept g c k ev0 st.m ∧ c < st.m.next) (fun _ => True) (fun _ => True) := by
  have next : ∀ {a b : MS V X R}, Mono a b → c < a.next → c < b.next := fun h h' => Nat.lt_of_lt_of_le h' h.1
  constructor
  case q => intro st m' hq h; exact ⟨h.1, h.2.1.kr (hq.kr c), next hq.e1.mono h.2.2⟩
  case exc => intro st h; exact ⟨h.1, h.2.1.kr ⟨⟨[], by simp [OS.up, raise]⟩, fun r hr => ⟨r, hr, rfl, rfl⟩⟩, h.2.2⟩
  case clear =>
    intro st x h
    refine ⟨h.1, h.2.1.kr ?_, next (clearKids_e1 x st.m).mono h.2.2⟩
    show Kr c st.m (clearKids x st.m)
    unfold clearKids; split
    · rename_i r hr; refine Kr.rec (l := []) hr rfl (by simp) ?_; exact fun _ => ⟨rfl, rfl⟩
    · exact Kr.refl _ _
  case attach =>
    intro st p x h
    refine ⟨h.1, h.2.1.kr ?_, next (attach_mk p x st.m c).1 h.2.2⟩
    show Kr c st.m (attach p x st.m)
    unfold attach; split
    · split
      · rename_i r hr; refine Kr.rec (l := []) hr rfl (by simp) ?_; exact fun _ => ⟨rfl, rfl⟩
      · exact Kr.refl _ _
    · exact Kr.refl _ _
  case detach =>
    intro st x h
    refine ⟨h.1, h.2.1.kr ?_, next (detach_mk x st.m c).1 h.2.2⟩
    show Kr c st.m (detach x st.m)
    unfold detach; split
    · rename_i r hr; refine Kr.rec (l := []) hr rfl (by simp) ?_; exact fun _ => ⟨rfl, rfl⟩
    · exact Kr.refl _ _
  case abort => intro st x h; exact ⟨h.1, h.2.1.abort _ x, next (abortE_e1 g.mg _ x st.m).mono h.2.2⟩
  case tear =>
    intro st x _ h; rw [tearO_nb h.1]
    exact ⟨h.1, h.2.1.kr (teardownE_kr g.mg x c _), next (teardownE_e1 g.mg x st.m).mono h.2.2⟩
  case start =>
    intro st x _ h _ _; rw [tearO_nb h.1]
    exact ⟨h.1, (h.2.1.kr (teardownE_kr g.mg x c _)).start x,
      next ((teardownE_e1 g.mg x st.m).mono.trans (startRun_mk g.mg x _ c).1) h.2.2⟩
  case kill =>
    intro st x _ h _; rw [tearO_nb h.1]
    refine ⟨h.1, (h.2.1.kr (teardownE_kr g.mg x c _)).kr ?_,
      next ((teardownE_e1 g.mg x st.m).mono.trans ((unlink_e1 x _).mono.trans (kill_mk x _ c).1)) h.2.2⟩
    exact markDead_kr x c _
  case sig =>
    intro st h
    refine ⟨h.1, ?_, next (markReq_e1 st.m).mono h.2.2⟩
    show Kept g c k ev0 (markReq st.m)
    unfold markReq; split
    · exact h.2.1
    · rename_i f fs _
      rcases setReq_form f.e true st.m with h' | ⟨r, hr, h'⟩ <;> rw [h']
      · exact h.2.1
      · obtain ⟨l, h1, h2⟩ := h.2.1
        refine ⟨l, h1, h2.imp id ?_⟩
        rintro ⟨r', k1, k2, k3⟩
        by_cases hc : c = f.e
        · subst hc; rw [hr] at k1; cases k1; exact ⟨{ r with req := true }, by simp [oset], rfl, k3⟩
        · exact ⟨r', by simp [oset, hc, k1], k2, k3⟩
  case commit =>
    intro st v h; rw [commitO_nb hg]
    refine ⟨h.1, h.2.1.kr ?_, next (commitR_e1 g.mg _ st.m).mono h.2.2⟩
    show Kr c st.m (commitR g.mg v.callee st.m)
    unfold commitR; split
    · rename_i hs; unfold commitRun; rw [hs]; exact Kr.refl _ _
    · rename_i f fs hs; exact restore_kr (commitRun_kr g.mg _ c st.m hs)
  case abrupt =>
    intro st h
    refine ⟨h.1, h.2.1.kr ?_, next (abruptR_e1 st.m).mono h.2.2⟩
    show Kr c st.m (abruptR st.m)
    unfold abruptR; split
    · refine ⟨(abruptRun_ev st.m).imp (fun _ h => h.1), fun r hr => ⟨r, ?_, rfl, rfl⟩⟩
      rename_i hs; unfold abruptRun; split
      · exact hr
      · rename_i h'; rw [hs] at h'; cases h'
    · rename_i f fs hs; exact restore_kr (abruptRun_kr c st.m hs)
  case user =>
    intro st p t hw _ h
    refine ⟨h.1, h.2.1.kr ⟨⟨_, rfl⟩, fun r hr => ⟨r, ?_, rfl, rfl⟩⟩, next (createP_mk hw p t c).1 h.2.2⟩
    have := h.2.2
    simp [OS.up, createP, oset, show c ≠ st.m.next by omega, hr]
  case sync =>
    intro st p t hw _ h
    have hlt := h.2.2
    refine ⟨h.1, Kept.start (h.2.1.kr ⟨⟨_, rfl⟩, fun r hr => ⟨r, ?_, rfl, rfl⟩⟩) _,
      next ((createP_mk hw p t c).1.trans (startRun_mk g.mg _ _ c).1) h.2.2⟩
    simp [createP, oset, show c ≠ st.m.next by omega, hr]
  case ownNil => intro st k h; exact h
  case ownAdd => intro st k c r _ _ h; exact h
  all_goals intros; trivial

/-- **`getAbortSignal()` gives the running effect a controller** (sec-getabortsignal, req reactivity.abort.destroy): the rest
  of the run goes on in a state in which the run `r.runs - 1` of the effect has requested a signal that is not
  aborted. -/
theorem signal_requested {st : OS V X R} {f : Fr V X} {fs : List (Fr V X)} (hf : st.m.stk = f :: fs) {r : ER V X}
    (hr : st.m.effs f.e = some r) (h0 : 0 < r.runs) (n : Nat) (next : OP V X) :
    ∃ s : OS V X R, goO g (n + 1) (.exec (.signal next)) st = goO g n (.exec next) s ∧ Asked f.e (r.runs - 1) s.m := by
  refine ⟨_, by rw [goO], ?_⟩
  show Asked f.e (r.runs - 1) (setRq (markReq st.m))
  unfold Asked
  rw [(setRq_q _).effs]
  unfold markReq; rw [hf]; dsimp only
  unfold setReq; rw [hr]
  exact ⟨{ r with req := true }, by simp [oset], rfl, by show r.runs = _; omega⟩

/-- **The controller stays until it is aborted** (req reactivity.abort.destroy): from a state in which run `k` of `c` has
  requested a signal that is not aborted, in the middle of an operation or between two, whatever task follows,
  its controller has been aborted, or `c` still has it. So when `c` is destroyed as a child later, its
  controller has been aborted by a re-run, or `abort_before_teardowns` applies with this `k`. -/
theorem signal_kept (hg : g.Std) {st : OS V X R} (h : Ok st) {c k : Nat} (ha : Asked c k st.m) (n : Nat) (t : OT V X)
    (hb : TB g t st) :
    ∃ l, (goO g n t st).m.ev = st.m.ev ++ l ∧
      ((∃ w, MEv.abort ⟨.eff c, k, w, g.x.stale⟩ ∈ l) ∨ Asked c k (goO g n t st).m) :=
  (goO_inv (kept_stable hg c k st.m.ev) n t st h.wf
    ⟨h.nb, ⟨[], by simp, .inr ha⟩, by obtain ⟨r, h1, _⟩ := ha; exact h.wf.lt h1⟩ (by cases t <;> simp [TP]) hb).1.2.2.2.1

/-- The same for the operations that follow. -/
theorem signal_kept_ops (hg : g.Std) {st : OS V X R} (h : OReach g st) {c k : Nat} (ha : Asked c k st.m) (ops : List (Nat × TopOp V)) :
    ∃ l, (ops.foldl (fun s op => runOp g op.1 op.2 s) st).m.ev = st.m.ev ++ l ∧
      ((∃ w, MEv.abort ⟨.eff c, k, w, g.x.stale⟩ ∈ l) ∨ Asked c k (ops.foldl (fun s op => runOp g op.1 op.2 s) st).m) := by
  have hst : ∀ s : OS V X R, NB s ∧ Kept g c k st.m.ev s.m ∧ c < s.m.next →
      NB (s.up settle) ∧ Kept g c k st.m.ev (s.up settle).m ∧ c < (s.up settle).m.next := by
    rintro s ⟨a, b, d⟩
    obtain ⟨s1, s2, s3, _⟩ := settle_ev s.m
    exact ⟨a, b.kr ⟨⟨[], by show (settle s.m).ev = _; rw [s1]; simp⟩, fun q hq => ⟨q, by show (settle s.m).effs c = _; rw [s2]; exact hq, rfl, rfl⟩⟩,
      by show c < (settle s.m).next; rw [s3]; exact d⟩
  have key : ∀ (ops : List (Nat × TopOp V)) (s : OS V X R), OReach g s → (NB s ∧ Kept g c k st.m.ev s.m ∧ c < s.m.next) →
      Kept g c k st.m.ev (ops.foldl (fun s op => runOp g op.1 op.2 s) s).m := by
    intro ops
    induction ops with
    | nil => exact fun s _ h => h.2.1
    | cons op ops ih =>
      intro s hs hq
      exact ih _ (.step op.1 op.2 hs) (runOp_inv (kept_stable hg c k st.m.ev) hst op.1 op.2 s (oreach_wf hs) hq (fun _ _ _ => trivial)).2.2
  exact key ops st h ⟨(h.ok hg).nb, ⟨[], by simp, .inr ha⟩, by obtain ⟨r, h1, _⟩ := ha; exact (h.ok hg).wf.lt h1⟩

end

end SvelteReactivity.Pkg07Reactivity03
