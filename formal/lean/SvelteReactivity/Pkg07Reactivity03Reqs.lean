/-
  Annex D.1, package 07-reactivity-03: the requirements on destruction, on the teardowns of an effect, on
  root effects, on abort signals and on returned values.

  * `teardown_on_destroy`, `teardown_order` (req reactivity.effect.teardown-on-destroy);
  * `teardown_once`, `rerun_order`, `destroyed_never_starts` (req reactivity.inv.teardown-once);
  * `root_not_destroyed`, `root_subtree_untouched` (req reactivity.effect.root-independent);
  * `abort_before_teardowns` (req reactivity.abort.destroy);
  * `non_function_return`, `destroy_no_error`, `rerun_no_error`
    (req reactivity.effect.non-function-return).

  Clause references: sec-destroyeffect, sec-destroyeffectchildren, sec-runeffect, sec-runteardown,
  sec-updatereaction, sec-executederived, sec-effect-root, sec-reactivity-abort-runs.
-/
import SvelteReactivity.Pkg07Reactivity03Order

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity03

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : OG V X R}

/-! ### Destroying an effect -/

/-- DestroyEffect of a live effect, in any state of the machine in which no exception propagates (also in the
  middle of a flush or of a run): with enough fuel it raises no exception and its events are exactly
  those of `destroyEv`. -/
theorem destroy_events (hg : g.Std) {st : OS V X R} (h : Ok st) (hx : st.m.exc = false) {e : Nat} {r : ER V X}
    (hr : st.m.effs e = some r) :
    ∃ N, ∀ n, N ≤ n → (goO g n (.destroyE e) st).m.exc = false ∧
      (goO g n (.destroyE e) st).m.ev = st.m.ev ++ destroyEv g.mg st.m e ∧
      ∀ x, ¬ Z g.mg st.m e x → (∀ rx, st.m.effs x = some rx → e ∉ rx.kids) → (goO g n (.destroyE e) st).m.effs x = st.m.effs x := by
  obtain ⟨N, res, h1, h2, _⟩ := destroy_halts hg _ e st h.wf h.ti h.nb (Nat.le_refl _)
  refine ⟨N, fun n hn => ?_⟩
  have hx' : (goO g n (.destroyE e) st).m.exc = false := by rw [h1 n hn, h2, hx]
  obtain ⟨k1, _, _, k4⟩ := (destroy_exact hg n).1 e st h.wf h.ti h.nb ⟨r, hr⟩ hx'
  exact ⟨hx', k1, k4⟩

/-- **Destroying an effect runs the teardowns of all its descendants and its own**
  (req reactivity.effect.teardown-on-destroy): in every reachable state, the destruction of effect `e`
  calls the teardown of `x`, once, exactly if `x` is `e` or a descendant of `e` that no root effect separates
  from it, and has a teardown that has not been called. -/
theorem teardown_on_destroy (hg : g.Std) {st : OS V X R} (h : OReach g st) {e : Nat} {r : ER V X}
    (hr : st.m.effs e = some r) : ∃ N, ∀ n, N ≤ n → ∀ fuel, ∃ l,
      (runOp g fuel (.destroy e n) st).m.ev = st.m.ev ++ l ∧ l = destroyEv g.mg st.m e ∧
      (∀ x, MEv.teardown x ∈ l ↔ Under g.mg st.m e x ∧ HasTd st.m x) ∧ (tds l).Nodup := by
  obtain ⟨N, hN⟩ := destroy_events hg (h.ok hg) (oreach_exc h) hr
  refine ⟨N, fun n hn _ => ⟨destroyEv g.mg st.m e, ?_, rfl, mem_destroy (h.ok hg).wf (h.ok hg).ti e,
    destroyEv_nodup (h.ok hg).wf (h.ok hg).ti _ e (Nat.le_refl _)⟩⟩
  show (settle (goO g n (.destroyE e) st).m).ev = _
  rw [(settle_ev _).1]; exact (hN n hn).2.1

/-- **The order of the teardowns** (req reactivity.effect.teardown-on-destroy): in the destruction of `e`, for
  every effect `y` that it destroys, the teardown of each descendant of `y` comes before that of `y`; and if
  `c1` comes before `c2` in the [[Children]] of `y`, every teardown of `c1` and its descendants comes
  before every teardown of `c2` and its descendants. -/
theorem teardown_order {st : OS V X R} (h : Ok st) {e y : Nat} {r : ER V X} (hy : Under g.mg st.m e y)
    (hr : st.m.effs y = some r) :
    (∀ x, Under g.mg st.m y x → x ≠ y → HasTd st.m x → HasTd st.m y →
      Before (MEv.teardown x) (MEv.teardown y) (destroyEv g.mg st.m e)) ∧
    (∀ l1 l2 l3 c1 c2, r.kids = l1 ++ c1 :: l2 ++ c2 :: l3 → isRootB g.mg st.m c1 = false → isRootB g.mg st.m c2 = false →
      ∀ x1 x2, Under g.mg st.m c1 x1 → Under g.mg st.m c2 x2 → HasTd st.m x1 → HasTd st.m x2 →
      Before (MEv.teardown x1) (MEv.teardown x2) (destroyEv g.mg st.m e)) := by
  obtain ⟨p, q, hpq, _⟩ := destroyEv_infix (g := g) h.wf h.ti hy
  have hd : r.dead = false := by
    have : ∀ {e y}, Under g.mg st.m e y → ∃ r, st.m.effs y = some r ∧ r.dead = false := by
      intro e y hu
      induction hu with
      | self h1 h2 => exact ⟨_, h1, h2⟩
      | kid _ _ _ _ _ ih => exact ih
    obtain ⟨r', h1, h2⟩ := this hy
    rw [hr] at h1; cases h1; exact h2
  have hE := destroyEv_eq (g := g.mg) h.wf h.ti hr hd
  refine ⟨fun x hx hne htx ⟨ry, hy1, hy2⟩ => ?_, fun l1 l2 l3 c1 c2 hk h1 h2 x1 x2 u1 u2 t1 t2 => ?_⟩
  · rw [hpq]
    refine Before.infix ?_ p q
    rw [hr] at hy1; cases hy1
    rw [hE, hy2]
    have hm := (mem_destroy (g := g) h.wf h.ti y x).mpr ⟨hx, htx⟩
    rw [hE, hy2] at hm
    simp only [↓reduceIte, List.mem_append, List.mem_singleton, MEv.teardown.injEq] at hm
    rcases hm with (hm | hm) | hm
    · simpa using Before.infix (Before.of_mem hm (List.mem_singleton.mpr rfl)) [] [MEv.destroy y]
    · exact absurd hm hne
    · cases hm
  · rw [hpq]
    refine Before.infix ?_ p q
    rw [hE, hk]
    have hK : kidsEv g.mg st.m (l1 ++ c1 :: l2 ++ c2 :: l3) = kidsEv g.mg st.m l1 ++ abortEv g.mg st.m c1 ++
        (destroyEv g.mg st.m c1 ++ (kidsEv g.mg st.m l2 ++ abortEv g.mg st.m c2 ++ destroyEv g.mg st.m c2)) ++ kidsEv g.mg st.m l3 := by
      unfold kidsEv; simp [h1, h2]
    rw [hK]
    have b1 := (mem_destroy (g := g) h.wf h.ti c1 x1).mpr ⟨u1, t1⟩
    have b2 := (mem_destroy (g := g) h.wf h.ti c2 x2).mpr ⟨u2, t2⟩
    have := Before.infix (Before.infix (Before.of_mem b1 (List.mem_append_right (kidsEv g.mg st.m l2 ++ abortEv g.mg st.m c2) b2))
      (kidsEv g.mg st.m l1 ++ abortEv g.mg st.m c1) (kidsEv g.mg st.m l3)) []
      ((if r.td.isSome then [MEv.teardown y] else []) ++ [MEv.destroy y])
    simpa only [List.nil_append, List.append_assoc] using this

/-! ### Re-running an effect -/

theorem setReq_same (e : Nat) (b : Bool) (a : MS V X R) :
    (setReq e b a).ev = a.ev ∧ (setReq e b a).stk = a.stk ∧ (setReq e b a).next = a.next ∧ (setReq e b a).exc = a.exc := by
  rcases setReq_form e b a with h | ⟨_, _, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem commitR_ev (g : MG V X R) (td : Option (List (Nat × V))) (a : MS V X R) : ∃ l, (commitR g td a).ev = a.ev ++ l := by
  obtain ⟨l, h, _⟩ := commitRun_ev g td a
  unfold commitR; split
  · exact ⟨l, h⟩
  · exact ⟨l, by rw [(setReq_same _ _ _).1]; exact h⟩

theorem abruptR_ev (a : MS V X R) : ∃ l, (abruptR a).ev = a.ev ++ l := by
  obtain ⟨l, h, _⟩ := abruptRun_ev a
  unfold abruptR; split
  · exact ⟨l, h⟩
  · exact ⟨l, by rw [(setReq_same _ _ _).1]; exact h⟩

/-- No event is ever removed. -/
theorem goO_ev (n : Nat) (t : OT V X) (st : OS V X R) (hw : WF st.m) (hb : TB g t st) :
    ∃ l, (goO g n t st).m.ev = st.m.ev ++ l := by
  have hS : Stable g (fun b => ∃ l, b.m.ev = st.m.ev ++ l) (fun _ => True) (fun _ => True) := by
    have ext : ∀ {a b : MS V X R} {l0 : List (MEv R)}, (∃ l, b.ev = a.ev ++ l) → (∃ l, a.ev = l0 ++ l) → ∃ l, b.ev = l0 ++ l := by
      rintro a b l0 ⟨l, h⟩ ⟨l', h'⟩; exact ⟨l' ++ l, by rw [h, h', List.append_assoc]⟩
    have ab : ∀ (w : Why) (c : Nat) (a : MS V X R), ∃ l, (abortE g.mg w c a).ev = a.ev ++ l := by
      intro w c a
      rcases abortE_form g.mg w c a with ⟨h, _⟩ | ⟨_, _, _, h⟩
      · rw [h]; exact ⟨[], by simp⟩
      · exact ⟨_, h.ev⟩
    have te : ∀ (e : Nat) (b : OS V X R), ∃ l, (tearO g e b).m.ev = b.m.ev ++ l := by
      intro e b
      unfold tearO; split
      · exact ⟨[], by simp [raise]⟩
      · rcases teardownE_form g.mg e b.m with ⟨h, _⟩ | ⟨_, _, _, h⟩
        · exact ⟨[], by show (teardownE g.mg e b.m).ev = _; rw [h]; simp⟩
        · exact ⟨_, h.ev⟩
    have sr : ∀ (e : Nat) (a : MS V X R), ∃ l, (startRun g.mg e a).ev = a.ev ++ l := by
      intro e a
      unfold startRun; dsimp only; split
      · exact ext ⟨_, rfl⟩ (ab _ _ _)
      · exact ab _ _ _
    constructor
    case q => intro b m' hq h; exact ⟨h.choose, hq.ev.trans h.choose_spec⟩
    case clear =>
      intro b e h; refine ext ?_ h
      show ∃ l, (clearKids e b.m).ev = _
      unfold clearKids; split <;> exact ⟨[], by simp⟩
    case attach =>
      intro b p c h; refine ext ?_ h
      show ∃ l, (attach p c b.m).ev = _
      unfold attach; split
      · split <;> exact ⟨[], by simp⟩
      · exact ⟨[], by simp⟩
    case detach =>
      intro b c h; refine ext ?_ h
      show ∃ l, (detach c b.m).ev = _
      unfold detach; split <;> exact ⟨[], by simp⟩
    case abort => intro b c h; exact ext (ab _ _ _) h
    case tear => intro b e _ h; exact ext (te _ _) h
    case start => intro b e _ h _ _; exact ext (sr _ _) (ext (te _ _) h)
    case kill =>
      intro b e _ h _
      refine ext ?_ (ext (te e b) h)
      show ∃ l, (markDead e (tearO g e b).m).ev = _
      unfold markDead kill
      split
      · exact ⟨[MEv.destroy e], by rw [unlink_ev]⟩
      · exact ⟨[], by rw [unlink_ev]; simp⟩
    case sig =>
      intro b h; refine ext ⟨[], ?_⟩ h
      show (markReq b.m).ev = _
      unfold markReq; split
      · simp
      · rw [(setReq_same _ _ _).1]; simp
    case commit =>
      intro b v h; refine ext ?_ h
      unfold commitO
      split
      · exact ⟨[], by simp⟩
      · dsimp only
        obtain ⟨l, hl⟩ := commitR_ev g.mg v.callee b.m
        split
        · split <;> exact ⟨l, hl⟩
        · exact ⟨l, hl⟩
    case abrupt => intro b h; exact ext (abruptR_ev b.m) h
    case user => intro b p t _ _ h; exact ext ⟨_, rfl⟩ h
    case sync => intro b p t _ _ h; exact ext (sr _ _) (ext (a := b.m) ⟨_, rfl⟩ h)
    all_goals intros
    all_goals first | trivial | assumption
  exact (goO_inv hS n t st hw ⟨[], by simp⟩ (by cases t <;> simp [TP]) hb).1.2.2

/-- **Before an effect re-runs, its children are destroyed, then its own teardown runs, then its function**
  (req reactivity.inv.teardown-once, req reactivity.effect.teardown-on-destroy): in any state of the machine
  in which no exception propagates, RunEffect of a live effect `e` adds the events of the
  destruction of its children, in the order of [[Children]] (`kidsEv`, each with its descendants before
  it), then its teardown, if it has one, then the abort of the signal of its previous run, then the
  start of the run; and no exception is raised before the function starts. -/
theorem rerun_order (hg : g.Std) {st : OS V X R} (h : Ok st) (hx : st.m.exc = false) {e : Nat} {r : ER V X}
    (hr : st.m.effs e = some r) (hd : r.dead = false) :
    ∃ N, ∀ n, N ≤ n → ∃ s : OS V X R, goO g (n + 1) (.runE e) st = goO g n (.exec (g.prog r.t)) s ∧ s.m.exc = false ∧
      (∃ ab, (∀ x, MEv.teardown x ∉ ab) ∧ s.m.ev = st.m.ev ++ kidsEv g.mg st.m r.kids ++
        (if r.td.isSome then [MEv.teardown e] else []) ++ ab ++ [MEv.start e r.runs]) ∧
      ∃ l, (goO g (n + 1) (.runE e) st).m.ev = s.m.ev ++ l := by
  -- DestroyEffect(e) would do the same with the children, so their destruction ends
  have hc := h.clear e
  have hcu := clearKids_un h.wf h.ti hr
  have cne : ∀ x, x ≠ e → (clearKids e st.m).effs x = st.m.effs x := by
    intro x hx; unfold clearKids; rw [hr]; simp [oset, hx]
  have ce : (clearKids e st.m).effs e = some { r with kids := [] } := by unfold clearKids; rw [hr]; simp [oset]
  have cn : (clearKids e st.m).next = st.m.next ∧ (clearKids e st.m).ev = st.m.ev ∧ (clearKids e st.m).exc = st.m.exc := by
    unfold clearKids; rw [hr]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨N, res, h1, h2, _⟩ := destroy_halts hg _ e st h.wf h.ti h.nb (Nat.le_refl _)
  have hkx : ∀ n, N ≤ n → (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m.exc = false := by
    intro n hn
    have hE := h1 (n + 1) (by omega)
    rw [goO] at hE
    simp only [hr, hd, Bool.false_eq_true, ↓reduceIte] at hE
    have hnb := (hc.go hg n (.destroyKids r.kids) trivial hcu).nb
    rw [tearO_nb hnb] at hE
    have := congrArg (fun s : OS V X R => s.m.exc) hE
    simp only [h2, hx] at this
    have markx : ∀ m : MS V X R, (markDead e m).exc = m.exc := by
      intro m; unfold markDead kill unlink; (repeat' split) <;> rfl
    have tx : ∀ (m : MS V X R), (teardownE g.mg e m).exc = m.exc := by
      intro m
      rcases teardownE_form g.mg e m with ⟨h, _⟩ | ⟨_, _, _, h⟩
      · rw [h]
      · exact h.exc
    exact (tx _).symm.trans ((markx _).symm.trans this)
  refine ⟨N, fun n hn => ?_⟩
  have hok := hc.go hg n (.destroyKids r.kids) trivial hcu
  obtain ⟨k1, _, _, k4⟩ := (destroy_exact hg n).2 e r.kids (st.up (clearKids e)) hc.wf hc.ti hc.nb (h.ti.nodup e r hr)
    (fun c hcm => by
      obtain ⟨rc, a1, a2⟩ := h.ti.par e r c hr hcm
      have hlt := h.wf.kids e r c hr hcm
      exact ⟨(hcu c hcm).1, hlt, rc, by show (clearKids e st.m).effs c = _; rw [cne c (by omega)]; exact a1, a2⟩) (hkx n hn)
  have kev : kidsEv g.mg (clearKids e st.m) r.kids = kidsEv g.mg st.m r.kids :=
    kidsEv_congr h.wf h.ti hc.wf hc.ti cn.1 (fun c hcm => by
      obtain ⟨rc, a1, _⟩ := h.ti.par e r c hr hcm
      refine ⟨⟨rc, a1⟩, fun x hz => cne x ?_⟩
      have := hz.z.le h.wf; have := h.wf.kids e r c hr hcm; omega)
  have he1 : (goO g n (.destroyKids r.kids) (st.up (clearKids e))).m.effs e = some { r with kids := [] } := by
    rw [k4 e (fun c hcm hz => ?_)]
    · exact ce
    · have := hz.z.le hc.wf; have := h.wf.kids e r c hr hcm; omega
  generalize hK : goO g n (.destroyKids r.kids) (st.up (clearKids e)) = K at *
  have t1 : (teardownE g.mg e K.m).ev = K.m.ev ++ (if r.td.isSome then [MEv.teardown e] else []) ∧
      (∃ q, (teardownE g.mg e K.m).effs e = some q ∧ q.dead = false ∧ q.runs = r.runs) ∧ (teardownE g.mg e K.m).exc = false := by
    have hxK : K.m.exc = false := by rw [← hK]; exact hkx n hn
    rcases teardownE_form g.mg e K.m with ⟨h', h''⟩ | ⟨q, hq, hs, h'⟩
    · have := h'' _ he1
      simp only at this
      rw [h', this]; exact ⟨by simp, ⟨_, he1, hd, rfl⟩, hxK⟩
    · rw [he1] at hq; cases hq
      simp only at hs
      refine ⟨by rw [h'.ev, hs]; rfl, ⟨{ r with kids := [], td := none }, by rw [h'.effs]; simp [oset], hd, rfl⟩, h'.exc.trans hxK⟩
  obtain ⟨t2, ⟨q, t3, t4, t5⟩, t6⟩ := t1
  have hlive : (teardownE g.mg e K.m).live e = true := by unfold MS.live; rw [t3]; simp [t4]
  have hs : ∃ ab : List (MEv R), (∀ x, MEv.teardown x ∉ ab) ∧
      (startRun g.mg e (teardownE g.mg e K.m)).ev = (teardownE g.mg e K.m).ev ++ ab ++ [MEv.start e r.runs] ∧
      (startRun g.mg e (teardownE g.mg e K.m)).exc = false := by
    unfold startRun
    dsimp only
    rcases abortE_form g.mg .rerun e (teardownE g.mg e K.m) with ⟨h', _⟩ | ⟨q', hq', _, h'⟩
    · rw [h', t3]; exact ⟨[], by simp, by simp [t5], t6⟩
    · rw [t3] at hq'; cases hq'
      have : (abortE g.mg .rerun e (teardownE g.mg e K.m)).effs e = some { q with req := false } := by
        rw [h'.effs]; simp [oset]
      rw [this]
      exact ⟨[MEv.abort ⟨.eff e, q.runs - 1, .rerun, g.mg.x.stale⟩], by simp, by simp [h'.ev, t5], h'.exc.trans t6⟩
  obtain ⟨ab, s1, s2, s3⟩ := hs
  have hgo : goO g (n + 1) (.runE e) st = goO g n (.exec (g.prog r.t)) (K.up (fun m => startRun g.mg e (teardownE g.mg e m))) := by
    rw [goO]
    simp only [hr, hd, Bool.false_eq_true, ↓reduceIte, hK]
    rw [tearO_nb hok.nb]
    have : ((K.up (teardownE g.mg e)).m.exc || !(K.up (teardownE g.mg e)).m.live e) = false := by
      show ((teardownE g.mg e K.m).exc || !(teardownE g.mg e K.m).live e) = false
      rw [t6, hlive]; rfl
    rw [this]; rfl
  have hwS : WF (startRun g.mg e (teardownE g.mg e K.m)) := (startRun_mono g.mg ((teardownE_e1 g.mg e K.m).wf hok.wf) e).2
  refine ⟨_, hgo, s3, ⟨ab, s1, ?_⟩, ?_⟩
  · show (startRun g.mg e (teardownE g.mg e K.m)).ev = _
    rw [s2, t2, k1]
    show (clearKids e st.m).ev ++ kidsEv g.mg (clearKids e st.m) r.kids ++ _ ++ ab ++ _ = _
    rw [kev, cn.2.1]
  · rw [hgo]; exact goO_ev n _ _ hwS trivial

/-! ### Abort signals -/

/-- **The signal of an effect is aborted before its teardown and those of its descendants run**
  (req reactivity.abort.destroy): let `c` be destroyed as a descendant of an effect `e` that is destroyed, or
  whose children are destroyed because it re-runs (`kidsEv`, `rerun_order`), let `c` not be running, and let
  its last run have requested a signal that is not aborted yet. Then the controller of that run is aborted, before every teardown of `c` and
  of the descendants that are destroyed with it. The machine does the same for an effect that is destroyed during
  its own run, for which the requirement asks for the abort at the end of the run; that case is excluded. -/
theorem abort_before_teardowns {st : OS V X R} (h : Ok st) {e c : Nat} {r : ER V X} (hr : st.m.effs c = some r)
    (hq : r.req = true) (_hrun : ∀ f ∈ st.m.stk, f.e ≠ c) :
    (Under g.mg st.m e c → c ≠ e → MEv.abort ⟨.eff c, r.runs - 1, .destroy, g.x.stale⟩ ∈ destroyEv g.mg st.m e ∧
      ∀ x, Under g.mg st.m c x → HasTd st.m x →
        Before (MEv.abort ⟨.eff c, r.runs - 1, .destroy, g.x.stale⟩) (MEv.teardown x) (destroyEv g.mg st.m e)) ∧
    (∀ re c0, st.m.effs e = some re → c0 ∈ re.kids → isRootB g.mg st.m c0 = false → Under g.mg st.m c0 c →
      MEv.abort ⟨.eff c, r.runs - 1, .destroy, g.x.stale⟩ ∈ kidsEv g.mg st.m re.kids ∧
      ∀ x, Under g.mg st.m c x → HasTd st.m x →
        Before (MEv.abort ⟨.eff c, r.runs - 1, .destroy, g.x.stale⟩) (MEv.teardown x) (kidsEv g.mg st.m re.kids)) := by
  have hA : abortEv g.mg st.m c = [MEv.abort ⟨.eff c, r.runs - 1, .destroy, g.x.stale⟩] := by
    unfold abortEv; rw [hr]; simp [hq]; rfl
  have key : ∀ (l p q : List (MEv R)), l = p ++ (abortEv g.mg st.m c ++ destroyEv g.mg st.m c) ++ q →
      MEv.abort ⟨.eff c, r.runs - 1, .destroy, g.x.stale⟩ ∈ l ∧
      ∀ x, Under g.mg st.m c x → HasTd st.m x → Before (MEv.abort ⟨.eff c, r.runs - 1, .destroy, g.x.stale⟩) (MEv.teardown x) l := by
    intro l p q hl
    rw [hl, hA]
    refine ⟨by simp, fun x hx htx => Before.infix ?_ p q⟩
    exact Before.of_mem (by simp) ((mem_destroy (g := g) h.wf h.ti c x).mpr ⟨hx, htx⟩)
  have inE : ∀ e, Under g.mg st.m e c → c ≠ e → ∃ p q, destroyEv g.mg st.m e = p ++ (abortEv g.mg st.m c ++ destroyEv g.mg st.m c) ++ q := by
    intro e hu hne
    obtain ⟨p, q, h1, h2⟩ := destroyEv_infix (g := g) h.wf h.ti hu
    obtain ⟨p', hp'⟩ := h2 hne
    exact ⟨p', q, by rw [h1, hp']; simp only [List.append_assoc]⟩
  refine ⟨fun hu hne => ?_, fun re c0 hre hc0 hk hu => ?_⟩
  · obtain ⟨p, q, hpq⟩ := inE e hu hne
    exact key _ p q hpq
  · obtain ⟨l1, l2, hl⟩ := List.append_of_mem hc0
    have hK : kidsEv g.mg st.m re.kids =
        kidsEv g.mg st.m l1 ++ (abortEv g.mg st.m c0 ++ destroyEv g.mg st.m c0) ++ kidsEv g.mg st.m l2 := by
      rw [hl]; unfold kidsEv; simp [hk]
    by_cases hc : c = c0
    · subst hc; exact key _ _ _ hK
    · obtain ⟨p, q, hpq⟩ := inE c0 hu hc
      exact key _ (kidsEv g.mg st.m l1 ++ abortEv g.mg st.m c0 ++ p) (q ++ kidsEv g.mg st.m l2)
        (by rw [hK, hpq]; simp only [List.append_assoc])

/-! ### Root effects -/

/-- Replacing one record by another of the same template, not less destroyed. -/
theorem rec_mono {a b : MS V X R} {x : Nat} {r r' : ER V X} (hr : a.effs x = some r) (hb : b.effs = oset a.effs x r')
    (hn : b.next = a.next) (ht : r'.t = r.t) (hd : r.dead = true → r'.dead = true) : Mono a b := by
  refine ⟨Nat.le_of_eq hn.symm, fun y q hq => ?_⟩
  by_cases hy : y = x
  · subst hy; rw [hr] at hq; cases hq; exact ⟨r', by simp [hb, oset], ht, hd⟩
  · exact ⟨q, by simp [hb, oset, hy, hq], rfl, id⟩

theorem rec_kd {a b : MS V X R} {x : Nat} {r r' : ER V X} (hr : a.effs x = some r) (hb : b.effs = oset a.effs x r')
    (c : Nat) (hd : c = x → r'.dead = r.dead) : Kd a b c := by
  intro q hq
  by_cases hy : c = x
  · rw [hy, hr] at hq; cases hq; exact ⟨r', by simp [hb, oset, hy], hd hy⟩
  · exact ⟨q, by simp [hb, oset, hy, hq], rfl⟩

theorem startRun_mk (g : MG V X R) (e : Nat) (a : MS V X R) (c : Nat) : Mono a (startRun g e a) ∧ Kd a (startRun g e a) c := by
  have h1 := abortE_e1 g .rerun e a
  unfold startRun; dsimp only; split
  · rename_i r hr; exact ⟨h1.mono.trans (rec_mono hr rfl rfl rfl id), (h1.kd c).trans ((by refine rec_kd hr rfl c ?_; exact fun _ => rfl))⟩
  · exact ⟨h1.mono, h1.kd c⟩

theorem attach_mk (p : Option Nat) (x : Nat) (a : MS V X R) (c : Nat) : Mono a (attach p x a) ∧ Kd a (attach p x a) c := by
  unfold attach; split
  · split
    · rename_i r hr; exact ⟨rec_mono hr rfl rfl rfl id, (by refine rec_kd hr rfl c ?_; exact fun _ => rfl)⟩
    · exact ⟨Mono.refl _, Kd.refl _ _⟩
  · exact ⟨Mono.refl _, Kd.refl _ _⟩

theorem detach_mk (x : Nat) (a : MS V X R) (c : Nat) : Mono a (detach x a) ∧ Kd a (detach x a) c := by
  unfold detach; split
  · rename_i r hr; exact ⟨rec_mono hr rfl rfl rfl id, (by refine rec_kd hr rfl c ?_; exact fun _ => rfl)⟩
  · exact ⟨Mono.refl _, Kd.refl _ _⟩

theorem kill_mk (e : Nat) (a : MS V X R) (c : Nat) : Mono a (kill e a) ∧ (e ≠ c → Kd a (kill e a) c) := by
  unfold kill; split
  · rename_i r hr; exact ⟨rec_mono hr rfl rfl rfl (fun _ => rfl), fun h => rec_kd hr rfl c (fun h' => absurd h'.symm h)⟩
  · exact ⟨Mono.refl _, fun _ => Kd.refl _ _⟩

theorem createP_mk {a : MS V X R} (hw : WF a) (p : Option Nat) (t c : Nat) : Mono a (createP p t a) ∧ Kd a (createP p t a) c := by
  refine ⟨(createP_mono hw p t).1, fun r hr => ⟨r, ?_, rfl⟩⟩
  have := hw.lt hr
  simp [createP, oset, show c ≠ a.next by omega, hr]

/-- `c` is a root effect that is not destroyed. -/
def LiveR (g : OG V X R) (c : Nat) (st : MS V X R) : Prop := ∃ r, st.effs c = some r ∧ r.dead = false ∧ g.kind r.t = .root

/-- No derived owns `c`: [[OwnedEffects]] has only effects that are not roots (step 3 of sec-createeffect). -/
def OwnOk (g : OG V X R) (st : OS V X R) : Prop :=
  ∀ k c, c ∈ st.owned k → ∃ r, st.m.effs c = some r ∧ g.kind r.t ≠ .root

theorem root_stable (c : Nat) : Stable g (fun st => LiveR g c st.m ∧ OwnOk g st) (fun _ => True) (fun x => x ≠ c) := by
  have ow : ∀ {a b : OS V X R}, OwnOk g a → a.owned = b.owned → Mono a.m b.m → OwnOk g b := by
    intro a b h ho hm k x hx
    obtain ⟨r, h1, h2⟩ := h k x (by rw [ho]; exact hx)
    obtain ⟨r', h3, h4, _⟩ := hm.2 x r h1
    exact ⟨r', h3, by rw [h4]; exact h2⟩
  have lr : ∀ {a b : MS V X R}, LiveR g c a → Mono a b → Kd a b c → LiveR g c b := by
    rintro a b ⟨r, h1, h2, h3⟩ hm hk
    obtain ⟨r1, k1, k2, _⟩ := hm.2 c r h1
    obtain ⟨r2, k3, k4⟩ := hk r h1
    rw [k1] at k3; cases k3
    exact ⟨r1, k1, k4.trans h2, by rw [k2]; exact h3⟩
  have e1 : ∀ {a b : OS V X R}, LiveR g c a.m ∧ OwnOk g a → E1 a.m b.m → a.owned = b.owned → LiveR g c b.m ∧ OwnOk g b :=
    fun h he ho => ⟨lr h.1 he.mono (he.kd c), ow h.2 ho he.mono⟩
  constructor
  case q => intro st m' hq h; exact e1 (b := { st with m := m' }) h hq.e1 rfl
  case exc => intro st h; exact e1 (b := st.up raise) h (raise_e1 _) rfl
  case clear => intro st e h; exact e1 (b := st.up (clearKids e)) h (clearKids_e1 _ _) rfl
  case attach =>
    intro st p x h
    have := attach_mk p x st.m c
    exact ⟨lr h.1 this.1 this.2, ow (b := st.up (attach p x)) h.2 rfl this.1⟩
  case detach =>
    intro st x h
    have := detach_mk x st.m c
    exact ⟨lr h.1 this.1 this.2, ow (b := st.up (detach x)) h.2 rfl this.1⟩
  case abort => intro st x h; exact e1 (b := st.up (abortE g.mg .destroy x)) h (abortE_e1 _ _ _ _) rfl
  case tear => intro st e _ h; exact e1 h (tearO_e1 g e st) (tearO_owned g e st).symm
  case start =>
    intro st e _ h _ _
    obtain ⟨h1, h2⟩ := e1 h (tearO_e1 g e st) (tearO_owned g e st).symm
    have := startRun_mk g.mg e (tearO g e st).m c
    exact ⟨lr h1 this.1 this.2, ow (b := (tearO g e st).up (startRun g.mg e)) h2 rfl this.1⟩
  case kill =>
    intro st e he h _
    obtain ⟨h1, h2⟩ := e1 h (tearO_e1 g e st) (tearO_owned g e st).symm
    obtain ⟨h3, h4⟩ := e1 (b := (tearO g e st).up (unlink e)) ⟨h1, h2⟩ (unlink_e1 _ _) rfl
    have := kill_mk e (unlink e (tearO g e st).m) c
    exact ⟨lr h3 this.1 (this.2 he), ow (b := (tearO g e st).up (markDead e)) h4 rfl this.1⟩
  case commit => intro st v h; exact e1 h (commitO_e1 g v st) (commitO_owned (g := g) v st).symm
  case sig => intro st h; exact e1 (b := st.up markReq) h (markReq_e1 _) rfl
  case abrupt => intro st h; exact e1 (b := st.up abruptR) h (abruptR_e1 _) rfl
  case user =>
    intro st p t hw _ h
    exact ⟨lr h.1 (createP_mk hw p t c).1 (createP_mk hw p t c).2, ow (b := st.up (createP p t)) h.2 rfl (createP_mk hw p t c).1⟩
  case sync =>
    intro st p t hw _ h
    have hm := (createP_mk hw p t c).1.trans (startRun_mk g.mg st.m.next (createP p t st.m) c).1
    exact ⟨lr h.1 hm ((createP_mk hw p t c).2.trans (startRun_mk g.mg _ _ c).2), ow (b := st.up (fun m => startRun g.mg st.m.next (createP p t m))) h.2 rfl hm⟩
  case ownNil =>
    intro st k h
    refine ⟨h.1, fun k' x hx => ?_⟩
    simp only [fset] at hx
    split at hx
    · cases hx
    · exact h.2 k' x hx
  case ownAdd =>
    intro st k x r hr hk h
    refine ⟨h.1, fun k' y hy => ?_⟩
    simp only [fset] at hy
    split at hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact h.2 k y hy
      · simp at hy; subst hy; exact ⟨r, hr, hk⟩
    · exact h.2 k' y hy
  case dirtyS => intros; trivial
  case nonrootD =>
    rintro st x r ⟨⟨q, h1, _, h2⟩, _⟩ hr hk rfl
    rw [h1] at hr; cases hr; exact hk h2
  case ownedD =>
    rintro st k x ⟨⟨q, h1, _, h2⟩, h3⟩ hx rfl
    obtain ⟨r, h4, h5⟩ := h3 k x hx
    rw [h1] at h4; cases h4; exact h5 h2
  case newD =>
    rintro st hw ⟨⟨q, h1, _⟩, _⟩ h
    have := hw.lt h1; omega

theorem ownOk_reach {st : OS V X R} (h : OReach g st) : OwnOk g st := by
  -- the same elementary steps, without a root effect to follow
  have hS : Stable g (OwnOk g) (fun _ => True) (fun _ => True) := by
    have ow : ∀ {a b : OS V X R}, OwnOk g a → a.owned = b.owned → Mono a.m b.m → OwnOk g b := by
      intro a b h ho hm k x hx
      obtain ⟨r, h1, h2⟩ := h k x (by rw [ho]; exact hx)
      obtain ⟨r', h3, h4, _⟩ := hm.2 x r h1
      exact ⟨r', h3, by rw [h4]; exact h2⟩
    constructor
    case q => intro st m' hq h; exact ow (b := { st with m := m' }) h rfl hq.e1.mono
    case exc => intro st h; exact ow (b := st.up raise) h rfl (raise_e1 _).mono
    case clear => intro st e h; exact ow (b := st.up (clearKids e)) h rfl (clearKids_e1 _ _).mono
    case attach => intro st p x h; exact ow (b := st.up (attach p x)) h rfl (attach_mk p x st.m 0).1
    case detach => intro st x h; exact ow (b := st.up (detach x)) h rfl (detach_mk x st.m 0).1
    case abort => intro st x h; exact ow (b := st.up (abortE g.mg .destroy x)) h rfl (abortE_e1 _ _ _ _).mono
    case tear => intro st e _ h; exact ow h (tearO_owned g e st).symm (tearO_e1 g e st).mono
    case start =>
      intro st e _ h _ _
      exact ow (b := (tearO g e st).up (startRun g.mg e)) h (tearO_owned g e st).symm ((tearO_e1 g e st).mono.trans (startRun_mk g.mg e _ 0).1)
    case kill =>
      intro st e _ h _
      exact ow (b := (tearO g e st).up (markDead e)) h (tearO_owned g e st).symm
        ((tearO_e1 g e st).mono.trans ((unlink_e1 e _).mono.trans (kill_mk e _ 0).1))
    case commit => intro st v h; exact ow h (commitO_owned (g := g) v st).symm (commitO_e1 g v st).mono
    case sig => intro st h; exact ow (b := st.up markReq) h rfl (markReq_e1 _).mono
    case abrupt => intro st h; exact ow (b := st.up abruptR) h rfl (abruptR_e1 _).mono
    case user => intro st p t hw _ h; exact ow (b := st.up (createP p t)) h rfl (createP_mono hw p t).1
    case sync =>
      intro st p t hw _ h
      exact ow (b := st.up (fun m => startRun g.mg st.m.next (createP p t m))) h rfl ((createP_mono hw p t).1.trans (startRun_mk g.mg _ _ 0).1)
    case ownNil =>
      intro st k h k' x hx
      simp only [fset] at hx
      split at hx
      · cases hx
      · exact h k' x hx
    case ownAdd =>
      intro st k x r hr hk h k' y hy
      simp only [fset] at hy
      split at hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact h k y hy
        · simp at hy; subst hy; exact ⟨r, hr, hk⟩
      · exact h k' y hy
    all_goals intros; trivial
  refine oreach_inv hS (fun st h k x hx => ?_) (fun _ k x hx => by cases hx) h
  obtain ⟨r, h1, h2⟩ := h k x hx
  exact ⟨r, by show (settle st.m).effs x = _; rw [(settle_ev _).2.1]; exact h1, h2⟩

/-- **A root effect is not destroyed with its creator** (req reactivity.effect.root-independent): from every
  reachable state, whatever operations follow (writes, reads, flushes that re-run the effect that
  created it, evaluations again of the derived that created it, the destruction of any other effect), a
  root effect that is not destroyed stays so, unless one of the operations destroys that root effect
  itself. -/
theorem root_not_destroyed {st : OS V X R} (h : OReach g st) {c : Nat} (hc : LiveR g c st.m) :
    ∀ ops : List (Nat × TopOp V), (∀ f n, (f, TopOp.destroy c n) ∉ ops) →
      LiveR g c (ops.foldl (fun s op => runOp g op.1 op.2 s) st).m := by
  intro ops
  induction ops generalizing st with
  | nil => exact fun _ => hc
  | cons op ops ih =>
    intro hn
    obtain ⟨f, op⟩ := op
    have r := runOp_inv (root_stable (g := g) c)
      (fun st h => ⟨by obtain ⟨r, h1, h2⟩ := h.1; exact ⟨r, by show (settle st.m).effs c = _; rw [(settle_ev _).2.1]; exact h1, h2⟩,
        fun k x hx => by obtain ⟨r, h1, h2⟩ := h.2 k x hx; exact ⟨r, by show (settle st.m).effs x = _; rw [(settle_ev _).2.1]; exact h1, h2⟩⟩)
      f op st (oreach_wf h) ⟨hc, ownOk_reach h⟩ (fun e n he hec => hn f n (by subst he; subst hec; simp))
    exact ih (.step f op h) r.2.2.1 (fun f' n hm => hn f' n (List.mem_cons_of_mem _ hm))

/-- **The effects of a root effect are left alone by the destruction of its creator**
  (req reactivity.effect.root-independent): let `r` be a root effect and `e` an effect that is not in the
  subtree of `r` (its creator, an ancestor of its creator, an effect that a derived owns). DestroyEffect of
  `e` leaves the record of every effect below `r` as it was (not destroyed, with its dependencies and its
  teardown), and calls no teardown of `r` or of an effect below it; nor does the destruction of the children
  of `e`, when `e` re-runs. -/
theorem root_subtree_untouched (hg : g.Std) {st : OS V X R} (h : Ok st) (hx : st.m.exc = false) {r e x : Nat} {re : ER V X}
    (hk : isRootB g.mg st.m r = true) (he : st.m.effs e = some re) (hne : ¬ Desc st.m r e) (hd : Desc st.m r x) :
    MEv.teardown x ∉ destroyEv g.mg st.m e ∧ (re.dead = false → MEv.teardown x ∉ kidsEv g.mg st.m re.kids) ∧
    ∃ N, ∀ n, N ≤ n → (goO g n (.destroyE e) st).m.ev = st.m.ev ++ destroyEv g.mg st.m e ∧
      (x ≠ r → (goO g n (.destroyE e) st).m.effs x = st.m.effs x) := by
  obtain ⟨h1, h2⟩ := root_apart h.wf h.ti hk hne x hd
  refine ⟨fun hm => h2 ((mem_destroy h.wf h.ti e x).mp hm).1, fun hde hm => ?_, ?_⟩
  · obtain ⟨c, hc, hkc, hu, _⟩ := (mem_kidsEv h.wf h.ti _ x).mp hm
    exact h2 (.kid he hde hc hkc hu)
  · obtain ⟨N, hN⟩ := destroy_events hg h hx he
    refine ⟨N, fun n hn => ⟨(hN n hn).2.1, fun hxr => (hN n hn).2.2 x (h1 hxr) (fun rx hrx hm => ?_)⟩⟩
    exact hne (Desc.trans' hd (.kid hrx hm (.self _)))

end SvelteReactivity.Pkg07Reactivity03
