/-
  Annex D.1, package 07-reactivity-05: abort signals in every history of operations (sec-reactivity-abort-runs), and the
  reads of teardown functions (reactivity.get.teardown-untracked).

  Clause references: those of `Pkg07Reactivity05Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity05Go

namespace SvelteReactivity.Pkg07Reactivity05

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V}

/-! ### Every history keeps the invariant -/

theorem init_inv (cf : Cfg V) : Inv (init cf) := by
  constructor
  · refine ⟨by simp [view, init], by simp [view, init], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; cases hk
    · intro k hk; cases hk
    · intro r hr; cases hr
    · intro r x s hr; cases hr
    · rintro s ⟨_, h⟩; cases h
    · intro k hk; cases hk
    · intro x s h; cases x <;> cases h
    · intro r x s r' x' s' h; cases h
    · intro r x s h; cases h
    · intro k hk; cases hk
    · intro k hk; cases hk
    · intro s; constructor
      · intro h; cases h
      · rintro ⟨_, h⟩; cases h
    · rintro s ⟨pre, d, post, r, h, _⟩; have h : ([] : List (Ev V)) = _ := h
      cases pre <;> cases h
    · intro pre ev post h; have h : ([] : List (Ev V)) = _ := h
      cases pre <;> cases h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e h; cases h
    · intro e h; cases h
    · intro k hk; cases hk
    · intro e _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro k hk; cases hk
    · intro d _; exact ⟨rfl, rfl, rfl⟩

theorem pause_eff (x : Nat) (b : Bool) (st : St V) (e : Nat) : ∃ i, (pause x b st).effs e = { st.effs e with inert := i } := by
  unfold pause; dsimp only; split
  · exact ⟨b, rfl⟩
  · exact ⟨(st.effs e).inert, rfl⟩

theorem pause_inv {st : St V} (h : Inv st) (x : Nat) (b : Bool) : Inv (pause x b st) := by
  constructor
  · rw [show view (pause x b st) = view st from view_ext rfl rfl rfl rfl (fun y => by
      cases y with
      | der d => rfl
      | eff e => obtain ⟨i, hi⟩ := pause_eff x b st e; simp only [St.ctlOf, hi]) (fun _ => rfl) rfl]
    exact h.s
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.e
    refine ⟨?_, ?_, ?_, ?_, h5, h6⟩
    · intro e; obtain ⟨i, hi⟩ := pause_eff x b st e; rw [hi]; exact h1 e
    · intro e; obtain ⟨i, hi⟩ := pause_eff x b st e; rw [hi]; exact h2 e
    · intro k hk e he; obtain ⟨i, hi⟩ := pause_eff x b st e; rw [hi]; exact h3 k hk e he
    · intro e he; obtain ⟨i, hi⟩ := pause_eff x b st e; rw [hi]; exact h4 e he

/-- Between operations no run is in progress, and the invariant holds. -/
def Rest (st : St V) : Prop := Inv st ∧ st.runs = []

theorem step_rest (n : Nat) (o : Op V) {st : St V} (h : Rest st) : Rest (step cf n o st) := by
  obtain ⟨hi, hr⟩ := h
  cases o with
  | handler p =>
    have h1 := (go_did cf n).did (.exec .top p) st hi (.none rfl _)
    exact ⟨mic_inv (cf := cf) (fl := true) (.emit _ rfl) (h1.steps.inv hi), (go_silent rfl st).trans hr⟩
  | flush =>
    have h1 := (go_did cf n).did .flush st hi hr
    have i1 := h1.steps.inv hi
    refine ⟨mic_inv (cf := cf) (fl := true) (.emit _ rfl) (mic_inv (cf := cf) (fl := true) (.flow rfl (Ben.views _ _ _)) i1), (go_silent rfl st).trans hr⟩
  | pause e b => exact ⟨pause_inv hi e b, hr⟩

theorem steps_rest (n : Nat) (ops : List (Op V)) {st : St V} (h : Rest st) : Rest (steps cf n ops st) := by
  induction ops generalizing st with
  | nil => exact h
  | cons o ops ih => exact ih (step_rest n o h)

theorem history_rest (n : Nat) (ops : List (Op V)) : Rest (steps cf n ops (init cf)) := steps_rest n ops ⟨init_inv cf, rfl⟩

/-- Whatever operation is performed in a state of the machine, the invariant holds after it. -/
theorem go_inv (n : Nat) {t : Task V} {st : St V} (hi : Inv st) (hp : Pre t st) : Inv (go cf n t st).1 :=
  ((go_did cf n).did t st hi hp).steps.inv hi

/-! ### reactivity.abort.same-run -/

/-- `getAbortSignal()` in the function of a reaction returns a signal, which the log records for the run. -/
theorem signal_returns (n : Nat) (c : Ctx) (k : Except (Err V) Nat → Prog V) {st : St V} (hc : c.ar.isSome = true) {F : Run} {rest : List Run}
    (hr : st.runs = F :: rest) : ∃ s st', go cf (n + 1) (.exec c (.signal k)) st = go cf n (.exec c (k (.ok s))) st' ∧
      st'.log = st.log ++ [.sig F.id F.rx s] := by
  refine ⟨(getSig F rest st).1, (getSig F rest st).2, ?_, ?_⟩
  · show execB cf (go cf n) c (.signal k) st = _
    unfold execB; dsimp only; rw [hr]
    cases h : c.ar with
    | none => rw [h] at hc; cases hc
    | some x => rfl
  · unfold getSig; split
    · rename_i s hs; rw [emit_log]
    · rfl

/-- `signal.aborted` says whether the log has an abort of the signal. -/
theorem aborted_iff {st : St V} (h : Inv st) (s : Nat) : (st.sigs s).aborted = true ↔ Ab st.log s := h.s.flag s

/-- **The same signal, not aborted while the run is current** (reactivity.abort.same-run), for every history. Two calls
  of `getAbortSignal()` in the same run return the same signal, and calls in different runs return different ones. When
  a call returns, its run has not ended and the signal is not aborted. When a signal is aborted, the function of the run
  that got it has returned or thrown. No function of the machine calls `flushSync()`, so a run in which the same
  reaction runs again is not covered. -/
theorem same_run (n : Nat) (ops : List (Op V)) :
    let log := (steps cf n ops (init cf)).log
    (∀ r x s r' x' s', Ev.sig r x s ∈ log → Ev.sig r' x' s' ∈ log → (r = r' ↔ s = s')) ∧
    (∀ pre r x s post, log = pre ++ Ev.sig r x s :: post → Ev.fin r ∉ pre ∧ ¬ Ab pre s) ∧
    (∀ pre s w post, log = pre ++ Ev.abort s w :: post → ∀ r x, Ev.sig r x s ∈ pre → Ev.fin r ∈ pre) := by
  have h := (history_rest (cf := cf) n ops).1.s
  exact ⟨fun r x s r' x' s' a b => (h.uniq r x s r' x' s' a b).1,
    fun pre r x s post hl => ⟨(h.good pre _ post hl).1, (h.good pre _ post hl).2.1⟩,
    fun pre s w post hl => (h.good pre _ post hl).1⟩

/-- The same at every moment, also within a run: the signal of a run that has not ended is not aborted. -/
theorem current_not_aborted {st : St V} (h : Inv st) {r : Nat} {x : Rx} {s : Nat} (hs : Ev.sig r x s ∈ st.log)
    (hf : Ev.fin r ∉ st.log) : (st.sigs s).aborted = false := by
  cases ha : (st.sigs s).aborted with
  | false => rfl
  | true =>
    obtain ⟨r', x', h1, h2⟩ := h.s.abs s ((aborted_iff h s).mp ha)
    rw [(h.s.uniq _ _ _ _ _ _ h1 hs).1.mpr rfl] at h2; exact absurd h2 hf

/-! ### reactivity.abort.rerun -/

/-- **The signal of a run is aborted before the next run of the reaction starts** (reactivity.abort.rerun), for every
  history: at each call of the function of a derived or of an effect, every signal that its earlier runs requested is
  aborted already. No function of the machine calls `flushSync()`, so the earlier runs have ended. -/
theorem rerun_aborts (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} :
    (∀ d r, (steps cf n ops (init cf)).log = pre ++ Ev.eval d r :: post → ∀ r' s, Ev.sig r' (.der d) s ∈ pre → ∃ w, Ev.abort s w ∈ pre) ∧
    (∀ e r w, (steps cf n ops (init cf)).log = pre ++ Ev.start e r w :: post → ∀ r' s, Ev.sig r' (.eff e) s ∈ pre → ∃ w, Ev.abort s w ∈ pre) := by
  have h := (history_rest (cf := cf) n ops).1.s
  exact ⟨fun d r hl => h.good pre _ post hl, fun e r w hl => h.good pre _ post hl⟩

/-! ### reactivity.abort.disconnect -/

/-- **The signals of a disconnected derived are aborted** (reactivity.abort.disconnect), for every history: once the
  operation during which derived `d` was disconnected is over, every signal that `d` had requested before is aborted,
  also that of a run which was in progress. -/
theorem disconnected_aborted (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {d : Nat}
    (hl : (steps cf n ops (init cf)).log = pre ++ Ev.disc d :: post) {r s : Nat} (hs : Ev.sig r (.der d) s ∈ pre) :
    (∃ w, Ev.abort s w ∈ (steps cf n ops (init cf)).log) ∧ ((steps cf n ops (init cf)).sigs s).aborted = true := by
  obtain ⟨h, hr⟩ := history_rest (cf := cf) n ops
  have h1 : Ab (steps cf n ops (init cf)).log s := by
    rcases h.s.cutI s ⟨pre, d, post, r, hl, hs⟩ with h | ⟨k, hk, _⟩
    · exact h
    · rw [show (view (steps cf n ops (init cf))).ks = [] by simp [view, hr]] at hk; cases hk
  exact ⟨h1, (aborted_iff h s).mpr h1⟩

/-- What RemoveReaction leaves of a derived that lost its last reaction, when a completed run had requested signal `s`:
  the abort is recorded immediately before the disconnection, and the derived is `dirty`. -/
theorem disconnect_state {st : St V} {k s : Nat} (hc : (st.ders k).ctl = some s) :
    let st' := disconnect k (cutRun k (abortIf (.der k) (.disc k) (staleIf k st)))
    st'.log = st.log ++ [.abort s (.disc k), .disc k] ∧ (st'.sigs s).aborted = true ∧
      (st'.ders k).ctl = none ∧ (st'.ders k).conn = false ∧ (st'.ders k).stale = true ∧ (st'.ders k).clean = false := by
  have h1 : staleIf k st = setStale k st := by unfold staleIf; rw [hc]; rfl
  have h2 : (staleIf k st).ctlOf (.der k) = some s := by rw [h1]; simp [St.ctlOf, setStale, St.setD, hc]
  have h3 : abortIf (.der k) (.disc k) (staleIf k st) = abortCtl (.der k) s (.disc k) (staleIf k st) := by
    unfold abortIf; rw [h2]
  dsimp only; rw [h3, h1]
  simp [disconnect, cutRun, abortCtl, setStale, St.setD, St.emit]

/-- **At the disconnection itself** (reactivity.abort.disconnect): when derived `k` is disconnected, every signal that it
  has requested is aborted before, except that of a run of `k` in progress. That run is noted (`cut`), and its signal is
  aborted when it ends (`lateD`, `disconnected_aborted`). -/
theorem disconnect_now (cf : Cfg V) {st : St V} (hi : Inv st) (k : Nat) {r s : Nat} (hs : Ev.sig r (.der k) s ∈ st.log) :
    let st' := disconnect k (cutRun k (abortIf (.der k) (.disc k) (staleIf k st)))
    (∃ w, Ev.abort s w ∈ st'.log) ∨ ∃ F, F ∈ st'.runs ∧ F.id = r ∧ F.rx = .der k ∧ F.ctl = some s ∧ r ∈ st'.cut := by
  dsimp only
  have h1 : Did cf false nex st (staleIf k st) := did_staleIf k hi
  have i1 := h1.steps.inv hi
  have hs1 := h1.steps.ext.mem hs
  have h2 := did_abortIf (cf := cf) (fl := false) (.der k) (.disc k) rfl i1 (staleIf_redo k st)
  have x3 : Ext (abortIf (.der k) (.disc k) (staleIf k st)) (disconnect k (cutRun k (abortIf (.der k) (.disc k) (staleIf k st)))) := ⟨[.disc k], rfl⟩
  rcases i1.s.cov r (.der k) s hs1 with ⟨w, h⟩ | ⟨j, hj, hid, hc⟩ | h
  · exact .inl ⟨w, x3.mem (h2.steps.ext.mem h)⟩
  · refine .inr ?_
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hj
    have hc' : F.ctl = some s := hc
    have hid' : F.id = r := hid
    have hx : F.rx = .der k := by
      have := i1.s.uniq _ _ _ _ _ _ (i1.s.fctl F.key hj s hc).1 hs1
      exact this.2 hid
    have hF' : F ∈ (abortIf (.der k) (.disc k) (staleIf k st)).runs := by rw [abortIf_runs]; exact hF
    refine ⟨F, hF', hid', hx, hc', List.mem_append_left _ (List.mem_map.mpr ⟨F, List.mem_filter.mpr ⟨hF', ?_⟩, hid'⟩)⟩
    simp [hx, hc']
  · refine .inl ⟨.disc k, x3.mem ?_⟩
    have h' : (staleIf k st).ctlOf (.der k) = some s := h
    unfold abortIf; rw [h']; dsimp only; rw [abortCtl_log]; simp

/-- The derived is `dirty` until it is evaluated (or until a read emits `derived_inert`). -/
theorem mic_stale {fl : Bool} {a b : St V} (m : Mic cf fl a b) (d : Nat) (h : (a.ders d).stale = true ∧ (a.ders d).clean = false) :
    ((b.ders d).stale = true ∧ (b.ders d).clean = false) ∨ Ev.evald d ∈ b.log ∧ New a b (.evald d) ∨ New a b (.inert d) := by
  have F : ∀ {k : Nat} {r : DR V} {x : St V}, x.ders = fset a.ders k r → (k = d → r.stale = true ∧ r.clean = false) →
      (x.ders d).stale = true ∧ (x.ders d).clean = false := by
    intro k r x hx hr; rw [hx]; by_cases hk : d = k
    · subst hk; simpa using hr rfl
    · rw [fset_ne _ _ hk]; exact h
  have B : ∀ {x : St V}, (x.ders d).stale = (a.ders d).stale → ((x.ders d).clean = true → (a.ders d).clean = true) →
      (x.ders d).stale = true ∧ (x.ders d).clean = false := by
    intro x h1 h2; refine ⟨h1.trans h.1, ?_⟩
    cases hx : (x.ders d).clean with
    | false => rfl
    | true => rw [h2 hx] at h; cases h.2
  cases m with
  | ben g => exact .inl (B (g.stale d) (g.clean d))
  | flow _ g => exact .inl (B (g.stale d) (g.clean d))
  | setSrc td i v => refine .inl ⟨h.1, ?_⟩; show ((a.ders d).clean && _) = false; rw [h.2]; rfl
  | callD k g =>
    obtain ⟨F', rest, hr, _⟩ := g; unfold callD; rw [hr]
    exact .inl (F (k := k) rfl (fun hk => by subst hk; exact h))
  | getSig F rest => unfold getSig; split <;> exact .inl h
  | finish g => obtain ⟨F, rest, hr, _⟩ := g; unfold finish; rw [hr]; exact .inl h
  | popD k g =>
    obtain ⟨F', rest, hr, _⟩ := g; unfold popD; rw [hr]
    exact .inl (F (k := k) rfl (fun hk => by subst hk; exact h))
  | popE e td r g => obtain ⟨F, rest, hr, _⟩ := g; unfold popE; rw [hr]; exact .inl h
  | abortCtl x s w =>
    cases x with
    | eff e => exact .inl h
    | der k => exact .inl (F (k := k) rfl (fun hk => by subst hk; exact h))
  | storeD k r =>
    by_cases hk : k = d
    · subst hk
      have h1 : (storeD cf k r a).log = a.log ++ [.evald k] := by unfold storeD; rw [emit_log, setVal_log]
      exact .inr (.inl ⟨(New.one h1).log, .one h1⟩)
    · refine .inl ?_; unfold storeD setVal; dsimp only
      split <;> exact F (k := k) rfl (fun h => absurd h hk)
  | inertD k =>
    by_cases hk : k = d
    · subst hk; exact .inr (.inr (.one rfl))
    · exact .inl (F (k := k) rfl (fun h => absurd h hk))
  | setClean k => exact .inl (F (k := k) rfl (fun hk => by subst hk; exact ⟨h.1, by simp [h.1]⟩))
  | setStale k => exact .inl (F (k := k) rfl (fun _ => ⟨rfl, rfl⟩))
  | disc k _ => exact .inl (F (k := k) rfl (fun hk => by subst hk; exact ⟨h.1, by show (_ && !(a.ders k).stale && _) = false; simp [h.1]⟩))
  | _ => exact .inl h

theorem steps_stale {fl : Bool} {a b : St V} (h : Steps cf fl a b) (d : Nat) (hs : (a.ders d).stale = true ∧ (a.ders d).clean = false) :
    ((b.ders d).stale = true ∧ (b.ders d).clean = false) ∨ New a b (.evald d) ∨ New a b (.inert d) := by
  induction h with
  | refl => exact .inl hs
  | snoc hh m ih =>
    have x := (Mic.one m).ext
    rcases ih with h | h | h
    · rcases mic_stale m d h with h | h | h
      · exact .inl h
      · exact .inr (.inl (h.2.left hh.ext))
      · exact .inr (.inr (h.left hh.ext))
    · exact .inr (.inl (h.right x))
    · exact .inr (.inr (h.right x))

theorem step_stale (n : Nat) (o : Op V) {st : St V} (h : Rest st) (d : Nat) (hs : (st.ders d).stale = true ∧ (st.ders d).clean = false) :
    (((step cf n o st).ders d).stale = true ∧ ((step cf n o st).ders d).clean = false) ∨
      New st (step cf n o st) (.evald d) ∨ New st (step cf n o st) (.inert d) := by
  cases o with
  | handler p =>
    have h1 := (go_did cf n).did (.exec .top p) st h.1 (.none rfl _)
    exact steps_stale (h1.steps.trans (Mic.one (.emit (.out _) rfl)).up) d hs
  | flush =>
    have h1 := (go_did cf n).did .flush st h.1 h.2
    exact steps_stale ((h1.steps.trans (Mic.one (.flow rfl (Ben.views _ _ _)))).trans (Mic.one (.emit (.out _) rfl))) d hs
  | pause e b => exact .inl hs

theorem step_ext (n : Nat) (o : Op V) {st : St V} (h : Rest st) : Ext st (step cf n o st) := by
  cases o with
  | handler p => exact ((go_did cf n).did (.exec .top p) st h.1 (.none rfl _)).steps.ext.trans ⟨_, rfl⟩
  | flush => exact ((go_did cf n).did .flush st h.1 h.2).steps.ext.trans ⟨_, rfl⟩
  | pause e b => exact .refl _

theorem steps_ext (n : Nat) (ops : List (Op V)) {st : St V} (h : Rest st) : Ext st (steps cf n ops st) := by
  induction ops generalizing st with
  | nil => exact .refl _
  | cons o ops ih => exact (step_ext n o h).trans (ih (step_rest n o h))

/-- After any later operations: the derived is still `dirty`, unless it was evaluated or gave the warning. -/
theorem stays_stale (n : Nat) (ops : List (Op V)) {st : St V} (h : Rest st) (d : Nat)
    (hs : (st.ders d).stale = true ∧ (st.ders d).clean = false) :
    (((steps cf n ops st).ders d).stale = true ∧ ((steps cf n ops st).ders d).clean = false) ∨
      New st (steps cf n ops st) (.evald d) ∨ New st (steps cf n ops st) (.inert d) := by
  induction ops generalizing st with
  | nil => exact .inl hs
  | cons o ops ih =>
    have x := steps_ext (cf := cf) n ops (step_rest (cf := cf) n o h)
    rcases step_stale (cf := cf) n o h d hs with h1 | h1 | h1
    · exact (ih (step_rest n o h) h1).imp id (Or.imp (·.left (step_ext n o h)) (·.left (step_ext n o h)))
    · exact .inr (.inl (h1.right x))
    · exact .inr (.inr (h1.right x))

theorem go_ext (n : Nat) {t : Task V} {st : St V} (hi : Inv st) (hp : Pre t st) : Ext st (go cf n t st).1 :=
  ((go_did cf n).did t st hi hp).steps.ext

/-! The derived is evaluated again after every abort by a disconnection -/

/-- `redo` says that the derived is `dirty`, and it holds after every abort of a signal of `d` that a disconnection of `d`
  caused, until the function of `d` is called again or a read emits `derived_inert`. -/
structure Redo (st : St V) : Prop where
  dirty : ∀ d, (st.ders d).redo = true → (st.ders d).stale = true ∧ (st.ders d).clean = false
  again : ∀ d pre s w post, st.log = pre ++ Ev.abort s w :: post → w.disconnects d →
    (∃ r, Ev.eval d r ∈ post) ∨ Ev.inert d ∈ post ∨ (st.ders d).redo = true

/-- What a change must satisfy to keep `Redo.again`. -/
theorem Redo.next {a b : St V} (h : Redo a)
    (hl : b.log = a.log ∨ ∃ ev, b.log = a.log ++ [ev] ∧ ∀ s w d, ev = .abort s w → w.disconnects d → (b.ders d).redo = true)
    (hr : ∀ d, (a.ders d).redo = true → (b.ders d).redo = true ∨ (∃ r, b.log = a.log ++ [.eval d r]) ∨ b.log = a.log ++ [.inert d]) :
    ∀ d pre s w post, b.log = pre ++ Ev.abort s w :: post → w.disconnects d →
      (∃ r, Ev.eval d r ∈ post) ∨ Ev.inert d ∈ post ∨ (b.ders d).redo = true := by
  intro d pre s w post hs hw
  have old : ∀ post', a.log = pre ++ Ev.abort s w :: post' → (∃ x, post = post' ++ x ∧ b.log = a.log ++ x) →
      (∃ r, Ev.eval d r ∈ post) ∨ Ev.inert d ∈ post ∨ (b.ders d).redo = true := by
    rintro post' h1 ⟨x, rfl, hx⟩
    rcases h.again d pre s w post' h1 hw with ⟨r, g⟩ | g | g
    · exact .inl ⟨r, List.mem_append_left _ g⟩
    · exact .inr (.inl (List.mem_append_left _ g))
    · rcases hr d g with g | ⟨r, g⟩ | g
      · exact .inr (.inr g)
      · have : x = [.eval d r] := List.append_cancel_left (hx.symm.trans g)
        exact .inl ⟨r, by rw [this]; simp⟩
      · have : x = [.inert d] := List.append_cancel_left (hx.symm.trans g)
        exact .inr (.inl (by rw [this]; simp))
  rcases hl with hl | ⟨ev, hl, he⟩
  · exact old post (by rw [← hl]; exact hs) ⟨[], by simp, by simp [hl]⟩
  · rw [hl] at hs
    rcases snoc_split hs with ⟨_, _, rfl⟩ | ⟨post', h1⟩
    · exact .inr (.inr (he s w d rfl hw))
    · refine old post' h1 ⟨[ev], ?_, hl⟩
      rw [h1] at hs
      have : pre ++ (Ev.abort s w :: (post' ++ [ev])) = pre ++ (Ev.abort s w :: post) := by simpa using hs
      have := List.append_cancel_left this; cases this; rfl

theorem mic_redo {fl : Bool} {a b : St V} (m : Mic cf fl a b) (h : Redo a) : Redo b := by
  -- the record of one derived changes
  have F : ∀ {k : Nat} {r : DR V} {x : St V}, x.ders = fset a.ders k r → (r.redo = true → r.stale = true ∧ r.clean = false) →
      ∀ d, (x.ders d).redo = true → (x.ders d).stale = true ∧ (x.ders d).clean = false := by
    intro k r x hx hr d hd; rw [hx] at hd ⊢; by_cases hk : d = k
    · subst hk; simp only [fset_same] at hd ⊢; exact hr hd
    · rw [fset_ne _ _ hk] at hd ⊢; exact h.dirty d hd
  have R : ∀ {k : Nat} {r : DR V} {x : St V}, x.ders = fset a.ders k r → ((a.ders k).redo = true → r.redo = true) →
      ∀ d, (a.ders d).redo = true → (x.ders d).redo = true := by
    intro k r x hx hr d hd; rw [hx]; by_cases hk : d = k
    · subst hk; simpa using hr hd
    · rw [fset_ne _ _ hk]; exact hd
  have E : ∀ {ev : Ev V} {x : St V}, x.log = a.log ++ [ev] → (∀ s w, ev ≠ .abort s w) →
      x.log = a.log ∨ ∃ ev, x.log = a.log ++ [ev] ∧ ∀ s w d, ev = .abort s w → w.disconnects d → (x.ders d).redo = true :=
    fun hx hn => .inr ⟨_, hx, fun s w _ he => absurd he (hn s w)⟩
  -- the deriveds do not change
  have S : ∀ {x : St V}, x.ders = a.ders → (x.log = a.log ∨ ∃ ev, x.log = a.log ++ [ev] ∧ ∀ s w, ev ≠ .abort s w) → Redo x := by
    intro x hx hl
    refine ⟨by rw [hx]; exact h.dirty, h.next ?_ (fun d hd => .inl (by rw [hx]; exact hd))⟩
    rcases hl with hl | ⟨ev, hl, hn⟩
    · exact .inl hl
    · exact E hl hn
  have B : ∀ {x : St V}, Ben a x ∨ Ben { a with coll := x.coll, seen := x.seen } x → Redo x := by
    intro x hx
    have hx' : x.log = a.log ∧ (∀ d, (x.ders d).stale = (a.ders d).stale) ∧ (∀ d, (x.ders d).redo = (a.ders d).redo) ∧
        ∀ d, (x.ders d).clean = true → (a.ders d).clean = true := by
      rcases hx with g | g
      · exact ⟨g.log, g.stale, g.redo, g.clean⟩
      · exact ⟨g.log, g.stale, g.redo, g.clean⟩
    obtain ⟨g1, g2, g3, g4⟩ := hx'
    refine ⟨fun d hd => ?_, h.next (.inl g1) (fun d hd => .inl (by rw [g3]; exact hd))⟩
    rw [g3] at hd; have := h.dirty d hd
    refine ⟨(g2 d).trans this.1, ?_⟩
    cases hc : (x.ders d).clean with
    | false => rfl
    | true => rw [g4 d hc] at this; cases this.2
  cases m with
  | ben g => exact B (.inl g)
  | flow _ g => exact B (.inr g)
  | emit ev hp => exact S rfl (.inr ⟨ev, rfl, fun s w he => by subst he; cases hp⟩)
  | setSrc td i v =>
    refine ⟨fun d hd => ?_, h.next (E rfl (by simp)) (fun d hd => .inl hd)⟩
    have := h.dirty d hd
    exact ⟨this.1, by show ((a.ders d).clean && _) = false; rw [this.2]; rfl⟩
  | newEff => exact S rfl (.inl rfl)
  | pushD d => exact S rfl (.inr ⟨_, rfl, by simp⟩)
  | callD k g =>
    obtain ⟨F', rest, hr, _⟩ := g
    have h1 : (callD k a).ders = fset a.ders k { a.ders k with redo := false } := by unfold callD; rw [hr]; rfl
    have h2 : (callD k a).log = a.log ++ [.eval k F'.id] := by unfold callD; rw [hr]; rfl
    refine ⟨F h1 (fun hc => by cases hc), h.next (E h2 (by simp)) (fun d hd => ?_)⟩
    by_cases hk : d = k
    · subst hk; exact .inr (.inl ⟨_, h2⟩)
    · exact .inl (by rw [h1, fset_ne _ _ hk]; exact hd)
  | pushE e w => exact S rfl (.inr ⟨_, rfl, by simp⟩)
  | getSig F' rest => unfold getSig; split <;> exact S rfl (.inr ⟨_, rfl, by simp⟩)
  | finish g => obtain ⟨F', rest, hr, _⟩ := g; unfold finish; rw [hr]; exact S rfl (.inr ⟨_, rfl, by simp⟩)
  | popRun => exact S rfl (.inl rfl)
  | popD k g =>
    obtain ⟨F', rest, hr, _⟩ := g; unfold popD; rw [hr]
    exact ⟨F (k := k) rfl (h.dirty k), h.next (.inl rfl) (fun d hd => .inl (R (k := k) rfl (by exact id) d hd))⟩
  | popE e td r g => obtain ⟨F', rest, hr, _⟩ := g; unfold popE; rw [hr]; exact S rfl (.inl rfl)
  | commitE => exact S rfl (.inl rfl)
  | abortCtl x s w _ _ hd =>
    cases x with
    | eff e => exact ⟨h.dirty, h.next (.inr ⟨_, rfl, fun s w d he hw => by cases he; exact hd d hw⟩) (fun d hd => .inl hd)⟩
    | der k =>
      refine ⟨F (k := k) rfl (h.dirty k), h.next (.inr ⟨_, rfl, fun s w d he hw => ?_⟩) (fun d hd => .inl (R (k := k) rfl (by exact id) d hd))⟩
      cases he; exact R (k := k) rfl (by exact id) d (hd d hw)
  | abortTop s w _ hd => exact ⟨h.dirty, h.next (.inr ⟨_, rfl, fun s w d he hw => by cases he; exact hd d hw⟩) (fun d hd => .inl hd)⟩
  | storeD k r =>
    have h1 : (storeD cf k r a).log = a.log ++ [.evald k] := by unfold storeD; rw [emit_log, setVal_log]
    have h2 : ∃ q : DR V, (storeD cf k r a).ders = fset a.ders k q ∧ q.redo = (a.ders k).redo ∧ q.stale = (a.ders k).redo ∧
        (q.redo = true → q.clean = false) := by
      unfold storeD setVal; dsimp only; split <;> exact ⟨_, rfl, rfl, rfl, fun hq => by
        have : (a.ders k).redo = true := hq
        simp [this]⟩
    obtain ⟨q, h2, h3, h4, h5⟩ := h2
    exact ⟨F h2 (fun hq => ⟨h4.trans (h3.symm.trans hq), h5 hq⟩), h.next (E h1 (by simp)) (fun d hd => .inl (R h2 (fun x => h3.trans x) d hd))⟩
  | inertD k =>
    refine ⟨F (k := k) rfl (fun hc => ?_), h.next (E rfl (by simp)) (fun d hd => ?_)⟩
    · have hc' : (!((a.ders k).conn || (a.ders k).deps.isEmpty) && (a.ders k).redo) = true := hc
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc'
      exact ⟨by show (!((a.ders k).conn || (a.ders k).deps.isEmpty) && (a.ders k).stale) = true; simp only [hc'.1, (h.dirty k hc'.2).1, Bool.not_false, Bool.and_self], hc'.1⟩
    by_cases hk : d = k
    · subst hk; exact .inr (.inr rfl)
    · exact .inl (by show (fset a.ders k _ d).redo = true; rw [fset_ne _ _ hk]; exact hd)
  | setClean k =>
    exact ⟨F (k := k) rfl (fun hq => ⟨(h.dirty k hq).1, by simp [(h.dirty k hq).1]⟩), h.next (E rfl (by simp)) (fun d hd => .inl (R (k := k) rfl (by exact id) d hd))⟩
  | setStale k => exact ⟨F (k := k) rfl (fun _ => ⟨rfl, rfl⟩), h.next (.inl rfl) (fun d hd => .inl (R (k := k) rfl (fun _ => rfl) d hd))⟩
  | disc k _ =>
    refine ⟨F (k := k) rfl (fun hq => ⟨(h.dirty k hq).1, ?_⟩), h.next (E rfl (by simp)) (fun d hd => .inl (R (k := k) rfl (by exact id) d hd))⟩
    show (_ && !(a.ders k).stale && _) = false; simp [(h.dirty k hq).1]
  | untd => exact S rfl (.inl rfl)
  | susp => exact S rfl (.inl rfl)
  | clearDeps => exact S rfl (.inl rfl)
  | kill => exact S rfl (.inl rfl)

theorem Steps.redo {fl : Bool} {a b : St V} (h : Steps cf fl a b) (ha : Redo a) : Redo b := h.keep (fun _ _ => mic_redo) ha

theorem step_redo (n : Nat) (o : Op V) {st : St V} (h : Rest st) (hr : Redo st) : Redo (step cf n o st) := by
  cases o with
  | handler p => exact (((go_did cf n).did (.exec .top p) st h.1 (.none rfl _)).steps.trans (Mic.one (.emit (.out _) rfl)).up).redo hr
  | flush =>
    exact ((((go_did cf n).did .flush st h.1 h.2).steps.trans (Mic.one (.flow rfl (Ben.views _ _ _)))).trans (Mic.one (.emit (.out _) rfl))).redo hr
  | pause e b => exact ⟨hr.dirty, hr.again⟩

theorem history_redo (n : Nat) (ops : List (Op V)) : Redo (steps cf n ops (init cf)) := by
  suffices H : ∀ (ops : List (Op V)) (st : St V), Rest st → Redo st → Redo (steps cf n ops st) from
    H ops _ ⟨init_inv cf, rfl⟩ ⟨fun _ h => (by cases h), fun _ pre _ _ _ h => by
      have h : ([] : List (Ev V)) = _ := h
      cases pre <;> cases h⟩
  intro ops
  induction ops with
  | nil => exact fun _ _ h => h
  | cons o ops ih => exact fun st h1 h2 => ih _ (step_rest n o h1) (step_redo n o h1 h2)

/-- **A derived whose signal a disconnection aborted is evaluated when it is next read** (reactivity.abort.disconnect), for
  every history. Whenever a signal was aborted because derived `d` was disconnected, also during its own run (`cut`),
  the function of `d` has been called since, or a read has emitted `derived_inert`, or `d` is `dirty` at the end, so that
  the next read calls the function (`stale_read`). -/
theorem disconnected_dirty (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {d s : Nat} {w : AWhy} (hw : w = .disc d ∨ w = .cut d)
    (hl : (steps cf n ops (init cf)).log = pre ++ Ev.abort s w :: post) :
    (∃ r, Ev.eval d r ∈ post) ∨ Ev.inert d ∈ post ∨
      (((steps cf n ops (init cf)).ders d).stale = true ∧ ((steps cf n ops (init cf)).ders d).clean = false) := by
  have h := history_redo (cf := cf) n ops
  exact (h.again d pre s w post hl hw).imp id (Or.imp id (h.dirty d))

/-- An evaluation that starts calls the function of the derived, unless destroying the effects that it owns throws. -/
theorem evalD_calls (n : Nat) (c : Ctx) {st : St V} (hi : Inv st) {d : Nat} (hd : d < st.nd) (hev : st.evaluating d = false)
    (ho : c.td = true ∨ (st.ders d).val = none ∨ st.off (st.ders d).owner = false) :
    New st (go cf (n + 1) (.evalD c d) st).1 (.renew d st.nr) ∧
    ((∃ x, (go cf n (.destroyOwned ⟨(st.ders d).owner, none, c.td, false⟩ d) (pushD d st)).2 = .error x ∧
        (go cf (n + 1) (.evalD c d) st).2 = .error x) ∨
      New st (go cf (n + 1) (.evalD c d) st).1 (.eval d st.nr)) := by
  have hp : Inv (pushD d st) := mic_inv (cf := cf) (fl := false) (.pushD d hev hd) hi
  have H := go_did cf n
  have R : ∀ (t : Task V) (s : St V), silent t = true → (go cf n t s).1.runs = s.runs := fun t s h => H.runs.eq t s h
  have hg : (!c.td && (st.ders d).val.isSome && st.off (st.ders d).owner) = false := by
    rcases ho with h | h | h <;> simp [h]
  have h2 := H.d (cf := cf) (fl := false) (ex := nex) (.destroyOwned ⟨(st.ders d).owner, none, c.td, false⟩ d) hp trivial
  have r2 := R (.destroyOwned ⟨(st.ders d).owner, none, c.td, false⟩ d) (pushD d st) rfl
  show New st (evalB cf (go cf n) c d st).1 _ ∧ ((∃ x, _ ∧ (evalB cf (go cf n) c d st).2 = .error x) ∨ New st (evalB cf (go cf n) c d st).1 _)
  have n1 : New st (pushD d st) (.renew d st.nr) := .one rfl
  unfold evalB; dsimp only; rw [hg, hev]; simp only [Bool.false_eq_true, ite_false]
  generalize go cf n (.destroyOwned ⟨(st.ders d).owner, none, c.td, false⟩ d) (pushD d st) = q0 at h2 r2 ⊢
  have i2 := h2.steps.inv hp
  have x2 := h2.steps.ext
  have t2 : q0.1.runs = { id := st.nr, rx := .der d } :: st.runs := r2
  cases hq : q0.2 with
  | error x => dsimp only; exact ⟨n1.right (x2.trans (.of_eq rfl)), .inl ⟨x, rfl, rfl⟩⟩
  | ok o =>
    dsimp only
    -- the state in which the function is called
    have m3 := did_abortIf (cf := cf) (fl := false) (.der d) .rerun trivial i2
    have r3 : (abortIf (.der d) .rerun q0.1).runs = _ := (abortIf_runs _ _ _).trans t2
    have c3 : (abortIf (.der d) .rerun q0.1).ctlOf (.der d) = none := abortIf_ctlOf _ _ _
    have i3 := m3.steps.inv i2
    have x3 := x2.trans m3.steps.ext
    generalize (q0.1.lsOf (q0.1.ctlOf (.der d))) = ls
    generalize abortIf (.der d) .rerun q0.1 = s3 at r3 c3 i3 x3 ⊢
    have r4 := callD_runs (d := d) r3
    have m4 : Did cf false nex s3 (callD d s3) := .mic (.callD d ⟨_, _, r3, rfl, rfl⟩ c3) (fun s w => by unfold callD; rw [r3]; exact log_ne rfl (by simp))
    have n4 : New (pushD d st) (callD d s3) (.eval d st.nr) := (New.one (by unfold callD; rw [r3]; rfl)).left x3
    have i4 := m4.steps.inv i3
    have x4 := x3.trans m4.steps.ext
    generalize callD d s3 = s4 at r4 i4 x4 n4 ⊢
    have h5 := H.d (cf := cf) (fl := false) (ex := nex) (.fire c.td ls) i4 trivial
    have r5 := (R (.fire c.td ls) s4 rfl).trans r4
    have h6 := did_evalTail H c d (st.ders d).owner (st.ders d).fn (h5.steps.inv i4) r5 rfl rfl rfl
    have x6 := h5.steps.ext.trans h6.steps.ext
    exact ⟨n1.right (x4.trans x6), .inr ((n4.right x6).left (.one rfl))⟩

/-- **A disconnected derived whose signal was aborted is evaluated when it is next read** (reactivity.abort.disconnect),
  also if nothing changed: the read starts an evaluation, which calls the function (unless destroying the owned effects
  throws). A derived whose owner is destroyed or inert is not evaluated (reactivity.derived.inert), and one that is being
  evaluated is not either (reactivity.derived.self-reference). -/
theorem stale_read (n : Nat) (c : Ctx) (u : Bool) {st : St V} (hi : Inv st) {d : Nat} (hd : d < st.nd)
    (hs : (st.ders d).stale = true ∧ (st.ders d).clean = false) (hev : st.evaluating d = false)
    (ho : c.td = true ∨ (st.ders d).val = none ∨ st.off (st.ders d).owner = false) :
    New st (go cf (n + 4) (.get c u (.der d)) st).1 (.renew d st.nr) ∧
    (New st (go cf (n + 4) (.get c u (.der d)) st).1 (.eval d st.nr) ∨
      ((st.ders d).owned ≠ [] ∧ ∃ x, (go cf (n + 4) (.get c u (.der d)) st).2 = .error x)) := by
  -- the state in which UpdateDerived is performed
  let s0 := if tracks c u (.der d) st then track (.der d) (st.emit (.get d)) else st.emit (.get d)
  let s1 := if (!(st.ders d).conn && !u && st.connected c.ar) = true then connect d s0 else s0
  have b0 : Did cf false nex (st.emit (.get d)) s0 := by
    show Did cf false nex _ (if _ then _ else _); split
    · exact .ben (.track _ _)
    · exact .refl _
  have e0 : ∀ k, s0.ders k = st.ders k := by
    intro k; show (if _ then _ else _ : St V).ders k = _; split <;> rfl
  have f0 : s0.nd = st.nd ∧ s0.nr = st.nr ∧ s0.effs = st.effs := by
    show (if _ then _ else _ : St V).nd = _ ∧ (if _ then _ else _ : St V).nr = _ ∧ (if _ then _ else _ : St V).effs = _
    split <;> exact ⟨rfl, rfl, rfl⟩
  have g0 : ∀ k, s0.evaluating k = st.evaluating k := by
    intro k; show (if _ then _ else _ : St V).evaluating k = _; split
    · unfold St.evaluating track St.top; dsimp only [St.emit]
      cases st.runs <;> simp [onTop]
    · rfl
  have b1 : Did cf false nex s0 s1 := by
    show Did cf false nex _ (if _ then _ else _); split
    · exact did_connect _ _
    · exact .refl _
  have e1 : ∃ cn, s1.ders d = { st.ders d with conn := cn } := by
    show ∃ cn, (if (!(st.ders d).conn && !u && st.connected c.ar) = true then connect d s0 else s0).ders d = { st.ders d with conn := cn }; split
    · exact ⟨true, by simp [connect, St.setD, St.emit, e0]⟩
    · exact ⟨(st.ders d).conn, by rw [e0]⟩
  have f1 : s1.nd = st.nd ∧ s1.nr = st.nr ∧ s1.effs = st.effs := by
    rw [← f0.1, ← f0.2.1, ← f0.2.2]
    show (if _ then _ else _ : St V).nd = _ ∧ (if _ then _ else _ : St V).nr = _ ∧ (if _ then _ else _ : St V).effs = _
    split <;> exact ⟨rfl, rfl, rfl⟩
  have g1 : s1.evaluating d = false := by
    rw [← hev, ← g0]; show (if _ then _ else _ : St V).evaluating d = _; split <;> rfl
  obtain ⟨cn, e1⟩ := e1
  have hb : Did cf false nex st s1 := ((Did.emit st (.get d) rfl).trans b0).trans b1
  have i1 := hb.steps.inv hi
  have x1 := hb.steps.ext
  have hu : go cf (n + 3) (.update c d) s1 = go cf (n + 2) (.evalD c d) s1 := by
    show updateB (go cf (n + 2)) c d s1 = _
    unfold updateB; rw [ite_eq_right (by rw [f1.1]; omega), ite_eq_right (by rw [e1]; simp [hs.2]), ite_eq_left (by rw [e1]; simp [hs.1])]
  have off1 : s1.off (s1.ders d).owner = st.off (st.ders d).owner := by
    rw [e1]; show s1.off (st.ders d).owner = _; unfold St.off; rw [f1.2.2]
  have key := evalD_calls (cf := cf) (n + 1) c i1 (d := d) (by rw [f1.1]; exact hd) g1 (by rw [off1, e1]; exact ho)
  rw [f1.2.1, ← hu] at key
  have hg : go cf (n + 4) (.get c u (.der d)) st = andThen (go cf (n + 3) (.update c d) s1) (fun _ s =>
      andThen (if ((!(st.ders d).conn && !u && st.connected c.ar) && (st.ders d).val.isSome) = true then go cf (n + 3) (.reconn c d) s else (s, .ok .unit))
        fun _ s => (if tracks c u (.der d) st = true then stampS (.der d) s else s, readVal cf (s.ders d))) := by
    show getB cf (go cf (n + 3)) c u (.der d) st = _
    unfold getB; dsimp only; rw [ite_eq_left hd]
  have hx := (go_did cf (n + 3)).d (cf := cf) (fl := false) (ex := nex) (.update c d) i1 trivial
  rw [hg]
  generalize go cf (n + 3) (.update c d) s1 = q at hx key ⊢
  have hget : Ext q.1 (andThen q (fun _ s =>
      andThen (if ((!(st.ders d).conn && !u && st.connected c.ar) && (st.ders d).val.isSome) = true then go cf (n + 3) (.reconn c d) s else (s, .ok .unit))
        fun _ s => (if tracks c u (.der d) st = true then stampS (.der d) s else s, readVal cf (s.ders d)))).1 := by
    obtain ⟨s, x⟩ := q
    cases x with
    | error x => exact .refl _
    | ok o =>
      change Ext s (andThen (if ((!(st.ders d).conn && !u && st.connected c.ar) && (st.ders d).val.isSome) = true then go cf (n + 3) (.reconn c d) s else (s, .ok .unit)) _).1
      refine (Did.andThen (r := if ((!(st.ders d).conn && !u && st.connected c.ar) && (st.ders d).val.isSome) = true then go cf (n + 3) (.reconn c d) s else (s, .ok .unit))
        (cf := cf) (fl := false) (ex := nex) (hx.steps.inv i1) ?_ (fun _ s2 _ i2 _ => ?_)).steps.ext
      · by_cases hc : ((!(st.ders d).conn && !u && st.connected c.ar) && (st.ders d).val.isSome) = true
        · rw [ite_eq_left hc]; exact (go_did cf (n + 3)).d (.reconn c d) (hx.steps.inv i1) trivial
        · rw [ite_eq_right hc]; exact .refl _
      · split
        · exact .ben (.stamp _ _)
        · exact .refl _
  refine ⟨(key.1.right hget).left x1, key.2.symm.imp (fun h => (h.right hget).left x1) (fun ⟨x, h1, h2⟩ => ⟨fun ho => ?_, x, ?_⟩)⟩
  · have : go cf (n + 1) (.destroyOwned ⟨(s1.ders d).owner, none, c.td, false⟩ d) (pushD d s1) = (pushD d s1, .ok .unit) := by
      have h3 : ((pushD d s1).ders d).owned = [] := by show (s1.ders d).owned = []; rw [e1]; exact ho
      show body cf (go cf n) (.destroyOwned _ d) (pushD d s1) = _
      unfold body; dsimp only; rw [h3]
    rw [this] at h1; cases h1
  · obtain ⟨s, y⟩ := q; have h2 : y = .error x := h2; subst h2; rfl

/-! ### reactivity.abort.derived-owned -/

/-- Why a signal that effect `e` requested may be aborted during an operation other than DestroyEffectChildren and
  SuspendOwnedEffects themselves, with the reason of the abort: RunEffect was performed on `e`; `e` was suspended because
  a derived `d'` was disconnected; `e` ran, and was destroyed during the run; or DestroyEffectChildren was performed on `p`
  for its child `e`. -/
def OtherCause (st st' : St V) (e s : Nat) : Prop :=
  (New st st' (.abort s .rerun) ∧ ∃ w, New st st' (.rerun e w)) ∨ (∃ d', New st st' (.abort s (.susp d' e)) ∧ New st st' (.disc d')) ∨
    (New st st' (.abort s (.late e)) ∧ ∃ r w, New st st' (.start e r w)) ∨
    ∃ p, New st st' (.abort s (.kid p e)) ∧
      (New st st' (.destroying p) ∨ (∃ w, New st st' (.rerun p w)) ∨ New st st' (.susp p) ∨ ∃ x, New st st' (.caught p x))

/-- If the signal of an effect is aborted during an operation, then in that operation the effect ran again, it was
  suspended by the disconnection of a derived, or DestroyEffectChildren was performed on an effect `p` whose child it was: because `p` was destroyed, ran
  again, was suspended, or handled an exception. -/
theorem aborted_why (n : Nat) (t : Task V) {st : St V} (hi : Inv st) (hp : Pre t st) (hf : isFlow t = false) (ht : exOf t = nex) {e s r : Nat}
    (hs : Ev.sig r (.eff e) s ∈ st.log) (ha : (st.sigs s).aborted = false) :
    let st' := (go cf n t st).1
    (st'.sigs s).aborted = false ∨ OtherCause st st' e s := by
  dsimp only
  have h1 := (go_did cf n).d (cf := cf) (fl := false) (ex := nex) t hi hp hf ht
  generalize (go cf n t st).1 = st' at h1 ⊢
  have i1 := h1.steps.inv hi
  cases hx : (st'.sigs s).aborted with
  | false => exact .inl rfl
  | true =>
    refine .inr ?_
    obtain ⟨w, hw⟩ := (aborted_iff i1 s).mp hx
    have hn : New st st' (.abort s w) := by
      obtain ⟨suf, hsuf⟩ := h1.steps.ext
      rw [hsuf] at hw; rcases List.mem_append.mp hw with h | h
      · rw [(aborted_iff hi s).mpr ⟨w, h⟩] at ha; cases ha
      · exact ⟨suf, hsuf, h⟩
    have hs' := h1.steps.ext.mem hs
    obtain ⟨pre, post, hl⟩ := List.append_of_mem hw
    obtain ⟨_, r', x, hr', hnm⟩ := i1.s.good pre _ post hl
    have hx' : x = .eff e := by
      have hr'' : Ev.sig r' x s ∈ st'.log := by rw [hl]; exact List.mem_append_left _ hr'
      have := i1.s.uniq _ _ _ _ _ _ hr'' hs'; exact this.2 (this.1.mpr rfl)
    subst hx'
    rcases h1.caus s w hn with h | h
    · exact h.elim
    cases w with
    | rerun =>
      rcases h with ⟨e', w, r1, h, g⟩ | ⟨d', r1, r2, h, g⟩
      · have := i1.s.uniq _ _ _ _ _ _ g hs'; have := this.2 (this.1.mpr rfl); cases this; exact .inl ⟨hn, w, h⟩
      · have := i1.s.uniq _ _ _ _ _ _ g hs'; have := this.2 (this.1.mpr rfl); cases this
    | disc d' => cases hnm
    | susp d' e' => cases hnm; exact .inr (.inl ⟨d', hn, h⟩)
    | kid p e' => cases hnm; exact .inr (.inr (.inr ⟨p, hn, h⟩))
    | late e' => cases hnm; exact .inr (.inr (.inl ⟨hn, h⟩))
    | cut d' => cases hnm

/-- **A new evaluation of a derived does not abort the signals of the effects that it owns** (reactivity.abort.derived-owned).
  Step 5 of ExecuteDerived, and the whole evaluation, destroy the owned effects without aborting their signals: a signal
  that effect `e` had requested before is aborted meanwhile only if `OtherCause` holds, that is, for another cause: code that
  runs meanwhile runs `e` again, suspends `e` by disconnecting a derived, or destroys the children of a parent of `e`. That `e` is destroyed as
  an owned effect is not among the causes. -/
theorem reevaluation_keeps (n : Nat) (c : Ctx) (d : Nat) {st : St V} (hi : Inv st) {e s r : Nat} (hs : Ev.sig r (.eff e) s ∈ st.log)
    (ha : (st.sigs s).aborted = false) :
    ((((go cf n (.destroyOwned c d) st).1).sigs s).aborted = false ∨ OtherCause st (go cf n (.destroyOwned c d) st).1 e s) ∧
    (d < st.nd → (((go cf n (.evalD c d) st).1).sigs s).aborted = false ∨ OtherCause st (go cf n (.evalD c d) st).1 e s) :=
  ⟨aborted_why n (.destroyOwned c d) hi trivial rfl rfl hs ha, fun hd => aborted_why n (.evalD c d) hi hd rfl rfl hs ha⟩

/-! ### reactivity.get.teardown-untracked -/

/-- **Reads made by a teardown function record no dependencies** (reactivity.get.teardown-untracked), also while a reaction
  is active: RunTeardown leaves the record of every run in progress, with the signals that it has read and their versions,
  as it was, whatever the function reads, directly or in the functions that it calls. The same holds for the call by
  SuspendOwnedEffects, and for the destruction of the effects that a derived owns, which its evaluation performs. -/
theorem teardown_untracked (n : Nat) (c : Ctx) (st : St V) :
    (∀ e, (go cf n (.tear c e) st).1.runs = st.runs) ∧
    (∀ p, (go cf n (.exec (ctxT c) p) st).1.runs = st.runs) ∧
    (∀ p, (go cf n (.exec (ctxS c) p) st).1.runs = st.runs) ∧
    (∀ d, (go cf n (.destroyOwned c d) st).1.runs = st.runs) :=
  ⟨fun _ => go_silent rfl st, fun _ => go_silent rfl st, fun _ => go_silent rfl st, fun _ => go_silent rfl st⟩

/-- The dependencies of a run, once it ends, are its record at that time (step 3 of sec-commitdependencies), so what the
  record does not contain is no dependency. -/
theorem deps_are_reads (d e : Nat) (F : Run) (st : St V) :
    ((commitD d F st).ders d).deps.map (·.sig) = F.acc.map (·.1) ∧ ((commitE e F st).effs e).deps.map (·.sig) = F.acc.map (·.1) := by
  constructor <;> simp [commitD, commitE, St.setD, St.setE, resolve, Function.comp_def]

/-- A read of a source in a teardown function: it changes nothing at all. -/
theorem teardown_read_src (n : Nat) (c : Ctx) (u : Bool) (i : Nat) (st : St V) :
    go cf (n + 1) (.get (ctxT c) u (.src i)) st = (st, .ok (.val ((st.view i).getD (st.sval i)))) := by
  show getB cf (go cf n) (ctxT c) u (.src i) st = _
  simp [getB, tracks, ctxT]

end SvelteReactivity.Pkg07Reactivity05
