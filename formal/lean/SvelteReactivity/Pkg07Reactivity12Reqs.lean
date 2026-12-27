/-
  Annex D.1, package 07-reactivity-12: reactivity.abort.same-run, reactivity.abort.rerun and reactivity.abort.destroy
  (sec-reactivity-abort-runs), for every history of event handlers, flushes, pauses and resumptions in which any function may
  call `flushSync()`, every program, every IsStrictlyEqual and every amount of host resources.

  In a log, `start e r w` and `eval d r` are the call of the function of a reaction as run `r`, `fin r` is the return of
  that function, and `done r x` is the end of run `r` of reaction `x`. Between two operations of a history no run is in
  progress (`runs_end`), so each of these events is there for each run.

  Clause references: those of `Pkg07Reactivity12Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity12Go

namespace SvelteReactivity.Pkg07Reactivity12

open SvelteReactivity

variable {V : Type} {cf : Cfg V}

/-- The state after a history. -/
def hist (cf : Cfg V) (n : Nat) (ops : List (Op V)) : St V := steps cf n ops (init cf)

theorem hist_inv (n : Nat) (ops : List (Op V)) : Inv (view (hist cf n ops)) := (steps_ok n ops _ (init_inv cf)).1.inv

/-- Every event of the log of a history is a good one. -/
theorem hist_good (n : Nat) (ops : List (Op V)) : GoodLog (hist cf n ops).log := (hist_inv n ops).good

/-- The runs that a history starts have ended after each of its operations, also after an exception. -/
theorem runs_end (n : Nat) (ops : List (Op V)) : (hist cf n ops).runs = [] ∧
    (∀ e r w, .start e r w ∈ (hist cf n ops).log → .done r (.eff e) ∈ (hist cf n ops).log) ∧
    (∀ d r, .eval d r ∈ (hist cf n ops).log → .done r (.der d) ∈ (hist cf n ops).log) := by
  have h := (steps_ok (cf := cf) n ops _ (init_inv cf)).2
  have hr : (hist cf n ops).runs = [] := by
    simp only [shape, init, List.map_nil, List.map_eq_nil_iff] at h
    exact h
  have hi := hist_inv (cf := cf) n ops
  have hk : (view (hist cf n ops)).ks = [] := by simp only [view, hr, List.map_nil]
  refine ⟨hr, fun e r w he => ?_, fun d r he => ?_⟩
  · have := hi.se e r w he
    simp only [hk] at this
    exact this.resolve_left (by simp)
  · have := hi.sd d r he
    simp only [hk] at this
    exact this.resolve_left (by simp)

/-- The number of a run identifies it: the call of a function starts a run whose number is greater than those of the runs
  that have started before (`pre` is the log up to the call). So "in the same run" in `same_run` means in the same call
  of the function, and a run that starts while run `r` is in progress has a number greater than `r`. -/
theorem run_new (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {ev : Ev V} (hl : (hist cf n ops).log = pre ++ ev :: post) {r : Nat} {x : Rx}
    (hb : (∃ e w, x = .eff e ∧ ev = .start e r w) ∨ ∃ d, x = .der d ∧ ev = .eval d r) : ∀ r' x', Began pre r' x' → r' < r := by
  have hg := hist_good (cf := cf) n ops _ _ _ hl
  rcases hb with ⟨e, w, -, rfl⟩ | ⟨d, -, rfl⟩
  · exact hg.2.2
  · exact hg.2

/-- A signal is requested in a run that has started, of the same reaction, and whose function has not returned. -/
theorem signal_in_run (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {r s : Nat} {x : Rx}
    (hl : (hist cf n ops).log = pre ++ .sig r x s :: post) : Began pre r x ∧ .fin r ∉ pre :=
  have hg := hist_good (cf := cf) n ops _ _ _ hl
  ⟨hg.2.2.2, hg.2.1⟩

/-- Runs are nested: a run that starts after run `r` (`run_new`), and before the end of `r`, has ended when `r` ends. -/
theorem nested_done (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {r : Nat} {x : Rx} (hl : (hist cf n ops).log = pre ++ .done r x :: post)
    {r' : Nat} {x' : Rx} (hb : Began pre r' x') (hr : r < r') : .done r' x' ∈ pre :=
  (hist_good (cf := cf) n ops _ _ _ hl).2.2.2 r' x' hb hr

/-! ### Same run (reactivity.abort.same-run) -/

/-- reactivity.abort.same-run: two calls of `getAbortSignal()` return the same signal if and only if they are made in the
  same run, whatever runs are nested in it; and a run is one of one reaction. -/
theorem same_run (n : Nat) (ops : List (Op V)) {r r' s s' : Nat} {x x' : Rx} (h : .sig r x s ∈ (hist cf n ops).log)
    (h' : .sig r' x' s' ∈ (hist cf n ops).log) : (s' = s ↔ r' = r) ∧ (r' = r → x' = x) :=
  (hist_inv n ops).uq _ _ _ _ _ _ h h'

/-- reactivity.abort.same-run and the second sentence of reactivity.abort.rerun: at every moment of a history (`pre` is the log
  up to it) at which the function of run `r` has not returned, the signal of the run is not aborted, also when the
  function calls `flushSync()` and the same reaction runs again inside the call, or is destroyed by it. -/
theorem current_not_aborted (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} (hl : (hist cf n ops).log = pre ++ post) {r s : Nat} {x : Rx}
    (hs : .sig r x s ∈ pre) (hr : .fin r ∉ pre) : ¬ Ab pre s := by
  rintro ⟨w, hw⟩
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hw
  have hg : Good p1 (.abort s w) := hist_good (cf := cf) n ops p1 _ (p2 ++ post) (by rw [hl]; simp)
  obtain ⟨-, r', x', h1, h2⟩ := hg
  have := same_run n ops (hl ▸ List.mem_append_left _ hs) (hl ▸ List.mem_append_left post (List.mem_append_left _ h1))
  have hrr : r' = r := this.1.1 rfl
  exact hr (List.mem_append_left _ (hrr ▸ h2))

/-- What a program sees: `signal.aborted` is true if and only if the signal has been aborted. -/
theorem aborted_iff {st : St V} (h : Inv (view st)) (s : Nat) : (st.sigs s).aborted = true ↔ Ab st.log s := h.ab s

/-- reactivity.abort.same-run: `getAbortSignal()` in the function of reaction `x`, whose run is the innermost one, gives the
  program the signal of this run, which the log records, and which is not aborted. -/
theorem signal_returns (n : Nat) (c : Ctx) (k : Except (Err V) Nat → Prog V) (st : St V) (hi : Inv (view st)) {x : Rx} (hx : c.ar = some x)
    {r : Nat} {S : List (Nat × Rx × Bool)} (hr : shape st = (r, x, false) :: S) :
    ∃ s st', go cf (n + 1) (.exec c (.signal k)) st = go cf n (.exec c (k (.ok s))) st' ∧ st'.log = st.log ++ [.sig r x s] ∧
      (st'.sigs s).aborted = false ∧ Inv (view st') ∧ shape st' = shape st := by
  cases hF : st.runs with
  | nil => simp [shape, hF] at hr
  | cons F rest =>
    have hs := hr
    simp only [shape, hF, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hs
    obtain ⟨⟨rfl, rfl, hd⟩, -⟩ := hs
    obtain ⟨ho, hsh⟩ := getSig_step F rest st hF hd hi
    refine ⟨(getSig F rest st).1, (getSig F rest st).2, by simp only [go, body, execB, hx, hF], ?_, ?_, ho.inv, hsh⟩
    · unfold getSig; split <;> rfl
    · cases hc : F.ctl with
      | none => simp [getSig, hc, St.emit]
      | some s =>
        have h1 := (hi.kc (keyOf F) (by simp [view, hF]) s hc).2
        have h2 := (aborted_iff hi s)
        simp only [getSig, hc, St.emit]
        cases h3 : (st.sigs s).aborted with
        | false => rfl
        | true => exact absurd (h2.1 h3) h1

/-- The hypothesis of `signal_returns` in the function of effect `e` and in that of derived `d`: UpdateReaction calls it with
  the reaction as the active one, in a run that is the innermost one. The operations that the function performs keep this
  (`go_step`), also when they run other reactions, or the same one. -/
theorem started_effect (e : Nat) (w : Why) (st : St V) (hi : Inv (view st)) (h1 : (st.effs e).dead = false) (h2 : (st.effs e).tk = false) :
    Inv (view (startE e w st)) ∧ shape (startE e w st) = (st.nr, .eff e, false) :: shape st ∧
    ∃ l, (startE e w st).log = st.log ++ l ++ [.start e st.nr w] := by
  obtain ⟨h3, h4⟩ := startE_ok e w st hi h1 h2
  refine ⟨h3.inv, h4, ?_⟩
  obtain ⟨l, hl⟩ := (abortIf_step (.eff e) .rerun st hi).1.lg
  have hn : (abortIf (.eff e) .rerun st).nr = st.nr := by unfold abortIf; split <;> rfl
  exact ⟨l, by rw [hl, ← hn]; rfl⟩

theorem started_derived (d : Nat) (st : St V) (hi : Inv (view st)) (h1 : d < st.nd) :
    Inv (view (startD d st)) ∧ shape (startD d st) = (st.nr, .der d, false) :: shape st ∧
    ∃ l, (startD d st).log = st.log ++ l ++ [.eval d st.nr] := by
  obtain ⟨h3, h4⟩ := startD_ok d st hi h1
  refine ⟨h3.inv, h4, ?_⟩
  obtain ⟨l, hl⟩ := (abortIf_step (.der d) .rerun st hi).1.lg
  have hn : (abortIf (.der d) .rerun st).nr = st.nr := by unfold abortIf; split <;> rfl
  exact ⟨l, by rw [hl, ← hn]; rfl⟩

/-! ### The next run (reactivity.abort.rerun) -/

/-- reactivity.abort.rerun, for an effect: when its function is called (`pre` is the log up to the call), the signal of each
  of its runs that have ended is aborted. -/
theorem rerun_aborts (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {e r : Nat} {w : Why}
    (hl : (hist cf n ops).log = pre ++ .start e r w :: post) {r' s : Nat} (hs : .sig r' (.eff e) s ∈ pre)
    (hd : .done r' (.eff e) ∈ pre) : Ab pre s :=
  (hist_good (cf := cf) n ops _ _ _ hl).1 r' s hs hd

/-- The same for a derived. -/
theorem reevaluation_aborts (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {d r : Nat}
    (hl : (hist cf n ops).log = pre ++ .eval d r :: post) {r' s : Nat} (hs : .sig r' (.der d) s ∈ pre)
    (hd : .done r' (.der d) ∈ pre) : Ab pre s :=
  (hist_good (cf := cf) n ops _ _ _ hl).1 r' s hs hd

/-- reactivity.abort.rerun, last sentence: when a run of reaction `x` ends, the signals of the runs of `x` that were nested in
  it, which have ended before it, are aborted. (That the signal of the outer run is not aborted by them is
  `current_not_aborted`.) -/
theorem inner_aborted (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {r : Nat} {x : Rx}
    (hl : (hist cf n ops).log = pre ++ .done r x :: post) {r' s : Nat} (hs : .sig r' x s ∈ pre) (hd : .done r' x ∈ pre) : Ab pre s :=
  (hist_good (cf := cf) n ops _ _ _ hl).2.1 r' s hs hd

/-- reactivity.abort.rerun, last sentence, without the assumption that the inner run has ended: when run `r` of reaction
  `x` ends, the signal of every run `r'` of `x` that started during it is aborted. -/
theorem nested_aborted (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {r : Nat} {x : Rx}
    (hl : (hist cf n ops).log = pre ++ .done r x :: post) {r' s : Nat} (hs : .sig r' x s ∈ pre) (hr : r < r') : Ab pre s := by
  refine inner_aborted n ops hl hs (nested_done n ops hl ?_ hr)
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hs
  exact (signal_in_run n ops (s := s) (pre := p1) (post := p2 ++ .done r x :: post) (by rw [hl]; simp)).1.mono
    fun ev h => List.mem_append_left _ h

/-! ### Destruction (reactivity.abort.destroy) -/

/-- reactivity.abort.destroy: when DestroyEffectChildren of `p` destroys its child `e`, the signal of each run of `e` that
  has ended is aborted. -/
theorem child_aborted (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {p e : Nat}
    (hl : (hist cf n ops).log = pre ++ .kid p e :: post) {r s : Nat} (hs : .sig r (.eff e) s ∈ pre) (hd : .done r (.eff e) ∈ pre) : Ab pre s :=
  hist_good (cf := cf) n ops _ _ _ hl r s hs hd

/-- reactivity.abort.destroy: a teardown function of an effect that is destroyed as a child, or that was destroyed during its
  own run, is called after the signals of the runs that have ended are aborted. -/
theorem teardown_after_abort (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {e : Nat}
    (hl : (hist cf n ops).log = pre ++ .td e :: post) (hg : Ev.dead e ∈ pre ∨ ∃ p, Ev.kid p e ∈ pre) {r s : Nat}
    (hs : .sig r (.eff e) s ∈ pre) (hd : .done r (.eff e) ∈ pre) : Ab pre s :=
  hist_good (cf := cf) n ops _ _ _ hl hg r s hs hd

/-- reactivity.abort.destroy, last sentence: if effect `e` is destroyed during its own run `r`, the signal that the run
  requested is aborted when the run ends. (It is not aborted before the function has returned: `current_not_aborted`.) -/
theorem own_run_aborted (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {e r : Nat}
    (hl : (hist cf n ops).log = pre ++ .done r (.eff e) :: post) (hg : Ev.dead e ∈ pre ∨ ∃ p, Ev.kid p e ∈ pre) {s : Nat}
    (hs : .sig r (.eff e) s ∈ pre) : Ab pre s :=
  (hist_good (cf := cf) n ops _ _ _ hl).2.2.1 e rfl hg s hs

/-- An effect that has been destroyed does not run again, so no later run requests another signal. -/
theorem gone_not_started (n : Nat) (ops : List (Op V)) {pre post : List (Ev V)} {e r : Nat} {w : Why}
    (hl : (hist cf n ops).log = pre ++ .start e r w :: post) : Ev.dead e ∉ pre ∧ ∀ p, Ev.kid p e ∉ pre := by
  have := (hist_good (cf := cf) n ops _ _ _ hl).2.1
  simp only [Gone, not_or, not_exists] at this
  exact this

/-- The events of step 2.a of DestroyEffectChildren. -/
theorem takeKid_log (p e : Nat) (st : St V) : (takeKid p e st).log =
    st.log ++ (match (st.effs e).ctl with | some s => [.abort s (.kid p e)] | none => []) ++ [.kid p e] := by
  unfold takeKid abortIf
  simp only [St.ctlOf]
  cases h : (st.effs e).ctl <;> simp [St.emit, St.setE, St.setCtl, markAb]

/-- reactivity.abort.destroy: DestroyEffectChildren first aborts the signal of the child `e`; everything else that its
  destruction does, the teardown functions of its descendants and its own included, comes later (`rest`). -/
theorem child_abort_first (n : Nat) (c : Ctx) (p e : Nat) (es : List Nat) (st : St V) (hi : Inv (view st)) (h1 : (st.effs e).dead = false)
    (h2 : (st.effs e).kind ≠ .root) : ∃ rest, (go cf (n + 1) (.destroyL c p (e :: es)) st).1.log =
      st.log ++ (match (st.effs e).ctl with | some s => [.abort s (.kid p e)] | none => []) ++ [.kid p e] ++ rest := by
  have he : e < st.ne := by
    have := hi.ex e
    simp only [view] at this
    grind
  have h3 := (takeKid_step p e st he hi).1.inv
  have h4 : Step (takeKid p e st) (go cf (n + 1) (.destroyL c p (e :: es)) st).1 := by
    have hr := fun t st h => go_step (cf := cf) n t st h
    simp only [go, body, h1, h2, Bool.false_eq_true, ite_false]
    exact step_then (after hr (hr (.fire c.td (st.lsOf (st.ctlOf (.eff e)))) _ trivial) (by exact trivial)) fun _ _ _ => hr _ _ (by exact trivial)
  obtain ⟨rest, hl⟩ := (h4 h3).1.lg
  exact ⟨rest, by rw [← hl, takeKid_log]⟩

/-- reactivity.abort.destroy: DestroyEffectChildren reaches every child: if it completes normally, each effect of the list was
  destroyed by it with the event `kid p e`, unless another operation had destroyed it by then (in state `y`), or it is
  a root effect. -/
theorem children_taken (n : Nat) (c : Ctx) (p : Nat) (es : List Nat) (st : St V) (hi : Inv (view st)) {o : Out V}
    (ho : (go cf n (.destroyL c p es) st).2 = .ok o) : ∀ e ∈ es, Ev.kid p e ∈ (go cf n (.destroyL c p es) st).1.log ∨
      ∃ y, Ok st y ∧ Ok y (go cf n (.destroyL c p es) st).1 ∧ ((y.effs e).dead = true ∨ (y.effs e).kind = .root) := by
  induction n generalizing es st with
  | zero => cases ho
  | succ n ih =>
    cases es with
    | nil => intro e he; cases he
    | cons e es =>
      have hr := fun t st h => go_step (cf := cf) n t st h
      have hwhole := (go_step (cf := cf) (n + 1) (.destroyL c p (e :: es)) st trivial hi).1
      -- the rest of the list, from a state `z` after `st`
      have key : ∀ z, Ok st z → go cf (n + 1) (.destroyL c p (e :: es)) st = go cf n (.destroyL c p es) z →
          ∀ e' ∈ es, Ev.kid p e' ∈ (go cf (n + 1) (.destroyL c p (e :: es)) st).1.log ∨
            ∃ y, Ok st y ∧ Ok y (go cf (n + 1) (.destroyL c p (e :: es)) st).1 ∧ ((y.effs e').dead = true ∨ (y.effs e').kind = .root) := by
        intro z hz heq e' he'
        rw [heq] at ho ⊢
        rcases ih es z hz.inv ho e' he' with h | ⟨y, h1, h2, h3⟩
        · exact .inl h
        · exact .inr ⟨y, hz.trans h1, h2, h3⟩
      intro e' he'
      by_cases hd : (st.effs e).dead = true
      · rcases List.mem_cons.1 he' with rfl | he''
        · exact .inr ⟨st, .refl hi, hwhole, .inl hd⟩
        · exact key st (.refl hi) (by simp only [go, body, hd, ite_true]) e' he''
      · by_cases hk : (st.effs e).kind = .root
        · rcases List.mem_cons.1 he' with rfl | he''
          · exact .inr ⟨st, .refl hi, hwhole, .inr hk⟩
          · refine key _ ?_ (by simp only [go, body, hd, hk, ite_true]; rfl) e' he''
            have h1 : Step st (detach e (abortIf (.eff e) (.kid p e) st)) := (abortIf_step _ _ _).trans (step_setE _ _ _ rfl rfl rfl rfl)
            exact ((h1.trans (hr (.fire c.td (st.lsOf (st.ctlOf (.eff e)))) _ trivial)) hi).1
        · rcases List.mem_cons.1 he' with rfl | he''
          · obtain ⟨rest, hrest⟩ := child_abort_first (cf := cf) n c p e' es st hi (by simpa using hd) hk
            left; rw [hrest]; simp
          · have he : e < st.ne := by
              have := hi.ex e
              simp only [view] at this
              grind
            have h1 := (((takeKid_step p e st he).trans (hr (.fire c.td (st.lsOf (st.ctlOf (.eff e)))) _ trivial)).trans (hr (.destroy c e) _ trivial)) hi
            have heq : go cf (n + 1) (.destroyL c p (e :: es)) st = andThen (go cf n (.destroy c e) (go cf n (.fire c.td (st.lsOf (st.ctlOf (.eff e)))) (takeKid p e st)).1)
                fun _ st => go cf n (.destroyL c p es) st := by simp only [go, body, hd, hk, ite_false]; rfl
            revert h1 heq
            generalize go cf n (.destroy c e) (go cf n (.fire c.td (st.lsOf (st.ctlOf (.eff e)))) (takeKid p e st)).1 = q
            intro h1 heq
            obtain ⟨z, x | o'⟩ := q
            · rw [heq] at ho; cases ho
            · exact key z h1.1 heq e' he''

/-- The children of an effect that runs again are given to DestroyEffectChildren before anything else that the re-run does:
  its own teardown function, the abort of its own signal and the call of its function come later. -/
theorem rerun_children (n : Nat) (c : Ctx) (e : Nat) (w : Why) (st : St V) (hi : Inv (view st)) (h : ((st.effs e).dead || (st.effs e).tk) = false)
    {o : Out V} (ho : (go cf (n + 1) (.runE c e w) st).2 = .ok o) : ∀ k ∈ (st.effs e).kids,
      ∃ y l, Ok st y ∧ (go cf (n + 1) (.runE c e w) st).1.log = y.log ++ l ∧ (Ev.kid e k ∈ y.log ∨
        ∃ z, Ok st z ∧ Ok z y ∧ ((z.effs k).dead = true ∨ (z.effs k).kind = .root)) := by
  intro k hk
  have hr := fun t st h => go_step (cf := cf) n t st h
  have h0 : Step st (clearKids e (st.emit (.rerun e w))) :=
    (step_emit _ _ rfl).trans (step_setE _ _ _ rfl rfl rfl rfl)
  have heq : go cf (n + 1) (.runE c e w) st = andThen (go cf n (.destroyL ⟨some e, none, c.td, c.vw⟩ e (st.effs e).kids) (clearKids e (st.emit (.rerun e w)))) fun _ st =>
      andThen (go cf n (.tear ⟨some e, none, c.td, c.vw⟩ e) st) fun _ st => runGo (go cf n) c e w st := by
    simp only [go, body, runB, h, Bool.false_eq_true, ite_false]
  have h1 := (hr (.destroyL ⟨some e, none, c.td, c.vw⟩ e (st.effs e).kids) _ trivial) (h0 hi).1.inv
  have h2 := fun o ho => children_taken (cf := cf) n ⟨some e, none, c.td, c.vw⟩ e (st.effs e).kids _ (h0 hi).1.inv (o := o) ho k hk
  revert heq h1 h2
  generalize go cf n (.destroyL ⟨some e, none, c.td, c.vw⟩ e (st.effs e).kids) (clearKids e (st.emit (.rerun e w))) = q
  intro heq h1 h2
  obtain ⟨y, x | o'⟩ := q
  · rw [heq] at ho; cases ho
  · have h3 : Step y (go cf (n + 1) (.runE c e w) st).1 := by
      rw [heq]
      exact step_then (r := (y, .ok o')) (.refl _) fun _ _ _ => step_then (hr (.tear ⟨some e, none, c.td, c.vw⟩ e) y trivial) fun _ _ _ => runGo_step hr c e w _
    obtain ⟨l, hl⟩ := (h3 h1.1.inv).1.lg
    refine ⟨y, l, (h0 hi).1.trans h1.1, hl.symm, ?_⟩
    rcases h2 o' rfl with h | ⟨z, h4, h5, h6⟩
    · exact .inl h
    · exact .inr ⟨z, (h0 hi).1.trans h4, h5, h6⟩

/-- The same for an effect that is destroyed: its own teardown function comes after its children. -/
theorem destroy_children (n : Nat) (c : Ctx) (e : Nat) (st : St V) (hi : Inv (view st)) (h : (st.effs e).dead = false)
    {o : Out V} (ho : (go cf (n + 1) (.destroy c e) st).2 = .ok o) : ∀ k ∈ (st.effs e).kids,
      ∃ y l, Ok st y ∧ (go cf (n + 1) (.destroy c e) st).1.log = y.log ++ l ∧ (Ev.kid e k ∈ y.log ∨
        ∃ z, Ok st z ∧ Ok z y ∧ ((z.effs k).dead = true ∨ (z.effs k).kind = .root)) := by
  intro k hk
  have hr := fun t st h => go_step (cf := cf) n t st h
  have he : e < st.ne := by
    have := hi.ex e
    simp only [view] at this
    grind
  have h0 := beginDestroy_step e st
  have heq : go cf (n + 1) (.destroy c e) st = andThen (go cf n (.destroyL c e (st.effs e).kids) (beginDestroy e st)) fun _ y =>
      andThen (go cf n (.drop c (.eff e) ((st.effs e).deps.map (·.sig))) (clearDeps e y)) fun _ y =>
      andThen (go cf n (.tear c e) y) fun _ y => (markDead e y, .ok .unit) := by
    simp only [go, body, h, Bool.false_eq_true, ite_false]
  have h1 := (hr (.destroyL c e (st.effs e).kids) _ trivial) (h0 hi).1.inv
  have h2 := fun o ho => children_taken (cf := cf) n c e (st.effs e).kids _ (h0 hi).1.inv (o := o) ho k hk
  revert heq h1 h2
  generalize go cf n (.destroyL c e (st.effs e).kids) (beginDestroy e st) = q
  intro heq h1 h2
  obtain ⟨y, x | o'⟩ := q
  · rw [heq] at ho; cases ho
  · have hy : e < y.ne := Nat.lt_of_lt_of_le he ((h0 hi).1.trans h1.1).ne
    have h3 : Step y (go cf (n + 1) (.destroy c e) st).1 := by
      rw [heq]
      have h6 : Step y (clearDeps e y) := step_setE _ _ _ rfl rfl rfl rfl
      refine step_then (r := (y, .ok o')) (.refl _) fun _ _ _ => step_then (h6.trans (hr (.drop c (.eff e) ((st.effs e).deps.map (·.sig))) _ trivial)) fun _ _ h4 => step_then (hr (.tear c e) _ trivial) fun _ _ h5 => ?_
      exact markDead_step _ _ (Nat.lt_of_lt_of_le hy (Nat.le_trans h4.ne h5.ne))
    obtain ⟨l, hl⟩ := (h3 h1.1.inv).1.lg
    refine ⟨y, l, (h0 hi).1.trans h1.1, hl.symm, ?_⟩
    rcases h2 o' rfl with h | ⟨z, h4, h5, h6⟩
    · exact .inl h
    · exact .inr ⟨z, (h0 hi).1.trans h4, h5, h6⟩

/-- The events of the end of a run of an effect that is destroyed: the signals of the runs that were nested in it (`l`), then
  the signal of the run, then the run has ended. -/
theorem endRun_dead {st : St V} {F : Run} {rest : List Run} {e s : Nat} (hr : st.runs = F :: rest) (hx : F.rx = .eff e)
    (hd : (st.effs e).dead = true) (hs : F.ctl = some s) :
    ∃ l, (endRun st).log = st.log ++ l ++ [.abort s .late, .done F.id (.eff e)] ∧ ∀ ev ∈ l, ∃ s', ev = .abort s' .over := by
  have hk : st.killed F = true := by simp [St.killed, hx, hd]
  refine ⟨match (st.effs e).ctl with | some s' => [.abort s' .over] | none => [], ?_, ?_⟩
  · unfold endRun abortIf
    simp only [hr, hk, hx, St.ctlOf, abortOwn, hs]
    cases h : (st.effs e).ctl <;> simp [St.emit, St.setE, St.setCtl, markAb]
  · split <;> simp

/-- reactivity.abort.destroy, last sentence: if effect `e` is destroyed during its own run (`q` is the state in which its
  function returns), which requested the signal `s`, then the end of the run aborts `s`, after the signals of nested runs
  (`l`); the teardown function that the run returned is called after that (in `rest`), since nothing else has happened. -/
theorem destroyed_during_run (n : Nat) (c : Ctx) (e : Nat) (kind : EKind) (fn : Prog V) (st : St V) (hi : Inv (view st)) {r : Nat} {S : List (Nat × Rx × Bool)}
    (hs : shape st = (r, .eff e, false) :: S) (q : Res V) (hq : go cf n (.exec (ctxE c e kind) fn) st = q) {o : Out V} (ho : q.2 = .ok o)
    (hd : (q.1.effs e).dead = true) {s : Nat} (hg : Ev.sig r (.eff e) s ∈ q.1.log) :
    ∃ l rest, (runTail (go cf n) c e kind fn st).1.log = q.1.log ++ [.fin r] ++ l ++ [.abort s .late, .done r (.eff e)] ++ rest ∧
      ∀ ev ∈ l, ∃ s', ev = .abort s' .over := by
  have hrec := fun t st h => go_step (cf := cf) n t st h
  have hh : Here (ctxE c e kind) st := by
    intro x hx
    simp only [Pkg07Reactivity05.ctxE] at hx
    split at hx
    · cases hx; exact ⟨r, S, hs⟩
    · cases hx
  obtain ⟨h1, h2⟩ := go_step (cf := cf) n (.exec (ctxE c e kind) fn) st hh hi
  rw [hq] at h1 h2
  rw [hs] at h2
  cases hF : q.1.runs with
  | nil => simp [shape, hF] at h2
  | cons F rest =>
    have h2' := h2
    simp only [shape, hF, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h2'
    obtain ⟨⟨rfl, hx, -⟩, -⟩ := h2'
    -- the signal is the one in the run record
    have hc : F.ctl = some s := by
      have h3 := h1.inv.sg _ _ _ hg
      have h4 := h1.inv.nodup
      have h5 : (view q.1).ks = keyOf F :: rest.map keyOf := by simp [view, hF]
      have h6 := h1.inv.dl F.id (.eff e)
      simp only [h5, List.map_cons, List.nodup_cons, List.mem_map] at h4 h6 h3
      have h7 : (keyOf F).id = F.id := rfl
      have h8 : (keyOf F).ctl = F.ctl := rfl
      grind
    have hfin := finish_ok h1.inv h2
    have hrt : (finish q.1).runs = { F with done := true } :: rest := by simp [finish, hF, St.emit]
    have hef : (finish q.1).effs = q.1.effs := by unfold finish; split <;> rfl
    have hfl : (finish q.1).log = q.1.log ++ [.fin F.id] := by simp [finish, hF, St.emit]
    obtain ⟨l, hl, hl'⟩ := endRun_dead (e := e) (s := s) hrt hx (by rw [hef]; exact hd) hc
    obtain ⟨h9, -⟩ := endE_ok (fnOf (.ok o)) true hfin.1.inv hfin.2
    have h10 : Step (storeTd e (fnOf (.ok o)) true (endRun (finish q.1))) (runTail (go cf n) c e kind fn st).1 := by
      unfold runTail
      rw [hq]
      simp only [hF, handled, ho, settleE, hef, hd, ite_true]
      exact step_then (hrec _ _ trivial) fun _ _ _ => step_then (.refl _) (fun _ _ _ => by
        dsimp only; split
        · exact hrec _ _ trivial
        · exact .refl _)
    obtain ⟨rest', hr'⟩ := (h10 h9.inv).1.lg
    refine ⟨l, rest', ?_, hl'⟩
    rw [← hr']
    have : (storeTd e (fnOf (.ok o)) true (endRun (finish q.1))).log = (endRun (finish q.1)).log := rfl
    rw [this, hl, hfl]

end SvelteReactivity.Pkg07Reactivity12
