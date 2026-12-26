/-
  Annex D.1, package 06-props-09: the requirements inspect.production, inspect.value, inspect.orphan and
  inspect.destroy, as theorems about every program and every history of the system of `Pkg06Props09.lean`.

  Clause references: sec-inspect-rune-client, sec-evaluateinspect, sec-validateeffectcreation, sec-destroyeffect,
  sec-runeffect.
-/
import SvelteReactivity.Pkg06Props09Life
import SvelteReactivity.Pkg06Props09Sim

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg06Props09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg06Props08

variable {P : Type} [DecidableEq P]

/-! ### The programs that `history_sim` compares -/

section cong
variable {A : List (Ev P) → Prop} {T : Pg P → Pg P} {G : Pg P → Prop} {E E' : U P} {L L' : Low P}

/-- `$inspect` in two programs whose rests do the same. -/
theorem inspect_cong (hC : E'.C = E.C) (hM : E'.mode = E.mode) (I : Inspect P) {k k' : Except Err (XJ P) → Pg P}
    (hk : ∀ r, Sim A T G E E' L L' (k r) (k' r)) : Sim A T G E E' L L' (.inspect I k) (.inspect I k') := by
  intro c s s' h
  have h1 := evalI_sim hC hM c I h
  unfold runPg
  dsimp only
  rw [← h1.1]
  exact hk _ c _ _ h1.2

theorem R.begin {s s' : S P} (h : R A T G s s') : R A T G s.begin s'.begin := h.calls _ _ _ _
theorem R.log {s s' : S P} (h : R A T G s s') (e e' : TEv) : R A T G (s.log e) (s'.log e') := h.calls _ _ _ _

/-- A traced function in two programs whose parts do the same. -/
theorem traced_cong (hM : E'.mode = E.mode) {b b' l l' : Pg P} {k k' : Except Err (XJ P) → Pg P} (hb : Sim A T G E E' L L' b b')
    (hl : Sim A T G E E' L L' l l') (hk : ∀ r, Sim A T G E E' L L' (k r) (k' r)) : Sim A T G E E' L L' (.traced b l k) (.traced b' l' k') := by
  intro c s s' h
  have h1 := hb c _ _ h.begin
  unfold runPg
  dsimp only
  rw [hM, ← h1.1]
  split
  · have h2 := hl c _ _ (((h1.2.log (.body s.calls (isOk (runPg E L b c s.begin).1)) (.body s'.calls (isOk (runPg E L b c s.begin).1))).log (.label s.calls) (.label s'.calls)).untr true)
    rw [← h2.1, show ((runPg E' L' b' c s'.begin).2.log (.body s'.calls (isOk (runPg E L b c s.begin).1))).w.h.untrack =
      ((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))).w.h.untrack from congrArg (·.untrack) h1.2.mem]
    split
    · exact hk _ c _ _ ((h2.2.untr _).log _ _)
    · exact hk _ c _ _ (h2.2.untr _)
  · exact hk _ c _ _ (h1.2.log _ _)

end cong

/-- No additional events: the traces are equal. -/
def NoMore : List (Ev P) → Prop := fun _ => False

/-- `N` for programs whose labels do not matter. -/
def Any : Pg P → Prop := fun _ => True

/-- The state with changed microtasks. -/
def S.mapMicro (s : S P) (T : Pg P → Pg P) : S P := { s with micro := s.micro.map T }

theorem R.start {A : List (Ev P) → Prop} {T : Pg P → Pg P} {G : Pg P → Prop} (s : S P) (hG : ∀ q ∈ s.micro, G q) (hd : s.w.ders = []) :
    R A T G s (s.mapMicro T) := ⟨s.w.trace, s.calls, s.tl, rfl, Woven.refl _ _, hG, hd⟩

/-- If no events are added, the systems and the effect trees are equal. -/
theorem R.eq {T : Pg P → Pg P} {G : Pg P → Prop} {s s' : S P} (h : R NoMore T G s s') : s'.w = s.w ∧ s'.nodes = s.nodes := by
  obtain ⟨t', n, tl, rfl, hw, _⟩ := h
  exact ⟨by dsimp only; rw [← hw.eq (fun _ h => h)]; rfl, rfl⟩

theorem Task.any (t : Task P) : t.Labels Any := by
  cases t with
  | code p => exact Pkg06Props09.Labels.trivial p
  | micro => trivial
  | flush => trivial

/-! ### Production -/

/-- The program without its `$inspect` expressions: each is the value undefined (inspect.production). -/
def erase : Pg P → Pg P := mapPg (fun _ k => k (.ok .undef)) .traced

/-- One `$inspect` in production mode: the rest of the program goes on in the same state, with the value undefined
  (inspect.production, inspect.value). -/
theorem production_step (E : U P) (hm : E.mode.dev = false) (c : Cur) (I : Inspect P) (s : S P) :
    evalI E c I s = (.ok .undef, s) := by
  unfold evalI; rw [ite_eq_left hm]

/-- **In production mode `$inspect` does nothing (inspect.production).** For every program, on the client and on the
  server, and every history: the memory, the values of the sources, the effects, the effect tree and everything that
  an observer sees are those of the program in which the value undefined stands in the place of every
  `$inspect(...)` and `$inspect(...).with(...)`, wherever it occurs (scripts, handlers, effects, teardown functions,
  labels, microtasks). That program contains neither the inspected expressions nor the callback expressions. -/
theorem production (E : U P) (hm : E.mode.dev = false) (n : Nat) (ts : List (Task P)) (s : S P) (hd : s.w.ders = []) :
    (history (E.map erase) n (ts.map (Task.map erase)) (s.mapMicro erase)).w = (history E n ts s).w ∧
    (history (E.map erase) n (ts.map (Task.map erase)) (s.mapMicro erase)).nodes = (history E n ts s).nodes := by
  refine R.eq (T := erase) (G := Labels Any) (history_sim (N := Any) (fun b => Labels.trivial _)
    (fun n _ => ⟨fun I k k' hk => ?_, fun b l b' l' k k' _ => ?_⟩) n ts (fun t _ => t.any) s _
    (R.start s (fun q _ => Labels.trivial q) hd))
  · intro c s s' h
    have h1 : runPg E (lowN E n) (.inspect I k) c s = runPg E (lowN E n) (k (.ok .undef)) c s := by
      conv => lhs; unfold runPg
      dsimp only
      rw [production_step E hm]
    rw [h1]
    exact hk _ c s s' h
  · intro hb hl hk
    exact traced_cong (P := P) (E := E) (E' := E.map _) rfl hb hl hk

/-! ### The value -/

theorem evalInspect_value (C : Ctx P) (I : Inspect P) (w : W P) {v : XJ P} (h : (evalInspect C I w).1 = .ok v) : v = .undef := by
  unfold evalInspect at h
  dsimp only at h
  split at h <;> cases h
  rfl

theorem srvStep_value {α β : Type} {E : Env P} {v : β} (m : M P α) (h : H P) (σ : Nat → SV P) (evs : List (Ev P))
    (f : α → H P → (Nat → SV P) → Except Err β × List (Ev P) × H P × (Nat → SV P)) (Q : β → Prop)
    (hf : ∀ a h σ v, (f a h σ).1 = .ok v → Q v) (hv : (srvStep E m h σ evs f).1 = .ok v) : Q v := by
  unfold srvStep at hv
  dsimp only at hv
  split at hv
  · exact hf _ _ _ _ hv
  · cases hv

/-- **The value of `$inspect(...)` and of `$inspect(...).with(...)` is undefined (inspect.value)**, in development and
  in production mode, on the client and on the server, whatever the callback returns, if the evaluation does not
  throw. -/
theorem inspect_value (E : U P) (c : Cur) (I : Inspect P) (s : S P) {v : XJ P} (h : (evalI E c I s).1 = .ok v) : v = .undef := by
  unfold evalI at h
  split at h
  · cases h; rfl
  · split at h
    · unfold srvInspect at h
      dsimp only at h
      split at h
      · refine srvStep_value _ _ _ _ _ (· = .undef) (fun fv h σ v hv => ?_) h
        refine srvStep_value _ _ _ _ _ (· = .undef) (fun vs h σ v hv => ?_) hv
        split at hv
        · cases hv
        · exact srvStep_value _ _ _ _ _ (· = .undef) (fun _ _ _ v hv => by cases hv; rfl) hv
      · refine srvStep_value _ _ _ _ _ (· = .undef) (fun fv h σ v hv => ?_) h
        exact srvStep_value _ _ _ _ _ (· = .undef) (fun _ _ _ v hv => by cases hv; rfl) hv
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · rename_i heq
          cases h
          exact evalInspect_value _ _ _ heq
        · cases h

/-- The program in which the rest of each `$inspect` receives the value undefined in the place of the value of the
  expression (inspect.value). -/
def undefined : Pg P → Pg P := mapPg (fun I k => .inspect I (fun r => k (r.map (fun _ => .undef)))) .traced

/-- **Wherever the expression appears (inspect.value).** In every mode and every history, replacing the value of every
  `$inspect` by undefined, in whatever the surrounding code does with it, changes nothing. -/
theorem inspect_value_anywhere (E : U P) (n : Nat) (ts : List (Task P)) (s : S P) (hd : s.w.ders = []) :
    (history (E.map undefined) n (ts.map (Task.map undefined)) (s.mapMicro undefined)).w = (history E n ts s).w ∧
    (history (E.map undefined) n (ts.map (Task.map undefined)) (s.mapMicro undefined)).nodes = (history E n ts s).nodes := by
  refine R.eq (T := undefined) (G := Labels Any) (history_sim (N := Any) (fun b => Labels.trivial _)
    (fun n _ => ⟨fun I k k' hk => ?_, fun b l b' l' k k' _ => ?_⟩) n ts (fun t _ => t.any) s _
    (R.start s (fun q _ => Labels.trivial q) hd))
  · intro c s s' h
    have h1 := evalI_sim (E := E) (E' := E.map undefined) rfl rfl c I h
    have hv := fun v => inspect_value E c I s (v := v)
    unfold runPg
    dsimp only
    unfold undefined at h1
    rw [← h1.1]
    cases hr : (evalI E c I s).1 with
    | ok v => rw [hv v hr]; exact hk _ c _ _ h1.2
    | error e => exact hk _ c _ _ h1.2
  · intro hb hl hk
    exact traced_cong (P := P) (E := E) (E' := E.map _) rfl hb hl hk

/-! ### Without an effect -/

/-- **`effect_orphan` (inspect.orphan).** In development mode on the client, `$inspect` with no active effect and no
  active reaction throws `effect_orphan`, and nothing changes: neither the inspected expressions nor the callback
  expression are evaluated. -/
theorem inspect_orphan (E : U P) (hm : E.mode.live = true) (c : Cur) (I : Inspect P) (s : S P) (hc : c.ae = none) (hr : s.w.h.rx = none) :
    evalI E c I s = (.error (.rt "effect_orphan"), s) := by
  obtain ⟨h1, h2⟩ : E.mode.dev = true ∧ E.mode.server = false := by simpa [Mode.live] using hm
  unfold evalI
  simp [h1, h2, validate, hc, hr]

/-- ValidateEffectCreation gives `effect_orphan` in no other case (inspect.orphan, sec-validateeffectcreation). -/
theorem orphan_iff (c : Cur) (rx : Option RK) : validate c rx = some "effect_orphan" ↔ c.ae = none ∧ rx = none := by
  unfold validate
  cases c.ae <;> cases rx <;> simp <;> cases c.td <;> decide

/-- The program in which every `$inspect` that code evaluates itself, not in an effect or a component that it
  creates, is the exception `effect_orphan` (inspect.orphan). -/
def orphaned : Pg P → Pg P
  | .done r => .done r
  | .op m k => .op m (fun r => orphaned (k r))
  | .say vs k => .say vs (orphaned k)
  | .inspect _ k => orphaned (k (.error (.rt "effect_orphan")))
  | .call b k => .call (orphaned b) (fun r => orphaned (k r))
  | .traced b l k => .traced (orphaned b) (orphaned l) (fun r => orphaned (k r))
  | .untracked b k => .untracked (orphaned b) (fun r => orphaned (k r))
  | .scope root b k => .scope root b (fun r => orphaned (k r))
  | .unowned b k => .unowned b (fun r => orphaned (k r))
  | .effect b k => .effect b (fun r => orphaned (k r))
  | .destroy n k => .destroy n (fun r => orphaned (k r))
  | .flush k => .flush (fun r => orphaned (k r))
  | .later q k => .later q (orphaned k)

theorem upd_rx (s : S P) (n : Nat) (f : Node → Node) : (s.upd n f).w.h.rx = s.w.h.rx := by rw [upd_w]

theorem unlink_h (k : NK) (w : W P) : (unlink k w).h = w.h := by
  unfold unlink; split <;> (try split) <;> rfl

theorem unlink_trace (k : NK) (w : W P) : (unlink k w).trace = w.trace := by
  unfold unlink; split <;> (try split) <;> rfl

theorem unlink_reads (k : NK) (w : W P) : (unlink k w).reads = w.reads := by
  unfold unlink; split <;> (try split) <;> rfl

/-- `evalInspect` is the first run of the new effect. -/
theorem evalInspect_run (C : Ctx P) (I : Inspect P) (w : W P) : (evalInspect C I w).2 =
    (runInsp C w.insps.length ⟨I, true, ⟨[], w.cur, true⟩⟩ { w with insps := w.insps ++ [⟨I, true, ⟨[], w.cur, true⟩⟩] }).2 := by
  unfold evalInspect; dsimp only
  split <;> (rename_i heq; exact (congrArg Prod.snd heq).symm)

theorem evalI_rx (E : U P) (c : Cur) (I : Inspect P) (s : S P) : (evalI E c I s).2.w.h.rx = s.w.h.rx := by
  have h : (evalInspect E.C I s.w).2.h.rx = s.w.h.rx := by rw [evalInspect_run]; rfl
  unfold evalI
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · dsimp only
        split
        · exact h
        · dsimp only; rw [unlink_h]; exact h

/-- Every program ends with the active reaction with which it began (step 9 of sec-updatereaction). -/
theorem runPg_rx (E : U P) (L : Low P) : ∀ (p : Pg P) (c : Cur) (s : S P), (runPg E L p c s).2.w.h.rx = s.w.h.rx := by
  intro p
  induction p with
  | done r => exact fun c s => rfl
  | op m k ih => exact fun c s => (ih _ c _).trans rfl
  | say vs k ih => exact fun c s => ih c _
  | inspect I k ih => exact fun c s => (ih _ c _).trans (evalI_rx E c I s)
  | call b k ihb ihk => exact fun c s => (ihk _ c _).trans (ihb c s)
  | traced b l k ihb ihl ihk =>
    intro c s
    unfold runPg
    dsimp only
    split
    · refine (ihk _ c _).trans ?_
      split
      · exact (ihl c _).trans (ihb c s.begin)
      · exact (ihl c _).trans (ihb c s.begin)
    · exact (ihk _ c _).trans (ihb c s.begin)
  | untracked b k ihb ihk => exact fun c s => (ihk _ c _).trans (ihb c (s.untr true))
  | scope root b k ihb ihk =>
    intro c s
    unfold runPg
    split
    · exact ihk _ c s
    · dsimp only
      split
      · refine (ihk _ c _).trans ?_
        unfold S.attach
        rw [upd_rx]; rfl
      · exact (ihk _ c _).trans rfl
  | unowned b k ihb ihk => exact fun c s => (ihk _ c _).trans rfl
  | effect b k ih =>
    intro c s
    unfold runPg
    split
    · exact ih _ c s
    · split
      · exact ih _ c s
      · exact (ih _ c _).trans rfl
  | destroy n k ih =>
    intro c s
    unfold runPg
    split
    · exact ih _ c s
    · exact (ih _ c _).trans rfl
  | flush k ih =>
    intro c s
    unfold runPg
    split
    · exact ih _ c s
    · exact (ih _ c _).trans rfl
  | later q k _ ihk => exact fun c s => (ihk c _).trans rfl

/-- **Code outside every effect (inspect.orphan).** Without an active effect and an active reaction, every `$inspect`
  that code evaluates itself, wherever it occurs (after other statements, in functions, traced functions, their labels
  and `untrack`), throws `effect_orphan`: the code does the same as with this exception in its place. -/
theorem orphan_everywhere (E : U P) (hm : E.mode.live = true) (L : Low P) : ∀ (p : Pg P) (c : Cur) (s : S P), c.ae = none → s.w.h.rx = none →
    runPg E L p c s = runPg E L (orphaned p) c s := by
  intro p
  induction p with
  | done r => exact fun c s _ _ => rfl
  | op m k ih => exact fun c s hc hr => ih _ c _ hc hr
  | say vs k ih => exact fun c s hc hr => ih c _ hc hr
  | inspect I k ih =>
    intro c s hc hr
    conv => lhs; unfold runPg
    unfold orphaned
    dsimp only
    rw [inspect_orphan E hm c I s hc hr]
    exact ih _ c s hc hr
  | call b k ihb ihk =>
    intro c s hc hr
    have hb := ihb c s hc hr
    unfold orphaned runPg
    dsimp only
    rw [← hb]
    exact ihk _ c _ hc ((runPg_rx E L b c s).trans hr)
  | traced b l k ihb ihl ihk =>
    intro c s hc hr
    have hb := ihb c s.begin hc hr
    have hbr := (runPg_rx E L b c s.begin).trans hr
    unfold orphaned runPg
    dsimp only
    rw [← hb]
    split
    · have hl := ihl c ((((runPg E L b c s.begin).2.log (.body s.calls (isOk (runPg E L b c s.begin).1))).log (.label s.calls)).untr true) hc hbr
      rw [← hl]
      refine ihk _ c _ hc ?_
      split <;> exact (runPg_rx E L l c _).trans hbr
    · exact ihk _ c _ hc hbr
  | untracked b k ihb ihk =>
    intro c s hc hr
    have hb := ihb c (s.untr true) hc hr
    unfold orphaned runPg
    dsimp only
    rw [← hb]
    exact ihk _ c _ hc ((runPg_rx E L b c _).trans hr)
  | scope root b k _ ihk =>
    intro c s hc hr
    unfold orphaned runPg
    by_cases hs : (E.mode.server && root) = true
    · rw [ite_eq_left hs, ite_eq_left hs]; exact ihk _ c s hc hr
    · rw [ite_eq_right hs, ite_eq_right hs]
      dsimp only
      split
      · refine ihk _ c _ hc ?_
        unfold S.attach
        rw [upd_rx]; exact hr
      · exact ihk _ c _ hc hr
  | unowned b k _ ihk => exact fun c s hc hr => ihk _ c _ hc hr
  | effect b k ih =>
    intro c s hc hr
    unfold orphaned runPg
    by_cases hs : E.mode.server = true
    · rw [ite_eq_left hs, ite_eq_left hs]; exact ih _ c s hc hr
    · rw [ite_eq_right hs, ite_eq_right hs]
      split
      · exact ih _ c s hc hr
      · exact ih _ c _ hc hr
  | destroy n k ih =>
    intro c s hc hr
    unfold orphaned runPg
    by_cases hs : E.mode.server = true
    · rw [ite_eq_left hs, ite_eq_left hs]; exact ih _ c s hc hr
    · rw [ite_eq_right hs, ite_eq_right hs]; exact ih _ c _ hc hr
  | flush k ih =>
    intro c s hc hr
    unfold orphaned runPg
    by_cases hs : E.mode.server = true
    · rw [ite_eq_left hs, ite_eq_left hs]; exact ih _ c s hc hr
    · rw [ite_eq_right hs, ite_eq_right hs]; exact ih _ c _ hc hr
  | later q k _ ihk => exact fun c s hc hr => ihk c _ hc hr

/-- **Event handlers, timers and the top level of a module (inspect.orphan)**: in every state, code that the host calls
  throws `effect_orphan` at every `$inspect` that it evaluates itself. -/
theorem handler_orphan (E : U P) (hm : E.mode.live = true) (n : Nat) (p : Pg P) (s : S P) :
    task E n (.code p) s = task E n (.code (orphaned p)) s :=
  congrArg Prod.snd (orphan_everywhere E hm (lowN E n) p .top s.free rfl rfl)

/-- The same for a microtask, for example the code of an async function after an `await` (inspect.orphan). -/
theorem microtask_orphan (E : U P) (hm : E.mode.live = true) (n : Nat) (q : Pg P) (qs : List (Pg P)) (s : S P) :
    task E n .micro { s with micro := q :: qs } = task E n .micro { s with micro := orphaned q :: qs } :=
  congrArg Prod.snd (orphan_everywhere E hm (lowN E n) q .top (S.free { s with micro := qs }) rfl rfl)

theorem inspRun_starts (C : Ctx P) (i : Nat) (I : Inspect P) (b : Bool) (h : H P) (σ : Nat → SV P) : ∃ l, (inspRun C i I b h σ).evs = .thunk i :: l := by
  have hb := inspRun_block C i I b h σ
  generalize (inspRun C i I b h σ).evs = l at hb
  cases hb <;> exact ⟨_, rfl⟩

/-- `$inspect` in development mode on the client where ValidateEffectCreation completes normally
  (sec-inspect-rune-client). -/
theorem evalI_live (E : U P) (hm : E.mode.live = true) (c : Cur) (I : Inspect P) (s : S P) (hv : validate c s.w.h.rx = none) :
    evalI E c I s = match (evalInspect E.C I s.w).1 with
      | .ok v => (.ok v, { s with w := (evalInspect E.C I s.w).2 }.push ⟨.insp s.w.insps.length, c.ae, false, none⟩)
      | .error e => (.error e, { s with w := unlink (.insp s.w.insps.length) (evalInspect E.C I s.w).2 }) := by
  obtain ⟨h1, h2⟩ : E.mode.dev = true ∧ E.mode.server = false := by simpa [Mode.live] using hm
  unfold evalI
  rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2]), hv]
  rfl

/-- **With an active effect `$inspect` is valid (inspect.orphan).** Outside teardown functions the inspected
  expressions are evaluated, in every state. -/
theorem inspect_valid (E : U P) (hm : E.mode.live = true) (c : Cur) (I : Inspect P) (s : S P) {a : Nat} (hc : c.ae = some a) (ht : c.td = false) :
    ∃ l, (evalI E c I s).2.w.trace = s.w.trace ++ .thunk s.w.insps.length :: l := by
  obtain ⟨l, hl⟩ := inspRun_starts E.C s.w.insps.length I true (s.w.enter .eager) s.w.σ
  have h3 : (evalInspect E.C I s.w).2.trace = s.w.trace ++ .thunk s.w.insps.length :: l := by
    rw [evalInspect_run, ← hl]; rfl
  refine ⟨l, ?_⟩
  rw [evalI_live E hm c I s (by simp [validate, hc, ht])]
  split
  · exact h3
  · exact (unlink_trace _ _).trans h3

/-- **Component initialization runs inside the component's effect (inspect.orphan).** When a component or
  `$effect.root` is created outside teardown functions, also where no effect is active (`mount` in an event handler,
  `c.ae = none`), a `$inspect` at the start of its function is evaluated: the next event of the whole program is the
  evaluation of the inspected expressions. (`inspect_valid` gives the same for the later statements, which run with
  the same active effect.) -/
theorem init_valid (E : U P) (hm : E.mode.live = true) {L : Low P} (hL : L.Ok) (root : Bool) (I : Inspect P) (k' : Except Err (XJ P) → Pg P)
    (k : Except Err Nat → Pg P) (c : Cur) (s : S P) (ht : c.td = false) :
    ∃ l, (runPg E L (.scope root (.inspect I k') k) c s).2.w.trace = s.w.trace ++ .thunk s.w.insps.length :: l := by
  obtain ⟨_, h2⟩ : E.mode.dev = true ∧ E.mode.server = false := by simpa [Mode.live] using hm
  let s0 : S P := (s.push ⟨if root then .root else .comp, none, false, none⟩).free
  obtain ⟨l1, h3⟩ := inspect_valid E hm ⟨some s.nodes.length, c.td⟩ I s0 rfl ht
  obtain ⟨_, l2, h4, _⟩ := (runPg_rel E hL (k' (evalI E ⟨some s.nodes.length, c.td⟩ I s0).1) ⟨some s.nodes.length, c.td⟩
    (evalI E ⟨some s.nodes.length, c.td⟩ I s0).2).silent
  have hb : (runPg E L (.inspect I k') ⟨some s.nodes.length, c.td⟩ s0).2.w.trace = s.w.trace ++ .thunk s.w.insps.length :: (l1 ++ l2) := by
    show (runPg E L (k' (evalI E ⟨some s.nodes.length, c.td⟩ I s0).1) ⟨some s.nodes.length, c.td⟩ (evalI E ⟨some s.nodes.length, c.td⟩ I s0).2).2.w.trace = _
    rw [h4, h3]
    simp only [List.append_assoc, List.cons_append]
    rfl
  have next : ∀ s1 s2 : S P, s1.w.trace = s.w.trace ++ .thunk s.w.insps.length :: (l1 ++ l2) → Rel s1 s2 →
      ∃ l, s2.w.trace = s.w.trace ++ .thunk s.w.insps.length :: l := by
    intro s1 s2 h5 h6
    obtain ⟨_, l3, h7, _⟩ := h6.silent
    exact ⟨l1 ++ l2 ++ l3, by rw [h7, h5]; simp⟩
  conv => enter [1, l]; lhs; unfold runPg
  rw [ite_eq_right (by simp [h2])]
  dsimp only
  split
  · exact next (leave s (runPg E L (.inspect I k') ⟨some s.nodes.length, c.td⟩ s0).2) _ hb ((Rel.attach _ _ _).trans (runPg_rel E hL _ c _))
  · exact next (leave s (runPg E L (.inspect I k') ⟨some s.nodes.length, c.td⟩ s0).2) _ hb
      (((hL.destroy _ c _).trans (Rel.leave s _)).trans (runPg_rel E hL _ c _))

/-! ### After the destruction -/

/-- `$inspect` that is evaluated with the active effect `a` is below `a` in the effect tree (inspect.destroy). -/
theorem inspect_under (E : U P) (hm : E.mode.live = true) (c : Cur) (I : Inspect P) (s : S P) {a : Nat} {nd : Node} (hc : c.ae = some a)
    (ha : s.nodes[a]? = some nd) (hd : nd.dead = false) {v : XJ P} (hv : (evalI E c I s).1 = .ok v) : Under (evalI E c I s).2 a s.w.insps.length := by
  have hlen := evalInspect_length E.C I s.w
  cases hval : validate c s.w.h.rx with
  | some e =>
    have h : evalI E c I s = (.error (.rt e), s) := by
      obtain ⟨h1, h2⟩ : E.mode.dev = true ∧ E.mode.server = false := by simpa [Mode.live] using hm
      unfold evalI
      rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2]), hval]
    rw [h] at hv; cases hv
  | none =>
    revert hv
    rw [evalI_live E hm c I s hval]
    split
    · intro _
      have hb : (S.push { s with w := (evalInspect E.C I s.w).2 } ⟨.insp s.w.insps.length, c.ae, false, none⟩).nodes[s.nodes.length]? =
          some ⟨.insp s.w.insps.length, c.ae, false, none⟩ := by simp [S.push]
      have ha' : (S.push { s with w := (evalInspect E.C I s.w).2 } ⟨.insp s.w.insps.length, c.ae, false, none⟩).nodes[a]? = some nd := by
        simpa [S.push, List.getElem?_append_left (lt_of_some ha)] using ha
      exact .step ha' hd hb rfl hc (by simp) (.here hb rfl rfl hlen)
    · intro hv; cases hv

/-- What is below a component is below its parent once the component is in the tree (step 6 of sec-createeffect). -/
theorem attach_under (s : S P) {n a i : Nat} {nn na : Node} (hn : s.nodes[n]? = some nn) (hp : nn.parent = none) (hk : nn.kind ≠ .root)
    (ha : s.nodes[a]? = some na) (hd : na.dead = false) (hna : a ≠ n) (h : Under s n i) :
    Off (s.attach n (some a)).w i ∨ Under (s.attach n (some a)) a i := by
  rcases h.pass (Rel.attach s n (some a)) with ho | hu
  · exact Or.inl ho
  · have hb : (s.attach n (some a)).nodes[n]? = some { nn with parent := some a } := by
      unfold S.attach; rw [upd_get]; simp [hn, hp]
    have ha' : (s.attach n (some a)).nodes[a]? = some na := by unfold S.attach; rw [upd_get]; simp [hna, ha]
    obtain ⟨nd, h1, h2⟩ := hu.alive
    rw [hb] at h1; cases h1
    exact Or.inr (.step ha' hd hb h2 rfl hk hu)

/-- After a part of a program in which the effect `a` was destroyed, no part of a program adds an event of the
  `$inspect` effects that were below `a`. -/
theorem destroyed_silent {s s1 s2 : S P} {a i : Nat} (h1 : Rel s s1) (h2 : Rel s1 s2) (hu : Under s a i) (hd : s1.isDead a = true) :
    ∃ l, s2.w.trace = s1.w.trace ++ l ∧ ∀ e ∈ l, ¬ e.of i := by
  obtain ⟨_, l, k1, k2⟩ := h2.silent
  exact ⟨l, k1, (k2 i (h1.die a i hu hd)).2⟩

/-- **After its component or effect is destroyed, the callback is not called (inspect.destroy).** From every state `s`
  in which the `$inspect` number `i` is below the effect `a` (`inspect_under`: the component, root or effect in which it
  was evaluated, or one above), for every history `ts1` after which `a` is destroyed, for whatever reason (`unmount`,
  a block, the function that `$effect.root` returned, a new run of a parent), and every later history `ts2`: neither the
  inspected expressions nor the callback expression are evaluated any more, and the callback is not called. -/
theorem inspect_destroy (E : U P) (n : Nat) (ts1 ts2 : List (Task P)) (s : S P) {a i : Nat} (hu : Under s a i)
    (hd : (history E n ts1 s).isDead a = true) :
    ∃ l, (history E n (ts1 ++ ts2) s).w.trace = (history E n ts1 s).w.trace ++ l ∧ ∀ e ∈ l, ¬ e.of i := by
  have h : history E n (ts1 ++ ts2) s = history E n ts2 (history E n ts1 s) := List.foldl_append ..
  rw [h]
  exact destroyed_silent (history_rel E n ts1 s) (history_rel E n ts2 _) hu hd

/-- `Later E n s s'`: the state `s'` is reached from `s` by code that runs, in any order and number: parts of programs,
  destructions, flushes, runs of effects, the runs of eager effects during a write, the returns to the reaction that
  was running, the places that effects get in the tree, and tasks of the host. (inspect.destroy) -/
inductive Later (E : U P) (n : Nat) : S P → S P → Prop
  | refl (s : S P) : Later E n s s
  | code {s s1 : S P} (p : Pg P) (c : Cur) : Later E n s s1 → Later E n s (runPg E (lowN E n) p c s1).2
  | destroy {s s1 : S P} (a : Nat) (c : Cur) : Later E n s s1 → Later E n s ((lowN E n).destroy a c s1).2
  | flush {s s1 : S P} : Later E n s s1 → Later E n s ((lowN E n).flush s1).2
  | run {s s1 : S P} (a e : Nat) (x : Pkg06Props08.Eff P) : Later E n s s1 → Later E n s (runE E (lowN E n) a e x s1).2
  | eager {s s1 : S P} (td : Bool) (is : List Nat) : Later E n s s1 → Later E n s (notify E (lowN E n) td is s1).2
  | leave {s s1 : S P} (s0 : S P) : Later E n s s1 → Later E n s (leave s0 s1)
  | attach {s s1 : S P} (a : Nat) (p : Option Nat) : Later E n s s1 → Later E n s (s1.attach a p)
  | tasks {s s1 : S P} (ts : List (Task P)) : Later E n s s1 → Later E n s (history E n ts s1)

theorem Later.rel {E : U P} {n : Nat} {s s' : S P} (h : Later E n s s') : Rel s s' := by
  induction h with
  | refl => exact Rel.refl _
  | code p c _ ih => exact ih.trans (runPg_rel E (lowN_ok E n) p c _)
  | destroy a c _ ih => exact ih.trans ((lowN_ok E n).destroy a c _)
  | flush _ ih => exact ih.trans ((lowN_ok E n).flush _)
  | run a e x _ ih => exact ih.trans (runE_rel E (lowN_ok E n) a e x _)
  | eager td is _ ih => exact ih.trans (notify_rel E (lowN_ok E n) td is _)
  | leave s0 _ ih => exact ih.trans (Rel.leave s0 _)
  | attach a p _ ih => exact ih.trans (Rel.attach _ a p)
  | tasks ts _ ih => exact ih.trans (history_rel E n ts _)

/-- **The whole life of a `$inspect` (inspect.destroy).** `$inspect` is evaluated, in any state and at any place of a
  program, while the active effect `a` (a component, a root or an effect) is not destroyed. Whatever runs after
  that (`h1`), once `a` is destroyed, and whatever runs then (`h2`), neither the inspected expressions nor the
  callback expression are evaluated any more, and the callback is not called. This holds from the moment of the
  destruction, also in the middle of a program, of a flush or of the runs of eager effects. -/
theorem inspect_lifetime (E : U P) (hm : E.mode.live = true) (n : Nat) (c : Cur) (I : Inspect P) (s : S P) {a : Nat} {nd : Node} (hc : c.ae = some a)
    (ha : s.nodes[a]? = some nd) (hd : nd.dead = false) {v : XJ P} (hv : (evalI E c I s).1 = .ok v) {s1 s2 : S P}
    (h1 : Later E n (evalI E c I s).2 s1) (hk : s1.isDead a = true) (h2 : Later E n s1 s2) :
    ∃ l, s2.w.trace = s1.w.trace ++ l ∧ ∀ e ∈ l, ¬ e.of s.w.insps.length :=
  destroyed_silent h1.rel h2.rel (inspect_under E hm c I s hc ha hd hv) hk

/-- If the evaluation of `$inspect` throws (a callback that throws at `"init"`), its effect is destroyed at once: the
  callback is never called again (inspect.destroy, step 5.c of sec-createeffect). -/
theorem inspect_failed (E : U P) (hm : E.mode.live = true) (n : Nat) (c : Cur) (I : Inspect P) (s : S P) (hv : validate c s.w.h.rx = none)
    {e : Err} (he : (evalI E c I s).1 = .error e) {s2 : S P} (h2 : Later E n (evalI E c I s).2 s2) :
    ∃ l, s2.w.trace = (evalI E c I s).2.w.trace ++ l ∧ ∀ e ∈ l, ¬ e.of s.w.insps.length := by
  have ho : Off (evalI E c I s).2.w s.w.insps.length := by
    revert he
    rw [evalI_live E hm c I s hv]
    split
    · intro he; cases he
    · exact fun _ => unlink_off _ _ (evalInspect_length E.C I s.w)
  obtain ⟨_, l, k1, k2⟩ := h2.rel.silent
  exact ⟨l, k1, (k2 _ ho).2⟩

theorem stopAll_dead {L : Low P} (hL : L.Ok) : ∀ (as : List Nat) (c : Cur) (s : S P), (stopAll L.destroy as c s).1 = none →
    ∀ a ∈ as, a < s.nodes.length → (stopAll L.destroy as c s).2.isDead a = true
  | [], _, _, _, _, h, _ => by cases h
  | b :: as, c, s, hn, a, ha, hlt => by
    unfold stopAll at hn ⊢
    have h := hL.destroy b c s
    have hd := hL.dead b c s
    split at hn
    · cases hn
    · rename_i s' heq
      rw [heq] at h hd
      dsimp only at h hd
      have h3 := h.trans (Rel.leave s s')
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (stopAll_rel hL as c _).stays_dead ((Rel.leave s s').stays_dead (hd rfl hlt))
      · exact stopAll_dead hL as c _ hn a ha (Nat.lt_of_lt_of_le hlt h3.length)

/-- **A callback that destroys (inspect.destroy).** During the runs of eager effects that a write causes, the callback
  of the `$inspect` number `j` is called and destroys the effect `a`, perhaps the one in which it was evaluated
  itself. If the destruction completes normally, no `$inspect` that was below `a` is evaluated any more: not by the
  runs that this write still causes (`is`), also if it is dirty already, and not later. -/
theorem callback_destroy (E : U P) (n : Nat) (td : Bool) (j : Nat) (is : List Nat) (s : S P) {x : Insp P} {a i : Nat} (hx : s.w.insps[j]? = some x)
    (hneed : needs E.C.E s.w x.rcd = true) (hu : Under s a i) (ha : a ∈ stops E j x s.w (runInsp E.C j x s.w).2.h)
    (hr : (runInsp E.C j x s.w).1 = none)
    (hn : (stopAll (lowN E n).destroy (stops E j x s.w (runInsp E.C j x s.w).2.h) ⟨some (s.nodes.findIdx (fun nd => nd.kind = .insp j)), td⟩
      { s with w := (runInsp E.C j x s.w).2 }).1 = none) {s2 : S P} (h2 : Later E n (notify E (lowN E n) td (j :: is) s).2 s2) :
    ∃ s1 l, s1.isDead a = true ∧ s1 = (stopAll (lowN E n).destroy (stops E j x s.w (runInsp E.C j x s.w).2.h)
        ⟨some (s.nodes.findIdx (fun nd => nd.kind = .insp j)), td⟩ { s with w := (runInsp E.C j x s.w).2 }).2 ∧
      s2.w.trace = s1.w.trace ++ l ∧ ∀ e ∈ l, ¬ e.of i := by
  have hL := lowN_ok E n
  obtain ⟨nd, h3, _⟩ := hu.alive
  have k1 : Rel s { s with w := (runInsp E.C j x s.w).2 } :=
    Rel.same (runInsp_silent E.C j x s.w hx (fun h => by rw [h.clean hx] at hneed; cases hneed)) rfl
  have hd := stopAll_dead hL _ _ _ hn a ha (lt_of_some h3)
  have he : notify E (lowN E n) td (j :: is) s = notify E (lowN E n) td is (stopAll (lowN E n).destroy (stops E j x s.w (runInsp E.C j x s.w).2.h)
      ⟨some (s.nodes.findIdx (fun nd => nd.kind = .insp j)), td⟩ { s with w := (runInsp E.C j x s.w).2 }).2 := by
    conv => lhs; unfold notify
    rw [hx]
    dsimp only
    rw [ite_eq_left hneed, hr]
    dsimp only
    rw [hn]
  rw [he] at h2
  obtain ⟨l, h4, h5⟩ := destroyed_silent (k1.trans (stopAll_rel hL _ _ _)) ((notify_rel E hL td is _).trans h2.rel) hu hd
  exact ⟨_, l, hd, rfl, h4, h5⟩

/-- If no callback destroys an effect, the runs of eager effects are those of `Pkg06Props08.lean`, whose theorems are
  about the requirements on `"update"` (sec-evaluateinspect). -/
theorem notify_runDirty (E : U P) (L : Low P) (hK : ∀ f b h, E.K f b h = []) (td : Bool) : ∀ (is : List Nat) (s : S P),
    notify E L td is s = ((runDirty E.C is s.w).1, { s with w := (runDirty E.C is s.w).2 })
  | [], _ => rfl
  | i :: is, s => by
    unfold notify runDirty
    cases s.w.insps[i]? with
    | none => exact notify_runDirty E L hK td is s
    | some x =>
      dsimp only
      split
      · have hs : ∀ h, stops E i x s.w h = [] := fun h => by simp [stops, hK]
        rw [hs]
        generalize runInsp E.C i x s.w = q
        obtain ⟨o, w⟩ := q
        cases o with
        | some e => rfl
        | none => exact notify_runDirty E L hK td is { s with w := w }
      · exact notify_runDirty E L hK td is s

theorem opS_opStep {α : Type} (E : U P) (L : Low P) (hK : ∀ f b h, E.K f b h = []) (m : M P α) (c : Cur) (s : S P) :
    opS E L m c s = ((opStep E.C m s.w).1, { s with w := { (opStep E.C m s.w).2 with h := keep s.w.h (opStep E.C m s.w).2.h } }) := by
  have hl : (after E.C.E m s.w).insps.length = s.w.insps.length := by simp [after]
  have hd : (after E.C.E m s.w).deferred = s.w.deferred := rfl
  unfold opS opStep settle
  dsimp only
  rw [hd, hl, notify_runDirty E L hK]
  by_cases h1 : changes (eqs E.C.E) s.w.σ (m s.w.h) = []
  · rw [ite_eq_left (Or.inl h1), ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : s.w.deferred = true
    · rw [ite_eq_left (Or.inr h2), ite_eq_left h2]
    · rw [ite_eq_right (by simp [h1, h2]), ite_eq_right h2]
      generalize runDirty E.C (List.range s.w.insps.length) (after E.C.E m s.w) = q
      obtain ⟨o, w⟩ := q
      cases o <;> rfl

/-- **From the next statement on (inspect.destroy).** If the call of `unmount`, or of the function that
  `$effect.root` returned, for the effect `a` completes normally, then `a` is destroyed, and the rest `k` of the
  program that called it causes no event of the `$inspect` effects that were below `a`, whatever it does. -/
theorem destroy_then (E : U P) (hm : E.mode.live = true) (n : Nat) (a : Nat) (k : Except Err (XJ P) → Pg P) (c : Cur) (s : S P) {i : Nat}
    (hu : Under s a i) (hn : ((lowN E n).destroy a c s).1 = none) :
    ∃ s1 l, s1.isDead a = true ∧ runPg E (lowN E n) (.destroy a k) c s = runPg E (lowN E n) (k (.ok .undef)) c s1 ∧
      (runPg E (lowN E n) (.destroy a k) c s).2.w.trace = s1.w.trace ++ l ∧ ∀ e ∈ l, ¬ e.of i := by
  obtain ⟨_, h2⟩ : E.mode.dev = true ∧ E.mode.server = false := by simpa [Mode.live] using hm
  obtain ⟨nd, h3, _⟩ := hu.alive
  have hL := lowN_ok E n
  have hd : (leave s ((lowN E n).destroy a c s).2).isDead a = true := hL.dead a c s hn (lt_of_some h3)
  have he : runPg E (lowN E n) (.destroy a k) c s = runPg E (lowN E n) (k (.ok .undef)) c (leave s ((lowN E n).destroy a c s).2) := by
    conv => lhs; unfold runPg
    rw [ite_eq_right (by simp [h2])]
    dsimp only
    rw [hn]; rfl
  obtain ⟨l, h4, h5⟩ := destroyed_silent ((hL.destroy a c s).trans (Rel.leave s _)) (runPg_rel E hL (k (.ok .undef)) c _) hu hd
  exact ⟨_, l, hd, he, by rw [he]; exact h4, h5⟩

/-- **When an effect runs again (inspect.destroy, step 3 of sec-runeffect).** Its children are destroyed first; after
  that, in the teardown function and in the new run, there is no event of the `$inspect` effects that its last run
  evaluated, in the effect itself or below its other children (`b` is the child). -/
theorem rerun_silent (E : U P) (n a e : Nat) (x : Pkg06Props08.Eff P) (s : S P) {b i : Nat} {nb : Node} (h : s.nodes[b]? = some nb)
    (hp : nb.parent = some a) (hr : nb.kind ≠ .root) (hu : Under s b i)
    (hn : (killAll (lowN E n).destroy (s.kids a) ⟨some a, false⟩ s).1 = none) :
    ∃ l, (runE E (lowN E n) a e x s).2.w.trace = (killAll (lowN E n).destroy (s.kids a) ⟨some a, false⟩ s).2.w.trace ++ l ∧ ∀ e ∈ l, ¬ e.of i := by
  obtain ⟨nd, h1, hd⟩ := hu.alive
  rw [h] at h1; cases h1
  obtain ⟨_, l, k1, k2⟩ := (runE_after E (lowN_ok E n) a e x s).silent
  exact ⟨l, k1, (k2 i (below_off (lowN_ok E n) a ⟨some a, false⟩ s hn h hd hp hr hu)).2⟩

end SvelteReactivity.Pkg06Props09
