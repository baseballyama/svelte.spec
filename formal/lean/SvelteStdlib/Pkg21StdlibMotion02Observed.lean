/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-02: the theorems of
  Pkg21StdlibMotion02Proofs.lean about reactions, stated on the program and its log only.
  `reduced_reactive` speaks of the reads that the state keeps for an effect; here they are the reads
  of its last run in the log (`obs_reach`), which the generated tests compare with the reference, and
  the effect exists and is not destroyed because the program has no operation that destroys it.
  `effect_reads` shows that the hypothesis holds for every effect whose function reads `current` first.
-/
import SvelteStdlib.Pkg21StdlibMotion02Proofs

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg21StdlibMotion02

open Subscriber

/-- The reads of the last run of the effect `e` in a log; none if it has not run. -/
def lastRun (log : List Entry) (e : Nat) : List (Rd × Val) :=
  log.foldl (fun acc en => match en with | .run e' r _ => if e' = e then r else acc | _ => acc) []

/-- The reads of the last evaluation of the derived `d` in a log. -/
def lastEval (log : List Entry) (d : Nat) : List (Rd × Val) :=
  log.foldl (fun acc en => match en with | .eval d' r _ => if d' = d then r else acc | _ => acc) []

theorem lastRun_run (log : List Entry) (e' : Nat) (r : List (Rd × Val)) (b : Bool) (e : Nat) :
    lastRun (log ++ [.run e' r b]) e = if e' = e then r else lastRun log e := by simp [lastRun, List.foldl_append]
theorem lastRun_eval (log : List Entry) (d : Nat) (r : List (Rd × Val)) (b : Bool) (e : Nat) :
    lastRun (log ++ [.eval d r b]) e = lastRun log e := by simp [lastRun, List.foldl_append]
theorem lastEval_eval (log : List Entry) (d' : Nat) (r : List (Rd × Val)) (b : Bool) (d : Nat) :
    lastEval (log ++ [.eval d' r b]) d = if d' = d then r else lastEval log d := by simp [lastEval, List.foldl_append]
theorem lastEval_run (log : List Entry) (e : Nat) (r : List (Rd × Val)) (b : Bool) (d : Nat) :
    lastEval (log ++ [.run e r b]) d = lastEval log d := by simp [lastEval, List.foldl_append]

/-- The reads that the state keeps for each derived are those of its last evaluation in the log. -/
def ObsD (w : World) : Prop := ∀ d, ((w.ders[d]?).elim [] (·.reads)) = lastEval w.log d

/-- The same for effects and their runs. -/
def ObsE (w : World) : Prop := ∀ e, ((w.effs[e]?).elim [] (·.reads)) = lastRun w.log e

/-- What the parts of an operation that run no effect preserve. -/
structure Keep (w w' : World) : Prop where
  effs : w'.effs = w.effs
  run : ∀ e, lastRun w'.log e = lastRun w.log e
  len : w'.ders.length = w.ders.length
  der : ObsD w → ObsD w'

theorem Keep.of {w w' : World} (he : w'.effs = w.effs) (hd : w'.ders = w.ders) (hl : w'.log = w.log) : Keep w w' :=
  ⟨he, fun _ => by rw [hl], by rw [hd], fun h => by unfold ObsD; rw [hd, hl]; exact h⟩

theorem Keep.refl (w : World) : Keep w w := Keep.of rfl rfl rfl
theorem Keep.trans {a b c : World} (h : Keep a b) (k : Keep b c) : Keep a c :=
  ⟨k.effs.trans h.effs, fun e => (k.run e).trans (h.run e), k.len.trans h.len, fun x => k.der (h.der x)⟩

theorem foldl_keep {α : Type} (f : World → α → World) (hf : ∀ w a, Keep w (f w a)) (l : List α) (w : World) :
    Keep w (l.foldl f w) := foldl_rel Keep Keep.refl Keep.trans f hf l w

theorem subStep_keep (w : World) (p : SOp) (i : Nat) : Keep w (subStep w p i) := Keep.of rfl rfl rfl

theorem tearAll_keep (w : World) (is : List Nat) : Keep w (tearAll w is) := foldl_keep _ (fun w i => subStep_keep w _ i) is w

theorem tearIf_keep (w : World) (b : Bool) (is : List Nat) : Keep w (if b then tearAll w is else w) := by
  split
  · exact tearAll_keep w is
  · exact Keep.refl w

theorem runTasks_keep (w : World) (skip : List Nat) : Keep w (runTasks w skip) :=
  foldl_keep _ (fun w i => by
    split
    · exact Keep.refl w
    · exact subStep_keep w _ i) _ w

theorem dispatch_keep (w : World) (i : Nat) : Keep w (dispatch w i) := by
  unfold dispatch; split
  · exact foldl_keep _ (fun w i => subStep_keep w _ i) _ w
  · exact Keep.refl w

theorem setDer_keep (w : World) (d : Nat) (D D' : Der) (hd : w.ders[d]? = some D) (h : D'.reads = D.reads) :
    Keep w (setDer w d D') := by
  refine ⟨rfl, fun _ => rfl, by simp [setDer], fun ho j => ?_⟩
  have := ho j
  simp only [setDer, List.getElem?_set]
  split
  · rename_i e; subst e
    simp only [hd, Option.elim] at this
    simp [(List.getElem?_eq_some_iff.mp hd).1, h, this]
  · exact this

theorem readCur_keep (a : Acc) (i : Nat) (t : Bool) : Keep a.w (readCur a i t).w := by
  unfold readCur
  cases a.w.insts[i]? with
  | none => exact Keep.refl _
  | some o => dsimp only; split; exact subStep_keep _ _ _; exact Keep.refl _

theorem exec_keep (rd : World → Nat → World × Val) (hrd : ∀ w d, Keep w (rd w d).1) : ∀ (b : Body) (a : Acc),
    Keep a.w (exec rd b a).1.w
  | .ret _, a => Keep.refl _
  | .cur i t x y, a => by
    unfold exec; dsimp only; split
    · exact (readCur_keep a i t).trans (exec_keep rd hrd x _)
    · exact (readCur_keep a i t).trans (exec_keep rd hrd y _)
  | .st s x y, a => by
    unfold exec; dsimp only; split
    · exact (exec_keep rd hrd x { a with deps := a.dep (.st s), reads := _ })
    · exact (exec_keep rd hrd y { a with deps := a.dep (.st s), reads := _ })
  | .der d x y, a => by
    unfold exec; dsimp only; split
    · exact (hrd a.w d).trans (exec_keep rd hrd x { ({ a with w := (rd a.w d).1 } : Acc) with deps := _, reads := _ })
    · exact (hrd a.w d).trans (exec_keep rd hrd y { ({ a with w := (rd a.w d).1 } : Acc) with deps := _, reads := _ })

theorem refresh_keep (w : World) (d : Nat) : Keep w (refresh w d) := by
  unfold refresh; split
  · exact Keep.refl w
  · rename_i D hd; split
    · dsimp only
      have h := (tearIf_keep w D.on D.subs).trans
        (exec_keep (fun w _ => (w, none)) (fun w _ => Keep.refl w) D.body { w := if D.on then tearAll w D.subs else w })
      revert h
      generalize exec (fun w _ => (w, none)) D.body { w := if D.on then tearAll w D.subs else w } = r
      intro h
      refine h.trans ⟨rfl, fun e => lastRun_eval _ _ _ _ e, by simp [setDer], fun ho j => ?_⟩
      have hlt : d < r.1.w.ders.length := by rw [h.len]; exact (List.getElem?_eq_some_iff.mp hd).1
      rw [lastEval_eval]
      simp only [setDer, List.getElem?_set]
      split
      · simp [hlt]
      · exact ho j
    · exact Keep.refl w

theorem connect_keep (w : World) (d : Nat) (old : Der) : Keep w (connect w d old) := by
  unfold connect; split
  · exact Keep.refl w
  · rename_i D hd; split
    · exact Keep.refl w
    · split
      · exact setDer_keep w d D _ hd rfl
      · dsimp only
        have h0 := (tearIf_keep w D.on D.subs).trans
          (foldl_keep (subStep · (.sub true)) (fun w i => subStep_keep w _ i) D.subs (if D.on then tearAll w D.subs else w))
        refine h0.trans (setDer_keep _ d D _ ?_ rfl)
        show (subAll _ _).ders[d]? = _
        rw [subAll_ders]; split
        · rw [tearAll_ders]; exact hd
        · exact hd

theorem readDer_keep (w : World) (d : Nat) : Keep w (readDer w d).1 := by
  unfold readDer; split
  · exact Keep.refl w
  · exact (refresh_keep w d).trans (connect_keep _ d _)

theorem disconnect_keep (w : World) (d : Nat) : Keep w (disconnect w d) := by
  unfold disconnect; split
  · exact Keep.refl w
  · rename_i D hd; split
    · refine (tearIf_keep w D.on D.subs).trans (setDer_keep _ d D _ ?_ rfl)
      split
      · rw [tearAll_ders]; exact hd
      · exact hd
    · exact Keep.refl w

theorem disconnectAll_keep (w : World) : Keep w (disconnectAll w) := foldl_keep _ disconnect_keep _ w

theorem checkDeps_keep : ∀ (ps : List (Dep × Nat)) (w : World), Keep w (checkDeps w ps).1
  | [], w => Keep.refl w
  | (p, v) :: ps, w => by
    cases p with
    | der d =>
      simp only [checkDeps]; split
      · exact (refresh_keep w d).trans (checkDeps_keep ps _)
      · exact refresh_keep w d
    | ver i => simp only [checkDeps]; split; exact checkDeps_keep ps w; exact Keep.refl w
    | st x => simp only [checkDeps]; split; exact checkDeps_keep ps w; exact Keep.refl w

/-- The two parts of the invariant. -/
def Obs (w : World) : Prop := ObsD w ∧ ObsE w

theorem Keep.obs {w w' : World} (h : Keep w w') (ho : Obs w) : Obs w' :=
  ⟨h.der ho.1, fun e => by rw [h.effs, h.run]; exact ho.2 e⟩

theorem Obs.congr {a b : World} (h : Obs a) (he : b.effs = a.effs) (hd : b.ders = a.ders) (hl : b.log = a.log) : Obs b :=
  (Keep.of he hd hl).obs h

/-- The effect `e` after its run: the reads of the log entry, and the other effects as before. -/
theorem runEff_get (w : World) (e : Nat) (E : Efx) (he : w.effs[e]? = some E) :
    ∃ r, r = exec readDer E.body { w := tearAll w E.subs } ∧
      (runEff w e E).effs = w.effs.set e { E with ran := true, deps := r.1.deps, subs := r.1.subs, reads := r.1.reads } ∧
      (Obs w → Obs (runEff w e E)) := by
  refine ⟨_, rfl, ?_⟩
  unfold runEff; dsimp only
  have h := (tearAll_keep w E.subs).trans (exec_keep readDer readDer_keep E.body { w := tearAll w E.subs })
  revert h
  generalize exec readDer E.body { w := tearAll w E.subs } = r
  intro h
  have hd := disconnectAll_keep { r.1.w with
    effs := r.1.w.effs.set e { E with ran := true, deps := r.1.deps, subs := r.1.subs, reads := r.1.reads },
    log := r.1.w.log ++ [.run e r.1.reads r.2] }
  refine ⟨by rw [hd.effs]; simp only [h.effs], fun ho => hd.obs ⟨fun d => ?_, fun j => ?_⟩⟩
  · rw [lastEval_run]; exact h.der ho.1 d
  · rw [lastRun_run]
    have hlt := (List.getElem?_eq_some_iff.mp he).1
    simp only [h.effs, List.getElem?_set]
    split
    · simp [hlt]
    · rw [h.run]; exact ho.2 j

theorem visit_obs (w : World) (e : Nat) (ho : Obs w) : Obs (visit w e) := by
  unfold visit; split
  · exact ho
  · rename_i E he; split
    · split
      · dsimp only
        have hs := checkDeps_keep E.deps w
        split
        · obtain ⟨_, _, _, h⟩ := runEff_get _ e E (by rw [hs.effs]; exact he)
          exact h (hs.obs ho)
        · exact hs.obs ho
      · obtain ⟨_, _, _, h⟩ := runEff_get w e E he
        exact h ho
    · exact ho

theorem visits_obs : ∀ (l : List Nat) (w : World), Obs w → Obs (l.foldl visit w)
  | [], _, h => h
  | a :: l, w, h => visits_obs l _ (visit_obs w a h)

theorem flush_obs (w : World) (ho : Obs w) : Obs (flush w) := by
  unfold flush; split
  · exact ((runTasks_keep _ []).obs (visits_obs _ _ ((runTasks_keep w w.late).obs ho))).congr rfl rfl rfl
  · exact ho

theorem elim_append {α β : Type} (l : List α) (x : α) (f : α → List β) (hx : f x = []) (j : Nat) :
    (((l ++ [x])[j]?).elim [] f) = (l[j]?).elim [] f := by
  rw [List.getElem?_append]
  split
  · rfl
  · rename_i h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    cases hk : j - l.length with
    | zero => simp [hx]
    | succ n => simp

theorem construct_keep (w : World) (c : String × String) (q : String) (fb : Option Bool) (m : String → Bool) :
    Keep w (construct w c q fb m) := by
  unfold construct; split
  · exact Keep.of rfl rfl rfl
  · split <;> exact Keep.of rfl rfl rfl

theorem step_obs (w : World) (o : Op) (ho : Obs w) : Obs (step w o).1 := by
  cases o with
  | new q fb m =>
    simp only [step]; split
    · exact (construct_keep _ _ _ _ _).obs ho
    · exact ho
  | host i b => exact ho.congr rfl rfl rfl
  | change i =>
    have h := (dispatch_keep w i).obs ho
    simp only [step]; split
    · exact h
    · exact h.congr rfl rfl rfl
  | effect b => exact ⟨ho.1, fun e => (elim_append w.effs _ (·.reads) rfl e).trans (ho.2 e)⟩
  | destroy e =>
    simp only [step]; split
    · rename_i E he
      have h : Obs { tearAll w E.subs with effs := w.effs.set e { E with alive := false, subs := [], deps := [] } } := by
        have h1 := (tearAll_keep w E.subs).obs ho
        refine ⟨h1.1, fun j => ?_⟩
        rw [← h1.2 j, (tearAll_keep w E.subs).effs]
        simp only [List.getElem?_set]
        split
        · rename_i hj; subst hj; rw [he]; simp [(List.getElem?_eq_some_iff.mp he).1]
        · rfl
      exact ((disconnectAll_keep _).obs h).congr rfl rfl rfl
    · exact ho
  | derived b => exact ⟨fun d => (elim_append w.ders _ (·.reads) rfl d).trans (ho.1 d), ho.2⟩
  | readDer d => exact ((refresh_keep w d).obs ho).congr rfl rfl rfl
  | state b => exact ho.congr rfl rfl rfl
  | set x b =>
    simp only [step]; split
    · split
      · exact ho
      · exact ho.congr rfl rfl rfl
    · exact ho
  | flush => exact flush_obs w ho
  | _ => exact ho

theorem after_obs : ∀ (ops : List Op) (w : World), Obs w → Obs (after w ops)
  | [], _, h => h
  | o :: ops, w, h => after_obs ops _ (step_obs w o h)

/-- After every program, the reads that the state keeps for an effect or a derived are those of its last
    run or evaluation in the log. -/
theorem obs_reach (v : Variant) (m : String → Bool) (fifo : Bool) (ops : List Op) : Obs (reach v m fifo ops) := by
  refine after_obs ops _ ?_
  cases v
  · rw [init_client]; exact ⟨fun _ => by simp [lastEval], fun _ => by simp [lastRun]⟩
  · rw [init_server]; exact ⟨fun _ => by simp [lastEval], fun _ => by simp [lastRun]⟩

/-! ### Only `destroy` ends an effect -/

/-- The effect `e`, if it exists, is alive. -/
def Live (w : World) (e : Nat) : Prop := ∀ E, w.effs[e]? = some E → E.alive = true

theorem step_live (w : World) (o : Op) (e : Nat) (ho : o ≠ .destroy e) (h : Live w e) : Live (step w o).1 e := by
  have same : ∀ {w' : World}, w'.effs = w.effs → Live w' e := fun he E hE => h E (by rw [← he]; exact hE)
  cases o with
  | new q fb m =>
    simp only [step]; split
    · exact same (construct_keep _ _ _ _ _).effs
    · exact h
  | change i =>
    simp only [step]; split
    · exact same (dispatch_keep w i).effs
    · exact same (dispatch_keep w i).effs
  | effect b =>
    intro E hE
    rcases append_cases hE with hE | rfl
    · exact h E hE
    · rfl
  | destroy j =>
    have hj : j ≠ e := fun x => ho (by rw [x])
    simp only [step]; split
    · intro E hE
      have hE : (disconnectAll _).effs[e]? = some E := hE
      rw [(disconnectAll_keep _).effs] at hE
      simp only [List.getElem?_set, ite_eq_right hj] at hE
      exact h E hE
    · exact h
  | readDer d => exact same (refresh_keep w d).effs
  | set x b =>
    simp only [step]; split
    · split <;> exact h
    · exact h
  | flush =>
    intro E hE
    have := (flush_fext w).alive e
    rw [show (flush w).effs[e]? = some E from hE] at this
    cases hx : w.effs[e]? with
    | none => simp [hx] at this
    | some E' => simp only [hx, Option.map_some, Option.some.injEq] at this; rw [this]; exact h E' hx
  | _ => exact h

theorem after_live (e : Nat) : ∀ (ops : List Op) (w : World), Op.destroy e ∉ ops → Live w e → Live (after w ops) e
  | [], _, _, h => h
  | o :: ops, w, hn, h => after_live e ops _ (fun x => hn (List.mem_cons_of_mem _ x))
      (step_live w o e (fun x => hn (by rw [x]; exact List.mem_cons_self)) h)

theorem reach_live (v : Variant) (m : String → Bool) (fifo : Bool) (ops : List Op) (e : Nat) (hn : Op.destroy e ∉ ops) :
    Live (reach v m fifo ops) e := by
  refine after_live e ops _ hn ?_
  cases v
  · rw [init_client]; intro E h; simp at h
  · rw [init_server]; intro E h; simp at h

/-- **lib.motion.reduced.reactive**, stated on the program and its log only: on the client, if the last run
    of an effect read `prefersReducedMotion.current` outside `untrack`, then the list of
    `prefersReducedMotion` dispatches a `change` event and, after any operations, a flush follows,
    the effect has run again, provided that the program does not destroy it. The event is
    dispatched while no function runs. -/
theorem reduced_reactive_observed (m : String → Bool) (fifo : Bool) (ops ops' : List Op) (i e : Nat) (b : Bool)
    (hi : reducedMotion (reach .client m fifo ops) = some i)
    (hr : (Rd.cur i true, some b) ∈ lastRun (reach .client m fifo ops).log e)
    (hn : Op.destroy e ∉ ops) (hn' : Op.destroy e ∉ ops') :
    runs (reach .client m fifo ops) e < runs (reach .client m fifo (ops ++ .change i :: (ops' ++ [.flush]))) e := by
  have ho := (obs_reach .client m fifo ops).2 e
  cases hE : (reach .client m fifo ops).effs[e]? with
  | none => rw [hE] at ho; simp only [Option.elim] at ho; rw [← ho] at hr; simp at hr
  | some E =>
    rw [hE] at ho; simp only [Option.elim] at ho
    refine (reduced_reactive m fifo ops ops' i e E b hi hE (reach_live _ _ _ _ _ hn _ hE) (by rw [ho]; exact hr)).resolve_right ?_
    rintro ⟨E', h1, h2⟩
    have := reach_live .client m fifo (ops ++ .change i :: (ops' ++ [.flush])) e (by simp [hn, hn']) E' h1
    rw [h2] at this; cases this

/-- The same for a derived, evaluated again by the next read of it. -/
theorem reduced_reactive_derived_observed (m : String → Bool) (fifo : Bool) (ops ops' : List Op) (i d : Nat) (b : Bool)
    (hi : reducedMotion (reach .client m fifo ops) = some i)
    (hr : (Rd.cur i true, some b) ∈ lastEval (reach .client m fifo ops).log d) :
    evals (reach .client m fifo ops) d < evals (reach .client m fifo (ops ++ .change i :: (ops' ++ [.readDer d]))) d := by
  have ho := (obs_reach .client m fifo ops).1 d
  cases hD : (reach .client m fifo ops).ders[d]? with
  | none => rw [hD] at ho; simp only [Option.elim] at ho; rw [← ho] at hr; simp at hr
  | some D =>
    rw [hD] at ho; simp only [Option.elim] at ho
    exact reduced_reactive_derived m fifo ops ops' i d D b hi hD (by rw [ho]; exact hr)

/-! ### The hypothesis holds for every effect that reads `current` -/

theorem exec_reads (rd : World → Nat → World × Val) : ∀ (b : Body) (a : Acc), ∀ x ∈ a.reads, x ∈ (exec rd b a).1.reads
  | .ret _, _, _, h => h
  | .cur i t p q, a, x, h => by
    have h' : x ∈ (readCur a i t).reads := by
      unfold readCur
      refine List.mem_append_left _ ?_
      split
      · split <;> exact h
      · exact h
    unfold exec; dsimp only; split
    · exact exec_reads rd p _ x h'
    · exact exec_reads rd q _ x h'
  | .st s p q, a, x, h => by
    unfold exec; dsimp only; split
    · exact exec_reads rd p _ x (List.mem_append_left _ h)
    · exact exec_reads rd q _ x (List.mem_append_left _ h)
  | .der d p q, a, x, h => by
    unfold exec; dsimp only; split
    · exact exec_reads rd p _ x (List.mem_append_left _ h)
    · exact exec_reads rd q _ x (List.mem_append_left _ h)

theorem visit_other (w : World) (a e : Nat) (h : a ≠ e) : (visit w a).effs[e]? = w.effs[e]? := by
  unfold visit; split
  · rfl
  · rename_i E he; split
    · split
      · dsimp only
        have hs := checkDeps_keep E.deps w
        split
        · obtain ⟨_, _, h1, _⟩ := runEff_get _ a E (by rw [hs.effs]; exact he)
          rw [h1, hs.effs]; simp only [List.getElem?_set, ite_eq_right h]
        · rw [hs.effs]
      · obtain ⟨_, _, h1, _⟩ := runEff_get w a E he
        rw [h1]; simp only [List.getElem?_set, ite_eq_right h]
    · rfl

theorem visits_other (e : Nat) : ∀ (l : List Nat) (w : World), e ∉ l → (l.foldl visit w).effs[e]? = w.effs[e]?
  | [], _, _ => rfl
  | a :: l, w, h => (visits_other e l _ (fun x => h (List.mem_cons_of_mem _ x))).trans
      (visit_other w a e (fun x => h (by rw [x]; exact List.mem_cons_self)))

/-- After any program, a new effect whose function reads `prefersReducedMotion.current` first, whatever it
    does with the value: the next flush runs it, and the log has the read. So
    `reduced_reactive_observed` applies to it. -/
theorem effect_reads (m : String → Bool) (fifo : Bool) (ops : List Op) (i : Nat) (t f : Body)
    (hi : reducedMotion (reach .client m fifo ops) = some i) :
    ∃ b, (Rd.cur i true, some b) ∈ lastRun (reach .client m fifo (ops ++ [.effect (.cur i true t f), .flush])).log
      (reach .client m fifo ops).effs.length := by
  have ho := (obs_reach .client m fifo (ops ++ [.effect (.cur i true t f), .flush])).2 (reach .client m fifo ops).effs.length
  obtain ⟨h1, hv, o, hio, _, ⟨l, hl, _⟩, _⟩ := reduced_object .client m fifo ops
  rw [h1] at hi; cases hi
  have hw : reach .client m fifo (ops ++ [.effect (.cur 0 true t f), .flush]) =
      flush (step (reach .client m fifo ops) (.effect (.cur 0 true t f))).1 := by
    show after _ _ = _
    rw [after_append]; rfl
  rw [← ho, hw]
  generalize reach .client m fifo ops = w at hv hio ⊢
  simp only [flush, step, ensureBatch, hv]
  rw [(runTasks_keep _ []).effs]
  simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize hw0 : runTasks _ w.late = w0
  have k0 := runTasks_keep { w with v := .client, effs := w.effs ++ [{ body := .cur 0 true t f }], sched := w.fifo } w.late
  have s0 := (runTasks_same { w with v := .client, effs := w.effs ++ [{ body := .cur 0 true t f }], sched := w.fifo } w.late).ext.i.val 0
  rw [hw0] at k0 s0
  have he := visits_other w.effs.length (List.range w.effs.length) w0 (by simp)
  have s1 := (visits_fext (List.range w.effs.length) w0).ext.i.val 0
  rw [k0.effs] at he
  have hval : value ((List.range w.effs.length).foldl visit w0) 0 = some l.matches_ := by
    show Option.bind _ _ = _
    rw [s1, s0]
    show (w.insts[0]?).bind _ = _
    rw [hio]; simp [Inst.value, hl]
  revert he hval
  generalize (List.range w.effs.length).foldl visit w0 = w1
  intro he hval
  have he : w1.effs[w.effs.length]? = some { body := .cur 0 true t f } := by rw [he]; simp
  have hvis : visit w1 w.effs.length = runEff w1 w.effs.length { body := .cur 0 true t f } := by simp [visit, he]
  obtain ⟨r, hr, h2, _⟩ := runEff_get w1 _ _ he
  rw [hvis, h2]
  simp only [List.getElem?_set, (List.getElem?_eq_some_iff.mp he).1, ite_true, Option.elim]
  have hmem : (Rd.cur 0 true, some l.matches_) ∈ (readCur { w := tearAll w1 [] } 0 true).reads := by
    refine List.mem_append_right _ (List.mem_singleton.mpr ?_)
    have s2 := (readCur_ok { w := tearAll w1 [] } 0 true (accOk_start _)).1.ext.i.val 0
    have s3 : value (readCur { w := tearAll w1 [] } 0 true).w 0 = some l.matches_ := s2.trans hval
    simp only [Prod.mk.injEq, true_and]
    exact s3.symm
  refine ⟨l.matches_, ?_⟩
  rw [hr]
  unfold exec; dsimp only; split
  · exact exec_reads _ _ _ _ hmem
  · exact exec_reads _ _ _ _ hmem

end Pkg21StdlibMotion02
end SvelteStdlib
