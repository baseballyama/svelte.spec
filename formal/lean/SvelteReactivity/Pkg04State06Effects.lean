/-
  Annex D.1, package 04-state-06: writes of effects.

  * `Write`, `write_ok`: where CheckMutation passes (outside every reaction, in an effect, inside `untrack`), a write whose
    operands complete does not throw `state_unsafe_mutation`, whatever its target is.
  * `effect_write_ok`, `handler_write_ok` (req state.unsafe-mutation.effect-ok), `untrack_write_ok` (req
    state.unsafe-mutation.untrack): every write at which an effect, an event handler or `untrack(fn)` arrives, also in
    programs that read deriveds that the check applies to, which `effect_ok`, `handler_ok` and `untrack_ok` leave out.
  * `execEff_marks`, `effect_reruns` (req state.module.import-reactive, req state.passing.proxy, req state.passing.accessor):
    `handler_reruns` for a write that an effect makes. `asg_changes`, `prop_changes`, `delete_changes`,
    `length_assign_changes` and `push_call_changes` give its hypothesis for each kind of change, in an effect and
    outside every reaction.

  Clause references: sec-state-unsafe-mutation, sec-checkmutation, sec-state-passing, sec-state-modules-runtime, sec-set,
  sec-markreactions, sec-scheduleeffect, sec-updatereaction.
-/
import SvelteReactivity.Pkg04State06Changes

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {J : JS P} {loaded : Bool} {eq : Nat → SV P → SV P → Bool}

/-! ### Writes where CheckMutation passes -/

/-- The evaluation of `w` from `h` is a write whose operands complete: an assignment of a name, an assignment of a property
  or of a state field, `delete` or `push`, to state that the run created or not (`Foreign` has the second part). -/
inductive Write (E : Env P) (J : JS P) (loaded : Bool) (eq : Nat → SV P → SV P → Bool) (ρ : Rho P) (h : H P)
    (σ : Nat → SV P) : Nat → Tm P → Prop
  | var {n x : Nat} {e : Tm P} {v : LV P} {h1 : H P} {σ1 : Nat → SV P} :
      Runs E J loaded eq n e ρ h σ v h1 σ1 → Write E J loaded eq ρ h σ (n + 1) (.asg x e)
  | set {n : Nat} {o e : Tm P} {k : PKey} {ov v : LV P} {h1 h2 : H P} {σ1 σ2 : Nat → SV P} :
      Runs E J loaded eq n o ρ h σ ov h1 σ1 → Runs E J loaded eq n e ρ h1 σ1 v h2 σ2 →
      Write E J loaded eq ρ h σ (n + 1) (.set o k e)
  | del {n : Nat} {o : Tm P} {k : PKey} {ov : LV P} {h1 : H P} {σ1 : Nat → SV P} :
      Runs E J loaded eq n o ρ h σ ov h1 σ1 → Write E J loaded eq ρ h σ (n + 1) (.del o k)
  | push {n : Nat} {o e : Tm P} {ov v : LV P} {h1 h2 : H P} {σ1 σ2 : Nat → SV P} :
      Runs E J loaded eq n o ρ h σ ov h1 σ1 → Runs E J loaded eq n e ρ h1 σ1 v h2 σ2 →
      Write E J loaded eq ρ h σ (n + 1) (.push o e)

theorem notUnsafe_bind {α β : Type} {m : M P α} {f : α → M P β} {h h1 : H P} {σ σ1 : Nat → SV P} {a : α} {A : List (Prg.Act (SV P))}
    (hm : (m h).exec eq σ = (.ok a h1, A, σ1)) (hf : NotUnsafe ((f a h1).exec eq σ1).1) :
    NotUnsafe ((M.bind m f h).exec eq σ).1 := by
  rw [bind_ok hm]; exact hf

theorem runs_same (hE : EnvKeeps E) (hF : EnvFresh E) {n : Nat} {t : Tm P} {ρ : Rho P} {h h' : H P} {σ σ' : Nat → SV P} {v : LV P}
    (hr : Runs E J loaded eq n t ρ h σ v h' σ') : SameRun h h' := by
  obtain ⟨A, hr⟩ := hr
  have := Prg.All.exec eq σ _ ((op_evalT (J := J) (loaded := loaded) ⟨hE, hF⟩ n t ρ).keeps h)
  rw [hr] at this; exact this

theorem quiet_exec {α : Type} {m : M P α} (hm : Ev QuietAt m) {h : H P} (hf : Free h) (σ : Nat → SV P) :
    NotUnsafe ((m h).exec eq σ).1 := (Prg.All.exec eq σ _ (hm h hf)).2

theorem quiet_toJs (E : Env P) (hE : EnvQuiet E) (v : LV P) : Ev QuietAt (toJs v) := by
  unfold toJs; split
  · exact (prm_quiet hE).pure _
  · exact (prm_quiet hE).typeError

theorem quiet_writeB (hE : EnvQuiet E) (w : Option (LV P)) (v : XJ P) : Ev QuietAt (writeB E w v) := by
  unfold writeB; split
  · exact quiet_bind (fun _ => (prm_quiet hE).pure _) ((prm_quiet hE).setVarX _ _ _)
  · exact (prm_quiet hE).typeError

/-- **Where CheckMutation passes, no write throws `state_unsafe_mutation`** (req state.unsafe-mutation.effect-ok, req
  state.unsafe-mutation.untrack): in every memory in which no reaction runs, an effect runs, or Untracking is true and the
  reaction is not an eager effect (`Free`), for every target, and with any program as an operand. -/
theorem write_ok (hE : EnvQuiet E) (hK : EnvKeeps E) (hF : EnvFresh E) {n : Nat} {w : Tm P} {ρ : Rho P} {h : H P} {σ : Nat → SV P} (hf : Free h)
    (hw : Write E J loaded eq ρ h σ n w) : NotUnsafe ((evalT E J loaded n w ρ h).exec eq σ).1 := by
  have L := prm_quiet hE
  have G := lg_quiet (J := J) (loaded := loaded) hE
  cases hw with
  | var he =>
    have f1 := hf.same (runs_same hK hF he)
    obtain ⟨A, he⟩ := he
    exact notUnsafe_bind he (quiet_exec (quiet_bind (fun v => quiet_writeB hE _ v) (quiet_toJs E hE _)) f1 _)
  | set ho he =>
    have f2 := (hf.same (runs_same hK hF ho)).same (runs_same hK hF he)
    obtain ⟨A, ho⟩ := ho; obtain ⟨B, he⟩ := he
    refine notUnsafe_bind ho (notUnsafe_bind he (quiet_exec (quiet_bind (fun v => ?_) (quiet_toJs E hE _)) f2 _))
    unfold setP; split
    · exact quiet_bind (fun _ => L.pure _) (G.setVal _ _ _)
    · exact quiet_bind (fun _ => L.pure _) (quiet_writeB hE _ v)
    · exact L.typeError
  | del ho =>
    have f1 := hf.same (runs_same hK hF ho)
    obtain ⟨A, ho⟩ := ho
    refine notUnsafe_bind ho (quiet_exec ?_ f1 _)
    unfold delP; split
    · exact quiet_bind (fun _ => L.pure _) (G.delVal _ _)
    · exact L.typeError
  | push ho he =>
    have f2 := (hf.same (runs_same hK hF ho)).same (runs_same hK hF he)
    obtain ⟨A, ho⟩ := ho; obtain ⟨B, he⟩ := he
    exact notUnsafe_bind ho (notUnsafe_bind he (quiet_exec
      (quiet_bind (fun w => quiet_bind (fun v => quiet_bind (fun _ => L.pure _) (G.pushVal _ _)) (quiet_toJs E hE _)) (quiet_toJs E hE _)) f2 _))

section
variable {n n' : Nat} {t w : Tm P} {ρ ρ' : Rho P} {h h' : H P} {σ σ' : Nat → SV P}

/-- **Every write of an effect passes** (req state.unsafe-mutation.effect-ok). The effect runs any program `t`, which may
  read deriveds of any component; at each write at which the evaluation arrives, in the effect or in a function or a
  getter that it calls, the write does not throw `state_unsafe_mutation`. -/
theorem effect_write_ok (hE : EnvQuiet E) (hK : EnvKeeps E) (hF : EnvFresh E) (hO : EnvOwn E) (c : Option Mode) (hv : Versions h)
    (hr : Reaches E J loaded eq n' w ρ' h' σ' n t ρ (beginRun (kindIn (runesFlag loaded c) .effect) h) σ)
    (hw : Write E J loaded eq ρ' h' σ' n' w) : NotUnsafe ((evalT E J loaded n' w ρ' h').exec eq σ').1 := by
  have hk : kindIn (runesFlag loaded c) .effect = .effect := by unfold kindIn; split <;> rfl
  rw [hk] at hr
  exact write_ok hE hK hF (Free.same (.inr (.inl rfl)) (reaches_own hO hr (ownInv_begin hv _)).2.2) hw

/-- **Every write of an event handler, or of other code outside every reaction, passes** (req
  state.unsafe-mutation.effect-ok), also when it reads deriveds. -/
theorem handler_write_ok (hE : EnvQuiet E) (hK : EnvKeeps E) (hF : EnvFresh E) (hO : EnvOwn E) (hv : Versions h)
    (hr : Reaches E J loaded eq n' w ρ' h' σ' n t ρ (endRun h) σ) (hw : Write E J loaded eq ρ' h' σ' n' w) :
    NotUnsafe ((evalT E J loaded n' w ρ' h').exec eq σ').1 :=
  write_ok hE hK hF (Free.same (.inl rfl) (reaches_own hO hr ⟨fun _ hs => absurd hs List.not_mem_nil, hv, fun hrx => by cases hrx⟩).2.2) hw

/-- **Every write inside `untrack(fn)` passes** (req state.unsafe-mutation.untrack), in a run of any reaction that is not an
  eager effect, also when `fn` reads deriveds: `t` is the body of `fn`, and `h` the memory at the call. -/
theorem untrack_write_ok (hE : EnvQuiet E) (hK : EnvKeeps E) (hF : EnvFresh E) (hO : EnvOwn E) (hi : OwnInv h) (hk : h.rx ≠ some .eager)
    (hr : Reaches E J loaded eq n' w ρ' h' σ' n t ρ { h with untrack := true } σ) (hw : Write E J loaded eq ρ' h' σ' n' w) :
    NotUnsafe ((evalT E J loaded n' w ρ' h').exec eq σ').1 :=
  write_ok hE hK hF (Free.same (h := { h with untrack := true }) (.inr (.inr ⟨rfl, hk⟩)) (reaches_own hO hr ⟨hi.owned, hi.ver, hi.own⟩).2.2) hw

end

/-! ### A write of an effect marks the other effects that depend on the source -/

section marks
variable {g : Graph (SV P)}

theorem setBy_stays {r e : Nat} (hne : e ≠ r) {st : St (SV P)} (i : Nat) (v : SV P) (h : st.effStatus e ≠ .clean) :
    (setBy g r st i v).effStatus e ≠ .clean := by
  rw [setBy_status_ne g hne]; exact fun hc => h (set_effStatus_clean g st i v e hc)

/-- During the run of the effect `r`, an effect that is not clean does not become clean. -/
theorem execEff_stays {r e : Nat} (hne : e ≠ r) : ∀ (p : Eff (SV P)) (acc : List (Dep (SV P))) (ws : List Nat) (st : St (SV P)),
    st.effStatus e ≠ .clean → (execEff g r p acc ws st).1.effStatus e ≠ .clean
  | .done, _, _, _, h => h
  | .throw, _, _, _, h => h
  | .read s k, acc, ws, st, h => by simp only [execEff]; exact execEff_stays hne _ _ _ _ h
  | .readU s k, acc, ws, st, h => by simp only [execEff]; exact execEff_stays hne _ _ _ _ h
  | .write i v k, acc, ws, st, h => by simp only [execEff]; exact execEff_stays hne _ _ _ _ (setBy_stays hne i v h)

/-- The effect `e` depends on the source `s` and is in its [[Reactions]]. -/
def Linked (st : St (SV P)) (s e : Nat) : Prop := (∃ d ∈ st.effDeps e, d.sig = .src s) ∧ Rx.eff e ∈ st.ds.rx (.src s)

/-- A run of the effect `r` that changes the source `s` marks every other effect that depends on `s`, also when the run
  throws afterwards. -/
theorem execEff_marks {α : Type} (fin : α → Eff (SV P)) {r e s : Nat} (hne : e ≠ r) (he : e < g.nEff) :
    ∀ (p : Prg (SV P) α) (acc : List (Dep (SV P))) (ws : List Nat) (st : St (SV P)), Linked st s e → p.Changes g.srcEquals s st.src.val →
      (execEff g r (p.toEff fin) acc ws st).1.effStatus e ≠ .clean
  | .ret _, _, _, _, _, hc => hc.elim
  | .get t k, acc, ws, st, hl, hc => by
    simp only [Prg.toEff, execEff, getEff]
    exact execEff_marks fin hne he (k (st.src.val t)) _ _ _ hl hc
  | .peek t k, acc, ws, st, hl, hc => by
    simp only [Prg.toEff, execEff, getU]
    exact execEff_marks fin hne he (k (st.src.val t)) _ _ _ hl hc
  | .set t v k, acc, ws, st, hl, hc => by
    simp only [Prg.toEff, execEff]
    rcases hc with ⟨rfl, hc⟩ | hc
    · refine execEff_stays hne _ _ _ _ ?_
      rw [setBy_status_ne g hne, set_ne g st t v (by rw [hc]; simp)]
      obtain ⟨⟨d, hd, hs⟩, hrx⟩ := hl
      have ha : affEff (bump st t v) (.src t) e = true := affEff_of (st := bump st t v) hd (by rw [hs]; exact hrx) (.inl hs)
      simp only [mark, he, ite_true, ha]
      exact markStatus_true _ _
    · refine execEff_marks (s := s) fin hne he k _ _ _ ?_ ?_
      · obtain ⟨_, _, a3, _, _, a6, _⟩ := set_ds g st t v
        exact ⟨by show ∃ d ∈ (set g st t v).effDeps e, _; rw [a6]; exact hl.1, by show _ ∈ (set g st t v).ds.rx _; rw [a3]; exact hl.2⟩
      · rw [show (setBy g r st t v).src.val = _ from set_src_val_eq g st t v]; exact hc

theorem scheduleEffect_status_ne {r e : Nat} (hne : e ≠ r) (st : St (SV P)) (s : Status) :
    (scheduleEffect st r s).effStatus e = st.effStatus e := by simp [scheduleEffect, fset_ne _ _ hne]

theorem selfInval_status_ne {r e : Nat} (hne : e ≠ r) : ∀ (ws : List Nat) (st : St (SV P)),
    (selfInval r ws st).effStatus e = st.effStatus e
  | [], _ => rfl
  | i :: ws, st => by
    show (selfInval r ws (siStep r st i)).effStatus e = _
    rw [selfInval_status_ne hne ws]
    unfold siStep
    split
    · exact scheduleEffect_status_ne hne _ _
    · split
      · exact scheduleEffect_status_ne hne _ _
      · rfl

/-- The end of the run of `r` leaves the [[Status]] of the other effects. -/
theorem runEff_status_ne {r e : Nat} (hne : e ≠ r) (st : St (SV P)) :
    (runEff g r st).effStatus e = (execEff g r (g.eff r) [] [] (runStart r st)).1.effStatus e := by
  unfold runEff
  generalize execEff g r (g.eff r) [] [] (runStart r st) = q
  dsimp only
  split
  · rfl
  · have h1 : ∀ st' : St (SV P), (recheck r st').effStatus e = st'.effStatus e := fun st' => by
      unfold recheck; split
      · exact scheduleEffect_status_ne hne _ _
      · rfl
    have h2 : ∀ acc ws (st' : St (SV P)), (selfInvalIf r acc ws st').effStatus e = st'.effStatus e := fun acc ws st' => by
      unfold selfInvalIf; split
      · exact selfInval_status_ne hne _ _
      · rfl
    exact (h1 _).trans (h2 _ _ _)

/-- **A change made by an effect re-runs the reactions that depend on the source** (req state.module.import-reactive, req
  state.passing.proxy, req state.passing.accessor): `handler_reruns` for a write of the effect `r`, in the effect or in a
  function of any module that it calls. `st` is any state of the machine in which the invariant holds, `R` being the
  effects that the traversal in progress will still visit: between operations (`reachable_inv`, `R` is `held`) and
  at each visit of a flush (`visit_ok`). After the run of `r`, every other live effect that depends on `s` is not clean,
  and it is scheduled or the traversal will still visit it, so that it runs again. -/
theorem effect_reruns (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} {R : List Nat} (hi : InvR g st R) {h : H P}
    (hm : st.src.val cell = .mem h) {c : Option Mode} {r n n' s e : Nat} {t w : Tm P} {ρ ρ' : Rho P} {h' : H P} {σ' : Nat → SV P}
    (hge : g.eff r = reaction E J loaded c .effect n t ρ) (hr : r < g.nEff) (hdr : st.dead r = false)
    (hw : Reaches E J loaded g.srcEquals n' w ρ' h' σ' n t ρ (beginRun .effect (startRun .effect h)) st.src.val)
    (hc : (evalT E J loaded n' w ρ' h').Changes g.srcEquals s σ') (hne : e ≠ r) (he : e < g.nEff) (hl : st.live e = true)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src s) :
    (runEff g r st).effStatus e ≠ .clean ∧ (e ∈ (runEff g r st).sched ∨ e ∈ R) := by
  have hde : st.dead e = false := by simp [St.live] at hl; exact hl.1
  obtain ⟨h1, h2, h3, h4, _⟩ := InvR.mono g hi (R' := r :: R) (fun _ hx => List.mem_cons_of_mem _ hx)
  have hk : kindIn (runesFlag loaded c) .effect = .effect := by unfold kindIn; split <;> rfl
  have hlk : Linked (runStart r st) s e := by
    refine ⟨hd, ?_⟩
    obtain ⟨d, hd, hs⟩ := hd
    have := (h4.conn e hde d hd).1
    rw [hs] at this; exact this
  have hst : (runEff g r st).effStatus e ≠ .clean := by
    rw [runEff_status_ne hne, hge]
    unfold reaction
    rw [hk]
    simp only [react, execEff, getU]
    have : (runStart r st).src.val cell = .mem h := hm
    rw [this]
    dsimp only
    refine execEff_marks finish hne he _ _ _ _ hlk ?_
    exact (mono_changes (eq := g.srcEquals) s).bindFirst ((mono_changes s).reaches hw hc)
  obtain ⟨_, _, h5, _⟩ := runEff_ok g hgr hrm r hr R st hdr h1 h2 h3 h4
  exact ⟨hst, (h5 e hst (by rw [St.life_live (runEff_life g r st)]; exact hl)).2⟩

end marks

/-! ### The changes, in an effect and outside every reaction -/

section changes
variable {h h1 h2 : H P} {n i s : Nat} {o a : Tm P} {ρ : Rho P} {σ σ1 σ2 : Nat → SV P} {ov v : XJ P} {r : PR P}

/-- No reaction runs, or an effect: the code that may write state. -/
def MayRun (h : H P) : Prop := h.rx = none ∨ h.rx = some .effect

theorem MayRun.same {h h' : H P} (hh : MayRun h) (hs : SameRun h h') : MayRun h' := by unfold MayRun; rw [hs.rx]; exact hh

/-- The code of an effect may write at every point at which its evaluation arrives. -/
theorem mayRun_effect (hO : EnvOwn E) {h h' : H P} (hv : Versions h) {n n' : Nat} {t w : Tm P} {ρ ρ' : Rho P} {σ σ' : Nat → SV P}
    (hr : Reaches E J loaded eq n' w ρ' h' σ' n t ρ (beginRun .effect (startRun .effect h)) σ) : MayRun h' :=
  MayRun.same (.inr rfl) (reaches_own hO hr (ownInv_begin (h := startRun .effect h) hv _)).2.2

/-- `x = a` changes the source of `x`, when the value stored differs from the current one (req state.passing.accessor). -/
theorem asg_changes (hK : EnvKeeps E) (hF : EnvFresh E) (hr : MayRun h) {x : Nat} {raw : Bool} (hx : find ρ x = some (.ref s raw))
    (ha : Runs E J loaded eq n a ρ h σ (.js v) h1 σ1) (hs : s < h1.nsrc) (hEq : ∀ v w, eq s v w = svEq E.O v w)
    {pv : XJ P} (hc : conv E raw v h1 = .ret (.ok pv h2)) (hne : svEq E.O (.js pv) (Pkg04State05.cur h1 σ1 s) = false) :
    (evalT E J loaded (n + 1) (.asg x a) ρ h).Changes eq s σ := by
  have m1 := hr.same (runs_same hK hF ha)
  obtain ⟨A, ha⟩ := ha
  refine (mono_changes (eq := eq) s).bindAfter ha ((mono_changes (eq := eq) s).bindAfter (A := []) (h1 := h1) (σ1 := σ1) (a := v) rfl ?_)
  rw [hx]
  exact (mono_changes (eq := eq) s).bindFirst (setVarX_changes raw v hs (mayWrite_of _ _ m1) hEq hc hne)

/-- `o.key = a` changes the source of the property, when the value stored differs from the current one (req
  state.module.import-reactive, req state.passing.proxy). -/
theorem prop_changes (hK : EnvKeeps E) (hF : EnvFresh E) (hr : MayRun h) {key : PKey} (ho : Runs E J loaded eq n o ρ h σ (.js ov) h1 σ1)
    (hp : proxyOf E ov = some i) (ha : Runs E J loaded eq n a ρ h1 σ1 (.js v) h2 σ2) (hpr : prxAt h2 i = some r)
    (hk : srcOf r.sources key = some s) (hal : ¬ (r.isArray = true ∧ key = PKey.length)) (hs : s < h2.nsrc)
    (hEq : ∀ v w, eq s v w = svEq E.O v w) {pv : XJ P} {h3 : H P} (hc : proxify E v h2 = .ret (.ok pv h3))
    (hne : svEq E.O (.js pv) (Pkg04State05.cur h2 σ2 s) = false) : (evalT E J loaded (n + 1) (.set o key a) ρ h).Changes eq s σ := by
  have m2 := (hr.same (runs_same hK hF ho)).same (runs_same hK hF ha)
  obtain ⟨A, ho⟩ := ho; obtain ⟨B, ha⟩ := ha
  exact (mono_changes (eq := eq) s).bindAfter ho ((mono_changes (eq := eq) s).bindAfter ha
    ((mono_changes (eq := eq) s).bindAfter (A := []) (h1 := h2) (σ1 := σ2) (a := v) rfl
      ((mono_changes (eq := eq) s).bindFirst (setVal_changes hp hpr hk hal v hs (mayWrite_of _ _ m2) hEq hc hne))))

/-- `delete o.key` changes the source of a property that is present (req state.module.import-reactive, req
  state.passing.proxy). -/
theorem delete_changes (hK : EnvKeeps E) (hF : EnvFresh E) (hr : MayRun h) {key : PKey} (ho : Runs E J loaded eq n o ρ h σ (.js ov) h1 σ1)
    (hp : proxyOf E ov = some i) (hpr : prxAt h1 i = some r) (hk : srcOf r.sources key = some s) (hs : s < h1.nsrc)
    (hEq : ∀ v w, eq s v w = svEq E.O v w) (hne : Pkg04State05.cur h1 σ1 s ≠ .missing) :
    (evalT E J loaded (n + 1) (.del o key) ρ h).Changes eq s σ := by
  have m1 := hr.same (runs_same hK hF ho)
  obtain ⟨A, ho⟩ := ho
  refine (mono_changes (eq := eq) s).bindAfter ho ((mono_changes (eq := eq) s).bindFirst ?_)
  refine delVal_changes hp hpr hk (mayWrite_of _ _ m1) (.of hEq rfl hs ?_)
  cases hc : Pkg04State05.cur h1 σ1 s with
  | missing => exact absurd hc hne
  | _ => rfl

/-- `o.length = a` on an array changes the source of `length`, and those of the indices that it removes (`length_reruns`; req
  state.module.import-reactive, req state.passing.proxy). -/
theorem length_assign_changes (hE : EnvStays E) (hK : EnvKeeps E) (hF : EnvFresh E) (hL : Lengths E.O) (hr : MayRun h)
    (ho : Runs E J loaded eq n o ρ h σ (.js ov) h1 σ1) (hp : proxyOf E ov = some i)
    (ha : Runs E J loaded eq n a ρ h1 σ1 (.js v) h2 σ2) (hpr : prxAt h2 i = some r) (har : r.isArray = true)
    {ls m : Nat} (hls : srcOf r.sources PKey.length = some ls) {h3 : H P} {σ3 : Nat → SV P} {A : List (Prg.Act (SV P))}
    (hv : (toLen E v h2).exec eq σ2 = (.ok m h3, A, σ3)) {w : SV P}
    (hs : (s = ls ∧ w = .js (.prim (E.O.ofNat m))) ∨
      (∃ k, m ≤ k ∧ k < lenOfSV E (Pkg04State05.cur h3 σ3 ls) ∧ srcOf r.sources (.idx k) = some s ∧ w = .missing))
    (hlt : s < h2.nsrc) (hEq : ∀ v w, eq s v w = svEq E.O v w) (hne : svEq E.O w (Pkg04State05.cur h2 σ2 s) = false)
    (hdone : Done eq σ2 (setVal E ov PKey.length v h2)) : (evalT E J loaded (n + 1) (.set o PKey.length a) ρ h).Changes eq s σ := by
  have hw := mayWrite_of _ r.version ((hr.same (runs_same hK hF ho)).same (runs_same hK hF ha))
  obtain ⟨A, ho⟩ := ho; obtain ⟨B, ha⟩ := ha
  refine (mono_changes (eq := eq) s).bindAfter ho ((mono_changes (eq := eq) s).bindAfter ha
    ((mono_changes (eq := eq) s).bindAfter (A := []) (h1 := h2) (σ1 := σ2) (a := v) rfl
      ((mono_changes (eq := eq) s).bindFirst ?_)))
  rcases hs with ⟨rfl, rfl⟩ | ⟨k, h4, h5, h6, rfl⟩
  · exact length_changes hE hp hpr har hls hw hv (.of hEq (hL.old m) hlt hne) hdone
  · exact length_removes hE hp hpr har hls h6 hw hv h4 h5 (.of hEq rfl hlt hne) hdone

/-- `o.push(a)` changes the source of `length`, and that of the index that it writes (`push_reruns`; req
  state.module.import-reactive, req state.passing.proxy). -/
theorem push_call_changes (hE : EnvStays E) (hK : EnvKeeps E) (hF : EnvFresh E) (hL : Lengths E.O) (hr : MayRun h)
    (ho : Runs E J loaded eq n o ρ h σ (.js ov) h1 σ1) (hp : proxyOf E ov = some i)
    (ha : Runs E J loaded eq n a ρ h1 σ1 (.js v) h2 σ2) (hpr : prxAt h2 i = some r) (har : r.isArray = true)
    {ls m : Nat} (hls : srcOf r.sources PKey.length = some ls) (hv : Pkg04State05.cur h2 σ2 ls = .js (.prim (E.O.ofNat m))) (hm : m + 1 < 2 ^ 32)
    (hs : s = ls ∨ (srcOf r.sources (.idx m) = some s ∧ ∃ pv h3, proxify E v h2 = .ret (.ok pv h3) ∧
      svEq E.O (.js pv) (Pkg04State05.cur h2 σ2 s) = false))
    (hlt : s < h2.nsrc) (hEq : ∀ s v w, eq s v w = svEq E.O v w)
    (hdone : Done eq σ2 (pushVal E ov v h2)) : (evalT E J loaded (n + 1) (.push o a) ρ h).Changes eq s σ := by
  have hrx : MayRun h2 := (hr.same (runs_same hK hF ho)).same (runs_same hK hF ha)
  obtain ⟨A, ho⟩ := ho; obtain ⟨B, ha⟩ := ha
  refine (mono_changes (eq := eq) s).bindAfter ho ((mono_changes (eq := eq) s).bindAfter ha
    ((mono_changes (eq := eq) s).bindAfter (A := []) (h1 := h2) (σ1 := σ2) (a := ov) rfl
      ((mono_changes (eq := eq) s).bindAfter (A := []) (h1 := h2) (σ1 := σ2) (a := v) rfl
        ((mono_changes (eq := eq) s).bindFirst ?_))))
  rcases hs with rfl | ⟨h4, pv, h3, h5, h6⟩
  · exact push_changes hE hL hEq hp hpr har hls hrx hlt hm hv hdone
  · exact push_index_changes hL hp hpr hls hrx hlt (Nat.lt_of_succ_lt hm) hv h4 (hEq s) h5 h6

end changes

end SvelteReactivity.Pkg04State06
