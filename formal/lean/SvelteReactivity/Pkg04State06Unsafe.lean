/-
  Annex D.1, package 04-state-06: writes that CheckMutation stops, and writes that it does not
  (sec-state-unsafe-mutation).

  * `Reaches`: the evaluation of an expression arrives at the evaluation of an expression in it, or in a function
    or a getter that it calls, at any depth. `Foreign`: a write to state that the current run did not create: a state
    variable, a state field, a property of a state proxy, `delete`, `push`.
  * `foreign_throws`, `reaches_err`, `template_unsafe`, `template_reaction_fails` (state.unsafe-mutation.template): an
    evaluation of a template expression that arrives at such a write ends with `state_unsafe_mutation`, and the
    reaction fails.
  * `effect_ok`, `handler_ok` (state.unsafe-mutation.effect-ok): no program that an effect or an event handler runs
    ends with it. `untrack_ok`, `untrack_restores` (state.unsafe-mutation.untrack): the same for `untrack(fn)` in a
    derived or a template expression; after it the check applies again.
  * `checkMutation_flag`, `mode_irrelevant`, `mode_runes`, `mode_legacy` (state.unsafe-mutation.mode): the outcome of
    a reaction created in a component depends on the mode of the component, not on whether a legacy-mode component is
    loaded.

  Clause references: sec-state-unsafe-mutation, sec-checkmutation, sec-reactivity-owned-sources, sec-untrack,
  sec-reactivity-effect-kinds, sec-updatereaction, sec-runeffect.
-/
import SvelteReactivity.Pkg04State06Own

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P] {E : Env P} {J : JS P} {loaded : Bool} {eq : Nat → SV P → SV P → Bool}

/-! ### Arriving at a part of a program -/

theorem bind_ok {α β : Type} {m : M P α} {f : α → M P β} {h h1 : H P} {σ σ1 : Nat → SV P} {a : α} {A : List (Prg.Act (SV P))}
    (hm : (m h).exec eq σ = (.ok a h1, A, σ1)) :
    (M.bind m f h).exec eq σ = (((f a h1).exec eq σ1).1, A ++ ((f a h1).exec eq σ1).2.1, ((f a h1).exec eq σ1).2.2) := by
  unfold M.bind; rw [Prg.exec_bind, hm]

theorem bind_err {α β : Type} {m : M P α} {f : α → M P β} {h h1 : H P} {σ : Nat → SV P} {x : Err}
    (hm : ((m h).exec eq σ).1 = .err x h1) : ((M.bind m f h).exec eq σ).1 = .err x h1 := by
  unfold M.bind; rw [Prg.exec_bind, hm]; rfl

/-- After a first operation that completes, the exception of the second is that of the sequence. -/
theorem bind_ok_err {α β : Type} {m : M P α} {f : α → M P β} {h h1 h2 : H P} {σ σ1 : Nat → SV P} {a : α} {A : List (Prg.Act (SV P))}
    {x : Err} (hm : (m h).exec eq σ = (.ok a h1, A, σ1)) (hf : ((f a h1).exec eq σ1).1 = .err x h2) :
    ((M.bind m f h).exec eq σ).1 = .err x h2 := by
  rw [bind_ok hm]; exact hf

/-- The evaluation of `t` completes with the value `v`. -/
abbrev Runs (E : Env P) (J : JS P) (loaded : Bool) (eq : Nat → SV P → SV P → Bool) (n : Nat) (t : Tm P) (ρ : Rho P)
    (h : H P) (σ : Nat → SV P) (v : LV P) (h' : H P) (σ' : Nat → SV P) : Prop :=
  ∃ A, (evalT E J loaded n t ρ h).exec eq σ = (.ok v h', A, σ')

/-- The part of an expression that is evaluated first. -/
def Tm.first : Tm P → Option (Tm P)
  | .fld o _ _ | .get o _ | .set o _ _ | .del o _ | .push o _ | .app o _ | .rcell o _ _ | .rget o _ _ | .rval o _ _
  | .seq o _ | .ite o _ _ | .bin _ o _ | .letv _ o _ | .state _ _ o _ | .asg _ o | .print o => some o
  | _ => none

/-- The part that is always evaluated after the first one, with the same bindings. -/
def Tm.second : Tm P → Option (Tm P)
  | .fld _ _ e | .set _ _ e | .push _ e | .app _ e | .rval _ _ e | .seq _ e | .bin _ _ e => some e
  | _ => none

/-- The evaluation of `t` with the bindings `ρ` from the memory `h` and the values `σ` arrives at the evaluation of
  `w` with the bindings `ρ'` from `h'` and `σ'`, in the same run and outside `untrack` and `try`: `w` is a part of
  `t`, or of the body of a function or a getter that it calls. -/
inductive Reaches (E : Env P) (J : JS P) (loaded : Bool) (eq : Nat → SV P → SV P → Bool) (n' : Nat) (w : Tm P) (ρ' : Rho P)
    (h' : H P) (σ' : Nat → SV P) : Nat → Tm P → Rho P → H P → (Nat → SV P) → Prop
  | here : Reaches E J loaded eq n' w ρ' h' σ' n' w ρ' h' σ'
  | first {n : Nat} {t a : Tm P} {ρ : Rho P} {h : H P} {σ : Nat → SV P} : t.first = some a →
      Reaches E J loaded eq n' w ρ' h' σ' n a ρ h σ → Reaches E J loaded eq n' w ρ' h' σ' (n + 1) t ρ h σ
  | second {n : Nat} {t a b : Tm P} {ρ : Rho P} {h h1 : H P} {σ σ1 : Nat → SV P} {v : LV P} : t.first = some a →
      t.second = some b → Runs E J loaded eq n a ρ h σ v h1 σ1 →
      Reaches E J loaded eq n' w ρ' h' σ' n b ρ h1 σ1 → Reaches E J loaded eq n' w ρ' h' σ' (n + 1) t ρ h σ
  | letBody {n x : Nat} {e b : Tm P} {ρ : Rho P} {h h1 : H P} {σ σ1 : Nat → SV P} {v : LV P} :
      Runs E J loaded eq n e ρ h σ v h1 σ1 → Reaches E J loaded eq n' w ρ' h' σ' n b ((x, v) :: ρ) h1 σ1 →
      Reaches E J loaded eq n' w ρ' h' σ' (n + 1) (.letv x e b) ρ h σ
  | stateBody {n x s : Nat} {raw : Bool} {e b : Tm P} {ρ : Rho P} {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} {v : XJ P}
      {A : List (Prg.Act (SV P))} : Runs E J loaded eq n e ρ h σ (.js v) h1 σ1 →
      (stateVar E raw v h1).exec eq σ1 = (.ok s h2, A, σ2) →
      Reaches E J loaded eq n' w ρ' h' σ' n b ((x, .ref s raw) :: ρ) h2 σ2 →
      Reaches E J loaded eq n' w ρ' h' σ' (n + 1) (.state raw x e b) ρ h σ
  | call {n x : Nat} {f a b : Tm P} {ρ ρ1 : Rho P} {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} {v : LV P} :
      Runs E J loaded eq n f ρ h σ (.clo x b ρ1) h1 σ1 → Runs E J loaded eq n a ρ h1 σ1 v h2 σ2 →
      Reaches E J loaded eq n' w ρ' h' σ' n b ((x, v) :: ρ1) h2 σ2 → Reaches E J loaded eq n' w ρ' h' σ' (n + 1) (.app f a) ρ h σ
  | getter {n : Nat} {o b : Tm P} {k : PKey} {fs : List (PKey × LV P)} {ρ ρ1 : Rho P} {h h1 : H P} {σ σ1 : Nat → SV P} :
      Runs E J loaded eq n o ρ h σ (.rcd fs) h1 σ1 → find fs k = some (.acc b ρ1) →
      Reaches E J loaded eq n' w ρ' h' σ' n b ρ1 h1 σ1 → Reaches E J loaded eq n' w ρ' h' σ' (n + 1) (.get o k) ρ h σ
  | branch {n : Nat} {c a b : Tm P} {ρ : Rho P} {h h1 : H P} {σ σ1 : Nat → SV P} {v : LV P} :
      Runs E J loaded eq n c ρ h σ v h1 σ1 →
      Reaches E J loaded eq n' w ρ' h' σ' n (if J.truthyJ v then a else b) ρ h1 σ1 →
      Reaches E J loaded eq n' w ρ' h' σ' (n + 1) (.ite c a b) ρ h σ

section reaches
variable {n n' : Nat} {t w : Tm P} {ρ ρ' : Rho P} {h h' : H P} {σ σ' : Nat → SV P}

/-- An exception where the evaluation arrives is the exception of the whole evaluation. -/
theorem reaches_err (hr : Reaches E J loaded eq n' w ρ' h' σ' n t ρ h σ) {x : Err} {h2 : H P}
    (hw : ((evalT E J loaded n' w ρ' h').exec eq σ').1 = .err x h2) : ((evalT E J loaded n t ρ h).exec eq σ).1 = .err x h2 := by
  induction hr with
  | here => exact hw
  | @first n t a ρ h σ hf _ ih =>
    cases t <;> simp only [Tm.first, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;> exact bind_err ih
  | @second n t a b ρ h h1 σ σ1 v hf hs ha _ ih =>
    obtain ⟨A, ha⟩ := ha
    cases t <;> simp only [Tm.first, Tm.second, Option.some.injEq, reduceCtorEq] at hf hs <;> subst hf <;> subst hs
    case seq => exact bind_ok_err ha ih
    all_goals exact bind_ok_err ha (bind_err ih)
  | letBody he _ ih => obtain ⟨A, he⟩ := he; exact bind_ok_err he ih
  | stateBody he hs _ ih =>
    obtain ⟨A, he⟩ := he
    exact bind_ok_err he (bind_ok_err rfl (bind_ok_err hs ih))
  | call hf ha _ ih =>
    obtain ⟨A, hf⟩ := hf; obtain ⟨B, ha⟩ := ha
    exact bind_ok_err hf (bind_ok_err ha ih)
  | getter ho hk _ ih =>
    obtain ⟨A, ho⟩ := ho
    refine bind_ok_err ho ?_
    simp only [getP, hk]; exact ih
  | branch hc _ ih =>
    obtain ⟨A, hc⟩ := hc
    refine bind_ok_err hc ?_
    split <;> rename_i hb <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true] at ih <;> exact ih

/-- What the evaluation up to the point where it arrives does to the owned state. -/
theorem runs_own (hE : EnvOwn E) {v : LV P} (hi : OwnInv h) (hr : Runs E J loaded eq n t ρ h σ v h' σ') :
    OwnInv h' ∧ Born h h' ∧ SameRun h h' := by
  obtain ⟨A, hr⟩ := hr
  have := Prg.All.exec eq σ _ (own_evalT (J := J) (loaded := loaded) hE n t ρ h hi)
  rw [hr] at this; exact this

theorem reaches_own (hE : EnvOwn E) (hr : Reaches E J loaded eq n' w ρ' h' σ' n t ρ h σ) (hi : OwnInv h) :
    OwnInv h' ∧ Born h h' ∧ SameRun h h' := by
  have tr : ∀ {h h1 : H P}, (OwnInv h1 ∧ Born h h1 ∧ SameRun h h1) → (OwnInv h1 → OwnInv h' ∧ Born h1 h' ∧ SameRun h1 h') →
      OwnInv h' ∧ Born h h' ∧ SameRun h h' := fun ⟨a, b, c⟩ f => by
    obtain ⟨d, e, g⟩ := f a
    exact ⟨d, b.trans c e, c.trans g⟩
  induction hr with
  | here => exact ⟨hi, .refl _, .refl _⟩
  | first _ _ ih => exact ih hi
  | second _ _ ha _ ih => exact tr (runs_own hE hi ha) ih
  | letBody he _ ih => exact tr (runs_own hE hi he) ih
  | @stateBody n x s raw e b ρ h h1 h2 σ σ1 σ2 v A he hs _ ih =>
    refine tr (runs_own hE hi he) (fun hi1 => tr ?_ ih)
    have := Prg.All.exec eq σ1 _ ((prm_own hE).stateVar raw v h1 hi1)
    rw [hs] at this; exact this
  | call hf ha _ ih => exact tr (runs_own hE hi hf) (fun hi1 => tr (runs_own hE hi1 ha) ih)
  | getter ho _ _ ih => exact tr (runs_own hE hi ho) ih
  | branch hc _ ih => exact tr (runs_own hE hi hc) ih

end reaches

/-! ### Writes to state that the run did not create -/

/-- The proxy `i` was not created by the run of `h`. -/
def NotMine (h : H P) (i : Nat) : Prop := ∃ r, prxAt h i = some r ∧ r.born ≠ h.run

/-- The evaluation of `w` from `h` is a write to state that the current run did not create: its operands complete,
  and the target is a state variable or a state field whose source the run does not own, or a state proxy that the
  run did not create. -/
inductive Foreign (E : Env P) (J : JS P) (loaded : Bool) (eq : Nat → SV P → SV P → Bool) (ρ : Rho P) (h : H P)
    (σ : Nat → SV P) : Nat → Tm P → Prop
  | var {n x s : Nat} {raw : Bool} {e : Tm P} {v : XJ P} {h1 : H P} {σ1 : Nat → SV P} : find ρ x = some (.ref s raw) →
      Runs E J loaded eq n e ρ h σ (.js v) h1 σ1 → s ∉ h1.owned → Foreign E J loaded eq ρ h σ (n + 1) (.asg x e)
  | field {n s : Nat} {raw : Bool} {o e : Tm P} {k : PKey} {fs : List (PKey × LV P)} {v : XJ P} {h1 h2 : H P} {σ1 σ2 : Nat → SV P} :
      Runs E J loaded eq n o ρ h σ (.rcd fs) h1 σ1 → find fs k = some (.ref s raw) →
      Runs E J loaded eq n e ρ h1 σ1 (.js v) h2 σ2 → s ∉ h2.owned → Foreign E J loaded eq ρ h σ (n + 1) (.set o k e)
  | prop {n i : Nat} {o e : Tm P} {k : PKey} {ov v : XJ P} {h1 h2 : H P} {σ1 σ2 : Nat → SV P} :
      Runs E J loaded eq n o ρ h σ (.js ov) h1 σ1 → proxyOf E ov = some i →
      Runs E J loaded eq n e ρ h1 σ1 (.js v) h2 σ2 → NotMine h2 i → Foreign E J loaded eq ρ h σ (n + 1) (.set o k e)
  | del {n i : Nat} {o : Tm P} {k : PKey} {ov : XJ P} {h1 : H P} {σ1 : Nat → SV P} :
      Runs E J loaded eq n o ρ h σ (.js ov) h1 σ1 → proxyOf E ov = some i → NotMine h1 i →
      Foreign E J loaded eq ρ h σ (n + 1) (.del o k)
  | push {n i : Nat} {o e : Tm P} {ov v l : XJ P} {h1 h2 h3 : H P} {σ1 σ2 σ3 : Nat → SV P} {A : List (Prg.Act (SV P))} :
      Runs E J loaded eq n o ρ h σ (.js ov) h1 σ1 → proxyOf E ov = some i →
      Runs E J loaded eq n e ρ h1 σ1 (.js v) h2 σ2 → NotMine h2 i →
      (vGet E ov PKey.length h2).exec eq σ2 = (.ok l h3, A, σ3) → Foreign E J loaded eq ρ h σ (n + 1) (.push o e)

theorem setVal_foreign {h : H P} {ov : XJ P} {i : Nat} (hp : proxyOf E ov = some i) (hi : OwnInv h) (hg : Guarded h) (hm : NotMine h i)
    (k : PKey) (v : XJ P) : setVal E ov k v h = .ret (.err (.rt "state_unsafe_mutation") h) := by
  obtain ⟨r, hr, hb⟩ := hm
  have hrx : h.rx.isSome = true := by obtain ⟨k, hk, _⟩ := hg; simp [hk]
  have ho : r.version ∉ h.owned := fun hin => hb (((hi.own hrx).2 i r hr).mp hin)
  have hc := checkMutation_guarded hg ho
  have h1 : psetX E i k v h = .ret (.err (.rt "state_unsafe_mutation") h) := by
    simp only [psetX, hr]
    split
    · simp only [pset, hr, M.bind_eq, M.bind, hc, Prg.bind]
    · split
      · simp only [pset, hr, M.bind_eq, M.bind, hc, Prg.bind]
      · simp only [M.bind, hc, Prg.bind]
  simp only [setVal, hp, proxySetX, M.bind, h1, Prg.bind]

theorem delVal_foreign {h : H P} {ov : XJ P} {i : Nat} (hp : proxyOf E ov = some i) (hi : OwnInv h) (hg : Guarded h) (hm : NotMine h i)
    (k : PKey) : delVal E ov k h = .ret (.err (.rt "state_unsafe_mutation") h) := by
  obtain ⟨r, hr, hb⟩ := hm
  have hrx : h.rx.isSome = true := by obtain ⟨k, hk, _⟩ := hg; simp [hk]
  have ho : r.version ∉ h.owned := fun hin => hb (((hi.own hrx).2 i r hr).mp hin)
  simp only [delVal, hp]
  exact unsafe_delete E h i r k hr hg ho

theorem NotMine.same {h h' : H P} {i : Nat} (hm : NotMine h i) (hi : OwnInv h) (hi' : OwnInv h') (hs : SameRun h h')
    (hrx : h.rx.isSome = true) : NotMine h' i := by
  obtain ⟨r, hr, hb⟩ := hm
  obtain ⟨r', hr', hv⟩ := hs.ver i r hr
  refine ⟨r', hr', fun hb' => ?_⟩
  have h1 := ((hi'.own (by rw [hs.rx]; exact hrx)).2 i r' hr').mpr hb'
  rw [hv] at h1
  rcases hs.newOwned _ h1 with h2 | h2
  · exact hb (((hi.own hrx).2 i r hr).mp h2)
  · have := hi.ver i r hr; omega

/-- **A write to state that the run did not create throws `state_unsafe_mutation`** in a derived, a block effect or
  an eager effect, outside `untrack` (an eager effect: also inside): a state variable, a state field, a property of
  a state proxy, `delete` and `push`. -/
theorem foreign_throws (hE : EnvOwn E) {n : Nat} {w : Tm P} {ρ : Rho P} {h : H P} {σ : Nat → SV P} (hi : OwnInv h) (hg : Guarded h)
    (hw : Foreign E J loaded eq ρ h σ n w) :
    ∃ h', ((evalT E J loaded n w ρ h).exec eq σ).1 = .err (.rt "state_unsafe_mutation") h' := by
  have hrx : h.rx.isSome = true := by obtain ⟨k, hk, _⟩ := hg; simp [hk]
  cases hw with
  | @var n x s raw e v h1 σ1 hx he ho =>
    obtain ⟨_, _, s1⟩ := runs_own hE hi he
    obtain ⟨A, he⟩ := he
    refine ⟨h1, bind_ok_err he (bind_ok_err rfl ?_)⟩
    rw [hx]
    refine bind_err ?_
    unfold setVarX
    exact bind_err (by rw [checkMutation_guarded (guarded_same s1 hg) ho]; rfl)
  | @field n s raw o e k fs v h1 h2 σ1 σ2 hob hk he ho =>
    obtain ⟨i1, _, s1⟩ := runs_own hE hi hob
    obtain ⟨_, _, s2⟩ := runs_own hE i1 he
    obtain ⟨A, hob⟩ := hob; obtain ⟨B, he⟩ := he
    refine ⟨h2, bind_ok_err hob (bind_ok_err he (bind_ok_err rfl ?_))⟩
    simp only [setP, hk]
    refine bind_err (bind_err ?_)
    unfold setVarX
    exact bind_err (by rw [checkMutation_guarded (guarded_same (s1.trans s2) hg) ho]; rfl)
  | @prop n i o e k ov v h1 h2 σ1 σ2 hob hp he hm =>
    obtain ⟨i1, _, s1⟩ := runs_own hE hi hob
    obtain ⟨i2, _, s2⟩ := runs_own hE i1 he
    obtain ⟨A, hob⟩ := hob; obtain ⟨B, he⟩ := he
    refine ⟨h2, bind_ok_err hob (bind_ok_err he (bind_ok_err rfl ?_))⟩
    simp only [setP]
    exact bind_err (by rw [setVal_foreign hp i2 (guarded_same (s1.trans s2) hg) hm]; rfl)
  | @del n i o k ov h1 σ1 hob hp hm =>
    obtain ⟨i1, _, s1⟩ := runs_own hE hi hob
    obtain ⟨A, hob⟩ := hob
    refine ⟨h1, bind_ok_err hob ?_⟩
    simp only [delP]
    exact bind_err (by rw [delVal_foreign hp i1 (guarded_same s1 hg) hm]; rfl)
  | @push n i o e ov v l h1 h2 h3 σ1 σ2 σ3 L hob hp he hm hl =>
    obtain ⟨i1, _, s1⟩ := runs_own hE hi hob
    obtain ⟨i2, _, s2⟩ := runs_own hE i1 he
    obtain ⟨A, hob⟩ := hob; obtain ⟨B, he⟩ := he
    have := Prg.All.exec eq σ2 _ ((prm_own hE).vGet ov PKey.length h2 i2)
    rw [hl] at this
    obtain ⟨i3, _, s3⟩ := this
    simp only [Res.mem] at i3 s3
    have s4 := s1.trans s2
    refine ⟨h3, bind_ok_err hob (bind_ok_err he (bind_ok_err rfl (bind_ok_err rfl (bind_err ?_))))⟩
    unfold pushVal
    refine bind_ok_err hl (bind_err ?_)
    rw [setVal_foreign hp i3 (guarded_same (s4.trans s3) hg) (hm.same i2 i3 s3 (by rw [s4.rx]; exact hrx))]; rfl

/-- State that existed when the run started is state that the run does not own, at every later time of the run: a
  source of a state variable or a state field. -/
theorem old_source {k : RK} {h h' : H P} (hs : SameRun (beginRun k h) h') {s : Nat} (hlt : s < h.nsrc) : s ∉ h'.owned := by
  intro hin
  rcases hs.newOwned s hin with h1 | h1
  · exact absurd h1 List.not_mem_nil
  · have : h.nsrc ≤ s := h1
    omega

/-- The same for a state proxy. -/
theorem old_proxy {k : RK} {h h' : H P} (hi : OwnInv (beginRun k h)) (hi' : OwnInv h') (hs : SameRun (beginRun k h) h') {i : Nat}
    {r : PR P} (hr : prxAt h i = some r) : NotMine h' i := by
  refine NotMine.same (h := beginRun k h) ⟨r, hr, ?_⟩ hi hi' hs rfl
  have := born_lt_newRun hr
  show r.born ≠ newRun h
  omega

theorem kindIn_guarded {runes : Bool} {k : RK} (hr : runes = true) (hk : k = .derived ∨ k = .block) (h : H P) :
    Guarded (beginRun (kindIn runes k) h) := by
  subst hr
  exact ⟨k, rfl, by rcases hk with h | h <;> simp [h], .inl rfl⟩

/-- The [[Version]]s of the proxies are sources that exist: what a well-formed memory has (`WF`). -/
def Versions (h : H P) : Prop := ∀ i r, prxAt h i = some r → r.version < h.nsrc

theorem Versions.of_wf {h : H P} (hw : WF E h) : Versions h := fun i r hr => (hw.srcs _ (allSrcs_mem (show h.prx[i]? = some r from hr)).1).2

/-- **A template expression that writes state it did not create throws** (req state.unsafe-mutation.template). The
  expression is any program that a block effect evaluates (the condition of `{#if}`, ...) or an expression tag with a
  call, in a component whose reactions are checked (`runesFlag`). If its evaluation arrives, through any calls and
  getters and outside `untrack`, at a write to state that the evaluation did not create, then the evaluation ends
  with `state_unsafe_mutation`. `old_source` and `old_proxy` give the condition of `Foreign` for all state that
  existed before the evaluation. -/
theorem template_unsafe (hE : EnvOwn E) {c : Option Mode} (hc : runesFlag loaded c = true) {p : Place} (hp : p ≠ .plainTag) {h h' : H P}
    (hv : Versions h) {σ σ' : Nat → SV P} {n n' : Nat} {t w : Tm P} {ρ ρ' : Rho P}
    (hr : Reaches E J loaded eq n' w ρ' h' σ' n t ρ (beginRun (kindIn (runesFlag loaded c) p.kind) h) σ)
    (hw : Foreign E J loaded eq ρ' h' σ' n' w) :
    ∃ h2, ((evalT E J loaded n t ρ (beginRun (kindIn (runesFlag loaded c) p.kind) h)).exec eq σ).1 = .err (.rt "state_unsafe_mutation") h2 := by
  have hk : p.kind = .derived ∨ p.kind = .block := by cases p <;> simp_all [Place.kind]
  have hg := kindIn_guarded hc hk h
  obtain ⟨hi, _, hs⟩ := reaches_own hE hr (ownInv_begin hv _)
  obtain ⟨h2, h3⟩ := foreign_throws hE hi (guarded_same hs hg) hw
  exact ⟨h2, reaches_err hr h3⟩

/-- A reaction whose body throws fails (step 8 of sec-updatereaction, sec-runeffect). -/
theorem reaction_fails (g : Graph (SV P)) (e : Nat) (k : RK) (body : M P Unit) (hge : g.eff e = react k body) (st : St (SV P))
    {h h' : H P} {x : Err} (hm : st.src.val cell = .mem h) (hx : ((body (startRun k h)).exec g.srcEquals st.src.val).1 = .err x h') :
    (runEff g e st).exc = true ∧ e ∈ (runEff g e st).failed := by
  obtain ⟨acc', ws', st', h1, _, _, _⟩ := execEff_toEff g e finish (body (startRun k h)) [] [] (runStart e st)
  have hexc : (execEff g e (g.eff e) [] [] (runStart e st)).1.exc = true := by
    rw [hge]
    simp only [react, execEff, getU]
    have : (runStart e st).src.val cell = .mem h := hm
    rw [this]
    have hx' : ((body (startRun k h)).exec g.srcEquals (runStart e st).src.val).1 = .err x h' := hx
    have h1' : execEff g e ((body (startRun k h)).toEff finish) [] [] (runStart e st) = _ := h1
    dsimp only
    rw [h1', hx']
    simp [finish, execEff]
  exact ⟨by unfold runEff; simp only [hexc, ↓reduceIte]; simp [commitAbrupt, hexc], by unfold runEff; simp only [hexc, ↓reduceIte]; simp [commitAbrupt]⟩

/-- **The same on the machine** (req state.unsafe-mutation.template): the reaction that evaluates the expression ends
  with the exception, in every state of the machine whose memory has existing [[Version]]s. -/
theorem template_reaction_fails (hE : EnvOwn E) (g : Graph (SV P)) {c : Option Mode} (hc : runesFlag loaded c = true) {p : Place}
    (hp : p ≠ .plainTag) {e n n' : Nat} {t w : Tm P} {ρ ρ' : Rho P} (hge : g.eff e = reaction E J loaded c p.kind n t ρ)
    {st : St (SV P)} {h h' : H P} (hm : st.src.val cell = .mem h) (hv : Versions h) {σ' : Nat → SV P}
    (hr : Reaches E J loaded g.srcEquals n' w ρ' h' σ' n t ρ
      (beginRun (kindIn (runesFlag loaded c) p.kind) (startRun (kindIn (runesFlag loaded c) p.kind) h)) st.src.val)
    (hw : Foreign E J loaded g.srcEquals ρ' h' σ' n' w) : (runEff g e st).exc = true ∧ e ∈ (runEff g e st).failed := by
  obtain ⟨h2, h3⟩ := template_unsafe hE hc hp (h := startRun (kindIn (runesFlag loaded c) p.kind) h) hv hr hw
  exact reaction_fails g e _ _ hge st hm (bind_err h3)

/-! ### Effects, event handlers and other code outside reactions -/

/-- **An effect may write state** (req state.unsafe-mutation.effect-ok): whatever program a user effect runs, no path of
  it ends with `state_unsafe_mutation`. The program has no derived of its own that the check applies to: a write in
  such a derived is a write from a derived (state.unsafe-mutation.derived). -/
theorem effect_ok (hE : EnvQuiet E) (c : Option Mode) (n : Nat) {t : Tm P} {ρ : Rho P} (ht : t.Der (Unchecked loaded))
    (hρ : RhoDer (Unchecked loaded) ρ) (h : H P) :
    (evalT E J loaded n t ρ (beginRun (kindIn (runesFlag loaded c) .effect) h)).All NotUnsafe := by
  have hk : kindIn (runesFlag loaded c) .effect = .effect := by unfold kindIn; split <;> rfl
  rw [hk]
  exact Prg.All.imp (fun _ hr => hr.2) _ (quiet_evalT hE n t ρ ht hρ _ (.inr (.inl rfl)))

/-- **An event handler, and any code outside every reaction, may write state** (req state.unsafe-mutation.effect-ok),
  with the same condition on the deriveds that it creates. -/
theorem handler_ok (hE : EnvQuiet E) (n : Nat) {t : Tm P} {ρ : Rho P} (ht : t.Der (Unchecked loaded))
    (hρ : RhoDer (Unchecked loaded) ρ) (h : H P) : (handler E J loaded n t ρ (endRun h)).All NotUnsafe := by
  have h1 := quiet_evalT (J := J) hE n t ρ ht hρ (endRun h) (.inl rfl)
  unfold handler M.bind
  refine Prg.All.bind (fun r hr => ?_) _ h1
  cases r with
  | ok a h' => exact fun _ he => by cases he
  | err e h' => exact fun h he => hr.2 h' (by cases he; rfl)

/-! ### `untrack` -/

/-- **Writes inside `untrack`** (req state.unsafe-mutation.untrack): in a derived, a template expression or any reaction
  that is not an eager effect, `untrack(fn)` never ends with `state_unsafe_mutation`, whatever `fn` assigns and
  deletes, wherever in the evaluation it is called (`h` is any memory of the run). -/
theorem untrack_ok (hE : EnvQuiet E) (n : Nat) {t : Tm P} {ρ : Rho P} (ht : t.Der (Unchecked loaded))
    (hρ : RhoDer (Unchecked loaded) ρ) (h : H P) (hk : h.rx ≠ some .eager) :
    (evalT E J loaded (n + 1) (.untrack t) ρ h).All NotUnsafe :=
  Prg.All.imp (fun _ hr => hr.2) _ (quiet_untrack (fun h hf => quiet_evalT hE n t ρ ht hρ _ hf) h (.inr (.inr ⟨rfl, hk⟩)))

/-- After `untrack` the check applies again: Untracking has its previous value, and the run owns what it owned and the
  sources that `fn` created. -/
theorem untrack_restores (hE : EnvKeeps E) (hF : EnvFresh E) (n : Nat) (t : Tm P) (ρ : Rho P) (h : H P) :
    (evalT E J loaded (n + 1) (.untrack t) ρ h).All (fun r => SameRun h r.mem ∧ (Guarded h → Guarded r.mem)) :=
  Prg.All.imp (fun _ hs => ⟨hs, guarded_same hs⟩) _ ((op_evalT ⟨hE, hF⟩ (n + 1) (.untrack t) ρ).keeps h)

/-! ### The mode of the component -/

/-- The kind that the model gives to a reaction is step 3 of sec-checkmutation: CheckMutation as the specification
  writes it, with the runes flag, throws exactly when `checkMutation` throws for the kind `kindIn runes k`, and it
  returns otherwise. -/
theorem checkMutation_flag (runes : Bool) (s : Nat) {h : H P} {k : RK} (hk : h.rx = some k) :
    (checkMutationM runes s h = .ret (.err (.rt "state_unsafe_mutation") h) ↔
      checkMutation s { h with rx := some (kindIn runes k) } =
        .ret (.err (.rt "state_unsafe_mutation") { h with rx := some (kindIn runes k) })) ∧
    (checkMutationM runes s h = .ret (.ok () h) ↔
      checkMutation s { h with rx := some (kindIn runes k) } = .ret (.ok () { h with rx := some (kindIn runes k) })) := by
  unfold checkMutationM checkMutation kindIn
  simp only [hk]
  cases runes <;> by_cases ho : s ∈ h.owned <;> cases hu : h.untrack <;> cases k <;> simp [ho]

theorem runesFlag_runes (loaded : Bool) : runesFlag loaded (some .runes) = true := by simp [runesFlag]

/-- A derived or an effect of a component in runes mode. -/
def InRunes (c : Option Mode) : Prop := c = some .runes

theorem ret_evalT {A : Option Mode → Prop} (n : Nat) (t : Tm P) (ρ : Rho P) (ht : t.Der A) (hρ : RhoDer A ρ) :
    Ret (LV.Der A) (evalT E J loaded n t ρ) := by
  have L : Lg E J loaded A (fun _ => True) := by constructor <;> intros <;> trivial
  exact (L.evalT n t ρ ht hρ).2

theorem bind_congr_ret {α β : Type} {R : α → Prop} {m : M P α} {f f' : α → M P β} (hm : Ret R m) (hf : ∀ a, R a → f a = f' a) :
    M.bind m f = M.bind m f' := by
  funext h
  refine bind_congr_all (fun r hr => ?_) _ (hm h)
  cases r with
  | ok a h' => simp only [hf a (hr a h' rfl)]
  | err e h' => rfl

/-- The evaluation of a program whose deriveds are of components in runes mode does not depend on whether a legacy-mode
  component is loaded. -/
theorem evalT_loaded : ∀ (n : Nat) (t : Tm P) (ρ : Rho P), t.Der InRunes → RhoDer InRunes ρ →
    evalT E J true n t ρ = evalT E J false n t ρ
  | 0, _, _, _, _ => rfl
  | n + 1, t, ρ, ht, hρ => by
    have ih := fun t h => evalT_loaded n t ρ h hρ
    have ih' := evalT_loaded n
    have rt := fun t h => ret_evalT (E := E) (J := J) (loaded := false) n t ρ h hρ
    cases t with
    | prim | undef | obj | var | lam | rnil => rfl
    | fld o k e | set o k e | push o e | seq o e | bin _ o e | rval o k e => simp only [evalT, ih _ ht.1, ih _ ht.2]
    | rcell e _ _ | asg _ e | del e _ | attempt e | print e | untrack e =>
      simp only [evalT, ih _ (show Tm.Der InRunes e from ht)]
    | rget o k e => simp only [evalT, ih _ ht.1]
    | ite c a b => simp only [evalT, ih _ ht.1, ih _ ht.2.1, ih _ ht.2.2]
    | derived c e =>
      have hc : c = some .runes := ht.1
      subst hc
      simp only [evalT, ih _ ht.2, runesFlag_runes]
    | letv x e b =>
      simp only [evalT, ih _ ht.1]
      exact bind_congr_ret (rt _ ht.1) (fun v hv => ih' b _ ht.2 (hρ.cons hv))
    | state raw x e b =>
      simp only [evalT, ih _ ht.1]
      refine congrArg _ (funext fun v => congrArg _ (funext fun v => congrArg _ (funext fun s => ?_)))
      exact ih' b _ ht.2 (hρ.cons (.ref _ _))
    | get o k =>
      simp only [evalT, ih _ (show Tm.Der InRunes o from ht)]
      refine bind_congr_ret (rt _ ht) (fun w hw => ?_)
      unfold getP
      split
      · rfl
      · rename_i fs
        cases hw with | rcd _ h =>
        split
        · rename_i b ρ1 hf
          cases find_der h hf with | acc _ _ h1 h2 => exact ih' b ρ1 h1 h2
        · rfl
        · rfl
      · rfl
    | app f a =>
      simp only [evalT, ih _ ht.1, ih _ ht.2]
      refine bind_congr_ret (rt _ ht.1) (fun w hw => bind_congr_ret (rt _ ht.2) (fun v hv => ?_))
      cases hw with
      | clo x b ρ1 h1 h2 => exact ih' b _ h1 (RhoDer.cons hv h2)
      | _ => rfl

/-- **The check does not depend on the other components of the application** (req state.unsafe-mutation.mode): a
  reaction of any kind created in a runes-mode component is the same reaction, with the same reads, writes and
  exceptions, whether or not a legacy-mode component is loaded. The deriveds that its program reads are of
  runes-mode components too. -/
theorem mode_irrelevant (k : RK) (n : Nat) {t : Tm P} {ρ : Rho P} (ht : t.Der InRunes) (hρ : RhoDer InRunes ρ) :
    reaction E J true (some .runes) k n t ρ = reaction E J false (some .runes) k n t ρ := by
  unfold reaction
  rw [evalT_loaded n t ρ ht hρ, runesFlag_runes, runesFlag_runes]

/-- **A write in a derived of a runes-mode component throws, also when a legacy-mode component is loaded** (req
  state.unsafe-mutation.mode), for every application (`loaded`) and every program that arrives at a write to state that
  the evaluation did not create. The derived may be read by a reaction of any component: `h0` is the memory of its
  reader. -/
theorem mode_runes (hE : EnvOwn E) (loaded : Bool) {h0 h' : H P} (hv : Versions h0) {σ σ' : Nat → SV P} {n n' : Nat} {t w : Tm P}
    {ρ ρ' : Rho P} (hr : Reaches E J loaded eq n' w ρ' h' σ' n t ρ (beginRun .derived h0) σ) (hw : Foreign E J loaded eq ρ' h' σ' n' w) :
    ∃ h2, ((evalT E J loaded (n + 1) (.derived (some .runes) t) ρ h0).exec eq σ).1 = .err (.rt "state_unsafe_mutation") h2 := by
  have hc := runesFlag_runes loaded
  have hr' : Reaches E J loaded eq n' w ρ' h' σ' n t ρ (beginRun (kindIn (runesFlag loaded (some .runes)) Place.callTag.kind) h0) σ := by
    rw [hc]; exact hr
  obtain ⟨h2, h3⟩ := template_unsafe hE hc (p := .callTag) (by decide) hv hr' hw
  refine ⟨backTo h0 h2, ?_⟩
  show ((inRun (kindIn (runesFlag loaded (some .runes)) .derived) (evalT E J loaded n t ρ) h0).exec eq σ).1 = _
  unfold inRun
  have h3' : ((evalT E J loaded n t ρ (beginRun (kindIn (runesFlag loaded (some .runes)) .derived) h0)).exec eq σ).1 = _ := h3
  rw [Prg.exec_bind, h3']
  rfl

/-- **The check does not apply to a legacy-mode component** (req state.unsafe-mutation.mode, and the paragraph that
  follows it): a derived created during its initialization, in an application where it is loaded, never ends with
  `state_unsafe_mutation`, whatever it writes and whichever reaction reads it (`h` is any memory). The deriveds that
  it reads are of legacy-mode components too. -/
theorem mode_legacy (hE : EnvQuiet E) (n : Nat) {t : Tm P} {ρ : Rho P} (ht : t.Der (fun c => c = some .legacy))
    (hρ : RhoDer (fun c => c = some .legacy) ρ) (h : H P) :
    (evalT E J true (n + 1) (.derived (some .legacy) t) ρ h).All NotUnsafe := by
  have hm : ∀ c, c = some Mode.legacy → Unchecked true c := by rintro c rfl; rfl
  have m1 : ∀ t : Tm P, t.Der (fun c => c = some .legacy) → t.Der (Unchecked true) := by
    intro t; induction t <;> simp_all [Tm.Der]
  have m2 : ∀ {v : LV P}, LV.Der (fun c => c = some .legacy) v → LV.Der (Unchecked true) v := by
    intro v hv
    induction hv with
    | js v => exact .js v
    | ref s r => exact .ref s r
    | clo x b ρ h1 _ ih => exact .clo x b ρ (m1 b h1) ih
    | acc b ρ h1 _ ih => exact .acc b ρ (m1 b h1) ih
    | rcd fs _ ih => exact .rcd fs ih
  exact Prg.All.imp (fun _ hr => hr.2) _ (quiet_inRun (quiet_evalT hE n t ρ (m1 t ht) (fun p hp => m2 (hρ p hp))) h)

end SvelteReactivity.Pkg04State06
