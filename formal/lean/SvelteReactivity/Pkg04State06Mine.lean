/-
  Annex D.1, package 04-state-06: every write to state that the current run created passes CheckMutation
  (req state.unsafe-mutation.local).

  * `Calm`: a run that keeps the run and does not end with `state_unsafe_mutation`, from any memory. Every operation of the
    runtime except CheckMutation is calm (`stp_calm`), so an operation on a proxy whose [[Version]] the run owns is
    (`setVal_mine`, `delVal_mine`, `pushVal_mine`).
  * `Mine`: a write to state that the run created: the other case of `Foreign`. `mine_ok`: it does not throw
    `state_unsafe_mutation`. `local_write_ok`: the same at every write at which a run arrives. The value that is
    written is any value, also state from outside the run, and the program may read any deriveds: the cases that the typed
    programs of `local_ok` leave out.

  Clause references: sec-state-unsafe-mutation, sec-checkmutation, sec-reactivity-owned-sources, sec-stateproxyset,
  sec-stateproxydelete.
-/
import SvelteReactivity.Pkg04State06Effects
import SvelteReactivity.Pkg04State06Typed

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {J : JS P} {loaded : Bool} {eq : Nat → SV P → SV P → Bool}

/-- From the memory `h`, the run keeps the run and does not end with `state_unsafe_mutation`. -/
def Calm {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop := p.All (fun r => SameRun h r.mem ∧ NotUnsafe r)

theorem calm_bind {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, Ev Calm (f a)) (hm : Ev Calm m) : Ev Calm (M.bind m f) := by
  intro h
  unfold M.bind
  refine Prg.All.bind (fun r hr => ?_) _ (hm h)
  obtain ⟨h1, h2⟩ := hr
  cases r with
  | ok a h' => exact Prg.All.imp (fun r ⟨a1, a2⟩ => ⟨h1.trans a1, a2⟩) _ (hf a h')
  | err e h' => exact ⟨h1, fun h he => h2 h (by cases he; rfl)⟩

theorem calm_total {α : Type} {m : M P α} (hk : Keeps m) (ht : ∀ h, (m h).All (fun r => ∃ a h', r = .ok a h')) : Ev Calm m := by
  intro h
  have key : ∀ (p : Prg (SV P) (Res P α)), p.All (fun r => SameRun h r.mem) → p.All (fun r => ∃ a h', r = .ok a h') →
      p.All (fun r => SameRun h r.mem ∧ NotUnsafe r) := by
    intro p
    induction p with
    | ret a => rintro h1 ⟨a, h', rfl⟩; exact ⟨h1, fun _ he => by cases he⟩
    | get s k ih => exact fun h1 h2 v => ih v (h1 v) (h2 v)
    | peek s k ih => exact fun h1 h2 v => ih v (h1 v) (h2 v)
    | set s v k ih => exact ih
  exact key _ (hk h) (ht h)

/-- The user functions that the runtime calls (accessors of a target, ToPrimitive) do not end with `state_unsafe_mutation`. A
  hypothesis about the program. -/
structure EnvCalm (E : Env P) : Prop where
  fns : ∀ f t args, Ev Calm (E.fns f t args)
  toPrim : ∀ v, Ev Calm (E.toPrim v)

/-- The steps of the runtime other than CheckMutation (`Prm` without `check`). -/
structure Stp (E : Env P) (W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), Ev W (M.pure a : M P α)
  typeError : ∀ {α : Type}, Ev W (M.throw .typeError : M P α)
  rangeError : ∀ {α : Type}, Ev W (M.throw .rangeError : M P α)
  bind : ∀ {α β : Type} {m : M P α} {f : α → M P β}, (∀ a, Ev W (f a)) → Ev W m → Ev W (M.bind m f)
  getH : Ev W (M.getH : M P (H P))
  getS : ∀ s, Ev W (M.getS s : M P (SV P))
  peekS : ∀ s, Ev W (M.peekS s : M P (SV P))
  setS : ∀ s v, Ev W (M.setS s v : M P Unit)
  setSrc : ∀ s v, Ev W (setSrc E.O s v : M P Unit)
  createProp : ∀ i k v, Ev W (createProp i k v : M P Nat)
  proxify : ∀ v, Ev W (proxify E v)
  nested : ∀ born v, Ev W (fun h => proxifyO E (ownAs h born) v h)
  fns : ∀ f t args, Ev W (E.fns f t args)
  toPrim : ∀ v, Ev W (E.toPrim v)

theorem stp_calm (hE : EnvCalm E) : Stp E Calm where
  pure := fun _ => calm_total (.pure _) (fun _ => ⟨_, _, rfl⟩)
  typeError := fun h => ⟨.refl h, fun _ he => by cases he⟩
  rangeError := fun h => ⟨.refl h, fun _ he => by cases he⟩
  bind := calm_bind
  getH := calm_total .getH (fun _ => ⟨_, _, rfl⟩)
  getS := fun s => calm_total (.getS s) (fun h => by unfold M.getS; split <;> exact fun _ => ⟨_, _, rfl⟩)
  peekS := fun s => calm_total (.peekS s) (fun h _ => ⟨_, _, rfl⟩)
  setS := fun s v => calm_total (.setS s v) (fun h _ => by dsimp only; split <;> exact ⟨_, _, rfl⟩)
  setSrc := fun s v => calm_total (Op.setSrc _ s v).keeps (fun h _ => by dsimp only; split <;> exact ⟨_, _, rfl⟩)
  createProp := fun i k v => calm_total (keeps_createProp i k v) (createProp_total i k v)
  proxify := fun v => calm_total (keeps_proxify E v) (fun h => proxifyO_total _ v h)
  nested := fun born v => calm_total (fun h => keeps_proxifyO E _ v h) (fun h => proxifyO_total _ v h)
  fns := hE.fns
  toPrim := hE.toPrim

theorem Stp.pure' {W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop} (L : Stp E W) {α : Type} (a : α) :
    Ev W (Pure.pure a : M P α) := L.pure a

/-- `prm_auto` for the steps without CheckMutation. -/
syntax "stp_auto" ident : tactic
macro_rules
  | `(tactic| stp_auto $L:ident) => `(tactic| repeat' (first
      | with_reducible exact Stp.pure $L _
      | with_reducible exact Stp.pure' $L _
      | with_reducible exact Stp.typeError $L
      | with_reducible exact Stp.rangeError $L
      | with_reducible exact Stp.getH $L
      | with_reducible exact Stp.getS $L _
      | with_reducible exact Stp.peekS $L _
      | with_reducible exact Stp.setS $L _ _
      | with_reducible exact Stp.setSrc $L _ _
      | with_reducible exact Stp.createProp $L _ _ _
      | with_reducible exact Stp.proxify $L _
      | with_reducible exact Stp.nested $L _ _
      | with_reducible exact Stp.fns $L _ _ _
      | with_reducible exact Stp.toPrim $L _
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*]
      | (with_reducible apply Stp.bind $L; intro _)
      | split))

syntax "stp_here" ident : tactic
macro_rules
  | `(tactic| stp_here $L:ident) => `(tactic| repeat' (first
      | (refine (?_ : Ev _ _) _; stp_auto $L; done)
      | split))

namespace Stp
variable {W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop} (L : Stp E W)
include L

theorem bumpVersion (r : PR P) : Ev W (bumpVersion r : M P Unit) := by
  unfold StateExt.bumpVersion
  simp only [M.bind_eq]
  stp_auto L

theorem extendLen (r : PR P) (k : PKey) : Ev W (extendLen E r k) := by
  unfold StateExt.extendLen
  simp only [M.bind_eq, M.pure_eq]
  stp_auto L

theorem tGet (t : XJ P) (k : PKey) (recv : XJ P) : Ev W (tGet E t k recv) := by
  intro h
  have hc : ∀ d : Option (Desc P), Ev W (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact L.pure _
    · exact L.pure _
    · exact L.pure _
    · exact L.fns _ _ _
  simp only [StateExt.tGet]
  split
  · exact hc _ h
  · exact hc _ h

theorem initial (born : Nat) (t : XJ P) (k : PKey) (has : Bool) : Ev W (initial E born t k has) := by
  have := L.tGet
  simp only [StateExt.initial, M.bind_eq, M.pure_eq]
  stp_auto L

theorem pget (i : Nat) (k : PKey) : Ev W (pget E i k) := by
  intro h
  simp only [StateExt.pget]
  have := L.initial; have := L.tGet
  stp_here L

theorem vGet (v : XJ P) (k : PKey) : Ev W (vGet E v k) := by
  have := L.pget; have := L.tGet
  unfold StateExt.vGet
  stp_auto L

theorem toLen (v : XJ P) : Ev W (toLen E v) := by
  unfold StateExt.toLen
  simp only [M.bind_eq, M.pure_eq]
  stp_auto L

theorem truncOne (i n : Nat) : Ev W (truncOne E i n) := by
  intro h
  simp only [StateExt.truncOne]
  stp_here L

theorem truncate (i : Nat) : ∀ ns : List Nat, Ev W (truncate E i ns)
  | [] => L.pure _
  | n :: ns => by
    have := L.truncOne i n; have := truncate i ns
    simp only [StateExt.truncate, M.bind_eq, M.pure_eq]
    stp_auto L

theorem psetTail (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (has0 : Bool) : Ev W (psetTail E i r k v has0) := by
  have := L.extendLen; have := L.bumpVersion
  unfold StateExt.psetTail
  simp only [M.bind_eq, M.pure_eq]
  stp_auto L

theorem callSetter (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (os : List (HObj P)) : Ev W (callSetter E i r k v os) := by
  unfold Pkg04State05.callSetter
  stp_auto L

theorem psetHit (i : Nat) (r : PR P) (k : PKey) (s : Nat) (v : XJ P) : Ev W (psetHit E i r k s v) := by
  have := L.callSetter; have := L.extendLen; have := L.bumpVersion
  unfold Pkg04State05.psetHit
  stp_auto L

end Stp

/-! ### Operations on state of the run -/

/-- The proxy `i` was created by the run of `h`: `NotMine` is its negation for a proxy that exists. -/
def IsMine (h : H P) (i : Nat) : Prop := ∃ r, prxAt h i = some r ∧ r.version ∈ h.owned

theorem IsMine.of {h : H P} (hi : OwnInv h) (hrx : h.rx.isSome = true) {i : Nat} {r : PR P} (hr : prxAt h i = some r) (hb : r.born = h.run) :
    IsMine h i := ⟨r, hr, ((hi.own hrx).2 i r hr).mpr hb⟩

theorem IsMine.same {h h' : H P} {i : Nat} (hm : IsMine h i) (hs : SameRun h h') : IsMine h' i := by
  obtain ⟨r, hr, ho⟩ := hm
  obtain ⟨r', hr', hv⟩ := hs.ver i r hr
  exact ⟨r', hr', by rw [hv]; exact hs.owned _ ho⟩

/-- CheckMutation of an owned source leaves the rest of the operation. -/
theorem check_skip {α : Type} {h : H P} {s : Nat} (hs : s ∈ h.owned) (f : Unit → M P α) : M.bind (checkMutation s) f h = f () h := by
  unfold M.bind; rw [check_owned hs]; rfl

theorem calm_seq {α β : Type} {m : M P α} {f : α → M P β} {h : H P} (hm : Calm h (m h)) (hf : ∀ a h', SameRun h h' → Calm h' (f a h')) :
    Calm h (M.bind m f h) := by
  unfold M.bind
  refine Prg.All.bind (fun r hr => ?_) _ hm
  obtain ⟨h1, h2⟩ := hr
  cases r with
  | ok a h' => exact Prg.All.imp (fun r ⟨a1, a2⟩ => ⟨h1.trans a1, a2⟩) _ (hf a h' h1)
  | err e h' => exact ⟨h1, fun h he => h2 h (by cases he; rfl)⟩

variable (hE : EnvCalm E)
include hE

theorem pset_mine {h : H P} {i : Nat} (hm : IsMine h i) (k : PKey) (v : XJ P) : Calm h (pset E i k v h) := by
  have L := stp_calm hE
  obtain ⟨r, hr, ho⟩ := hm
  have := L.toLen; have := L.truncate; have := L.bumpVersion; have := L.psetTail
  simp only [pset, hr, M.bind_eq, M.pure_eq]
  rw [check_skip ho]
  refine (?_ : Ev Calm _) h
  stp_auto L

theorem psetX_mine {h : H P} {i : Nat} (hm : IsMine h i) (k : PKey) (v : XJ P) : Calm h (psetX E i k v h) := by
  have L := stp_calm hE
  have h1 := pset_mine hE hm k v
  obtain ⟨r, hr, ho⟩ := hm
  simp only [psetX, hr]
  split
  · exact h1
  · split
    · exact h1
    · rw [check_skip ho]; exact L.psetHit _ _ _ _ _ h

theorem setVal_mine {h : H P} {o : XJ P} {i : Nat} (hp : proxyOf E o = some i) (hm : IsMine h i) (k : PKey) (v : XJ P) :
    Calm h (setVal E o k v h) := by
  have L := stp_calm hE
  simp only [setVal, hp, proxySetX]
  refine calm_seq (psetX_mine hE hm k v) (fun _ h' _ => (?_ : Ev Calm _) h')
  stp_auto L

theorem delVal_mine {h : H P} {o : XJ P} {i : Nat} (hp : proxyOf E o = some i) (hm : IsMine h i) (k : PKey) : Calm h (delVal E o k h) := by
  have L := stp_calm hE
  obtain ⟨r, hr, ho⟩ := hm
  have := L.bumpVersion
  simp only [delVal, hp, pdelete, hr, M.bind_eq, M.pure_eq]
  rw [check_skip ho]
  refine (?_ : Ev Calm _) h
  stp_auto L

theorem pushVal_mine {h : H P} {o : XJ P} {i : Nat} (hp : proxyOf E o = some i) (hm : IsMine h i) (v : XJ P) : Calm h (pushVal E o v h) := by
  have L := stp_calm hE
  unfold pushVal
  refine calm_seq (L.vGet _ _ h) (fun l h1 s1 => calm_seq (setVal_mine hE hp (hm.same s1) _ _) (fun _ h2 s2 =>
    calm_seq (setVal_mine hE hp ((hm.same s1).same s2) _ _) (fun _ h3 _ => L.pure _ h3)))

theorem setVarX_mine {h : H P} {s : Nat} (hs : s ∈ h.owned) (raw : Bool) (v : XJ P) : Calm h (setVarX E s raw v h) := by
  have L := stp_calm hE
  unfold setVarX conv
  rw [check_skip hs]
  refine (?_ : Ev Calm _) h
  stp_auto L

/-! ### Writes to state that the run created -/

omit hE in
/-- The evaluation of `w` from `h` is a write to state that the current run created: the target is a state variable or a
  state field whose source the run owns, or a state proxy that the run created. `Foreign` is the other case. -/
inductive Mine (E : Env P) (J : JS P) (loaded : Bool) (eq : Nat → SV P → SV P → Bool) (ρ : Rho P) (h : H P)
    (σ : Nat → SV P) : Nat → Tm P → Prop
  | var {n x s : Nat} {raw : Bool} {e : Tm P} {v : XJ P} {h1 : H P} {σ1 : Nat → SV P} : find ρ x = some (.ref s raw) →
      Runs E J loaded eq n e ρ h σ (.js v) h1 σ1 → s ∈ h1.owned → Mine E J loaded eq ρ h σ (n + 1) (.asg x e)
  | field {n s : Nat} {raw : Bool} {o e : Tm P} {k : PKey} {fs : List (PKey × LV P)} {v : XJ P} {h1 h2 : H P} {σ1 σ2 : Nat → SV P} :
      Runs E J loaded eq n o ρ h σ (.rcd fs) h1 σ1 → find fs k = some (.ref s raw) →
      Runs E J loaded eq n e ρ h1 σ1 (.js v) h2 σ2 → s ∈ h2.owned → Mine E J loaded eq ρ h σ (n + 1) (.set o k e)
  | prop {n i : Nat} {o e : Tm P} {k : PKey} {ov v : XJ P} {h1 h2 : H P} {σ1 σ2 : Nat → SV P} {r : PR P} :
      Runs E J loaded eq n o ρ h σ (.js ov) h1 σ1 → proxyOf E ov = some i →
      Runs E J loaded eq n e ρ h1 σ1 (.js v) h2 σ2 → prxAt h2 i = some r → r.born = h2.run →
      Mine E J loaded eq ρ h σ (n + 1) (.set o k e)
  | del {n i : Nat} {o : Tm P} {k : PKey} {ov : XJ P} {h1 : H P} {σ1 : Nat → SV P} {r : PR P} :
      Runs E J loaded eq n o ρ h σ (.js ov) h1 σ1 → proxyOf E ov = some i → prxAt h1 i = some r → r.born = h1.run →
      Mine E J loaded eq ρ h σ (n + 1) (.del o k)
  | push {n i : Nat} {o e : Tm P} {ov v : XJ P} {h1 h2 : H P} {σ1 σ2 : Nat → SV P} {r : PR P} :
      Runs E J loaded eq n o ρ h σ (.js ov) h1 σ1 → proxyOf E ov = some i →
      Runs E J loaded eq n e ρ h1 σ1 (.js v) h2 σ2 → prxAt h2 i = some r → r.born = h2.run →
      Mine E J loaded eq ρ h σ (n + 1) (.push o e)

omit hE in
theorem calm_exec {α β : Type} {m : M P α} {f : α → M P β} {h : H P} (hm : Calm h (m h)) (hf : ∀ a h', ∃ b, f a h' = .ret (.ok b h')) (σ : Nat → SV P) :
    NotUnsafe ((M.bind m f h).exec eq σ).1 := by
  have := Prg.All.exec eq σ _ (calm_seq (f := f) hm (fun a h' _ => by obtain ⟨b, hb⟩ := hf a h'; rw [hb]; exact ⟨.refl _, fun _ he => by cases he⟩))
  exact this.2

/-- **A write to state that the run created does not throw `state_unsafe_mutation`** (req state.unsafe-mutation.local), in every
  kind of reaction, whatever is written: with `foreign_throws`, CheckMutation separates exactly the two cases. -/
theorem mine_ok (hO : EnvOwn E) {n : Nat} {w : Tm P} {ρ : Rho P} {h : H P} {σ : Nat → SV P} (hi : OwnInv h) (hrx : h.rx.isSome = true)
    (hw : Mine E J loaded eq ρ h σ n w) : NotUnsafe ((evalT E J loaded n w ρ h).exec eq σ).1 := by
  cases hw with
  | @var n x s raw e v h1 σ1 hx he ho =>
    obtain ⟨A, he⟩ := he
    refine notUnsafe_bind he (notUnsafe_bind (A := []) (h1 := h1) (σ1 := σ1) (a := v) rfl ?_)
    rw [hx]
    exact calm_exec (setVarX_mine hE ho raw v) (fun _ _ => ⟨_, rfl⟩) _
  | @field n s raw o e k fs v h1 h2 σ1 σ2 hob hk he ho =>
    obtain ⟨A, hob⟩ := hob; obtain ⟨B, he⟩ := he
    refine notUnsafe_bind hob (notUnsafe_bind he (notUnsafe_bind (A := []) (h1 := h2) (σ1 := σ2) (a := v) rfl ?_))
    simp only [setP, hk]
    exact calm_exec (calm_seq (setVarX_mine hE ho raw v) (fun _ h' _ => (stp_calm hE).pure _ h')) (fun _ _ => ⟨_, rfl⟩) _
  | @prop n i o e k ov v h1 h2 σ1 σ2 r hob hp he hr hb =>
    obtain ⟨i1, _, s1⟩ := runs_own hO hi hob
    obtain ⟨i2, _, s2⟩ := runs_own hO i1 he
    obtain ⟨A, hob⟩ := hob; obtain ⟨B, he⟩ := he
    refine notUnsafe_bind hob (notUnsafe_bind he (notUnsafe_bind (A := []) (h1 := h2) (σ1 := σ2) (a := v) rfl ?_))
    exact calm_exec (setVal_mine hE hp (.of i2 (by rw [(s1.trans s2).rx]; exact hrx) hr hb) k v) (fun _ _ => ⟨_, rfl⟩) _
  | @del n i o k ov h1 σ1 r hob hp hr hb =>
    obtain ⟨i1, _, s1⟩ := runs_own hO hi hob
    obtain ⟨A, hob⟩ := hob
    exact notUnsafe_bind hob (calm_exec (delVal_mine hE hp (.of i1 (by rw [s1.rx]; exact hrx) hr hb) k) (fun _ _ => ⟨_, rfl⟩) _)
  | @push n i o e ov v h1 h2 σ1 σ2 r hob hp he hr hb =>
    obtain ⟨i1, _, s1⟩ := runs_own hO hi hob
    obtain ⟨i2, _, s2⟩ := runs_own hO i1 he
    obtain ⟨A, hob⟩ := hob; obtain ⟨B, he⟩ := he
    refine notUnsafe_bind hob (notUnsafe_bind he (notUnsafe_bind (A := []) (h1 := h2) (σ1 := σ2) (a := ov) rfl
      (notUnsafe_bind (A := []) (h1 := h2) (σ1 := σ2) (a := v) rfl ?_)))
    exact calm_exec (pushVal_mine hE hp (.of i2 (by rw [(s1.trans s2).rx]; exact hrx) hr hb) v) (fun _ _ => ⟨_, rfl⟩) _

/-- **State created during the evaluation may be written during it** (req state.unsafe-mutation.local): at every write at which a
  run of any reaction arrives, for any program. -/
theorem local_write_ok (hO : EnvOwn E) (k : RK) {n n' : Nat} {t w : Tm P} {ρ ρ' : Rho P} {h h' : H P} {σ σ' : Nat → SV P} (hv : Versions h)
    (hr : Reaches E J loaded eq n' w ρ' h' σ' n t ρ (beginRun k h) σ) (hw : Mine E J loaded eq ρ' h' σ' n' w) :
    NotUnsafe ((evalT E J loaded n' w ρ' h').exec eq σ').1 := by
  obtain ⟨hi, _, hs⟩ := reaches_own hO hr (ownInv_begin hv k)
  exact mine_ok hE hO hi (by rw [hs.rx]; rfl) hw

end SvelteReactivity.Pkg04State06
