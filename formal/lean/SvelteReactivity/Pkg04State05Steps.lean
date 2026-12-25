/-
  Annex D.1, package 04-state-05: the runs of the operations of `Pkg04State05.lean`.

  `conv_ret`: what CreateStateProxy gives for a value, and that it writes no source; `setSrc_exec`:
  Set changes a source if and only if StrictEquals finds the new value different from the current
  one; `setVarX_exec`: the assignment of a state variable; `X.exec_ok`, `X.exec_err`: sequencing.

  Clause references: sec-createstateproxy, sec-set, sec-internalset, sec-state-equality,
  sec-checkmutation.
-/
import SvelteReactivity.Pkg04State05

namespace SvelteReactivity.Pkg04State05

open SvelteReactivity SvelteReactivity.StateExt

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P]

/-! ### Sequencing -/

namespace X
variable {α β : Type}

theorem exec_ok {m : X P α} {f : α → X P β} {e e1 : Slots} {h h1 : H P} {eq : Nat → SV P → SV P → Bool}
    {σ σ1 : Nat → SV P} {a : α} {A : List (Prg.Act (SV P))}
    (hm : (m e h).exec eq σ = ((.ok a h1, e1), A, σ1)) :
    (X.bind m f e h).exec eq σ =
      (((f a e1 h1).exec eq σ1).1, A ++ ((f a e1 h1).exec eq σ1).2.1, ((f a e1 h1).exec eq σ1).2.2) := by
  unfold X.bind; rw [Prg.exec_bind, hm]

theorem exec_err {m : X P α} {f : α → X P β} {e e1 : Slots} {h h1 : H P} {eq : Nat → SV P → SV P → Bool}
    {σ σ1 : Nat → SV P} {x : Err} {A : List (Prg.Act (SV P))}
    (hm : (m e h).exec eq σ = ((.err x h1, e1), A, σ1)) :
    (X.bind m f e h).exec eq σ = ((.err x h1, e1), A, σ1) := by
  unfold X.bind; rw [Prg.exec_bind, hm]; simp [Prg.exec]

theorem lift_exec (m : M P α) (e : Slots) (h : H P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) :
    (X.lift m e h).exec eq σ = ((((m h).exec eq σ).1, e), ((m h).exec eq σ).2.1, ((m h).exec eq σ).2.2) := by
  unfold X.lift; rw [Prg.exec_bind]; simp [Prg.exec]

theorem pure_exec (a : α) (e : Slots) (h : H P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) :
    (X.pure a e h).exec eq σ = ((.ok a h, e), [], σ) := rfl

end X

/-! ### The value of a source -/

/-- The current value of a source (sec-createsource, sec-get): the one that the machine holds, or the
  initial value if no Set has written the source. -/
def cur (h : H P) (σ : Nat → SV P) (s : Nat) : SV P := M.resolve h s (σ s)

/-- The current value of a state variable, as a JavaScript value. -/
def val (h : H P) (σ : Nat → SV P) (s : Nat) : XJ P := decode (cur h σ s)

/-- The values of the sources after Set(s, v) (sec-internalset): changed only when StrictEquals finds
  `v` different from the current value. -/
def setTo (O : POracle P) (h : H P) (σ : Nat → SV P) (s : Nat) (v : SV P) : Nat → SV P :=
  if svEq O v (cur h σ s) = false then fset σ s v else σ

theorem svEq_unset (O : POracle P) (v : SV P) : svEq O v .unset = false := by cases v <;> rfl

theorem setTo_ne (O : POracle P) (h : H P) (σ : Nat → SV P) (s t : Nat) (v : SV P) (ht : t ≠ s) :
    setTo O h σ s v t = σ t := by
  unfold setTo; split
  · exact fset_ne _ _ ht
  · rfl

theorem cur_written (h : H P) (σ : Nat → SV P) (s : Nat) (v : XJ P) : cur h (fset σ s (.js v)) s = .js v := by
  simp [cur, M.resolve]

/-- The value after Set (state.equality.strict): the new value, or, when StrictEquals finds the two
  equal, the value that the source had. -/
theorem cur_setTo (O : POracle P) (h : H P) (σ : Nat → SV P) (s : Nat) (v : XJ P) :
    cur h (setTo O h σ s (.js v)) s = if svEq O (.js v) (cur h σ s) = false then .js v else cur h σ s := by
  unfold setTo
  split
  · exact cur_written h σ s v
  · rfl

/-- A current value that StrictEquals finds equal to an object is that object. -/
theorem svEq_obj {O : POracle P} {v : XJ P} {w : SV P} (hv : ∀ p, v ≠ .prim p) (h : svEq O (.js v) w = true) :
    w = .js v := by
  cases w with
  | js w =>
    cases v with
    | prim p => exact absurd rfl (hv p)
    | undef => cases w <;> simp_all [svEq, xjEq]
    | ext a => cases w <;> simp_all [svEq, xjEq]
    | prx a => cases w <;> simp_all [svEq, xjEq]
    | ho a => cases w <;> simp_all [svEq, xjEq]
  | _ => simp [svEq] at h

theorem setSrc_exec (O : POracle P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (s : Nat)
    (v : SV P) (hs : s < h.nsrc) (hEq : ∀ v w, eq s v w = svEq O v w) :
    (setSrc O s v h).exec eq σ = (.ok () h,
      .peek s :: (if svEq O v (cur h σ s) = false then [.set s v] else []), setTo O h σ s v) := by
  simp only [setSrc, Prg.exec, hs, true_and]
  by_cases hc : svEq O v (cur h σ s) = false
  · have hσ : eq s v (σ s) = false := by
      rw [hEq]
      cases hx : σ s with
      | unset => exact svEq_unset O v
      | _ => simpa [cur, M.resolve, hx] using hc
    have hc' : svEq O v (M.resolve h s (σ s)) = false := hc
    simp [hc', hc, Prg.exec, hσ, setTo]
  · have hc' : ¬ svEq O v (M.resolve h s (σ s)) = false := hc
    simp [hc', hc, Prg.exec, setTo]

/-! ### CreateStateProxy -/

/-- What changes when CreateStateProxy(v) or nothing is performed: `pv` is the value stored. -/
structure Conv (E : Env P) (raw : Bool) (v : XJ P) (h : H P) (pv : XJ P) (h' : H P) : Prop where
  objs : h'.objs = h.objs
  rx : h'.rx = h.rx
  untrack : h'.untrack = h.untrack
  run : h'.run = h.run
  log : h'.log = h.log
  nsrc : h.nsrc ≤ h'.nsrc
  inits : ∃ l, h'.inits = h.inits ++ l ∧ ∀ q ∈ l, h.nsrc ≤ q.1
  owned : ∀ s, s < h.nsrc → (s ∈ h'.owned ↔ s ∈ h.owned)
  same : raw = true ∨ isStateProxy E v = true ∨
    (kindOf E h.objs v ≠ some .plain ∧ kindOf E h.objs v ≠ some .array) → pv = v ∧ h' = h
  proxied : raw = false → isStateProxy E v = false →
    (kindOf E h.objs v = some .plain ∨ kindOf E h.objs v = some .array) →
    pv = .prx h.prx.length ∧ ∃ r, h'.prx = h.prx ++ [r] ∧ r.target = v

theorem Conv.refl {E : Env P} {raw : Bool} {v : XJ P} {h : H P}
    (hc : raw = true ∨ isStateProxy E v = true ∨
      (kindOf E h.objs v ≠ some .plain ∧ kindOf E h.objs v ≠ some .array)) : Conv E raw v h v h :=
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, ⟨[], by simp, by simp⟩, fun _ _ => Iff.rfl, fun _ => ⟨rfl, rfl⟩,
    fun h1 h2 h3 => by
      rcases hc with hc | hc | ⟨hc, hc'⟩
      · rw [h1] at hc; cases hc
      · rw [h2] at hc; cases hc
      · rcases h3 with h3 | h3
        · exact absurd h3 hc
        · exact absurd h3 hc'⟩

theorem mkProxyO_conv (E : Env P) (v : XJ P) (arr : Bool) (h : H P) (hs : isStateProxy E v = false)
    (hk : kindOf E h.objs v = some .plain ∨ kindOf E h.objs v = some .array) :
    ∃ h', mkProxyO E (inReaction h) v arr h = .ret (.ok (.prx h.prx.length) h') ∧
      Conv E false v h (.prx h.prx.length) h' := by
  cases arr
  · simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_succ _, ⟨[_], rfl, by simp⟩, fun s hs => ?_, ?_, ?_⟩⟩
    · dsimp only
      split
      · simp; omega
      · exact Iff.rfl
    · rintro (h1 | h1 | ⟨h1, h2⟩)
      · cases h1
      · rw [hs] at h1; cases h1
      · rcases hk with hk | hk
        · exact absurd hk h1
        · exact absurd hk h2
    · exact fun _ _ _ => ⟨rfl, _, rfl, rfl⟩
  · simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, ite_true]
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, by dsimp only; omega, ⟨[(h.nsrc, .ver 0), (h.nsrc + 1, .js (.prim (E.O.ofNat (tLen E h.objs v))))], by simp, by simp⟩, fun s hs => ?_, ?_, ?_⟩⟩
    · dsimp only
      split
      · simp; omega
      · exact Iff.rfl
    · rintro (h1 | h1 | ⟨h1, h2⟩)
      · cases h1
      · rw [hs] at h1; cases h1
      · rcases hk with hk | hk
        · exact absurd hk h1
        · exact absurd hk h2
    · exact fun _ _ _ => ⟨rfl, _, rfl, rfl⟩

/-- **What a state variable stores** (state.decl.write, state.raw.no-proxy): the conversion completes at
  once, without reading or writing a source. -/
theorem conv_ret (E : Env P) (raw : Bool) (v : XJ P) (h : H P) :
    ∃ pv h', conv E raw v h = .ret (.ok pv h') ∧ Conv E raw v h pv h' := by
  cases raw
  · by_cases hs : isStateProxy E v = true
    · refine ⟨v, h, ?_, .refl (.inr (.inl hs))⟩
      simp [conv, proxify, proxifyO, hs, M.pure]
    · have hs' : isStateProxy E v = false := by simpa using hs
      by_cases hk : kindOf E h.objs v = some .plain
      · obtain ⟨h', h1, h2⟩ := mkProxyO_conv E v false h hs' (.inl hk)
        refine ⟨_, h', ?_, h2⟩
        simp only [conv, Bool.false_eq_true, ite_false, proxify, proxifyO, hs', hk]
        exact h1
      · by_cases hk' : kindOf E h.objs v = some .array
        · obtain ⟨h', h1, h2⟩ := mkProxyO_conv E v true h hs' (.inr hk')
          refine ⟨_, h', ?_, h2⟩
          simp only [conv, Bool.false_eq_true, ite_false, proxify, proxifyO, hs', hk']
          exact h1
        · refine ⟨v, h, ?_, .refl (.inr (.inr ⟨hk, hk'⟩))⟩
          simp only [conv, Bool.false_eq_true, ite_false, proxify, proxifyO, hs']
          rfl
  · exact ⟨v, h, rfl, .refl (.inl rfl)⟩

theorem initOf_append (s n : Nat) (hs : s < n) : ∀ (l l' : List (Nat × SV P)), (∀ q ∈ l', n ≤ q.1) →
    M.initOf (l ++ l') s = M.initOf l s
  | [], [], _ => rfl
  | [], q :: l', h => by
    have : q.1 ≠ s := by have := h q (.head _); omega
    simp only [List.nil_append, M.initOf, this, ite_false]
    exact initOf_append s n hs [] l' (fun q hq => h q (.tail _ hq))
  | q :: l, l', h => by
    simp only [List.cons_append, M.initOf]
    split
    · rfl
    · exact initOf_append s n hs l l' h

/-- The conversion does not change the value of any source that exists. -/
theorem Conv.cur {E : Env P} {raw : Bool} {v pv : XJ P} {h h' : H P} (hc : Conv E raw v h pv h') (σ : Nat → SV P)
    {s : Nat} (hs : s < h.nsrc) : Pkg04State05.cur h' σ s = Pkg04State05.cur h σ s := by
  obtain ⟨l, h1, h2⟩ := hc.inits
  unfold Pkg04State05.cur M.resolve
  cases σ s <;> simp only
  rw [h1]
  exact initOf_append s h.nsrc hs _ _ h2

theorem Conv.fresh {E : Env P} {raw : Bool} {v pv : XJ P} {h h' : H P} (_hc : Conv E raw v h pv h')
    (hr : conv E raw v h = .ret (.ok pv h')) {σ : Nat → SV P} (hf : Fresh h σ) : Fresh h' σ := by
  have : FreshOp (conv E raw v : M P (XJ P)) := by
    unfold conv; split
    · exact FreshOp.pure _
    · exact fresh_proxify E v
  have := this (fun _ _ _ => true) σ h hf
  rw [hr] at this
  exact this

/-- The value stored is no plain object or array, unless the variable is raw. -/
theorem Conv.stable {E : Env P} {v pv : XJ P} {h h' : H P} (hc : Conv E false v h pv h') :
    isStateProxy E pv = true ∨ (kindOf E h'.objs pv ≠ some .plain ∧ kindOf E h'.objs pv ≠ some .array) := by
  by_cases hs : isStateProxy E v = true
  · obtain ⟨rfl, rfl⟩ := hc.same (.inr (.inl hs)); exact .inl hs
  · by_cases hk : kindOf E h.objs v = some .plain ∨ kindOf E h.objs v = some .array
    · obtain ⟨rfl, _⟩ := hc.proxied rfl (by simpa using hs) hk; exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := hc.same (.inr (.inr ⟨fun h => hk (.inl h), fun h => hk (.inr h)⟩))
      exact .inr ⟨fun h => hk (.inl h), fun h => hk (.inr h)⟩

/-! ### The assignment of a state variable -/

/-- CheckMutation passes (sec-checkmutation): no reaction runs, or an effect that may write, or the
  running reaction owns the source, or the write is inside `untrack`. -/
def MayWrite (s : Nat) (h : H P) : Prop := checkMutation s h = .ret (.ok () h)

theorem mayWrite_of (h : H P) (s : Nat) (hrx : h.rx = none ∨ h.rx = some .effect) : MayWrite s h :=
  checkMutation_ok h s hrx

/-- CheckMutation either passes or throws `state_unsafe_mutation`. -/
theorem checkMutation_cases (s : Nat) (h : H P) :
    MayWrite s h ∨ checkMutation s h = .ret (.err (.rt "state_unsafe_mutation") h) := by
  unfold MayWrite checkMutation
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · split
      · exact .inr rfl
      · exact .inl rfl

/-- The run of an assignment (state.decl.write). -/
theorem setVarX_exec (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) {h : H P} {s : Nat} (raw : Bool)
    (v : XJ P) (hs : s < h.nsrc) (hw : MayWrite s h) (hEq : ∀ v w, eq s v w = svEq E.O v w) :
    ∃ pv h', conv E raw v h = .ret (.ok pv h') ∧ Conv E raw v h pv h' ∧
      (setVarX E s raw v h).exec eq σ = (.ok pv h',
        .peek s :: (if svEq E.O (.js pv) (cur h σ s) = false then [.set s (.js pv)] else []),
        setTo E.O h σ s (.js pv)) := by
  obtain ⟨pv, h', h1, h2⟩ := conv_ret E raw v h
  refine ⟨pv, h', h1, h2, ?_⟩
  have hc : setTo E.O h' σ s (.js pv) = setTo E.O h σ s (.js pv) := by unfold setTo; rw [h2.cur σ hs]
  have hs' := setSrc_exec E.O eq σ h' s (.js pv) (Nat.lt_of_lt_of_le hs h2.nsrc) hEq
  rw [h2.cur σ hs, hc] at hs'
  unfold setVarX M.bind
  rw [hw]
  simp only [Prg.bind, h1]
  rw [Prg.exec_bind, hs']
  simp [M.pure, Prg.exec]

/-- Where CheckMutation fails, the assignment throws and nothing changes. -/
theorem setVarX_unsafe (E : Env P) {h : H P} {s : Nat} (raw : Bool) (v : XJ P)
    (hw : checkMutation s h = .ret (.err (.rt "state_unsafe_mutation") h)) :
    setVarX E s raw v h = .ret (.err (.rt "state_unsafe_mutation") h) := by
  unfold setVarX M.bind; rw [hw]; rfl

end SvelteReactivity.Pkg04State05
