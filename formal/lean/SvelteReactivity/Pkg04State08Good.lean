/-
  Annex D.1, package 04-state-08: every operation keeps the memory well formed and fresh.

  * `prm_good`, `prm_fresh`: the steps of the operations keep `WF` and `Fresh`; with the rules of `Pkg04State06Ops.lean` so does every
    read, assignment and deletion. `Ok.op`: so a program goes from one memory that satisfies the hypotheses of the
    theorems to another.

  Clause references: sec-state-proxy-records, sec-createsource, sec-createpropertysource, sec-createstateproxy.
-/
import SvelteReactivity.Pkg04State08After

namespace SvelteReactivity.Pkg04State08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.Pkg04State06 (Prm Ev)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P}

/-- An operation keeps the memory well formed. -/
def GoodAt (E : Env P) {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop := WF E h → p.All (fun r => WF E r.mem ∧ StateExt.Mono E h r.mem)

/-- An operation keeps the memory fresh. -/
def FreshAt {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop := ∀ (eq : Nat → SV P → SV P → Bool) σ, Fresh h σ → Fresh (p.exec eq σ).1.mem (p.exec eq σ).2.2

theorem kindOf_lset (os : List (HObj P)) (i : Nat) (o o' : HObj P) (ho : os[i]? = some o) (hk : ∀ a p l, o = .ord a p l → ∃ p' l', o' = .ord a p' l')
    (hk' : (∀ a p l, o ≠ .ord a p l) → o' = o) (t : XJ P) : kindOf E (lset os i o') t = kindOf E os t := by
  cases t with
  | ho j =>
    by_cases hji : j = i
    · subst hji
      simp only [kindOf, lset_self os j _ o ho, ho]
      cases o with
      | ord a p l => obtain ⟨p', l', rfl⟩ := hk a p l rfl; cases a <;> rfl
      | _ => rw [hk' (fun _ _ _ h => by cases h)]
    · simp only [kindOf, lset_getElem?_ne os i j _ hji]
  | _ => rfl

theorem good_lset {h : H P} (i : Nat) {o o' : HObj P} (ho : h.objs[i]? = some o) (hk : ∀ a p l, o = .ord a p l → ∃ p' l', o' = .ord a p' l')
    (hk' : (∀ a p l, o ≠ .ord a p l) → o' = o) (hw : WF E h) : WF E { h with objs := lset h.objs i o' } ∧ StateExt.Mono E h { h with objs := lset h.objs i o' } := by
  have hk := kindOf_lset (E := E) h.objs i o o' ho hk hk'
  refine ⟨⟨hw.pos, fun j r hj => ?_, hw.srcs, hw.nodup⟩,
    ⟨fun j r hr => ⟨r, hr, rfl, rfl, rfl, fun _ hk => hk⟩, fun j o2 ho' => ?_, Nat.le_refl _⟩⟩
  · show kindOf E (lset h.objs i o') r.target = _
    rw [hk]; exact hw.prx j r hj
  · by_cases hji : j = i
    · subst hji
      exact ⟨o', lset_self h.objs j _ o ho, hk _⟩
    · exact ⟨o2, by show (lset h.objs i o')[j]? = _; rw [lset_getElem?_ne h.objs i j _ hji]; exact ho', hk _⟩

theorem prm_good (hE : EnvGood E) : Prm E (GoodAt E) where
  pure := fun a => Good.pure a
  typeError := Good.throw _
  rangeError := Good.throw _
  bind := fun hf hm => Good.bind hm hf
  getH := Good.getH
  getS := Good.getS
  peekS := Good.peekS
  setS := Good.setS
  setSrc := fun s v h hw c => by dsimp only; split <;> exact ⟨hw, StateExt.Mono.refl E h⟩
  createProp := good_createProp E
  check := good_checkMutation E
  proxify := good_proxify E
  nested := fun born v h => good_proxifyO E _ v h
  newVar := fun v h => Good.newSrc E v _ h
  objSet := fun i k v h hw => by
    unfold objSet
    split
    · rename_i o ho
      refine good_lset i ho (fun a p l hh => ?_) (fun hh => ?_) hw
      · subst hh
        simp only [ordSet]
        split
        · cases v <;> exact ⟨_, _, rfl⟩
        · exact ⟨_, _, rfl⟩
      · cases o with
        | ord a p l => exact absurd rfl (hh a p l)
        | _ => rfl
    · exact ⟨hw, StateExt.Mono.refl E h⟩
  objDel := fun i k h hw => by
    unfold objDel
    split
    · rename_i o ho
      refine good_lset i ho (fun a p l hh => ?_) (fun hh => ?_) hw
      · subst hh
        simp only [ordDel]
        split <;> exact ⟨_, _, rfl⟩
      · cases o with
        | ord a p l => exact absurd rfl (hh a p l)
        | _ => rfl
    · exact ⟨hw, StateExt.Mono.refl E h⟩
  fns := hE.fns
  toPrim := hE.toPrim

theorem prm_fresh (hE : EnvFresh E) : Prm E FreshAt where
  pure := fun a h eq σ hf => hf
  typeError := fun h eq σ hf => hf
  rangeError := fun h eq σ hf => hf
  bind := fun hf hm h eq σ hr => FreshOp.bind (fun eq σ h => hm h eq σ) (fun a eq σ h => hf a h eq σ) eq σ h hr
  getH := fun h eq σ hf => hf
  getS := fun s h eq σ => FreshOp.getS s eq σ h
  peekS := fun s h eq σ => FreshOp.peekS s eq σ h
  setS := fun s v h eq σ => FreshOp.setS s v eq σ h
  setSrc := fun s v h eq σ hf => by
    simp only [setSrc, Prg.exec]
    split
    · rename_i hc
      simp only [Prg.exec, Res.mem]
      refine ⟨fun t ht => ?_, hf.inits, hf.owned, hf.pos⟩
      have hts : t ≠ s := by have := hc.1; omega
      split
      · exact hf.unset t ht
      · rw [fset_ne _ _ hts]; exact hf.unset t ht
    · exact hf
  createProp := fun i k v h eq σ => fresh_createProp i k v eq σ h
  check := fun s h eq σ => fresh_checkMutation s eq σ h
  proxify := fun v h eq σ => fresh_proxify E v eq σ h
  nested := fun born v h eq σ => fresh_proxifyO E _ v eq σ h
  newVar := fun v h eq σ => FreshOp.newSrc v _ eq σ h
  objSet := fun i k v h eq σ hf => by unfold objSet; split <;> exact ⟨hf.unset, hf.inits, hf.owned, hf.pos⟩
  objDel := fun i k h eq σ hf => by unfold objDel; split <;> exact ⟨hf.unset, hf.inits, hf.owned, hf.pos⟩
  fns := fun f t args h eq σ => hE.fns f t args eq σ h
  toPrim := fun v h eq σ => hE.toPrim v eq σ h

variable {eq : Nat → SV P → SV P → Bool}

/-- An operation goes from a memory that satisfies the hypotheses of the theorems to another. -/
theorem Ok.op {α : Type} {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {p : Prg (SV P) (Res P α)} (h1 : GoodAt E h p) (h2 : FreshAt h p) :
    Ok E (p.exec eq σ).1.mem (p.exec eq σ).2.2 := ⟨(Prg.All.exec eq σ p (h1 hk.wf)).1, h2 eq σ hk.fresh⟩

end SvelteReactivity.Pkg04State08
