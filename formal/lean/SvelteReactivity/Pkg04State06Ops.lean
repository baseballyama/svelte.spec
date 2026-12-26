/-
  Annex D.1, package 04-state-06: a property of the steps of the runtime holds of its operations.

  `Prm E W`: the property `W` of a run from a memory holds of the steps of the runtime (reads and writes of
  sources, CreateSource, CreateStateProxy, CheckMutation, the user functions) and is kept by sequencing. Then it
  holds of the operations that a program performs: [[Get]], [[Set]], [[Delete]], `push`, the declaration and the
  assignment of a state variable (`Prm.vGet`, `Prm.setVal`, `Prm.delVal`, `Prm.pushVal`, `Prm.stateVar`,
  `Prm.setVarX`).

  Clause references: sec-stateproxyget, sec-stateproxyset, sec-stateproxydelete, sec-createpropertysource,
  sec-initializestatevariable, sec-set.
-/
import SvelteReactivity.Pkg04State06Logic
import SvelteReactivity.StateIntWF

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type}

/-- The property of the runs of `m` from every memory. -/
def Ev (W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop) {α : Type} (m : M P α) : Prop := ∀ h, W h (m h)

variable [DecidableEq P]

/-- A property of runs that holds of the steps of the runtime and is kept by sequencing. -/
structure Prm (E : Env P) (W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop) : Prop where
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
  check : ∀ s, Ev W (checkMutation s : M P Unit)
  proxify : ∀ v, Ev W (proxify E v)
  nested : ∀ born v, Ev W (fun h => proxifyO E (ownAs h born) v h)
  newVar : ∀ v, Ev W (fun h => M.newSrc v (inReaction h) h)
  objSet : ∀ i k v, Ev W (objSet E i k v)
  objDel : ∀ i k, Ev W (objDel i k : M P Unit)
  fns : ∀ f t args, Ev W (E.fns f t args)
  toPrim : ∀ v, Ev W (E.toPrim v)

theorem Prm.pure' {E : Env P} {W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop} (L : Prm E W) {α : Type} (a : α) :
    Ev W (Pure.pure a : M P α) := L.pure a

/-- Closes the property of a composite operation from the steps and the hypotheses. -/
syntax "prm_auto" ident : tactic
macro_rules
  | `(tactic| prm_auto $L:ident) => `(tactic| repeat' (first
      | with_reducible exact Prm.pure $L _
      | with_reducible exact Prm.pure' $L _
      | with_reducible exact Prm.typeError $L
      | with_reducible exact Prm.rangeError $L
      | with_reducible exact Prm.getH $L
      | with_reducible exact Prm.getS $L _
      | with_reducible exact Prm.peekS $L _
      | with_reducible exact Prm.setS $L _ _
      | with_reducible exact Prm.setSrc $L _ _
      | with_reducible exact Prm.createProp $L _ _ _
      | with_reducible exact Prm.check $L _
      | with_reducible exact Prm.proxify $L _
      | with_reducible exact Prm.nested $L _ _
      | with_reducible exact Prm.newVar $L _
      | with_reducible exact Prm.objSet $L _ _ _
      | with_reducible exact Prm.objDel $L _ _
      | with_reducible exact Prm.fns $L _ _ _
      | with_reducible exact Prm.toPrim $L _
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*]
      | (with_reducible apply Prm.bind $L; intro _)
      | split))

/-- The same for the run from a memory, after the branches on that memory. -/
syntax "prm_here" ident : tactic
macro_rules
  | `(tactic| prm_here $L:ident) => `(tactic| repeat' (first
      | (refine (?_ : Ev _ _) _; prm_auto $L; done)
      | split))

namespace Prm
variable {E : Env P} {W : ∀ {α : Type}, H P → Prg (SV P) (Res P α) → Prop} (L : Prm E W)
include L

theorem bumpVersion (r : PR P) : Ev W (bumpVersion r : M P Unit) := by
  unfold StateExt.bumpVersion
  simp only [M.bind_eq]
  prm_auto L

theorem extendLen (r : PR P) (k : PKey) : Ev W (extendLen E r k) := by
  unfold StateExt.extendLen
  simp only [M.bind_eq, M.pure_eq]
  prm_auto L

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
  prm_auto L

theorem pget (i : Nat) (k : PKey) : Ev W (pget E i k) := by
  intro h
  simp only [StateExt.pget]
  have := L.initial; have := L.tGet
  prm_here L

theorem toLen (v : XJ P) : Ev W (toLen E v) := by
  unfold StateExt.toLen
  simp only [M.bind_eq, M.pure_eq]
  prm_auto L

theorem truncOne (i n : Nat) : Ev W (truncOne E i n) := by
  intro h
  simp only [StateExt.truncOne]
  prm_here L

theorem truncate (i : Nat) : ∀ ns : List Nat, Ev W (truncate E i ns)
  | [] => L.pure _
  | n :: ns => by
    have := L.truncOne i n; have := truncate i ns
    simp only [StateExt.truncate, M.bind_eq, M.pure_eq]
    prm_auto L

theorem psetTail (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (has0 : Bool) : Ev W (psetTail E i r k v has0) := by
  have := L.extendLen; have := L.bumpVersion
  unfold StateExt.psetTail
  simp only [M.bind_eq, M.pure_eq]
  prm_auto L

theorem pset (i : Nat) (k : PKey) (v : XJ P) : Ev W (pset E i k v) := by
  intro h
  simp only [StateExt.pset, M.bind_eq, M.pure_eq]
  have := L.toLen; have := L.truncate; have := L.bumpVersion; have := L.psetTail
  prm_here L

theorem callSetter (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (os : List (HObj P)) : Ev W (callSetter E i r k v os) := by
  unfold Pkg04State05.callSetter
  prm_auto L

theorem psetHit (i : Nat) (r : PR P) (k : PKey) (s : Nat) (v : XJ P) : Ev W (psetHit E i r k s v) := by
  have := L.callSetter; have := L.extendLen; have := L.bumpVersion
  unfold Pkg04State05.psetHit
  prm_auto L

theorem psetX (i : Nat) (k : PKey) (v : XJ P) : Ev W (psetX E i k v) := by
  intro h
  simp only [Pkg04State05.psetX]
  have := L.pset; have := L.psetHit
  prm_here L

theorem setVal (o : XJ P) (k : PKey) (v : XJ P) : Ev W (setVal E o k v) := by
  have := L.psetX
  unfold Pkg04State05.setVal Pkg04State05.proxySetX
  prm_auto L

theorem pdelete (i : Nat) (k : PKey) : Ev W (pdelete E i k) := by
  intro h
  simp only [StateExt.pdelete, M.bind_eq, M.pure_eq]
  have := L.bumpVersion
  prm_here L

theorem delVal (o : XJ P) (k : PKey) : Ev W (delVal E o k) := by
  have := L.pdelete
  unfold Pkg04State05.delVal
  prm_auto L

theorem vGet (v : XJ P) (k : PKey) : Ev W (vGet E v k) := by
  have := L.pget; have := L.tGet
  unfold StateExt.vGet
  prm_auto L

theorem pushVal (o v : XJ P) : Ev W (pushVal E o v) := by
  have := L.setVal; have := L.vGet
  unfold Pkg04State05.pushVal
  dsimp only
  prm_auto L

theorem getVar (s : Nat) : Ev W (getVar s : M P (XJ P)) := by
  unfold StateExt.getVar
  simp only [M.bind_eq, M.pure_eq]
  prm_auto L

theorem setVarX (s : Nat) (raw : Bool) (v : XJ P) : Ev W (setVarX E s raw v) := by
  unfold Pkg04State05.setVarX Pkg04State05.conv
  prm_auto L

theorem stateVar (raw : Bool) (v : XJ P) : Ev W (stateVar E raw v) := by
  have h1 : ∀ w : XJ P, Ev W (M.bind M.getH (fun h => M.newSrc (P := P) (.js w) (inReaction h))) := fun w => L.newVar _
  unfold StateExt.stateVar
  simp only [M.bind_eq, M.pure_eq]
  prm_auto L

end Prm

end SvelteReactivity.Pkg04State06
