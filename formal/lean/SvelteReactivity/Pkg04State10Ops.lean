/-
  Annex D.1, package 04-state-10: the operations of the runtime do not touch the objects of the program.

  `ObjK m`: every run of `m` leaves the list of objects of the memory as it was. It holds of the reads
  and writes of sources, CreateSource, CreateStateProxy, and [[Get]] and [[Set]] of a state proxy, when it
  holds of the user functions that these call (`EnvObj`). The records of the instances, with their
  state fields, are in that list. The proofs are those of `Pkg04State06Ops.lean`, without its operations
  that write an ordinary object.

  Clause references: sec-stateproxyget, sec-stateproxyset, sec-createstateproxy, sec-createsource, sec-set.
-/
import SvelteReactivity.Pkg04State10
import SvelteReactivity.Pkg04State05Programs

namespace SvelteReactivity.Pkg04State10

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type}

/-- Every run of the operation keeps the objects of the program. -/
def ObjK {α : Type} (m : M P α) : Prop := ∀ h, (m h).All (fun r => r.mem.objs = h.objs)

variable [DecidableEq P]

/-- The user functions that the internal methods call keep the memory of the runtime in order (`EnvOp`) and
  the objects of the program. A hypothesis about the program, never an axiom. -/
structure EnvObj (E : Env P) : Prop where
  op : EnvOp E
  fns : ∀ f t args, ObjK (E.fns f t args)
  toPrim : ∀ v, ObjK (E.toPrim v)

namespace ObjK

theorem pure {α : Type} (a : α) : ObjK (M.pure a : M P α) := fun _ => rfl
theorem pure' {α : Type} (a : α) : ObjK (Pure.pure a : M P α) := fun _ => rfl
theorem throw {α : Type} (e : Err) : ObjK (M.throw e : M P α) := fun _ => rfl
theorem getH : ObjK (M.getH : M P (H P)) := fun _ => rfl
theorem getS (s : Nat) : ObjK (M.getS s : M P (SV P)) := fun h => by unfold M.getS; split <;> exact fun _ => rfl
theorem peekS (s : Nat) : ObjK (M.peekS s : M P (SV P)) := fun _ _ => rfl
theorem setS (s : Nat) (v : SV P) : ObjK (M.setS s v : M P Unit) := fun h _ => by dsimp only; split <;> rfl
theorem setSrc (O : POracle P) (s : Nat) (v : SV P) : ObjK (setSrc O s v) := fun h _ => by dsimp only; split <;> rfl
theorem newSrc (v : SV P) (own : Bool) : ObjK (M.newSrc v own : M P Nat) := fun _ => rfl
theorem newVar (v : SV P) : ObjK (fun h => M.newSrc v (inReaction h) h : M P Nat) := fun _ => rfl
theorem check (s : Nat) : ObjK (checkMutation s : M P Unit) := fun h => by
  unfold checkMutation; split <;> (try split) <;> (try split) <;> rfl
theorem addSource (i : Nat) (k : PKey) (s : Nat) : ObjK (addSource i k s : M P Unit) := fun h => by
  unfold StateExt.addSource; split <;> rfl

theorem bind {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, ObjK (f a)) (hm : ObjK m) : ObjK (M.bind m f) := by
  intro h
  unfold M.bind
  refine Prg.All.bind (Q := fun r => r.mem.objs = h.objs) (fun r hr => ?_) _ (hm h)
  cases r with
  | ok a h' => exact Prg.All.imp (fun r' hr' => hr'.trans hr) _ (hf a h')
  | err e h' => exact hr

theorem createProp (i : Nat) (k : PKey) (v : SV P) : ObjK (createProp i k v : M P Nat) := fun h =>
  bind (fun s => bind (fun _ => pure s) (addSource i k s)) (newSrc v _) h

theorem proxifyO (E : Env P) (own : Bool) (v : XJ P) : ObjK (proxifyO E own v) := fun h => by
  unfold StateExt.proxifyO
  split
  · rfl
  · split
    · rfl
    · rfl
    · rfl

theorem proxify (E : Env P) (v : XJ P) : ObjK (proxify E v) := fun h => proxifyO E _ v h
theorem nested (E : Env P) (born : Nat) (v : XJ P) : ObjK (fun h => StateExt.proxifyO E (ownAs h born) v h) := fun h => proxifyO E _ v h

end ObjK

/-- Closes `ObjK` of a composite operation from the steps and the hypotheses. -/
syntax "objk_auto" : tactic
macro_rules
  | `(tactic| objk_auto) => `(tactic| repeat' (first
      | with_reducible exact ObjK.pure _
      | with_reducible exact ObjK.pure' _
      | with_reducible exact ObjK.throw _
      | with_reducible exact ObjK.getH
      | with_reducible exact ObjK.getS _
      | with_reducible exact ObjK.peekS _
      | with_reducible exact ObjK.setS _ _
      | with_reducible exact ObjK.setSrc _ _ _
      | with_reducible exact ObjK.createProp _ _ _
      | with_reducible exact ObjK.check _
      | with_reducible exact ObjK.proxify _ _
      | with_reducible exact ObjK.nested _ _ _
      | with_reducible exact ObjK.newVar _
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*]
      | (with_reducible apply ObjK.bind; intro _)
      | split))

/-- The same for the run from a memory, after the branches on that memory. -/
syntax "objk_here" : tactic
macro_rules
  | `(tactic| objk_here) => `(tactic| repeat' (first
      | (refine (?_ : ObjK _) _; objk_auto; done)
      | split))

namespace EnvObj
variable {E : Env P} (L : EnvObj E)
include L

theorem bumpVersion (r : PR P) : ObjK (bumpVersion r : M P Unit) := by
  unfold StateExt.bumpVersion
  simp only [M.bind_eq]
  objk_auto

theorem extendLen (r : PR P) (k : PKey) : ObjK (extendLen E r k) := by
  unfold StateExt.extendLen
  simp only [M.bind_eq, M.pure_eq]
  objk_auto

theorem tGet (t : XJ P) (k : PKey) (recv : XJ P) : ObjK (tGet E t k recv) := by
  intro h
  have hc : ∀ d : Option (Desc P), ObjK (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact ObjK.pure _
    · exact ObjK.pure _
    · exact ObjK.pure _
    · exact L.fns _ _ _
  simp only [StateExt.tGet]
  split
  · exact hc _ h
  · exact hc _ h

theorem initial (born : Nat) (t : XJ P) (k : PKey) (has : Bool) : ObjK (initial E born t k has) := by
  have := L.tGet
  simp only [StateExt.initial, M.bind_eq, M.pure_eq]
  objk_auto

theorem pget (i : Nat) (k : PKey) : ObjK (pget E i k) := by
  intro h
  simp only [StateExt.pget]
  have := L.initial; have := L.tGet
  objk_here

theorem toLen (v : XJ P) : ObjK (toLen E v) := by
  have := L.toPrim
  unfold StateExt.toLen
  simp only [M.bind_eq, M.pure_eq]
  objk_auto

theorem truncOne (i n : Nat) : ObjK (truncOne E i n) := by
  intro h
  simp only [StateExt.truncOne]
  objk_here

theorem truncate (i : Nat) : ∀ ns : List Nat, ObjK (truncate E i ns)
  | [] => ObjK.pure _
  | n :: ns => by
    have := L.truncOne i n; have := truncate i ns
    simp only [StateExt.truncate, M.bind_eq, M.pure_eq]
    objk_auto

theorem psetTail (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (has0 : Bool) : ObjK (psetTail E i r k v has0) := by
  have := L.extendLen; have := L.bumpVersion; have := L.fns
  unfold StateExt.psetTail
  simp only [M.bind_eq, M.pure_eq]
  objk_auto

theorem pset (i : Nat) (k : PKey) (v : XJ P) : ObjK (pset E i k v) := by
  intro h
  simp only [StateExt.pset, M.bind_eq, M.pure_eq]
  have := L.toLen; have := L.truncate; have := L.bumpVersion; have := L.psetTail
  objk_here

theorem callSetter (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (os : List (HObj P)) : ObjK (callSetter E i r k v os) := by
  have := L.fns
  unfold Pkg04State05.callSetter
  objk_auto

theorem psetHit (i : Nat) (r : PR P) (k : PKey) (s : Nat) (v : XJ P) : ObjK (psetHit E i r k s v) := by
  have := L.callSetter; have := L.extendLen; have := L.bumpVersion
  unfold Pkg04State05.psetHit
  objk_auto

theorem psetX (i : Nat) (k : PKey) (v : XJ P) : ObjK (psetX E i k v) := by
  intro h
  simp only [Pkg04State05.psetX]
  have := L.pset; have := L.psetHit
  objk_here

theorem vGet (v : XJ P) (k : PKey) : ObjK (vGet E v k) := by
  have := L.pget; have := L.tGet
  unfold StateExt.vGet
  objk_auto

theorem getVar (s : Nat) : ObjK (getVar s : M P (XJ P)) := by
  unfold StateExt.getVar
  simp only [M.bind_eq, M.pure_eq]
  objk_auto

theorem setVarX (s : Nat) (raw : Bool) (v : XJ P) : ObjK (setVarX E s raw v) := by
  unfold Pkg04State05.setVarX Pkg04State05.conv
  objk_auto

theorem stateVar (raw : Bool) (v : XJ P) : ObjK (stateVar E raw v) := by
  have h1 : ∀ w : XJ P, ObjK (M.bind M.getH (fun h => M.newSrc (P := P) (.js w) (inReaction h))) := fun w => ObjK.newVar _
  unfold StateExt.stateVar
  simp only [M.bind_eq, M.pure_eq]
  objk_auto

theorem proxySetX (i : Nat) (k : PKey) (v : XJ P) : ObjK (proxySetX E i k v) := by
  have := L.psetX
  unfold Pkg04State05.proxySetX
  objk_auto

end EnvObj

end SvelteReactivity.Pkg04State10
