/-
  Annex D.1, package 04-state-06: a property of the operations of the runtime holds of every program.

  `Lg A Q`: the property `Q` of operations holds of the operations of the runtime and is kept by sequencing,
  `untrack`, `try` and nested runs of deriveds whose mode satisfies `A`. `Lg.evalT` and `Lg.evalDs`: then it holds
  of the evaluation of every program whose deriveds satisfy `A` (`Tm.Der`), through all its calls, closures and
  getters. The package uses it for `Op` (a program keeps the run and the memory fresh), `OwnAt`, `QuietAt`,
  `SrcAt` and `Mono`.
-/
import SvelteReactivity.Pkg04State06

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false

variable {P : Type}

/-- Every derived that the expression creates, at any depth and in any function, was created in a component of
  a mode that satisfies `A`. -/
def Tm.Der (A : Option Mode → Prop) : Tm P → Prop
  | .prim _ | .undef | .obj _ | .var _ | .rnil => True
  | .fld o _ e | .set o _ e | .push o e | .seq o e | .bin _ o e | .app o e | .letv _ o e | .state _ _ o e
  | .rget o _ e | .rval o _ e => o.Der A ∧ e.Der A
  | .asg _ e | .get e _ | .del e _ | .lam _ e | .rcell e _ _ | .untrack e | .attempt e | .print e => e.Der A
  | .ite c a b => c.Der A ∧ a.Der A ∧ b.Der A
  | .derived c e => A c ∧ e.Der A

theorem Tm.Der.all : ∀ t : Tm P, t.Der (fun _ => True) := by
  intro t; induction t <;> simp_all [Tm.Der]

/-- The same for the functions that a value contains. -/
inductive LV.Der (A : Option Mode → Prop) : LV P → Prop
  | js (v : XJ P) : LV.Der A (.js v)
  | ref (s : Nat) (raw : Bool) : LV.Der A (.ref s raw)
  | clo (x : Nat) (b : Tm P) (ρ : List (Nat × LV P)) : b.Der A → (∀ p ∈ ρ, LV.Der A p.2) → LV.Der A (.clo x b ρ)
  | acc (b : Tm P) (ρ : List (Nat × LV P)) : b.Der A → (∀ p ∈ ρ, LV.Der A p.2) → LV.Der A (.acc b ρ)
  | rcd (fs : List (PKey × LV P)) : (∀ p ∈ fs, LV.Der A p.2) → LV.Der A (.rcd fs)

/-- The same for the bindings of a scope. -/
def RhoDer (A : Option Mode → Prop) (ρ : Rho P) : Prop := ∀ p ∈ ρ, LV.Der A p.2

/-- The same for the statements of a module or of an instance script. -/
def Dl.Der (A : Option Mode → Prop) : Dl P → Prop
  | .state _ _ e | .const _ e | .run e => e.Der A

section all
/-- Every value satisfies `LV.Der` for the trivial property. -/
theorem LV.Der.all : ∀ v : LV P, LV.Der (fun _ => True) v
  | .js v => .js v
  | .ref s r => .ref s r
  | .clo x b ρ => .clo x b ρ (Tm.Der.all b) (rho ρ)
  | .acc b ρ => .acc b ρ (Tm.Der.all b) (rho ρ)
  | .rcd fs => .rcd fs (fields fs)
where
  /-- The same for a list of bindings. -/
  rho : ∀ (ρ : List (Nat × LV P)), ∀ p ∈ ρ, LV.Der (fun _ => True) p.2
    | [], _, h => absurd h List.not_mem_nil
    | (_, v) :: ρ, p, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact LV.Der.all v
      · exact rho ρ p h
  /-- The same for the members of an object. -/
  fields : ∀ (ρ : List (PKey × LV P)), ∀ p ∈ ρ, LV.Der (fun _ => True) p.2
    | [], _, h => absurd h List.not_mem_nil
    | (_, v) :: ρ, p, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact LV.Der.all v
      · exact fields ρ p h
end all

theorem RhoDer.all (ρ : Rho P) : RhoDer (fun _ => True) ρ := fun p _ => LV.Der.all p.2

theorem Dl.Der.all (d : Dl P) : d.Der (fun _ => True) := by cases d <;> exact Tm.Der.all _

theorem RhoDer.cons {A : Option Mode → Prop} {ρ : Rho P} {x : Nat} {v : LV P} (hv : LV.Der A v) (h : RhoDer A ρ) :
    RhoDer A ((x, v) :: ρ) := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hv
  · exact h p hp

theorem find_der {κ : Type} [DecidableEq κ] {A : Option Mode → Prop} : ∀ {l : List (κ × LV P)} {k : κ} {v : LV P},
    (∀ p ∈ l, LV.Der A p.2) → find l k = some v → LV.Der A v
  | [], _, _, _, h => by simp [find] at h
  | (k', w) :: l, k, v, hl, h => by
    unfold find at h
    split at h
    · cases h; exact hl _ List.mem_cons_self
    · exact find_der (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h

/-- Every value that the operation can return satisfies `R`. -/
def Ret {α : Type} (R : α → Prop) (m : M P α) : Prop := ∀ h, (m h).All (fun r => ∀ a h', r = .ok a h' → R a)

theorem all_true {S α : Type} {Q : α → Prop} (hq : ∀ a, Q a) : ∀ p : Prg S α, p.All Q
  | .ret _ => hq _
  | .get _ k => fun v => all_true hq (k v)
  | .peek _ k => fun v => all_true hq (k v)
  | .set _ _ k => all_true hq k

namespace Ret
variable {α β : Type} {R : α → Prop} {S : β → Prop}

theorem pure {a : α} (h : R a) : Ret R (M.pure a : M P α) := fun _ _ _ he => by cases he; exact h
theorem throw (e : Err) : Ret R (M.throw e : M P α) := fun _ _ _ he => by cases he
theorem any (hr : ∀ a, R a) (m : M P α) : Ret R m := fun h => all_true (fun _ _ _ _ => hr _) (m h)

theorem bind {m : M P α} {f : α → M P β} (hm : Ret R m) (hf : ∀ a, R a → Ret S (f a)) : Ret S (M.bind m f) := by
  intro h
  unfold M.bind
  refine Prg.All.bind (Q := fun r => ∀ a h', r = .ok a h' → R a) (fun r hr => ?_) _ (hm h)
  cases r with
  | ok a h' => exact hf a (hr a h' rfl) h'
  | err e h' => exact fun _ _ he => by cases he

/-- Sequencing after an operation whose value does not matter. -/
theorem bind' {m : M P α} {f : α → M P β} (hf : ∀ a, Ret S (f a)) : Ret S (M.bind m f) :=
  bind (R := fun _ => True) (any (fun _ => trivial) m) (fun a _ => hf a)

end Ret

theorem bind_congr_all {S α β : Type} {Q : α → Prop} {f f' : α → Prg S β} (hf : ∀ a, Q a → f a = f' a) :
    ∀ p : Prg S α, p.All Q → p.bind f = p.bind f'
  | .ret a, h => hf a h
  | .get s k, h => by simp only [Prg.bind]; exact congrArg _ (funext fun v => bind_congr_all hf (k v) (h v))
  | .peek s k, h => by simp only [Prg.bind]; exact congrArg _ (funext fun v => bind_congr_all hf (k v) (h v))
  | .set s v k, h => by simp only [Prg.bind]; exact congrArg _ (bind_congr_all hf k h)

/-- Sequencing with what is known of the values of the first operation, for a property that is kept by
  sequencing and holds of the operation that throws. -/
theorem bind_known {Q : ∀ {α : Type}, M P α → Prop} (ht : ∀ {α : Type}, Q (M.throw .typeError : M P α))
    (hb : ∀ {α β : Type} {m : M P α} {f : α → M P β}, Q m → (∀ a, Q (f a)) → Q (M.bind m f)) {α β : Type} {m : M P α}
    {f : α → M P β} (R : α → Prop) (hm : Q m) (hr : Ret R m) (hf : ∀ a, R a → Q (f a)) : Q (M.bind m f) := by
  classical
  have h1 : M.bind m f = M.bind m (fun a => if R a then f a else M.throw .typeError) := by
    funext h
    refine bind_congr_all (fun r hr => ?_) _ (hr h)
    cases r with
    | ok a h' => simp only [hr a h' rfl, ite_true]
    | err e h' => rfl
  rw [h1]
  refine hb hm (fun a => ?_)
  by_cases ha : R a
  · simp only [ha, ite_true]; exact hf a ha
  · simp only [ha, ite_false]; exact ht

variable [DecidableEq P] {E : Env P} {J : JS P} {loaded : Bool}

/-- A property of operations that holds of the operations of the runtime and is kept by the ways in which a
  program composes them. `bind` may use what is known of the values of the first operation. -/
structure Lg (E : Env P) (J : JS P) (loaded : Bool) (A : Option Mode → Prop) (Q : ∀ {α : Type}, M P α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), Q (M.pure a : M P α)
  typeError : ∀ {α : Type}, Q (M.throw .typeError : M P α)
  rangeError : ∀ {α : Type}, Q (M.throw .rangeError : M P α)
  bind : ∀ {α β : Type} {m : M P α} {f : α → M P β} (R : α → Prop), Q m → Ret R m → (∀ a, R a → Q (f a)) → Q (M.bind m f)
  getVar : ∀ s, Q (getVar s : M P (XJ P))
  vGet : ∀ v k, Q (vGet E v k)
  setVarX : ∀ s raw v, Q (setVarX E s raw v)
  setVal : ∀ o k v, Q (setVal E o k v)
  delVal : ∀ o k, Q (delVal E o k)
  pushVal : ∀ o v, Q (pushVal E o v)
  objSet : ∀ i k v, Q (objSet E i k v)
  stateVar : ∀ raw v, Q (stateVar E raw v)
  alloc : ∀ arr, Q (allocObj (.ord arr [] 0) : M P (XJ P))
  print : ∀ s, Q (printM s : M P Unit)
  untrack : ∀ {m : M P (LV P)}, Q m → Q (StateExt.untrack m)
  attempt : ∀ {m : M P (LV P)}, Q m → Q (attemptM J m)
  inRun : ∀ {m : M P (LV P)} (c : Option Mode), A c → Q m → Q (inRun (kindIn (runesFlag loaded c) .derived) m)

variable {A : Option Mode → Prop} {Q : ∀ {α : Type}, M P α → Prop}

theorem ret_untrack {R : LV P → Prop} {m : M P (LV P)} (hm : Ret R m) : Ret R (StateExt.untrack m) := by
  intro h
  unfold StateExt.untrack
  refine Prg.All.bind (fun r hr => ?_) _ (hm ({ h with untrack := true }))
  cases r with
  | ok a h' => exact fun _ _ he => by cases he; exact hr a h' rfl
  | err e h' => exact fun _ _ he => by cases he

theorem ret_inRun {R : LV P → Prop} {m : M P (LV P)} (k : RK) (hm : Ret R m) : Ret R (inRun k m) := by
  intro h
  unfold inRun
  refine Prg.All.bind (fun r hr => ?_) _ (hm (beginRun k h))
  cases r with
  | ok a h' => exact fun _ _ he => by cases he; exact hr a h' rfl
  | err e h' => exact fun _ _ he => by cases he

theorem ret_attempt {m : M P (LV P)} (hm : Ret (LV.Der A) m) : Ret (LV.Der A) (attemptM J m) := by
  intro h
  unfold attemptM
  refine Prg.All.bind (fun r hr => ?_) _ (hm h)
  cases r with
  | ok a h' => exact fun _ _ he => by cases he; exact hr a h' rfl
  | err e h' => exact fun _ _ he => by cases he; exact .js _

theorem ret_readB {o : Option (LV P)} (ho : ∀ v, o = some v → LV.Der A v) : Ret (LV.Der A) (readB o : M P (LV P)) := by
  unfold readB
  split
  · exact .bind' (fun _ => .pure (.js _))
  · exact .pure (ho _ rfl)
  · exact .throw _

theorem ret_writeB (o : Option (LV P)) (v : XJ P) : Ret (LV.Der A) (writeB E o v) := by
  unfold writeB
  split
  · exact .bind' (fun _ => .pure (.js _))
  · exact .throw _

theorem ret_addRcd {w v : LV P} (k : PKey) (hw : LV.Der A w) (hv : LV.Der A v) : Ret (LV.Der A) (addRcd w k v : M P (LV P)) := by
  unfold addRcd
  split
  · rename_i fs
    cases hw with | rcd _ h =>
    refine .pure (.rcd _ (fun p hp => ?_))
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hv
    · exact h p hp
  · exact .throw _

theorem ret_setP (w : LV P) (k : PKey) (v : XJ P) : Ret (LV.Der A) (setP E w k v) := by
  unfold setP
  split
  · exact .bind' (fun _ => .pure (.js _))
  · exact .bind' (fun _ => .pure (.js _))
  · exact .throw _

theorem ret_delP (w : LV P) (k : PKey) : Ret (LV.Der A) (delP E w k) := by
  unfold delP
  split
  · exact .bind' (fun _ => .pure (.js _))
  · exact .throw _

namespace Lg
variable (L : Lg E J loaded A Q)
include L

theorem bindT {α β : Type} {m : M P α} {f : α → M P β} (hm : Q m) (hf : ∀ a, Q (f a)) : Q (M.bind m f) :=
  L.bind (fun _ => True) hm (.any (fun _ => trivial) m) (fun a _ => hf a)

theorem toJs (v : LV P) : Q (toJs v : M P (XJ P)) := by
  unfold Pkg04State06.toJs; split
  · exact L.pure _
  · exact L.typeError

theorem readB (o : Option (LV P)) : Q (readB o : M P (LV P)) := by
  unfold Pkg04State06.readB
  split
  · exact L.bindT (L.getVar _) (fun _ => L.pure _)
  · exact L.pure _
  · exact L.typeError

theorem writeB (o : Option (LV P)) (v : XJ P) : Q (writeB E o v) := by
  unfold Pkg04State06.writeB
  split
  · exact L.bindT (L.setVarX _ _ _) (fun _ => L.pure _)
  · exact L.typeError

theorem addFld (w : LV P) (k : PKey) (v : XJ P) : Q (addFld E w k v) := by
  unfold Pkg04State06.addFld
  split
  · exact L.objSet _ _ _
  · exact L.pure _

theorem addRcd (w : LV P) (k : PKey) (v : LV P) : Q (addRcd w k v : M P (LV P)) := by
  unfold Pkg04State06.addRcd
  split
  · exact L.pure _
  · exact L.typeError

theorem getP {call : Tm P → Rho P → M P (LV P)} (hc : ∀ b ρ, b.Der A → RhoDer A ρ → Q (call b ρ)) {w : LV P}
    (hw : LV.Der A w) (k : PKey) : Q (getP E call w k) := by
  unfold Pkg04State06.getP
  split
  · exact L.bindT (L.vGet _ _) (fun _ => L.pure _)
  · rename_i fs
    cases hw with | rcd _ h =>
    split
    · rename_i b ρ hf
      cases find_der h hf with | acc _ _ h1 h2 => exact hc b ρ h1 h2
    · exact L.readB _
    · exact L.pure _
  · exact L.pure _

omit L in
theorem ret_getP {call : Tm P → Rho P → M P (LV P)} (hc : ∀ b ρ, b.Der A → RhoDer A ρ → Ret (LV.Der A) (call b ρ))
    {w : LV P} (hw : LV.Der A w) (k : PKey) : Ret (LV.Der A) (Pkg04State06.getP E call w k) := by
  unfold Pkg04State06.getP
  split
  · exact .bind' (fun _ => .pure (.js _))
  · rename_i fs
    cases hw with | rcd _ h =>
    split
    · rename_i b ρ hf
      cases find_der h hf with | acc _ _ h1 h2 => exact hc b ρ h1 h2
    · rename_i v _ hf
      exact ret_readB (fun w hw => by cases hw; exact find_der h hf)
    · exact .pure (.js _)
  · exact .pure (.js _)

theorem setP (w : LV P) (k : PKey) (v : XJ P) : Q (setP E w k v) := by
  unfold Pkg04State06.setP
  split
  · exact L.bindT (L.setVal _ _ _) (fun _ => L.pure _)
  · exact L.bindT (L.writeB _ _) (fun _ => L.pure _)
  · exact L.typeError

theorem delP (w : LV P) (k : PKey) : Q (delP E w k) := by
  unfold Pkg04State06.delP
  split
  · exact L.bindT (L.delVal _ _) (fun _ => L.pure _)
  · exact L.typeError

/-- **The property holds of the evaluation of every program** whose deriveds satisfy `A`, and the functions in its
  value satisfy the same condition. -/
theorem evalT : ∀ (n : Nat) (t : Tm P) (ρ : Rho P), t.Der A → RhoDer A ρ →
    Q (evalT E J loaded n t ρ) ∧ Ret (LV.Der A) (evalT E J loaded n t ρ)
  | 0, _, _, _, _ => ⟨L.rangeError, .throw _⟩
  | n + 1, t, ρ, ht, hρ => by
    have ih := fun t h => evalT n t ρ h hρ
    have ih' := evalT n
    cases t with
    | prim p => exact ⟨L.pure _, .pure (.js _)⟩
    | undef => exact ⟨L.pure _, .pure (.js _)⟩
    | obj arr => exact ⟨L.bindT (L.alloc _) (fun _ => L.pure _), .bind' (fun _ => .pure (.js _))⟩
    | fld o k e =>
      obtain ⟨a1, a2⟩ := ih o ht.1; obtain ⟨b1, b2⟩ := ih e ht.2
      exact ⟨L.bindT a1 (fun w => L.bindT b1 (fun v => L.bindT (L.toJs _) (fun x => L.bindT (L.addFld _ _ _) (fun _ => L.pure _)))),
        .bind a2 (fun w hw => .bind' (fun v => .bind' (fun x => .bind' (fun _ => .pure hw))))⟩
    | var x => exact ⟨L.readB _, ret_readB (fun v hv => find_der hρ hv)⟩
    | letv x e b =>
      obtain ⟨a1, a2⟩ := ih e ht.1
      exact ⟨L.bind _ a1 a2 (fun v hv => (ih' b _ ht.2 (hρ.cons hv)).1), .bind a2 (fun v hv => (ih' b _ ht.2 (hρ.cons hv)).2)⟩
    | state raw x e b =>
      obtain ⟨a1, a2⟩ := ih e ht.1
      exact ⟨L.bindT a1 (fun v => L.bindT (L.toJs _) (fun v => L.bindT (L.stateVar _ _) (fun s =>
          (ih' b _ ht.2 (hρ.cons (.ref _ _))).1))),
        .bind' (fun v => .bind' (fun v => .bind' (fun s => (ih' b _ ht.2 (hρ.cons (.ref _ _))).2)))⟩
    | asg x e =>
      obtain ⟨a1, a2⟩ := ih e ht
      exact ⟨L.bindT a1 (fun v => L.bindT (L.toJs _) (fun v => L.writeB _ _)), .bind' (fun v => .bind' (fun v => ret_writeB _ _))⟩
    | get o k =>
      obtain ⟨a1, a2⟩ := ih o ht
      exact ⟨L.bind _ a1 a2 (fun w hw => L.getP (fun b ρ' h1 h2 => (ih' b ρ' h1 h2).1) hw k),
        .bind a2 (fun w hw => ret_getP (fun b ρ' h1 h2 => (ih' b ρ' h1 h2).2) hw k)⟩
    | set o k e =>
      obtain ⟨a1, a2⟩ := ih o ht.1; obtain ⟨b1, b2⟩ := ih e ht.2
      exact ⟨L.bindT a1 (fun w => L.bindT b1 (fun v => L.bindT (L.toJs _) (fun x => L.setP _ _ _))),
        .bind' (fun w => .bind' (fun v => .bind' (fun x => ret_setP _ _ _)))⟩
    | del o k =>
      obtain ⟨a1, a2⟩ := ih o ht
      exact ⟨L.bindT a1 (fun w => L.delP _ _), .bind' (fun w => ret_delP _ _)⟩
    | push o e =>
      obtain ⟨a1, a2⟩ := ih o ht.1; obtain ⟨b1, b2⟩ := ih e ht.2
      exact ⟨L.bindT a1 (fun w => L.bindT b1 (fun v => L.bindT (L.toJs _) (fun w => L.bindT (L.toJs _) (fun v =>
          L.bindT (L.pushVal _ _) (fun _ => L.pure _))))),
        .bind' (fun w => .bind' (fun w => .bind' (fun v => .bind' (fun v => .bind' (fun _ => .pure (.js _))))))⟩
    | lam x b => exact ⟨L.pure _, .pure (.clo x b ρ ht hρ)⟩
    | app f a =>
      obtain ⟨a1, a2⟩ := ih f ht.1; obtain ⟨b1, b2⟩ := ih a ht.2
      refine ⟨L.bind _ a1 a2 (fun w hw => L.bind _ b1 b2 (fun v hv => ?_)), .bind a2 (fun w hw => .bind b2 (fun v hv => ?_))⟩
      · cases hw with
        | clo x b ρ' h1 h2 => exact (ih' b _ h1 (RhoDer.cons hv h2)).1
        | _ => exact L.typeError
      · cases hw with
        | clo x b ρ' h1 h2 => exact (ih' b _ h1 (RhoDer.cons hv h2)).2
        | _ => exact .throw _
    | rnil => exact ⟨L.pure _, .pure (.rcd _ (fun _ h => absurd h List.not_mem_nil))⟩
    | rcell r k x =>
      obtain ⟨a1, a2⟩ := ih r ht
      refine ⟨L.bindT a1 (fun w => ?_), .bind a2 (fun w hw => ?_)⟩
      · split
        · exact L.addRcd _ _ _
        · exact L.typeError
      · split
        · exact ret_addRcd _ hw (.ref _ _)
        · exact .throw _
    | rget r k b =>
      obtain ⟨a1, a2⟩ := ih r ht.1
      exact ⟨L.bindT a1 (fun w => L.addRcd _ _ _), .bind a2 (fun w hw => ret_addRcd _ hw (.acc b ρ ht.2 hρ))⟩
    | rval r k e =>
      obtain ⟨a1, a2⟩ := ih r ht.1; obtain ⟨b1, b2⟩ := ih e ht.2
      exact ⟨L.bindT a1 (fun w => L.bindT b1 (fun v => L.addRcd _ _ _)), .bind a2 (fun w hw => .bind b2 (fun v hv => ret_addRcd _ hw hv))⟩
    | seq a b =>
      obtain ⟨a1, a2⟩ := ih a ht.1; obtain ⟨b1, b2⟩ := ih b ht.2
      exact ⟨L.bindT a1 (fun _ => b1), .bind' (fun _ => b2)⟩
    | ite c a b =>
      obtain ⟨a1, a2⟩ := ih c ht.1; obtain ⟨b1, b2⟩ := ih a ht.2.1; obtain ⟨c1, c2⟩ := ih b ht.2.2
      refine ⟨L.bindT a1 (fun v => ?_), .bind' (fun v => ?_)⟩
      · split
        · exact b1
        · exact c1
      · split
        · exact b2
        · exact c2
    | bin op a b =>
      obtain ⟨a1, a2⟩ := ih a ht.1; obtain ⟨b1, b2⟩ := ih b ht.2
      exact ⟨L.bindT a1 (fun v => L.bindT b1 (fun w => L.bindT (L.toJs _) (fun v => L.bindT (L.toJs _) (fun w => L.pure _)))),
        .bind' (fun v => .bind' (fun w => .bind' (fun v => .bind' (fun w => .pure (.js _)))))⟩
    | untrack e =>
      obtain ⟨a1, a2⟩ := ih e ht
      exact ⟨L.untrack a1, ret_untrack a2⟩
    | derived c e =>
      obtain ⟨a1, a2⟩ := ih e ht.2
      exact ⟨L.inRun c ht.1 a1, ret_inRun _ a2⟩
    | attempt e =>
      obtain ⟨a1, a2⟩ := ih e ht
      exact ⟨L.attempt a1, ret_attempt a2⟩
    | print e =>
      obtain ⟨a1, a2⟩ := ih e ht
      exact ⟨L.bindT a1 (fun v => L.bindT (L.print _) (fun _ => L.pure _)), .bind' (fun v => .bind' (fun _ => .pure (.js _)))⟩

/-- The same for the statements of a module or of an instance script. -/
theorem evalDs (n : Nat) : ∀ (ds : List (Dl P)) (ρ : Rho P), (∀ d ∈ ds, d.Der A) → RhoDer A ρ →
    Q (evalDs E J loaded n ds ρ) ∧ Ret (RhoDer A) (evalDs E J loaded n ds ρ)
  | [], ρ, _, hρ => ⟨L.pure _, .pure hρ⟩
  | d :: ds, ρ, hd, hρ => by
    have ih := fun ρ h => evalDs n ds ρ (fun d h => hd d (List.mem_cons_of_mem _ h)) h
    have h1 := hd d List.mem_cons_self
    cases d with
    | state raw x e =>
      obtain ⟨a1, a2⟩ := L.evalT n e ρ h1 hρ
      exact ⟨L.bindT a1 (fun v => L.bindT (L.toJs _) (fun v => L.bindT (L.stateVar _ _) (fun s => (ih _ (hρ.cons (.ref _ _))).1))),
        .bind' (fun v => .bind' (fun v => .bind' (fun s => (ih _ (hρ.cons (.ref _ _))).2)))⟩
    | const x e =>
      obtain ⟨a1, a2⟩ := L.evalT n e ρ h1 hρ
      exact ⟨L.bind _ a1 a2 (fun v hv => (ih _ (hρ.cons hv)).1), .bind a2 (fun v hv => (ih _ (hρ.cons hv)).2)⟩
    | run e =>
      obtain ⟨a1, a2⟩ := L.evalT n e ρ h1 hρ
      exact ⟨L.bindT a1 (fun _ => (ih _ hρ).1), .bind' (fun _ => (ih _ hρ).2)⟩

end Lg

end SvelteReactivity.Pkg04State06
