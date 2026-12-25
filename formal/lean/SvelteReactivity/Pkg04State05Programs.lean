/-
  Annex D.1, package 04-state-05: the hypotheses of the theorems of `Pkg04State05Vars.lean` along the run of a
  program, and destructuring patterns whose reads are not pure.

  * `Sound sl h σ`: every variable that has a source has one that exists, and the memory is fresh.
    `eval_safe`: the evaluation of any expression whose operations on ECMAScript values are operations of
    the runtime (`Ex.Tame`) keeps this, and keeps ActiveReaction; so `decl_value_tame`, `raw_decl_tame` and
    `assign_tame` have no hypothesis on the state between the evaluation of the right operand and the
    store (state.decl.initial-value, state.decl.write).
  * `QuietOp`: an operation that performs no Set and does not modify an existing object. `quiet_vGet`: the
    read of a property of any value is one, when the getters of the program are, also from a state
    proxy, which creates sources and proxies. `destructuring_assignment_run` and
    `destructuring_declaration_run` are the theorems on patterns with such reads (state.decl.destructuring,
    state.decl.destructuring-assignment).

  Clause references: sec-initializestatedeclarator, sec-initializestatevariable, sec-state-runtime-client,
  sec-stateproxyget, sec-createsource, sec-createpropertysource.
-/
import SvelteReactivity.Pkg04State05Machine
import SvelteReactivity.StateIntReach

namespace SvelteReactivity.Pkg04State05

open SvelteReactivity SvelteReactivity.StateExt

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P]

/-! ### Operations -/

/-- An operation of the runtime or of ECMAScript that a program may contain: it returns to the reaction
  that runs it, and it numbers its sources after those that exist (sec-updatereaction, sec-createsource). -/
structure Op {α : Type} (m : M P α) : Prop where
  keeps : Keeps m
  fresh : FreshOp m

/-- The functions of the program that the internal methods call (getters, setters) are such operations. -/
structure EnvOp (E : Env P) : Prop where
  keeps : EnvKeeps E
  fresh : EnvFresh E

namespace Op
variable {α β : Type} {E : Env P}

theorem pure (a : α) : Op (M.pure a : M P α) := ⟨.pure a, .pure a⟩
theorem throw (e : Err) : Op (M.throw e : M P α) := ⟨.throw e, .throw e⟩
theorem getH : Op (M.getH : M P (H P)) := ⟨.getH, .getH⟩
theorem getS (s : Nat) : Op (M.getS s : M P (SV P)) := ⟨.getS s, .getS s⟩
theorem peekS (s : Nat) : Op (M.peekS s : M P (SV P)) := ⟨.peekS s, .peekS s⟩
theorem bind {m : M P α} {f : α → M P β} (hm : Op m) (hf : ∀ a, Op (f a)) : Op (M.bind m f) :=
  ⟨.bind hm.keeps (fun a => (hf a).keeps), .bind hm.fresh (fun a => (hf a).fresh)⟩

/-- An operation that depends on the memory it starts from. -/
theorem of_mem {F : H P → M P α} (hF : ∀ h, Op (F h)) : Op (fun h => F h h) :=
  ⟨fun h => (hF h).keeps h, fun eq σ h hf => (hF h).fresh eq σ h hf⟩

theorem checkMutation (s : Nat) : Op (checkMutation s : M P Unit) := ⟨keeps_checkMutation s, fresh_checkMutation s⟩
theorem proxify (E : Env P) (v : XJ P) : Op (proxify E v) := ⟨keeps_proxify E v, fresh_proxify E v⟩
theorem vGet (hE : EnvOp E) (v : XJ P) (k : PKey) : Op (vGet E v k) := ⟨keeps_vGet hE.keeps v k, fresh_vGet hE.fresh v k⟩

theorem getVar (s : Nat) : Op (getVar s : M P (XJ P)) := bind (getS s) (fun _ => pure _)

/-- `setSrc` writes only a source that exists. -/
theorem setSrc (O : POracle P) (s : Nat) (v : SV P) : Op (setSrc O s v) := by
  refine ⟨fun h cur => ?_, fun eq σ h hf => ?_⟩
  · dsimp only; split <;> exact SameRun.refl h
  · simp only [Pkg04State05.setSrc, Prg.exec]
    split
    · rename_i hc
      simp only [Prg.exec, Res.mem]
      refine ⟨fun t ht => ?_, hf.inits, hf.owned, hf.pos⟩
      have hts : t ≠ s := by have := hc.1; omega
      split
      · exact hf.unset t ht
      · rw [fset_ne _ _ hts]; exact hf.unset t ht
    · exact hf

theorem conv (E : Env P) (raw : Bool) (v : XJ P) : Op (conv E raw v) := by
  unfold Pkg04State05.conv; split
  · exact pure v
  · exact proxify E v

theorem setVarX (E : Env P) (s : Nat) (raw : Bool) (v : XJ P) : Op (setVarX E s raw v) :=
  bind (checkMutation s) (fun _ => bind (conv E raw v) (fun pv => bind (setSrc E.O s (.js pv)) (fun _ => pure pv)))

/-- An operation that changes only the objects of the program. -/
theorem objs {m : M P Unit} (hm : ∀ h, ∃ os, m h = .ret (.ok () { h with objs := os })) : Op m := by
  refine ⟨fun h => ?_, fun eq σ h hf => ?_⟩
  · obtain ⟨os, h1⟩ := hm h; rw [h1]
    exact ⟨rfl, rfl, rfl, fun _ hs => hs, fun j r hr => ⟨r, hr, rfl⟩, Nat.le_refl _, fun _ hs => .inl hs⟩
  · obtain ⟨os, h1⟩ := hm h; rw [h1]
    exact ⟨hf.unset, hf.inits, hf.owned, hf.pos⟩

theorem objSet (E : Env P) (i : Nat) (k : PKey) (v : XJ P) : Op (objSet E i k v) := objs (fun h => by
  unfold Pkg04State05.objSet; split
  · exact ⟨_, rfl⟩
  · exact ⟨h.objs, by cases h; rfl⟩)

theorem objDel (i : Nat) (k : PKey) : Op (objDel i k : M P Unit) := objs (fun h => by
  unfold Pkg04State05.objDel; split
  · exact ⟨_, rfl⟩
  · exact ⟨h.objs, by cases h; rfl⟩)

theorem callSetter (hE : EnvOp E) (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (os : List (HObj P)) :
    Op (callSetter E i r k v os) := by
  unfold Pkg04State05.callSetter; split
  · exact bind ⟨hE.keeps.fns _ _ _, hE.fresh.fns _ _ _⟩ (fun _ => pure _)
  · exact pure _

theorem psetX (hE : EnvOp E) (i : Nat) (k : PKey) (v : XJ P) : Op (psetX E i k v) := by
  have hrest : ∀ h : H P, Op (match prxAt h i with
      | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
      | none => M.pure ()) := fun h => by
    cases prxAt h i with
    | none => exact pure _
    | some r' => exact bind ⟨keeps_extendLen E r' k, fresh_extendLen E r' k⟩ (fun _ => ⟨keeps_bumpVersion r', fresh_bumpVersion r'⟩)
  have hset : Op (pset E i k v) := ⟨keeps_pset hE.keeps i k v, fresh_pset hE.fresh i k v⟩
  let F : H P → M P Unit := fun h => match prxAt h i with
    | none => M.pure ()
    | some r => match srcOf r.sources k with
      | none => pset E i k v
      | some s => if r.isArray = true ∧ k = PKey.length then pset E i k v
        else M.bind (StateExt.checkMutation r.version) (fun _ => psetHit E i r k s v)
  have hF : Pkg04State05.psetX E i k v = fun h => F h h := by
    funext h
    simp only [Pkg04State05.psetX, F]
    cases prxAt h i with
    | none => rfl
    | some r =>
      cases h2 : srcOf r.sources k with
      | none => simp only [h2]
      | some s =>
        simp only [h2]
        by_cases hk : r.isArray = true ∧ k = PKey.length
        · simp only [hk, and_self, ite_true]
        · simp only [hk, ite_false]
  rw [hF]
  refine of_mem (fun h => ?_)
  simp only [F]
  split
  · exact pure _
  · split
    · exact hset
    · split
      · exact hset
      · refine bind (checkMutation _) (fun _ => ?_)
        unfold psetHit
        refine bind (peekS _) (fun old => bind (proxify E v) (fun pv => bind (setSrc _ _ _) (fun _ => bind getH (fun h =>
          bind (callSetter hE _ _ _ _ _) (fun _ => ?_)))))
        split
        · exact bind getH hrest
        · exact pure _

theorem setVal (hE : EnvOp E) (o : XJ P) (k : PKey) (v : XJ P) : Op (setVal E o k v) := by
  unfold Pkg04State05.setVal
  split
  · unfold proxySetX
    refine bind (psetX hE _ _ _) (fun _ => bind getH (fun h => ?_))
    split
    · split
      · exact pure _
      · exact throw _
    · exact pure _
  · split
    · exact objSet _ _ _ _
    · exact pure _

theorem delVal (hE : EnvOp E) (o : XJ P) (k : PKey) : Op (delVal E o k) := by
  unfold Pkg04State05.delVal
  split
  · exact ⟨keeps_pdelete hE.keeps _ _, fresh_pdelete hE.fresh _ _⟩
  · split
    · exact objDel _ _
    · exact pure _

theorem pushVal (hE : EnvOp E) (o v : XJ P) : Op (pushVal E o v) := by
  unfold Pkg04State05.pushVal
  exact bind (vGet hE _ _) (fun l => bind (setVal hE _ _ _) (fun _ => bind (setVal hE _ _ _) (fun _ => pure _)))

end Op

/-! ### The state while a program runs -/

/-- The bindings and the memory of a running program: every variable that has a source has one that exists
  (sec-initializestatevariable), and the memory is fresh (sec-createsource). -/
structure Sound (sl : Slots) (h : H P) (σ : Nat → SV P) : Prop where
  fresh : Fresh h σ
  slots : ∀ x s, sl.at x = some s → s < h.nsrc

/-- What an evaluation keeps: ActiveReaction and Untracking, and sources are only added. -/
structure After (h h' : H P) : Prop where
  rx : h'.rx = h.rx
  untrack : h'.untrack = h.untrack
  nsrc : h.nsrc ≤ h'.nsrc

theorem After.refl (h : H P) : After h h := ⟨rfl, rfl, Nat.le_refl _⟩
theorem After.trans {h1 h2 h3 : H P} (a : After h1 h2) (b : After h2 h3) : After h1 h3 :=
  ⟨b.rx.trans a.rx, b.untrack.trans a.untrack, Nat.le_trans a.nsrc b.nsrc⟩

/-- Before a program runs, no variable has a source. -/
theorem sound_none {h : H P} {σ : Nat → SV P} (hf : Fresh h σ) : Sound Slots.none h σ :=
  ⟨hf, fun x s hx => by cases x <;> cases hx⟩

/-- Every run of the operation from a sound state ends in a sound state, whether it completes or throws. -/
def Safe {α : Type} (m : X P α) : Prop := ∀ (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (sl : Slots) (h : H P),
  Sound sl h σ → Sound ((m sl h).exec eq σ).1.2 ((m sl h).exec eq σ).1.1.mem ((m sl h).exec eq σ).2.2 ∧
    After h ((m sl h).exec eq σ).1.1.mem

namespace Safe
variable {α β : Type} {E : Env P} {C : Prog P}

theorem pure (a : α) : Safe (X.pure a : X P α) := fun _ _ _ h hs => ⟨hs, .refl h⟩
theorem throw (e : Err) : Safe (X.throw e : X P α) := fun _ _ _ h hs => ⟨hs, .refl h⟩

theorem lift {m : M P α} (hm : Op m) : Safe (X.lift m) := fun eq σ sl h hs => by
  rw [X.lift_exec]
  have h1 := Prg.All.exec eq σ _ (hm.keeps h)
  exact ⟨⟨hm.fresh eq σ h hs.fresh, fun x s hx => Nat.lt_of_lt_of_le (hs.slots x s hx) h1.nsrc⟩, h1.rx, h1.untrack, h1.nsrc⟩

theorem bind {m : X P α} {f : α → X P β} (hm : Safe m) (hf : ∀ a, Safe (f a)) : Safe (X.bind m f) := fun eq σ sl h hs => by
  have h1 := hm eq σ sl h hs
  unfold X.bind
  rw [Prg.exec_bind]
  revert h1
  generalize (m sl h).exec eq σ = q
  obtain ⟨⟨r, sl1⟩, A, σ1⟩ := q
  intro ⟨h1, h2⟩
  cases r with
  | err e h' => exact ⟨h1, h2⟩
  | ok a h' =>
    obtain ⟨h3, h4⟩ := hf a eq σ1 sl1 h' h1
    exact ⟨h3, h2.trans h4⟩

/-- Sequencing after an operation whose results satisfy `Q`. -/
theorem bind_lift {m : M P α} {f : α → X P β} {Q : α → Prop} (hm : Op m)
    (hq : ∀ h, (m h).All (fun r => ∀ a h', r = .ok a h' → Q a)) (hf : ∀ a, Q a → Safe (f a)) :
    Safe (X.bind (X.lift m) f) := fun eq σ sl h hs => by
  have h1 := lift hm eq σ sl h hs
  have h2 := Prg.All.exec eq σ _ (hq h)
  unfold X.bind
  rw [Prg.exec_bind]
  rw [X.lift_exec] at h1 ⊢
  revert h1 h2
  generalize (m h).exec eq σ = q
  obtain ⟨r, A, σ1⟩ := q
  intro ⟨h1, h2⟩ h3
  cases r with
  | err e h' => exact ⟨h1, h2⟩
  | ok a h' =>
    obtain ⟨h4, h5⟩ := hf a (h3 a h' rfl) eq σ1 sl h' h1
    exact ⟨h4, h2.trans h5⟩

theorem readVar (x : Nm) : Safe (readVar x : X P (XJ P)) := fun eq σ sl h hs => by
  unfold Pkg04State05.readVar
  generalize sl.at x = o
  cases o with
  | some s => exact lift (.getVar _) eq σ sl h hs
  | none => exact pure _ eq σ sl h hs

theorem putVar (raw : Nm → Bool) (x : Nm) (v : XJ P) : Safe (putVar E raw x v) := fun eq σ sl h hs => by
  unfold Pkg04State05.putVar
  generalize sl.at x = o
  cases o with
  | some s => exact lift (.setVarX E _ _ _) eq σ sl h hs
  | none => exact throw _ eq σ sl h hs

theorem at_put_self (e : Slots) (x : Nm) (s : Nat) : (e.put x s).at x = some s := by
  cases x <;> simp [Slots.put, Slots.at]

theorem initVar (x : Nm) (v : XJ P) : Safe (initVar E C.raw x v) := fun eq σ sl h hs => by
  obtain ⟨pv, h1, h', _, hc, hi, hh, _, hf⟩ := initVar_exec (C := C) (E := E) (x := x) sl hs.fresh v
  rw [hi]
  have hn : h'.nsrc = h1.nsrc + 1 := by rw [hh]
  have hn1 := hc.nsrc
  refine ⟨⟨hf, fun y s hy => ?_⟩, by rw [hh]; exact hc.rx, by rw [hh]; exact hc.untrack, ?_⟩
  · show s < h'.nsrc
    by_cases hxy : x = y
    · subst hxy
      have hy : (sl.put x h1.nsrc).at x = some s := hy
      rw [at_put_self] at hy; cases hy; omega
    · have hy : (sl.put x h1.nsrc).at y = some s := hy
      rw [SlotKept.at_put hxy] at hy
      have := hs.slots y s hy; omega
  · show h.nsrc ≤ h'.nsrc
    omega

/-- The reads of a pattern are operations of the runtime or of ECMAScript. -/
def _root_.SvelteReactivity.Pkg04State05.Pat.Reads (Q : M P (XJ P) → Prop) : Pat P → Prop
  | .var _ => True
  | .take f p q => (∀ v, Q (f v)) ∧ p.Reads Q ∧ q.Reads Q
  | .done => True

theorem destr {put : Nm → XJ P → X P Unit} (hp : ∀ x w, Safe (put x w)) : ∀ (p : Pat P) (v : XJ P), p.Reads Op →
    Safe (destr put p v)
  | .var x, v, _ => hp x v
  | .take _ p q, v, h => bind (lift (h.1 v)) (fun w => bind (destr hp p w h.2.1) (fun _ => destr hp q v h.2.2))
  | .done, _, _ => pure _

theorem loop {step : XJ P → X P Unit} (hs : ∀ w, Safe (step w)) {nx : Nat → M P (Option (XJ P))} (hn : ∀ i, Op (nx i)) :
    ∀ n i, Safe (loop step nx n i)
  | 0, _ => throw _
  | n + 1, i => bind (lift (hn i)) (fun o => by
      cases o with
      | none => exact pure _
      | some w => exact bind (hs w) (fun _ => loop hs hn n (i + 1)))

end Safe

/-- The iteration of a `for` statement, and each of its steps, are operations of ECMAScript. -/
def Iter.Tame (it : Iter P) : Prop :=
  ∀ o, Op (it o) ∧ ∀ h, (it o h).All (fun r => ∀ nx h', r = .ok nx h' → ∀ i, Op (nx i))

/-- The operations that the expression takes from ECMAScript (literals, the reads of patterns, iterations)
  are operations in the sense of `Op`. -/
def Ex.Tame : Ex P → Prop
  | .host m => Op m
  | .prop e _ | .delProp e _ | .asg _ e | .comp _ _ e | .logic _ _ e | .decl _ e | .print e | .derived e | .untrack e
  | .attempt e => e.Tame
  | .setProp a _ b | .push a b | .seq a b | .bin _ a b => a.Tame ∧ b.Tame
  | .asgPat p e | .declPat p e => p.Reads Op ∧ e.Tame
  | .forHead p it a b => p.Reads Op ∧ it.Tame ∧ a.Tame ∧ b.Tame
  | .ite c a b => c.Tame ∧ a.Tame ∧ b.Tame
  | .read _ | .upd .. | .decl0 _ | .call _ => True

/-- The same for the operators and the functions of a program. -/
structure Prog.Tame (C : Prog P) : Prop where
  bin : ∀ op a b, Op (C.js.bin op a b)
  numeric : ∀ v, Op (C.js.numeric v)
  print : ∀ v, Op (C.js.print v)
  fns : ∀ f, (C.fns f).Tame

section eval
variable {E : Env P} {C : Prog P}

theorem evalF_safe (hE : EnvOp E) (hC : C.Tame) {callF : Nat → X P (XJ P)} (hc : ∀ f, Safe (callF f)) :
    ∀ e : Ex P, e.Tame → Safe (evalF E C callF e)
  | .host _, h => .lift h
  | .read x, _ => .readVar x
  | .prop e _, h => .bind (evalF_safe hE hC hc e h) (fun _ => .lift (.vGet hE _ _))
  | .setProp e _ r, h => .bind (evalF_safe hE hC hc e h.1) (fun _ => .bind (evalF_safe hE hC hc r h.2)
      (fun _ => .bind (.lift (.setVal hE _ _ _)) (fun _ => .pure _)))
  | .delProp e _, h => .bind (evalF_safe hE hC hc e h) (fun _ => .bind (.lift (.delVal hE _ _)) (fun _ => .pure _))
  | .push e r, h => .bind (evalF_safe hE hC hc e h.1) (fun _ => .bind (evalF_safe hE hC hc r h.2)
      (fun _ => .lift (.pushVal hE _ _)))
  | .asg _ r, h => .bind (evalF_safe hE hC hc r h) (fun _ => .putVar _ _ _)
  | .comp x op r, h => .bind (.readVar x) (fun _ => .bind (evalF_safe hE hC hc r h) (fun _ =>
      .bind (.lift (hC.bin _ _ _)) (fun _ => .putVar _ _ _)))
  | .logic x op r, h => .bind (.readVar x) (fun a => by
      split
      · exact .bind (evalF_safe hE hC hc r h) (fun _ => .putVar _ _ _)
      · exact .putVar _ _ _)
  | .upd x _ _, _ => .bind (.readVar x) (fun _ => .bind (.lift (hC.numeric _)) (fun _ =>
      .bind (.putVar _ _ _) (fun _ => .pure _)))
  | .asgPat p r, h => .bind (evalF_safe hE hC hc r h.2) (fun v => .bind
      (.destr (fun _ _ => .bind (.putVar _ _ _) (fun _ => .pure _)) p v h.1) (fun _ => .pure _))
  | .decl x r, h => .bind (evalF_safe hE hC hc r h) (fun _ => .bind (.initVar _ _) (fun _ => .pure _))
  | .decl0 x, _ => .bind (.initVar _ _) (fun _ => .pure _)
  | .declPat p r, h => .bind (evalF_safe hE hC hc r h.2) (fun v => .bind
      (.destr (fun _ _ => .initVar _ _) p v h.1) (fun _ => .pure _))
  | .forHead p it r b, h => .bind (evalF_safe hE hC hc r h.2.2.1) (fun o =>
      .bind_lift (h.2.1 o).1 (h.2.1 o).2 (fun nx hn => .bind (.loop (fun w => .bind
        (.destr (fun _ _ => .bind (.putVar _ _ _) (fun _ => .pure _)) p w h.1) (fun _ =>
          .bind (evalF_safe hE hC hc b h.2.2.2) (fun _ => .pure _))) hn _ _) (fun _ => .pure _)))
  | .seq a b, h => .bind (evalF_safe hE hC hc a h.1) (fun _ => evalF_safe hE hC hc b h.2)
  | .ite c a b, h => .bind (evalF_safe hE hC hc c h.1) (fun v => by
      split
      · exact evalF_safe hE hC hc a h.2.1
      · exact evalF_safe hE hC hc b h.2.2)
  | .bin op a b, h => .bind (evalF_safe hE hC hc a h.1) (fun _ => .bind (evalF_safe hE hC hc b h.2) (fun _ => .lift (hC.bin _ _ _)))
  | .call f, _ => hc f
  | .print e, h => .bind (evalF_safe hE hC hc e h) (fun _ => .bind (.lift (hC.print _)) (fun _ => .pure _))
  | .derived e, h => fun eq σ sl m hs => by
      have hf := hs.fresh
      have h1 := evalF_safe hE hC hc e h eq σ sl (startRun .derived m)
        ⟨⟨hf.unset, hf.inits, by simp [startRun], hf.pos⟩, hs.slots⟩
      simp only [evalF, Prg.exec_bind]
      revert h1
      generalize (evalF E C callF e sl (startRun .derived m)).exec eq σ = q
      obtain ⟨⟨r, sl1⟩, A, σ1⟩ := q
      intro ⟨h1, h2⟩
      have hn : m.nsrc ≤ r.mem.nsrc := h2.nsrc
      cases r <;> exact ⟨⟨⟨h1.fresh.unset, h1.fresh.inits, fun s hs' => Nat.lt_of_lt_of_le (hf.owned s hs') hn, h1.fresh.pos⟩,
        h1.slots⟩, rfl, rfl, hn⟩
  | .untrack e, h => fun eq σ sl m hs => by
      have hf := hs.fresh
      have h1 := evalF_safe hE hC hc e h eq σ sl { m with untrack := true } ⟨⟨hf.unset, hf.inits, hf.owned, hf.pos⟩, hs.slots⟩
      simp only [evalF, Prg.exec_bind]
      revert h1
      generalize (evalF E C callF e sl { m with untrack := true }).exec eq σ = q
      obtain ⟨⟨r, sl1⟩, A, σ1⟩ := q
      intro ⟨h1, h2⟩
      cases r <;> exact ⟨⟨⟨h1.fresh.unset, h1.fresh.inits, h1.fresh.owned, h1.fresh.pos⟩, h1.slots⟩, h2.rx, rfl, h2.nsrc⟩
  | .attempt e, h => fun eq σ sl m hs => by
      have h1 := evalF_safe hE hC hc e h eq σ sl m hs
      simp only [evalF, Prg.exec_bind]
      revert h1
      generalize (evalF E C callF e sl m).exec eq σ = q
      obtain ⟨⟨r, sl1⟩, A, σ1⟩ := q
      intro h1
      cases r <;> exact h1

theorem callN_safe (hE : EnvOp E) (hC : C.Tame) : ∀ n f, Safe (callN E C n f)
  | 0, _ => .throw _
  | n + 1, f => fun eq σ sl m hs => by
    have hen : ∀ x s, (C.enter f sl).at x = some s → sl.at x = some s := fun x s hx => by
      unfold Prog.enter at hx
      split at hx
      · exact hx
      · cases x with
        | g k => exact hx
        | l k => cases hx
    have h1 := evalF_safe hE hC (callN_safe hE hC n) (C.fns f) (hC.fns f) eq σ (C.enter f sl) m
      ⟨hs.fresh, fun x s hx => hs.slots x s (hen x s hx)⟩
    simp only [callN, Prg.exec_bind]
    revert h1
    generalize (evalF E C (callN E C n) (C.fns f) (C.enter f sl) m).exec eq σ = q
    obtain ⟨⟨r, sl1⟩, A, σ1⟩ := q
    intro ⟨h1, h2⟩
    refine ⟨⟨h1.fresh, fun x s hx => ?_⟩, h2⟩
    have hx : (C.leave f sl sl1).at x = some s := hx
    unfold Prog.leave at hx
    split at hx
    · exact h1.slots x s hx
    · cases x with
      | g k => exact h1.slots (.g k) s hx
      | l k => exact Nat.lt_of_lt_of_le (hs.slots (.l k) s hx) h2.nsrc

/-- **Every evaluation keeps the state sound.** -/
theorem eval_safe (hE : EnvOp E) (hC : C.Tame) (n : Nat) (e : Ex P) (h : e.Tame) : Safe (eval E C n e) :=
  evalF_safe hE hC (callN_safe hE hC n) e h

variable {n : Nat} {eq : Nat → SV P → SV P → Bool}

theorem Evals.sound (hE : EnvOp E) (hC : C.Tame) {ex : Ex P} (ht : ex.Tame) {sl sl1 : Slots} {h h1 : H P}
    {σ σ1 : Nat → SV P} (hs : Sound sl h σ) {v : XJ P} {A : List (Prg.Act (SV P))}
    (hr : Evals E C n eq ex sl h σ v sl1 h1 A σ1) : Sound sl1 h1 σ1 ∧ After h h1 := by
  have := eval_safe hE hC n ex ht eq σ sl h hs
  rw [show (eval E C n ex sl h).exec eq σ = _ from hr] at this
  exact this

/-- **The value of a state variable, in any program** (req state.decl.initial-value): `decl_value` with its
  hypothesis on the memory only before the declaration, for every initial argument of the program. -/
theorem decl_value_tame (hE : EnvOp E) (hC : C.Tame) {x : Nm} {r : Ex P} (ht : r.Tame) {sl sl1 : Slots} {h h1 : H P}
    {σ σ1 : Nat → SV P} (hs : Sound sl h σ) {w : XJ P} {A : List (Prg.Act (SV P))}
    (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1) :
    ∃ pv s h' A', Evals E C n eq (.seq (.decl x r) (.read x)) sl h σ pv (sl1.put x s) h' A' σ1 ∧
      h1.nsrc ≤ s ∧ s < h'.nsrc ∧ (sl1.put x s).at x = some s ∧
      ((C.raw x = true ∨ isStateProxy E w = true ∨
        (kindOf E h1.objs w ≠ some .plain ∧ kindOf E h1.objs w ≠ some .array)) → pv = w) ∧
      (C.raw x = false → isStateProxy E w = false →
        (kindOf E h1.objs w = some .plain ∨ kindOf E h1.objs w = some .array) →
        ∃ i q, pv = .prx i ∧ prxAt h' i = some q ∧ q.target = w) :=
  decl_value hr (hr.sound hE hC ht hs).1.fresh

/-- **The declaration of a raw state variable, in any program** (req state.raw.no-proxy). -/
theorem raw_decl_tame (hE : EnvOp E) (hC : C.Tame) {x : Nm} (hraw : C.raw x = true) {r : Ex P} (ht : r.Tame)
    {sl sl1 : Slots} {h h1 : H P} {σ σ1 : Nat → SV P} (hs : Sound sl h σ) {w : XJ P} {A : List (Prg.Act (SV P))}
    (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1) :
    ∃ s h' A', Evals E C n eq (.seq (.decl x r) (.read x)) sl h σ w (sl1.put x s) h' A' σ1 ∧
      h'.prx = h1.prx ∧ h'.objs = h1.objs :=
  raw_decl hraw hr (hr.sound hE hC ht hs).1.fresh

/-- **An assignment with `=`, in any program** (req state.decl.write). Outside reactions and in an effect, a
  variable that has a source `s` before the statement `x = right`, and that `right` does not declare,
  is assigned: `assign_exec` without hypotheses on the state after the right operand. -/
theorem assign_tame (hEq : Strict E eq) (hE : EnvOp E) (hC : C.Tame) {x : Nm} (hu : C.Undeclared x) {r : Ex P}
    (ht : r.Tame) (hd : ¬ r.Declares x) {sl sl1 : Slots} {h h1 : H P} {σ σ1 : Nat → SV P} (hs : Sound sl h σ)
    (hrx : h.rx = none ∨ h.rx = some .effect) {s : Nat} (hx : sl.at x = some s) {w : XJ P} {A : List (Prg.Act (SV P))}
    (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1) :
    ∃ pv h' σ', Evals E C n eq (.asg x r) sl h σ pv sl1 h' (A ++ setActs E s pv h1 σ1) σ' ∧
      Stores E (C.raw x) s w h1 σ1 pv h' σ' := by
  obtain ⟨h2, h3⟩ := hr.sound hE hC ht hs
  have hx1 : sl1.at x = some s := by
    have := (keeps_slot (E := E) (n := n) hu r hd).exec sl h eq σ
    rw [hr] at this
    exact this.trans hx
  exact assign_exec hEq hr hx1 (h2.slots x s hx1) (mayWrite_of _ _ (by rw [h3.rx]; exact hrx))

end eval

/-! ### Reads that write no source -/

/-- The memory after reads: the objects that existed are not modified, the state proxies that existed have
  the same targets, and the sources that existed have the same values. -/
structure Ext (h h' : H P) : Prop where
  objs : ∃ l, h'.objs = h.objs ++ l
  prx : ∀ i r, prxAt h i = some r → ∃ r', prxAt h' i = some r' ∧ r'.target = r.target
  rx : h'.rx = h.rx
  nsrc : h.nsrc ≤ h'.nsrc
  inits : ∃ l, h'.inits = h.inits ++ l ∧ ∀ q ∈ l, h.nsrc ≤ q.1

theorem Ext.refl (h : H P) : Ext h h := ⟨⟨[], by simp⟩, fun _ r hr => ⟨r, hr, rfl⟩, rfl, Nat.le_refl _, ⟨[], by simp, by simp⟩⟩

theorem Ext.trans {h1 h2 h3 : H P} (a : Ext h1 h2) (b : Ext h2 h3) : Ext h1 h3 := by
  obtain ⟨l, h4⟩ := a.objs; obtain ⟨l', h5⟩ := b.objs
  obtain ⟨m, h6, h7⟩ := a.inits; obtain ⟨m', h8, h9⟩ := b.inits
  refine ⟨⟨l ++ l', by rw [h5, h4]; simp⟩, fun i r hr => ?_, b.rx.trans a.rx, Nat.le_trans a.nsrc b.nsrc,
    ⟨m ++ m', by rw [h8, h6]; simp, fun q hq => ?_⟩⟩
  · obtain ⟨r2, h10, h11⟩ := a.prx i r hr
    obtain ⟨r3, h12, h13⟩ := b.prx i r2 h10
    exact ⟨r3, h12, h13.trans h11⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact h7 q hq
    · exact Nat.le_trans a.nsrc (h9 q hq)

theorem Ext.cur {h h' : H P} (a : Ext h h') (σ : Nat → SV P) {s : Nat} (hs : s < h.nsrc) :
    Pkg04State05.cur h' σ s = Pkg04State05.cur h σ s := by
  obtain ⟨l, h1, h2⟩ := a.inits
  unfold Pkg04State05.cur M.resolve
  cases σ s <;> simp only
  rw [h1]
  exact initOf_append s h.nsrc hs _ _ h2

/-- An operation that performs no Set and modifies no existing object, as the reads of a pattern: it may
  perform Get, and create sources, state proxies and objects. -/
structure QuietOp {α : Type} (m : M P α) : Prop where
  quiet : ∀ eq σ h, ((m h).exec eq σ).2.2 = σ ∧ setsOf ((m h).exec eq σ).2.1 = [] ∧ Ext h ((m h).exec eq σ).1.mem
  fresh : FreshOp m

namespace QuietOp
variable {α β : Type}

theorem pure (a : α) : QuietOp (M.pure a : M P α) := ⟨fun _ _ h => ⟨rfl, rfl, .refl h⟩, .pure a⟩
theorem throw (e : Err) : QuietOp (M.throw e : M P α) := ⟨fun _ _ h => ⟨rfl, rfl, .refl h⟩, .throw e⟩

theorem getS (s : Nat) : QuietOp (M.getS s : M P (SV P)) := ⟨fun _ _ h => by
  unfold M.getS; split <;> exact ⟨rfl, rfl, .refl h⟩, .getS s⟩

theorem bind {m : M P α} {f : α → M P β} (hm : QuietOp m) (hf : ∀ a, QuietOp (f a)) : QuietOp (M.bind m f) := by
  refine ⟨fun eq σ h => ?_, .bind hm.fresh (fun a => (hf a).fresh)⟩
  have h1 := hm.quiet eq σ h
  unfold M.bind
  rw [Prg.exec_bind]
  revert h1
  generalize (m h).exec eq σ = q
  obtain ⟨r, A, σ1⟩ := q
  intro ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  subst h1
  rw [setsOf_append, h2]
  cases r with
  | err e h' => exact ⟨rfl, rfl, h3⟩
  | ok a h' =>
    obtain ⟨h4, h5, h6⟩ := (hf a).quiet eq σ1 h'
    exact ⟨h4, h5, h3.trans h6⟩

theorem of_mem {F : H P → M P α} (hF : ∀ h, QuietOp (F h)) : QuietOp (fun h => F h h) :=
  ⟨fun eq σ h => (hF h).quiet eq σ h, fun eq σ h hf => (hF h).fresh eq σ h hf⟩

theorem newSrc (v : SV P) (own : Bool) : QuietOp (M.newSrc v own : M P Nat) := ⟨fun _ _ h =>
  ⟨rfl, rfl, ⟨[], by simp [M.newSrc, Prg.exec, Res.mem]⟩, fun _ r hr => ⟨r, hr, rfl⟩, rfl, Nat.le_succ _,
    ⟨[(h.nsrc, v)], rfl, by simp⟩⟩, .newSrc v own⟩

theorem addSource (i : Nat) (k : PKey) (s : Nat) : QuietOp (addSource i k s : M P Unit) := ⟨fun eq σ h => by
  unfold StateExt.addSource
  split
  · rename_i r hr
    refine ⟨rfl, rfl, ⟨[], by simp [Prg.exec, Res.mem]⟩, fun j r' hj => ?_, rfl, Nat.le_refl _, ⟨[], by simp [Prg.exec, Res.mem], by simp⟩⟩
    by_cases hji : j = i
    · subst hji
      rw [hr] at hj; cases hj
      exact ⟨_, lset_self h.prx j _ r hr, rfl⟩
    · exact ⟨r', by simp only [prxAt, Prg.exec, Res.mem, lset_getElem?_ne _ _ _ _ hji]; exact hj, rfl⟩
  · exact ⟨rfl, rfl, .refl h⟩, fresh_addSource i k s⟩

theorem allocObj (o : HObj P) : QuietOp (allocObj o : M P (XJ P)) := ⟨fun _ _ h =>
  ⟨rfl, rfl, ⟨[o], rfl⟩, fun _ r hr => ⟨r, hr, rfl⟩, rfl, Nat.le_refl _, ⟨[], by simp [StateExt.allocObj, Prg.exec, Res.mem], by simp⟩⟩,
  fresh_allocObj o⟩

theorem createProp (i : Nat) (k : PKey) (v : SV P) : QuietOp (createProp i k v : M P Nat) :=
  of_mem (F := fun h => M.bind (M.newSrc v (match prxAt h i with
    | some r => ownAs h r.born
    | none => false)) (fun s => M.bind (StateExt.addSource i k s) (fun _ => M.pure s)))
    (fun _ => bind (newSrc _ _) (fun s => bind (addSource i k s) (fun _ => pure s)))

variable (E : Env P)

theorem mkProxyO (own : Bool) (t : XJ P) (arr : Bool) : QuietOp (mkProxyO E own t arr) := by
  refine ⟨fun eq σ h => ?_, fresh_mkProxyO E own t arr⟩
  cases arr
  · simp only [StateExt.mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, Bool.false_eq_true, ite_false]
    refine ⟨rfl, rfl, ⟨[], (List.append_nil _).symm⟩, fun i r hr => ⟨r, ?_, rfl⟩, rfl, Nat.le_succ _, ⟨[_], rfl, by simp⟩⟩
    simp only [Res.mem, prxAt] at hr ⊢
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1).trans hr
  · simp only [StateExt.mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, ite_true]
    refine ⟨rfl, rfl, ⟨[], (List.append_nil _).symm⟩, fun i r hr => ⟨r, ?_, rfl⟩, rfl, ?_,
      ⟨[(h.nsrc, .ver 0), (h.nsrc + 1, .js (.prim (E.O.ofNat (tLen E h.objs t))))], ?_, by simp⟩⟩
    · simp only [Res.mem, prxAt] at hr ⊢
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1).trans hr
    · show h.nsrc ≤ h.nsrc + 1 + 1
      omega
    · simp [Prg.exec, Res.mem]

theorem proxifyO (own : Bool) (v : XJ P) : QuietOp (proxifyO E own v) := by
  let F : H P → M P (XJ P) := fun h => if isStateProxy E v then M.pure v else
    match kindOf E h.objs v with
    | some .plain => StateExt.mkProxyO E own v false
    | some .array => StateExt.mkProxyO E own v true
    | _ => M.pure v
  have hF : StateExt.proxifyO E own v = fun h => F h h := by
    funext h
    simp only [StateExt.proxifyO, F]
    cases isStateProxy E v with
    | true => rfl
    | false =>
      rcases kindOf E h.objs v with _ | ok
      · rfl
      · cases ok <;> rfl
  rw [hF]
  refine of_mem (fun h => ?_)
  simp only [F]
  split
  · exact pure _
  · split
    · exact mkProxyO E _ _ _
    · exact mkProxyO E _ _ _
    · exact pure _

variable {E}

/-- OrdinaryGet, when the getters of the program are such operations. -/
theorem tGet (hg : ∀ f t args, QuietOp (E.fns f t args)) (t : XJ P) (k : PKey) (recv : XJ P) : QuietOp (tGet E t k recv) := by
  have hc : ∀ d : Option (Desc P), QuietOp (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact pure _
    · exact pure _
    · exact pure _
    · exact hg _ _ _
  let call : Option (Desc P) → M P (XJ P) := fun d => match d with
    | some (.data v _ _ _) => M.pure v
    | some (.acc (some g) _ _ _) => E.fns g recv []
    | _ => M.pure .undef
  have hF : StateExt.tGet E t k recv = fun h => (match tGop E h.objs t k with
      | some d => call (some d)
      | none => call (tInh E h.objs t k)) h := by
    funext h; unfold StateExt.tGet; simp only [call]; cases tGop E h.objs t k <;> rfl
  rw [hF]
  refine of_mem (F := fun h => match tGop E h.objs t k with
      | some d => call (some d)
      | none => call (tInh E h.objs t k)) (fun h => ?_)
  split
  · exact hc _
  · exact hc _

/-- **The read of a property is quiet** (sec-stateproxyget), of any value and key: the property of a state
  proxy that has no source yet gets one, with a state proxy of its value, and is read by Get. -/
theorem vGet (hg : ∀ f t args, QuietOp (E.fns f t args)) (v : XJ P) (k : PKey) : QuietOp (vGet E v k) := by
  have hget : ∀ s, QuietOp (M.bind (M.getS s) (fun v => M.pure (decode v)) : M P (XJ P)) := fun s =>
    bind (getS s) (fun _ => pure _)
  have hp : ∀ i, QuietOp (pget E i k) := fun i => by
    let F : H P → M P (XJ P) := fun h => match prxAt h i with
      | none => M.pure .undef
      | some r => match srcOf r.sources k with
        | some s => M.bind (M.getS s) (fun v => M.pure (decode v))
        | none => if !tHas E h.objs r.target k || tracked E h.objs r.target k then
            M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init =>
              M.bind (StateExt.createProp i k init) (fun s => M.bind (M.getS s) (fun v => M.pure (decode v))))
          else StateExt.tGet E r.target k (.prx i)
    have hF : pget E i k = fun h => F h h := by
      funext h
      simp only [pget, F]
      cases prxAt h i with
      | none => rfl
      | some r =>
        cases h2 : srcOf r.sources k with
        | some s => simp only [h2]
        | none =>
          simp only [h2]
          cases (!tHas E h.objs r.target k || tracked E h.objs r.target k) <;> rfl
    rw [hF]
    refine of_mem (fun h => ?_)
    simp only [F]
    split
    · exact pure _
    · split
      · exact hget _
      · split
        · refine bind ?_ (fun init => bind (createProp i k init) (fun s => hget s))
          unfold initial
          split
          · exact bind (tGet hg _ _ _) (fun x => bind (of_mem (F := fun h => StateExt.proxifyO E (ownAs h _) x)
              (fun h => proxifyO E _ x)) (fun _ => pure _))
          · exact pure _
        · exact tGet hg _ _ _
  unfold StateExt.vGet
  split
  · exact hp _
  · split
    · exact tGet hg _ _ _
    · exact tGet hg _ _ _
    · exact pure _

end QuietOp

/-! ### Patterns with quiet reads -/

/-- `l` are the values that a run gives to the names of a pattern, from left to right (BindingInitialization
  and DestructuringAssignmentEvaluation, ECMA-262 8.6.2 and 13.15.5): each is what the reads on its path
  give, one from the other, starting from the value `v` that is destructured. -/
inductive Given (eq : Nat → SV P → SV P → Bool) : Pat P → XJ P → List (Nm × XJ P) → Prop
  | var (x : Nm) (v : XJ P) : Given eq (.var x) v [(x, v)]
  | done (v : XJ P) : Given eq .done v []
  | take {f : XJ P → M P (XJ P)} {p q : Pat P} {v w : XJ P} {l l' : List (Nm × XJ P)} {h h' : H P} {σ : Nat → SV P}
    {A : List (Prg.Act (SV P))} : (f v h).exec eq σ = (.ok w h', A, σ) → Given eq p w l → Given eq q v l' →
    Given eq (.take f p q) v (l ++ l')

theorem Given.names {eq : Nat → SV P → SV P → Bool} {p : Pat P} {v : XJ P} {l : List (Nm × XJ P)} (h : Given eq p v l) :
    l.map (·.1) = p.names := by
  induction h with
  | var => rfl
  | done => rfl
  | take _ _ _ ih1 ih2 => simp [Pat.names, ih1, ih2]

/-- `pv` is what a variable stores for `w` (state.decl.write), with the objects `os` that existed at the store:
  `w`, or for `$state` and a plain object or array a state proxy whose target is `w`, which still exists
  in the memory `h`. -/
def StoredAt (E : Env P) (raw : Bool) (w pv : XJ P) (h : H P) : Prop :=
  ∃ os l, h.objs = os ++ l ∧
    if raw = true ∨ isStateProxy E w = true ∨ (kindOf E os w ≠ some .plain ∧ kindOf E os w ≠ some .array) then pv = w
    else ∃ i r, pv = .prx i ∧ prxAt h i = some r ∧ r.target = w

theorem StoredAt.ext {E : Env P} {raw : Bool} {w pv : XJ P} {h h' : H P} (hs : StoredAt E raw w pv h) (he : Ext h h') :
    StoredAt E raw w pv h' := by
  obtain ⟨os, l, h1, h2⟩ := hs
  obtain ⟨l', h3⟩ := he.objs
  refine ⟨os, l ++ l', by rw [h3, h1]; simp, ?_⟩
  split at h2
  · rename_i hc; rw [ite_eq_left hc]; exact h2
  · rename_i hc; rw [ite_eq_right hc]
    obtain ⟨i, r, h4, h5, h6⟩ := h2
    obtain ⟨r', h7, h8⟩ := he.prx i r h5
    exact ⟨i, r', h4, h7, h8.trans h6⟩

theorem Conv.ext {E : Env P} {raw : Bool} {w pv : XJ P} {h h' : H P} (hc : Conv E raw w h pv h') : Ext h h' := by
  obtain ⟨l, h1, _⟩ := hc.grown.prx
  refine ⟨⟨[], by rw [hc.objs]; simp⟩, fun i r hr => ⟨r, ?_, rfl⟩, hc.rx, hc.nsrc, hc.inits⟩
  unfold prxAt at hr ⊢
  rw [h1, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1]; exact hr

theorem Conv.storedAt {E : Env P} {raw : Bool} {w pv : XJ P} {h h' : H P} (hc : Conv E raw w h pv h') : StoredAt E raw w pv h' :=
  ⟨h'.objs, [], by simp, hc.stored⟩

/-- A sequence that completes: its first operation completes, and so does the rest. -/
theorem X.bind_ok {α β : Type} {m : X P α} {f : α → X P β} {e e' : Slots} {h h' : H P} {eq : Nat → SV P → SV P → Bool}
    {σ σ' : Nat → SV P} {b : β} {A : List (Prg.Act (SV P))} (hb : (X.bind m f e h).exec eq σ = ((.ok b h', e'), A, σ')) :
    ∃ a e1 h1 A1 σ1 A2, (m e h).exec eq σ = ((.ok a h1, e1), A1, σ1) ∧ (f a e1 h1).exec eq σ1 = ((.ok b h', e'), A2, σ') ∧
      A = A1 ++ A2 := by
  unfold X.bind at hb
  rw [Prg.exec_bind] at hb
  revert hb
  generalize (m e h).exec eq σ = q
  obtain ⟨⟨r, e1⟩, A1, σ1⟩ := q
  intro hb
  cases r with
  | err x h1 => simp [Prg.exec] at hb
  | ok a h1 =>
    simp only [Prod.mk.injEq] at hb
    obtain ⟨h2, h3, h4⟩ := hb
    exact ⟨a, e1, h1, A1, σ1, _, rfl, Prod.ext h2 (Prod.ext rfl h4), h3.symm⟩

theorem lift_ok {α : Type} {m : M P α} {e e' : Slots} {h h' : H P} {eq : Nat → SV P → SV P → Bool} {σ σ' : Nat → SV P}
    {a : α} {A : List (Prg.Act (SV P))} (hb : (X.lift m e h).exec eq σ = ((.ok a h', e'), A, σ')) :
    e' = e ∧ (m h).exec eq σ = (.ok a h', A, σ') := by
  rw [X.lift_exec] at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hb
  exact ⟨h2.symm, Prod.ext h1 (Prod.ext h3 h4)⟩

section patterns
variable {E : Env P} {C : Prog P} {n : Nat} {eq : Nat → SV P → SV P → Bool}

/-- The run of a pattern whose names are assigned, with quiet reads. -/
theorem destr_assign (hEq : Strict E eq) {sl : Slots} : ∀ (p : Pat P) (v : XJ P) (h : H P) (σ : Nat → SV P)
    {h' : H P} {sl' : Slots} {A : List (Prg.Act (SV P))} {σ' : Nat → SV P}, p.Reads QuietOp →
    (h.rx = none ∨ h.rx = some .effect) → (∀ x ∈ p.names, ∃ s, sl.at x = some s ∧ s < h.nsrc) → (p.names.map sl.at).Nodup →
    (destr (fun x w => X.bind (putVar E C.raw x w) (fun _ => X.pure ())) p v sl h).exec eq σ = ((.ok () h', sl'), A, σ') →
    sl' = sl ∧ Ext h h' ∧ ∃ l, Given eq p v l ∧
      (∀ q ∈ l, ∀ s, sl.at q.1 = some s → ∃ pv, StoredAt E (C.raw q.1) q.2 pv h' ∧
        (cur h' σ' s = .js pv ∨ svEq E.O (.js pv) (cur h' σ' s) = true)) ∧
      (∀ t, t < h.nsrc → (∀ x ∈ p.names, sl.at x ≠ some t) → cur h' σ' t = cur h σ t)
  | .done, v, h, σ, h', sl', A, σ', _, _, _, _, hd => by
    simp only [destr, X.pure_exec, Prod.mk.injEq, Res.ok.injEq, true_and] at hd
    obtain ⟨⟨rfl, rfl⟩, _, rfl⟩ := hd
    exact ⟨rfl, .refl _, [], .done v, by simp, fun _ _ _ => rfl⟩
  | .var x, v, h, σ, h', sl', A, σ', _, hrx, hsl, _, hd => by
    obtain ⟨s, hx, hs⟩ := hsl x (by simp [Pat.names])
    obtain ⟨pv, h1, σ1, h2, h3⟩ := putVar_exec (C := C) hEq hx hs (mayWrite_of h s hrx) σ v
    simp only [destr] at hd
    rw [X.exec_ok h2] at hd
    simp only [X.pure_exec, Prod.mk.injEq, Res.ok.injEq, true_and] at hd
    obtain ⟨⟨rfl, rfl⟩, _, rfl⟩ := hd
    refine ⟨rfl, h3.spec.ext, [(x, v)], .var x v, ?_, fun t ht hnt => h3.others (fun hh => hnt x (by simp [Pat.names]) (by rw [hh]; exact hx)) ht⟩
    simp only [List.mem_singleton, forall_eq]
    intro t ht
    rw [hx] at ht; cases ht
    refine ⟨pv, h3.spec.storedAt, ?_⟩
    rw [h3.value hs]
    split
    · exact .inl rfl
    · rename_i hc; exact .inr (by simpa using hc)
  | .take f p q, v, h, σ, h', sl', A, σ', hq, hrx, hsl, hnd, hd => by
    simp only [destr] at hd
    obtain ⟨w, e1, h1, A1, σ1, A2, h2, h3, _⟩ := X.bind_ok hd
    obtain ⟨rfl, h2a⟩ := lift_ok h2
    obtain ⟨h4, _, h5⟩ := (hq.1 v).quiet eq σ h
    rw [h2a] at h4 h5
    dsimp only at h4 h5
    subst h4
    have h5 : Ext h h1 := h5
    obtain ⟨_, e2, h6, A3, σ2, A4, h7, h8, _⟩ := X.bind_ok h3
    simp only [Pat.names, List.map_append, List.nodup_append] at hnd
    have hr1 : h1.rx = none ∨ h1.rx = some .effect := by rw [h5.rx]; exact hrx
    obtain ⟨rfl, h9, l, h10, h11, h12⟩ := destr_assign hEq p w h1 σ1 hq.2.1 hr1
      (fun x hx => by
        obtain ⟨s, a, b⟩ := hsl x (by simp [Pat.names, hx])
        exact ⟨s, a, Nat.lt_of_lt_of_le b h5.nsrc⟩) hnd.1 h7
    obtain ⟨rfl, h13, l', h14, h15, h16⟩ := destr_assign hEq q v h6 σ2 hq.2.2 (by rw [h9.rx]; exact hr1)
      (fun x hx => by
        obtain ⟨s, a, b⟩ := hsl x (by simp [Pat.names, hx])
        exact ⟨s, a, Nat.lt_of_lt_of_le b (Nat.le_trans h5.nsrc h9.nsrc)⟩) hnd.2.1 h8
    refine ⟨rfl, h5.trans (h9.trans h13), l ++ l', .take h2a h10 h14, fun r hr s hs => ?_, fun t ht hnt => ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · have hm : r.1 ∈ p.names := by rw [← h10.names]; exact List.mem_map_of_mem hr
        obtain ⟨pv, a, b⟩ := h11 r hr s hs
        refine ⟨pv, a.ext h13, ?_⟩
        obtain ⟨s', c, d⟩ := hsl r.1 (by simp [Pat.names, hm])
        rw [hs] at c; cases c
        rw [h16 s (Nat.lt_of_lt_of_le d (Nat.le_trans h5.nsrc h9.nsrc)) (fun x hx hh =>
          hnd.2.2 _ (List.mem_map_of_mem hm) _ (List.mem_map_of_mem hx) (by rw [hs, hh]))]
        exact b
      · exact h15 r hr s hs
    · have ht1 := Nat.lt_of_lt_of_le ht h5.nsrc
      rw [h16 t (Nat.lt_of_lt_of_le ht1 h9.nsrc) (fun x hx => hnt x (by simp [Pat.names, hx])),
        h12 t ht1 (fun x hx => hnt x (by simp [Pat.names, hx])), h5.cur _ ht]

/-- **A destructuring assignment to state variables, for any reads that perform no Set** (req
  state.decl.destructuring-assignment): the elements of an iterator, the properties of a state proxy, which
  create sources and state proxies, and defaults that create objects (`QuietOp`, `QuietOp.vGet`). When
  the assignment completes, let `l` be the values that the reads gave to the names. The value of the
  expression is the value `w` of the right operand; every variable holds what `=` stores for its value
  (state.decl.write); no other source that existed changes, and no object that existed is modified. -/
theorem destructuring_assignment_run (hEq : Strict E eq) {p : Pat P} {r : Ex P} (hq : p.Reads QuietOp) {sl sl1 : Slots}
    {h h1 : H P} {σ σ1 : Nat → SV P} {w : XJ P} {A : List (Prg.Act (SV P))} (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1)
    (hrx : h1.rx = none ∨ h1.rx = some .effect) (hsl : ∀ x ∈ p.names, ∃ s, sl1.at x = some s ∧ s < h1.nsrc)
    (hnd : (p.names.map sl1.at).Nodup) {w' : XJ P} {sl' : Slots} {h' : H P} {A' : List (Prg.Act (SV P))} {σ' : Nat → SV P}
    (hev : Evals E C n eq (.asgPat p r) sl h σ w' sl' h' A' σ') :
    w' = w ∧ sl' = sl1 ∧ (∃ os, h'.objs = h1.objs ++ os) ∧ ∃ l, Given eq p w l ∧
      (∀ q ∈ l, ∀ s, sl1.at q.1 = some s → ∃ pv, StoredAt E (C.raw q.1) q.2 pv h' ∧
        (cur h' σ' s = .js pv ∨ svEq E.O (.js pv) (cur h' σ' s) = true)) ∧
      (∀ t, t < h1.nsrc → (∀ x ∈ p.names, sl1.at x ≠ some t) → cur h' σ' t = cur h1 σ1 t) := by
  have hev' : (X.bind (evalF E C (callN E C n) r) (fun v => X.bind (destr (fun x w => X.bind (putVar E C.raw x w)
      (fun _ => X.pure ())) p v) (fun _ => X.pure v)) sl h).exec eq σ = _ := hev
  obtain ⟨a, e1, h2, A1, σ2, A2, h3, h4, _⟩ := X.bind_ok hev'
  have hr' : (evalF E C (callN E C n) r sl h).exec eq σ = _ := hr
  rw [hr'] at h3
  simp only [Prod.mk.injEq, Res.ok.injEq] at h3
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, _, rfl⟩ := h3
  obtain ⟨_, e3, h5, A3, σ3, A4, h6, h7, _⟩ := X.bind_ok h4
  simp only [X.pure_exec, Prod.mk.injEq, Res.ok.injEq] at h7
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, _, rfl⟩ := h7
  obtain ⟨h8, h9, l, h10, h11, h12⟩ := destr_assign hEq p w h1 σ1 hq hrx hsl hnd h6
  exact ⟨rfl, h8, h9.objs, l, h10, h11, h12⟩

/-- The run of a pattern whose names are declared, with quiet reads. -/
theorem destr_declare : ∀ (p : Pat P) (v : XJ P) (sl : Slots) (h : H P) (σ : Nat → SV P)
    {h' : H P} {sl' : Slots} {A : List (Prg.Act (SV P))} {σ' : Nat → SV P}, p.Reads QuietOp → Fresh h σ → p.names.Nodup →
    (destr (initVar E C.raw) p v sl h).exec eq σ = ((.ok () h', sl'), A, σ') →
    σ' = σ ∧ setsOf A = [] ∧ Fresh h' σ ∧ Ext h h' ∧ (∀ y, y ∉ p.names → sl'.at y = sl.at y) ∧ (p.names.map sl'.at).Nodup ∧
      ∃ l, Given eq p v l ∧ ∀ q ∈ l, ∃ s pv, sl'.at q.1 = some s ∧ h.nsrc ≤ s ∧ s < h'.nsrc ∧ cur h' σ s = .js pv ∧
        StoredAt E (C.raw q.1) q.2 pv h'
  | .done, v, sl, h, σ, h', sl', A, σ', _, hf, _, hd => by
    simp only [destr, X.pure_exec, Prod.mk.injEq, Res.ok.injEq, true_and] at hd
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hd
    exact ⟨rfl, rfl, hf, .refl _, fun _ _ => rfl, by simp [Pat.names], [], .done v, by simp⟩
  | .var x, v, sl, h, σ, h', sl', A, σ', _, hf, _, hd => by
    obtain ⟨pv, h1, h2, _, hc, hi, hh, hv, hf2⟩ := initVar_exec (C := C) (E := E) (x := x) sl hf v
    simp only [destr, hi, Prg.exec, Prod.mk.injEq, Res.ok.injEq, true_and] at hd
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hd
    have he : Ext h1 h2 := by
      rw [hh]
      exact ⟨⟨[], by simp⟩, fun _ r hr => ⟨r, hr, rfl⟩, rfl, Nat.le_succ _, ⟨[_], rfl, by simp⟩⟩
    refine ⟨rfl, rfl, hf2, hc.ext.trans he, fun y hy => SlotKept.at_put (fun hh => hy (by simp [Pat.names, hh])),
      by simp [Pat.names], [(x, v)], .var x v, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    exact ⟨h1.nsrc, pv, Safe.at_put_self _ _ _, hc.nsrc, by rw [hh]; exact Nat.lt_succ_self _, hv, hc.storedAt.ext he⟩
  | .take f p q, v, sl, h, σ, h', sl', A, σ', hq, hf, hnd, hd => by
    simp only [destr] at hd
    obtain ⟨w, e1, h1, A1, σ1, A2, h2, h3, hA⟩ := X.bind_ok hd
    obtain ⟨rfl, h2a⟩ := lift_ok h2
    obtain ⟨h4, hs1, h5⟩ := (hq.1 v).quiet eq σ h
    have hf1 := (hq.1 v).fresh eq σ h hf
    rw [h2a] at h4 h5 hf1 hs1
    dsimp only at h4 h5 hf1 hs1
    subst h4
    have h5 : Ext h h1 := h5
    have hf1 : Fresh h1 σ1 := hf1
    obtain ⟨_, e2, h6, A3, σ2, A4, h7, h8, hA'⟩ := X.bind_ok h3
    simp only [Pat.names, List.nodup_append] at hnd
    obtain ⟨rfl, hs2, hf2, h9, h10, h11, l, h12, h13⟩ := destr_declare p w e1 h1 σ1 hq.2.1 hf1 hnd.1 h7
    obtain ⟨rfl, hs3, hf3, h14, h15, h16, l', h17, h18⟩ := destr_declare q v e2 h6 σ2 hq.2.2 hf2 hnd.2.1 h8
    have hkeep : ∀ x ∈ p.names, sl'.at x = e2.at x := fun x hx => h15 x (fun hy => hnd.2.2 x hx x hy rfl)
    have hsl : ∀ x ∈ p.names, ∃ s, e2.at x = some s ∧ s < h6.nsrc := fun x hx => by
      rw [← h12.names] at hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨s, _, a, _, b, _⟩ := h13 r hr
      exact ⟨s, a, b⟩
    have hsl' : ∀ x ∈ q.names, ∃ s, sl'.at x = some s ∧ h6.nsrc ≤ s := fun x hx => by
      rw [← h17.names] at hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨s, _, a, b, _⟩ := h18 r hr
      exact ⟨s, a, b⟩
    refine ⟨rfl, by rw [hA, hA', setsOf_append, setsOf_append, hs1, hs2, hs3]; rfl, hf3, h5.trans (h9.trans h14),
      fun y hy => ?_, ?_, l ++ l', .take h2a h12 h17, fun r hr => ?_⟩
    · simp only [Pat.names, List.mem_append, not_or] at hy
      rw [h15 y hy.2, h10 y hy.1]
    · simp only [Pat.names, List.map_append, List.nodup_append]
      refine ⟨by rw [List.map_congr_left hkeep]; exact h11, h16, fun a ha b hb hab => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      obtain ⟨s, h19, h20⟩ := hsl x hx
      obtain ⟨s', h21, h22⟩ := hsl' y hy
      rw [hkeep x hx, h19, h21] at hab
      cases hab; omega
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨s, pv, a, b, c, d, e⟩ := h13 r hr
        have hm : r.1 ∈ p.names := by rw [← h12.names]; exact List.mem_map_of_mem hr
        exact ⟨s, pv, (hkeep _ hm).trans a, Nat.le_trans h5.nsrc b, Nat.lt_of_lt_of_le c h14.nsrc, by rw [h14.cur _ c]; exact d, e.ext h14⟩
      · obtain ⟨s, pv, a, b, c, d, e⟩ := h18 r hr
        exact ⟨s, pv, a, Nat.le_trans h5.nsrc (Nat.le_trans h9.nsrc b), c, d, e⟩

/-- **A state declaration with a pattern, for any reads that perform no Set** (req state.decl.destructuring).
  When the declaration completes, let `l` be the values that the reads gave to the names. Every name has
  a new source of its own, which holds what `$state` or `$state.raw` stores for its value; no source is
  written, no object that existed is modified, and the variables keep their values whatever the program
  does to its objects afterwards. -/
theorem destructuring_declaration_run {p : Pat P} {r : Ex P} (hq : p.Reads QuietOp) {sl sl1 : Slots}
    {h h1 : H P} {σ σ1 : Nat → SV P} {w : XJ P} {A : List (Prg.Act (SV P))} (hr : Evals E C n eq r sl h σ w sl1 h1 A σ1)
    (hf : Fresh h1 σ1) (hnd : p.names.Nodup) {w' : XJ P} {sl' : Slots} {h' : H P} {A' : List (Prg.Act (SV P))}
    {σ' : Nat → SV P} (hev : Evals E C n eq (.declPat p r) sl h σ w' sl' h' A' σ') :
    σ' = σ1 ∧ (∃ os, h'.objs = h1.objs ++ os) ∧ (∀ y, y ∉ p.names → sl'.at y = sl1.at y) ∧ (p.names.map sl'.at).Nodup ∧
      (∀ t, t < h1.nsrc → cur h' σ1 t = cur h1 σ1 t) ∧
      ∃ l, Given eq p w l ∧ ∀ q ∈ l, ∃ s pv, sl'.at q.1 = some s ∧ h1.nsrc ≤ s ∧ s < h'.nsrc ∧
        StoredAt E (C.raw q.1) q.2 pv h' ∧ ∀ os, val { h' with objs := os } σ1 s = pv := by
  have hev' : (X.bind (evalF E C (callN E C n) r) (fun v => X.bind (destr (initVar E C.raw) p v)
      (fun _ => X.pure XJ.undef)) sl h).exec eq σ = _ := hev
  obtain ⟨a, e1, h2, A1, σ2, A2, h3, h4, _⟩ := X.bind_ok hev'
  have hr' : (evalF E C (callN E C n) r sl h).exec eq σ = _ := hr
  rw [hr'] at h3
  simp only [Prod.mk.injEq, Res.ok.injEq] at h3
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, _, rfl⟩ := h3
  obtain ⟨_, e3, h5, A3, σ3, A4, h6, h7, _⟩ := X.bind_ok h4
  simp only [X.pure_exec, Prod.mk.injEq, Res.ok.injEq] at h7
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, _, rfl⟩ := h7
  obtain ⟨h8, _, _, h9, h10, h11, l, h12, h13⟩ := destr_declare p w sl1 h1 σ1 hq hf hnd h6
  refine ⟨h8, h9.objs, h10, h11, fun t ht => h9.cur _ ht, l, h12, fun q hq => ?_⟩
  obtain ⟨s, pv, a, b, c, d, e⟩ := h13 q hq
  refine ⟨s, pv, a, b, c, e, fun os => ?_⟩
  have : cur { h5 with objs := os } σ1 s = cur h5 σ1 s := rfl
  unfold val; rw [this, d]; rfl

end patterns

end SvelteReactivity.Pkg04State05
