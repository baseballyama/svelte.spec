/-
  Annex D.1, package 07-reactivity-09: CheckMutation for a write anywhere in the function of a reaction, of any kind
  (reactivity.set.unsafe-mutation.untracked, reactivity.set.unsafe-mutation.eager, reactivity.set.unsafe-mutation.block,
  reactivity.set.effects-may-write), and the way of the exception out of the reaction.

  Clause references: those of `Pkg07Reactivity09Machine.lean`.
-/
import SvelteReactivity.Pkg07Reactivity09Vers

namespace SvelteReactivity.Pkg07Reactivity09

open SvelteReactivity

variable {V : Type} {cf : Cfg V}

/-! ### The points that a function reaches -/

/-- The function `p`, started in state `st` with `n` resources, reaches the point where `q` is what is left of it, in state
  `st'`. This includes everything that its steps call. -/
inductive Arrives (cf : Cfg V) : Nat → Prog V → St V → Nat → Prog V → St V → Prop
  | here {n : Nat} {p : Prog V} {st : St V} : Arrives cf n p st n p st
  | step {n m : Nat} {p p1 q : Prog V} {st st1 st' : St V} (h : next cf (go cf n) p st = some (p1, st1))
      (t : Arrives cf n p1 st1 m q st') : Arrives cf (n + 1) p st m q st'

/-- The function completes as what is left of it does. -/
theorem Arrives.exec {n m : Nat} {p q : Prog V} {st st' : St V} (h : Arrives cf n p st m q st') :
    go cf n (.exec p) st = go cf m (.exec q) st' := by
  induction h with
  | here => rfl
  | step h _ ih => rw [← ih]; show body cf _ _ _ = _; simp only [body, h]

theorem Arrives.steps {n m : Nat} {p q : Prog V} {st st' : St V} (h : Arrives cf n p st m q st') : Steps cf false st st' := by
  induction h with
  | here => exact .refl
  | step h _ ih => exact (next_steps (go_steps cf _) h).trans ih

theorem Arrives.shape {n m : Nat} {p q : Prog V} {st st' : St V} (h : Arrives cf n p st m q st') : Shape st st' := by
  induction h with
  | here => rfl
  | step h _ ih => exact (next_shape (go_shape cf _) h).trans ih

theorem Arrives.trans {n m l : Nat} {p q r : Prog V} {a b c : St V} (h1 : Arrives cf n p a m q b) (h2 : Arrives cf m q b l r c) :
    Arrives cf n p a l r c := by
  induction h1 with
  | here => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem next_bind {rec : Task V → St V → Res V} {p p' : Prog V} {st st' : St V} (f : V → Prog V)
    (h : next cf rec p st = some (p', st')) : next cf rec (p.bind f) st = some (p'.bind f, st') := by
  cases p with
  | ret v => cases h
  | throw x => cases h
  | write u i v k =>
    simp only [next, Prog.bind] at h ⊢
    split at h
    · cases h; rfl
    · split at h
      · rename_i hi; rw [ite_eq_left hi]
        split at h
        · rename_i he; rw [ite_eq_left he]; cases h; rfl
        · rename_i he; rw [ite_eq_right he]
          split at h <;> (cases h; rfl)
      · rename_i hi; rw [ite_eq_right hi]; cases h; rfl
  | _ => simp only [next, Option.some.injEq, Prod.mk.injEq] at h; simp only [next, Prog.bind]; rw [← h.1, ← h.2]

/-- A function reaches the points of its first part. -/
theorem Arrives.bind {n m : Nat} {p q : Prog V} {st st' : St V} (h : Arrives cf n p st m q st') (f : V → Prog V) :
    Arrives cf n (p.bind f) st m (q.bind f) st' := by
  induction h with
  | here => exact .here
  | step h _ ih => exact .step (next_bind f h) ih

/-- `{:else if}`: a condition is evaluated after one that is falsy. -/
theorem conds_next {n m : Nat} {c : Prog V} {cs : List (Prog V)} {v : V} {st st' : St V} (h : Arrives cf n c st m (.ret v) st')
    (hv : cf.truthy v = false) : Arrives cf n (conds cf (c :: cs)) st m (conds cf cs) st' := by
  have := h.bind (fun v => if cf.truthy v then .ret v else conds cf cs)
  simp only [Prog.bind, hv, Bool.false_eq_true, ite_false] at this
  exact this

/-- A point in the first condition is a point in the evaluation of the conditions; an uncaught exception stays uncaught. -/
theorem conds_head {n m : Nat} {c q : Prog V} {cs : List (Prog V)} {st st' : St V} (h : Arrives cf n c st m q st') :
    Arrives cf n (conds cf (c :: cs)) st m (q.bind (fun v => if cf.truthy v then .ret v else conds cf cs)) st' := h.bind _

/-! ### What a run keeps -/

theorem step_kind {fl : Bool} {a b : St V} (m : Step cf fl a b) : a.ne ≤ b.ne ∧ ∀ e, e < a.ne → (b.effs e).kind = (a.effs e).kind := by
  have F : ∀ (x : Nat) (r : ER V), r.kind = (a.effs x).kind → ∀ e, (fset a.effs x r e).kind = (a.effs e).kind :=
    fun x r h e => fset_same_fields (·.kind) a.effs x r h e
  cases m with
  | say | prune | takeUsers | beginD => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | newSrc | newDer => constructor <;> (simp only [newSrc, newDer, ownS]; split <;> simp [St.emit])
  | newEff kind fn => exact ⟨Nat.le_succ _, fun e he => by simp [newEff, fset_ne _ _ (Nat.ne_of_lt he)]⟩
  | attach e => unfold attach; split
                · exact ⟨Nat.le_refl _, fun e _ => F _ _ (by rfl) e⟩
                · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | record u s h => unfold record; split <;> exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | wr i v h =>
    obtain ⟨e1, _, _, _, _, _, e7, _⟩ := noteWrite_rest i (mark i (put i v a))
    unfold wr; rw [e1, e7]
    refine ⟨Nat.le_refl _, fun e _ => ?_⟩
    rw [mark_effs]; split <;> rfl
  | beginE e => exact ⟨Nat.le_refl _, fun x _ => F e { a.effs e with status := .clean, begun := true, lost := false } rfl x⟩
  | endD v => unfold endD; split <;> exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | endE => unfold endE; split
            · split
              · exact ⟨Nat.le_refl _, fun e _ => F _ _ (by rfl) e⟩
              · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
            · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | endErr => unfold endErr; split
              · split
                · exact ⟨Nat.le_refl _, fun e _ => F _ _ (by rfl) e⟩
                · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
              · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | kill self e => exact ⟨Nat.le_refl _, fun x _ => by simp only [kill]; split <;> rfl⟩
  | drop e => unfold drop; split <;> exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | settle e =>
    unfold settle; split
    · unfold drop; split <;> exact ⟨Nat.le_refl _, fun x _ => F e { a.effs e with status := .clean } rfl x⟩
    · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Steps.kind {fl : Bool} {a b : St V} (m : Steps cf fl a b) : a.ne ≤ b.ne ∧ ∀ e, e < a.ne → (b.effs e).kind = (a.effs e).kind := by
  induction m with
  | refl => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | snoc _ s ih => exact ⟨Nat.le_trans ih.1 (step_kind s).1, fun e he => ((step_kind s).2 e (Nat.lt_of_lt_of_le he ih.1)).trans (ih.2 e he)⟩

/-! ### CheckMutation -/

/-- CheckMutation throws exactly if the innermost run is one of a derived, of a block effect or of an eager effect, the
  source is not one that this run created, and the write is not inside `untrack`, unless the reaction is an eager effect. -/
theorem check_iff {st : St V} {F : Run} {rest : List Run} (hr : st.runs = F :: rest) (u : Bool) (i : Nat) :
    checkMutation u i st = some .unsafeMutation ↔
      checked st F.rx = true ∧ Sig.src i ∉ F.own ∧ (u = false ∨ isEager st F.rx = true) := by
  unfold checkMutation; rw [hr]; dsimp only
  cases u <;> cases isEager st F.rx <;> cases checked st F.rx <;> simp

theorem check_cases (u : Bool) (i : Nat) (st : St V) : checkMutation u i st = none ∨ checkMutation u i st = some .unsafeMutation := by
  unfold checkMutation; split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · split
      · exact .inr rfl
      · exact .inl rfl

/-- An assignment goes on with `state_unsafe_mutation`, without a change of the state, if CheckMutation throws. -/
theorem next_unsafe {rec : Task V → St V → Res V} {u : Bool} {i : Nat} {v : V} {k : Except (Err V) V → Prog V} {st : St V}
    (h : checkMutation u i st = some .unsafeMutation) : next cf rec (.write u i v k) st = some (k (.error .unsafeMutation), st) := by
  simp only [next, h]

/-- An assignment that passes, of a new value to a source that exists: the source takes the value, everything that depends on it
  is marked, the eager effects run, and the assignment has their completion. -/
theorem next_write {rec : Task V → St V → Res V} {u : Bool} {i : Nat} {v : V} {k : Except (Err V) V → Prog V} {st : St V}
    (h : checkMutation u i st = none) (hi : i < st.ns) (hv : cf.eqv v (st.sval i) = false) :
    next cf rec (.write u i v k) st = some (k (match (rec (.eagers (eagerHits i st)) (wr i v st)).2 with | .ok _ => .ok v | .error x => .error x),
      (rec (.eagers (eagerHits i st)) (wr i v st)).1) := by
  simp only [next, h, hi, hv, ite_true, Bool.false_eq_true, ite_false]
  split <;> (rename_i he; rw [he])

/-- The innermost run at a point that the function of a run reaches is that run; the sources that it owns are those that the
  log says it created. -/
theorem arrive_run {n m : Nat} {p q : Prog V} {st st' : St V} {F : Run} {rest : List Run} (hr : st.runs = F :: rest) (h : Arrives cf n p st m q st')
    (hi : Inv st) : ∃ G rest', st'.runs = G :: rest' ∧ G.id = F.id ∧ G.rx = F.rx ∧ ∀ s, s ∈ G.own ↔ Ev.own F.id s ∈ st'.log := by
  obtain ⟨G, rest', h1, h2, _⟩ := h.shape.cons hr
  simp only [Run.key, Prod.mk.injEq] at h2
  exact ⟨G, rest', h1, h2.1, h2.2.1, fun s => h2.1 ▸ (h.steps.inv hi).l.own G (by rw [h1]; exact List.mem_cons_self) s⟩

/-- An uncaught `state_unsafe_mutation` at a point of a function is the exception of the function. -/
theorem uncaught {n m : Nat} {p : Prog V} {u : Bool} {i : Nat} {v : V} {k : Except (Err V) V → Prog V} {st st' : St V}
    (ha : Arrives cf n p st (m + 2) (.write u i v k) st') (hc : checkMutation u i st' = some .unsafeMutation)
    (hk : k (.error .unsafeMutation) = .throw .unsafeMutation) : go cf n (.exec p) st = (st', .error .unsafeMutation) := by
  rw [ha.exec]
  show body cf (go cf (m + 1)) _ _ = _
  simp only [body, next_unsafe hc, hk]
  rfl

theorem live_lt {st : St V} (h : Inv st) {e : Nat} (hd : (st.effs e).dead = false) : e < st.ne := by
  apply Classical.byContradiction; intro hn
  rw [h.v.out e (by omega)] at hd; cases hd

theorem beginE_inv {fl : Bool} {st : St V} (h : Inv st) {e : Nat} (hd : (st.effs e).dead = false) (hf : fl = true ∨ fresh (st.effs e) = true) :
    Inv (beginE e st) := (Step.one (cf := { undef := st.sval 0, eqv := fun _ _ => true, truthy := fun _ => true }) (.beginE e hf hd)).inv h

/-- The kind of the reaction at a point of a run of effect `e`. -/
theorem arrive_kind {n m : Nat} {p q : Prog V} {st st' : St V} {e : Nat} (h : Inv st) (hd : (st.effs e).dead = false)
    (ha : Arrives cf n p (beginE e st) m q st') : (st'.effs e).kind = (st.effs e).kind := by
  rw [ha.steps.kind.2 e (live_lt h hd)]
  exact fset_same_fields (·.kind) st.effs e { st.effs e with status := .clean, begun := true, lost := false } rfl e

theorem runE_eq {n : Nat} {fl : Bool} {e : Nat} {st : St V} (hd : (st.effs e).dead = false) (hf : fl = true ∨ fresh (st.effs e) = true) :
    go cf (n + 1) (.runE fl e) st = (match (go cf n (.exec (st.effs e).fn) (beginE e st)).2 with
      | .ok _ => (endE (go cf n (.exec (st.effs e).fn) (beginE e st)).1, .ok .unit)
      | .error x => (endErr (go cf n (.exec (st.effs e).fn) (beginE e st)).1, .error x)) := by
  show body cf _ _ _ = _
  have : ((st.effs e).dead || !(fl || fresh (st.effs e))) = false := by
    rw [hd]; rcases hf with rfl | hf
    · rfl
    · rw [hf]; simp
  simp only [body, this, Bool.false_eq_true, ite_false]
  rfl

/-- **A run of a block effect or of an eager effect that makes a write to a source that it did not create throws**
  (reactivity.set.unsafe-mutation.block, reactivity.set.unsafe-mutation.eager): for every function and every state, at the first
  run and at every later run, wherever the function is when it makes the write (after branches, reads, evaluations and
  other writes). For an eager effect, `untrack` changes nothing. The source keeps its value (`next_unsafe`). The run throws
  if its code does not catch the exception; the assignment throws in any case. -/
theorem unsafe_run {n m : Nat} {fl : Bool} {e : Nat} {u : Bool} {i : Nat} {v : V} {k : Except (Err V) V → Prog V} {st st' : St V} (h : Inv st)
    (hd : (st.effs e).dead = false) (hf : fl = true ∨ fresh (st.effs e) = true)
    (hk : (st.effs e).kind = .block ∧ u = false ∨ (st.effs e).kind = .eager)
    (ha : Arrives cf n (st.effs e).fn (beginE e st) (m + 2) (.write u i v k) st')
    (ho : Ev.own st.nr (.src i) ∉ st'.log) :
    next cf (go cf (m + 1)) (.write u i v k) st' = some (k (.error .unsafeMutation), st') ∧
    (k (.error .unsafeMutation) = .throw .unsafeMutation → (go cf (n + 1) (.runE fl e) st).2 = .error .unsafeMutation) := by
  obtain ⟨G, rest', h1, _, h3, h4⟩ := arrive_run rfl ha (beginE_inv h hd hf)
  have hkind := arrive_kind h hd ha
  have hc : checkMutation u i st' = some .unsafeMutation := by
    refine (check_iff h1 u i).mpr ⟨?_, fun hm => ho ((h4 _).mp hm), ?_⟩
    · rw [h3]; simp only [checked, hkind, decide_eq_true_eq]; exact hk.imp (·.1) id
    · rw [h3]; simp only [isEager, hkind, decide_eq_true_eq]; exact hk.imp (·.2) id
  refine ⟨next_unsafe hc, fun hu => ?_⟩
  rw [runE_eq hd hf, uncaught ha hc hu]

/-- The same for an evaluation of a derived: its result is the exception, and every reader receives it. -/
theorem unsafe_eval {n m : Nat} {d : Nat} {i : Nat} {v : V} {k : Except (Err V) V → Prog V} {st st' : St V} (h : Inv st)
    (hr : st.runningRx (.der d) = false) (ha : Arrives cf n (st.ders d).fn (beginD d st) (m + 2) (.write false i v k) st')
    (ho : Ev.own st.nr (.src i) ∉ st'.log) (hk : k (.error .unsafeMutation) = .throw .unsafeMutation) :
    (go cf (n + 1) (.evalD d) st).2 = .ok .unit ∧ ((go cf (n + 1) (.evalD d) st).1.ders d).val = some (.error .unsafeMutation) := by
  have hi : Inv (beginD d st) := (Step.one (cf := cf) (fl := false) (.beginD d)).inv h
  obtain ⟨G, rest', h1, _, h3, h4⟩ := arrive_run rfl ha hi
  have hc : checkMutation false i st' = some .unsafeMutation :=
    (check_iff h1 _ i).mpr ⟨by rw [h3]; rfl, fun hm => ho ((h4 _).mp hm), .inl rfl⟩
  have he : go cf (n + 1) (.evalD d) st = (endD cf (.error .unsafeMutation) st', .ok .unit) := by
    show body cf _ _ _ = _
    simp only [body, hr, Bool.false_eq_true, ite_false, uncaught ha hc hk, asVal]
  rw [he]
  refine ⟨rfl, ?_⟩
  obtain ⟨id, rx, ae, s, acc, own, ws⟩ := G
  dsimp only at h3; subst h3
  simp [endD, h1, sameVal]

/-! ### Writes that pass -/

/-- **A write that a `user`, `pre` or `render` effect makes directly passes** (reactivity.set.effects-may-write), wherever its function
  is, and so does a write of code outside every reaction (`handler_passes`). -/
theorem effect_passes {n m : Nat} {fl : Bool} {e : Nat} {u : Bool} {i : Nat} {q p : Prog V} {st st' : St V} (h : Inv st)
    (hd : (st.effs e).dead = false) (hf : fl = true ∨ fresh (st.effs e) = true)
    (hk : (st.effs e).kind = .user ∨ (st.effs e).kind = .pre ∨ (st.effs e).kind = .render)
    (ha : Arrives cf n p (beginE e st) m q st') : checkMutation u i st' = none := by
  obtain ⟨G, rest', h1, _, h3, _⟩ := arrive_run rfl ha (beginE_inv h hd hf)
  refine (check_cases u i st').resolve_right (fun hc => ?_)
  have := ((check_iff h1 u i).mp hc).1
  rw [h3] at this; simp only [checked, arrive_kind h hd ha, decide_eq_true_eq] at this
  rcases hk with hk | hk | hk <;> rw [hk] at this <;> simp at this

theorem handler_passes {n m : Nat} {u : Bool} {i : Nat} {q p : Prog V} {st st' : St V} (h : st.runs = [])
    (ha : Arrives cf n p st m q st') : checkMutation u i st' = none := by
  unfold checkMutation; rw [ha.shape.nil h]

/-- **A write inside `untrack` passes** unless the innermost reaction is an eager effect (reactivity.set.unsafe-mutation.untracked),
  in particular while a derived runs. -/
theorem untracked_passes {n m : Nat} {d : Nat} {i : Nat} {q p : Prog V} {st st' : St V} (h : Inv st)
    (ha : Arrives cf n p (beginD d st) m q st') : checkMutation true i st' = none := by
  have hi : Inv (beginD d st) := (Step.one (cf := cf) (fl := false) (.beginD d)).inv h
  obtain ⟨G, rest', h1, _, h3, _⟩ := arrive_run rfl ha hi
  refine (check_cases true i st').resolve_right (fun hc => ?_)
  have := ((check_iff h1 true i).mp hc).2.2
  rw [h3] at this; simp [isEager] at this

theorem untracked_block_passes {n m : Nat} {fl : Bool} {e : Nat} {i : Nat} {q p : Prog V} {st st' : St V} (h : Inv st)
    (hd : (st.effs e).dead = false) (hf : fl = true ∨ fresh (st.effs e) = true) (hk : (st.effs e).kind = .block)
    (ha : Arrives cf n p (beginE e st) m q st') : checkMutation true i st' = none := by
  obtain ⟨G, rest', h1, _, h3, _⟩ := arrive_run rfl ha (beginE_inv h hd hf)
  refine (check_cases true i st').resolve_right (fun hc => ?_)
  have := ((check_iff h1 true i).mp hc).2.2
  rw [h3] at this; simp [isEager, arrive_kind h hd ha, hk] at this

/-- **A write to a source that the run created passes** in every run of every reaction (reactivity.owned.derived,
  reactivity.set.unsafe-mutation.eager), with or without `untrack`. -/
theorem owned_passes {n m : Nat} {u : Bool} {i : Nat} {q p : Prog V} {st st' : St V} {F : Run} {rest : List Run} (h : Inv st)
    (hr : st.runs = F :: rest) (ha : Arrives cf n p st m q st') (ho : Ev.own F.id (.src i) ∈ st'.log) : checkMutation u i st' = none := by
  obtain ⟨G, rest', h1, _, _, h4⟩ := arrive_run hr ha h
  exact (check_cases u i st').resolve_right (fun hc => ((check_iff h1 u i).mp hc).2.1 ((h4 _).mpr ho))

/-! ### The way of the exception out of the write that ran an eager effect -/

/-- The eager effects `es` run in order; at state `st'` those of `es'` are left. -/
inductive EagersTo (cf : Cfg V) : Nat → List Nat → St V → Nat → List Nat → St V → Prop
  | here {n : Nat} {es : List Nat} {st : St V} : EagersTo cf n es st n es st
  | step {n m : Nat} {e : Nat} {es es' : List Nat} {st st1 st' : St V} {o : Out V} (h : go cf n (.visit false e) st = (st1, .ok o))
      (t : EagersTo cf n es st1 m es' st') : EagersTo cf (n + 1) (e :: es) st m es' st'

theorem EagersTo.eq {n m : Nat} {es es' : List Nat} {st st' : St V} (h : EagersTo cf n es st m es' st') :
    go cf n (.eagers es) st = go cf m (.eagers es') st' := by
  induction h with
  | here => rfl
  | step h _ ih => rw [← ih]; show body cf _ _ _ = _; simp only [body, h, andThen]

/-- **The exception of an eager effect is the exception of the write that ran it** (reactivity.set.unsafe-mutation.eager): the
  write of a new value goes on with the exception `x` of the first eager effect that throws. -/
theorem eager_throws {n m : Nat} {u : Bool} {i : Nat} {v : V} {k : Except (Err V) V → Prog V} {st s1 : St V} {e : Nat} {es : List Nat} {x : Err V}
    (hc : checkMutation u i st = none) (hi : i < st.ns) (hv : cf.eqv v (st.sval i) = false)
    (h : EagersTo cf n (eagerHits i st) (wr i v st) (m + 1) (e :: es) s1) (hx : (go cf m (.visit false e) s1).2 = .error x) :
    ∃ s2, next cf (go cf n) (.write u i v k) st = some (k (.error x), s2) := by
  refine ⟨(go cf m (.visit false e) s1).1, ?_⟩
  have he : go cf n (.eagers (eagerHits i st)) (wr i v st) = ((go cf m (.visit false e) s1).1, .error x) := by
    rw [h.eq]; show body cf _ _ _ = _
    simp only [body]
    cases hg : go cf m (.visit false e) s1 with
    | mk a b => rw [hg] at hx; dsimp only at hx; subst hx; rfl
  rw [next_write hc hi hv, he]

/-- The visit of an effect that a write to one of its own dependencies marked is a run of it. -/
theorem visit_dirty {n : Nat} {fl : Bool} {e : Nat} {st : St V} (hd : (st.effs e).dead = false) (hs : (st.effs e).status = .dirty) :
    go cf (n + 1) (.visit fl e) st = go cf n (.runE fl e) (if fl then kill false e st else st) := by
  show body cf _ _ _ = _
  simp only [body, hd, hs, Bool.false_eq_true, ite_false]

/-- The visit of an effect that a write marked through a derived is a run of it, if a derived among its dependencies has changed. -/
theorem visit_maybe {n : Nat} {fl : Bool} {e : Nat} {st s1 : St V} (hd : (st.effs e).dead = false) (hs : (st.effs e).status = .maybeDirty)
    (hc : go cf n (.check (st.effs e).deps) st = (s1, .ok (.dirty true))) (h1 : (s1.effs e).status ≠ .clean) :
    go cf (n + 1) (.visit fl e) st = go cf n (.runE fl e) (if fl then kill false e s1 else s1) := by
  show body cf _ _ _ = _
  simp only [body, hd, hs, hc, andThen, settleIf, h1, Bool.false_eq_true, ite_false]

/-- **A write that makes an eager effect run which writes a source that it did not create throws**, and the source that was written has
  its new value: the whole of reactivity.set.unsafe-mutation.eager for a write that the innermost reaction may make, to a
  source that the eager effect `e` read, with `e` the first of the eager effects that depend on the source, or any other
  of them if those before it complete. -/
theorem eager_unsafe {n m l : Nat} {u u' : Bool} {i j : Nat} {v w : V} {k k' : Except (Err V) V → Prog V} {st s1 s2 : St V} {e : Nat} {es : List Nat}
    (h : Inv st) (hc : checkMutation u i st = none) (hi : i < st.ns) (hv : cf.eqv v (st.sval i) = false)
    (he : EagersTo cf n (eagerHits i st) (wr i v st) (l + 3) (e :: es) s1) (hI : Inv s1)
    (hd : (s1.effs e).dead = false) (hs : (s1.effs e).status = .dirty) (hk : (s1.effs e).kind = .eager)
    (ha : Arrives cf l (s1.effs e).fn (beginE e s1) (m + 2) (.write u' j w k') s2) (ho : Ev.own s1.nr (.src j) ∉ s2.log)
    (hu : k' (.error .unsafeMutation) = .throw .unsafeMutation) :
    Inv (wr i v st) ∧ (wr i v st).sval i = v ∧ ∃ s3, next cf (go cf n) (.write u i v k) st = some (k (.error .unsafeMutation), s3) := by
  refine ⟨(Step.one (cf := cf) (fl := false) (.wr i v hi)).inv h, ?_, eager_throws hc hi hv he ?_⟩
  · unfold wr; rw [(noteWrite_rest i _).2.2.2.2.2.2.2.2.1]; simp [mark, put, St.emit]
  · rw [visit_dirty hd hs]
    exact (unsafe_run hI hd (.inr (by simp [fresh, hk])) (.inr hk) ha ho).2 hu

/-! ### The constructs of a template -/

theorem newEff_new (kind : EKind) (fn : Prog V) (st : St V) :
    (newEff kind fn st).effs st.ne = { kind := kind, fn := fn, parent := st.ae, status := if kind = .user then .dirty else .clean } := by
  simp [newEff]

/-- The creation of an effect that is not a `user` effect throws if its first run does. -/
theorem mkEff_throws {n : Nat} {kind : EKind} {fn : Prog V} {st : St V} {x : Err V} (hm : mayCreate st = true) (hk : kind ≠ .user)
    (h : (go cf n (.runE false st.ne) (newEff kind fn st)).2 = .error x) : (go cf (n + 1) (.mk kind fn) st).2 = .error x := by
  show (body cf _ _ _).2 = _
  simp only [body, hm, hk, Bool.not_true, Bool.false_eq_true, ite_false, h]

theorem exec_mkEff {n : Nat} {kind : EKind} {fn : Prog V} {st : St V} {x : Err V} (h : (go cf (n + 1) (.mk kind fn) st).2 = .error x) :
    (go cf (n + 2) (.exec (.mkEff kind fn (fun r => match r with | .ok _ => .ret cf.undef | .error x => .throw x))) st).2 = .error x := by
  show (body cf _ _ _).2 = _
  simp only [body, next, h, asEff]
  rfl

/-- **The mount of a construct whose expression, evaluated by a block effect, writes a source that the evaluation did not create throws**
  (reactivity.set.unsafe-mutation.block): `{#if}`, `{:else if}`, `{#each}`, `{#await}`, `{#key}`, `{@render}`,
  `<svelte:element>` and a dynamic component, for every expression; `conds_next` and `conds_head` give the points of a
  condition as points of `conds`. A later run of the same effect throws by `unsafe_run`, and the flush with it
  (`flush_throws`). -/
theorem site_unsafe {n m : Nat} {s : Site V} {i : Nat} {v : V} {k : Except (Err V) V → Prog V} {st st' : St V} (h : Inv st) (hm : mayCreate st = true)
    (hs : ∀ e, s ≠ .tag e)
    (ha : Arrives cf n (s.fn cf) (beginE st.ne (newEff .block (s.fn cf) st)) (m + 2) (.write false i v k) st')
    (ho : Ev.own st.nr (.src i) ∉ st'.log) (hk : k (.error .unsafeMutation) = .throw .unsafeMutation) :
    (go cf (n + 3) (.exec (s.mount cf false)) st).2 = .error .unsafeMutation := by
  have hkind : s.kind = .block := by cases s with | tag e => exact absurd rfl (hs e) | _ => rfl
  simp only [Site.mount, hkind, Bool.false_eq_true, ite_false]
  refine exec_mkEff (mkEff_throws hm (by decide) ?_)
  have hI : Inv (newEff .block (s.fn cf) st) := (Step.one (cf := cf) (fl := false) (.newEff _ _)).inv h
  have hn := newEff_new .block (s.fn cf) st
  exact (unsafe_run hI (by rw [hn]) (.inr (by rw [hn]; rfl)) (.inl ⟨by rw [hn], rfl⟩) (by rw [hn]; exact ha) ho).2 hk

theorem ownS_fields (s : Sig) (st : St V) : (ownS s st).ders = st.ders ∧ (ownS s st).nd = st.nd ∧ (ownS s st).effs = st.effs ∧ (ownS s st).ne = st.ne ∧
    (ownS s st).nr = st.nr ∧ (ownS s st).runs.map Run.key = st.runs.map Run.key := by
  unfold ownS; split
  · rename_i h; rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem shape_running {a b : St V} (h : Shape a b) (x : Rx) : b.runningRx x = a.runningRx x := by
  have H : ∀ a b : St V, Shape a b → b.runningRx x = true → a.runningRx x = true := by
    intro a b h hx
    obtain ⟨F, hF, e⟩ := running_iff.mp hx
    have : F.key ∈ a.runs.map Run.key := h ▸ List.mem_map_of_mem hF
    obtain ⟨G, hG, he⟩ := List.mem_map.mp this
    simp only [Run.key, Prod.mk.injEq] at he
    exact running_iff.mpr ⟨G, hG, he.2.1.trans e⟩
  exact Bool.eq_iff_iff.mpr ⟨H a b h, H b a (Eq.symm h)⟩

/-- **The mount of a construct whose expression is evaluated by a derived throws** in the same way, for every construct, also an
  expression tag (reactivity.set.unsafe-mutation.block, reactivity.set.effects-may-write). `hr`: no run of a derived that does not
  exist yet is in progress. -/
theorem memo_unsafe {n m : Nat} {s : Site V} {i : Nat} {v : V} {k : Except (Err V) V → Prog V} {st st' : St V} (h : Inv st) (hm : mayCreate st = true)
    (hr : st.runningRx (.der st.nd) = false)
    (ha : Arrives cf n (s.fn cf) (beginD st.nd (beginE st.ne (newEff s.kind (readDer st.nd) (newDer (s.fn cf) st)))) (m + 2) (.write false i v k) st')
    (ho : Ev.own (st.nr + 1) (.src i) ∉ st'.log) (hk : k (.error .unsafeMutation) = .throw .unsafeMutation) :
    (go cf (n + 8) (.exec (s.mount cf true)) st).2 = .error .unsafeMutation := by
  generalize h1 : newDer (s.fn cf) st = s1 at ha
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := ownS_fields (.der st.nd) { st with ders := fset st.ders st.nd { fn := s.fn cf, owner := st.ae }, nd := st.nd + 1 }
  have hs1 : ownS (.der st.nd) { st with ders := fset st.ders st.nd { fn := s.fn cf, owner := st.ae }, nd := st.nd + 1 } = s1 := h1
  rw [hs1] at d1 d2 d3 d4 d5 d6
  dsimp only at d1 d2 d3 d4 d5 d6
  have hsh : Shape st s1 := d6
  have hI1 : Inv s1 := by rw [← h1]; exact (Step.one (cf := cf) (fl := false) (.newDer _)).inv h
  have hku : s.kind ≠ .user := by cases s <;> (intro hh; cases hh)
  have hm1 : mayCreate s1 = true := by
    unfold mayCreate at hm ⊢
    cases hrs : st.runs with
    | nil => rw [hsh.nil hrs]
    | cons F rest =>
      obtain ⟨G, rest', g1, g2, _⟩ := hsh.cons hrs
      simp only [Run.key, Prod.mk.injEq] at g2
      rw [hrs] at hm; rw [g1]; dsimp only at hm ⊢; rw [g2.2.1, d3]; exact hm
  have hstart : go cf (n + 8) (.exec (s.mount cf true)) st = go cf (n + 7) (.exec (.mkEff s.kind (readDer st.nd)
      (fun r => match r with | .ok _ => .ret cf.undef | .error x => .throw x))) s1 := by
    rw [← h1]; show body cf (go cf (n + 7)) _ _ = _
    simp only [Site.mount, ite_true, body, next]
    rfl
  rw [hstart]
  refine exec_mkEff (n := n + 5) (mkEff_throws (n := n + 5) hm1 hku ?_)
  rw [← d4] at ha
  have hn := newEff_new s.kind (readDer st.nd) s1
  generalize h2 : newEff s.kind (readDer st.nd) s1 = s2 at ha hn
  have hI2 : Inv s2 := by rw [← h2]; exact (Step.one (cf := cf) (fl := false) (.newEff _ _)).inv hI1
  have hdead : (s2.effs s1.ne).dead = false := by rw [hn]
  have hfr : (false : Bool) = true ∨ fresh (s2.effs s1.ne) = true := .inr (by rw [hn]; rfl)
  rw [runE_eq hdead hfr, hn]
  have hI3 : Inv (beginE s1.ne s2) := beginE_inv hI2 hdead hfr
  have hd3 : (beginE s1.ne s2).ders st.nd = { fn := s.fn cf, owner := st.ae } := by
    show s2.ders st.nd = _; rw [← h2]; show s1.ders st.nd = _; rw [d1, fset_same]
  have hh3 : (beginE s1.ne s2).has (.der st.nd) = true := by
    show decide (st.nd < s2.nd) = true; rw [← h2]; show decide (st.nd < s1.nd) = true; rw [d2]; simp
  have hr3 : (beginE s1.ne s2).runningRx (.der st.nd) = false := by
    have : (beginE s1.ne s2).runningRx (.der st.nd) = s2.runningRx (.der st.nd) := by simp [St.runningRx, beginE, St.emit]
    rw [this, ← h2]; show s1.runningRx _ = false; rw [shape_running hsh]; exact hr
  have hnr : (beginE s1.ne s2).nr = st.nr + 1 := by show s2.nr + 1 = _; rw [← h2]; show s1.nr + 1 = _; rw [d5]
  generalize beginE s1.ne s2 = s3 at *
  obtain ⟨v1, v2⟩ := unsafe_eval (n := n) (m := m) hI3 hr3 (by rw [hd3]; exact ha) (by rw [hnr]; exact ho) hk
  have hget : (go cf (n + 3) (.get false (.der st.nd)) s3).2 = .error .unsafeMutation := by
    show (body cf _ _ _).2 = _
    have hup : go cf (n + 2) (.update st.nd) s3 = go cf (n + 1) (.evalD st.nd) s3 := by
      show body cf _ _ _ = _
      simp only [body, hd3, Option.isNone_none, ite_true]
    simp only [body, hh3, ite_true, hup]
    cases hq : go cf (n + 1) (.evalD st.nd) s3 with
    | mk a b =>
      rw [hq] at v1 v2; dsimp only at v1 v2; subst v1
      simp only [andThen, readVal, v2]
  have hex : (go cf (n + 4) (.exec (readDer st.nd)) s3).2 = .error .unsafeMutation := by
    show (body cf _ _ _).2 = _
    simp only [body, readDer, next, hget, asVal]
    rfl
  rw [hex]

/-- **An expression tag that its render effect evaluates itself may write**: no point of the expression is a write that throws
  `state_unsafe_mutation` (reactivity.set.effects-may-write). -/
theorem tag_passes {n m : Nat} {p q : Prog V} {u : Bool} {i : Nat} {st st' : St V} (h : Inv st)
    (ha : Arrives cf n p (beginE st.ne (newEff (Site.tag p).kind ((Site.tag p).fn cf) st)) m q st') : checkMutation u i st' = none := by
  have hI : Inv (newEff .render p st) := (Step.one (cf := cf) (fl := false) (.newEff _ _)).inv h
  have hn := newEff_new .render p st
  exact effect_passes (fl := false) hI (by rw [hn]) (.inr (by rw [hn]; rfl)) (.inr (.inr (by rw [hn]))) ha

/-! ### The way of the exception out of a flush -/

/-- An exception of a visited effect ends the traversal of a flush (`trav`), that of its `user` effects, and the flush. -/
theorem trav_throws {n : Nat} {e : Nat} {es : List Nat} {st : St V} {x : Err V} (hs : e ∈ st.sched) (h : (go cf n (.visit true e) st).2 = .error x) :
    (go cf (n + 1) (.trav (e :: es)) st).2 = .error x := by
  show (body cf _ _ _).2 = _
  have : st.sched.contains e = true := List.contains_iff_mem.mpr hs
  simp only [body, this, ite_true]
  cases hg : go cf n (.visit true e) st with
  | mk a b => rw [hg] at h; dsimp only at h; subst h; rfl

theorem trav_goes_on {n : Nat} {e : Nat} {es : List Nat} {st s1 : St V} {o : Out V} (h : (if st.sched.contains e then go cf n (.visit true e) st else (st, .ok .unit)) = (s1, .ok o)) :
    go cf (n + 1) (.trav (e :: es)) st = go cf n (.trav es) s1 := by
  show body cf _ _ _ = _
  simp only [body, h, andThen]

theorem flush_throws {n : Nat} {st : St V} {x : Err V} (hs : ((prune st).sched.isEmpty && (prune st).coll.isEmpty) = false)
    (h : (go cf n (.trav ((prune st).order.filter (fun e => decide (((prune st).effs e).kind ≠ .user)))) (prune st)).2 = .error x) :
    (go cf (n + 1) .flush st).2 = .error x ∧ ∃ l, (step cf (n + 1) .flush st).log = l ++ [.out (some x)] := by
  have hf : (go cf (n + 1) .flush st).2 = .error x := by
    show (body cf _ _ _).2 = _
    unfold prune at hs h
    simp only [body, hs, Bool.false_eq_true, ite_false]
    generalize hg : go cf n _ _ = r at h ⊢
    obtain ⟨a, b⟩ := r
    dsimp only at h; subst h; rfl
  refine ⟨hf, ?_⟩
  simp only [step]
  generalize go cf (n + 1) .flush st = r at hf
  obtain ⟨a, b⟩ := r
  dsimp only at hf; subst hf
  exact ⟨_, rfl⟩

end SvelteReactivity.Pkg07Reactivity09
