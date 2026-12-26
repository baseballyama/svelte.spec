/-
  Annex D.1, package 04-state-08: [[Sources]] is a map in every memory of a program (sec-state-proxy-records).

  * `Keyed`: the entries of [[Sources]] of every state proxy have different keys, and an array has an entry for `length`. It is the hypothesis `Uniq` of the theorems about the keys.
  * `KeyedAt`: a run keeps it. `keyed_get`, `keyed_has`, `keyed_set`, `keyed_define`, `keyed_delete`, `keyed_evalP`: so does every operation and every program, with every user function that
    does (`EnvKeyed`), as those of the executable do (`env_keyed`). `uniq_program`: so it holds after the script and in the handlers of every program of the executable.

  Clause references: sec-state-proxy-records, sec-createpropertysource, sec-createstateproxy.
-/
import SvelteReactivity.Pkg04State08Command
import SvelteReactivity.Pkg04State08More

namespace SvelteReactivity.Pkg04State08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.Pkg04State06 (Ev addSrc_at)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P}

/-- [[Sources]] of every state proxy has each key once, and an array has the key `length` (sec-state-proxy-records). -/
def Keyed (h : H P) : Prop := ∀ i r, prxAt h i = some r → Uniq r ∧ (r.isArray = true → (srcOf r.sources .length).isSome = true)

/-- A run keeps `Keyed`, whatever values its reads give. -/
def KeyedAt {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop := Keyed h → p.All (fun r => Keyed r.mem)

theorem Keyed.of_prx {h h' : H P} (hk : Keyed h) (hp : h'.prx = h.prx) : Keyed h' := fun i r hr => hk i r (by unfold prxAt at hr ⊢; rw [← hp]; exact hr)

/-! ### Steps -/

theorem ev_ret {α : Type} (a : α) : Ev KeyedAt (M.pure a : M P α) := fun _ hk => hk
theorem ev_throw {α : Type} (e : Err) : Ev KeyedAt (M.throw e : M P α) := fun _ hk => hk

theorem allBind {S α β : Type} {Q : α → Prop} {R : β → Prop} {p : Prg S α} {f : α → Prg S β} (hp : p.All Q) (hf : ∀ a, Q a → (f a).All R) : (p.bind f).All R := Prg.All.bind hf p hp

theorem at_bind {α β : Type} {m : M P α} {f : α → M P β} {h : H P} (hm : KeyedAt h (m h)) (hf : ∀ a, Ev KeyedAt (f a)) : KeyedAt h (M.bind m f h) := by
  intro hk
  unfold M.bind
  exact allBind (hm hk) (fun r hr => by cases r with | ok a h1 => exact hf a h1 hr | err e h1 => exact hr)

theorem ev_bind {α β : Type} {m : M P α} {f : α → M P β} (hm : Ev KeyedAt m) (hf : ∀ a, Ev KeyedAt (f a)) : Ev KeyedAt (M.bind m f) := fun h => at_bind (hm h) hf

theorem ev_getH : Ev KeyedAt (M.getH : M P (H P)) := fun _ hk => hk
theorem ev_getS (s : Nat) : Ev KeyedAt (M.getS s : M P (SV P)) := fun h hk => by unfold M.getS; split <;> exact fun _ => hk
theorem ev_peekS (s : Nat) : Ev KeyedAt (M.peekS s : M P (SV P)) := fun h hk _ => hk
theorem ev_setS (s : Nat) (v : SV P) : Ev KeyedAt (M.setS s v : M P Unit) := fun h hk _ => by dsimp only; split <;> exact hk
theorem ev_setSrc (s : Nat) (v : SV P) : Ev KeyedAt (setSrc E.O s v : M P Unit) := fun h hk _ => by dsimp only; split <;> exact hk
theorem ev_check (s : Nat) : Ev KeyedAt (checkMutation s : M P Unit) := fun h hk => by unfold checkMutation; repeat' split <;> try exact hk
theorem ev_objSet (i : Nat) (k : PKey) (v : XJ P) : Ev KeyedAt (objSet E i k v) := fun h hk => by unfold objSet; split <;> exact hk
theorem ev_objDel (i : Nat) (k : PKey) : Ev KeyedAt (objDel i k : M P Unit) := fun h hk => by unfold objDel; split <;> exact hk
theorem ev_alloc (o : HObj P) : Ev KeyedAt (allocObj o : M P (XJ P)) := fun h hk => hk
theorem ev_print (s : String) : Ev KeyedAt (printL s : M P Unit) := fun h hk => hk
theorem ev_verify (b : Bool) : Ev KeyedAt (verify b : M P Unit) := by unfold verify; split; exact ev_ret _; exact ev_throw _

/-- CreateStateProxy appends a proxy whose [[Sources]] is empty, or has `length` for an array (sec-createstateproxy). -/
theorem ev_proxifyO (own : H P → Bool) (v : XJ P) : Ev KeyedAt (fun h => proxifyO E (own h) v h) := by
  intro h hk
  have new : ∀ (h' : H P) (r0 : PR P), h'.prx = h.prx ++ [r0] → Uniq r0 ∧ (r0.isArray = true → (srcOf r0.sources .length).isSome = true) → Keyed h' := by
    intro h' r0 hp h0 i r hr
    unfold prxAt at hr
    rw [hp] at hr
    by_cases hi : i < h.prx.length
    · rw [List.getElem?_append_left hi] at hr; exact hk i r hr
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hr
      cases hj : i - h.prx.length with
      | zero => rw [hj] at hr; cases hr; exact h0
      | succ n => rw [hj] at hr; cases hr
  have mk : ∀ arr, (mkProxyO E (own h) v arr h).All (fun r => Keyed r.mem) := by
    intro arr
    cases arr
    · exact new _ _ rfl ⟨by simp [Uniq], fun h => (by cases h)⟩
    · exact new _ _ rfl ⟨by simp [Uniq], fun _ => by simp [srcOf]⟩
  unfold proxifyO
  split
  · exact hk
  · dsimp only
    split
    · exact mk _
    · exact mk _
    · exact hk

/-- CreatePropertySource for a key that has no source. -/
theorem at_create {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} (hs : srcOf r.sources k = none) (v : SV P) : KeyedAt h (createProp i k v h) := by
  intro hk
  obtain ⟨h', e, m⟩ := createProp_made k v hr
  rw [e]
  intro j r' hr'
  have hr' : prxAt h' j = some r' := hr'
  by_cases hj : j = i
  · subst hj
    rw [m.rec_] at hr'; cases hr'
    obtain ⟨a, b⟩ := hk _ _ hr
    refine ⟨by have := a.add k h.nsrc; rw [addKey_none hs] at this; exact this, fun h1 => ?_⟩
    have := b h1
    cases hq : srcOf r.sources .length with
    | none => rw [hq] at this; cases this
    | some x => rw [Pkg04State06.srcOf_append_some _ _ _ _ _ hq]; rfl
  · rw [m.others j hj] at hr'; exact hk j r' hr'

/-- User functions that keep it. -/
structure EnvKeyed (E : Env P) : Prop where
  fns : ∀ f t args, Ev KeyedAt (E.fns f t args)
  toPrim : ∀ v, Ev KeyedAt (E.toPrim v)

/-- Closes the claim for an operation that is built from the steps. -/
syntax "keyed" : tactic
macro_rules
  | `(tactic| keyed) => `(tactic| repeat' (first
      | exact ev_ret _ | exact ev_throw _ | exact ev_getH | exact ev_getS _ | exact ev_peekS _ | exact ev_setS _ _ | exact ev_setSrc _ _ | exact ev_check _
      | exact ev_objSet _ _ _ | exact ev_objDel _ _ | exact ev_alloc _ | exact ev_print _ | exact ev_verify _
      | with_reducible assumption
      | solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*]
      | (with_reducible refine ev_bind ?_ (fun _ => ?_))
      | split))

/-! ### The internal methods -/

theorem ev_bump (r : PR P) : Ev KeyedAt (bumpVersion r : M P Unit) := ev_bind (ev_peekS _) (fun _ => ev_setS _ _)
theorem ev_extend (r : PR P) (k : PKey) : Ev KeyedAt (extendLen E r k) := by
  unfold extendLen
  simp only [M.bind_eq, M.pure_eq]
  keyed

theorem ev_grow (i : Nat) (k : PKey) : Ev KeyedAt (grow E i k) := by
  have := ev_extend (E := E); have := ev_bump (P := P)
  unfold grow
  keyed

section env
variable (hE : EnvKeyed E)
include hE

theorem ev_tGet (t : XJ P) (k : PKey) (recv : XJ P) : Ev KeyedAt (tGet E t k recv) := by
  intro h
  have hc : ∀ d : Option (Desc P), Ev KeyedAt (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact ev_ret _
    · exact ev_ret _
    · exact ev_ret _
    · exact hE.fns _ _ _
  simp only [tGet]
  split
  · exact hc _ h
  · exact hc _ h

/-- Step 4.a of sec-stateproxyget and of sec-stateproxyhas: no function of the program runs between the test for a source and its creation. -/
theorem at_first {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} (hs : srcOf r.sources k = none) (hq : tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true)
    {α : Type} {f : Nat → M P α} (hf : ∀ s, Ev KeyedAt (f s)) :
    KeyedAt h (M.bind (M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init => createProp i k init)) f h) := by
  refine at_bind ?_ hf
  by_cases hh : tHas E h.objs r.target k = true
  · obtain ⟨v, e, c, hd⟩ := tracked_data (hq.resolve_left (by rw [hh]; exact Bool.noConfusion))
    obtain ⟨pv, h1, e1, ht⟩ := proxifyO_took (E := E) (ownAs h r.born) v h
    have e2 : M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init => createProp i k init) h = createProp i k (.js pv) h1 := by
      have hg : tGet E r.target k r.target h = .ret (.ok v h) := by simp only [tGet, hd]; rfl
      simp only [initial, hh, ite_true, M.bind_eq, M.pure_eq, M.bind, hg, Prg.bind, e1, M.pure]
      rfl
    intro hk
    have hk1 : Keyed h1 := by
      have := ev_proxifyO (E := E) (fun h => ownAs h r.born) v h hk
      dsimp only at this
      rw [e1] at this; exact this
    rw [e2]
    exact at_create (ht.prx i r hr) hs _ hk1
  · have hh' : tHas E h.objs r.target k = false := by simpa using hh
    rw [hh']
    exact at_create hr hs _

theorem ev_pget (i : Nat) (k : PKey) : Ev KeyedAt (pget E i k) := by
  intro h
  unfold pget
  split
  · exact ev_ret _ h
  · rename_i r hr
    dsimp only
    split
    · exact ev_bind (ev_getS _) (fun _ => ev_ret _) h
    · rename_i hs
      split
      · rename_i hq
        rw [← bind_assoc]
        refine at_first hE hr hs ?_ (fun _ => ev_bind (ev_getS _) (fun _ => ev_ret _))
        cases hh : tHas E h.objs r.target k
        · exact .inl rfl
        · rw [hh] at hq; exact .inr (by simpa using hq)
      · exact ev_tGet hE _ _ _ h

theorem ev_phas (i : Nat) (k : PKey) : Ev KeyedAt (phas E i k) := by
  intro h
  unfold phas
  split
  · exact ev_ret _ h
  · rename_i r hr
    dsimp only
    cases hs : srcOf r.sources k with
    | some s =>
      simp only [Option.isSome_some, Bool.true_or, ite_true]
      exact ev_bind (ev_bind (ev_peekS _) (fun _ => ev_ret _)) (fun _ => ev_bind (ev_ret _) (fun _ => ev_bind (ev_getS _) (fun _ => ev_ret _))) h
    | none =>
      simp only [Option.isSome_none, Bool.false_or]
      show KeyedAt h ((if (inReaction h && (!(tHas E h.objs r.target k) || tracked E h.objs r.target k)) = true then _ else _) : Prg _ _)
      split
      · rename_i hq
        refine at_first hE hr hs ?_ (fun _ => ev_bind (ev_getS _) (fun _ => ev_ret _))
        cases hh : tHas E h.objs r.target k
        · exact .inl rfl
        · rw [hh] at hq; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq; exact .inr hq.2
      · exact ev_ret _ h

theorem ev_descOf (r : PR P) (k : PKey) (d : Option (Desc P)) : Ev KeyedAt (descOf r k d) := by unfold descOf; keyed

theorem ev_gopX (fz : Bool) (i : Nat) (k : PKey) : Ev KeyedAt (gopX E fz i k) := by
  have := ev_phas hE i k; have := ev_descOf hE
  unfold gopX; keyed

omit hE in
theorem ev_keysX (fz : Bool) (i : Nat) : Ev KeyedAt (keysX E fz i) := by
  have h1 : ∀ (r : PR P) (h : H P) ks, Ev KeyedAt (presentKeys r h ks) := by
    intro r h ks
    induction ks with
    | nil => exact ev_ret _
    | cons k ks ih => unfold presentKeys; simp only [M.bind_eq, M.pure_eq]; keyed
  have h2 : ∀ (h : H P) t l, Ev KeyedAt (addedKeys E h t l) := by
    intro h t l
    induction l with
    | nil => exact ev_ret _
    | cons a l ih => obtain ⟨k, s⟩ := a; unfold addedKeys; simp only [M.bind_eq, M.pure_eq]; keyed
  intro h
  unfold keysX
  split
  · exact ev_ret _ h
  · refine (?_ : Ev KeyedAt _) h
    keyed

theorem ev_toLen (v : XJ P) : Ev KeyedAt (toLen E v) := by
  have := hE.toPrim
  unfold toLen
  simp only [M.bind_eq, M.pure_eq]
  keyed

omit hE in
theorem ev_truncOne (i n : Nat) : Ev KeyedAt (truncOne E i n) := by
  intro h
  unfold truncOne
  split
  · exact ev_ret _ h
  · rename_i r hr
    split
    · refine (?_ : Ev KeyedAt _) h; keyed
    · rename_i hs
      split
      · exact at_bind (at_create hr hs _) (fun _ => ev_ret _)
      · exact ev_ret _ h

omit hE in
theorem ev_truncate (i : Nat) : ∀ ns, Ev KeyedAt (truncate E i ns)
  | [] => ev_ret _
  | n :: ns => by
    have := ev_truncOne (E := E) i n; have := ev_truncate i ns
    unfold truncate
    simp only [M.bind_eq, M.pure_eq]
    keyed

theorem ev_callSetter (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (os : List (HObj P)) : Ev KeyedAt (callSetter E i r k v os) := by
  have := hE.fns
  unfold callSetter; keyed

omit hE in
theorem ev_put (s : Nat) {c : M P (XJ P)} (hc : Ev KeyedAt c) : Ev KeyedAt (put E s c) := ev_bind hc (fun _ => ev_setSrc _ _)

omit hE in
theorem ev_storeOld (s : Nat) {c : M P (XJ P)} (hc : Ev KeyedAt c) : Ev KeyedAt (storeOld E s c) :=
  ev_bind (ev_peekS _) (fun _ => ev_bind (ev_put _ hc) (fun _ => ev_ret _))

omit hE in
theorem at_storeNew {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} (hs : srcOf r.sources k = none) (v : XJ P) : KeyedAt h (storeNew E i k v h) :=
  at_bind (at_create hr hs _) (fun _ => ev_put _ (ev_proxifyO (fun h => inReaction h) v))

/-- Steps 6 to 11 of sec-stateproxyset: the record `r` is that of the memory, or the property has a source. -/
theorem at_setTail {h : H P} {i : Nat} {r : PR P} (k : PKey) (hr : prxAt h i = some r ∨ (srcOf r.sources k).isSome = true) (v : XJ P) (has0 : Bool) : KeyedAt h (setTail E i r k v has0 h) := by
  unfold setTail
  refine at_bind ?_ (fun has => ev_bind ev_getH (fun h1 => ev_bind (ev_callSetter hE i r k v h1.objs) (fun _ => ?_)))
  · cases hs : srcOf r.sources k with
    | none =>
      dsimp only
      have hr : prxAt h i = some r := hr.resolve_right (by rw [hs]; exact Bool.noConfusion)
      show KeyedAt h ((if _ then _ else _ : M P Bool) h)
      split
      · exact at_bind (at_storeNew hr hs v) (fun _ => ev_ret _)
      · exact ev_ret _ h
    | some s => exact ev_storeOld s (ev_proxifyO (fun h => ownAs h r.born) v) h
  · split
    · exact ev_ret _
    · exact ev_grow _ _

theorem ev_setY (i : Nat) (k : PKey) (v : XJ P) : Ev KeyedAt (setY E i k v) := by
  intro h hk
  unfold setY
  split
  · exact hk
  · rename_i r hr
    have hcm : checkMutation r.version h = .ret (.ok () h) ∨ checkMutation r.version h = .ret (.err (.rt "state_unsafe_mutation") h) := checkMutation_cases _ _
    rcases hcm with e | e
    · unfold M.bind
      rw [e]
      show Prg.All _ ((if _ then _ else _ : M P Unit) h)
      split
      · rename_i hq
        refine at_bind (ev_toLen hE v h) (fun n => ev_bind ?_ (fun _ h1 => at_setTail hE _ (.inr (by rw [hq.2]; exact (hk i r hr).2 hq.1)) _ _)) hk
        have h1 := ev_truncate (E := E) i; have h2 := ev_bump r
        unfold cut
        refine ev_bind ?_ (fun _ => ev_bind (h1 _) (fun _ => ?_))
        · split; exact ev_peekS _; exact ev_ret _
        · split; exact h2; exact ev_ret _
      · exact at_setTail hE k (.inl hr) v _ hk
    · unfold M.bind
      rw [e]
      exact hk

theorem ev_setValY (o : XJ P) (k : PKey) (v : XJ P) : Ev KeyedAt (setValY E o k v) := by
  have := ev_setY hE
  unfold setValY proxySetY
  keyed

theorem ev_defineY (i : Nat) (k : PKey) (d : DIn P) : Ev KeyedAt (defineY E i k d) := by
  intro h hk
  unfold defineY
  split
  · exact hk
  · rename_i r hr
    split
    · exact hk
    · refine at_bind ?_ (fun _ => ev_bind ev_getH (fun _ => ev_verify _)) hk
      split
      · exact ev_setY hE _ _ _ h
      · unfold defineTail
        intro hk
        rcases checkMutation_cases r.version h with e | e
        · unfold M.bind
          rw [show checkMutation r.version h = _ from e]
          show Prg.All _ (M.bind _ _ h)
          refine at_bind (m := match srcOf r.sources k with
              | none => M.bind (storeNew E i k (d.value.getD .undef)) (fun _ => M.pure (tGop E h.objs r.target k).isSome)
              | some s => storeOld E s (proxify E (d.value.getD .undef))) (f := fun has => if has then M.pure () else grow E i k) ?_ (fun has => ?_) hk
          · cases hs : srcOf r.sources k with
            | none => exact at_bind (at_storeNew hr hs _) (fun _ => ev_ret _)
            | some s => exact ev_storeOld s (ev_proxifyO (fun h => inReaction h) _) h
          · split
            · exact ev_ret _
            · exact ev_grow _ _
        · unfold M.bind
          rw [e]
          exact hk

omit hE in
theorem ev_pdelete (i : Nat) (k : PKey) : Ev KeyedAt (pdelete E i k) := by
  intro h hk
  cases hr : prxAt h i with
  | none => unfold pdelete; rw [hr]; exact hk
  | some r =>
    rw [pdelete_eq hr]
    rcases checkMutation_cases r.version h with e | e
    · unfold M.bind
      rw [show checkMutation r.version h = _ from e]
      show Prg.All _ (M.bind (delTail E i r k) _ h)
      refine at_bind ?_ (fun _ => ev_bind ev_getH (fun _ => ev_verify _)) hk
      unfold delTail
      cases hs : srcOf r.sources k with
      | none =>
        show KeyedAt h ((if _ then _ else _ : M P Unit) h)
        split
        · exact at_bind (at_create hr hs _) (fun _ => ev_bump _)
        · exact ev_ret _ h
      | some s => exact ev_bind (ev_setS _ _) (fun _ => ev_bump _) h
    · unfold M.bind
      rw [e]
      exact hk

theorem ev_freezeY (i : Nat) : Ev KeyedAt (freezeY E i) := by
  have h1 : ∀ ks, Ev KeyedAt (freezeKeys E i ks) := by
    intro ks
    induction ks with
    | nil => exact ev_ret _
    | cons k ks ih =>
      have := ev_gopX hE true i k; have := ev_defineY hE i k
      unfold freezeKeys
      keyed
  exact ev_bind (ev_keysX _ _) h1

/-! ### Values and programs -/

theorem ev_vGet (v : XJ P) (k : PKey) : Ev KeyedAt (vGet E v k) := by
  have := ev_pget hE; have := ev_tGet hE
  have h0 : Ev KeyedAt (pure .undef : M P (XJ P)) := ev_ret _
  unfold vGet
  keyed

theorem ev_vHas (v : XJ P) (k : PKey) : Ev KeyedAt (vHas E v k) := by
  intro h
  unfold vHas
  split
  · exact ev_phas hE _ _ h
  · exact ev_ret _ h

theorem ev_vGop (v : XJ P) (k : PKey) : Ev KeyedAt (vGop E v k) := by
  intro h
  unfold vGop
  split
  · rw [pgop_eq]; exact ev_gopX hE _ _ _ h
  · exact ev_ret _ h

omit hE in
theorem ev_vOwnKeys (v : XJ P) : Ev KeyedAt (vOwnKeys E v) := by
  intro h
  unfold vOwnKeys
  split
  · rw [pownKeys_eq]; exact ev_keysX _ _ h
  · exact ev_ret _ h

theorem ev_vKeys (v : XJ P) : Ev KeyedAt (vKeys E v) := by
  have h1 : ∀ ks, Ev KeyedAt (vKeys.go E v ks) := by
    intro ks
    induction ks with
    | nil => exact ev_ret _
    | cons k ks ih =>
      have := ev_vGop hE v k
      unfold vKeys.go
      simp only [M.bind_eq, M.pure_eq]
      keyed
  exact ev_bind (ev_vOwnKeys _) h1

omit hE in
theorem ev_delVal (o : XJ P) (k : PKey) : Ev KeyedAt (delVal E o k) := by
  have := ev_pdelete (E := E)
  unfold delVal
  keyed

omit hE in
theorem ev_untrack {α : Type} {m : M P α} (hm : Ev KeyedAt m) : Ev KeyedAt (StateExt.untrack m) := by
  intro h hk
  unfold StateExt.untrack
  exact allBind (hm _ (hk.of_prx rfl)) (fun r hr => by cases r <;> exact Keyed.of_prx hr rfl)

/-- The evaluation of an expression keeps `Keyed`. -/
theorem keyed_evalE (J : Js P) (ρ : Env' P) : ∀ e : Ex P, Ev KeyedAt (evalE E J ρ e)
  | .prim _ | .undef | .host _ | .var _ => ev_ret _
  | .obj _ => ev_alloc _
  | .fld o k e => ev_bind (keyed_evalE J ρ o) (fun _ => ev_bind (keyed_evalE J ρ e) (fun _ => by split <;> keyed))
  | .get o k => ev_bind (keyed_evalE J ρ o) (fun _ => ev_vGet hE _ _)
  | .has o k => ev_bind (keyed_evalE J ρ o) (fun _ => ev_bind (ev_vHas hE _ _) (fun _ => ev_ret _))
  | .same a b => ev_bind (keyed_evalE J ρ a) (fun _ => ev_bind (keyed_evalE J ρ b) (fun _ => ev_ret _))
  | .asg o k e => ev_bind (keyed_evalE J ρ o) (fun _ => ev_bind (keyed_evalE J ρ e) (fun _ => ev_bind (ev_setValY hE _ _ _) (fun _ => ev_ret _)))
  | .del o k => ev_bind (keyed_evalE J ρ o) (fun _ => ev_bind (ev_delVal _ _) (fun _ => ev_ret _))
  | .untrack e => ev_untrack (keyed_evalE J ρ e)

theorem keyed_evalO (J : Js P) (ρ : Env' P) : ∀ e : Option (Ex P), Ev KeyedAt (evalO E J ρ e)
  | none => ev_ret _
  | some e => ev_bind (keyed_evalE hE J ρ e) (fun _ => ev_ret _)

omit hE in
theorem ev_onProxy (w : XJ P) {f : Nat → M P Unit} (hf : ∀ i, Ev KeyedAt (f i)) : Ev KeyedAt (onProxy E w f) := by
  unfold onProxy; split; exact hf _; exact ev_throw _

theorem keyed_evalS (J : Js P) (ρ : Env' P) : ∀ s : Sm P, Ev KeyedAt (evalS E J ρ s)
  | .run e => ev_bind (keyed_evalE hE J ρ e) (fun _ => ev_ret _)
  | .const x e => ev_bind (keyed_evalE hE J ρ e) (fun _ => ev_ret _)
  | .state x e => ev_bind (keyed_evalE hE J ρ e) (fun v => ev_bind (ev_proxifyO (fun h => inReaction h) v) (fun _ => ev_ret _))
  | .print e => ev_bind (keyed_evalE hE J ρ e) (fun _ => ev_bind (ev_print _) (fun _ => ev_ret _))
  | .keys own o => ev_bind (keyed_evalE hE J ρ o) (fun _ => ev_bind (by split; exact ev_vOwnKeys _; exact ev_vKeys hE _) (fun _ => ev_bind (ev_print _) (fun _ => ev_ret _)))
  | .desc o k => ev_bind (keyed_evalE hE J ρ o) (fun _ => ev_bind (ev_vGop hE _ _) (fun _ => ev_bind (ev_print _) (fun _ => ev_ret _)))
  | .define o k v w e c a => ev_bind (keyed_evalE hE J ρ o) (fun _ => ev_bind (keyed_evalO hE J ρ v) (fun _ => ev_bind (ev_onProxy _ (fun _ => ev_defineY hE _ _ _)) (fun _ => ev_ret _)))
  | .freeze o => ev_bind (keyed_evalE hE J ρ o) (fun _ => ev_bind (ev_onProxy _ (fun _ => ev_freezeY hE _)) (fun _ => ev_ret _))
  | .attempt s => fun h hk => allBind (keyed_evalS J ρ s h hk) (fun r hr => by
      cases r with
      | ok a h1 => exact hr
      | err x h1 => exact ev_bind (ev_print _) (fun _ => ev_ret _) h1 hr)

/-- **Every program keeps `Keyed`** (sec-state-proxy-records). -/
theorem keyed_evalP (J : Js P) : ∀ (ss : List (Sm P)) (ρ : Env' P), Ev KeyedAt (evalP E J ss ρ)
  | [], _ => ev_ret _
  | s :: ss, ρ => ev_bind (keyed_evalS hE J ρ s) (fun ρ' => keyed_evalP J ss ρ')

end env

/-! ### The executable -/

open SvelteReactivity.StateExt.Cmd (XP ObjD FnD)

/-- The user functions of the executable keep it, at every call depth. -/
theorem env_keyed (objs : List ObjD) (fns : List FnD) : ∀ n, EnvKeyed (Cmd.envN objs fns n)
  | 0 => ⟨fun _ _ _ => ev_ret _, fun _ => ev_throw _⟩
  | n + 1 => by
    have ih := env_keyed objs fns n
    refine ⟨fun f t args => ?_, fun _ => ev_throw _⟩
    show Ev KeyedAt (match fns[f]? with
      | some (.getKey k) => vGet (Cmd.envN objs fns n) t k
      | some (.setKey k) => M.bind (setValY (Cmd.envN objs fns n) t k (args.headD .undef)) (fun _ => M.pure .undef)
      | some (.ret v) => M.pure (StateExt.Cmd.valOf v)
      | some (.logRet l v) => M.bind (StateExt.Cmd.logLine (Lean.Json.compress (.str l))) (fun _ => M.pure v)
      | none => M.pure .undef)
    split
    · exact ev_vGet ih _ _
    · exact ev_bind (ev_setValY ih _ _ _) (fun _ => ev_ret _)
    · exact ev_ret _
    · exact ev_bind (fun h hk => hk) (fun _ => ev_ret _)
    · exact ev_ret _

/-- **[[Sources]] has each key once after every program of the executable** (sec-state-proxy-records), for every sequence of values that its reads give: the hypothesis `Uniq` of the theorems
  about the keys. The program is the script; `keyed_evalP` is the same for a handler or an effect from any later memory. -/
theorem uniq_program (objs : List ObjD) (fns : List FnD) (n : Nat) (ss : List (Sm XP)) (ρ : Env' XP) :
    (evalP (Cmd.envN objs fns n) Cmd.J ss ρ Cmd.h0).All (fun res => ∀ i r, prxAt res.mem i = some r → Uniq r) :=
  Prg.All.imp (Q := fun res : Res XP (Env' XP) => Keyed res.mem) (R := fun res => ∀ i r, prxAt res.mem i = some r → Uniq r) (fun _ hk i r hr => (hk i r hr).1) _ (keyed_evalP (env_keyed objs fns n) Cmd.J ss ρ Cmd.h0 (fun i r hr => by simp [prxAt, Cmd.h0] at hr))

end SvelteReactivity.Pkg04State08
