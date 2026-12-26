/-
  Annex D.6 (SvelteRender), work package 11-bindings-06: what each part of the machine of
  `SvelteRender/Pkg11Bindings06Page.lean` leaves unchanged for one `select`, and the induction principles for the setups, a flush, the
  microtasks and a run.

  * `Laws`, `NewLaws`: the facts about an environment that the theorems suppose; the executable satisfies them
    (`Pkg11Bindings06Examples.lean`).
  * `Keep`: the frame of a `select`: its state, its pending microtasks, and what its effect reads.
  * `flush_inv`, `drain_inv`, `setups_inv`, `run_inv`: induction.
  * `flush_done`: after a flush without error no effect is scheduled.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-06.
-/
import SvelteRender.Pkg11Bindings06Marks

namespace SvelteRender.Pkg11Bindings06

open SvelteRender.BindEvents
open SvelteRender.Pkg11Bindings05 (JsOps Host Store Env Page El Ctl Kind Edit Err upd setEl setChecked toBound setVar)

variable {V : Type}

/-! ## Laws -/

/-- The bindings of a page of forms: a `select` has the kind `plain` in the environment of the inputs, no element has a
    content binding (those are not controls of a form), and the options of a `select` have keys of their own; and the facts of
    ECMA-262 about the operations: undefined is nullish and strictly equal only to itself, a value is the same as itself, an
    array is not nullish, and two strictly equal values are both nullish or not, both arrays or not, and include the same
    values. -/
structure Laws (E : FEnv V) : Prop where
  plain : ∀ i c, E.sel i = some c → (E.base.ctl i).kind = .plain
  noContent : ∀ i q, (E.base.ctl i).kind ≠ .content q
  keyed : ∀ i c, E.sel i = some c → Keyed c
  undef_nullish : ∀ v, E.isUndef v = true → E.base.J.nullish v = true
  undef_only : ∀ v w, E.isUndef v = true → E.base.J.strictEq w v = true → w = v
  same_refl : ∀ v, E.base.J.same v v = true
  arr_nullish : ∀ v, E.isArr v = true → E.base.J.nullish v = false
  cong_nullish : ∀ a b, E.base.J.strictEq a b = true → E.base.J.nullish a = E.base.J.nullish b
  cong_arr : ∀ a b, E.base.J.strictEq a b = true → E.isArr a = E.isArr b
  cong_includes : ∀ a b x, E.base.J.strictEq a b = true → E.base.J.includes a x = E.base.J.includes b x

/-- A value is none of the arrays and FileLists that the bindings create as their `k`-th object or later (a FileList also not one
    of them with files in it). -/
def Older (E : FEnv V) (k : Nat) (v : V) : Prop :=
  ∀ j, k ≤ j → (∀ l, v ≠ E.newArr j l) ∧ ∀ mk, E.newFiles = some mk → E.emptied v ≠ mk j

/-- The objects that the bindings create are new: a new array or FileList is strictly equal only to itself, a
    new FileList is empty (emptying it gives the same), two objects created at different
    times differ, and no primitive value, group value or value of the template is one that is created later. -/
structure NewLaws (E : FEnv V) : Prop where
  only : ∀ k l v, E.base.J.strictEq (E.newArr k l) v = true → v = E.newArr k l
  isArr : ∀ k l, E.isArr (E.newArr k l) = true
  arr_inj : ∀ j k l l', E.newArr j l = E.newArr k l' → j = k
  files_only : ∀ mk, E.newFiles = some mk → ∀ k v, E.base.J.strictEq (mk k) v = true → v = mk k
  files_empty : ∀ mk, E.newFiles = some mk → ∀ k, E.emptied (mk k) = mk k
  files_inj : ∀ mk, E.newFiles = some mk → ∀ j k, mk j = mk k → j = k
  arr_files : ∀ mk, E.newFiles = some mk → ∀ j k l, E.emptied (E.newArr j l) ≠ mk k
  str : ∀ s, Older E 0 (E.base.J.str s)
  bool : ∀ c, Older E 0 (E.base.J.bool c)
  null : Older E 0 E.base.J.null
  num : ∀ s, Older E 0 (E.base.J.toNumber s)
  emptied : ∀ k v, Older E k v → Older E k (E.emptied v)
  group : ∀ i g box v, (E.base.ctl i).kind = .group g box v → Older E 0 v
  opts : ∀ i c σ k, E.sel i = some c → (∀ b, Older E k (σ b)) → ∀ kt ∈ c.opts σ, ∀ v, kt.2.mem = some v → Older E k v

theorem Older.mono {E : FEnv V} {j k : Nat} {v : V} (h : Older E j v) (hk : j ≤ k) : Older E k v :=
  fun i hi => h i (Nat.le_trans hk hi)

theorem newArr_older {E : FEnv V} (N : NewLaws E) (k : Nat) (l : List V) : Older E (k + 1) (E.newArr k l) := by
  refine fun j hj => ⟨fun l' h => ?_, fun mk hm => N.arr_files mk hm k j l⟩
  have := N.arr_inj _ _ _ _ h; omega

theorem newFiles_older {E : FEnv V} (N : NewLaws E) {mk : Nat → V} (h : E.newFiles = some mk) (k : Nat) : Older E (k + 1) (mk k) := by
  refine fun j hj => ⟨fun l h' => N.arr_files mk h j k l (h' ▸ N.files_empty mk h k), fun mk' hm h' => ?_⟩
  rw [h] at hm; cases hm
  rw [N.files_empty mk h] at h'
  have := N.files_inj mk h _ _ h'; omega

/-- A new array is not strictly equal to a value that exists. -/
theorem new_ne {E : FEnv V} (N : NewLaws E) {k : Nat} {v : V} (h : Older E k v) (l : List V) :
    E.base.J.strictEq (E.newArr k l) v = false := by
  cases hs : E.base.J.strictEq (E.newArr k l) v with
  | false => rfl
  | true => exact absurd (N.only k l v hs) ((h k (Nat.le_refl _)).1 l)

/-- After [[Set]] of `w` a variable has a value that is `w` or strictly equal to it (state.equality.strict). -/
def Is (J : JsOps V) (w v : V) : Prop := v = w ∨ J.strictEq w v = true

/-! ## The frame of a select -/

/-- What the effect of the control `i` reads is unchanged as long as it is not scheduled, and what the contents show as long as they
    are not stale. -/
structure BKeep (E : Env V) (i : Nat) (p q : Page V) : Prop where
  stale : q.stale = false → p.stale = false ∧ q.vars = p.vars
  dirty : q.dirty i = false → p.dirty i = false ∧ q.vars (E.ctl i).var = p.vars (E.ctl i).var

theorem BKeep.refl (E : Env V) (i : Nat) (p : Page V) : BKeep E i p p := ⟨fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩

theorem BKeep.trans {E : Env V} {i : Nat} {p q r : Page V} (h1 : BKeep E i p q) (h2 : BKeep E i q r) : BKeep E i p r := by
  constructor
  · intro h; obtain ⟨a, b⟩ := h2.stale h; obtain ⟨c, d⟩ := h1.stale a; exact ⟨c, b.trans d⟩
  · intro h; obtain ⟨a, b⟩ := h2.dirty h; obtain ⟨c, d⟩ := h1.dirty a; exact ⟨c, b.trans d⟩

theorem BKeep.same {E : Env V} {i : Nat} {p q : Page V} (h1 : q.vars = p.vars) (h2 : q.dirty i = p.dirty i) (h3 : q.stale = p.stale) :
    BKeep E i p q := by
  constructor
  · intro h; exact ⟨h3 ▸ h, h1⟩
  · intro h; exact ⟨h2 ▸ h, by rw [h1]⟩

theorem setVar_stale (E : Env V) (b : Nat) (v : V) (p : Page V) (h : (setVar E b v p).stale = false) :
    p.stale = false ∧ (setVar E b v p).vars = p.vars := by
  unfold setVar at h ⊢; split
  · rename_i hc; rw [ite_eq_left hc] at h; exact ⟨h, rfl⟩
  · rename_i hc; rw [ite_eq_right hc] at h; cases h

theorem BKeep.setVar (E : Env V) {i : Nat} (hi : i < E.n) (b : Nat) (v : V) (p : Page V) : BKeep E i p (setVar E b v p) :=
  ⟨setVar_stale E b v p, Pkg11Bindings05.setVar_clean E b v p i hi⟩

theorem BKeep.effect {E : Env V} (hc : ∀ i q, (E.ctl i).kind ≠ .content q) (i j : Nat) (hj : i ≠ j) (h : Bool) (p : Page V) :
    BKeep E i p (Pkg11Bindings05.runEffect E h j p) := by
  unfold Pkg11Bindings05.runEffect
  obtain ⟨h1, h2, h3, _⟩ := Pkg11Bindings05.effect_vars_kind E h j { p with dirty := upd p.dirty j false } (hc j)
  exact .same h1 (by rw [h2]; simp [hj]) h3

theorem setupPre_client (E : Env V) (i : Nat) (p : Page V) : Pkg11Bindings05.setupPre E false i p = p ∨
    ∃ w, Pkg11Bindings05.setupValue E false i p = some w ∧ Pkg11Bindings05.setupPre E false i p = setVar E (E.ctl i).var w p := by
  unfold Pkg11Bindings05.setupPre
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  cases h : Pkg11Bindings05.setupValue E false i p with
  | none => exact .inl rfl
  | some w => exact .inr ⟨w, rfl, rfl⟩

theorem BKeep.setup {E : Env V} (hc : ∀ i q, (E.ctl i).kind ≠ .content q) {i : Nat} (hi : i < E.n) (j : Nat) (hj : i ≠ j) (p : Page V)
    (he : p.error = none) : BKeep E i p (Pkg11Bindings05.setup E false j p) := by
  rw [Pkg11Bindings05.setup_eq E false j p he]
  refine .trans ?_ (.effect hc i j hj false _)
  rcases setupPre_client E j p with h | ⟨w, _, h⟩ <;> rw [h]
  · exact .refl E i p
  · exact .setVar E hi _ _ _

theorem BKeep.listener {E : Env V} {i : Nat} (hi : i < E.n) (j : Nat) (p : Page V) : BKeep E i p (Pkg11Bindings05.listener E j p) := by
  unfold Pkg11Bindings05.listener; dsimp only
  split
  · split
    · exact .same rfl rfl rfl
    · exact (BKeep.setVar E hi _ _ p).trans (.same rfl rfl rfl)
  · exact .setVar E hi _ _ p
  · exact .setVar E hi _ _ p
  · split <;> exact .setVar E hi _ _ p
  · exact .setVar E hi _ _ p
  · exact .refl E i p

/-- Edits, the reset algorithm of the host and resynchronisations change only elements and errors. -/
structure SameVars (p q : Page V) : Prop where
  vars : q.vars = p.vars
  dirty : q.dirty = p.dirty
  stale : q.stale = p.stale
  sets : q.sets = p.sets

theorem SameVars.refl (p : Page V) : SameVars p p := ⟨rfl, rfl, rfl, rfl⟩
theorem SameVars.trans {p q r : Page V} (h1 : SameVars p q) (h2 : SameVars q r) : SameVars p r :=
  ⟨h2.vars.trans h1.vars, h2.dirty.trans h1.dirty, h2.stale.trans h1.stale, h2.sets.trans h1.sets⟩
theorem SameVars.keep {p q : Page V} (h : SameVars p q) (E : Env V) (i : Nat) : BKeep E i p q :=
  .same h.vars (by rw [h.dirty]) h.stale

theorem sameVars_edit (H : Host V) (i : Nat) (p : Page V) (x : Edit V) : SameVars p (Pkg11Bindings05.edit H i p x) := by
  cases x <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem sameVars_foldl {α : Type} (f : Page V → α → Page V) (h : ∀ p a, SameVars p (f p a)) (l : List α) (p : Page V) :
    SameVars p (l.foldl f p) := by
  induction l generalizing p with
  | nil => exact .refl p
  | cons a l ih => exact (h p a).trans (ih _)

theorem sameVars_resync (E : Env V) (r : Nat × V) (p : Page V) : SameVars p (Pkg11Bindings05.runResync E r p) := by
  unfold Pkg11Bindings05.runResync; dsimp only
  split
  · exact .refl p
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem sameVars_resetEl (E : FEnv V) (i : Nat) (p : Page V) : SameVars p (resetEl E i p) := ⟨rfl, rfl, rfl, rfl⟩

/-- **The frame of the `select` `i`**: its state is the same, its microtasks are still queued and no reset of its form was added,
    and what its effect reads has changed only if the effect is scheduled. -/
structure Keep (E : FEnv V) (i : Nat) (p q : FPage V) : Prop where
  sels : q.sels i = p.sels i
  base : BKeep E.base i p.base q.base
  obs : .observe i ∈ p.pend → .observe i ∈ q.pend
  hand : ∀ k, E.form i = some k → (.handlers k ∈ p.pend ↔ .handlers k ∈ q.pend)

theorem Keep.refl (E : FEnv V) (i : Nat) (p : FPage V) : Keep E i p p := ⟨rfl, .refl _ _ _, id, fun _ _ => .rfl⟩

theorem Keep.trans {E : FEnv V} {i : Nat} {p q r : FPage V} (h1 : Keep E i p q) (h2 : Keep E i q r) : Keep E i p r :=
  ⟨h2.sels.trans h1.sels, h1.base.trans h2.base, h2.obs ∘ h1.obs, fun k hk => (h1.hand k hk).trans (h2.hand k hk)⟩

/-- A step that changes only the page of the inputs. -/
theorem Keep.ofBase {E : FEnv V} {i : Nat} {p q : FPage V} (h : BKeep E.base i p.base q.base) (hs : q.sels = p.sels)
    (hp : q.pend = p.pend) : Keep E i p q := ⟨by rw [hs], h, by rw [hp]; exact id, fun k _ => by rw [hp]⟩

theorem Keep.foldl {E : FEnv V} {i : Nat} {α : Type} (f : FPage V → α → FPage V) (l : List α) (h : ∀ p, ∀ a ∈ l, Keep E i p (f p a))
    (p : FPage V) : Keep E i p (l.foldl f p) := by
  induction l generalizing p with
  | nil => exact .refl E i p
  | cons a l ih => exact (h p a List.mem_cons_self).trans (ih (fun p b hb => h p b (List.mem_cons_of_mem _ hb)) _)

theorem Keep.setv (E : FEnv V) {i : Nat} (hi : i < E.base.n) (b : Nat) (v : V) (p : FPage V) : Keep E i p (setv E b v p) :=
  .ofBase (.setVar _ hi _ _ _) rfl rfl

theorem Keep.assign (E : FEnv V) {i : Nat} (hi : i < E.base.n) (b : Nat) (v : V) (p : FPage V) : Keep E i p (assign E b v p) :=
  .ofBase ((BKeep.setVar _ hi b v p.base).trans (.same rfl rfl rfl)) rfl rfl

theorem Keep.changeSel (E : FEnv V) {i : Nat} (hi : i < E.base.n) {j : Nat} (hj : i ≠ j) (c : SelCtl V) (q : Opt V → Bool)
    (p : FPage V) : Keep E i p (changeSel E j c q p) := by
  refine ⟨?_, .setVar _ hi _ _ _, id, fun _ _ => .rfl⟩
  show upd _ _ _ i = _; simp [hj]; rfl

theorem Keep.selEffect (E : FEnv V) {i : Nat} (hi : i < E.base.n) {j : Nat} (hj : i ≠ j) (c : SelCtl V) (p : FPage V) :
    Keep E i p (selEffect E j c p) := by
  have h1 : BKeep E.base i p.base { p.base with dirty := upd p.base.dirty j false } := .same rfl (by simp [hj]) rfl
  unfold Pkg11Bindings06.selEffect; dsimp only
  split
  · refine ⟨?_, h1.trans (.setVar _ hi _ _ _), id, fun _ _ => .rfl⟩
    show upd (upd _ _ _) _ _ i = _; simp [hj]
  · exact ⟨by simp [hj], h1, id, fun _ _ => .rfl⟩

theorem observe_base (E : FEnv V) (i : Nat) (c : SelCtl V) (p : FPage V) :
    (observe E i c p).base = p.base ∧ (observe E i c p).pend = p.pend ∧ (observe E i c p).fresh = p.fresh := by
  unfold observe; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

theorem Keep.observe (E : FEnv V) {i j : Nat} (hj : i ≠ j) (c : SelCtl V) (p : FPage V) : Keep E i p (observe E j c p) := by
  obtain ⟨h1, h2, _⟩ := observe_base E j c p
  refine ⟨?_, by rw [h1]; exact .refl _ _ _, by rw [h2]; exact id, fun k _ => by rw [h2]⟩
  unfold Pkg11Bindings06.observe; dsimp only; split <;> simp [hj]

theorem Keep.handler (E : FEnv V) {i : Nat} (hi : i < E.base.n) {j : Nat} (hj : i ≠ j ∨ E.sel i = none) (p : FPage V) :
    Keep E i p (handler E p j) := by
  unfold Pkg11Bindings06.handler; dsimp only
  split
  · rename_i c hc
    refine .changeSel E hi ?_ c _ p
    rcases hj with h | h
    · exact h
    · intro he; subst he; rw [h] at hc; cases hc
  · split
    · split
      · exact .ofBase (.same rfl rfl rfl) rfl rfl
      · exact (Keep.setv E hi _ _ p).trans (.ofBase (.same rfl rfl rfl) rfl rfl)
    · exact .setv E hi _ _ p
    · exact (Keep.setv E hi _ _ p).trans (.ofBase (.refl _ _ _) rfl rfl)
    · exact Keep.trans (.ofBase (q := { p with base := setEl j _ p.base, fresh := p.fresh + 1 }) (.same rfl rfl rfl) rfl rfl)
        (.setv E hi _ _ _)
    · exact .refl E i p
    · exact .refl E i p

theorem mem_members (E : FEnv V) (k i : Nat) : i ∈ E.members k ↔ i < E.base.n ∧ E.form i = some k := by
  simp [FEnv.members]

/-! ## Induction -/

/-- The page `p` with other microtasks. -/
def withPend (l : List Pend) (p : FPage V) : FPage V := { p with pend := l }

theorem handler_pend (E : FEnv V) (p : FPage V) (i : Nat) (l : List Pend) : withPend l (handler E p i) = handler E (withPend l p) i := by
  unfold handler; dsimp only
  split
  · rfl
  · have h1 : (withPend l p).base = p.base := rfl
    rw [h1]
    split
    · split <;> rfl
    all_goals rfl

theorem observe_pend (E : FEnv V) (p : FPage V) (i : Nat) (c : SelCtl V) (l : List Pend) :
    withPend l (observe E i c p) = observe E i c (withPend l p) := by
  unfold observe; dsimp only
  have h1 : (withPend l p).sels = p.sels := rfl
  have h2 : (withPend l p).warns = p.warns := rfl
  rw [h1, h2]
  split <;> rfl

theorem handlers_pend (E : FEnv V) (js : List Nat) (p : FPage V) (l : List Pend) :
    withPend l (js.foldl (handler E) p) = js.foldl (handler E) (withPend l p) := by
  induction js generalizing p with
  | nil => rfl
  | cons j js ih => rw [List.foldl_cons, List.foldl_cons, ih, handler_pend]

theorem runPend_handlers (E : FEnv V) (p : FPage V) (k : Nat) : runPend E p (.handlers k) = (E.members k).foldl (handler E) p := by
  show (E.members k).foldl (fun q i => memo E.base.n (handler E q i)) p = _
  simp only [memo_eq]

theorem runPend_pend (E : FEnv V) (p : FPage V) (m : Pend) (l : List Pend) :
    withPend l (runPend E p m) = runPend E (withPend l p) m := by
  cases m with
  | observe i => unfold runPend; dsimp only; split
                 · exact observe_pend E p i _ l
                 · rfl
  | handlers k => rw [runPend_handlers, runPend_handlers, handlers_pend]

/-- **Induction over the microtasks**: a property of the page with the microtasks that are left, which each of them keeps. -/
theorem drain_inv (E : FEnv V) (P : FPage V → Prop)
    (h : ∀ q m rest, P (withPend (m :: rest) q) → P (withPend rest (runPend E q m))) (p : FPage V) (hp : P p) : P (drain E p) := by
  unfold drain
  split
  · exact hp
  · simp only [memo_eq]
    have key : ∀ (l : List Pend) (q : FPage V), q.pend = [] → P (withPend l q) → P (l.foldl (runPend E) q) := by
      intro l
      induction l with
      | nil =>
        intro q hq hP
        have : withPend [] q = q := by unfold withPend; rw [← hq]
        rw [this] at hP; exact hP
      | cons m l ih =>
        intro q hq hP
        refine ih _ ?_ (h q m l hP)
        have h1 := congrArg (·.pend) (runPend_pend E q m [])
        have h2 : withPend [] q = q := by unfold withPend; rw [← hq]
        rw [h2] at h1; exact h1.symm
    exact key p.pend _ rfl hp

theorem drain_pend (E : FEnv V) (p : FPage V) (he : p.base.error = none) : (drain E p).pend = [] := by
  unfold drain
  rw [ite_eq_right (by simp [he])]
  simp only [memo_eq]
  have key : ∀ (l : List Pend) (q : FPage V), q.pend = [] → (l.foldl (runPend E) q).pend = [] := by
    intro l
    induction l with
    | nil => intro q hq; exact hq
    | cons m l ih =>
      intro q hq
      refine ih _ ?_
      have h1 := congrArg (·.pend) (runPend_pend E q m [])
      have h2 : withPend [] q = q := by unfold withPend; rw [← hq]
      rw [h2] at h1; exact h1.symm
  exact key p.pend _ rfl

section
variable [DecidableEq V]

/-- The induction principle of a flush (sec-flush): the updates run only while a variable has changed, and the effects only when the
    contents are current; the effect of a `select` runs only when no effect of an input is scheduled. -/
theorem flushLoop_inv (E : FEnv V) (P : FPage V → Prop)
    (hU : ∀ p, p.base.error = none → p.base.stale = true → P p → P (updateAll E p))
    (hB : ∀ i p, p.base.error = none → p.base.stale = false → i < E.base.n → E.sel i = none → P p →
      P { p with base := Pkg11Bindings05.runEffect E.base false i p.base })
    (hS : ∀ i c p, p.base.error = none → p.base.stale = false → i < E.base.n → E.sel i = some c → p.base.dirty i = true → P p →
      P (selEffect E i c p))
    (hD : ∀ p x, P p → P { p with base := { p.base with error := some x } }) :
    ∀ fuel p, P p → P (flushLoop E fuel p) := by
  intro fuel
  induction fuel with
  | zero => intro p hp; unfold flushLoop; split
            · exact hD _ _ hp
            · exact hp
  | succ k ih =>
    intro p hp
    unfold flushLoop
    simp only [memo_eq]
    split
    · exact hp
    · rename_i he
      have he : p.base.error = none := by simpa using he
      split
      · rename_i hs; exact ih _ (hU p he hs hp)
      · rename_i hs
        have hs : p.base.stale = false := by simpa using hs
        split
        · rename_i i hi
          refine ih _ ?_
          have hm : ∃ b, firstOf E b p = some i := by
            cases h1 : firstOf E false p with
            | some j => rw [h1] at hi; exact ⟨false, by rw [h1]; exact hi⟩
            | none => rw [h1] at hi; exact ⟨true, hi⟩
          obtain ⟨b, hb⟩ := hm
          have h1 := List.find?_some hb
          have h2 := List.mem_range.mp (List.mem_of_find?_eq_some hb)
          simp only [Bool.and_eq_true] at h1
          unfold runOne
          cases hc : E.sel i with
          | none => exact hB i p he hs h2 hc hp
          | some c => exact hS i c p he hs h2 hc h1.1 hp
        · exact hp

theorem flushLoop_done (E : FEnv V) : ∀ fuel p, (flushLoop E fuel p).base.error = none →
    (flushLoop E fuel p).base.stale = false ∧ ∀ i, i < E.base.n → (flushLoop E fuel p).base.dirty i = false := by
  have key : ∀ p : FPage V, p.base.stale = false → firstOf E false p = none → firstOf E true p = none →
      p.base.stale = false ∧ ∀ i, i < E.base.n → p.base.dirty i = false := by
    intro p hs h1 h2
    refine ⟨hs, fun i hi => ?_⟩
    have h1 := List.find?_eq_none.mp h1 i (List.mem_range.mpr hi)
    have h2 := List.find?_eq_none.mp h2 i (List.mem_range.mpr hi)
    cases hd : p.base.dirty i with
    | false => rfl
    | true => cases hc : (E.sel i).isSome <;> simp [hd, hc] at h1 h2
  intro fuel
  induction fuel with
  | zero =>
    intro p
    unfold flushLoop
    split
    · intro h; simp at h
    · rename_i h; intro he
      rw [he] at h
      simp only [Option.isNone_none, Bool.true_and, Bool.or_eq_true, not_or, Bool.not_eq_true] at h
      exact key p h.1.1 (by simpa using h.1.2) (by simpa using h.2)
  | succ k ih =>
    intro p
    unfold flushLoop
    simp only [memo_eq]
    split
    · rename_i he; intro h; rw [h] at he; simp at he
    · split
      · exact ih _
      · rename_i hs
        split
        · exact ih _
        · rename_i hd; intro _
          rw [Option.or_eq_none_iff] at hd
          exact key p (by simpa using hs) hd.1 hd.2

/-- **A flush without error is complete** (sec-flush): the contents and the options are current, and no effect is scheduled. -/
theorem flush_done (E : FEnv V) (p : FPage V) (h : (flush E p).base.error = none) :
    (flush E p).base.stale = false ∧ ∀ i, i < E.base.n → (flush E p).base.dirty i = false := flushLoop_done E _ p h

theorem flush_error (E : FEnv V) (p : FPage V) (h : p.base.error.isSome = true) : flush E p = p := by
  unfold flush Pkg11Bindings05.flushFuel flushLoop; rw [ite_eq_left h]

omit [DecidableEq V] in
theorem handler_error (E : FEnv V) (p : FPage V) (i : Nat) : (handler E p i).base.error = p.base.error := by
  unfold handler; dsimp only
  split
  · exact Pkg11Bindings05.setVar_error _ _ _ _
  · split
    · split
      · rfl
      · exact Pkg11Bindings05.setVar_error _ _ _ _
    · exact Pkg11Bindings05.setVar_error _ _ _ _
    · exact Pkg11Bindings05.setVar_error _ _ _ _
    · exact Pkg11Bindings05.setVar_error _ _ _ _
    · rfl
    · rfl

omit [DecidableEq V] in
theorem runPend_error (E : FEnv V) (p : FPage V) (m : Pend) : (runPend E p m).base.error = p.base.error := by
  cases m with
  | observe i => unfold runPend; dsimp only; split
                 · rw [(observe_base E i _ p).1]
                 · rfl
  | handlers k =>
    rw [runPend_handlers]
    generalize E.members k = l
    induction l generalizing p with
    | nil => rfl
    | cons j l ih => rw [List.foldl_cons, ih, handler_error]

omit [DecidableEq V] in
theorem drain_error (E : FEnv V) (p : FPage V) : (drain E p).base.error = p.base.error :=
  drain_inv E (fun q => q.base.error = p.base.error) (fun q m rest h => by
    show (runPend E q m).base.error = _; rw [runPend_error]; exact h) p rfl

omit [DecidableEq V] in
theorem resync_error (E : FEnv V) (p : FPage V) : (resyncAll E p).base.error = p.base.error := by
  unfold resyncAll; dsimp only
  simp only [Pkg11Bindings05.memo_eq]
  have key : ∀ (l : List (Nat × V)) (q : Page V), (l.foldl (fun q r => Pkg11Bindings05.runResync E.base r q) q).error = q.error := by
    intro l
    induction l with
    | nil => intro q; rfl
    | cons r l ih =>
      intro q; rw [List.foldl_cons, ih]
      unfold Pkg11Bindings05.runResync; dsimp only; split
      · rfl
      · split <;> rfl
  exact key _ _

/-- The parts of a tick without error have no error. -/
theorem tick_parts (E : FEnv V) (p : FPage V) (h : (tick E p).base.error = none) :
    p.base.error = none ∧ (flush E (drain E p)).base.error = none ∧ tick E p = resyncAll E (drain E (flush E (drain E p))) := by
  unfold tick at h ⊢; dsimp only at h ⊢
  have h1 : (drain E (flush E (drain E p))).base.error = none := by
    cases he : (drain E (flush E (drain E p))).base.error with
    | none => rfl
    | some x => rw [ite_eq_left (by simp [he]), he] at h; cases h
  have h2 : (flush E (drain E p)).base.error = none := by rw [← drain_error E]; exact h1
  refine ⟨?_, h2, by rw [ite_eq_right (by simp [h1])]⟩
  cases he : p.base.error with
  | none => rfl
  | some x =>
    rw [flush_error E _ (by rw [drain_error, he]; rfl), drain_error, he] at h2; cases h2

omit [DecidableEq V] in
theorem setups_error_none (E : FEnv V) (p : FPage V) : ∀ k j, j ≤ k →
    (setups E p k).base.error = none → (setups E p j).base.error = none := by
  intro k
  induction k with
  | zero => intro j hj he; rw [Nat.le_zero.mp hj]; exact he
  | succ k ih =>
    intro j hj he
    by_cases hjk : j = k + 1
    · subst hjk; exact he
    · apply ih j (by omega)
      cases h2 : (setups E p k).base.error with
      | none => rfl
      | some x =>
        have h3 : setups E p (k + 1) = setups E p k := by
          show memo _ _ = _; rw [memo_eq]; unfold setup; rw [ite_eq_left (by simp [h2])]
        rw [h3, h2] at he; cases he

omit [DecidableEq V] in
/-- Induction over the setups. -/
theorem setups_inv (E : FEnv V) (P : Nat → FPage V → Prop)
    (hB : ∀ i p, i < E.base.n → p.base.error = none → E.sel i = none → P i p →
      P (i + 1) { p with base := Pkg11Bindings05.setup E.base false i p.base })
    (hS : ∀ i c p, i < E.base.n → p.base.error = none → E.sel i = some c → P i p →
      P (i + 1) { p with base := { p.base with dirty := upd p.base.dirty i true } })
    (hE : ∀ i p, i < E.base.n → p.base.error.isSome = true → P i p → P (i + 1) p) (p : FPage V) (hp : P 0 p) :
    ∀ k, k ≤ E.base.n → P k (setups E p k) := by
  intro k
  induction k with
  | zero => intro _; exact hp
  | succ k ih =>
    intro hk
    show P _ (memo _ _); rw [memo_eq]
    have h1 := ih (by omega)
    unfold setup
    cases he : (setups E p k).base.error with
    | some x => simp only [Option.isSome_some, ite_true]; exact hE k _ (by omega) (by simp [he]) h1
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      split
      · rename_i c hc; exact hS k c _ (by omega) he hc h1
      · rename_i hc; exact hB k _ (by omega) he hc h1

end

end SvelteRender.Pkg11Bindings06
