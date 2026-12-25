/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-04): what the statements of a handler do to the
  sources, the reactive statements and the deeply reactive objects (sec-legacyassign,
  sec-legacymutate, sec-legacy-select-indirect), for handlers with any number of statements and
  nested calls of functions of the script.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy04Dom

namespace SvelteLegacy.Pkg91AnnexBLegacy04

open SvelteCore
open Pkg91AnnexBLegacy05 (Val Heap O DKind Bind VV veq isObj addB bump setProp jsSet_self jsSet_mono)

/-- `b` is a later state of the source `a`: it was invalidated in between, or it is the same
    (sec-internalset). -/
def Later (a b : VV) : Prop := a.2 < b.2 ∨ a = b

theorem Later.refl (a : VV) : Later a a := Or.inr rfl

theorem Later.le {a b : VV} (h : Later a b) : a.2 ≤ b.2 := by
  rcases h with h | h
  · omega
  · subst h; omega

theorem Later.trans {a b c : VV} (h1 : Later a b) (h2 : Later b c) : Later a c := by
  rcases h1 with h1 | rfl
  · exact Or.inl (Nat.lt_of_lt_of_le h1 h2.le)
  · exact h2

theorem Later.eq_of_version {a b : VV} (h : Later a b) (hv : a.2 = b.2) : a = b := by
  rcases h with h | h
  · omega
  · exact h

theorem later_jsSet (cur : VV) (v : Val) : Later cur (LegacyFull.jsSet O false cur v) := by
  unfold LegacyFull.jsSet
  split
  · exact .refl _
  · exact Or.inl (Nat.lt_succ_self _)

/-- Whether the assignment or mutation `t` invalidates the binding `n`: it is rooted at `n`, it is a
    mutation of a binding to which `n` is attached by a `select` with `bind:value`
    (sec-legacy-select-indirect), or it is rooted at the context of an each block and `n` is one of
    the bindings of the collections (sec-legacyeachitemassign step 3). -/
def Target.Affects (c : Comp) (t : Target) (n : String) : Prop :=
  t.bind = .inst n ∨ (t.member = true ∧ n ∈ c.indirect t.bind) ∨
    ∃ p x, t.bind = .ctx p x ∧ Bind.inst n ∈ c.itemBindings t.scope

/-- What a part of a handler does to the state, when `A` are the bindings that it can invalidate and
    `B` is whether it can invalidate items of each blocks. -/
structure Core (g : Cfg) (A : String → Prop) (B : Prop) (st st' : HState) : Prop where
  later : ∀ n, g.c.reactive n = true → Later (st.rs.env n) (st'.rs.env n)
  fixed : ∀ n, g.c.reactive n = false → (st'.rs.env n).2 = (st.rs.env n).2
  only : ∀ n, (st.rs.env n).2 ≠ (st'.rs.env n).2 → A n
  dirty : ∀ r, st'.rs.dirty r = true →
    st.rs.dirty r = true ∨ (r ∈ g.c.order ∧ ∃ n ∈ r.deps, (st.rs.env n).2 < (st'.rs.env n).2)
  trace : st'.rs.trace = st.rs.trace
  ran : st'.rs.ran = st.rs.ran
  log : ∀ d ∈ st.log, d ∈ st'.log
  logOnly : ∀ d ∈ st'.log, d ∈ st.log ∨
    (∃ r ∈ g.c.proxies, d = .keys r ∨ ∃ k, d = .prop r k) ∨ B
  heap : ∀ r k, r ∈ g.c.proxies → .prop r k ∉ st'.log → st'.heap.get r k = st.heap.get r k

section
variable {g : Cfg}

theorem Core.le {A : String → Prop} {B : Prop} {st st' : HState} (h : Core g A B st st')
    (n : String) : (st.rs.env n).2 ≤ (st'.rs.env n).2 := by
  cases hr : g.c.reactive n
  · exact Nat.le_of_eq (h.fixed n hr).symm
  · exact (h.later n hr).le

theorem Core.refl (A : String → Prop) (B : Prop) (st : HState) : Core g A B st st where
  later _ _ := .refl _
  fixed _ _ := rfl
  only _ h := absurd rfl h
  dirty _ h := Or.inl h
  trace := rfl
  ran := rfl
  log _ h := h
  logOnly _ h := Or.inl h
  heap _ _ _ _ := rfl

theorem Core.mono {A A' : String → Prop} {B B' : Prop} {st st' : HState} (h : Core g A B st st')
    (hA : ∀ n, A n → A' n) (hB : B → B') : Core g A' B' st st' where
  later := h.later
  fixed := h.fixed
  only n hn := hA n (h.only n hn)
  dirty := h.dirty
  trace := h.trace
  ran := h.ran
  log := h.log
  logOnly d hd := by
    rcases h.logOnly d hd with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hB h))
  heap := h.heap

theorem Core.trans {A : String → Prop} {B : Prop} {st st1 st2 : HState} (h1 : Core g A B st st1)
    (h2 : Core g A B st1 st2) : Core g A B st st2 where
  later n hr := (h1.later n hr).trans (h2.later n hr)
  fixed n hr := (h2.fixed n hr).trans (h1.fixed n hr)
  only n hn := by
    by_cases h : (st.rs.env n).2 = (st1.rs.env n).2
    · exact h2.only n (by rw [← h]; exact hn)
    · exact h1.only n h
  dirty r hr := by
    rcases h2.dirty r hr with h | ⟨ho, n, hn, hl⟩
    · rcases h1.dirty r h with h | ⟨ho, n, hn, hl⟩
      · exact Or.inl h
      · exact Or.inr ⟨ho, n, hn, Nat.lt_of_lt_of_le hl (h2.le n)⟩
    · exact Or.inr ⟨ho, n, hn, Nat.lt_of_le_of_lt (h1.le n) hl⟩
  trace := h2.trace.trans h1.trace
  ran := h2.ran.trans h1.ran
  log d hd := h2.log d (h1.log d hd)
  logOnly d hd := by
    rcases h2.logOnly d hd with h | h
    · exact h1.logOnly d h
    · exact Or.inr h
  heap r k hp hl := (h2.heap r k hp hl).trans (h1.heap r k hp fun h => hl (h2.log _ h))

/-- Two states with the same sources, statements, heap and signals. -/
theorem Core.of_eq {A : String → Prop} {B : Prop} {st st' : HState} (h1 : st'.rs = st.rs)
    (h2 : st'.heap = st.heap) (h3 : st'.log = st.log) : Core g A B st st' := by
  have h := Core.refl (g := g) A B st
  constructor
  · rw [h1]; exact h.later
  · rw [h1]; exact h.fixed
  · rw [h1]; exact h.only
  · rw [h1]; exact h.dirty
  · rw [h1]
  · rw [h1]
  · rw [h3]; exact h.log
  · rw [h3]; exact h.logOnly
  · rw [h2]; intros; rfl

theorem core_note {A : String → Prop} {B : Prop} (st : HState) (b : Bind) (member : Bool)
    (sc : List SFrame) : Core g A B st (st.note b member sc) := .of_eq rfl rfl rfl

/-! ## Sources -/

theorem store_env (st : HState) (n : String) (v : Val) (m : String) :
    (g.store st n v).rs.env m = if m = n then
      (if g.c.reactive n then LegacyFull.jsSet O false (st.rs.env n) v else (v, (st.rs.env n).2))
      else st.rs.env m := by
  unfold Cfg.store
  cases hr : g.c.reactive n
  · simp [upd]
  · simp only [↓reduceIte, write]
    split
    · rename_i h
      by_cases hm : m = n
      · subst hm
        simp only [↓reduceIte]
        rcases later_jsSet (st.rs.env m) v with h' | h'
        · simp only [veq, beq_iff_eq] at h; omega
        · exact h'
      · simp [hm]
    · simp [upd]

theorem core_store (st : HState) (n : String) (v : Val) :
    Core g (· = n) False st (g.store st n v) where
  later m hr := by
    rw [store_env]
    by_cases hm : m = n
    · subst hm; simp only [↓reduceIte, hr]; exact later_jsSet _ _
    · simp only [hm, ↓reduceIte]; exact .refl _
  fixed m hr := by
    rw [store_env]
    by_cases hm : m = n
    · subst hm; simp [hr]
    · simp [hm]
  only m h := by
    rw [store_env] at h
    by_cases hm : m = n
    · exact hm
    · simp [hm] at h
  dirty r hr := by
    have henv := store_env (g := g) st n v n
    unfold Cfg.store at hr henv ⊢
    cases hrc : g.c.reactive n
    · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at hr
      exact Or.inl hr
    · simp only [hrc, ↓reduceIte] at hr henv ⊢
      by_cases he : veq (LegacyFull.jsSet O false (st.rs.env n) v) (st.rs.env n) = true
      · simp only [write, he, ↓reduceIte] at hr
        exact Or.inl hr
      · rcases write_dirty_new _ _ _ _ _ hr with h | ⟨h1, h2⟩
        · exact Or.inl h
        · refine Or.inr ⟨h1, n, h2, ?_⟩
          rw [henv]
          rcases later_jsSet (st.rs.env n) v with h' | h'
          · exact h'
          · rw [← h'] at he; simp [veq] at he
  trace := by
    unfold Cfg.store; split
    · exact write_trace _ _ _ _
    · rfl
  ran := by
    unfold Cfg.store; split
    · exact write_ran _ _ _ _
    · rfl
  log d hd := by unfold Cfg.store; split <;> exact hd
  logOnly d hd := by unfold Cfg.store at hd; split at hd <;> exact Or.inl hd
  heap r k _ _ := by unfold Cfg.store; split <;> rfl

theorem store_frame (st : HState) (n : String) (v : Val) :
    (g.store st n v).targets = st.targets ∧ (g.store st n v).ok = st.ok ∧
      (g.store st n v).loc = st.loc ∧ (g.store st n v).heap = st.heap ∧
      (g.store st n v).log = st.log := by
  unfold Cfg.store; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- What a list of invalidations does: `L` are the bindings, `st` the state before. -/
structure Invalidates (g : Cfg) (L : List Bind) (st st' : HState) : Prop where
  core : Core g (fun n => Bind.inst n ∈ L) (∃ p x, Bind.ctx p x ∈ L) st st'
  values : ∀ n, (st'.rs.env n).1 = (st.rs.env n).1
  hit : ∀ n, Bind.inst n ∈ L → g.c.reactive n = true → isObj (st.rs.env n).1 = true →
    (st.rs.env n).2 < (st'.rs.env n).2
  targets : st'.targets = st.targets
  ok : st'.ok = st.ok
  heap : st'.heap = st.heap

theorem invalidateB_spec (fs : List RFrame) (st : HState) (b : Bind) :
    Invalidates g [b] st (g.invalidateB fs st b) := by
  cases b with
  | ctx p x =>
    refine ⟨⟨fun _ _ => .refl _, fun _ _ => rfl, fun _ h => absurd rfl h, fun _ h => Or.inl h, rfl,
      rfl, fun d h => List.mem_append_left _ h, fun d h => ?_, fun _ _ _ _ => rfl⟩, fun _ => rfl,
      fun n h => by simp at h, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr ⟨p, x, by simp⟩)
  | inst n =>
    simp only [Cfg.invalidateB, Cfg.invalidate]
    cases hr : g.c.reactive n
    · refine ⟨.refl _ _ _, fun _ => rfl, fun m hm hm' => ?_, rfl, rfl, rfl⟩
      simp only [List.mem_singleton, Bind.inst.injEq] at hm
      subst hm; rw [hr] at hm'; cases hm'
    · have hf := store_frame (g := g) st n (st.rs.env n).1
      refine ⟨(core_store st n _).mono (fun m hm => by simp [hm]) False.elim, fun m => ?_,
        fun m hm _ ho => ?_, hf.1, hf.2.1, hf.2.2.2.1⟩
      · simp only [↓reduceIte]
        rw [store_env]
        by_cases hm : m = n
        · subst hm; simp only [↓reduceIte, hr, jsSet_self]; split <;> rfl
        · simp [hm]
      · simp only [List.mem_singleton, Bind.inst.injEq] at hm
        subst hm
        simp only [↓reduceIte]
        rw [store_env]
        simp [hr, jsSet_self, ho]

theorem invalidates_fold (fs : List RFrame) : ∀ (L : List Bind) (st : HState),
    Invalidates g L st (L.foldl (g.invalidateB fs) st)
  | [], st => ⟨.refl _ _ _, fun _ => rfl, fun _ h => by simp at h, rfl, rfl, rfl⟩
  | b :: L, st => by
    have h1 := invalidateB_spec (g := g) fs st b
    have h2 := invalidates_fold fs L (g.invalidateB fs st b)
    refine ⟨?_, fun n => (h2.values n).trans (h1.values n), fun n hn hr ho => ?_,
      h2.targets.trans h1.targets, h2.ok.trans h1.ok, h2.heap.trans h1.heap⟩
    · refine (h1.core.mono (fun n hn => ?_) ?_).trans (h2.core.mono (fun n hn => ?_) ?_)
      · simp only [List.mem_singleton] at hn; simp [hn]
      · rintro ⟨p, x, h⟩; simp only [List.mem_singleton] at h; exact ⟨p, x, by simp [h]⟩
      · exact List.mem_cons_of_mem _ hn
      · rintro ⟨p, x, h⟩; exact ⟨p, x, List.mem_cons_of_mem _ h⟩
    · simp only [List.foldl_cons]
      rcases List.mem_cons.mp hn with h | h
      · exact Nat.lt_of_lt_of_le (h1.hit n (by simp [h]) hr ho) (h2.core.le n)
      · exact Nat.lt_of_le_of_lt (h1.core.le n) (h2.hit n h hr (by rw [h1.values n]; exact ho))

theorem invalidate_fold_eq (fs : List RFrame) (L : List String) (st : HState) :
    L.foldl g.invalidate st = (L.map Bind.inst).foldl (g.invalidateB fs) st := by
  rw [List.foldl_map]; rfl

/-! ## The heap -/

theorem lookup_mem {k : String} {v : Val} : ∀ {l : List (String × Val)}, l.lookup k = some v →
    k ∈ l.map Prod.fst
  | [], h => by simp at h
  | (a, b) :: t, h => by
    by_cases hk : k = a
    · simp [hk]
    · have : (k == a) = false := by simp [hk]
      simp only [List.lookup, this] at h
      simp [lookup_mem h]

theorem objChanges_only (pr : List Nat) (h : Heap) (r : Nat) (o' : List (String × Val)) (d : Dep)
    (hd : d ∈ objChanges pr h r o') : ∃ r ∈ pr, d = .keys r ∨ ∃ k, d = .prop r k := by
  unfold objChanges at hd
  split at hd
  · rename_i hr
    refine ⟨r, hr, ?_⟩
    simp only [List.mem_append, List.mem_map] at hd
    rcases hd with hd | ⟨k, _, hk⟩
    · split at hd
      · simp at hd
      · left; simpa using hd
    · exact Or.inr ⟨k, hk.symm⟩
  · simp at hd

theorem core_setObj (st : HState) (r : Nat) (o' : List (String × Val)) :
    Core g (fun _ => False) False st (st.setObj g.c.proxies r o') where
  later _ _ := .refl _
  fixed _ _ := rfl
  only _ h := absurd rfl h
  dirty _ h := Or.inl h
  trace := rfl
  ran := rfl
  log d hd := List.mem_append_left _ hd
  logOnly d hd := by
    rcases List.mem_append.mp hd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (objChanges_only _ _ _ _ _ h))
  heap q k hq hl := by
    simp only [HState.setObj, List.mem_append, not_or] at hl
    simp only [HState.setObj, Pkg91AnnexBLegacy05.Heap.get, List.getElem?_modify]
    by_cases hqr : r = q
    · subst hqr
      cases ho : st.heap[r]? with
      | none => simp
      | some o =>
        simp only [↓reduceIte, Option.getD_some]
        by_cases heq : o.lookup k = o'.lookup k
        · simp [heq]
        · refine absurd ?_ hl.2
          unfold objChanges
          simp only [hq, ↓reduceIte, ho, Option.getD_some, List.mem_append, List.mem_map]
          refine Or.inr ⟨k, List.mem_filter.mpr ⟨?_, by simp [heq]⟩, rfl⟩
          simp only [List.map_append, List.mem_append]
          cases h1 : o.lookup k with
          | some v => exact Or.inl (lookup_mem h1)
          | none =>
            cases h2 : o'.lookup k with
            | some v => exact Or.inr (lookup_mem h2)
            | none => rw [h1, h2] at heq; exact absurd rfl heq
    · cases ho : st.heap[q]? <;> simp [hqr]

/-! ## Statements of handlers -/

/-- What a part of a handler that performs the assignments and mutations `T` does. -/
structure Steps (g : Cfg) (T : List Target) (st st' : HState) : Prop where
  targets : st'.targets = st.targets ++ T
  core : Core g (fun n => ∃ t ∈ T, t.Affects g.c n) (∃ t ∈ T, ∃ p x, t.bind = .ctx p x) st st'
  hit : ∀ t ∈ T, t.member = true → ∀ n, t.Affects g.c n → g.c.reactive n = true →
    isObj (t.env n).1 = true → (st.rs.env n).2 < (st'.rs.env n).2

theorem Steps.trans {T1 T2 : List Target} {st st1 st2 : HState} (h1 : Steps g T1 st st1)
    (h2 : Steps g T2 st1 st2) : Steps g (T1 ++ T2) st st2 where
  targets := by rw [h2.targets, h1.targets, List.append_assoc]
  core := by
    refine (h1.core.mono ?_ ?_).trans (h2.core.mono ?_ ?_)
    · rintro n ⟨t, ht, h⟩; exact ⟨t, List.mem_append_left _ ht, h⟩
    · rintro ⟨t, ht, h⟩; exact ⟨t, List.mem_append_left _ ht, h⟩
    · rintro n ⟨t, ht, h⟩; exact ⟨t, List.mem_append_right _ ht, h⟩
    · rintro ⟨t, ht, h⟩; exact ⟨t, List.mem_append_right _ ht, h⟩
  hit t ht hm n ha hr ho := by
    rcases List.mem_append.mp ht with h | h
    · exact Nat.lt_of_lt_of_le (h1.hit t h hm n ha hr ho) (h2.core.le n)
    · exact Nat.lt_of_le_of_lt (h1.core.le n) (h2.hit t h hm n ha hr ho)

/-- A step that performs no assignment. -/
theorem Steps.none {st st' : HState} (ht : st'.targets = st.targets)
    (hc : Core g (fun _ => False) False st st') : Steps g [] st st' where
  targets := by simp [ht]
  core := hc.mono (fun _ h => h.elim) False.elim
  hit t h := by simp at h

theorem Steps.same {st st' : HState} (ht : st'.targets = st.targets) (h1 : st'.rs = st.rs)
    (h2 : st'.heap = st.heap) (h3 : st'.log = st.log) : Steps g [] st st' :=
  .none ht (.of_eq h1 h2 h3)

/-- A mutation rooted at a binding: the write to the object and the invalidations. -/
theorem steps_mutation (fs : List RFrame) (st : HState) (b : Bind) (sc : List SFrame) (q : Nat)
    (k : String) (v : Val) :
    Steps g [⟨b, true, sc, st.rs.env⟩] st
      (g.afterMutation fs ((st.note b true sc).put g.c.proxies q k v) b sc) := by
  have h0 : Core g (fun _ => False) False st ((st.note b true sc).put g.c.proxies q k v) :=
    (core_note st b true sc).trans (core_setObj _ _ _)
  -- the invalidations are those of a list of bindings
  obtain ⟨L, hL, hinst, hctx⟩ : ∃ L : List Bind,
      g.afterMutation fs ((st.note b true sc).put g.c.proxies q k v) b sc =
        (L ++ (g.c.indirect b).map Bind.inst).foldl (g.invalidateB fs)
          ((st.note b true sc).put g.c.proxies q k v) ∧
      (∀ n, Bind.inst n ∈ L ↔ b = .inst n ∨
        ∃ p x, b = .ctx p x ∧ Bind.inst n ∈ g.c.itemBindings sc) ∧
      ((∃ p x, Bind.ctx p x ∈ L) → ∃ p x, b = .ctx p x) := by
    cases b with
    | inst m =>
      refine ⟨[.inst m], ?_, ?_, ?_⟩
      · rw [List.foldl_append, ← invalidate_fold_eq]; rfl
      · intro n; simp [eq_comm]
      · rintro ⟨p, x, h⟩; simp at h
    | ctx p x =>
      refine ⟨g.c.itemBindings sc, ?_, ?_, fun _ => ⟨p, x, rfl⟩⟩
      · rw [List.foldl_append, ← invalidate_fold_eq]; rfl
      · intro n
        constructor
        · intro h; exact Or.inr ⟨p, x, rfl, h⟩
        · rintro (h | ⟨_, _, _, h⟩)
          · cases h
          · exact h
  have hi := invalidates_fold (g := g) fs (L ++ (g.c.indirect b).map Bind.inst)
    ((st.note b true sc).put g.c.proxies q k v)
  rw [← hL] at hi
  have haff : ∀ n, Bind.inst n ∈ L ++ (g.c.indirect b).map Bind.inst ↔
      Target.Affects g.c ⟨b, true, sc, st.rs.env⟩ n := by
    intro n
    simp only [List.mem_append, hinst, List.mem_map, Bind.inst.injEq, exists_eq_right,
      Target.Affects, true_and]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
  refine ⟨by rw [hi.targets]; rfl, ?_, ?_⟩
  · refine (h0.mono (fun _ h => h.elim) False.elim).trans (hi.core.mono (fun n hn => ?_) ?_)
    · exact ⟨_, List.mem_singleton.mpr rfl, (haff n).mp hn⟩
    · rintro ⟨p, x, h⟩
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact hctx ⟨p, x, h⟩
      · simp at h
  · intro t ht _ n ha hr ho
    simp only [List.mem_singleton] at ht
    subst ht
    exact hi.hit n ((haff n).mpr ha) hr ho

/-- **What one statement of a handler does.** The assignments and mutations that it performs are
    added to `targets`; only the bindings that they affect can be invalidated, and every mutation
    invalidates all of them that are reactive and hold an object. -/
theorem steps_execOp (callee : Nat → Val → HState → HState)
    (hc : ∀ i v st, ∃ T, Steps g T st (callee i v st)) (fs : List RFrame) (st : HState) (o : Op) :
    ∃ T, Steps g T st (g.execOp callee fs st o) := by
  have fail : ∃ T, Steps g T st { st with ok := false } := ⟨[], .same rfl rfl rfl rfl⟩
  unfold Cfg.execOp
  split
  · exact ⟨[], .same rfl rfl rfl rfl⟩
  cases o with
  | assign r ks e =>
    dsimp only
    split
    · exact fail
    · rename_i v _
      split
      · exact ⟨[], .same rfl rfl rfl rfl⟩
      · -- the context of an each block is assigned
        rename_i f outer _ _
        split
        · exact fail
        · rename_i q k _
          split
          · exact fail
          · have h0 : Core g (fun _ => False) False st
                ((st.note (.ctx f.sf.pos r) false (scopeOf (f :: outer))).put g.c.proxies q k v) :=
              (core_note st _ false _).trans (core_setObj _ _ _)
            have hi := invalidates_fold (g := g) fs (g.c.itemBindings (scopeOf (f :: outer)))
              ((st.note (.ctx f.sf.pos r) false (scopeOf (f :: outer))).put g.c.proxies q k v)
            refine ⟨[⟨.ctx f.sf.pos r, false, scopeOf (f :: outer), st.rs.env⟩], ?_, ?_, ?_⟩
            · rw [hi.targets]; rfl
            · refine (h0.mono (fun _ h => h.elim) False.elim).trans
                (hi.core.mono (fun n hn => ?_) fun _ => ?_)
              · exact ⟨_, List.mem_singleton.mpr rfl, Or.inr (Or.inr ⟨_, _, rfl, hn⟩)⟩
              · exact ⟨_, List.mem_singleton.mpr rfl, _, _, rfl⟩
            · intro t ht hm
              simp only [List.mem_singleton] at ht
              subst ht; cases hm
      · -- a binding of the script is assigned
        split
        · exact fail
        · have hf := store_frame (g := g) (st.note (.inst r) false []) r v
          refine ⟨[⟨.inst r, false, [], st.rs.env⟩], ?_, ?_, ?_⟩
          · rw [hf.1]; rfl
          · refine (core_note st (.inst r) false []).trans
              ((core_store _ r v).mono (fun n hn => ?_) False.elim)
            exact ⟨_, List.mem_singleton.mpr rfl, Or.inl (by rw [hn])⟩
          · intro t ht hm
            simp only [List.mem_singleton] at ht
            subst ht; cases hm
      · -- a mutation
        split
        · exact fail
        · split
          · exact fail
          · split
            · exact ⟨[], .none rfl (core_setObj _ _ _)⟩
            · exact ⟨_, steps_mutation fs st _ _ _ _ _⟩
            · exact ⟨_, steps_mutation fs st _ _ _ _ _⟩
  | method r ks m =>
    dsimp only
    split
    · split
      · exact ⟨[], .none rfl (core_setObj _ _ _)⟩
      · exact fail
    · exact fail
  | call f a =>
    dsimp only
    split
    · rename_i i v _ _
      obtain ⟨T, h⟩ := hc i v st
      have h' := h.trans (Steps.same (g := g) (st' := { callee i v st with loc := st.loc })
        rfl rfl rfl rfl)
      rw [List.append_nil] at h'
      exact ⟨T, h'⟩
    · exact fail

theorem steps_foldOps (callee : Nat → Val → HState → HState)
    (hc : ∀ i v st, ∃ T, Steps g T st (callee i v st)) (fs : List RFrame) : ∀ (ops : List Op)
    (st : HState), ∃ T, Steps g T st (ops.foldl (g.execOp callee fs) st)
  | [], st => ⟨[], .same rfl rfl rfl rfl⟩
  | o :: ops, st => by
    obtain ⟨T1, h1⟩ := steps_execOp callee hc fs st o
    obtain ⟨T2, h2⟩ := steps_foldOps callee hc fs ops (g.execOp callee fs st o)
    exact ⟨T1 ++ T2, h1.trans h2⟩

theorem steps_callProc : ∀ (k i : Nat) (v : Val) (st : HState),
    ∃ T, Steps g T st (g.callProc k i v st)
  | 0, _, _, st => ⟨[], .same rfl rfl rfl rfl⟩
  | k + 1, i, v, st => by
    simp only [Cfg.callProc]
    split
    · rename_i p ops _
      obtain ⟨T, h⟩ := steps_foldOps (g.callProc k) (steps_callProc k) [] ops
        { st with loc := some (p, v) }
      exact ⟨T, (Steps.same (g := g) (st := st) (st' := { st with loc := some (p, v) })
        rfl rfl rfl rfl).trans h⟩
    · exact ⟨[], .same rfl rfl rfl rfl⟩
    · exact ⟨[], .same rfl rfl rfl rfl⟩

/-- **What an event does before the flush**: the assignments and mutations that it performs are
    `targets`. -/
theorem steps_fire (m : MState) (ev : Event) : Steps g (g.fire m ev).targets m.start (g.fire m ev) := by
  have key : ∀ {T st'}, Steps g T m.start st' → Steps g st'.targets m.start st' := by
    intro T st' h
    have : st'.targets = T := by rw [h.targets]; rfl
    rw [this]; exact h
  unfold Cfg.fire
  cases ev with
  | click k =>
    dsimp only
    split
    · obtain ⟨T, h⟩ := steps_foldOps (g.callProc depth) (steps_callProc depth) _ _ m.start
      exact key h
    · exact key (.same rfl rfl rfl rfl)
  | prop n v =>
    dsimp only
    split
    · have hf := store_frame (g := g) (m.start.note (.inst n) false []) n v
      refine key (T := [⟨.inst n, false, [], m.rs.env⟩]) ⟨by rw [hf.1]; rfl, ?_, ?_⟩
      · refine (core_note m.start (.inst n) false []).trans
          ((core_store _ n v).mono (fun x hx => ?_) False.elim)
        exact ⟨_, List.mem_singleton.mpr rfl, Or.inl (by rw [hx])⟩
      · intro t ht hm
        simp only [List.mem_singleton] at ht
        subst ht; cases hm
    · exact key (.same rfl rfl rfl rfl)

/-! ## The flush of the reactive statements -/

theorem write_later (st : RState VV) (o : List RStmt) (n : String) (v : Val) (m : String) :
    Later (st.env m) ((write veq o st (n, LegacyFull.jsSet O false (st.env n) v)).env m) := by
  unfold write
  split
  · exact .refl _
  · by_cases hm : m = n
    · subst hm; simp only [upd, ↓reduceIte]; exact later_jsSet _ _
    · simp only [upd, hm, ↓reduceIte]; exact .refl _

theorem write_later' (st : RState VV) (o : List RStmt) (n : String) (v : Val) (m : String)
    (ρ : String → VV) (h : st.env = ρ) :
    Later (ρ m) ((write veq o st (n, LegacyFull.jsSet O false (ρ n) v)).env m) := by
  subst h; exact write_later st o n v m

theorem stepR_later (h : Heap) (st : RState VV) (r : RStmt) (n : String) :
    Later (st.env n) ((stepR veq g.c.order (g.body h) st r).env n) := by
  unfold stepR
  split
  · simp only [runEffect]
    split
    · exact .refl _
    · unfold Cfg.body
      split
      · simp only [List.foldl_cons, List.foldl_nil]; exact write_later' _ _ _ _ _ _ rfl
      · simp only [List.foldl_cons, List.foldl_nil]; exact write_later' _ _ _ _ _ _ rfl
      · exact .refl _
  · exact .refl _

theorem fold_later (h : Heap) (n : String) : ∀ (L : List RStmt) (st : RState VV),
    Later (st.env n) ((L.foldl (stepR veq g.c.order (g.body h)) st).env n)
  | [], _ => .refl _
  | r :: L, st => (stepR_later h st r n).trans (fold_later h n L _)

/-- The statements that run in a flush only invalidate sources. -/
theorem flush_later (h : Heap) (st : RState VV) (n : String) :
    Later (st.env n) ((flush veq g.c.order (g.body h) st).env n) :=
  (fold_later h n _ _).trans (fold_later h n _ _)

/-- No binding that a reactive statement both reads and assigns, as in `$: n = n + a`, is assigned by
    another reactive statement. (Two statements that assign the same binding are allowed when
    neither reads it.) -/
def Comp.UniqueAssigns (c : Comp) : Prop :=
  ∀ s1 ∈ c.rstmts, ∀ s2 ∈ c.rstmts, ∀ n, n ∈ s1.deps → n ∈ s1.assigns → n ∈ s2.assigns → s1 = s2

/-- The first pass of a flush leaves dirty only statements that ran in it: a statement that another
    one invalidates comes later in the order, or invalidated itself. -/
theorem pass1_ran {stmts o : List RStmt} {body : RStmt → (String → VV) → List (String × VV)}
    (ho : orderReactiveStatements stmts = .ok o)
    (hw : ∀ r ∈ stmts, ∀ env w, w ∈ body r env → w.1 ∈ r.assigns)
    (hu : ∀ s1 ∈ stmts, ∀ s2 ∈ stmts, ∀ n, n ∈ s1.deps → n ∈ s1.assigns → n ∈ s2.assigns → s1 = s2) :
    ∀ (q p : List RStmt) (st : RState VV), o = p ++ q → (∀ x, st.ran x = true → x ∈ p) →
      (∀ x, st.dirty x = true → x ∈ o ∧ (x ∈ q ∨ st.ran x = true)) →
      ∀ x, (q.foldl (stepR veq o body) st).dirty x = true →
        x ∈ o ∧ (q.foldl (stepR veq o body) st).ran x = true := by
  have hg := (order_good ho).1
  have hmem := (order_perm ho).2
  intro q
  induction q with
  | nil => intro p st _ _ hd x hx; exact ⟨(hd x hx).1, by simpa using (hd x hx).2⟩
  | cons r q ih =>
    intro p st he hran hd
    have he' : o = (p ++ [r]) ++ q := by rw [he]; simp
    have hro : r ∈ o := by rw [he]; simp
    have hrs : r ∈ stmts := (hmem r).1 hro
    have hrp : r ∉ p := fun hp =>
      (List.nodup_append.1 (he ▸ hg.nodup)).2.2 r hp r (by simp) rfl
    have hranr : st.ran r = false := by
      cases h : st.ran r
      · rfl
      · exact absurd (hran r h) hrp
    rw [List.foldl_cons]
    refine ih (p ++ [r]) _ he' ?_ ?_
    · intro x hx
      unfold stepR at hx
      split at hx
      · obtain ⟨_, h2, _⟩ := runEffect_of_not_ran veq o body r st hranr
        rcases (h2 x).1 hx with h | h
        · simp [h]
        · exact List.mem_append_left _ (hran x h)
      · exact List.mem_append_left _ (hran x hx)
    · intro x hx
      unfold stepR at hx ⊢
      split at hx
      · rename_i hdr
        simp only [hdr, ↓reduceIte]
        obtain ⟨_, h2, _, _, h5⟩ := runEffect_of_not_ran veq o body r st hranr
        rcases h5 x hx with ⟨hxr, hdx⟩ | ⟨hxo, w, hwb, hwd⟩
        · refine ⟨(hd x hdx).1, ?_⟩
          rcases (hd x hdx).2 with h | h
          · exact Or.inl ((List.mem_cons.mp h).resolve_left hxr)
          · exact Or.inr ((h2 x).2 (Or.inr h))
        · refine ⟨hxo, ?_⟩
          have hwa := hw r hrs st.env w hwb
          have hxs : x ∈ stmts := (hmem x).1 hxo
          by_cases hxa : w.1 ∈ x.assigns
          · exact Or.inr ((h2 x).2 (Or.inl (hu x hxs r hrs w.1 hwd hxa hwa)))
          · left
            rw [he] at hxo
            simp only [List.mem_append, List.mem_cons] at hxo
            rcases hxo with hxp | rfl | hxq
            · exact absurd (hg.prefix_closed he x hxp r ⟨w.1, hwd, hxa, hrs, hwa⟩) hrp
            · exact absurd hwa hxa
            · exact hxq
      · rename_i hdr
        simp only [hdr, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(hd x hx).1, (hd x hx).2.imp (fun h => (List.mem_cons.mp h).resolve_left ?_) id⟩
        rintro rfl; exact hdr hx

theorem flush_clean' (hu : g.c.UniqueAssigns) (h : Heap) (st : RState VV)
    (hran : ∀ r, st.ran r = false) (hd : ∀ r, st.dirty r = true → r ∈ g.c.order) :
    ∀ r, (flush veq g.c.order (g.body h) st).dirty r = false := by
  cases ho : orderReactiveStatements g.c.rstmts with
  | error e =>
    have : g.c.order = [] := by unfold Comp.order; rw [ho]
    intro r
    rw [this]
    simp only [flush, pass, List.foldl_nil]
    cases hr : st.dirty r
    · rfl
    · have := hd r hr; simp_all
  | ok o =>
    have he : g.c.order = o := by unfold Comp.order; rw [ho]
    have hw : ∀ r ∈ g.c.rstmts, ∀ env w, w ∈ g.body h r env → w.1 ∈ r.assigns := ?_
    · have h1 := pass1_ran (by rw [he, ho]) hw hu g.c.order [] st (by simp)
        (fun x hx => by rw [hran x] at hx; cases hx) (fun x hx => ⟨hd x hx, Or.inl (hd x hx)⟩)
      exact fun r => (pass2_spec veq g.c.order (g.body h) g.c.order _ h1).2.2 r
    intro r hr env w hw
    simp only [Comp.rstmts, List.mem_map, Prod.exists] at hr
    obtain ⟨s, i, hs, rfl⟩ := hr
    have hi := (List.mem_zipIdx_iff_getElem?.mp hs)
    simp only at hi
    simp only [Cfg.body, stmtOf, hi] at hw ⊢
    cases s <;> simp_all [Stmt.reactiveRefs, dedup]

/-- Between events no reactive statement is waiting to run. -/
theorem reach_clean (hu : g.c.UniqueAssigns) {m : MState} (h : Reach g m) :
    ∀ r, m.rs.ran r = false ∧ m.rs.dirty r = false := by
  induction h with
  | mount =>
    intro r
    exact ⟨rfl, flush_clean' hu _ _ (fun _ => rfl) (fun r h => by simpa [initial] using h) r⟩
  | @step m ev _ ih =>
    intro r
    have hs := steps_fire (g := g) m ev
    refine ⟨rfl, flush_clean' hu _ _ (fun r => ?_) (fun r h => ?_) r⟩
    · rw [hs.core.ran]; exact (ih r).1
    · rcases hs.core.dirty r h with h | h
      · have := (ih r).2; simp only [MState.start] at h; rw [this] at h; cases h
      · exact h.1

end

end SvelteLegacy.Pkg91AnnexBLegacy04
