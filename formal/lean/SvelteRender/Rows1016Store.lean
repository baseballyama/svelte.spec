/-
  Annex D.6 (SvelteRender), rows 10, 14, 15 and 16 (sec-annex-d-render-rows-1016): the store of
  component context records of the update machine (`SvelteRender/Rows1016Machine.lean`).

  The instance tree of `SvelteRender/ComponentsTree.lean` carries the [[Contexts]] of the
  ancestors of an instance as a list (`chain`) and computes GetContextMap with `inherit`. The
  machine keeps the context records in a store with [[Parent]] links and walks them
  (sec-getcontextmap step 3). This file proves that the walk is `inherit` of the chain that the
  links give (`nearest_chain`), that the chain of a record does not change when records are
  added or when a later record changes (`chainOf_ext`), and that the store of the caller of
  `mount` gives the chain of the caller (`chain_storeOf`).
-/
import SvelteRender.Rows1016Machine

namespace SvelteRender.Upd

open SvelteRender.Comp

set_option linter.unusedSectionVars false

variable {K V : Type}

/-- Every [[Parent]] link of the store goes to an earlier record: a parent context is created
    before its children (sec-instantiatecomponent step 2, sec-mount step 2.b). -/
abbrev WF (store : Store K V) : Prop :=
  ∀ (i : Nat) (rec : CRec K V), store[i]? = some rec → ∀ j, rec.parent = some j → j < i

/-- The records of `store` up to index `n` are those of `store'` (sec-component-context-record:
    [[Parent]] and [[Contexts]] of each record). -/
def Agree (n : Nat) (store store' : Store K V) : Prop :=
  ∀ i, i ≤ n → store'[i]? = store[i]?

/-- `store'` extends `store`: it has every record of `store`, unchanged, and maybe more
    (the context records of the instances created since, sec-instantiatecomponent step 2). -/
def Ext (store store' : Store K V) : Prop :=
  store.length ≤ store'.length ∧ ∀ i, i < store.length → store'[i]? = store[i]?

theorem Ext.refl (store : Store K V) : Ext store store := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Ext.trans {a b c : Store K V} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => by rw [h2.2 i (Nat.lt_of_lt_of_le hi h1.1), h1.2 i hi]⟩

theorem Ext.append (store : Store K V) (l : Store K V) : Ext store (store ++ l) :=
  ⟨by simp, fun i hi => List.getElem?_append_left hi⟩

theorem Ext.agree {store store' : Store K V} (h : Ext store store') {n : Nat} (hn : n < store.length) :
    Agree n store store' :=
  fun i hi => h.2 i (by omega)

/-- `chainOf` reads only the records up to its index. -/
theorem chainOf_agree {store store' : Store K V} : ∀ (n : Nat), Agree n store store' →
    chainOf store' n = chainOf store n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ha
    rw [chainOf, chainOf, ha n (Nat.le_refl _)]
    cases h : store[n]? with
    | none => rfl
    | some rec =>
      simp only
      cases hp : rec.parent with
      | none => rfl
      | some j =>
        simp only
        split
        · rename_i hj
          rw [ih j hj (fun i hi => ha i (by omega))]
        · rfl

/-- `nearest` reads only the records up to its index. -/
theorem nearest_agree {store store' : Store K V} : ∀ (n : Nat), Agree n store store' →
    nearest store' n = nearest store n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ha
    rw [nearest, nearest, ha n (Nat.le_refl _)]
    cases h : store[n]? with
    | none => rfl
    | some rec =>
      simp only
      cases rec.map with
      | some m => rfl
      | none =>
        simp only
        cases hp : rec.parent with
        | none => rfl
        | some j =>
          simp only
          split
          · rename_i hj
            rw [ih j hj (fun i hi => ha i (by omega))]
          · rfl

theorem chainOf_ext {store store' : Store K V} (h : Ext store store') {n : Nat} (hn : n < store.length) :
    chainOf store' n = chainOf store n :=
  chainOf_agree n (h.agree hn)

/-- A context index that exists in the store (or none, sec-currentcomponentcontext: no current
    component context), as [[Parent]] or [[Context]] (sec-component-context-record,
    sec-createeffect step 2). -/
def CtxOk (store : Store K V) : Option Nat → Prop
  | none => True
  | some i => i < store.length

theorem CtxOk.ext {store store' : Store K V} (h : Ext store store') :
    ∀ {o : Option Nat}, CtxOk store o → CtxOk store' o
  | none, _ => trivial
  | some _, hi => Nat.lt_of_lt_of_le hi h.1

theorem chainOpt_ext {store store' : Store K V} (h : Ext store store') :
    ∀ {o : Option Nat}, CtxOk store o → chainOpt store' o = chainOpt store o
  | none, _ => rfl
  | some _, hi => chainOf_ext h hi

/-- **GetContextMap walks to `inherit` of the chain** (sec-getcontextmap step 3): the map that
    the walk along [[Parent]] finds from a context is `inherit` of the [[Contexts]] of the context
    and its ancestors, from it outwards, as the instance tree computes it. -/
theorem nearest_chain (store : Store K V) : ∀ (n : Nat), nearest store n = inherit (chainOf store n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [nearest, chainOf]
    cases h : store[n]? with
    | none => rfl
    | some rec =>
      simp only
      cases hm : rec.map with
      | some m => simp [inherit]
      | none =>
        simp only [inherit]
        cases hp : rec.parent with
        | none => rfl
        | some j =>
          simp only
          split
          · rename_i hj; exact ih j hj
          · rfl

theorem nearestOpt_chain (store : Store K V) :
    ∀ (o : Option Nat), nearestOpt store o = inherit (chainOpt store o)
  | none => rfl
  | some n => nearest_chain store n

/-- The chain of a record whose parent link goes down: its map, then the chain of its parent. -/
theorem chainOf_rec {store : Store K V} {n : Nat} {rec : CRec K V} (h : store[n]? = some rec)
    (hp : ∀ j, rec.parent = some j → j < n) :
    chainOf store n = rec.map :: chainOpt store rec.parent := by
  rw [chainOf, h]
  simp only
  cases hq : rec.parent with
  | none => rfl
  | some j => simp [hp j hq, chainOpt]

/-! ## The store of the caller of `mount` -/

theorem storeOf_length : ∀ (l : List (Option (CMap K V))), (storeOf l).length = l.length
  | [] => rfl
  | _ :: ms => by simp [storeOf, storeOf_length ms]

theorem topOf_ok (l : List (Option (CMap K V))) : CtxOk (storeOf l) (topOf l) := by
  unfold topOf
  split
  · trivial
  · rename_i n hn; show n < (storeOf l).length; rw [storeOf_length]; omega

theorem storeOf_wf : ∀ (l : List (Option (CMap K V))), WF (storeOf l)
  | [] => fun i rec h => by simp [storeOf] at h
  | m :: ms => by
    intro i rec h j hj
    simp only [storeOf] at h
    by_cases hi : i < (storeOf ms).length
    · rw [List.getElem?_append_left hi] at h
      exact storeOf_wf ms i rec h j hj
    · rw [List.getElem?_append_right (by omega)] at h
      have hi' : i - (storeOf ms).length = 0 := by
        rcases Nat.lt_or_ge i ((storeOf ms).length + 1) with h' | h'
        · omega
        · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
      rw [hi'] at h
      simp at h
      subst h
      have := topOf_ok ms
      unfold topOf at hj this
      split at hj
      · cases hj
      · rename_i n hn; cases hj; rw [storeOf_length] at hi; omega

/-- **The store of the caller gives the chain of the caller** (sec-mount step 2.b): the
    contexts of the component that calls `mount`, as records linked by [[Parent]], have the
    [[Contexts]] of the list from the innermost outwards. -/
theorem chain_storeOf : ∀ (l : List (Option (CMap K V))), chainOpt (storeOf l) (topOf l) = l
  | [] => rfl
  | m :: ms => by
    have hl : (storeOf ms).length = ms.length := storeOf_length ms
    show chainOf (storeOf (m :: ms)) ms.length = m :: ms
    have hget : (storeOf (m :: ms))[ms.length]? = some ⟨topOf ms, m⟩ := by
      simp only [storeOf]; rw [List.getElem?_append_right (by omega)]; simp [hl]
    rw [chainOf_rec hget (fun j hj => storeOf_wf (m :: ms) _ _ hget j hj)]
    simp only
    congr 1
    show chainOpt (storeOf ms ++ [⟨topOf ms, m⟩]) (topOf ms) = ms
    rw [chainOpt_ext (Ext.append (storeOf ms) _) (topOf_ok ms)]
    exact chain_storeOf ms

/-! ## Changing one record -/

theorem set_getElem?_ne {store : Store K V} {i j : Nat} (rec : CRec K V) (h : j ≠ i) :
    (store.set i rec)[j]? = store[j]? := by
  rw [List.getElem?_set]; simp [Ne.symm h]

theorem set_getElem?_eq {store : Store K V} {i : Nat} (rec : CRec K V) (h : i < store.length) :
    (store.set i rec)[i]? = some rec := by
  rw [List.getElem?_set]; simp [h]

theorem set_self {store : Store K V} {i : Nat} {rec : CRec K V} (h : store[i]? = some rec) :
    store.set i rec = store := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j = i
  · subst hj
    have hl : j < store.length := by
      rcases Nat.lt_or_ge j store.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at h; cases h
    rw [set_getElem?_eq rec hl, h]
  · exact set_getElem?_ne rec hj

theorem ext_set {store store' : Store K V} {i : Nat} (rec : CRec K V) (h : Ext store store')
    (hi : store.length ≤ i) : Ext store (store'.set i rec) :=
  ⟨by simp [h.1], fun j hj => by rw [set_getElem?_ne rec (by omega), h.2 j hj]⟩

theorem wf_set {store : Store K V} {i : Nat} {rec : CRec K V} (hw : WF store)
    (hp : ∀ j, rec.parent = some j → j < i) : WF (store.set i rec) := by
  intro j r h k hk
  by_cases hj : j = i
  · subst hj
    rw [List.getElem?_set] at h
    simp at h
    obtain ⟨_, rfl⟩ := h
    exact hp k hk
  · rw [set_getElem?_ne rec hj] at h; exact hw j r h k hk

theorem wf_append {store : Store K V} (hw : WF store) {rec : CRec K V}
    (hp : ∀ j, rec.parent = some j → j < store.length) : WF (store ++ [rec]) := by
  intro j r h k hk
  by_cases hj : j < store.length
  · rw [List.getElem?_append_left hj] at h; exact hw j r h k hk
  · rw [List.getElem?_append_right (by omega)] at h
    have : j - store.length = 0 := by
      rcases Nat.lt_or_ge j (store.length + 1) with h' | h'
      · omega
      · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
    rw [this] at h; simp at h; subst h
    have := hp k hk; omega

end SvelteRender.Upd
