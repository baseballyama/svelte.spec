/-
  Annex D.12 (SvelteElements): the reference store on an array, for running the programs of
  `RendererBlocks.lean` (sec-annex-d-elements-rblocks).

  `execRefX` runs on stores that are functions built by composing the operations of
  `SvelteElements.Store`; evaluated by `lean --run`, a lookup in such a store looks the previous
  stores up again, so the cost of a run grows exponentially with its number of operations.
  `AStore` keeps the records in an array, with the operations of `Store`, and `execA` runs the
  operations of mount and update programs on it. `execA_sound` proves that `execA` computes what
  `execRefX` computes: when `execA` completes, `execRefX` completes on the same store with the same
  number of variables, and the store it leaves is the one `execA` leaves (`AStore.toStore`). The
  front end of the generated tests (`tools/lean-elements-blocks-run.lean`) uses `execA`.
-/
import SvelteElements.RendererBlocks

namespace SvelteElements.Ext.Blk

open SvelteElements SvelteElements.Ext

set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The records of a store, in an array indexed by node (sec-annex-d-elements-rblocks). -/
structure AStore where
  arr : Array (Option (Rec Nat String))

/-- The record of a node (sec-annex-d-elements-rblocks). -/
def AStore.get (a : AStore) (m : Nat) : Option (Rec Nat String) := (a.arr[m]?).getD none

/-- The store that an array store stands for (sec-annex-d-elements-rblocks). -/
def AStore.toStore (a : AStore) : Store Nat String := fun m => a.get m

/-- `Store.upd` (sec-annex-d-elements-rblocks). -/
def AStore.upd (a : AStore) (n : Nat) (f : Rec Nat String → Rec Nat String) : AStore :=
  ⟨a.arr.modify n (fun o => o.map f)⟩

/-- `Store.alloc` (sec-annex-d-elements-rblocks). -/
def AStore.alloc (a : AStore) (n : Nat) (k : Kind String) : AStore :=
  let b := if n < a.arr.size then a.arr else a.arr ++ (List.replicate (n + 1 - a.arr.size) none).toArray
  ⟨b.set! n (some ⟨k, [], none⟩)⟩

/-- `Store.detach` (sec-annex-d-elements-rblocks). -/
def AStore.detach (a : AStore) (c : Nat) : AStore :=
  match a.get c with
  | some ⟨_, _, some p⟩ =>
    (a.upd p fun r => { r with children := eraseN c r.children }).upd c fun r => { r with parent := none }
  | _ => a

/-- `Store.insert` (sec-annex-d-elements-rblocks). -/
def AStore.insert (a : AStore) (p c : Nat) (an : Option Nat) : AStore :=
  ((a.detach c).upd p fun r => { r with children := insBefore c an r.children }).upd c
    fun r => { r with parent := some p }

/-- `Store.insertX` (sec-annex-d-elements-rblocks). -/
def AStore.insertX (a : AStore) (p c : Nat) (an : Option Nat) : AStore :=
  match a.get c with
  | some r =>
    match r.kind with
    | .fragment => r.children.foldl (fun t ch => t.insert p ch an) a
    | _ => if an = some c then a else a.insert p c an
  | none => a

/-- `execRefX` on the array store, for the operations of mount and update programs (no read, no
    connection, no boundary, every listener `ok`); any other operation gives none
    (sec-annex-d-elements-rblocks). -/
def execA {E : Type} : XProg String E → AStore × List (Reg Nat) → Nat → List (Out String E) →
    Option (AStore × Nat)
  | .done, B, len, _ => some (B.1, len)
  | .create k next, B, len, τ => execA next (B.1.alloc len k.kind, B.2) (len + 1) τ
  | .setText x t next, B, len, τ =>
    if B.1.toStore.hasType x [.text] then
      execA next (B.1.upd x fun r => { r with kind := r.kind.withText t }, B.2) len τ else none
  | .setAttribute x k v next, B, len, τ =>
    if B.1.toStore.hasType x [.element] then
      execA next (B.1.upd x fun r => { r with kind := r.kind.withAttr k v }, B.2) len τ else none
  | .removeAttribute x k next, B, len, τ =>
    if B.1.toStore.hasType x [.element] then
      execA next (B.1.upd x fun r => { r with kind := r.kind.withoutAttr k }, B.2) len τ else none
  | .insert p x an next, B, len, τ =>
    if B.1.toStore.okInsertX p x an then execA next (B.1.insertX p x an, B.2) len τ else none
  | .remove x next, B, len, τ =>
    if B.1.toStore.hasType x [.fragment, .element, .text, .comment] then
      execA next (B.1.detach x, B.2) len τ
    else none
  | .addListener x t c l next, B, len, τ =>
    if B.1.toStore.hasType x [.element] then
      match τ with
      | .ok :: τ' => execA next (B.1, B.2 ++ [(x, t, c, l)]) len τ'
      | _ => none
    else none
  | _, _, _, _ => none

/-! ## The array store is the store -/

theorem toStore_upd (a : AStore) (n : Nat) (f : Rec Nat String → Rec Nat String) :
    (a.upd n f).toStore = a.toStore.upd n f := by
  funext m
  simp only [AStore.toStore, AStore.get, AStore.upd, Store.upd, Array.getElem?_modify]
  by_cases h : m = n
  · subst h; cases a.arr[m]? <;> simp
  · have : ¬ n = m := fun e => h e.symm
    simp [h, this]

theorem toStore_alloc (a : AStore) (n : Nat) (k : Kind String) :
    (a.alloc n k).toStore = a.toStore.alloc n k := by
  funext m
  simp only [AStore.toStore, AStore.get, AStore.alloc, Store.alloc]
  have hb : ∀ (b : Array (Option (Rec Nat String))), n < b.size →
      (b.set! n (some ⟨k, [], none⟩))[m]? = if m = n then some (some ⟨k, [], none⟩) else b[m]? := by
    intro b hn
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases h : m = n
    · subst h; simp [hn]
    · have : ¬ n = m := fun e => h e.symm
      simp [h, this]
  split
  · rename_i hn
    rw [hb _ hn]
    by_cases h : m = n <;> simp [h]
  · rename_i hn
    rw [hb _ (by simp; omega)]
    by_cases h : m = n
    · simp [h]
    · simp only [h, ite_false, Array.getElem?_append]
      split
      · rfl
      · rename_i hm
        have : a.arr[m]? = none := by simp; omega
        rw [this]
        simp only [Option.getD_none]
        simp only [List.toArray_replicate, Array.getElem?_replicate]
        split <;> rfl

theorem toStore_detach (a : AStore) (c : Nat) : (a.detach c).toStore = a.toStore.detach c := by
  have hg : a.get c = a.toStore c := rfl
  unfold AStore.detach Store.detach
  rw [hg]
  cases h : a.toStore c with
  | none => rfl
  | some r =>
    obtain ⟨k, ch, par⟩ := r
    cases par with
    | none => rfl
    | some q => simp only [toStore_upd]

theorem toStore_insert (a : AStore) (p c : Nat) (an : Option Nat) :
    (a.insert p c an).toStore = a.toStore.insert p c an := by
  simp only [AStore.insert, Store.insert, toStore_upd, toStore_detach]

theorem toStore_foldl_insert (p : Nat) (an : Option Nat) : ∀ (l : List Nat) (a : AStore),
    (l.foldl (fun t ch => t.insert p ch an) a).toStore = l.foldl (fun t ch => t.insert p ch an) a.toStore
  | [], _ => rfl
  | ch :: l, a => by
    simp only [List.foldl_cons]
    rw [toStore_foldl_insert p an l, toStore_insert]

theorem toStore_insertX (a : AStore) (p c : Nat) (an : Option Nat) :
    (a.insertX p c an).toStore = a.toStore.insertX p c an := by
  have hg : a.get c = a.toStore c := rfl
  unfold AStore.insertX Store.insertX
  rw [hg]
  cases h : a.toStore c with
  | none => rfl
  | some r =>
    obtain ⟨k, ch, par⟩ := r
    cases k with
    | fragment => exact toStore_foldl_insert p an _ a
    | _ => by_cases han : an = some c <;> simp [han, toStore_insert]

/-- **`execA` computes `execRefX`** (sec-renderer-objects; sec-annex-d-elements-rblocks): when
    `execA` runs a program to completion on an array store, `execRefX` runs it to completion on
    the store that the array stands for, with the same number of variables, and leaves the store
    that the resulting array stands for. -/
theorem execA_sound {E : Type} : ∀ (prog : XProg String E) (a : AStore) (R : List (Reg Nat)) (len : Nat)
    (τ : List (Out String E)) (a' : AStore) (len' : Nat), execA prog (a, R) len τ = some (a', len') →
    ∃ R' τ', execRefX prog (a.toStore, R) len τ = some ((a'.toStore, R'), len', none, τ')
  | .done, a, R, len, τ, a', len', h => by
    simp only [execA, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨R, τ, rfl⟩
  | .create k next, a, R, len, τ, a', len', h => by
    simp only [execA] at h
    obtain ⟨R', τ', h'⟩ := execA_sound next _ R _ τ a' len' h
    rw [toStore_alloc] at h'
    exact ⟨R', τ', by simpa [execRefX] using h'⟩
  | .setText x t next, a, R, len, τ, a', len', h => by
    simp only [execA] at h
    split at h
    · rename_i hty
      obtain ⟨R', τ', h'⟩ := execA_sound next _ R _ τ a' len' h
      rw [toStore_upd] at h'
      exact ⟨R', τ', by simpa [execRefX, hty, Store.setText] using h'⟩
    · cases h
  | .setAttribute x k v next, a, R, len, τ, a', len', h => by
    simp only [execA] at h
    split at h
    · rename_i hty
      obtain ⟨R', τ', h'⟩ := execA_sound next _ R _ τ a' len' h
      rw [toStore_upd] at h'
      exact ⟨R', τ', by simpa [execRefX, hty, Store.setAttribute] using h'⟩
    · cases h
  | .removeAttribute x k next, a, R, len, τ, a', len', h => by
    simp only [execA] at h
    split at h
    · rename_i hty
      obtain ⟨R', τ', h'⟩ := execA_sound next _ R _ τ a' len' h
      rw [toStore_upd] at h'
      exact ⟨R', τ', by simpa [execRefX, hty, Store.removeAttribute] using h'⟩
    · cases h
  | .insert p x an next, a, R, len, τ, a', len', h => by
    simp only [execA] at h
    split at h
    · rename_i hty
      obtain ⟨R', τ', h'⟩ := execA_sound next _ R _ τ a' len' h
      rw [toStore_insertX] at h'
      exact ⟨R', τ', by simpa [execRefX, hty] using h'⟩
    · cases h
  | .remove x next, a, R, len, τ, a', len', h => by
    simp only [execA] at h
    split at h
    · rename_i hty
      obtain ⟨R', τ', h'⟩ := execA_sound next _ R _ τ a' len' h
      rw [toStore_detach] at h'
      exact ⟨R', τ', by simpa [execRefX, hty, Store.remove] using h'⟩
    · cases h
  | .addListener x t c l next, a, R, len, τ, a', len', h => by
    simp only [execA] at h
    split at h
    · rename_i hty
      split at h
      · rename_i τ'' 
        obtain ⟨R', τ', h'⟩ := execA_sound next _ _ _ _ a' len' h
        exact ⟨R', τ', by simpa [execRefX, hty] using h'⟩
      · cases h
    · cases h
  | .getNodeType _ _, _, _, _, _, _, _, h => by simp [execA] at h
  | .getText _ _, _, _, _, _, _, _, h => by simp [execA] at h
  | .getAttribute _ _ _, _, _, _, _, _, _, h => by simp [execA] at h
  | .hasAttribute _ _ _, _, _, _, _, _, _, h => by simp [execA] at h
  | .getFirstChild _ _, _, _, _, _, _, _, h => by simp [execA] at h
  | .getLastChild _ _, _, _, _, _, _, _, h => by simp [execA] at h
  | .getNextSibling _ _, _, _, _, _, _, _, h => by simp [execA] at h
  | .getParent _ _, _, _, _, _, _, _, h => by simp [execA] at h
  | .removeListener _ _ _ _ _, _, _, _, _, _, _, h => by simp [execA] at h
  | .connect _ _ _, _, _, _, _, _, _, h => by simp [execA] at h
  | .raise _, _, _, _, _, _, _, h => by simp [execA] at h
  | .boundary _ _ _, _, _, _, _, _, _, h => by simp [execA] at h

end SvelteElements.Ext.Blk
