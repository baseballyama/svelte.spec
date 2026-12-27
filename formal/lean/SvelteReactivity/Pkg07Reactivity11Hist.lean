/-
  Annex D.1, package 07-reactivity-11: what a teardown sees, said in terms of the history.

  The definitions here speak about histories (`Ev`) only: which writes and which batches come before a
  read, and in which flush. `Undone vals A i o` says what the teardown view of the flush in progress
  after the history `A` does with source `i`: `o = some v` if it undoes writes to it, the value shown
  being `v`, and `o = none` if a teardown sees the present value. Each clause is one sentence of
  reactivity.inv.teardown-view. `Undone.sound` proves that the views are so, `Undone.total` that the
  clauses cover every source at every moment, and `Undone.unique` that they never disagree.

  Clause references: sec-teardown-view, sec-flushbatch, sec-processbatch, sec-recordpreviousvalue,
  sec-teardownwrite, reactivity.inv.teardown-view.
-/
import SvelteReactivity.Pkg07Reactivity11Sim

namespace SvelteReactivity.Pkg07Reactivity11

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Nesting -/

/-- The number of flushes in progress after the events `l`, when `n` of them were in progress before;
  `none` if one of these ends in `l` that `n` does not count. -/
def lvl : Nat → List (Ev V) → Option Nat
  | n, [] => some n
  | n, .openF _ :: l => lvl (n + 1) l
  | 0, .closeF :: _ => none
  | n + 1, .closeF :: l => lvl n l
  | n, .rd _ _ :: l => lvl n l
  | n, .tw _ _ _ :: l => lvl n l
  | n, .uw _ _ _ :: l => lvl n l
  | n, .batch _ :: l => lvl n l
  | n, .drop :: l => lvl n l
  | n, .next _ :: l => lvl n l

/-- The events of `l` that happened in the flush in progress at the end of `l` itself: not in a flush
  that was nested in it and has ended, and not before it started. An event is one of them if every flush
  that started after it has ended and no other has. -/
def own : List (Ev V) → List (Ev V)
  | [] => []
  | e :: l => if lvl 0 l = some 0 then e :: own l else own l

/-- The history before the batch `b` was created (sec-ensurebatch): before all its writes. -/
def before (b : Nat) : List (Ev V) → List (Ev V)
  | [] => []
  | .batch b' :: l => if b' = b then [] else .batch b' :: before b l
  | e :: l => e :: before b l

/-- The history since the batch `b` was created. -/
def since (b : Nat) : List (Ev V) → List (Ev V)
  | [] => []
  | .batch b' :: l => if b' = b then l else since b l
  | _ :: l => since b l

/-- The values that the sources have after the history `A`. -/
def now (vals : Nat → V) (A : List (Ev V)) : Nat → V := (tr vals A).now

/-- Batch `b` has a write to source `i` (sec-reactivity-batches), made by any code. -/
def Wrote (b i : Nat) (A : List (Ev V)) : Prop := ∃ w, .uw b i w ∈ A ∨ .tw (some b) i w ∈ A

/-- A teardown wrote source `i`, also with the value that it had (sec-teardownwrite). -/
def TdW (i : Nat) (A : List (Ev V)) : Prop := ∃ b w, .tw b i w ∈ A

/-- Other code wrote source `i` and changed it. -/
def EffW (i : Nat) (A : List (Ev V)) : Prop := ∃ b w, .uw b i w ∈ A

/-- **What the teardown view does with source `i`** after the history `A`, in the flush that started
  last and has not ended (reactivity.inv.teardown-view). `A = A1 ++ openF b :: M` with
  `lvl 0 M = some 0` says that `M` is the history of this flush, which started with batch `b`;
  `own M` leaves out what happened in the flushes nested in it that have ended.

  * `td`: a teardown wrote the source, here or in a nested flush, and no effect of this flush has
    written it since: a teardown sees the present value;
  * `eff`: an effect of this flush wrote the source last, into batch `b'`, and the flush has not gone on
    to a batch after `b'`: it shows the value from before `b'`;
  * `over`: the flush has gone on to another batch since: the present value;
  * `first`: nothing of this wrote it, and the flush is processing its first batch, which had written
    the source before the flush started: the value from before this batch;
  * `inherit`: the same, but the batch had not written it: what the enclosing flush showed;
  * `outer`: the same, and no flush was in progress: the present value;
  * `later`: nothing of this wrote it, and the flush is processing a later batch: the present value. -/
inductive Undone (vals : Nat → V) : List (Ev V) → Nat → Option V → Prop
  | td {A A1 M X Y : List (Ev V)} {b i : Nat} {x : Option Nat} {w : V} :
      A = A1 ++ .openF b :: M → lvl 0 M = some 0 → M = X ++ .tw x i w :: Y → ¬ TdW i Y → ¬ EffW i (own Y) →
      Undone vals A i none
  | eff {A A1 M X Y : List (Ev V)} {b b' i : Nat} {w : V} :
      A = A1 ++ .openF b :: M → lvl 0 M = some 0 → M = X ++ .uw b' i w :: Y → lvl 0 Y = some 0 →
      ¬ TdW i Y → ¬ EffW i (own Y) → (∀ c, .next c ∈ own Y → c = b') →
      Undone vals A i (some (now vals (before b' A) i))
  | over {A A1 M X Y : List (Ev V)} {b b' c i : Nat} {w : V} :
      A = A1 ++ .openF b :: M → lvl 0 M = some 0 → M = X ++ .uw b' i w :: Y → lvl 0 Y = some 0 →
      ¬ TdW i Y → ¬ EffW i (own Y) → .next c ∈ own Y → c ≠ b' → Undone vals A i none
  | first {A A1 M : List (Ev V)} {b i : Nat} :
      A = A1 ++ .openF b :: M → lvl 0 M = some 0 → ¬ TdW i M → ¬ EffW i (own M) → (∀ c, .next c ∉ own M) →
      Wrote b i A1 → Undone vals A i (some (now vals (before b A) i))
  | inherit {A A1 M : List (Ev V)} {b i : Nat} {o : Option V} :
      A = A1 ++ .openF b :: M → lvl 0 M = some 0 → ¬ TdW i M → ¬ EffW i (own M) → (∀ c, .next c ∉ own M) →
      ¬ Wrote b i A1 → Undone vals A1 i o → Undone vals A i o
  | outer {A A1 M : List (Ev V)} {b i : Nat} :
      A = A1 ++ .openF b :: M → lvl 0 M = some 0 → ¬ TdW i M → ¬ EffW i (own M) → (∀ c, .next c ∉ own M) →
      ¬ Wrote b i A1 → lvl 0 A1 = some 0 → Undone vals A i none
  | later {A A1 M : List (Ev V)} {b c i : Nat} :
      A = A1 ++ .openF b :: M → lvl 0 M = some 0 → ¬ TdW i M → ¬ EffW i (own M) → .next c ∈ own M →
      Undone vals A i none

/-! ### Lemmas on nesting -/

theorem lvl_append : ∀ (n : Nat) (A B : List (Ev V)), lvl n (A ++ B) = (lvl n A).bind (fun m => lvl m B)
  | n, [], B => rfl
  | n, .openF _ :: l, B => by simp only [List.cons_append, lvl]; exact lvl_append _ l B
  | 0, .closeF :: _, _ => rfl
  | n + 1, .closeF :: l, B => by simp only [List.cons_append, lvl]; exact lvl_append _ l B
  | n, .rd _ _ :: l, B => by simp only [List.cons_append, lvl]; exact lvl_append _ l B
  | n, .tw _ _ _ :: l, B => by simp only [List.cons_append, lvl]; exact lvl_append _ l B
  | n, .uw _ _ _ :: l, B => by simp only [List.cons_append, lvl]; exact lvl_append _ l B
  | n, .batch _ :: l, B => by simp only [List.cons_append, lvl]; exact lvl_append _ l B
  | n, .drop :: l, B => by simp only [List.cons_append, lvl]; exact lvl_append _ l B
  | n, .next _ :: l, B => by simp only [List.cons_append, lvl]; exact lvl_append _ l B

theorem lvl_shift : ∀ (l : List (Ev V)) (n k m : Nat), lvl n l = some m → lvl (n + k) l = some (m + k)
  | [], n, k, m, h => by simp only [lvl, Option.some.injEq] at h ⊢; rw [h]
  | .openF _ :: l, n, k, m, h => by
    simp only [lvl] at h ⊢; have := lvl_shift l _ k m h; rwa [Nat.add_right_comm] at this
  | .closeF :: l, 0, k, m, h => by simp [lvl] at h
  | .closeF :: l, n + 1, k, m, h => by
    simp only [lvl] at h; rw [Nat.add_right_comm]; simp only [lvl]; exact lvl_shift l _ k m h
  | .rd _ _ :: l, n, k, m, h => by simp only [lvl] at h ⊢; exact lvl_shift l _ k m h
  | .tw _ _ _ :: l, n, k, m, h => by simp only [lvl] at h ⊢; exact lvl_shift l _ k m h
  | .uw _ _ _ :: l, n, k, m, h => by simp only [lvl] at h ⊢; exact lvl_shift l _ k m h
  | .batch _ :: l, n, k, m, h => by simp only [lvl] at h ⊢; exact lvl_shift l _ k m h
  | .drop :: l, n, k, m, h => by simp only [lvl] at h ⊢; exact lvl_shift l _ k m h
  | .next _ :: l, n, k, m, h => by simp only [lvl] at h ⊢; exact lvl_shift l _ k m h

/-- If a suffix is balanced, it is balanced from the level at which it starts. -/
theorem lvl_zero {l : List (Ev V)} {n : Nat} (h : lvl n l = some 0) (h0 : lvl 0 l = some 0) : n = 0 := by
  have := lvl_shift l 0 n 0 h0
  rw [Nat.zero_add, h] at this
  simpa using this.symm

theorem mem_own {l : List (Ev V)} {e : Ev V} :
    e ∈ own l ↔ ∃ X Y, l = X ++ e :: Y ∧ lvl 0 Y = some 0 := by
  induction l with
  | nil => simp [own]
  | cons a l ih =>
    constructor
    · intro h
      unfold own at h
      split at h
      · rename_i h0
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨[], l, rfl, h0⟩
        · obtain ⟨X, Y, rfl, h2⟩ := ih.mp h; exact ⟨a :: X, Y, rfl, h2⟩
      · obtain ⟨X, Y, rfl, h2⟩ := ih.mp h; exact ⟨a :: X, Y, rfl, h2⟩
    · rintro ⟨X, Y, h1, h2⟩
      unfold own
      cases X with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [ite_eq_left h2]; exact List.mem_cons_self ..
      | cons x X =>
        simp only [List.cons_append, List.cons.injEq] at h1
        obtain ⟨rfl, h1⟩ := h1
        have := ih.mpr ⟨X, Y, h1, h2⟩
        split
        · exact List.mem_cons_of_mem _ this
        · exact this

theorem own_mem {l : List (Ev V)} {e : Ev V} (h : e ∈ own l) : e ∈ l := by
  obtain ⟨X, Y, rfl, _⟩ := mem_own.mp h; simp

theorem own_cons {l : List (Ev V)} {a e : Ev V} (h : e ∈ own l) : e ∈ own (a :: l) := by
  obtain ⟨X, Y, rfl, h2⟩ := mem_own.mp h; exact mem_own.mpr ⟨a :: X, Y, rfl, h2⟩

/-! ### The entries along a history -/

/-- The entries after some events. -/
abbrev runT (t : Tr V) (M : List (Ev V)) : Tr V := M.foldl Tr.step t

theorem out_shape (E L : List (Nat × (Nat → Option (Nat × V)))) (b i : Nat) (e : Nat → Option (Nat × V)) :
    (E ++ (b, e) :: L).map (fun p => (p.1, fset p.2 i none)) =
      E.map (fun p => (p.1, fset p.2 i none)) ++ (b, fset e i none) :: L.map (fun p => (p.1, fset p.2 i none)) := by
  simp

/-- **The entry of a source along the history `M` of a flush**, from a moment at which `d` flushes were
  nested in it (`E` are their entries) to one at which it is the innermost one again: while no effect of
  the flush itself writes the source, its entry stays or is removed; and it stays if no teardown writes
  the source and the flush goes on to no other batch than the one of the entry. -/
theorem stay (i : Nat) : ∀ (M : List (Ev V)) (t : Tr V) (E L : List (Nat × (Nat → Option (Nat × V)))) (b : Nat)
    (e : Nat → Option (Nat × V)), t.ents = E ++ (b, e) :: L → lvl E.length M = some 0 →
    ∃ b' e' L', (runT t M).ents = (b', e') :: L' ∧ ((∀ c, .next c ∉ own M) → b' = b) ∧
      (¬ EffW i (own M) → (e' i = e i ∨ e' i = none) ∧
        (¬ TdW i M → (∀ x, e i = some x → ∀ c, .next c ∈ own M → c = x.1) → e' i = e i))
  | [], t, E, L, b, e, ht, hl => by
    have : E = [] := by simp only [lvl, Option.some.injEq] at hl; exact List.length_eq_zero_iff.mp hl
    subst this
    exact ⟨b, e, L, ht, fun _ => rfl, fun _ => ⟨Or.inl rfl, fun _ _ => rfl⟩⟩
  | a :: M, t, E, L, b, e, ht, hl => by
    -- an event that is not one of the flush itself, and does not remove the entry
    have key : ∀ (E1 L1 : List (Nat × (Nat → Option (Nat × V)))), (t.step a).ents = E1 ++ (b, e) :: L1 →
        lvl E1.length M = some 0 → _ := fun E1 L1 h1 h2 => stay i M (t.step a) E1 L1 b e h1 h2
    have lift : ∀ {t1 : Tr V}, t1 = t.step a → (∃ b' e' L', (runT t1 M).ents = (b', e') :: L' ∧
        ((∀ c, .next c ∉ own M) → b' = b) ∧
        (¬ EffW i (own M) → (e' i = e i ∨ e' i = none) ∧
          (¬ TdW i M → (∀ x, e i = some x → ∀ c, .next c ∈ own M → c = x.1) → e' i = e i))) →
        ∃ b' e' L', (runT t (a :: M)).ents = (b', e') :: L' ∧ ((∀ c, .next c ∉ own (a :: M)) → b' = b) ∧
        (¬ EffW i (own (a :: M)) → (e' i = e i ∨ e' i = none) ∧
          (¬ TdW i (a :: M) → (∀ x, e i = some x → ∀ c, .next c ∈ own (a :: M) → c = x.1) → e' i = e i)) := by
      rintro t1 rfl ⟨b', e', L', h1, h2, h3⟩
      refine ⟨b', e', L', h1, fun h => h2 (fun c hc => h c (own_cons hc)), fun h => ?_⟩
      obtain ⟨h4, h5⟩ := h3 (fun ⟨x, w, hw⟩ => h ⟨x, w, own_cons hw⟩)
      exact ⟨h4, fun h6 h7 => h5 (fun ⟨x, w, hw⟩ => h6 ⟨x, w, List.mem_cons_of_mem _ hw⟩)
        (fun x hx c hc => h7 x hx c (own_cons hc))⟩
    cases a with
    | rd s v => exact lift rfl (key E L ht hl)
    | batch x => exact lift rfl (key E L ht hl)
    | drop => exact lift rfl (key E L ht hl)
    | openF x => exact lift rfl (key (_ :: E) L (by show _ :: t.ents = _; rw [ht]; rfl) hl)
    | closeF =>
      cases E with
      | nil => simp [lvl] at hl
      | cons p E => exact lift rfl (key E L (by show t.ents.tail = _; rw [ht]; rfl) hl)
    | tw x j w =>
      -- the entry of source `j` leaves every view
      obtain ⟨b', e', L', h1, h2, h3⟩ := stay i M (t.step (.tw x j w)) (E.map (fun p => (p.1, fset p.2 j none)))
        (L.map (fun p => (p.1, fset p.2 j none))) b (fset e j none)
        (by show t.ents.map _ = _; rw [ht, out_shape]) (by rw [List.length_map]; exact hl)
      refine ⟨b', e', L', h1, fun h => h2 (fun c hc => h c (own_cons hc)), fun h => ?_⟩
      obtain ⟨h4, h5⟩ := h3 (fun ⟨x, w, hw⟩ => h ⟨x, w, own_cons hw⟩)
      by_cases hj : i = j
      · subst hj
        rw [fset_same] at h4
        refine ⟨Or.inr (h4.elim id id), fun h6 => absurd ⟨x, w, List.mem_cons_self ..⟩ h6⟩
      · rw [fset_ne _ _ hj] at h4 h5
        exact ⟨h4, fun h6 h7 => h5 (fun ⟨x, w, hw⟩ => h6 ⟨x, w, List.mem_cons_of_mem _ hw⟩)
          (fun x hx c hc => h7 x hx c (own_cons hc))⟩
    | uw x j w =>
      cases E with
      | cons p E =>
        obtain ⟨p1, p2⟩ := p
        exact lift rfl (key ((p1, fset p2 j (some (x, t.sts x j))) :: E) L
          (by show (match t.ents with | [] => [] | (p, e) :: l => (p, fset e j (some (x, t.sts x j))) :: l) = _
              rw [ht]; rfl) hl)
      | nil =>
        have h0 : lvl 0 M = some 0 := hl
        obtain ⟨b', e', L', h1, h2, h3⟩ := stay i M (t.step (.uw x j w)) [] L b (fset e j (some (x, t.sts x j)))
          (by show (match t.ents with | [] => [] | (p, e) :: l => (p, fset e j (some (x, t.sts x j))) :: l) = _
              rw [ht]; rfl) hl
        refine ⟨b', e', L', h1, fun h => h2 (fun c hc => h c (own_cons hc)), fun h => ?_⟩
        have hj : i ≠ j := by
          rintro rfl; exact h ⟨x, w, mem_own.mpr ⟨[], M, rfl, h0⟩⟩
        obtain ⟨h4, h5⟩ := h3 (fun ⟨x, w, hw⟩ => h ⟨x, w, own_cons hw⟩)
        rw [fset_ne _ _ hj] at h4 h5
        exact ⟨h4, fun h6 h7 => h5 (fun ⟨x, w, hw⟩ => h6 ⟨x, w, List.mem_cons_of_mem _ hw⟩)
          (fun x hx c hc => h7 x hx c (own_cons hc))⟩
    | next x =>
      cases E with
      | cons p E =>
        obtain ⟨p1, p2⟩ := p
        exact lift rfl (key ((x, fun i => match p2 i with
            | some (b', v) => if b' = x then some (b', v) else none
            | none => none) :: E) L
          (by show (match t.ents with
                | [] => []
                | (_, e) :: l => (x, fun i => match e i with
                    | some (b', v) => if b' = x then some (b', v) else none
                    | none => none) :: l) = _
              rw [ht]; rfl) hl)
      | nil =>
        have h0 : lvl 0 M = some 0 := hl
        have hown : Ev.next x ∈ own (.next x :: M) := mem_own.mpr ⟨[], M, rfl, h0⟩
        obtain ⟨b', e', L', h1, h2, h3⟩ := stay i M (t.step (.next x)) [] L x (fun i => match e i with
            | some (b', v) => if b' = x then some (b', v) else none
            | none => none)
          (by show (match t.ents with
                | [] => []
                | (_, e) :: l => (x, fun i => match e i with
                    | some (b', v) => if b' = x then some (b', v) else none
                    | none => none) :: l) = _
              rw [ht]; rfl) hl
        refine ⟨b', e', L', h1, fun h => absurd hown (h x), fun h => ?_⟩
        obtain ⟨h4, h5⟩ := h3 (fun ⟨x, w, hw⟩ => h ⟨x, w, own_cons hw⟩)
        cases he : e i with
        | none =>
          rw [he] at h4 h5
          refine ⟨h4, fun h6 h7 => h5 (fun ⟨x, w, hw⟩ => h6 ⟨x, w, List.mem_cons_of_mem _ hw⟩) (fun x hx => by cases hx)⟩
        | some y =>
          obtain ⟨b1, v1⟩ := y
          rw [he] at h4 h5
          dsimp only at h4 h5
          split at h4
          · rename_i hb1
            rw [ite_eq_left hb1] at h5
            exact ⟨h4, fun h6 h7 => h5 (fun ⟨x, w, hw⟩ => h6 ⟨x, w, List.mem_cons_of_mem _ hw⟩)
              (fun x hx c hc => h7 x hx c (own_cons hc))⟩
          · rename_i hb1
            exact ⟨Or.inr (h4.elim id id), fun _ h7 => absurd (h7 _ rfl x hown).symm hb1⟩
  termination_by M => M.length

end SvelteReactivity.Pkg07Reactivity11
