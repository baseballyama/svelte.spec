/-
  Annex D.1, package 07-reactivity-06: the elements of the [[Reactions]] lists of the base machine
  (`Derived.lean`) are exactly the recorded dependencies.

  `MarkReactions` follows the [[Reactions]] lists. The invariants of `Conn.lean` say that every
  dependency of a connected reaction is in them; this file proves the converse: an element of a
  [[Reactions]] list is a connected derived, or an effect that is not destroyed, that has the signal in
  its [[Deps]] (`Ex`), and no list has an element twice (`Uniq`). So a RemoveReaction that left an
  element behind would falsify the theorems of this file.

  Clause references: sec-reactivity-connection, sec-reconnect, sec-removereaction, sec-get,
  sec-isdirty, sec-updatederived, sec-executederived, sec-commitdependencies.
-/
import SvelteReactivity.Pkg07Reactivity02Versions

namespace SvelteReactivity.Pkg07Reactivity06

open SvelteReactivity
open SvelteReactivity.Pkg07Reactivity02 (Links removeDer_links removeR_links recon_links addRx_links dropRx_links)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- Why `r` may be in `s.[[Reactions]]` (sec-reactivity-connection): a connected derived that recorded
  `s`, or an effect for which `E` holds (it is not destroyed and it recorded `s`). -/
def Edge (E : Nat → Sig → Prop) (ds : DSt V) (s : Sig) : Rx → Prop
  | .der k => ds.conn k = true ∧ s ∈ sigs (ds.deps k)
  | .eff e => E e s

/-- Every element of a [[Reactions]] list is there because of a recorded dependency, except those of
  `P`, which an operation in progress has still to remove. -/
def Ex (E : Nat → Sig → Prop) (P : Sig → Rx → Prop) (ds : DSt V) : Prop :=
  ∀ s r, r ∈ ds.rx s → Edge E ds s r ∨ P s r

/-- No exceptions. -/
def None2 : Sig → Rx → Prop := fun _ _ => False

/-- No [[Reactions]] list has an element twice (steps 3.a of sec-reconnect and 4.a of
  sec-commitdependencies). -/
def Uniq (ds : DSt V) : Prop := ∀ s, (ds.rx s).Nodup

theorem Ex.mono {E : Nat → Sig → Prop} {P Q : Sig → Rx → Prop} {ds : DSt V} (h : Ex E P ds)
    (hPQ : ∀ s r, r ∈ ds.rx s → P s r → Edge E ds s r ∨ Q s r) : Ex E Q ds := fun s r hr =>
  (h s r hr).elim Or.inl (hPQ s r hr)

/-- The dependencies of deriveds have smaller numbers (`Good.below`). -/
def Topo (ds : DSt V) : Prop := ∀ x, ∀ d ∈ ds.deps x, ∀ j, d.sig = .der j → j < x

/-! ### Uniqueness -/

theorem addRx_uniq {ds : DSt V} (h : Uniq ds) (s : Sig) (r : Rx) : Uniq (addRx ds s r) := by
  intro s'
  unfold addRx
  split
  · exact h s'
  · rename_i hn
    simp only [sset_apply]
    split
    · refine List.nodup_append.mpr ⟨h s, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb e
      rw [List.mem_singleton] at hb
      subst hb; subst e; exact hn ha
    · exact h s'

theorem dropRx_uniq {ds : DSt V} (h : Uniq ds) (s : Sig) (r : Rx) : Uniq (dropRx ds s r) := by
  intro s'
  simp only [dropRx, sset_apply]
  split
  · exact (h s).filter _
  · exact h s'

theorem removeDer_uniq (rm : Variant) (stk : Stk) : ∀ (j : Nat) (r : Rx) (ds : DSt V), Uniq ds →
    Uniq (removeDer rm stk j r ds) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro r ds h
  rw [removeDer]
  dsimp only
  split
  · refine foldl_induct (I := Uniq) _ _ (dropRx_uniq h _ r) (fun a d _ ha => ?_)
    split
    · exact dropRx_uniq ha _ _
    · split
      · rename_i j' _ hj; exact ih j' hj _ a ha
      · exact ha
  · exact dropRx_uniq h _ r

theorem removeR_uniq (rm : Variant) (stk : Stk) (s : Sig) (r : Rx) {ds : DSt V} (h : Uniq ds) :
    Uniq (removeR rm stk s r ds) := by
  cases s with
  | src i => exact dropRx_uniq h _ r
  | der j => exact removeDer_uniq rm stk j r ds h

theorem recon_uniq : ∀ (j : Nat) (ds : DSt V), Uniq ds → Uniq (recon j ds) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro ds h
  rw [recon]
  refine foldl_induct (I := Uniq) _ _ h (fun a d _ ha => ?_)
  dsimp only
  split
  · exact addRx_uniq ha _ _
  · split
    · rename_i j' _ hj
      split
      · exact addRx_uniq ha _ _
      · exact ih j' hj _ (addRx_uniq ha _ _)
    · exact addRx_uniq ha _ _

/-! ### RemoveReaction -/

/-- RemoveReaction evaluates no derived (sec-removereaction). -/
theorem removeDer_runs (rm : Variant) (stk : Stk) : ∀ (j : Nat) (r : Rx) (ds : DSt V),
    (removeDer rm stk j r ds).runs = ds.runs := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro r ds
  rw [removeDer]
  dsimp only
  split
  · refine foldl_induct (I := fun a : DSt V => a.runs = ds.runs) _ _ rfl (fun a d _ ha => ?_)
    split
    · exact ha
    · split
      · rename_i j' _ hj; exact (ih j' hj _ a).trans ha
      · exact ha
  · rfl

theorem removeR_runs (rm : Variant) (stk : Stk) (s : Sig) (r : Rx) (ds : DSt V) :
    (removeR rm stk s r ds).runs = ds.runs := by
  cases s with
  | src i => rfl
  | der j => exact removeDer_runs rm stk j r ds

theorem dropRx_ex {E : Nat → Sig → Prop} {P : Sig → Rx → Prop} {ds : DSt V} (h : Ex E P ds) (s : Sig)
    (r : Rx) : Ex E (fun s' r' => P s' r' ∧ ¬ (s' = s ∧ r' = r)) (dropRx ds s r) := by
  intro s' r' hr
  obtain ⟨h1, h2⟩ := (mem_dropRx ds s r s' r').mp hr
  rcases h s' r' h1 with e | e
  · exact Or.inl (by cases r' <;> exact e)
  · exact Or.inr ⟨e, fun ⟨a, b⟩ => h2 a b⟩

/-- RemoveReaction leaves no element behind (sec-removereaction): the element that it removes is gone,
  and so are those of every derived that it disconnects. -/
theorem removeDer_ex (rm : Variant) (stk : Stk) (E : Nat → Sig → Prop) : ∀ (j : Nat) (r : Rx)
    (P : Sig → Rx → Prop) (ds : DSt V), Topo ds → Ex E P ds →
    Ex E (fun s' r' => P s' r' ∧ ¬ (s' = .der j ∧ r' = r)) (removeDer rm stk j r ds) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro r P ds ht h
  rw [removeDer]
  dsimp only
  have h1 := dropRx_ex h (.der j) r
  split
  · -- `j` is disconnected: its own elements have still to be removed
    generalize hP : (fun s' r' => P s' r' ∧ ¬ (s' = .der j ∧ r' = r)) = P1 at h1 ⊢
    have ht1 : Topo (dropRx ds (.der j) r) := ht
    generalize dropRx ds (.der j) r = ds1 at h1 ht1
    have h2 : Ex E (fun s' r' => P1 s' r' ∨ (r' = .der j ∧ s' ∈ sigs ((disconnect ds1 j).deps j)))
        (disconnect ds1 j) := by
      intro s' r' hr
      rcases h1 s' r' hr with e | e
      · cases r' with
        | eff e' => exact Or.inl e
        | der k =>
          by_cases hk : k = j
          · subst hk; exact Or.inr (Or.inr ⟨rfl, e.2⟩)
          · refine Or.inl ⟨?_, e.2⟩
            show fset ds1.conn j false k = true
            rw [fset_ne _ _ hk]; exact e.1
      · exact Or.inr (Or.inl e)
    have ht2 : Topo (disconnect ds1 j) := ht1
    have hsub : ∀ d ∈ (disconnect ds1 j).deps j, ∀ m, d.sig = .der m → m < j := fun d hd => ht2 j d hd
    generalize (disconnect ds1 j).deps j = l at h2 hsub
    generalize disconnect ds1 j = ds2 at h2 ht2
    induction l generalizing ds2 with
    | nil =>
      refine h2.mono (fun s' r' _ e => ?_)
      rcases e with e | ⟨_, e⟩
      · exact Or.inr e
      · simp [sigs] at e
    | cons d l ihl =>
      simp only [List.foldl_cons]
      have fin : ∀ ds3 : DSt V, Ex E (fun s' r' => (P1 s' r' ∨ (r' = .der j ∧ s' ∈ sigs (d :: l))) ∧
          ¬ (s' = d.sig ∧ r' = .der j)) ds3 →
          Ex E (fun s' r' => P1 s' r' ∨ (r' = .der j ∧ s' ∈ sigs l)) ds3 := by
        intro ds3 h3
        refine h3.mono (fun s' r' _ e => ?_)
        obtain ⟨e | ⟨e1, e2⟩, hn⟩ := e
        · exact Or.inr (Or.inl e)
        · refine Or.inr (Or.inr ⟨e1, ?_⟩)
          simp only [sigs, List.map_cons, List.mem_cons] at e2
          rcases e2 with e2 | e2
          · exact absurd ⟨e2, e1⟩ hn
          · exact e2
      cases hs : d.sig with
      | src i =>
        dsimp only
        refine ihl (fun d' hd' => hsub d' (List.mem_cons_of_mem _ hd')) _ (fin _ ?_) ht2
        rw [hs]; exact dropRx_ex h2 _ _
      | der m =>
        have hm := hsub d (List.mem_cons_self ..) m hs
        dsimp only
        rw [dite_eq_left hm]
        have hl := removeDer_links rm stk m (.der j) ds2
        refine ihl (fun d' hd' => hsub d' (List.mem_cons_of_mem _ hd')) _ (fin _ ?_)
          (by unfold Topo; rw [hl.2.2.1]; exact ht2)
        rw [hs]; exact ih m hm (.der j) _ ds2 ht2 h2
  · exact h1

theorem removeR_ex (rm : Variant) (stk : Stk) {E : Nat → Sig → Prop} {P : Sig → Rx → Prop} (s : Sig) (r : Rx)
    {ds : DSt V} (ht : Topo ds) (h : Ex E P ds) :
    Ex E (fun s' r' => P s' r' ∧ ¬ (s' = s ∧ r' = r)) (removeR rm stk s r ds) := by
  cases s with
  | src i => exact dropRx_ex h _ r
  | der j => exact removeDer_ex rm stk E j r P ds ht h

/-- Step 4.b of CommitDependencies (sec-commitdependencies), step 3 of DestroyEffect
  (sec-destroyeffect): `r` is removed from the signals of `old` that are not in `new`. -/
theorem removes_ex (rm : Variant) (stk : Stk) {E : Nat → Sig → Prop} {P : Sig → Rx → Prop} (r : Rx)
    (new : List Sig) : ∀ (old : List Sig) (ds : DSt V), Topo ds → Uniq ds →
    Ex E (fun s' r' => P s' r' ∨ (r' = r ∧ s' ∈ old ∧ s' ∉ new)) ds →
    Ex E P (old.foldl (fun a s => if s ∈ new then a else removeR rm stk s r a) ds) ∧
    Uniq (old.foldl (fun a s => if s ∈ new then a else removeR rm stk s r a) ds)
  | [], ds, _, hu, h => ⟨h.mono (fun _ _ _ e => e.elim Or.inr (fun ⟨_, e, _⟩ => by simp at e)), hu⟩
  | s :: old, ds, ht, hu, h => by
    simp only [List.foldl_cons]
    split
    · rename_i hs
      refine removes_ex rm stk r new old ds ht hu (h.mono (fun s' r' _ e => ?_))
      rcases e with e | ⟨e1, e2, e3⟩
      · exact Or.inr (Or.inl e)
      · rcases List.mem_cons.mp e2 with e2 | e2
        · subst e2; exact absurd hs e3
        · exact Or.inr (Or.inr ⟨e1, e2, e3⟩)
    · have hl := removeR_links rm stk s r ds
      refine removes_ex rm stk r new old _ (by unfold Topo; rw [hl.2.2.1]; exact ht)
        (removeR_uniq rm stk s r hu) ((removeR_ex rm stk s r ht h).mono (fun s' r' _ e => ?_))
      obtain ⟨e | ⟨e1, e2, e3⟩, hn⟩ := e
      · exact Or.inr (Or.inl e)
      · rcases List.mem_cons.mp e2 with e2 | e2
        · exact absurd ⟨e2, e1⟩ hn
        · exact Or.inr (Or.inr ⟨e1, e2, e3⟩)

/-! ### Additions and connection -/

theorem addRx_ex {E : Nat → Sig → Prop} {P : Sig → Rx → Prop} {ds : DSt V} (h : Ex E P ds) {s : Sig} {r : Rx}
    (hr : Edge E ds s r) : Ex E P (addRx ds s r) := by
  have hE : ∀ s' r', Edge E ds s' r' → Edge E (addRx ds s r) s' r' := by
    intro s' r' e
    cases r' with
    | eff e' => exact e
    | der k => simpa [Edge] using e
  intro s' r' hm
  rcases (mem_addRx ds s r s' r').mp hm with hm | ⟨rfl, rfl⟩
  · exact (h s' r' hm).imp (hE _ _) id
  · exact Or.inl (hE _ _ hr)

/-- Step 4.a of CommitDependencies (sec-commitdependencies). -/
theorem adds_ex {E : Nat → Sig → Prop} {P : Sig → Rx → Prop} (r : Rx) (old : List Sig) :
    ∀ (l : List Sig) (ds : DSt V), Uniq ds → (∀ s ∈ l, Edge E ds s r) → Ex E P ds →
    Ex E P (l.foldl (fun a s => if s ∈ old then a else addRx a s r) ds) ∧
    Uniq (l.foldl (fun a s => if s ∈ old then a else addRx a s r) ds) ∧
    (l.foldl (fun a s => if s ∈ old then a else addRx a s r) ds).deps = ds.deps
  | [], ds, hu, _, h => ⟨h, hu, rfl⟩
  | s :: l, ds, hu, hr, h => by
    simp only [List.foldl_cons]
    split
    · exact adds_ex r old l ds hu (fun s' hs' => hr s' (List.mem_cons_of_mem _ hs')) h
    · obtain ⟨a, b, c⟩ := adds_ex (E := E) (P := P) r old l (addRx ds s r) (addRx_uniq hu s r)
        (fun s' hs' => by
          have := hr s' (List.mem_cons_of_mem _ hs')
          cases r with
          | eff e' => exact this
          | der k => simpa [Edge] using this)
        (addRx_ex h (hr s (List.mem_cons_self ..)))
      exact ⟨a, b, c.trans (addRx_deps ds s r)⟩

theorem setConn_ex {E : Nat → Sig → Prop} {P : Sig → Rx → Prop} {ds : DSt V} (h : Ex E P ds) (j : Nat) :
    Ex E P { ds with conn := fset ds.conn j true } := by
  intro s r hr
  refine (h s r hr).imp (fun e => ?_) id
  cases r with
  | eff e' => exact e
  | der k =>
    refine ⟨?_, e.2⟩
    show fset ds.conn j true k = true
    rw [fset_apply]; split
    · rfl
    · exact e.1

/-- Reconnect adds only edges of dependencies (sec-reconnect), and disconnects nothing. -/
theorem recon_ex (E : Nat → Sig → Prop) (P : Sig → Rx → Prop) : ∀ (j : Nat) (ds : DSt V), Ex E P ds →
    Ex E P (recon j ds) ∧ ∀ x, ds.conn x = true → (recon j ds).conn x = true := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro ds h
  rw [recon]
  dsimp only
  have h0 := setConn_ex h j
  have hx0 : ∀ x, ds.conn x = true → fset ds.conn j true x = true := by
    intro x hx; rw [fset_apply]; split
    · rfl
    · exact hx
  have hj0 : fset ds.conn j true j = true := fset_same ..
  have hfold : ∀ (l : List (Dep V)) (a : DSt V), (∀ d ∈ l, d ∈ ds.deps j) → a.deps = ds.deps → a.conn j = true →
      Ex E P a → (∀ x, ds.conn x = true → a.conn x = true) →
      let b := l.foldl (fun acc d =>
        let acc := addRx acc d.sig (.der j)
        match d.sig with
        | .src _ => acc
        | .der j' => if _h : j' < j then (if acc.conn j' then acc else recon j' acc) else acc) a
      Ex E P b ∧ ∀ x, ds.conn x = true → b.conn x = true := by
    intro l
    induction l with
    | nil => intro a _ _ _ h1 h2; exact ⟨h1, h2⟩
    | cons d l ihl =>
      intro a hl hd hc h1 h2
      simp only [List.foldl_cons]
      have e1 : Ex E P (addRx a d.sig (.der j)) := addRx_ex h1 ⟨hc, by
        rw [hd]; exact List.mem_map.mpr ⟨d, hl d (List.mem_cons_self ..), rfl⟩⟩
      have hl' : ∀ d ∈ l, d ∈ ds.deps j := fun d' h' => hl d' (List.mem_cons_of_mem _ h')
      have keep : ∀ a' : DSt V, a' = addRx a d.sig (.der j) → a'.deps = ds.deps ∧ a'.conn j = true ∧ Ex E P a' ∧
          ∀ x, ds.conn x = true → a'.conn x = true := by
        rintro a' rfl
        exact ⟨by rw [addRx_deps]; exact hd, by rw [addRx_conn]; exact hc, e1, fun x hx => by
          rw [addRx_conn]; exact h2 x hx⟩
      obtain ⟨k1, k2, k3, k4⟩ := keep _ rfl
      split
      · exact ihl _ hl' k1 k2 k3 k4
      · split
        · rename_i j' _ hj'
          split
          · exact ihl _ hl' k1 k2 k3 k4
          · obtain ⟨r1, r2⟩ := ih j' hj' _ k3
            exact ihl _ hl' (by rw [(recon_links j' _).2.2.1]; exact k1) (r2 _ k2) r1 (fun x hx => r2 _ (k4 x hx))
        · exact ihl _ hl' k1 k2 k3 k4
  exact hfold (ds.deps j) _ (fun _ h => h) rfl hj0 h0 hx0

/-! ### Which deriveds are connected -/

/-- RemoveReaction connects nothing (sec-removereaction). -/
theorem removeDer_conn (rm : Variant) (stk : Stk) : ∀ (j : Nat) (r : Rx) (ds : DSt V) (x : Nat),
    (removeDer rm stk j r ds).conn x = true → ds.conn x = true := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro r ds x
  rw [removeDer]
  dsimp only
  split
  · refine foldl_induct (I := fun a : DSt V => a.conn x = true → ds.conn x = true) _ _ (fun h => ?_) (fun a d _ ha => ?_)
    · have h' : fset ds.conn j false x = true := h
      rw [fset_apply] at h'; split at h'
      · cases h'
      · exact h'
    · split
      · exact ha
      · split
        · rename_i j' _ hj; exact fun h => ha (ih j' hj _ a x h)
        · exact ha
  · exact id

theorem removeR_conn (rm : Variant) (stk : Stk) (s : Sig) (r : Rx) (ds : DSt V) (x : Nat)
    (h : (removeR rm stk s r ds).conn x = true) : ds.conn x = true := by
  cases s with
  | src i => exact h
  | der j => exact removeDer_conn rm stk j r ds x h

/-- Reconnect of `j` connects only `j` and deriveds with smaller numbers (sec-reconnect). -/
theorem recon_conn : ∀ (j : Nat) (ds : DSt V) (x : Nat), (recon j ds).conn x = true → ds.conn x = true ∨ x ≤ j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro ds x
  rw [recon]
  refine foldl_induct (I := fun a : DSt V => a.conn x = true → ds.conn x = true ∨ x ≤ j) _ _ (fun h => ?_) (fun a d _ ha => ?_)
  · have h' : fset ds.conn j true x = true := h
    rw [fset_apply] at h'; split at h'
    · rename_i hx; exact Or.inr (Nat.le_of_eq hx)
    · exact Or.inl h'
  · dsimp only
    split
    · rw [addRx_conn]; exact ha
    · split
      · rename_i j' _ hj
        split
        · rw [addRx_conn]; exact ha
        · intro h
          rcases ih j' hj _ x h with h | h
          · rw [addRx_conn] at h; exact ha h
          · exact Or.inr (by omega)
      · rw [addRx_conn]; exact ha

end SvelteReactivity.Pkg07Reactivity06
