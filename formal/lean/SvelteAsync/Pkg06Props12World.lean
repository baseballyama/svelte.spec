/-
  Annex D.9 (SvelteAsync), work package 06-props-12 (inspect.fork): what changes the real world
  (`eagerSrc`). The settlement loop changes nothing, creating or discarding a fork changes nothing, an
  update changes only the sources that it writes, and `commit()` applies the writes of the fork that no
  later batch has replaced.
-/
import SvelteAsync.Pkg06Props12

namespace SvelteAsync.Pkg06Props12

open SvelteReactivity (Sig Prog)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Writes are identified by their source and batch -/

/-- The writes of the real world: those that `eagerSrc` reads. -/
def RealW (st : St V) (w : W V) : Prop := w ∈ realWs st ++ st.done

/-- All writes of the state, those of forks included. -/
def AnyW (st : St V) (w : W V) : Prop := w ∈ st.done ∨ ∃ b ∈ st.bs, w ∈ b.ws

/-- Invariant: a source and a batch identify a write; batches are created in the order of time; and the
  writes of a fork carry the time of the fork. -/
structure UInv (st : St V) : Prop where
  uniq : ∀ w w', AnyW st w → AnyW st w' → w.src = w'.src → w.bid = w'.bid → w = w'
  below : ∀ w, AnyW st w → w.bid < st.clock
  own : ∀ b ∈ st.bs, b.fork = true → ∀ w ∈ b.ws, w.bid = b.id

theorem RealW.any {st : St V} {w : W V} (h : RealW st w) : AnyW st w := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨b, hb, _, hw⟩ := mem_realWs.1 h
    exact .inr ⟨b, hb, hw⟩
  · exact .inl h

theorem realW_iff {st : St V} {w : W V} :
    RealW st w ↔ w ∈ st.done ∨ ∃ b ∈ st.bs, b.fork = false ∧ w ∈ b.ws := by
  unfold RealW
  rw [List.mem_append, mem_realWs]
  exact Or.comm

/-- Two lists with the same writes to source `i`, in which a batch identifies a write to `i`, give
  `i` the same value. -/
theorem srcVal_mem (init : Nat → V) {l l' : List (W V)} {i : Nat}
    (hm : ∀ w : W V, w.src = i → (w ∈ l ↔ w ∈ l'))
    (hu : ∀ w ∈ l, ∀ w' ∈ l, w.src = w'.src → w.bid = w'.bid → w = w') :
    srcVal init l i = srcVal init l' i := by
  unfold srcVal
  cases h : latest l i with
  | none =>
    cases h' : latest l' i with
    | none => rfl
    | some w =>
      obtain ⟨hw, hs, _⟩ := latest_spec h'
      exact absurd hs (latest_none h w ((hm w hs).2 hw))
  | some w =>
    obtain ⟨hw, hs, hmax⟩ := latest_spec h
    cases h' : latest l' i with
    | none => exact absurd hs (latest_none h' w ((hm w hs).1 hw))
    | some w' =>
      obtain ⟨hw', hs', hmax'⟩ := latest_spec h'
      have h1 := hmax w' ((hm w' hs').2 hw') hs'
      have h2 := hmax' w ((hm w hs).1 hw) hs
      rw [hu w hw w' ((hm w' hs').2 hw') (hs.trans hs'.symm) (Nat.le_antisymm h2 h1)]

theorem eagerSrc_mem (A : App V) {st st' : St V} (U : UInv st) (i : Nat)
    (h : ∀ w : W V, w.src = i → (RealW st w ↔ RealW st' w)) : eagerSrc A st i = eagerSrc A st' i :=
  srcVal_mem A.init h (fun w hw w' hw' => U.uniq w w' (RealW.any hw) (RealW.any hw'))

/-! ## The settlement loop -/

/-- `st'` has the writes of `st`, the same ones of them in the real world, and the same clock. -/
structure Same (st st' : St V) : Prop where
  real : ∀ w, RealW st w ↔ RealW st' w
  any : ∀ w, AnyW st' w → AnyW st w
  own : (∀ b ∈ st.bs, b.fork = true → ∀ w ∈ b.ws, w.bid = b.id) →
    ∀ b ∈ st'.bs, b.fork = true → ∀ w ∈ b.ws, w.bid = b.id
  clock : st'.clock = st.clock

theorem Same.refl (st : St V) : Same st st := ⟨fun _ => .rfl, fun _ h => h, fun h => h, rfl⟩

theorem Same.trans {a b c : St V} (h : Same a b) (h' : Same b c) : Same a c :=
  ⟨fun w => (h.real w).trans (h'.real w), fun w hw => h.any w (h'.any w hw), fun o => h'.own (h.own o),
    h'.clock.trans h.clock⟩

theorem Same.inv {st st' : St V} (h : Same st st') (U : UInv st) : UInv st' where
  uniq w w' hw hw' := U.uniq w w' (h.any w hw) (h.any w' hw')
  below w hw := by rw [h.clock]; exact U.below w (h.any w hw)
  own := h.own U.own

theorem same_revalAll (A : App V) (st : St V) : Same st (revalAll A st) where
  real w := by
    unfold RealW
    rw [List.mem_append, List.mem_append, revalAll_realWs]
    exact .rfl
  any w := by
    rintro (h | ⟨b, hb, hw⟩)
    · exact .inl h
    · rw [revalAll_bs, List.mem_map] at hb
      obtain ⟨b0, hb0, rfl⟩ := hb
      have := revalB_skel A st b0
      simp only [skel, Prod.mk.injEq] at this
      exact .inr ⟨b0, hb0, this.2.2.1 ▸ hw⟩
  own h b hb hf w hw := by
    rw [revalAll_bs, List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    have := revalB_skel A st b0
    simp only [skel, Prod.mk.injEq] at this
    rw [this.1]
    exact h b0 hb0 (this.2.2.2 ▸ hf) w (this.2.2.1 ▸ hw)
  clock := rfl

theorem same_commitB (A : App V) {st : St V} (B : Base A st) {c : Batch V} (hc : c ∈ st.bs)
    (hf : c.fork = false) : Same st (commitB A st c) where
  real w := by
    rw [realW_iff, realW_iff]
    simp only [commitB, List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨b, hb, hbf, hw⟩)
      · exact .inl (.inr h)
      · by_cases he : b.id = c.id
        · exact .inl (.inl (nodup_id_eq B.ids hb hc he ▸ hw))
        · exact .inr ⟨b, ⟨hb, he⟩, hbf, hw⟩
    · rintro ((h | h) | ⟨b, ⟨hb, _⟩, hbf, hw⟩)
      · exact .inr ⟨c, hc, hf, h⟩
      · exact .inl h
      · exact .inr ⟨b, hb, hbf, hw⟩
  any w := by
    simp only [AnyW, commitB, List.mem_append, List.mem_filter]
    rintro ((h | h) | ⟨b, ⟨hb, _⟩, hw⟩)
    · exact .inr ⟨c, hc, h⟩
    · exact .inl h
    · exact .inr ⟨b, hb, hw⟩
  own h b hb hbf w hw := by
    simp only [commitB, List.mem_filter] at hb
    exact h b hb.1 hbf w hw
  clock := rfl

theorem same_mergeSt (A : App V) {st : St V} (B : Base A st) {a c : Batch V} (ha : a ∈ st.bs)
    (hc : c ∈ st.bs) (haf : a.fork = false) (hcf : c.fork = false) (hac : a.id < c.id) :
    Same st (mergeSt st a c) := by
  have key : ∀ b', b' ∈ (mergeSt st a c).bs ↔
      b' = mergeInto a c ∨ (b' ∈ st.bs ∧ b'.id ≠ a.id ∧ b'.id ≠ c.id) := by
    intro b'
    simp only [mergeSt, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨x, ⟨hx, hxc⟩, rfl⟩
      by_cases he : x.id = a.id
      · simp [he]
      · simp only [he, ↓reduceIte]
        exact .inr ⟨hx, he, hxc⟩
    · rintro (rfl | ⟨hb, h1, h2⟩)
      · exact ⟨a, ⟨ha, by omega⟩, by simp⟩
      · exact ⟨b', ⟨hb, h2⟩, by simp [h1]⟩
  have hws : ∀ w : W V, w ∈ (mergeInto a c).ws ↔ w ∈ c.ws ∨ w ∈ a.ws := by simp [mergeInto]
  have hmf : (mergeInto a c).fork = false := haf
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro w
    rw [realW_iff, realW_iff]
    constructor
    · rintro (h | ⟨b, hb, hbf, hw⟩)
      · exact .inl h
      · by_cases h1 : b.id = a.id
        · exact .inr ⟨_, (key _).2 (.inl rfl), hmf, (hws w).2 (.inr (nodup_id_eq B.ids hb ha h1 ▸ hw))⟩
        · by_cases h2 : b.id = c.id
          · exact .inr ⟨_, (key _).2 (.inl rfl), hmf, (hws w).2 (.inl (nodup_id_eq B.ids hb hc h2 ▸ hw))⟩
          · exact .inr ⟨b, (key b).2 (.inr ⟨hb, h1, h2⟩), hbf, hw⟩
    · rintro (h | ⟨b, hb, hbf, hw⟩)
      · exact .inl h
      · rcases (key b).1 hb with rfl | ⟨hb, _, _⟩
        · rcases (hws w).1 hw with hw | hw
          · exact .inr ⟨c, hc, hcf, hw⟩
          · exact .inr ⟨a, ha, haf, hw⟩
        · exact .inr ⟨b, hb, hbf, hw⟩
  · rintro w (h | ⟨b, hb, hw⟩)
    · exact .inl h
    · rcases (key b).1 hb with rfl | ⟨hb, _, _⟩
      · rcases (hws w).1 hw with hw | hw
        · exact .inr ⟨c, hc, hw⟩
        · exact .inr ⟨a, ha, hw⟩
      · exact .inr ⟨b, hb, hw⟩
  · intro h b hb hbf w hw
    rcases (key b).1 hb with rfl | ⟨hb, _, _⟩
    · rw [hmf] at hbf; cases hbf
    · exact h b hb hbf w hw

theorem same_advance (A : App V) (hA : A.variant = .model) {st : St V} (B : Base A st) {c : Batch V}
    (hc : c ∈ st.bs) (hr : ready c = true) : Same st (advance A st c) := by
  have hcf := ready_fork hr
  unfold advance
  rw [hA]
  simp only
  cases hn : nearest st.bs c with
  | some a =>
    have ham := List.mem_of_getLast? hn
    simp only [List.mem_filter, earlierInter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq] at ham
    exact (same_mergeSt A B ham.1 hc ham.2.1.1 hcf ham.2.1.2).trans (same_revalAll A _)
  | none => exact (same_commitB A B hc hcf).trans (same_revalAll A _)

theorem same_stab (A : App V) (hA : A.variant = .model) :
    ∀ (n : Nat) {st : St V}, Base A st → Valid A st → Same st (stab A n st)
  | 0, st, _, _ => .refl st
  | n + 1, st, B, hV => by
    unfold stab
    cases hc : st.bs.find? ready with
    | none => exact .refl st
    | some c =>
      have hm := List.mem_of_find?_eq_some hc
      have hr := List.find?_some hc
      obtain ⟨B', hV', _⟩ := advance_inv A hA st c B hV hm hr
      exact (same_advance A hA B hm hr).trans (same_stab A hA n B' hV')

/-- Evaluating, merging and committing batches does not change the writes of the real world. -/
theorem same_step (A : App V) (hA : A.variant = .model) {st : St V} (B : Base A st) (e : Event V) :
    Same (pre st e) (step A st e) :=
  (same_revalAll A _).trans
    (same_stab A hA _ (revalAll_base A _ (pre_base A st e B)) (revalAll_valid A _))

/-! ## Inputs -/

theorem dedup_mem : ∀ {ws : List (Nat × V)} {p : Nat × V}, p ∈ dedup ws → p ∈ ws
  | [], _, h => by simp [dedup] at h
  | q :: ws, p, h => by
    unfold dedup at h
    split at h
    · exact List.mem_cons_of_mem _ (dedup_mem h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dedup_mem h)

theorem dedup_uniq : ∀ {ws : List (Nat × V)} {p q : Nat × V}, p ∈ dedup ws → q ∈ dedup ws → p.1 = q.1 → p = q
  | [], _, _, h, _, _ => by simp [dedup] at h
  | r :: ws, p, q, hp, hq, he => by
    unfold dedup at hp hq
    split at hp
    · next h => rw [ite_eq_left h] at hq; exact dedup_uniq hp hq he
    · next h =>
      rw [ite_eq_right h] at hq
      have hno : ∀ x ∈ ws, x.1 ≠ r.1 := by
        intro x hx hxr
        exact h (List.any_eq_true.2 ⟨x, hx, by simp [hxr]⟩)
      rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
      · rfl
      · exact absurd he.symm (hno q (dedup_mem hq'))
      · exact absurd he (hno p (dedup_mem hp'))
      · exact dedup_uniq hp' hq' he

theorem addBatch_any {st : St V} {t : Nat} {ws : List (Nat × V)} {fork : Bool} {w : W V} :
    AnyW (addBatch st t ws fork) w ↔ AnyW st w ∨ ∃ p ∈ dedup ws, w = ⟨p.1, p.2, t⟩ := by
  simp only [AnyW, addBatch, List.mem_append, List.mem_singleton]
  constructor
  · rintro (h | ⟨b, hb | rfl, hw⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨b, hb, hw⟩)
    · simp only [newBatch, List.mem_map] at hw
      obtain ⟨p, hp, rfl⟩ := hw
      exact .inr ⟨p, hp, rfl⟩
  · rintro ((h | ⟨b, hb, hw⟩) | ⟨p, hp, rfl⟩)
    · exact .inl h
    · exact .inr ⟨b, .inl hb, hw⟩
    · exact .inr ⟨_, .inr rfl, by simp only [newBatch, List.mem_map]; exact ⟨p, hp, rfl⟩⟩

theorem uinv_addBatch {st : St V} (U : UInv st) {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V))
    (fork : Bool) : UInv (addBatch st t ws fork) where
  uniq w w' hw hw' hs hb := by
    rcases addBatch_any.1 hw with h | ⟨p, hp, rfl⟩ <;> rcases addBatch_any.1 hw' with h' | ⟨q, hq, rfl⟩
    · exact U.uniq w w' h h' hs hb
    · have := U.below w h; simp only at hb; omega
    · have := U.below w' h'; simp only at hb; omega
    · rw [dedup_uniq hp hq hs]
  below w hw := by
    rcases addBatch_any.1 hw with h | ⟨p, _, rfl⟩
    · have := U.below w h; simp only [addBatch]; omega
    · simp [addBatch]
  own b hb hf w hw := by
    simp only [addBatch, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact U.own b hb hf w hw
    · simp only [newBatch, List.mem_map] at hw ⊢
      obtain ⟨p, _, rfl⟩ := hw
      rfl

/-- The writes of the real world after `commit()`: those before, and those of the fork. -/
theorem commit_real {A : App V} {st : St V} (B : Base A st) {t : Nat} {f : Batch V}
    (hf : findFork st t = some f) (w : W V) :
    RealW (pre st (.commitFork t)) w ↔ RealW st w ∨ w ∈ f.ws := by
  obtain ⟨hm, hff, hid⟩ := findFork_spec hf
  rw [realW_iff, realW_iff]
  simp only [pre, hf, List.mem_map]
  constructor
  · rintro (h | ⟨_, ⟨b, hb, rfl⟩, hbf, hw⟩)
    · exact .inl (.inl h)
    · by_cases he : b.id = t
      · simp only [he, ↓reduceIte] at hw
        exact .inr (nodup_id_eq B.ids hb hm (he.trans hid.symm) ▸ hw)
      · simp only [he, ↓reduceIte] at hbf hw
        exact .inl (.inr ⟨b, hb, hbf, hw⟩)
  · rintro ((h | ⟨b, hb, hbf, hw⟩) | hw)
    · exact .inl h
    · exact .inr ⟨_, ⟨b, hb, rfl⟩, by split <;> simp [hbf], by split <;> exact hw⟩
    · exact .inr ⟨_, ⟨f, hm, rfl⟩, by simp [hid], by split <;> exact hw⟩

theorem uinv_pre {st : St V} (U : UInv st) (e : Event V) :
    UInv (pre st e) := by
  cases e with
  | update t ws =>
    simp only [pre]; split
    · next ht => exact uinv_addBatch U ht ws false
    · exact U
  | fork t ws =>
    simp only [pre]; split
    · next ht => exact uinv_addBatch U ht ws true
    · exact U
  | commitFork t =>
    simp only [pre]
    cases findFork st t with
    | none => exact U
    | some f =>
      have hany : ∀ w, (w ∈ st.done ∨ ∃ b ∈ st.bs.map (fun b : Batch V => if b.id = t then { b with fork := false } else b),
          w ∈ b.ws) → AnyW st w := by
        rintro w (h | ⟨b, hb, hw⟩)
        · exact .inl h
        · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
          exact .inr ⟨b0, hb0, by split at hw <;> exact hw⟩
      refine ⟨fun w w' hw hw' => U.uniq w w' (hany w hw) (hany w' hw'), fun w hw => U.below w (hany w hw), ?_⟩
      intro b hb hbf w hw
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
      by_cases he : b0.id = t
      · simp [he] at hbf
      · simp only [he, ↓reduceIte] at hbf hw ⊢
        exact U.own b0 hb0 hbf w hw
  | discard t =>
    simp only [pre]
    cases findFork st t with
    | none => exact U
    | some f =>
      have hany : ∀ w, (w ∈ st.done ∨ ∃ b ∈ st.bs.filter (fun b => decide (b.id ≠ t)), w ∈ b.ws) → AnyW st w := by
        rintro w (h | ⟨b, hb, hw⟩)
        · exact .inl h
        · exact .inr ⟨b, (List.mem_filter.1 hb).1, hw⟩
      exact ⟨fun w w' hw hw' => U.uniq w w' (hany w hw) (hany w' hw'), fun w hw => U.below w (hany w hw),
        fun b hb => U.own b (List.mem_filter.1 hb).1⟩
  | resolve r v =>
    have hany : ∀ w, AnyW (pre st (.resolve r v)) w → AnyW st w := by
      rintro w (h | ⟨b, hb, hw⟩)
      · exact .inl h
      · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
        exact .inr ⟨b0, hb0, hw⟩
    refine ⟨fun w w' hw hw' => U.uniq w w' (hany w hw) (hany w' hw'), fun w hw => U.below w (hany w hw), ?_⟩
    intro b hb hbf w hw
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    exact U.own b0 hb0 hbf w hw

/-- The invariant holds in every reachable state of the base machine. -/
theorem uinv_reach (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) : UInv st := by
  induction h with
  | init =>
    refine (same_step A hA (empty_base A) (.update 0 [])).inv (uinv_pre ?_ _)
    refine ⟨?_, ?_, ?_⟩ <;> simp [St.empty, AnyW]
  | step e h ih =>
    have B := (reach_inv A hA h).1
    exact (same_step A hA B e).inv (uinv_pre ih e)

/-! ## The real world -/

section
variable {A : App V} (hA : A.variant = .model) {st : St V} (h : Reach A st)
include hA h

/-- The settlement loop leaves the real world as the synchronous part of the input left it: re-evaluating,
  merging and committing batches changes no value that `$inspect` reads. -/
theorem eagerSrc_step (e : Event V) : eagerSrc A (step A st e) = eagerSrc A (pre st e) := by
  have B := (reach_inv A hA h).1
  funext i
  exact (eagerSrc_mem A (uinv_pre (uinv_reach A hA h) e) i (fun w _ => (same_step A hA B e).real w)).symm

/-- The function of a fork changes nothing outside the fork (sec-fork; async.fork.reverted). -/
theorem eagerSrc_fork (t : Nat) (ws : List (Nat × V)) : eagerSrc A (pre st (.fork t ws)) = eagerSrc A st := by
  funext i
  symm
  apply eagerSrc_mem A (uinv_reach A hA h) i
  intro w _
  simp only [pre]
  split
  · rw [realW_iff, realW_iff]
    simp [addBatch, newBatch, or_and_right, exists_or]
  · exact .rfl

/-- `discard()` changes nothing outside the fork (sec-async-fork). -/
theorem eagerSrc_discard (t : Nat) : eagerSrc A (pre st (.discard t)) = eagerSrc A st := by
  funext i
  symm
  apply eagerSrc_mem A (uinv_reach A hA h) i
  intro w _
  simp only [pre]
  cases hf : findFork st t with
  | none => exact .rfl
  | some f =>
    obtain ⟨hm, hff, hid⟩ := findFork_spec hf
    rw [realW_iff, realW_iff]
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (h' | ⟨b, hb, hbf, hw⟩)
      · exact .inl h'
      · refine .inr ⟨b, ⟨hb, fun he => ?_⟩, hbf, hw⟩
        rw [nodup_id_eq (reach_inv A hA h).1.ids hb hm (he.trans hid.symm), hff] at hbf
        cases hbf
    · rintro (h' | ⟨b, ⟨hb, _⟩, hbf, hw⟩)
      · exact .inl h'
      · exact .inr ⟨b, hb, hbf, hw⟩

/-- The settlement of a promise changes no source. -/
theorem eagerSrc_resolve (r : Rid) (v : V) : eagerSrc A (pre st (.resolve r v)) = eagerSrc A st := by
  funext i
  symm
  apply eagerSrc_mem A (uinv_reach A hA h) i
  intro w _
  rw [realW_iff, realW_iff]
  simp only [pre, List.mem_map]
  constructor
  · rintro (h' | ⟨b, hb, hbf, hw⟩)
    · exact .inl h'
    · exact .inr ⟨_, ⟨b, hb, rfl⟩, hbf, hw⟩
  · rintro (h' | ⟨_, ⟨b, hb, rfl⟩, hbf, hw⟩)
    · exact .inl h'
    · exact .inr ⟨b, hb, hbf, hw⟩

/-- An update changes only the sources that it writes. -/
theorem eagerSrc_update (t : Nat) (ws : List (Nat × V)) {i : Nat} (hi : ∀ p ∈ ws, p.1 ≠ i) :
    eagerSrc A (pre st (.update t ws)) i = eagerSrc A st i := by
  symm
  apply eagerSrc_mem A (uinv_reach A hA h) i
  intro w hw
  simp only [pre]
  split
  · rw [realW_iff, realW_iff]
    simp only [addBatch, List.mem_append, List.mem_singleton]
    constructor
    · rintro (h' | ⟨b, hb, hbf, hw'⟩)
      · exact .inl h'
      · exact .inr ⟨b, .inl hb, hbf, hw'⟩
    · rintro (h' | ⟨b, hb | rfl, hbf, hw'⟩)
      · exact .inl h'
      · exact .inr ⟨b, hb, hbf, hw'⟩
      · simp only [newBatch, List.mem_map] at hw'
        obtain ⟨p, hp, rfl⟩ := hw'
        exact absurd hw (hi p (dedup_mem hp))
  · exact .rfl

variable {t : Nat} {f : Batch V} (hf : findFork st t = some f)
include hf

/-- **`commit()` applies the write** (inspect.fork, async.fork.commit): after the synchronous part of
  `commit()`, a source that the fork wrote has the value written in the fork, unless a batch created after
  the fork has written it. -/
theorem commit_applies {w : W V} (hw : w ∈ f.ws) (hlast : ∀ w' ∈ st.hist, w'.src = w.src → w'.bid ≤ t) :
    eagerSrc A (pre st (.commitFork t)) w.src = w.val := by
  have B := (reach_inv A hA h).1
  have U := uinv_reach A hA h
  obtain ⟨hm, hff, hid⟩ := findFork_spec hf
  have hbid : w.bid = t := (U.own f hm hff w hw).trans hid
  have hreal : ∀ w', RealW st w' → w' ∈ st.hist := by
    intro w' h'
    rcases List.mem_append.1 h' with h' | h'
    · exact B.h3 w' h'
    · exact B.h1 w' h'
  unfold eagerSrc srcVal
  cases hl : latest (realWs (pre st (.commitFork t)) ++ (pre st (.commitFork t)).done) w.src with
  | none => exact absurd rfl (latest_none hl w ((commit_real B hf w).2 (.inr hw)))
  | some x =>
    obtain ⟨hx, hs, hmax⟩ := latest_spec hl
    have h1 := hmax w ((commit_real B hf w).2 (.inr hw)) rfl
    have : x = w := by
      rcases (commit_real B hf x).1 hx with hx | hx
      · exact U.uniq x w (RealW.any hx) (.inr ⟨f, hm, hw⟩) hs (by have := hlast x (hreal x hx) hs; omega)
      · exact U.uniq x w (.inr ⟨f, hm, hx⟩) (.inr ⟨f, hm, hw⟩) hs
          (((U.own f hm hff x hx).trans hid).trans hbid.symm)
    simp [this]

/-- `commit()` changes only sources that the fork wrote and that no later batch has written
  (async.fork.commit-order). -/
theorem commit_keeps {i : Nat} (hi : (∀ w ∈ f.ws, w.src ≠ i) ∨ ∃ w ∈ st.hist, w.src = i ∧ t < w.bid) :
    eagerSrc A (pre st (.commitFork t)) i = eagerSrc A st i := by
  have B := (reach_inv A hA h).1
  have U := uinv_reach A hA h
  have U' := uinv_pre U (.commitFork t)
  obtain ⟨hm, hff, hid⟩ := findFork_spec hf
  rcases hi with hi | ⟨w, hw, hs, hlt⟩
  · refine (eagerSrc_mem A U i ?_).symm
    intro w hw
    rw [commit_real B hf w]
    exact ⟨.inl, fun h' => h'.elim id (fun h' => absurd hw (hi w h'))⟩
  · -- a later write of the real world wins before and after
    obtain ⟨y, hy, hys, hyb⟩ := B.h2 w hw
    have hy : RealW st y := by
      rcases List.mem_append.1 hy with h' | h'
      · exact List.mem_append_right _ h'
      · exact List.mem_append_left _ h'
    have hy' := (commit_real B hf y).2 (.inl hy)
    unfold eagerSrc srcVal
    cases hl : latest (realWs st ++ st.done) i with
    | none => exact absurd (hys.trans hs) (latest_none hl y hy)
    | some x =>
      cases hl' : latest (realWs (pre st (.commitFork t)) ++ (pre st (.commitFork t)).done) i with
      | none => exact absurd (hys.trans hs) (latest_none hl' y hy')
      | some x' =>
        obtain ⟨hx, hxs, hmax⟩ := latest_spec hl
        obtain ⟨hx', hxs', hmax'⟩ := latest_spec hl'
        have h1 := hmax' y hy' (hys.trans hs)
        have hxr : RealW st x' := by
          rcases (commit_real B hf x').1 hx' with h' | h'
          · exact h'
          · have := (U.own f hm hff x' h').trans hid
            omega
        have h2 := hmax x' hxr hxs'
        have h3 := hmax' x ((commit_real B hf x).2 (.inl hx)) hxs
        have := U.uniq x x' (RealW.any hx) (RealW.any hxr) (hxs.trans hxs'.symm) (Nat.le_antisymm h3 h2)
        simp [this]

end

end SvelteAsync.Pkg06Props12
