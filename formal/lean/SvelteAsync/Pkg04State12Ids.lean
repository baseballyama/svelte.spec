/-
  Annex D.9 (SvelteAsync), package 04-state-12: the writes and the ids of batches in the reachable states of the machine
  (sec-async-batches). Every write of an update or of a committed fork is committed or belongs to an open batch,
  and the batch whose ids contain the creation time of the write is where it is. So the writes of an update are committed
  exactly when no open batch has its id, and while one has it, the committed values do not change.
-/
import SvelteAsync.Pkg04State12

namespace SvelteAsync.Pkg04State12

open SvelteReactivity (Sig)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The batch created at time `t` waits (sec-async-commit): it, or the batch that it was merged into, is open. -/
def Waits (st : St V) (t : Nat) : Prop := ∃ b ∈ st.bs, b.fork = false ∧ t ∈ b.ids

/-- The invariant of ids and writes. -/
structure Own (st : St V) : Prop where
  /-- a batch has its own id -/
  own : ∀ b ∈ st.bs, b.id ∈ b.ids
  /-- ids are below the clock -/
  lt : ∀ b ∈ st.bs, ∀ t ∈ b.ids, t < st.clock
  /-- open batches have no id in common -/
  disj : ∀ a ∈ st.bs, ∀ b ∈ st.bs, ∀ t, t ∈ a.ids → t ∈ b.ids → a.id = b.id
  /-- a write belongs to a batch that has its id -/
  bid : ∀ b ∈ st.bs, ∀ w ∈ b.ws, w.bid ∈ b.ids
  /-- a committed write has the id of no open batch -/
  done : ∀ w ∈ st.done, w.bid < st.clock ∧ ∀ b ∈ st.bs, w.bid ∉ b.ids
  /-- one batch writes a source once -/
  uniq : ∀ w ∈ st.done ++ (st.bs.map (·.ws)).flatten, ∀ w' ∈ st.done ++ (st.bs.map (·.ws)).flatten,
    w.src = w'.src → w.bid = w'.bid → w = w'
  /-- no write is dropped -/
  kept : ∀ w ∈ st.hist, w ∈ st.done ∨ w ∈ realWs st

/-- Two states that have the same writes and batches up to validation. -/
theorem Own.skel {st st' : St V} (h : Own st) (g : Batch V → Batch V) (hg : ∀ b, SvelteAsync.skel (g b) = SvelteAsync.skel b)
    (hb : st'.bs = st.bs.map g) (hd : st'.done = st.done) (hh : st'.hist = st.hist) (hc : st'.clock = st.clock) : Own st' := by
  have k : ∀ b, (g b).id = b.id ∧ (g b).ids = b.ids ∧ (g b).ws = b.ws ∧ (g b).fork = b.fork := by
    intro b; have := hg b; simpa only [SvelteAsync.skel, Prod.mk.injEq] using this
  have hws : st'.bs.map (·.ws) = st.bs.map (·.ws) := by
    rw [hb, List.map_map]; exact List.map_congr_left (fun b _ => (k b).2.2.1)
  have hm : ∀ b' ∈ st'.bs, ∃ b ∈ st.bs, b' = g b := by
    intro b' h'; rw [hb, List.mem_map] at h'; obtain ⟨b, h1, h2⟩ := h'; exact ⟨b, h1, h2.symm⟩
  constructor
  · intro b' h'; obtain ⟨b, h1, rfl⟩ := hm b' h'; rw [(k b).1, (k b).2.1]; exact h.own b h1
  · intro b' h' t ht; obtain ⟨b, h1, rfl⟩ := hm b' h'; rw [(k b).2.1] at ht; rw [hc]; exact h.lt b h1 t ht
  · intro a' ha b' hb' t h1 h2
    obtain ⟨a, ha2, rfl⟩ := hm a' ha; obtain ⟨b, hb2, rfl⟩ := hm b' hb'
    rw [(k _).2.1] at h1 h2; rw [(k _).1, (k _).1]; exact h.disj a ha2 b hb2 t h1 h2
  · intro b' h' w hw; obtain ⟨b, h1, rfl⟩ := hm b' h'; rw [(k b).2.2.1] at hw; rw [(k b).2.1]; exact h.bid b h1 w hw
  · intro w hw; rw [hd] at hw; refine ⟨hc ▸ (h.done w hw).1, fun b' h' => ?_⟩
    obtain ⟨b, h1, rfl⟩ := hm b' h'; rw [(k b).2.1]; exact (h.done w hw).2 b h1
  · rw [hd, hws]; exact h.uniq
  · intro w hw; rw [hh] at hw; rw [hd]
    rcases h.kept w hw with h1 | h1
    · exact Or.inl h1
    · obtain ⟨b, h2, h3, h4⟩ := mem_realWs.mp h1
      exact Or.inr (mem_realWs.mpr ⟨g b, hb ▸ List.mem_map_of_mem h2, (k b).2.2.2 ▸ h3, (k b).2.2.1 ▸ h4⟩)

theorem own_revalAll (A : App V) {st : St V} (h : Own st) : Own (revalAll A st) :=
  h.skel (fun b => (revalB A st b).1) (fun b => revalB_skel A st b) (revalAll_bs A st) rfl rfl rfl

theorem mem_ws {bs : List (Batch V)} {w : W V} : w ∈ (bs.map (·.ws)).flatten ↔ ∃ b ∈ bs, w ∈ b.ws := by
  simp only [List.mem_flatten, List.mem_map]
  exact ⟨fun ⟨_, ⟨b, h1, h2⟩, h3⟩ => ⟨b, h1, h2 ▸ h3⟩, fun ⟨b, h1, h2⟩ => ⟨_, ⟨b, h1, rfl⟩, h2⟩⟩

theorem own_commitB (A : App V) {st : St V} (h : Own st) (hb : (st.bs.map (·.id)).Nodup) {c : Batch V} (hc : c ∈ st.bs) :
    Own (commitB A st c) := by
  have hm : ∀ b ∈ (commitB A st c).bs, b ∈ st.bs ∧ b.id ≠ c.id := by
    intro b h'; simp only [commitB, List.mem_filter, decide_eq_true_eq] at h'; exact h'
  have hsub : ∀ w ∈ (commitB A st c).done ++ ((commitB A st c).bs.map (·.ws)).flatten, w ∈ st.done ++ (st.bs.map (·.ws)).flatten := by
    intro w hw
    simp only [List.mem_append, mem_ws] at hw ⊢
    rcases hw with hw | ⟨b, h1, h2⟩
    · simp only [commitB, List.mem_append] at hw
      rcases hw with hw | hw
      · exact Or.inr ⟨c, hc, hw⟩
      · exact Or.inl hw
    · exact Or.inr ⟨b, (hm b h1).1, h2⟩
  constructor
  · exact fun b h' => h.own b (hm b h').1
  · exact fun b h' => h.lt b (hm b h').1
  · exact fun a ha b hb' => h.disj a (hm a ha).1 b (hm b hb').1
  · exact fun b h' => h.bid b (hm b h').1
  · intro w hw
    simp only [commitB, List.mem_append] at hw
    rcases hw with hw | hw
    · refine ⟨h.lt c hc _ (h.bid c hc w hw), fun b h' ht => (hm b h').2 ?_⟩
      exact h.disj b (hm b h').1 c hc _ ht (h.bid c hc w hw)
    · exact ⟨(h.done w hw).1, fun b h' => (h.done w hw).2 b (hm b h').1⟩
  · exact fun w hw w' hw' => h.uniq w (hsub w hw) w' (hsub w' hw')
  · intro w hw
    rcases h.kept w hw with h1 | h1
    · exact Or.inl (List.mem_append_right _ h1)
    · obtain ⟨b, h2, h3, h4⟩ := mem_realWs.mp h1
      by_cases hid : b.id = c.id
      · have := nodup_id_eq hb h2 hc hid; subst this
        exact Or.inl (List.mem_append_left _ h4)
      · refine Or.inr (mem_realWs.mpr ⟨b, ?_, h3, h4⟩)
        simp only [commitB, List.mem_filter, decide_eq_true_eq]; exact ⟨h2, hid⟩

theorem mergeSt_mem {st : St V} {a c y : Batch V} :
    y ∈ (mergeSt st a c).bs → y = mergeInto a c ∨ (y ∈ st.bs ∧ y.id ≠ a.id ∧ y.id ≠ c.id) := by
  intro hy
  simp only [mergeSt, List.mem_map, List.mem_filter, decide_eq_true_eq] at hy
  obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hy
  split
  · exact Or.inl rfl
  · next h3 => exact Or.inr ⟨h1, h3, h2⟩

theorem mergeSt_has {st : St V} {a c : Batch V} (ha : a ∈ st.bs) (hne : a.id ≠ c.id) :
    mergeInto a c ∈ (mergeSt st a c).bs ∧ ∀ b ∈ st.bs, b.id ≠ a.id → b.id ≠ c.id → b ∈ (mergeSt st a c).bs := by
  simp only [mergeSt, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨⟨a, ⟨ha, hne⟩, by simp⟩, fun b h1 h2 h3 => ⟨b, ⟨h1, h3⟩, by simp [h2]⟩⟩

theorem own_mergeSt {st : St V} (h : Own st) (hb : (st.bs.map (·.id)).Nodup) {a c : Batch V} (ha : a ∈ st.bs) (hc : c ∈ st.bs)
    (haf : a.fork = false) (hcf : c.fork = false) (hne : a.id ≠ c.id) : Own (mergeSt st a c) := by
  have hm := fun y => mergeSt_mem (st := st) (a := a) (c := c) (y := y)
  have hids : ∀ t, t ∈ (mergeInto a c).ids ↔ t ∈ a.ids ∨ t ∈ c.ids := by intro t; simp [mergeInto]
  have hws : ∀ w, w ∈ (mergeInto a c).ws ↔ w ∈ c.ws ∨ w ∈ a.ws := by intro t; simp [mergeInto]
  have hcl : (mergeSt st a c).clock = st.clock := rfl
  have hsub : ∀ w ∈ (mergeSt st a c).done ++ ((mergeSt st a c).bs.map (·.ws)).flatten, w ∈ st.done ++ (st.bs.map (·.ws)).flatten := by
    intro w hw
    simp only [List.mem_append, mem_ws] at hw ⊢
    rcases hw with hw | ⟨b, h1, h2⟩
    · exact Or.inl hw
    · rcases hm b h1 with rfl | ⟨h3, _, _⟩
      · rcases (hws w).mp h2 with h2 | h2
        · exact Or.inr ⟨c, hc, h2⟩
        · exact Or.inr ⟨a, ha, h2⟩
      · exact Or.inr ⟨b, h3, h2⟩
  constructor
  · intro b h'; rcases hm b h' with rfl | ⟨h1, _, _⟩
    · exact (hids _).mpr (Or.inl (h.own a ha))
    · exact h.own b h1
  · intro b h' t ht; rw [hcl]; rcases hm b h' with rfl | ⟨h1, _, _⟩
    · rcases (hids t).mp ht with ht | ht
      · exact h.lt a ha t ht
      · exact h.lt c hc t ht
    · exact h.lt b h1 t ht
  · intro x hx y hy t h1 h2
    rcases hm x hx with rfl | ⟨hx, hxa, hxc⟩ <;> rcases hm y hy with rfl | ⟨hy, hya, hyc⟩
    · rfl
    · rcases (hids t).mp h1 with h1 | h1
      · exact absurd (h.disj y hy a ha t h2 h1) hya
      · exact absurd (h.disj y hy c hc t h2 h1) hyc
    · rcases (hids t).mp h2 with h2 | h2
      · exact absurd (h.disj x hx a ha t h1 h2) hxa
      · exact absurd (h.disj x hx c hc t h1 h2) hxc
    · exact h.disj x hx y hy t h1 h2
  · intro b h' w hw; rcases hm b h' with rfl | ⟨h1, _, _⟩
    · rcases (hws w).mp hw with hw | hw
      · exact (hids _).mpr (Or.inr (h.bid c hc w hw))
      · exact (hids _).mpr (Or.inl (h.bid a ha w hw))
    · exact h.bid b h1 w hw
  · intro w hw
    refine ⟨(h.done w hw).1, fun b h' ht => ?_⟩
    rcases hm b h' with rfl | ⟨h1, _, _⟩
    · rcases (hids _).mp ht with ht | ht
      · exact (h.done w hw).2 a ha ht
      · exact (h.done w hw).2 c hc ht
    · exact (h.done w hw).2 b h1 ht
  · exact fun w hw w' hw' => h.uniq w (hsub w hw) w' (hsub w' hw')
  · intro w hw
    obtain ⟨hk1, hk2⟩ := mergeSt_has (st := st) ha hne
    rcases h.kept w hw with h1 | h1
    · exact Or.inl h1
    · obtain ⟨b, h2, h3, h4⟩ := mem_realWs.mp h1
      refine Or.inr (mem_realWs.mpr ?_)
      by_cases hba : b.id = a.id
      · have := nodup_id_eq hb h2 ha hba; subst this
        exact ⟨_, hk1, haf, (hws w).mpr (Or.inr h4)⟩
      · by_cases hbc : b.id = c.id
        · have := nodup_id_eq hb h2 hc hbc; subst this
          exact ⟨_, hk1, haf, (hws w).mpr (Or.inl h4)⟩
        · exact ⟨b, hk2 b h2 hba hbc, h3, h4⟩

/-- The batch that the settlement loop merges `c` into is an earlier open batch. -/
theorem nearest_mem {bs : List (Batch V)} {c a : Batch V} (hn : nearest bs c = some a) :
    a ∈ bs ∧ a.fork = false ∧ a.id ≠ c.id := by
  have := List.mem_of_getLast? hn
  simp only [List.mem_filter, earlierInter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at this
  exact ⟨this.1, this.2.1.1, Nat.ne_of_lt this.2.1.2⟩

theorem own_advance (A : App V) (hA : A.variant = .model) {st : St V} (h : Own st) (hb : (st.bs.map (·.id)).Nodup) {c : Batch V}
    (hc : c ∈ st.bs) (hr : ready c = true) : Own (advance A st c) := by
  unfold advance; rw [hA]; simp only
  cases hn : nearest st.bs c with
  | none => exact own_revalAll A (own_commitB A h hb hc)
  | some a =>
    obtain ⟨h1, h2, h3⟩ := nearest_mem hn
    exact own_revalAll A (own_mergeSt h hb h1 hc h2 (ready_fork hr) h3)

theorem own_stab (A : App V) (hA : A.variant = .model) : ∀ (n : Nat) (st : St V), Own st → Base A st → Valid A st → Own (stab A n st)
  | 0, _, h, _, _ => h
  | n + 1, st, h, hB, hV => by
    unfold stab
    cases hf : st.bs.find? ready with
    | none => exact h
    | some c =>
      have hc := List.mem_of_find?_eq_some hf
      have hr := List.find?_some hf
      obtain ⟨h1, h2, _⟩ := advance_inv A hA st c hB hV hc hr
      exact own_stab A hA n _ (own_advance A hA h hB.ids hc hr) h1 h2

/-! ## Inputs -/

theorem dedup_mem : ∀ {ws : List (Nat × V)} {p : Nat × V}, p ∈ dedup ws → p ∈ ws
  | q :: ws, p, h => by
    unfold dedup at h
    split at h
    · exact List.mem_cons_of_mem _ (dedup_mem h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dedup_mem h)

/-- `dedup` keeps one write of each source. -/
theorem dedup_uniq : ∀ {ws : List (Nat × V)} {i : Nat} {v v' : V}, (i, v) ∈ dedup ws → (i, v') ∈ dedup ws → v = v'
  | q :: ws, i, v, v', h, h' => by
    unfold dedup at h h'
    split at h
    · next hq => rw [ite_eq_left hq] at h'; exact dedup_uniq h h'
    · next hq =>
      rw [ite_eq_right hq] at h'
      have key : ∀ u, (i, u) ∈ dedup ws → q.1 ≠ i := by
        intro u hu he
        exact hq (List.any_eq_true.mpr ⟨(i, u), dedup_mem hu, by simp [he]⟩)
      rcases List.mem_cons.mp h with h | h <;> rcases List.mem_cons.mp h' with h' | h'
      · rw [← h] at h'; cases h'; rfl
      · exact absurd (by rw [← h]) (key v' h')
      · exact absurd (by rw [← h']) (key v h)
      · exact dedup_uniq h h'

theorem own_addBatch {st : St V} (h : Own st) (t : Nat) (ws : List (Nat × V)) (f : Bool) (ht : st.clock ≤ t) :
    Own (addBatch st t ws f) := by
  let nb : Batch V := newBatch t ws f
  have hbs : (addBatch st t ws f).bs = st.bs ++ [nb] := rfl
  have hd : (addBatch st t ws f).done = st.done := rfl
  have hc : (addBatch st t ws f).clock = t + 1 := rfl
  have hm : ∀ b ∈ (addBatch st t ws f).bs, b ∈ st.bs ∨ b = nb := by
    intro b hb; rw [hbs] at hb; simpa using hb
  have hnw : ∀ w ∈ nb.ws, w.bid = t ∧ (w.src, w.val) ∈ dedup ws := by
    intro w hw
    simp only [nb, newBatch, List.mem_map] at hw
    obtain ⟨p, hp, rfl⟩ := hw; exact ⟨rfl, hp⟩
  have hold : ∀ w ∈ st.done ++ (st.bs.map (·.ws)).flatten, w.bid < t := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact Nat.lt_of_lt_of_le (h.done w hw).1 ht
    · obtain ⟨b, hb, hw⟩ := mem_ws.mp hw
      exact Nat.lt_of_lt_of_le (h.lt b hb _ (h.bid b hb w hw)) ht
  have hall : ∀ w ∈ (addBatch st t ws f).done ++ ((addBatch st t ws f).bs.map (·.ws)).flatten,
      w ∈ st.done ++ (st.bs.map (·.ws)).flatten ∨ w ∈ nb.ws := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact Or.inl (List.mem_append_left _ hw)
    · obtain ⟨b, hb, hw⟩ := mem_ws.mp hw
      rcases hm b hb with hb | rfl
      · exact Or.inl (List.mem_append_right _ (mem_ws.mpr ⟨b, hb, hw⟩))
      · exact Or.inr hw
  constructor
  · intro b hb; rcases hm b hb with hb | rfl
    · exact h.own b hb
    · simp [nb, newBatch]
  · intro b hb s hs; rw [hc]; rcases hm b hb with hb | rfl
    · have := h.lt b hb s hs; omega
    · simp only [nb, newBatch, List.mem_singleton] at hs; omega
  · intro a ha b hb s h1 h2
    rcases hm a ha with ha | rfl <;> rcases hm b hb with hb | rfl
    · exact h.disj a ha b hb s h1 h2
    · have := h.lt a ha s h1; simp only [nb, newBatch, List.mem_singleton] at h2; omega
    · have := h.lt b hb s h2; simp only [nb, newBatch, List.mem_singleton] at h1; omega
    · rfl
  · intro b hb w hw; rcases hm b hb with hb | rfl
    · exact h.bid b hb w hw
    · rw [(hnw w hw).1]; simp [nb, newBatch]
  · intro w hw; rw [hd] at hw; rw [hc]
    have := (h.done w hw).1
    refine ⟨by omega, fun b hb => ?_⟩
    rcases hm b hb with hb | rfl
    · exact (h.done w hw).2 b hb
    · simp only [nb, newBatch, List.mem_singleton]; omega
  · intro w hw w' hw' h1 h2
    rcases hall w hw with hw | hw <;> rcases hall w' hw' with hw' | hw'
    · exact h.uniq w hw w' hw' h1 h2
    · have := hold w hw; have := (hnw w' hw').1; omega
    · have := hold w' hw'; have := (hnw w hw).1; omega
    · obtain ⟨_, _, _⟩ := w; obtain ⟨_, _, _⟩ := w'
      simp only at h1 h2; subst h1; subst h2
      have := dedup_uniq (hnw _ hw).2 (hnw _ hw').2
      simp only at this; rw [this]
  · intro w hw
    have key : w ∈ st.hist ∨ (f = false ∧ w ∈ nb.ws) := by
      cases f with
      | true => exact Or.inl hw
      | false =>
        rcases List.mem_append.mp hw with hw | hw
        · exact Or.inl hw
        · exact Or.inr ⟨rfl, hw⟩
    rw [hd]
    rcases key with hw | ⟨hf, hw⟩
    · rcases h.kept w hw with h1 | h1
      · exact Or.inl h1
      · obtain ⟨b, h2, h3⟩ := mem_realWs.mp h1
        exact Or.inr (mem_realWs.mpr ⟨b, by rw [hbs]; exact List.mem_append_left _ h2, h3⟩)
    · exact Or.inr (mem_realWs.mpr ⟨nb, by rw [hbs]; simp, hf, hw⟩)

theorem own_pre {A : App V} {st : St V} (h : Own st) (hB : Base A st) (e : Event V) : Own (pre st e) := by
  cases e with
  | update t ws => simp only [pre]; split <;> first | exact own_addBatch h t ws _ ‹_› | exact h
  | fork t ws => simp only [pre]; split <;> first | exact own_addBatch h t ws _ ‹_› | exact h
  | commitFork t =>
    simp only [pre]
    cases hf : findFork st t with
    | none => exact h
    | some f =>
      obtain ⟨hfm, hff, hft⟩ := findFork_spec hf
      simp only
      have hg : ∀ b : Batch V, (if b.id = t then { b with fork := false } else b).id = b.id ∧
          (if b.id = t then { b with fork := false } else b).ids = b.ids ∧ (if b.id = t then { b with fork := false } else b).ws = b.ws := by
        intro b; split <;> simp
      have hm : ∀ b' ∈ st.bs.map (fun b => if b.id = t then { b with fork := false } else b),
          ∃ b ∈ st.bs, b'.id = b.id ∧ b'.ids = b.ids ∧ b'.ws = b.ws := by
        intro b' h'; obtain ⟨b, h1, rfl⟩ := List.mem_map.mp h'; exact ⟨b, h1, hg b⟩
      have hws : (st.bs.map (fun b => if b.id = t then { b with fork := false } else b)).map (·.ws) = st.bs.map (·.ws) := by
        rw [List.map_map]; exact List.map_congr_left (fun b _ => (hg b).2.2)
      constructor
      · intro b' h'; obtain ⟨b, h1, e1, e2, e3⟩ := hm b' h'; rw [e1, e2]; exact h.own b h1
      · intro b' h' s hs; obtain ⟨b, h1, e1, e2, e3⟩ := hm b' h'; rw [e2] at hs; exact h.lt b h1 s hs
      · intro a' ha b' hb s h1 h2
        obtain ⟨a, ha, e1, e2, e3⟩ := hm a' ha; obtain ⟨b, hb, e1', e2', e3'⟩ := hm b' hb
        rw [e2] at h1; rw [e2'] at h2; rw [e1, e1']; exact h.disj a ha b hb s h1 h2
      · intro b' h' w hw; obtain ⟨b, h1, e1, e2, e3⟩ := hm b' h'; rw [e3] at hw; rw [e2]; exact h.bid b h1 w hw
      · intro w hw; refine ⟨(h.done w hw).1, fun b' h' => ?_⟩
        obtain ⟨b, h1, e1, e2, e3⟩ := hm b' h'; rw [e2]; exact (h.done w hw).2 b h1
      · show ∀ w ∈ st.done ++ _, _; rw [hws]; exact h.uniq
      · intro w hw
        have hin : ∀ b ∈ st.bs, (b.fork = false ∨ b.id = t) → w ∈ b.ws →
            w ∈ realWs { st with bs := st.bs.map (fun b => if b.id = t then { b with fork := false } else b) } := by
          intro b h1 h2 h3
          refine mem_realWs.mpr ⟨_, List.mem_map_of_mem h1, ?_, ?_⟩
          · by_cases hbt : b.id = t
            · simp [hbt]
            · rcases h2 with h2 | h2
              · simp [hbt, h2]
              · exact absurd h2 hbt
          · rw [(hg b).2.2]; exact h3
        rcases List.mem_append.mp hw with hw | hw
        · rcases h.kept w hw with h1 | h1
          · exact Or.inl h1
          · obtain ⟨b, h2, h3, h4⟩ := mem_realWs.mp h1
            exact Or.inr (hin b h2 (Or.inl h3) h4)
        · exact Or.inr (hin f hfm (Or.inr hft) hw)
  | discard t =>
    simp only [pre]
    cases hf : findFork st t with
    | none => exact h
    | some f =>
      obtain ⟨hfm, hff, hft⟩ := findFork_spec hf
      simp only
      have hm : ∀ b ∈ st.bs.filter (fun b => decide (b.id ≠ t)), b ∈ st.bs := fun b hb => (List.mem_filter.mp hb).1
      have hsub : ∀ w ∈ st.done ++ ((st.bs.filter (fun b => decide (b.id ≠ t))).map (·.ws)).flatten, w ∈ st.done ++ (st.bs.map (·.ws)).flatten := by
        intro w hw; rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ hw
        · obtain ⟨b, hb, hw⟩ := mem_ws.mp hw; exact List.mem_append_right _ (mem_ws.mpr ⟨b, hm b hb, hw⟩)
      constructor
      · exact fun b hb => h.own b (hm b hb)
      · exact fun b hb => h.lt b (hm b hb)
      · exact fun a ha b hb => h.disj a (hm a ha) b (hm b hb)
      · exact fun b hb => h.bid b (hm b hb)
      · exact fun w hw => ⟨(h.done w hw).1, fun b hb => (h.done w hw).2 b (hm b hb)⟩
      · exact fun w hw w' hw' => h.uniq w (hsub w hw) w' (hsub w' hw')
      · intro w hw
        rcases h.kept w hw with h1 | h1
        · exact Or.inl h1
        · obtain ⟨b, h2, h3, h4⟩ := mem_realWs.mp h1
          refine Or.inr (mem_realWs.mpr ⟨b, List.mem_filter.mpr ⟨h2, ?_⟩, h3, h4⟩)
          simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
          intro hbt
          have := nodup_id_eq hB.ids h2 hfm (hbt.trans hft.symm); subst this
          rw [hff] at h3; cases h3
  | resolve r v => exact h.skel (resolveIn r v) (fun _ => rfl) rfl rfl rfl rfl

/-- The invariant holds in every reachable state. -/
theorem own_step (A : App V) (hA : A.variant = .model) {st : St V} (h : Own st) (hB : Base A st) (e : Event V) : Own (step A st e) :=
  own_stab A hA _ _ (own_revalAll A (own_pre h hB e)) (revalAll_base A _ (pre_base A st e hB)) (revalAll_valid A _)

theorem own_empty : Own (St.empty : St V) := by
  constructor <;> simp [St.empty]

theorem own_reach (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) : Own st := by
  induction h with
  | init => exact own_step A hA own_empty (empty_base A) _
  | step e hr ih => exact own_step A hA ih (reach_inv A hA hr).1 e


/-! ## While a batch waits -/

theorem revalJ_pending (A : App V) (shown : Nat → Option (Shown V)) (ot o : Sig → V) (b : Batch V) (j : Nat)
    (h : ∃ r ∈ b.runs, r.out = none) : ∃ r ∈ (revalJ A shown ot o b j).1.runs, r.out = none := by
  obtain ⟨r, h1, h2⟩ := h
  have hs : ∃ r ∈ (startJ A shown ot o b j).1.runs, r.out = none := by
    unfold startJ
    cases shown j with
    | none => exact ⟨r, List.mem_append_left _ h1, h2⟩
    | some c =>
      simp only
      split
      · exact ⟨r, h1, h2⟩
      · exact ⟨r, List.mem_append_left _ h1, h2⟩
  unfold revalJ
  cases ownRun b j with
  | none => exact hs
  | some q =>
    simp only
    split
    · exact ⟨r, h1, h2⟩
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩

/-- Validation does not complete the work of a batch. -/
theorem revalB_not_ready (A : App V) (st : St V) (b : Batch V) (h : ready b = false) : ready (revalB A st b).1 = false := by
  have hs := revalB_skel A st b
  simp only [skel, Prod.mk.injEq] at hs
  unfold ready at h ⊢
  rw [hs.2.2.2]
  cases hf : b.fork with
  | true => rfl
  | false =>
    simp only [hf, Bool.not_false, Bool.true_and, List.all_eq_false, Option.not_isSome_iff_eq_none] at h ⊢
    have key : ∀ (L : List Nat) (acc : Batch V × List Ev), (∃ r ∈ acc.1.runs, r.out = none) →
        ∃ r ∈ (L.foldl (fun acc j => let p := revalJ A st.shown (ov A (ownView A st b)) (ov A (view A st b)) acc.1 j; (p.1, acc.2 ++ p.2)) acc).1.runs, r.out = none := by
      intro L
      induction L with
      | nil => exact fun _ h => h
      | cons j L ih => exact fun acc h => ih _ (revalJ_pending A _ _ _ acc.1 j h)
    exact key _ (b, []) h

/-- No open batch has the id `t`. -/
def Gone (t : Nat) (st : St V) : Prop := ∀ b ∈ st.bs, t ∉ b.ids

theorem gone_revalAll (A : App V) {t : Nat} {st : St V} (h : Gone t st) : Gone t (revalAll A st) := by
  intro b hb
  rw [revalAll_bs, List.mem_map] at hb
  obtain ⟨x, h1, rfl⟩ := hb
  have hs := revalB_skel A st x
  simp only [skel, Prod.mk.injEq] at hs
  rw [hs.2.1]; exact h x h1

theorem gone_stab (A : App V) (hA : A.variant = .model) (t : Nat) : ∀ (n : Nat) (st : St V), Gone t st → Gone t (stab A n st)
  | 0, _, h => h
  | n + 1, st, h => by
    unfold stab
    cases hf : st.bs.find? ready with
    | none => exact h
    | some c =>
      have hc := List.mem_of_find?_eq_some hf
      refine gone_stab A hA t n _ ?_
      unfold advance; rw [hA]; simp only
      cases hn : nearest st.bs c with
      | none => exact gone_revalAll A (fun b hb => h b (List.mem_filter.mp hb).1)
      | some a =>
        refine gone_revalAll A (fun b hb => ?_)
        rcases mergeSt_mem hb with rfl | ⟨h1, _, _⟩
        · simp only [mergeInto, List.mem_append, not_or]; exact ⟨h a (nearest_mem hn).1, h c hc⟩
        · exact h b h1

/-- In the settlement loop, when only the batch with the id `t` can have become complete and it still waits at the end, nothing
  has been committed. -/
theorem stab_waits (A : App V) (hA : A.variant = .model) (t : Nat) : ∀ (n : Nat) (st : St V), Own st → Base A st → Valid A st →
    (∀ b ∈ st.bs, t ∉ b.ids → ready b = false) → ¬ Gone t (stab A n st) →
    (stab A n st).done = st.done ∧ (stab A n st).dom = st.dom ∧ (stab A n st).shown = st.shown
  | 0, _, _, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, st, h, hB, hV, hJ, hw => by
    unfold stab at hw ⊢
    cases hf : st.bs.find? ready with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some c =>
      rw [hf] at hw
      have hc := List.mem_of_find?_eq_some hf
      have hr := List.find?_some hf
      have ht : t ∈ c.ids := by
        refine Classical.byContradiction (fun hn => ?_)
        rw [hJ c hc hn] at hr; cases hr
      obtain ⟨h1, h2, _⟩ := advance_inv A hA st c hB hV hc hr
      have h3 := own_advance A hA h hB.ids hc hr
      cases hn : nearest st.bs c with
      | none =>
        refine absurd (gone_stab A hA t n _ ?_) hw
        unfold advance; rw [hA]; simp only [hn]
        refine gone_revalAll A (fun b hb hbt => ?_)
        simp only [commitB, List.mem_filter, decide_eq_true_eq] at hb
        exact hb.2 (h.disj b hb.1 c hc t hbt ht)
      | some a =>
        have hadv : advance A st c = revalAll A (mergeSt st a c) := by unfold advance; rw [hA]; simp only [hn]
        have hJ' : ∀ b ∈ (advance A st c).bs, t ∉ b.ids → ready b = false := by
          intro b hb hbt
          rw [hadv, revalAll_bs, List.mem_map] at hb
          obtain ⟨x, hx, rfl⟩ := hb
          have hs := revalB_skel A (mergeSt st a c) x
          simp only [skel, Prod.mk.injEq] at hs
          rw [hs.2.1] at hbt
          refine revalB_not_ready A _ x ?_
          rcases mergeSt_mem hx with rfl | ⟨h4, _, _⟩
          · exact absurd (by simp [mergeInto, ht]) hbt
          · exact hJ x h4 hbt
        obtain ⟨i1, i2, i3⟩ := stab_waits A hA t n _ h3 h1 h2 hJ' hw
        exact ⟨i1.trans (by rw [hadv]; rfl), i2.trans (by rw [hadv]; rfl), i3.trans (by rw [hadv]; rfl)⟩

/-- **While the batch of an update waits, nothing is committed** (state.eager.pending, async.batch.wait): if after the flush of
  an update the batch with its writes is still open, then the committed values, the committed async values and the DOM
  are those of before. -/
theorem update_waits (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V))
    (hw : Waits (step A st (.update t ws)) t) :
    (step A st (.update t ws)).done = st.done ∧ (step A st (.update t ws)).dom = st.dom ∧ (step A st (.update t ws)).shown = st.shown := by
  obtain ⟨hB, _, hN⟩ := reach_inv A hA h
  have hO := own_reach A hA h
  have hp : pre st (.update t ws) = addBatch st t ws false := by simp [pre, ht]
  have := stab_waits A hA t (realCount (revalAll A (pre st (.update t ws)))) (revalAll A (pre st (.update t ws)))
    (own_revalAll A (own_pre hO hB _)) (revalAll_base A _ (pre_base A st _ hB)) (revalAll_valid A _) ?_ ?_
  · rw [hp] at this; rw [step, hp]; exact this
  · intro b hb hbt
    rw [revalAll_bs, List.mem_map, hp] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    have hs := revalB_skel A (addBatch st t ws false) x
    simp only [skel, Prod.mk.injEq] at hs
    rw [hs.2.1] at hbt
    refine revalB_not_ready A _ x ?_
    simp only [addBatch, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hN x hx
    · exact absurd (by simp [newBatch]) hbt
  · obtain ⟨b, h1, _, h2⟩ := hw
    exact fun hg => hg b h1 h2

/-! ## The values after an update -/

theorem clock_stab (A : App V) (hA : A.variant = .model) : ∀ (n : Nat) (st : St V), (stab A n st).clock = st.clock
  | 0, _ => rfl
  | n + 1, st => by
    unfold stab
    cases st.bs.find? ready with
    | none => rfl
    | some c =>
      simp only; rw [clock_stab A hA n]
      unfold advance; rw [hA]; simp only
      cases nearest st.bs c <;> rfl

theorem clock_update (A : App V) (hA : A.variant = .model) {st : St V} {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V)) :
    (step A st (.update t ws)).clock = t + 1 := by
  unfold step settle
  rw [clock_stab A hA]
  simp [pre, ht, revalAll, addBatch]

theorem hist_mem {st : St V} (h : Own st) {w : W V} (hw : w ∈ st.hist) :
    w ∈ st.done ++ (st.bs.map (·.ws)).flatten ∧ w.bid < st.clock := by
  rcases h.kept w hw with h1 | h1
  · exact ⟨List.mem_append_left _ h1, (h.done w h1).1⟩
  · obtain ⟨b, h2, _, h4⟩ := mem_realWs.mp h1
    exact ⟨List.mem_append_right _ (mem_ws.mpr ⟨b, h2, h4⟩), h.lt b h2 _ (h.bid b h2 w h4)⟩

theorem hist_update (A : App V) {st : St V} {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V)) :
    (step A st (.update t ws)).hist = st.hist ++ (dedup ws).map (fun p => ⟨p.1, p.2, t⟩) := by
  rw [hist_step]; simp [pre, ht, addBatch, newBatch]

/-- After an update, the latest value of a source that it writes is the value written, whether or not its batch waits. -/
theorem eagerSrc_written (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V))
    {i : Nat} {v : V} (hi : (i, v) ∈ dedup ws) : eagerSrc A (step A st (.update t ws)) i = v := by
  have h' : Reach A (step A st (.update t ws)) := .step _ h
  have hO := own_reach A hA h'
  have hw : (⟨i, v, t⟩ : W V) ∈ (step A st (.update t ws)).hist := by
    rw [hist_update A ht]; exact List.mem_append_right _ (List.mem_map.mpr ⟨(i, v), hi, rfl⟩)
  rcases ext_eager_latest A hA h' i with ⟨hno, _⟩ | ⟨w, h1, h2, h3, h4⟩
  · exact absurd rfl (hno _ hw)
  · have h5 := h4 _ hw rfl
    have h6 := (hist_mem hO h1).2
    rw [clock_update A hA ht] at h6
    have h7 : w = ⟨i, v, t⟩ := hO.uniq w (hist_mem hO h1).1 _ (hist_mem hO hw).1 h2 (by simp only at h5 ⊢; omega)
    rw [h3, h7]

/-- After an update, the latest value of a source that it does not write is that of before. -/
theorem eagerSrc_other (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V))
    {i : Nat} (hi : ∀ v, (i, v) ∉ dedup ws) : eagerSrc A (step A st (.update t ws)) i = eagerSrc A st i := by
  have h' : Reach A (step A st (.update t ws)) := .step _ h
  have hO := own_reach A hA h
  have hm : ∀ w : W V, w.src = i → (w ∈ (step A st (.update t ws)).hist ↔ w ∈ st.hist) := by
    intro w hw
    rw [hist_update A ht, List.mem_append]
    refine ⟨fun h => h.resolve_right (fun h => ?_), Or.inl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact hi p.2 (by simp only at hw; rw [← hw]; exact hp)
  rcases ext_eager_latest A hA h i with ⟨a1, a2⟩ | ⟨w, a1, a2, a3, a4⟩ <;>
    rcases ext_eager_latest A hA h' i with ⟨b1, b2⟩ | ⟨w', b1, b2, b3, b4⟩
  · rw [a2, b2]
  · exact absurd b2 (a1 w' ((hm w' b2).mp b1))
  · exact absurd a2 (b1 w ((hm w a2).mpr a1))
  · have c1 := (hm w' b2).mp b1
    have c2 := a4 w' c1 b2
    have c3 := b4 w ((hm w a2).mpr a1) a2
    have : w' = w := hO.uniq w' (hist_mem hO c1).1 w (hist_mem hO a1).1 (b2.trans a2.symm) (Nat.le_antisymm c2 c3)
    rw [a3, b3, this]

/-- When the batch of an update does not wait after its flush, the committed values have its writes. -/
theorem sigma_written (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V))
    (hn : ¬ Waits (step A st (.update t ws)) t) {i : Nat} {v : V} (hi : (i, v) ∈ dedup ws) : sigma A (step A st (.update t ws)) i = v := by
  have h' : Reach A (step A st (.update t ws)) := .step _ h
  have hO := own_reach A hA h'
  have hw : (⟨i, v, t⟩ : W V) ∈ (step A st (.update t ws)).hist := by
    rw [hist_update A ht]; exact List.mem_append_right _ (List.mem_map.mpr ⟨(i, v), hi, rfl⟩)
  have hd : (⟨i, v, t⟩ : W V) ∈ (step A st (.update t ws)).done := by
    rcases hO.kept _ hw with h1 | h1
    · exact h1
    · obtain ⟨b, h2, h3, h4⟩ := mem_realWs.mp h1
      exact absurd ⟨b, h2, h3, hO.bid b h2 _ h4⟩ hn
  unfold sigma srcVal
  cases hl : latest (step A st (.update t ws)).done i with
  | none => exact absurd rfl (latest_none hl _ hd)
  | some w =>
    obtain ⟨h1, h2, h3⟩ := latest_spec hl
    have h5 := h3 _ hd rfl
    have h6 := (hO.done w h1).1
    rw [clock_update A hA ht] at h6
    have : w = ⟨i, v, t⟩ := hO.uniq w (List.mem_append_left _ h1) _ (List.mem_append_left _ hd) h2 (by simp only at h5 ⊢; omega)
    rw [this]

/-- While a batch waits, no committed write is one of its writes: the committed values do not show it. -/
theorem waits_hidden (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) {t : Nat} (hw : Waits st t) :
    ∀ w ∈ st.done, w.bid ≠ t := by
  obtain ⟨b, h1, _, h2⟩ := hw
  intro w hd he
  exact ((own_reach A hA h).done w hd).2 b h1 (he ▸ h2)

/-- When no batch other than forks is open, the latest values are the committed ones. -/
theorem eagerSrc_settled (A : App V) {st : St V} (h : ∀ b ∈ st.bs, b.fork = true) : eagerSrc A st = sigma A st := by
  have : realWs st = [] := by
    unfold realWs
    rw [List.filter_eq_nil_iff.mpr (fun b hb => by simp [h b hb])]; rfl
  funext i; simp [eagerSrc, sigma, this]

end SvelteAsync.Pkg04State12
