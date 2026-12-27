/-
  Annex D.9 (SvelteAsync), work package 08-async-11: every operation of the machine of `Pkg08Async11.lean` keeps the
  invariant `G`, and no batch waits for a merge when an input has been processed.
-/
import SvelteAsync.Pkg08Async11Base

namespace SvelteAsync.Pkg08Async11

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

/-! ## Operations that change no evaluation -/

theorem g_map {P : Prog V} {st st' : St V} (g : G P st) (f : Batch V → Batch V) (hbs : st'.bs = st.bs.map f)
    (hf : ∀ x, (f x).id = x.id ∧ (f x).mrg = x.mrg ∧ (f x).w.ev = x.w.ev ∧ (x.fork = false → (f x).fork = false))
    (hc : st'.com.ev = st.com.ev) (hl : st'.log = st.log) (ha : st'.ab = st.ab) (hn : st'.next = st.next) :
    G P st' := by
  have hm : ∀ x ∈ st'.bs, ∃ y ∈ st.bs, f y = x := fun x hx => by rw [hbs] at hx; simpa using hx
  have hm' : ∀ x ∈ st.bs, f x ∈ st'.bs := fun x hx => by rw [hbs]; exact List.mem_map_of_mem hx
  have hh : ∀ j e, Has st j e → Has st' j e := by rintro j e ⟨s, hs, h⟩; exact ⟨s, hl ▸ hs, h⟩
  have hid : st'.bs.map (·.id) = st.bs.map (·.id) := by
    rw [hbs, List.map_map]; exact List.map_congr_left fun x _ => (hf x).1
  constructor
  · exact pairwise_ids hid g.ids
  · intro x hx; obtain ⟨y, hy, rfl⟩ := hm x hx; rw [(hf y).1, hn]; exact g.idlt y hy
  · intro j e h; exact hh j e (g.comlog j e (hc ▸ h))
  · intro x hx j e h; obtain ⟨y, hy, rfl⟩ := hm x hx; exact hh j e (g.blog y hy j e ((hf y).2.2.1 ▸ h))
  · intro s hs; exact g.range s (hl ▸ hs)
  · intro s hs; rw [hn]; exact g.loglt s (hl ▸ hs)
  · intro s hs s' hs' h; exact g.loguniq s (hl ▸ hs) s' (hl ▸ hs') h
  · intro i hi; rw [hn]; exact g.ablt i (ha ▸ hi)
  · intro x hx j e h; obtain ⟨y, hy, rfl⟩ := hm x hx; rw [hc]; exact g.disj1 y hy j e ((hf y).2.2.1 ▸ h)
  · intro x hx x' hx' j e h h'
    obtain ⟨y, hy, rfl⟩ := hm x hx; obtain ⟨y', hy', rfl⟩ := hm x' hx'
    rw [(hf y).1, (hf y').1]; exact g.disj2 y hy y' hy' j e ((hf y).2.2.1 ▸ h) ((hf y').2.2.1 ▸ h')
  · intro x hx j e h hi; obtain ⟨y, hy, rfl⟩ := hm x hx
    obtain ⟨c, hc, h1, h2⟩ := g.held y hy j e ((hf y).2.2.1 ▸ h) (ha ▸ hi)
    exact ⟨f c, hm' c hc, by rw [(hf c).2.1, (hf y).1]; exact h1, by rw [(hf c).2.2.1]; exact h2⟩
  · intro x hx i hi; obtain ⟨y, hy, rfl⟩ := hm x hx
    obtain ⟨h1, h2, a, h3, h4, h5⟩ := g.mrgOk y hy i ((hf y).2.1 ▸ hi)
    exact ⟨(hf y).2.2.2 h1, by rw [(hf y).1]; exact h2, f a, hm' a h3, by rw [(hf a).1]; exact h4, (hf a).2.2.2 h5⟩
  · intro j e h hi
    obtain ⟨⟨s, hs, h1⟩, c, h2, h3, h4⟩ := g.comab j e (hc ▸ h) (ha ▸ hi)
    exact ⟨⟨s, hl ▸ hs, h1⟩, f c, hm' c h2, (hf c).2.2.2 h3, by rw [(hf c).2.2.1]; exact h4⟩
  · intro s hs h1 e h2 h3; rw [ha]; exact g.repl s (hl ▸ hs) h1 e h2 h3
  · intro s hs h1 h2
    rcases g.lost s (hl ▸ hs) h1 (ha ▸ h2) with h | ⟨b, hb, h⟩
    · exact .inl (hc ▸ h)
    · exact .inr ⟨f b, hm' b hb, by rw [(hf b).2.2.1]; exact h⟩
  · intro s hs e he; exact ⟨(g.logold s (hl ▸ hs) e he).1, hh _ _ (g.logold s (hl ▸ hs) e he).2⟩
  · intro s hs; exact g.logrun s (hl ▸ hs)

theorem g_record {P : Prog V} {st : St V} (g : G P st) (i j id : Nat) (v : V) : G P (record st i j id v) := by
  refine g_map g (fun x => if x.id = i then { x with w := { x.w with val := upd x.w.val j (some v) } } else x)
    rfl (fun x => ?_) rfl rfl rfl rfl
  split <;> exact ⟨rfl, rfl, rfl, fun h => h⟩

theorem g_unfork {P : Prog V} {st : St V} (g : G P st) (i : Nat) : G P (unfork st i) := by
  refine g_map g (fun x => if x.id = i then { x with fork := false } else x) rfl (fun x => ?_) rfl rfl rfl rfl
  split
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, fun h => h⟩

theorem g_addBatch {P : Prog V} {st : St V} (g : G P st) (f : Bool) (ws : List (Nat × V)) :
    G P (addBatch P st f ws) := by
  have hm : ∀ x ∈ (addBatch P st f ws).bs, x ∈ st.bs ∨ (x.id = st.next ∧ x.mrg = [] ∧ x.w.ev = fun _ => none) := by
    intro x hx
    simp only [addBatch, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact .inl hx
    · exact .inr ⟨rfl, rfl, rfl⟩
  have hm' : ∀ x ∈ st.bs, x ∈ (addBatch P st f ws).bs := fun x hx => List.mem_append_left _ hx
  constructor
  · simp only [addBatch, List.pairwise_append, List.pairwise_singleton, List.mem_singleton, true_and]
    exact ⟨g.ids, fun a ha b hb => by rw [hb]; exact g.idlt a ha⟩
  · intro x hx
    rcases hm x hx with h | ⟨h, _⟩
    · exact Nat.lt_succ_of_lt (g.idlt x h)
    · rw [h]; exact Nat.lt_succ_self _
  · exact g.comlog
  · intro x hx j e h
    rcases hm x hx with h' | ⟨_, _, h'⟩
    · exact g.blog x h' j e h
    · rw [h'] at h; cases h
  · exact g.range
  · intro s hs; exact Nat.lt_succ_of_lt (g.loglt s hs)
  · exact g.loguniq
  · intro i hi; exact Nat.lt_succ_of_lt (g.ablt i hi)
  · intro x hx j e h
    rcases hm x hx with h' | ⟨_, _, h'⟩
    · exact g.disj1 x h' j e h
    · rw [h'] at h; cases h
  · intro x hx y hy j e h h'
    rcases hm x hx with hx | ⟨_, _, hx⟩ <;> rcases hm y hy with hy | ⟨_, _, hy⟩
    · exact g.disj2 x hx y hy j e h h'
    · rw [hy] at h'; cases h'
    · rw [hx] at h; cases h
    · rw [hx] at h; cases h
  · intro x hx j e h hi
    rcases hm x hx with h' | ⟨_, _, h'⟩
    · obtain ⟨c, hc, h''⟩ := g.held x h' j e h hi; exact ⟨c, hm' c hc, h''⟩
    · rw [h'] at h; cases h
  · intro x hx i hi
    rcases hm x hx with h' | ⟨_, h', _⟩
    · obtain ⟨h1, h2, a, h3, h4⟩ := g.mrgOk x h' i hi; exact ⟨h1, h2, a, hm' a h3, h4⟩
    · rw [h'] at hi; cases hi
  · intro j e h hi
    obtain ⟨h1, c, h2, h3⟩ := g.comab j e h hi; exact ⟨h1, c, hm' c h2, h3⟩
  · exact g.repl
  · intro s hs h1 h2
    rcases g.lost s hs h1 h2 with h | ⟨b, hb, h⟩
    · exact .inl h
    · exact .inr ⟨b, hm' b hb, h⟩
  · exact g.logold
  · exact g.logrun

/-! ## Discard and drop -/

theorem mem_ne {l : List (Batch V)} {i : Nat} {x : Batch V} : x ∈ l.filter (·.id != i) ↔ x ∈ l ∧ x.id ≠ i := by simp

theorem g_discard {P : Prog V} {st : St V} (g : G P st) (i : Nat) : G P (discard P st i) := by
  unfold discard
  split
  · exact g
  · next b hb =>
    have hbm := List.mem_of_find?_eq_some hb
    have h2 := List.find?_some hb
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨rfl, hfork⟩ := h2
    have hm : ∀ x ∈ st.bs, x.fork = false → x ∈ st.bs.filter (·.id != b.id) := fun x hx h =>
      mem_ne.2 ⟨hx, fun he => by rw [g.eq hx hbm he, hfork] at h; cases h⟩
    have hs : ∀ x ∈ st.bs.filter (·.id != b.id), x ∈ st.bs := fun x hx => (mem_ne.1 hx).1
    constructor
    · exact g.ids.sublist List.filter_sublist
    · intro x hx; exact g.idlt x (hs x hx)
    · exact g.comlog
    · intro x hx; exact g.blog x (hs x hx)
    · exact g.range
    · exact g.loglt
    · exact g.loguniq
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨j, _, e, he, _, rfl⟩ := mem_sigsOf.1 hi; exact g.lt (g.blog b hbm j e he)
      · exact g.ablt i hi
    · intro x hx; exact g.disj1 x (hs x hx)
    · intro x hx y hy; exact g.disj2 x (hs x hx) y (hs y hy)
    · intro x hx j e h hi
      rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨k, _, e', he, _, h'⟩ := mem_sigsOf.1 hi
        obtain ⟨rfl, rfl⟩ := Has.uniq g (g.blog b hbm k e' he) (g.blog x (hs x hx) j e h) h'
        exact absurd (g.disj2 x (hs x hx) b hbm _ _ h he) (mem_ne.1 hx).2
      · obtain ⟨c, hc, h1, h2⟩ := g.held x (hs x hx) j e h hi
        exact ⟨c, hm c hc (g.mrgOk c hc _ h1).1, h1, h2⟩
    · intro x hx k hk
      obtain ⟨h1, h2, a, h3, h4, h5⟩ := g.mrgOk x (hs x hx) k hk
      exact ⟨h1, h2, a, hm a h3 h5, h4, h5⟩
    · intro j e h hi
      rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨k, _, e', he, _, h'⟩ := mem_sigsOf.1 hi
        obtain ⟨rfl, rfl⟩ := Has.uniq g (g.blog b hbm k e' he) (g.comlog j e h) h'
        exact absurd h (g.disj1 b hbm _ _ he)
      · obtain ⟨h1, c, h2, h3, h4⟩ := g.comab j e h hi; exact ⟨h1, c, hm c h2 h3, h3, h4⟩
    · intro s hs h1 e h2 h3; exact List.mem_append_right _ (g.repl s hs h1 e h2 h3)
    · intro s hs h1 h2
      rcases g.lost s hs h1 (fun h => h2 (List.mem_append_right _ h)) with h | ⟨x, hx, h⟩
      · exact .inl h
      · by_cases hi : x.id = b.id
        · rw [g.eq hx hbm hi] at h
          exact absurd (List.mem_append_left _ (mem_sigsOf.2 ⟨_, g.range s hs, _, h, h1, rfl⟩)) h2
        · exact .inr ⟨x, mem_ne.2 ⟨hx, hi⟩, h⟩
    · exact g.logold
    · exact g.logrun

theorem mem_evalsOf {st : St V} {j : Nat} {e : Eval V} :
    e ∈ evalsOf st j ↔ st.com.ev j = some e ∨ ∃ b ∈ st.bs, b.w.ev j = some e := by
  simp [evalsOf]

theorem upd_none {f : Nat → Option (Eval V)} {j k : Nat} {e : Eval V} (h : upd f j none k = some e) :
    k ≠ j ∧ f k = some e := by
  by_cases hk : k = j
  · subst hk; simp [upd] at h
  · exact ⟨hk, by simpa [upd, hk] using h⟩

theorem g_drop {P : Prog V} {st : St V} (g : G P st) (j : Nat) : G P (drop st j) := by
  let f : Batch V → Batch V := fun b => { b with w := { b.w with ev := upd b.w.ev j none } }
  have hm : ∀ x ∈ (drop st j).bs, ∃ y ∈ st.bs, f y = x := fun x hx => by
    simpa only [drop, List.mem_map] using hx
  have hm' : ∀ x ∈ st.bs, f x ∈ (drop st j).bs := fun x hx => by
    simp only [drop, List.mem_map]; exact ⟨x, hx, rfl⟩
  have hev : ∀ e ∈ evalsOf st j, Has st j e := fun e he => by
    rcases mem_evalsOf.1 he with h | ⟨b, hb, h⟩
    · exact g.comlog j e h
    · exact g.blog b hb j e h
  -- an evaluation of another reaction is aborted only if it was before
  have hold : ∀ k e, k ≠ j → Has st k e → e.id ∈ (drop st j).ab → e.id ∈ st.ab := by
    intro k e hk h hi
    rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨e', he, _, h'⟩ := mem_sigs.1 hi
      exact absurd (Has.uniq g (hev e' he) h h').1.symm hk
    · exact hi
  constructor
  · refine pairwise_ids ?_ g.ids
    simp only [drop, List.map_map]; exact List.map_congr_left fun _ _ => rfl
  · intro x hx; obtain ⟨y, hy, rfl⟩ := hm x hx; exact g.idlt y hy
  · intro k e h; exact g.comlog k e (upd_none h).2
  · intro x hx k e h; obtain ⟨y, hy, rfl⟩ := hm x hx; exact g.blog y hy k e (upd_none h).2
  · exact g.range
  · exact g.loglt
  · exact g.loguniq
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨e, he, _, rfl⟩ := mem_sigs.1 hi; exact g.lt (hev e he)
    · exact g.ablt i hi
  · intro x hx k e h h'; obtain ⟨y, hy, rfl⟩ := hm x hx; exact g.disj1 y hy k e (upd_none h).2 (upd_none h').2
  · intro x hx x' hx' k e h h'
    obtain ⟨y, hy, rfl⟩ := hm x hx; obtain ⟨y', hy', rfl⟩ := hm x' hx'
    exact g.disj2 y hy y' hy' k e (upd_none h).2 (upd_none h').2
  · intro x hx k e h hi
    obtain ⟨y, hy, rfl⟩ := hm x hx
    obtain ⟨hk, h⟩ := upd_none h
    obtain ⟨c, hc, h1, h2⟩ := g.held y hy k e h (hold k e hk (g.blog y hy k e h) hi)
    exact ⟨f c, hm' c hc, h1, by simpa [f, upd, hk] using h2⟩
  · intro x hx i hi
    obtain ⟨y, hy, rfl⟩ := hm x hx
    obtain ⟨h1, h2, a, h3, h4⟩ := g.mrgOk y hy i hi
    exact ⟨h1, h2, f a, hm' a h3, h4⟩
  · intro k e h hi
    obtain ⟨hk, h⟩ := upd_none h
    obtain ⟨h1, c, h2, h3, h4⟩ := g.comab k e h (hold k e hk (g.comlog k e h) hi)
    exact ⟨h1, f c, hm' c h2, h3, by simpa [f, upd, hk] using h4⟩
  · intro s hs h1 e h2 h3; exact List.mem_append_right _ (g.repl s hs h1 e h2 h3)
  · intro s hs h1 h2
    have h := g.lost s hs h1 (fun h => h2 (List.mem_append_right _ h))
    by_cases hk : s.node = j
    · rw [hk] at h
      exact absurd (List.mem_append_left _ (mem_sigs.2 ⟨s.ev, mem_evalsOf.2 h, h1, rfl⟩)) h2
    · rcases h with h | ⟨b, hb, h⟩
      · exact .inl (by simpa [drop, upd, hk] using h)
      · exact .inr ⟨f b, hm' b hb, by simpa [f, upd, hk] using h⟩
  · exact g.logold
  · exact g.logrun

/-! ## Merge -/

/-- The batch into which `l` was merged. -/
def merged (l e : Batch V) : Batch V :=
  { e with w := l.w.over e.w, mrg := (l.mrg ++ e.mrg).filter (· != e.id) }

/-- Another batch after the merge. -/
def renamed (l e x : Batch V) : Batch V := { x with mrg := x.mrg.map fun i => if i = l.id then e.id else i }

theorem mem_merge {P : Prog V} {st : St V} (g : G P st) {l e : Batch V} (he : e ∈ st.bs) (hle : e.id < l.id)
    {x : Batch V} : x ∈ (merge P st l e).bs ↔
      x = merged l e ∨ ∃ y ∈ st.bs, y.id ≠ l.id ∧ y.id ≠ e.id ∧ x = renamed l e y := by
  simp only [merge, List.mem_map, mem_ne]
  constructor
  · rintro ⟨y, ⟨hy, h1⟩, rfl⟩
    by_cases h : y.id = e.id
    · rw [g.eq hy he h]; exact .inl (by simp [merged])
    · exact .inr ⟨y, hy, h1, h, by simp [h, renamed]⟩
  · rintro (rfl | ⟨y, hy, h1, h2, rfl⟩)
    · exact ⟨e, ⟨he, Nat.ne_of_lt hle⟩, by simp [merged]⟩
    · exact ⟨y, ⟨hy, h1⟩, by simp [h2, renamed]⟩

theorem merged_ev {l e : Batch V} {j : Nat} {x : Eval V} (h : (merged l e).w.ev j = some x) :
    l.w.ev j = some x ∨ (l.w.ev j = none ∧ e.w.ev j = some x) := by
  simp only [merged, World.over] at h
  cases hl : l.w.ev j with
  | some y => rw [hl] at h; exact .inl (by simpa using h)
  | none => rw [hl] at h; exact .inr ⟨rfl, by simpa using h⟩

theorem merged_some {l e : Batch V} {j : Nat} (h : (l.w.ev j).isSome = true ∨ (e.w.ev j).isSome = true) :
    ((merged l e).w.ev j).isSome = true := by
  simp only [merged, World.over]
  cases hl : l.w.ev j <;> simp_all

theorem g_merge {P : Prog V} {st : St V} (g : G P st) {l e : Batch V} (hl : l ∈ st.bs) (he : e ∈ st.bs)
    (hle : e.id < l.id) (hef : e.fork = false) (hmax : ∀ i ∈ l.mrg, i ≤ e.id) :
    G P (merge P st l e) := by
  have mm := fun {x} => mem_merge (P := P) g he hle (x := x)
  have hM : merged l e ∈ (merge P st l e).bs := mm.2 (.inl rfl)
  have hR : ∀ y ∈ st.bs, y.id ≠ l.id → y.id ≠ e.id → renamed l e y ∈ (merge P st l e).bs :=
    fun y hy h1 h2 => mm.2 (.inr ⟨y, hy, h1, h2, rfl⟩)
  -- the aborts are those of evaluations of `e` that have one in `l`
  have hab : ∀ i ∈ (merge P st l e).ab,
      (∃ j x, e.w.ev j = some x ∧ (l.w.ev j).isSome = true ∧ x.id = i) ∨ i ∈ st.ab := by
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨j, _, x, hx, _, rfl⟩ := mem_sigsOf.1 hi
      split at hx
      · next h => exact .inl ⟨j, x, hx, h, rfl⟩
      · cases hx
    · exact .inr hi
  have hMlog : ∀ j x, (merged l e).w.ev j = some x → Has st j x := fun j x h => by
    rcases merged_ev h with h | ⟨_, h⟩
    · exact g.blog l hl j x h
    · exact g.blog e he j x h
  -- a batch that has an evaluation still has one, or the merged batch has it
  have hsome : ∀ c ∈ st.bs, ∀ k, (c.w.ev k).isSome = true → ∀ i, i ≠ l.id → i ∈ c.mrg → i ≠ e.id ∨ c.id ≠ l.id →
      ∃ y ∈ (merge P st l e).bs, i ∈ y.mrg ∧ (y.w.ev k).isSome = true := by
    intro c hc k h i hil hi hie
    have hic := (g.mrgOk c hc i hi).2.1
    by_cases h1 : c.id = l.id
    · rw [g.eq hc hl h1] at h hi
      refine ⟨_, hM, ?_, merged_some (.inl h)⟩
      simp only [merged, List.mem_filter, List.mem_append, bne_iff_ne]
      exact ⟨.inl hi, hie.resolve_right (fun h => h h1)⟩
    · by_cases h2 : c.id = e.id
      · rw [g.eq hc he h2] at h hi hic
        refine ⟨_, hM, ?_, merged_some (.inr h)⟩
        simp only [merged, List.mem_filter, List.mem_append, bne_iff_ne]
        exact ⟨.inr hi, Nat.ne_of_lt hic⟩
      · exact ⟨_, hR c hc h1 h2, List.mem_map.2 ⟨i, hi, by simp [hil]⟩, h⟩
  constructor
  · refine List.pairwise_map.2 ((g.ids.sublist List.filter_sublist).imp ?_)
    intro a b h; split <;> split <;> exact h
  · intro x hx
    rcases mm.1 hx with rfl | ⟨y, hy, _, _, rfl⟩
    · exact g.idlt e he
    · exact g.idlt y hy
  · exact g.comlog
  · intro x hx j z h
    rcases mm.1 hx with rfl | ⟨y, hy, _, _, rfl⟩
    · exact hMlog j z h
    · exact g.blog y hy j z h
  · exact g.range
  · exact g.loglt
  · exact g.loguniq
  · intro i hi
    rcases hab i hi with ⟨j, x, hx, _, rfl⟩ | hi
    · exact g.lt (g.blog e he j x hx)
    · exact g.ablt i hi
  · intro x hx j z h
    rcases mm.1 hx with rfl | ⟨y, hy, _, _, rfl⟩
    · rcases merged_ev h with h | ⟨_, h⟩
      · exact g.disj1 l hl j z h
      · exact g.disj1 e he j z h
    · exact g.disj1 y hy j z h
  · intro x hx y hy j z h h'
    replace hx := mm.1 hx
    replace hy := mm.1 hy
    rcases hx with rfl | ⟨x, hx, hx1, hx2, rfl⟩ <;> rcases hy with rfl | ⟨y, hy, hy1, hy2, rfl⟩
    · rfl
    · rcases merged_ev h with h | ⟨_, h⟩
      · exact absurd (g.disj2 y hy l hl j z h' h) hy1
      · exact absurd (g.disj2 y hy e he j z h' h) hy2
    · rcases merged_ev h' with h' | ⟨_, h'⟩
      · exact absurd (g.disj2 x hx l hl j z h h') hx1
      · exact absurd (g.disj2 x hx e he j z h h') hx2
    · exact g.disj2 x hx y hy j z h h'
  · -- held
    intro x hx j z hz hi
    replace hx := mm.1 hx
    rcases hx with rfl | ⟨x, hx, hx1, hx2, rfl⟩
    · rcases hab _ hi with ⟨k, w, hw, hk, hid⟩ | hi
      · obtain ⟨rfl, rfl⟩ := Has.uniq g (g.blog e he k w hw) (hMlog j z hz) hid
        rcases merged_ev hz with h | ⟨h, _⟩
        · exact absurd (g.disj2 e he l hl _ _ hw h) (Nat.ne_of_lt hle)
        · rw [h] at hk; cases hk
      · rcases merged_ev hz with h | ⟨h, h'⟩
        · obtain ⟨c, hc, h1, h2⟩ := g.held l hl j z h hi
          have hlt := (g.mrgOk c hc _ h1).2.1
          have h3 : c.id ≠ l.id := (Nat.ne_of_lt hlt).symm
          have h4 : c.id ≠ e.id := (Nat.ne_of_lt (Nat.lt_trans hle hlt)).symm
          exact ⟨_, hR c hc h3 h4, List.mem_map.2 ⟨l.id, h1, by simp [merged]⟩, h2⟩
        · obtain ⟨c, hc, h1, h2⟩ := g.held e he j z h' hi
          refine hsome c hc j h2 e.id (Nat.ne_of_lt hle) h1 (.inr fun h3 => ?_)
          rw [g.eq hc hl h3, h] at h2; cases h2
    · rcases hab _ hi with ⟨k, w, hw, _, hid⟩ | hi
      · obtain ⟨rfl, rfl⟩ := Has.uniq g (g.blog e he k w hw) (g.blog x hx j z hz) hid
        exact absurd (g.disj2 x hx e he _ _ hz hw) hx2
      · obtain ⟨c, hc, h1, h2⟩ := g.held x hx j z hz hi
        exact hsome c hc j h2 x.id hx1 h1 (.inl hx2)
  · -- mrgOk
    intro x hx i hi
    have ex : ∀ a ∈ st.bs, a.id ≠ l.id → a.fork = false →
        ∃ y ∈ (merge P st l e).bs, y.id = a.id ∧ y.fork = false := fun a ha h hf => by
      by_cases h2 : a.id = e.id
      · exact ⟨_, hM, h2.symm, hef⟩
      · exact ⟨_, hR a ha h h2, rfl, hf⟩
    replace hx := mm.1 hx
    rcases hx with rfl | ⟨x, hx, hx1, hx2, rfl⟩
    · simp only [merged, List.mem_filter, List.mem_append, bne_iff_ne] at hi
      obtain ⟨hi, hne⟩ := hi
      have : i < e.id ∧ ∃ a ∈ st.bs, a.id = i ∧ a.fork = false := by
        rcases hi with hi | hi
        · exact ⟨Nat.lt_of_le_of_ne (hmax i hi) hne, (g.mrgOk l hl i hi).2.2⟩
        · exact ⟨(g.mrgOk e he i hi).2.1, (g.mrgOk e he i hi).2.2⟩
      obtain ⟨h1, a, ha, rfl, hf⟩ := this
      exact ⟨hef, h1, ex a ha (Nat.ne_of_lt (Nat.lt_trans h1 hle)) hf⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
      obtain ⟨h1, h2, a, ha, h3, h4⟩ := g.mrgOk x hx k hk
      by_cases hkl : k = l.id
      · simp only [hkl, ite_true]
        exact ⟨h1, Nat.lt_trans hle (hkl ▸ h2), _, hM, rfl, hef⟩
      · simp only [hkl, ite_false]
        obtain ⟨y, hy, h5, h6⟩ := ex a ha (h3 ▸ hkl) h4
        exact ⟨h1, h2, y, hy, h5.trans h3, h6⟩
  · -- comab
    intro j z hz hi
    rcases hab _ hi with ⟨k, w, hw, _, hid⟩ | hi
    · obtain ⟨rfl, rfl⟩ := Has.uniq g (g.blog e he k w hw) (g.comlog j z hz) hid
      exact absurd hz (g.disj1 e he _ _ hw)
    · obtain ⟨h1, c, hc, h2, h3⟩ := g.comab j z hz hi
      refine ⟨h1, ?_⟩
      by_cases h4 : c.id = l.id
      · rw [g.eq hc hl h4] at h3; exact ⟨_, hM, hef, merged_some (.inl h3)⟩
      · by_cases h5 : c.id = e.id
        · rw [g.eq hc he h5] at h3; exact ⟨_, hM, hef, merged_some (.inr h3)⟩
        · exact ⟨_, hR c hc h4 h5, h2, h3⟩
  · intro s hs h1 z h2 h3; exact List.mem_append_right _ (g.repl s hs h1 z h2 h3)
  · -- lost
    intro s hs h1 h2
    rcases g.lost s hs h1 (fun h => h2 (List.mem_append_right _ h)) with h | ⟨x, hx, h⟩
    · exact .inl h
    · refine .inr ?_
      by_cases h4 : x.id = l.id
      · rw [g.eq hx hl h4] at h; exact ⟨_, hM, by simp [merged, World.over, h]⟩
      · by_cases h5 : x.id = e.id
        · rw [g.eq hx he h5] at h
          cases h6 : l.w.ev s.node with
          | none => exact ⟨_, hM, by simp [merged, World.over, h, h6]⟩
          | some y =>
            exact absurd (List.mem_append_left _ (mem_sigsOf.2 ⟨s.node, g.range s hs, s.ev, by simp [h6, h], h1, rfl⟩)) h2
        · exact ⟨_, hR x hx h4 h5, h⟩
  · exact g.logold
  · exact g.logrun

/-! ## Commit -/

theorem over_ev {a b : World V} {j : Nat} {x : Eval V} (h : (a.over b).ev j = some x) :
    a.ev j = some x ∨ (a.ev j = none ∧ b.ev j = some x) := by
  simp only [World.over] at h
  cases hl : a.ev j with
  | some y => rw [hl] at h; exact .inl (by simpa using h)
  | none => rw [hl] at h; exact .inr ⟨rfl, by simpa using h⟩

theorem g_commitW {P : Prog V} {st : St V} (g : G P st) {b : Batch V} (hb : b ∈ st.bs) (hm : ∀ c ∈ st.bs, c.mrg = []) :
    G P (commitW P st b) := by
  have hs : ∀ x ∈ st.bs.filter (·.id != b.id), x ∈ st.bs := fun x hx => (mem_ne.1 hx).1
  have hnh : ∀ x ∈ st.bs, ∀ j e, x.w.ev j = some e → e.id ∉ st.ab := fun x hx j e h hi => by
    obtain ⟨c, hc, h1, _⟩ := g.held x hx j e h hi; rw [hm c hc] at h1; cases h1
  let w := b.w.over st.com
  have hw : ∀ j e, w.ev j = some e → Has st j e := fun j e h => by
    rcases over_ev h with h | ⟨_, h⟩
    · exact g.blog b hb j e h
    · exact g.comlog j e h
  have hcom : ∀ j e, (commitW P st b).com.ev j = some e → alive P (w.view P) j = true ∧ w.ev j = some e := by
    intro j e h
    simp only [commitW] at h
    split at h
    · next h' => exact ⟨h', h⟩
    · cases h
  have hab : ∀ i ∈ (commitW P st b).ab,
      (∃ j e, st.com.ev j = some e ∧ (b.w.ev j).isSome = true ∧ e.id = i) ∨
      (∃ j e, w.ev j = some e ∧ alive P (w.view P) j = false ∧ e.id = i) ∨ i ∈ st.ab := by
    intro i hi
    simp only [commitW, List.mem_append, or_assoc] at hi
    rcases hi with hi | hi | hi
    · obtain ⟨j, _, e, he, _, rfl⟩ := mem_sigsOf.1 hi
      split at he
      · next h => exact .inl ⟨j, e, he, h, rfl⟩
      · cases he
    · obtain ⟨j, _, e, he, _, rfl⟩ := mem_sigsOf.1 hi
      split at he
      · cases he
      · next h => exact .inr (.inl ⟨j, e, he, by simpa using h, rfl⟩)
    · exact .inr (.inr hi)
  have hab' : ∀ i ∈ st.ab, i ∈ (commitW P st b).ab := fun i hi => List.mem_append_right _ hi
  constructor
  · exact g.ids.sublist List.filter_sublist
  · intro x hx; exact g.idlt x (hs x hx)
  · intro j e h; exact hw j e (hcom j e h).2
  · intro x hx; exact g.blog x (hs x hx)
  · exact g.range
  · exact g.loglt
  · exact g.loguniq
  · intro i hi
    rcases hab i hi with ⟨j, e, h, _, rfl⟩ | ⟨j, e, h, _, rfl⟩ | hi
    · exact g.lt (g.comlog j e h)
    · exact g.lt (hw j e h)
    · exact g.ablt i hi
  · intro x hx j e h h'
    rcases over_ev (hcom j e h').2 with h' | ⟨_, h'⟩
    · exact absurd (g.disj2 x (hs x hx) b hb j e h h') (mem_ne.1 hx).2
    · exact g.disj1 x (hs x hx) j e h h'
  · intro x hx y hy; exact g.disj2 x (hs x hx) y (hs y hy)
  · -- held: nothing that an open batch holds is aborted
    intro x hx j e h hi
    exfalso
    rcases hab _ hi with ⟨k, z, hz, _, h'⟩ | ⟨k, z, hz, _, h'⟩ | hi
    · obtain ⟨rfl, rfl⟩ := Has.uniq g (g.comlog k z hz) (g.blog x (hs x hx) j e h) h'
      exact g.disj1 x (hs x hx) _ _ h hz
    · obtain ⟨rfl, rfl⟩ := Has.uniq g (hw k z hz) (g.blog x (hs x hx) j e h) h'
      rcases over_ev hz with h' | ⟨_, h'⟩
      · exact (mem_ne.1 hx).2 (g.disj2 x (hs x hx) b hb _ _ h h')
      · exact g.disj1 x (hs x hx) _ _ h h'
    · exact hnh x (hs x hx) j e h hi
  · intro x hx i hi; rw [hm x (hs x hx)] at hi; cases hi
  · -- comab
    intro j e h hi
    obtain ⟨hal, h⟩ := hcom j e h
    rcases hab _ hi with ⟨k, z, hz, hsome, h'⟩ | ⟨k, z, hz, hal', h'⟩ | hi
    · obtain ⟨rfl, rfl⟩ := Has.uniq g (g.comlog k z hz) (hw j e h) h'
      rcases over_ev h with h | ⟨h, _⟩
      · exact absurd hz (g.disj1 b hb _ _ h)
      · rw [h] at hsome; cases hsome
    · obtain ⟨rfl, rfl⟩ := Has.uniq g (hw k z hz) (hw j e h) h'
      rw [hal] at hal'; cases hal'
    · rcases over_ev h with h | ⟨hn, h⟩
      · exact absurd hi (hnh b hb j e h)
      · obtain ⟨h1, c, hc, h2, h3⟩ := g.comab j e h hi
        refine ⟨h1, c, mem_ne.2 ⟨hc, fun h4 => ?_⟩, h2, h3⟩
        rw [g.eq hc hb h4, hn] at h3; cases h3
  · intro s hs h1 e h2 h3; exact hab' _ (g.repl s hs h1 e h2 h3)
  · -- lost
    intro s hs h1 h2
    have hin1 : ∀ h : st.com.ev s.node = some s.ev, (b.w.ev s.node).isSome = false := fun h => by
      cases h3 : (b.w.ev s.node).isSome with
      | false => rfl
      | true =>
        refine absurd ?_ h2
        simp only [commitW, List.mem_append]
        exact .inl (.inl (mem_sigsOf.2 ⟨s.node, g.range s hs, s.ev, by simp [h3, h], h1, rfl⟩))
    have hin2 : ∀ h : w.ev s.node = some s.ev, (commitW P st b).com.ev s.node = some s.ev := fun h => by
      cases h3 : alive P (w.view P) s.node with
      | true => simp only [commitW]; rw [ite_eq_left h3]; exact h
      | false =>
        refine absurd ?_ h2
        simp only [commitW, List.mem_append]
        exact .inl (.inr (mem_sigsOf.2 ⟨s.node, g.range s hs, s.ev, by simp only [w] at h3 h; simp [h3, h], h1, rfl⟩))
    rcases g.lost s hs h1 (fun h => h2 (hab' _ h)) with h | ⟨x, hx, h⟩
    · refine .inl (hin2 ?_)
      have := hin1 h
      simp only [w, World.over]
      cases h3 : b.w.ev s.node with
      | none => simpa using h
      | some y => rw [h3] at this; cases this
    · by_cases h4 : x.id = b.id
      · rw [g.eq hx hb h4] at h
        exact .inl (hin2 (by simp [w, World.over, h]))
      · exact .inr ⟨x, mem_ne.2 ⟨hx, h4⟩, h⟩
  · exact g.logold
  · exact g.logrun

/-! ## Effects of the real world -/

theorem g_startCom {P : Prog V} {st : St V} {a : Acc V} {j : Nat} {r : Res V} (g : G P (putCom st a)) (hj : j < P.n)
    (hd : due P (comCtx P st) a j = true) (hr : nodeRun P (comCtx P st).view j = some r) :
    G P (putCom st (start P (comCtx P st) a j r)) := by
  let c := comCtx P st
  let e : Eval V := ⟨a.next, r.deps, r.sig, r.val⟩
  have sab : ∀ i, i ∈ (start P c a j r).ab ↔ (∃ x, a.ev j = some x ∧ x.sig = true ∧ x.id = i) ∨ i ∈ a.ab := fun i => by
    rw [mem_start_ab]; simp [c, comCtx]
  have hlog : (putCom st (start P c a j r)).log = ⟨j, e, false, none, c.view, cur c a j⟩ :: a.log := rfl
  have hsub : ∀ k x, Has (putCom st a) k x → Has (putCom st (start P c a j r)) k x := by
    rintro k x ⟨s, hs, h⟩; exact ⟨s, .tail _ hs, h⟩
  have hcl : ∀ k x, a.ev k = some x → Has (putCom st a) k x := g.comlog
  have hne : ∀ k x, Has (putCom st a) k x → x.id ≠ a.next := fun k x h => Nat.ne_of_lt (g.lt h)
  have hev : ∀ k x, upd a.ev j (some e) k = some x → (k = j ∧ x = e) ∨ (k ≠ j ∧ a.ev k = some x) := by
    intro k x h
    by_cases hk : k = j
    · subst hk; exact .inl ⟨rfl, by simpa [upd] using h.symm⟩
    · exact .inr ⟨hk, by simpa [upd, hk] using h⟩
  constructor
  · exact g.ids
  · intro x hx; exact Nat.lt_succ_of_lt (g.idlt x hx)
  · intro k x h
    rcases hev k x h with ⟨rfl, rfl⟩ | ⟨_, h⟩
    · exact ⟨_, .head _, rfl, rfl⟩
    · exact hsub k x (hcl k x h)
  · intro x hx k z h; exact hsub k z (g.blog x hx k z h)
  · intro s hs
    rw [hlog] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hj
    · exact g.range s hs
  · intro s hs
    rw [hlog] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (g.loglt s hs)
  · intro s hs s' hs' h
    rw [hlog] at hs hs'
    rcases List.mem_cons.1 hs with rfl | hs <;> rcases List.mem_cons.1 hs' with rfl | hs'
    · rfl
    · exact absurd h.symm (Nat.ne_of_lt (g.loglt s' hs'))
    · exact absurd h (Nat.ne_of_lt (g.loglt s hs))
    · exact g.loguniq s hs s' hs' h
  · intro i hi
    refine Nat.lt_succ_of_lt ?_
    rcases (sab i).1 hi with ⟨x, hx, _, rfl⟩ | hi
    · exact g.lt (hcl j x hx)
    · exact g.ablt i hi
  · intro x hx k z h h'
    rcases hev k z h' with ⟨rfl, rfl⟩ | ⟨_, h'⟩
    · exact hne _ _ (g.blog x hx _ _ h) rfl
    · exact g.disj1 x hx k z h h'
  · exact g.disj2
  · intro x hx k z h hi
    rcases (sab _).1 hi with ⟨y, hy, _, h'⟩ | hi
    · obtain ⟨rfl, rfl⟩ := (hcl _ _ hy).uniq g (g.blog x hx k z h) h'
      exact absurd hy (g.disj1 x hx _ _ h)
    · exact g.held x hx k z h hi
  · exact g.mrgOk
  · intro k z h hi
    rcases hev k z h with ⟨rfl, rfl⟩ | ⟨hk, h⟩
    · exfalso
      rcases (sab _).1 hi with ⟨y, hy, _, h'⟩ | hi
      · exact hne _ _ (hcl _ _ hy) h'
      · exact Nat.lt_irrefl _ (g.ablt _ hi)
    · rcases (sab _).1 hi with ⟨y, hy, _, h'⟩ | hi
      · exact absurd ((hcl _ _ hy).uniq g (hcl k z h) h').1.symm hk
      · obtain ⟨⟨s, hs, h1⟩, h2⟩ := g.comab k z h hi
        exact ⟨⟨s, .tail _ hs, h1⟩, h2⟩
  · intro s hs h1 z h2 h3
    rw [hlog] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · cases h2
    · exact (sab _).2 (.inr (g.repl s hs h1 z h2 h3))
  · intro s hs h1 h2
    rw [hlog] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact .inl (upd_same _ _ _)
    · rcases g.lost s hs h1 (fun h => h2 ((sab _).2 (.inr h))) with h | h
      · by_cases hk : s.node = j
        · rw [hk] at h; exact absurd ((sab _).2 (.inl ⟨s.ev, h, h1, rfl⟩)) h2
        · exact .inl ((upd_ne _ _ hk).trans h)
      · exact .inr h
  · intro s hs z hz
    rw [hlog] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · refine ⟨due_old hd hz, hsub _ _ ?_⟩
      rcases cur_some hz with h | ⟨y, hy, _⟩ | h
      · exact hcl _ _ h
      · cases hy
      · cases h
    · exact ⟨(g.logold s hs z hz).1, hsub _ _ (g.logold s hs z hz).2⟩
  · intro s hs
    rw [hlog] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hr
    · exact g.logrun s hs

theorem g_effects {P : Prog V} {st : St V} (g : G P st) : G P (effects P st) := by
  have h : Steps P (comCtx P st) (comAcc st) (visitAll P (comCtx P st) (nodes P [.eff] (st.com.view P)) (comAcc st)) :=
    visitAll_steps _ _ nodes_lt
  unfold effects
  generalize visitAll P (comCtx P st) (nodes P [.eff] (st.com.view P)) (comAcc st) = a at h
  generalize ha : comAcc st = a0 at h
  induction h with
  | refl => rw [← ha]; exact g
  | start _ hj hd hr ih => exact g_startCom ih hj hd hr

/-! ## The loop -/

theorem foldl_inv {α β : Type} {p : β → Prop} {f : β → α → β} (h : ∀ b a, p b → p (f b a)) :
    ∀ (l : List α) (b : β), p b → p (l.foldl f b)
  | [], _, hb => hb
  | a :: l, b, hb => foldl_inv h l (f b a) (h b a hb)

theorem g_commit {P : Prog V} {st : St V} (g : G P st) {b : Batch V} (hb : b ∈ st.bs) (hm : ∀ c ∈ st.bs, c.mrg = []) :
    G P (commit P st b) :=
  g_effects (foldl_inv (p := G P) (fun _ i h => g_discard h i) _ _ (g_commitW g hb hm))

theorem g_validateAll {P : Prog V} {st : St V} (g : G P st) (l : List Nat) : G P (validateAll P l st) :=
  foldl_inv (p := G P) (fun _ i h => g_validate h i) _ _ g

theorem le_foldl_max : ∀ (l : List Nat) (n : Nat), n ≤ l.foldl max n ∧ ∀ i ∈ l, i ≤ l.foldl max n
  | [], n => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | a :: l, n => by
    have := le_foldl_max l (max n a)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) this.1, fun i hi => ?_⟩
    cases hi with
    | head => exact Nat.le_trans (Nat.le_max_right _ _) this.1
    | tail _ hi => exact this.2 i hi

theorem foldl_max_mem : ∀ (l : List Nat) (n : Nat), l.foldl max n = n ∨ l.foldl max n ∈ l
  | [], _ => .inl rfl
  | a :: l, n => by
    simp only [List.foldl_cons, List.mem_cons]
    rcases foldl_max_mem l (max n a) with h | h
    · rw [h]; rcases Nat.le_total n a with h' | h'
      · exact .inr (.inl (Nat.max_eq_right h'))
      · exact .inl (Nat.max_eq_left h')
    · exact .inr (.inr h)

/-- What the next operation is: a merge into an earlier batch, or a commit while no batch waits for a merge. -/
theorem act_cases {P : Prog V} {st : St V} (g : G P st) {l : List Nat} {st' : St V} (h : act P st = some (l, st')) :
    (∃ x ∈ st.bs, ∃ e ∈ st.bs, e.id < x.id ∧ x.fork = false ∧ e.fork = false ∧ (∀ i ∈ x.mrg, i ≤ e.id) ∧
      st' = merge P st x e) ∨
    (∃ b ∈ st.bs, (∀ c ∈ st.bs, c.mrg = []) ∧ ready P st b = true ∧ incl P st b = [] ∧ st' = commit P st b) := by
  unfold act at h
  split at h
  · next x hx =>
    have hxm := List.mem_of_find?_eq_some hx
    have hne : x.mrg ≠ [] := by simpa using List.find?_some hx
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e, he, h⟩ := h
    have hem := List.mem_of_find?_eq_some he
    have hid : e.id = x.mrg.foldl max 0 := by simpa using List.find?_some he
    have hin : x.mrg.foldl max 0 ∈ x.mrg := by
      rcases foldl_max_mem x.mrg 0 with h' | h'
      · cases hm : x.mrg with
        | nil => exact absurd hm hne
        | cons a l =>
          have := (le_foldl_max x.mrg 0).2 a (hm ▸ .head _)
          rw [h', Nat.le_zero] at this
          rw [← hm, h', ← this]; exact hm ▸ .head _
      · exact h'
    obtain ⟨h1, h2, a, ha, h3, h4⟩ := g.mrgOk x hxm _ hin
    refine .inl ⟨x, hxm, e, hem, hid ▸ h2, h1, ?_, fun i hi => hid ▸ (le_foldl_max _ _).2 i hi, (Prod.ext_iff.1 h).2.symm⟩
    rw [g.eq hem ha (hid.trans h3.symm)]; exact h4
  · next hno =>
    have hm : ∀ c ∈ st.bs, c.mrg = [] := by simpa using hno
    split at h
    · cases h
    · next b hb =>
      have hbm := List.mem_of_find?_eq_some hb
      have hr := List.find?_some hb
      have hf : b.fork = false := by
        unfold ready at hr; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr; exact hr.1
      split at h
      · next a l' ha =>
        obtain ⟨h1, h2, h3, _⟩ := mem_incl.1 (ha ▸ List.mem_cons_self : a ∈ incl P st b)
        have : merge P st b a = st' := by simpa using (Prod.ext_iff.1 (Option.some.inj h)).2
        exact .inl ⟨b, hbm, a, h1, h2, hf, h3, by rw [hm b hbm]; simp, this.symm⟩
      · next ha =>
        have : commit P st b = st' := by simpa using (Prod.ext_iff.1 (Option.some.inj h)).2
        exact .inr ⟨b, hbm, hm, hr, ha, this.symm⟩

theorem g_act {P : Prog V} {st : St V} (g : G P st) {l : List Nat} {st' : St V} (h : act P st = some (l, st')) :
    G P st' := by
  rcases act_cases g h with ⟨x, hx, e, he, h1, h2, h3, h4, rfl⟩ | ⟨b, hb, hm, _, _, rfl⟩
  · exact g_merge g hx he h1 h3 h4
  · exact g_commit g hb hm

theorem g_loop {P : Prog V} : ∀ (f : Nat) (l : List Nat) {st : St V}, G P st → G P (loop P f l st)
  | 0, _, _, g => g
  | f + 1, l, st, g => by
    simp only [loop]
    split
    · exact g_validateAll g l
    · next l' st'' h => exact g_loop f l' (g_act (g_validateAll g l) h)

theorem g_prune {P : Prog V} {st : St V} (g : G P st) : G P (prune P st) :=
  foldl_inv (p := G P) (fun st j h => by split; exact g_drop h j; exact h) _ _ g

theorem g_run {P : Prog V} {st : St V} (l : List Nat) (g : G P st) : G P (run P l st) := g_prune (g_loop _ _ g)

theorem g_begin {P : Prog V} {st : St V} (x : Input V) (g : G P st) : G P (begin P st x) := by
  cases x with
  | update ws => simp only [begin]; split; exact g_addBatch g _ _; exact g
  | fork ws => exact g_addBatch g _ _
  | commit i => exact g_unfork g i
  | discard i => exact g_discard g i
  | settle id v => simp only [begin]; split; exact g; exact g_record g _ _ _ _

theorem reach_g {P : Prog V} {st : St V} (h : Reach P st) : G P st := by
  induction h with
  | mount => exact g_run _ (g_start0 P)
  | step x _ ih => exact g_run _ (g_begin x ih)

/-! ## The states after an input -/

theorem put_length {st : St V} {i : Nat} {a : Acc V} : (put st i a).bs.length = st.bs.length := by simp [put]

theorem validateAll_length {P : Prog V} {st : St V} (l : List Nat) : (validateAll P l st).bs.length = st.bs.length :=
  foldl_inv (p := fun s : St V => s.bs.length = st.bs.length) (fun s i (h : s.bs.length = st.bs.length) => by
    unfold validate; split
    · exact h
    · exact put_length.trans h) _ _ rfl

theorem filter_length {l : List (Batch V)} {b : Batch V} (hb : b ∈ l) : (l.filter (·.id != b.id)).length < l.length :=
  List.length_filter_lt_length_iff_exists.2 ⟨b, hb, by simp⟩

theorem act_length {P : Prog V} {st : St V} (g : G P st) {l : List Nat} {st' : St V} (h : act P st = some (l, st')) :
    st'.bs.length < st.bs.length := by
  rcases act_cases g h with ⟨x, hx, e, he, _, _, _, _, rfl⟩ | ⟨b, hb, _, _, _, rfl⟩
  · simp only [merge, List.length_map]; exact filter_length hx
  · have : ∀ (l : List Nat) (s : St V), s.bs.length < st.bs.length →
        (l.foldl (discard P) s).bs.length < st.bs.length := fun l s hs =>
      foldl_inv (p := fun s : St V => s.bs.length < st.bs.length) (fun s i hs => by
        unfold discard; split
        · exact hs
        · exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hs) _ _ hs
    exact this _ _ (filter_length hb)

theorem act_none {P : Prog V} {st : St V} (g : G P st) (h : act P st = none) : ∀ c ∈ st.bs, c.mrg = [] := by
  unfold act at h
  split at h
  · next x hx =>
    exfalso
    have hxm := List.mem_of_find?_eq_some hx
    have hne : x.mrg ≠ [] := by simpa using List.find?_some hx
    simp only [Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq] at h
    have hin : x.mrg.foldl max 0 ∈ x.mrg := by
      rcases foldl_max_mem x.mrg 0 with h' | h'
      · cases hm : x.mrg with
        | nil => exact absurd hm hne
        | cons a l =>
          have := (le_foldl_max x.mrg 0).2 a (hm ▸ .head _)
          rw [h', Nat.le_zero] at this
          rw [← hm, h', ← this]; exact hm ▸ .head _
      · exact h'
    obtain ⟨_, _, a, ha, h3, _⟩ := g.mrgOk x hxm _ hin
    exact h a ha h3
  · next hno => simpa using hno

/-- With enough fuel, the loop ends in a state in which nothing is left to do. -/
theorem loop_done {P : Prog V} : ∀ (f : Nat) (l : List Nat) {st : St V}, G P st → st.bs.length < f →
    act P (loop P f l st) = none
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, l, st, g, h => by
    simp only [loop]
    split
    · next h' => exact h'
    · next l' st'' h' =>
      have g' := g_validateAll g l
      refine loop_done f l' (g_act g' h') ?_
      have := act_length g' h'
      rw [validateAll_length] at this
      exact Nat.lt_of_lt_of_le this (Nat.le_of_lt_succ h)

/-- After an input no batch waits for a merge. -/
theorem run_mrg {P : Prog V} {st : St V} (l : List Nat) (g : G P st) : ∀ c ∈ (run P l st).bs, c.mrg = [] := by
  have h := act_none (g_loop _ l g) (loop_done (st.bs.length + 1) l g (Nat.lt_succ_self _))
  unfold run prune
  refine foldl_inv (p := fun s : St V => ∀ c ∈ s.bs, c.mrg = []) (fun s j hs => ?_) _ _ h
  split
  · intro c hc
    simp only [drop, List.mem_map] at hc
    obtain ⟨b, hb, rfl⟩ := hc; exact hs b hb
  · exact hs

theorem reach_mrg {P : Prog V} {st : St V} (h : Reach P st) : ∀ c ∈ st.bs, c.mrg = [] := by
  cases h with
  | mount => exact run_mrg _ (g_start0 P)
  | step x h => exact run_mrg _ (g_begin x (reach_g h))

end SvelteAsync.Pkg08Async11
