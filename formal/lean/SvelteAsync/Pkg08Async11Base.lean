/-
  Annex D.9 (SvelteAsync), work package 08-async-11: what holds in every state between two operations of the machine
  of `Pkg08Async11.lean`.

  `Steps`: evaluating reactions in a view is a sequence of starts, each of a reaction that has no evaluation or one
  that read a value that has changed. `G`: the invariant of all states, on the evaluations that the real world and
  the batches hold and on the aborted signals.
-/
import SvelteAsync.Pkg08Async11

namespace SvelteAsync.Pkg08Async11

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

/-! ## Evaluations are sequences of starts -/

/-- `b` comes from `a` by starting evaluations of reactions that are due. -/
inductive Steps (P : Prog V) (c : Ctx V) : Acc V → Acc V → Prop
  | refl (a : Acc V) : Steps P c a a
  | start {a b : Acc V} {j : Nat} {r : Res V} : Steps P c a b → j < P.n → due P c b j = true →
      nodeRun P c.view j = some r → Steps P c a (start P c b j r)

theorem Steps.trans {P : Prog V} {c : Ctx V} {a b d : Acc V} (h : Steps P c a b) (h' : Steps P c b d) :
    Steps P c a d := by
  induction h' with
  | refl => exact h
  | start _ hj hd hr ih => exact .start ih hj hd hr

theorem steps_foldl {P : Prog V} {c : Ctx V} {α : Type} (f : Acc V → α → Acc V) :
    ∀ (l : List α) (a : Acc V), (∀ x ∈ l, ∀ a, Steps P c a (f a x)) → Steps P c a (l.foldl f a)
  | [], a, _ => .refl a
  | x :: l, a, h => (h x (.head _) a).trans (steps_foldl f l (f a x) fun y hy => h y (.tail _ hy))

theorem visit_steps {P : Prog V} {c : Ctx V} : ∀ (f j : Nat) (a : Acc V), j < P.n → Steps P c a (visit P c f j a)
  | 0, _, a, _ => .refl a
  | f + 1, j, a, hj => by
    have hs : ∀ (l : List Nat) (a : Acc V), Steps P c a (l.foldl (visitSync P (visit P c f)) a) := fun l a =>
      steps_foldl _ l a fun k _ a => by
        unfold visitSync; split
        · next h => exact visit_steps f k a h.2
        · exact .refl a
    simp only [visit]
    have h1 : Steps P c a (checkDeps P c (visit P c f) j a) := by
      unfold checkDeps
      split
      · exact hs _ _
      · exact .refl a
    generalize checkDeps P c (visit P c f) j a = a1 at h1 ⊢
    split
    · cases hr : nodeRun P c.view j with
      | none => exact h1
      | some r =>
        have h2 := h1.trans (hs (nodeReads P c.view j) a1)
        dsimp only
        split
        · next hd => exact .start h2 hj hd hr
        · exact h2
    · exact h1

theorem visitAll_steps {P : Prog V} {c : Ctx V} (l : List Nat) (a : Acc V) (hl : ∀ j ∈ l, j < P.n) :
    Steps P c a (visitAll P c l a) :=
  steps_foldl _ l a fun j hj a => visit_steps (j + 1) j a (hl j hj)

theorem nodes_lt {P : Prog V} {ks : List Kind} {v : View V} : ∀ j ∈ nodes P ks v, j < P.n := by
  intro j h
  simp only [nodes, List.mem_filter, List.mem_range] at h
  exact h.1

/-! ## Lists of signals -/

theorem mem_sigs {l : List (Eval V)} {i : Nat} : i ∈ sigs l ↔ ∃ e ∈ l, e.sig = true ∧ e.id = i := by
  simp only [sigs, List.mem_map, List.mem_filter, and_assoc]

theorem mem_sigsOf {P : Prog V} {t : Nat → Option (Eval V)} {i : Nat} :
    i ∈ sigsOf P t ↔ ∃ j < P.n, ∃ e, t j = some e ∧ e.sig = true ∧ e.id = i := by
  simp only [sigsOf, mem_sigs, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨e, ⟨j, hj, he⟩, h⟩; exact ⟨j, hj, e, he, h⟩
  · rintro ⟨j, hj, e, he, h⟩; exact ⟨e, ⟨j, hj, he⟩, h⟩

/-! ## The invariant -/

/-- Evaluation `e` of reaction `j` has started. -/
def Has (st : St V) (j : Nat) (e : Eval V) : Prop := ∃ s ∈ st.log, s.node = j ∧ s.ev = e

/-- What holds in every state between two operations:
    * numbers are new, and evaluations are of reactions of the component (`ids` ... `ablt`);
    * no evaluation is held twice (`disj1`, `disj2`);
    * the signal of an evaluation that a batch holds is aborted only while another batch, whose evaluation has replaced
      it, is about to be merged into this batch (`held`, `mrgOk`);
    * the signal of a committed evaluation is aborted only if a batch that is not a fork has evaluated the reaction
      again (`comab`), and then it is (`repl`);
    * the signal of an evaluation that nothing holds any more is aborted (`lost`);
    * an evaluation that replaces another one in a view starts only if a value that the other one read has changed in
      this view (`logold`), and is that of the body in the view (`logrun`). -/
structure G (P : Prog V) (st : St V) : Prop where
  ids : st.bs.Pairwise fun a b => a.id < b.id
  idlt : ∀ b ∈ st.bs, b.id < st.next
  comlog : ∀ j e, st.com.ev j = some e → Has st j e
  blog : ∀ b ∈ st.bs, ∀ j e, b.w.ev j = some e → Has st j e
  range : ∀ s ∈ st.log, s.node < P.n
  loglt : ∀ s ∈ st.log, s.ev.id < st.next
  loguniq : ∀ s ∈ st.log, ∀ s' ∈ st.log, s.ev.id = s'.ev.id → s = s'
  ablt : ∀ i ∈ st.ab, i < st.next
  disj1 : ∀ b ∈ st.bs, ∀ j e, b.w.ev j = some e → st.com.ev j ≠ some e
  disj2 : ∀ a ∈ st.bs, ∀ b ∈ st.bs, ∀ j e, a.w.ev j = some e → b.w.ev j = some e → a.id = b.id
  held : ∀ b ∈ st.bs, ∀ j e, b.w.ev j = some e → e.id ∈ st.ab → ∃ c ∈ st.bs, b.id ∈ c.mrg ∧ (c.w.ev j).isSome = true
  mrgOk : ∀ c ∈ st.bs, ∀ i ∈ c.mrg, c.fork = false ∧ i < c.id ∧ ∃ a ∈ st.bs, a.id = i ∧ a.fork = false
  comab : ∀ j e, st.com.ev j = some e → e.id ∈ st.ab →
    (∃ s ∈ st.log, s.node = j ∧ s.spec = false ∧ s.com = some e) ∧
      ∃ c ∈ st.bs, c.fork = false ∧ (c.w.ev j).isSome = true
  repl : ∀ s ∈ st.log, s.spec = false → ∀ e, s.com = some e → e.sig = true → e.id ∈ st.ab
  lost : ∀ s ∈ st.log, s.ev.sig = true → s.ev.id ∉ st.ab →
    st.com.ev s.node = some s.ev ∨ ∃ b ∈ st.bs, b.w.ev s.node = some s.ev
  logold : ∀ s ∈ st.log, ∀ e, s.old = some e → fresh P s.view e = false ∧ Has st s.node e
  logrun : ∀ s ∈ st.log, nodeRun P s.view s.node = some ⟨s.ev.deps, s.ev.sig, s.ev.val⟩

theorem Has.uniq {P : Prog V} {st : St V} (g : G P st) {j j' : Nat} {e e' : Eval V} (h : Has st j e) (h' : Has st j' e')
    (hi : e.id = e'.id) : j = j' ∧ e = e' := by
  obtain ⟨s, hs, rfl, rfl⟩ := h
  obtain ⟨s', hs', rfl, rfl⟩ := h'
  have := g.loguniq s hs s' hs' hi
  subst this; exact ⟨rfl, rfl⟩

theorem G.lt {P : Prog V} {st : St V} (g : G P st) {j : Nat} {e : Eval V} (h : Has st j e) : e.id < st.next := by
  obtain ⟨s, hs, _, rfl⟩ := h; exact g.loglt s hs

theorem G.rng {P : Prog V} {st : St V} (g : G P st) {j : Nat} {e : Eval V} (h : Has st j e) : j < P.n := by
  obtain ⟨s, hs, rfl, _⟩ := h; exact g.range s hs

/-- A batch is determined by its number. -/
theorem G.eq {P : Prog V} {st : St V} (g : G P st) {a b : Batch V} (ha : a ∈ st.bs) (hb : b ∈ st.bs)
    (h : a.id = b.id) : a = b := by
  have := g.ids
  generalize st.bs = l at *
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.pairwise_cons] at this
    cases ha with
    | head => cases hb with
      | head => rfl
      | tail _ hb => exact absurd h (Nat.ne_of_lt (this.1 b hb))
    | tail _ ha => cases hb with
      | head => exact absurd h.symm (Nat.ne_of_lt (this.1 a ha))
      | tail _ hb => exact ih ha hb this.2

theorem G.disj2' {P : Prog V} {st : St V} (g : G P st) {a b : Batch V} (ha : a ∈ st.bs) (hb : b ∈ st.bs)
    {j : Nat} {e : Eval V} (h : a.w.ev j = some e) (h' : b.w.ev j = some e) : a = b :=
  g.eq ha hb (g.disj2 a ha b hb j e h h')

theorem g_start0 (P : Prog V) : G P (start0 : St V) := by
  constructor <;> simp [start0, World.empty]

/-! ## One start -/

theorem mem_incl {P : Prog V} {st : St V} {b a : Batch V} :
    a ∈ incl P st b ↔ a ∈ st.bs ∧ a.id < b.id ∧ a.fork = false ∧ overlap P a b = true := by
  simp [incl, and_assoc]

theorem cur_some {c : Ctx V} {a : Acc V} {j : Nat} {e : Eval V} (h : cur c a j = some e) :
    a.ev j = some e ∨ (∃ b ∈ c.incl, b.w.ev j = some e) ∨ c.com j = some e := by
  unfold cur at h
  cases ha : a.ev j with
  | some x => rw [ha] at h; exact .inl (by simpa using h)
  | none =>
    rw [ha] at h
    simp only [Option.none_or, Ctx.base] at h
    refine .inr ?_
    generalize c.incl = l at *
    induction l with
    | nil => exact .inr h
    | cons b l ih =>
      simp only [List.foldr_cons] at h
      cases hb : b.w.ev j with
      | some x => rw [hb] at h; exact .inl ⟨b, .head _, by simpa [hb] using h⟩
      | none =>
        rw [hb] at h
        rcases ih (by simpa using h) with ⟨b', hb', h'⟩ | h'
        · exact .inl ⟨b', .tail _ hb', h'⟩
        · exact .inr h'

theorem due_old {P : Prog V} {c : Ctx V} {a : Acc V} {j : Nat} {e : Eval V} (hd : due P c a j = true)
    (h : cur c a j = some e) : fresh P c.view e = false := by
  unfold due at hd; rw [h] at hd; simpa using hd

/-- The aborts of a start in the view of batch `i`. -/
theorem mem_start_ab {P : Prog V} {c : Ctx V} {a : Acc V} {j : Nat} {r : Res V} {i : Nat} :
    i ∈ (start P c a j r).ab ↔
      (∃ e, a.ev j = some e ∧ e.sig = true ∧ e.id = i) ∨
      (c.spec = false ∧ ((∃ e, c.com j = some e ∧ e.sig = true ∧ e.id = i) ∨
        ∃ b ∈ c.incl, ∃ e, b.w.ev j = some e ∧ e.sig = true ∧ e.id = i)) ∨ i ∈ a.ab := by
  simp only [start, List.mem_append, or_assoc]
  refine or_congr ?_ (or_congr ?_ Iff.rfl)
  · simp [mem_sigs]
  · cases c.spec
    · simp only [Bool.false_eq_true, ite_false, List.mem_append, mem_sigs, List.mem_filterMap, Option.mem_toList,
        true_and]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨e, ⟨b, hb, he⟩, h⟩; exact ⟨b, hb, e, he, h⟩
      · rintro ⟨b, hb, e, he, h⟩; exact ⟨e, ⟨b, hb, he⟩, h⟩
    · simp

theorem mem_start_mrg {P : Prog V} {c : Ctx V} {a : Acc V} {j : Nat} {r : Res V} {i : Nat} :
    i ∈ (start P c a j r).mrg ↔
      (c.spec = false ∧ ∃ b ∈ c.incl, (∃ e, b.w.ev j = some e ∧ e.sig = true) ∧ b.id = i) ∨ i ∈ a.mrg := by
  simp only [start, List.mem_append]
  refine or_congr ?_ Iff.rfl
  cases c.spec
  · simp only [Bool.false_eq_true, ite_false, List.mem_map, List.mem_filter, true_and, and_assoc]
    refine exists_congr fun b => and_congr_right fun _ => and_congr_left fun _ => ?_
    cases b.w.ev j <;> simp
  · simp

/-- The batches of `put`. -/
theorem mem_put {st : St V} {i : Nat} {a : Acc V} {x : Batch V} :
    x ∈ (put st i a).bs ↔ (∃ y ∈ st.bs, y.id = i ∧ x = { y with w := { y.w with ev := a.ev }, mrg := a.mrg }) ∨
      (x ∈ st.bs ∧ x.id ≠ i) := by
  simp only [put, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases h : y.id = i
    · exact .inl ⟨y, hy, h, by simp [h]⟩
    · exact .inr ⟨by simpa [h] using hy, by simp [h]⟩
  · rintro (⟨y, hy, h, rfl⟩ | ⟨hx, h⟩)
    · exact ⟨y, hy, by simp [h]⟩
    · exact ⟨x, hx, by simp [h]⟩

theorem upd_same {α : Type} (f : Nat → α) (j : Nat) (x : α) : upd f j x j = x := by simp [upd]
theorem upd_ne {α : Type} (f : Nat → α) {j k : Nat} (x : α) (h : k ≠ j) : upd f j x k = f k := by simp [upd, h]

theorem put_ids {st : St V} {i : Nat} {a : Acc V} : (put st i a).bs.map (·.id) = st.bs.map (·.id) := by
  simp only [put, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp]; split <;> rfl

theorem pairwise_ids {l l' : List (Batch V)} (h : l.map (·.id) = l'.map (·.id))
    (h' : l'.Pairwise fun a b => a.id < b.id) : l.Pairwise fun a b => a.id < b.id := by
  rw [← List.pairwise_map (f := Batch.id) (R := (· < ·))] at *
  rw [h]; exact h'

/-- A start in the view of a batch keeps the invariant. `a` is what the evaluations before it have made. -/
theorem g_start {P : Prog V} {st : St V} {b : Batch V} (hb : b ∈ st.bs) {a : Acc V} {j : Nat} {r : Res V}
    (g0 : ∀ x ∈ st.bs, ∀ y ∈ st.bs, x.id = y.id → x = y)
    (g : G P (put st b.id a)) (hj : j < P.n) (hd : due P (ctxOf P st b) a j = true)
    (hr : nodeRun P (ctxOf P st b).view j = some r) : G P (put st b.id (start P (ctxOf P st b) a j r)) := by
  let c := ctxOf P st b
  let e : Eval V := ⟨a.next, r.deps, r.sig, r.val⟩
  have sab := fun i => mem_start_ab (P := P) (c := c) (a := a) (j := j) (r := r) (i := i)
  have smr := fun i => mem_start_mrg (P := P) (c := c) (a := a) (j := j) (r := r) (i := i)
  let B : Batch V := { b with w := { b.w with ev := a.ev }, mrg := a.mrg }
  let B' : Batch V := { b with w := { b.w with ev := upd a.ev j (some e) }, mrg := (start P c a j r).mrg }
  have hB : B ∈ (put st b.id a).bs := mem_put.2 (.inl ⟨b, hb, rfl, rfl⟩)
  -- the batches before and after
  have ho : ∀ x ∈ st.bs, x.id ≠ b.id → x ∈ (put st b.id a).bs := fun x hx h => mem_put.2 (.inr ⟨hx, h⟩)
  have hc : ∀ x ∈ (put st b.id (start P c a j r)).bs, x = B' ∨ (x ∈ (put st b.id a).bs ∧ x ∈ st.bs ∧ x.id ≠ b.id) := by
    intro x hx
    rcases mem_put.1 hx with ⟨y, hy, hi, rfl⟩ | ⟨hx, h⟩
    · rw [g0 y hy b hb hi]; exact .inl rfl
    · exact .inr ⟨ho x hx h, hx, h⟩
  have hB' : B' ∈ (put st b.id (start P c a j r)).bs := mem_put.2 (.inl ⟨b, hb, rfl, rfl⟩)
  -- an old batch, in the new state
  have hn : ∀ x ∈ (put st b.id a).bs, x = B ∨ (x ∈ (put st b.id (start P c a j r)).bs ∧ x.id ≠ b.id) := by
    intro x hx
    rcases mem_put.1 hx with ⟨y, hy, hi, rfl⟩ | ⟨hx, h⟩
    · rw [g0 y hy b hb hi]; exact .inl rfl
    · exact .inr ⟨mem_put.2 (.inr ⟨hx, h⟩), h⟩
  have hin : ∀ x ∈ c.incl, x ∈ (put st b.id a).bs ∧ x.id < b.id ∧ x.fork = false ∧ x.id ≠ b.id := by
    intro x hx
    obtain ⟨h1, h2, h3, _⟩ := mem_incl.1 hx
    exact ⟨ho x h1 (Nat.ne_of_lt h2), h2, h3, Nat.ne_of_lt h2⟩
  have hlog : (put st b.id (start P c a j r)).log = ⟨j, e, c.spec, c.com j, c.view, cur c a j⟩ :: a.log := rfl
  have hsub : ∀ k x, Has (put st b.id a) k x → Has (put st b.id (start P c a j r)) k x := by
    rintro k x ⟨s, hs, h⟩; exact ⟨s, .tail _ hs, h⟩
  have hnew : Has (put st b.id (start P c a j r)) j e := ⟨_, .head _, rfl, rfl⟩
  have hBlog : ∀ k x, a.ev k = some x → Has (put st b.id a) k x := fun k x h => g.blog B hB k x h
  have hne : ∀ k x, Has (put st b.id a) k x → x.id ≠ a.next := fun k x h => Nat.ne_of_lt (g.lt h)
  -- what the signals aborted by this start belong to
  have hab : ∀ i, i ∈ (put st b.id (start P c a j r)).ab →
      (∃ x, a.ev j = some x ∧ x.sig = true ∧ x.id = i) ∨
      (b.fork = false ∧ ((∃ x, st.com.ev j = some x ∧ x.sig = true ∧ x.id = i) ∨
        ∃ y ∈ c.incl, ∃ x, y.w.ev j = some x ∧ x.sig = true ∧ x.id = i)) ∨ i ∈ (put st b.id a).ab :=
    fun i hi => (sab _).1 hi
  have hab' : ∀ i ∈ (put st b.id a).ab, i ∈ (put st b.id (start P c a j r)).ab :=
    fun i hi => (sab _).2 (.inr (.inr hi))
  have hmrg' : ∀ i ∈ a.mrg, i ∈ B'.mrg := fun i hi => (smr _).2 (.inr hi)
  -- a batch that has an evaluation still has one
  have hsome : ∀ x ∈ (put st b.id a).bs, ∀ k, (x.w.ev k).isSome = true →
      ∃ y ∈ (put st b.id (start P c a j r)).bs, y.id = x.id ∧ y.fork = x.fork ∧ (∀ i ∈ x.mrg, i ∈ y.mrg) ∧
        (y.w.ev k).isSome = true := by
    intro x hx k h
    rcases hn x hx with rfl | ⟨h', _⟩
    · refine ⟨B', hB', rfl, rfl, hmrg', ?_⟩
      by_cases hk : k = j
      · subst hk; simp [B', upd]
      · simpa [B', upd, hk] using h
    · exact ⟨x, h', rfl, rfl, fun _ h => h, h⟩
  constructor
  · exact pairwise_ids (by rw [put_ids, put_ids]) g.ids
  · intro x hx
    refine Nat.lt_succ_of_lt ?_
    rcases hc x hx with rfl | ⟨h, _⟩
    · exact g.idlt B hB
    · exact g.idlt x h
  · intro k x h; exact hsub k x (g.comlog k x h)
  · intro x hx k y h
    rcases hc x hx with rfl | ⟨h', _⟩
    · by_cases hk : k = j
      · subst hk
        have : y = e := by simpa [B', upd] using h.symm
        rw [this]; exact hnew
      · exact hsub k y (hBlog k y (by simpa [B', upd, hk] using h))
    · exact hsub k y (g.blog x h' k y h)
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
    rcases hab i hi with ⟨x, hx, _, rfl⟩ | ⟨_, ⟨x, hx, _, rfl⟩ | ⟨y, hy, x, hx, _, rfl⟩⟩ | hi
    · exact g.lt (hBlog j x hx)
    · exact g.lt (g.comlog j x hx)
    · exact g.lt (g.blog y (hin y hy).1 j x hx)
    · exact g.ablt i hi
  · intro x hx k y h hcom
    rcases hc x hx with rfl | ⟨h', _⟩
    · by_cases hk : k = j
      · subst hk
        have : y = e := by simpa [B', upd] using h.symm
        rw [this] at hcom
        exact hne k e (g.comlog k e hcom) rfl
      · exact g.disj1 B hB k y (by simpa [B', upd, hk] using h) hcom
    · exact g.disj1 x h' k y h hcom
  · intro x hx y hy k z h h'
    rcases hc x hx with rfl | ⟨hx', _, hxi⟩ <;> rcases hc y hy with rfl | ⟨hy', _, hyi⟩
    · rfl
    · by_cases hk : k = j
      · subst hk
        have : z = e := by simpa [B', upd] using h.symm
        rw [this] at h'
        exact absurd rfl (hne k e (g.blog y hy' k e h'))
      · exact g.disj2 B hB y hy' k z (by simpa [B', upd, hk] using h) h'
    · by_cases hk : k = j
      · subst hk
        have : z = e := by simpa [B', upd] using h'.symm
        rw [this] at h
        exact absurd rfl (hne k e (g.blog x hx' k e h))
      · exact g.disj2 x hx' B hB k z h (by simpa [B', upd, hk] using h')
    · exact g.disj2 x hx' y hy' k z h h'
  · -- held
    intro x hx k z hz hi
    -- the case of a signal that was aborted before
    have old : ∀ x' ∈ (put st b.id a).bs, x'.id = x.id → x'.w.ev k = some z → z.id ∈ (put st b.id a).ab →
        ∃ c' ∈ (put st b.id (start P c a j r)).bs, x.id ∈ c'.mrg ∧ (c'.w.ev k).isSome = true := by
      intro x' hx' hid hz' hi'
      obtain ⟨d, hd', h1, h2⟩ := g.held x' hx' k z hz' hi'
      obtain ⟨y, hy, _, _, h3, h4⟩ := hsome d hd' k h2
      exact ⟨y, hy, h3 _ (hid ▸ h1), h4⟩
    rcases hc x hx with rfl | ⟨hx', _, hxi⟩
    · by_cases hk : k = j
      · subst hk
        have hz : z = e := by simpa [B', upd] using hz.symm
        subst hz
        exfalso
        rcases hab _ hi with ⟨y, hy, _, h⟩ | ⟨_, ⟨y, hy, _, h⟩ | ⟨y, hy, w, hw, _, h⟩⟩ | hi
        · exact hne _ _ (hBlog _ _ hy) h
        · exact hne _ _ (g.comlog _ _ hy) h
        · exact hne _ _ (g.blog _ (hin y hy).1 _ _ hw) h
        · exact Nat.lt_irrefl _ (g.ablt _ hi)
      · have hz' : a.ev k = some z := by simpa [B', upd, hk] using hz
        rcases hab _ hi with ⟨y, hy, _, h⟩ | ⟨_, ⟨y, hy, _, h⟩ | ⟨y, hy, w, hw, _, h⟩⟩ | hi
        · exact absurd ((hBlog _ _ hy).uniq g (hBlog _ _ hz') h).1.symm hk
        · exact absurd (Has.uniq g (g.comlog _ _ hy) (hBlog _ _ hz') h).1.symm hk
        · exact absurd (Has.uniq g (g.blog _ (hin y hy).1 _ _ hw) (hBlog _ _ hz') h).1.symm hk
        · exact old B hB rfl hz' hi
    · have hzl := g.blog x hx' k z hz
      rcases hab _ hi with ⟨y, hy, _, h⟩ | ⟨hf, ⟨y, hy, _, h⟩ | ⟨y, hy, w, hw, hsig, h⟩⟩ | hi
      · obtain ⟨rfl, rfl⟩ := (hBlog _ _ hy).uniq g hzl h
        exact absurd (g.disj2 x hx' B hB _ _ hz hy) hxi
      · obtain ⟨rfl, rfl⟩ := Has.uniq g (g.comlog _ _ hy) hzl h
        exact absurd hy (g.disj1 x hx' _ _ hz)
      · obtain ⟨rfl, rfl⟩ := Has.uniq g (g.blog _ (hin y hy).1 _ _ hw) hzl h
        have hid := g.disj2 y (hin y hy).1 x hx' _ _ hw hz
        exact ⟨B', hB', (smr _).2 (.inl ⟨hf, y, hy, ⟨_, hw, hsig⟩, hid⟩), by simp [B', upd]⟩
      · exact old x hx' rfl hz hi
  · -- mrgOk
    intro x hx i hi
    have old : ∀ x' ∈ (put st b.id a).bs, x'.id = x.id → x'.fork = x.fork → i ∈ x'.mrg →
        x.fork = false ∧ i < x.id ∧ ∃ d ∈ (put st b.id (start P c a j r)).bs, d.id = i ∧ d.fork = false := by
      intro x' hx' h1 h2 h3
      obtain ⟨h4, h5, d, hd', h6, h7⟩ := g.mrgOk x' hx' i h3
      refine ⟨h2 ▸ h4, h1 ▸ h5, ?_⟩
      rcases hn d hd' with rfl | ⟨h, _⟩
      · exact ⟨B', hB', h6, h7⟩
      · exact ⟨d, h, h6, h7⟩
    rcases hc x hx with rfl | ⟨hx', _, _⟩
    · rcases (smr _).1 hi with ⟨hf, y, hy, _, rfl⟩ | hi
      · obtain ⟨h1, h2, h3, h4⟩ := hin y hy
        refine ⟨hf, h2, y, ?_, rfl, h3⟩
        rcases hn y h1 with rfl | ⟨h, _⟩
        · exact absurd rfl h4
        · exact h
      · exact old B hB rfl rfl hi
    · exact old x hx' rfl rfl hi
  · -- comab
    intro k z hz hi
    have hzl := g.comlog k z hz
    rcases hab _ hi with ⟨y, hy, _, h⟩ | ⟨hf, ⟨y, hy, _, h⟩ | ⟨y, hy, w, hw, hsig, h⟩⟩ | hi
    · obtain ⟨rfl, rfl⟩ := (hBlog _ _ hy).uniq g hzl h
      exact absurd hz (g.disj1 B hB _ _ hy)
    · obtain ⟨rfl, rfl⟩ := Has.uniq g (g.comlog _ _ hy) hzl h
      exact ⟨⟨_, .head _, rfl, hf, hy⟩, B', hB', hf, by simp [B', upd]⟩
    · obtain ⟨rfl, rfl⟩ := Has.uniq g (g.blog _ (hin y hy).1 _ _ hw) hzl h
      exact absurd hz (g.disj1 y (hin y hy).1 _ _ hw)
    · obtain ⟨⟨s, hs, h1⟩, d, hd', h2, h3⟩ := g.comab k z hz hi
      obtain ⟨y, hy, _, h4, _, h5⟩ := hsome d hd' k h3
      exact ⟨⟨s, .tail _ hs, h1⟩, y, hy, h4 ▸ h2, h5⟩
  · -- repl
    intro s hs h1 z h2 h3
    rw [hlog] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact (sab _).2 (.inr (.inl ⟨h1, .inl ⟨z, h2, h3, rfl⟩⟩))
    · exact hab' _ (g.repl s hs h1 z h2 h3)
  · -- lost
    intro s hs h1 h2
    rw [hlog] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact .inr ⟨B', hB', by simp [B', upd]⟩
    · rcases g.lost s hs h1 (fun h => h2 (hab' _ h)) with h | ⟨x, hx, h⟩
      · exact .inl h
      · rcases hn x hx with rfl | ⟨h', _⟩
        · by_cases hk : s.node = j
          · rw [hk] at h
            exact absurd ((sab _).2 (.inl ⟨s.ev, h, h1, rfl⟩)) h2
          · exact .inr ⟨B', hB', by simpa [B', upd, hk] using h⟩
        · exact .inr ⟨x, h', h⟩
  · -- logold
    intro s hs z hz
    rw [hlog] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · refine ⟨due_old hd hz, hsub _ _ ?_⟩
      rcases cur_some hz with h | ⟨y, hy, h⟩ | h
      · exact hBlog _ _ h
      · exact g.blog y (hin y hy).1 _ _ h
      · exact g.comlog _ _ h
    · exact ⟨(g.logold s hs z hz).1, hsub _ _ (g.logold s hs z hz).2⟩
  · intro s hs
    rw [hlog] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hr
    · exact g.logrun s hs

/-- `put` with the evaluations that the batch has is the same state. -/
theorem put_acc {st : St V} {b : Batch V} (hb : b ∈ st.bs) (g0 : ∀ x ∈ st.bs, ∀ y ∈ st.bs, x.id = y.id → x = y) :
    put st b.id (accOf st b) = st := by
  have : st.bs.map (fun x => if x.id = b.id then { x with w := { x.w with ev := b.w.ev }, mrg := b.mrg } else x) = st.bs := by
    conv => rhs; rw [← List.map_id st.bs]
    refine List.map_congr_left fun x hx => ?_
    split
    · next h => rw [g0 x hx b hb h]; rfl
    · rfl
  simp only [put, accOf, this]

theorem g_steps {P : Prog V} {st : St V} (g : G P st) {b : Batch V} (hb : b ∈ st.bs) {a : Acc V}
    (h : Steps P (ctxOf P st b) (accOf st b) a) : G P (put st b.id a) := by
  have g0 : ∀ x ∈ st.bs, ∀ y ∈ st.bs, x.id = y.id → x = y := fun x hx y hy h => g.eq hx hy h
  generalize ha : accOf st b = a0 at h
  induction h with
  | refl => rw [← ha, put_acc hb g0]; exact g
  | start _ hj hd hr ih => exact g_start hb g0 ih hj hd hr

theorem g_validate {P : Prog V} {st : St V} (g : G P st) (i : Nat) : G P (validate P st i) := by
  unfold validate
  split
  · exact g
  · next b hb =>
    have h1 := List.mem_of_find?_eq_some hb
    have h2 : b.id = i := by simpa using List.find?_some hb
    subst h2
    exact g_steps g h1 (visitAll_steps _ _ nodes_lt)

end SvelteAsync.Pkg08Async11
