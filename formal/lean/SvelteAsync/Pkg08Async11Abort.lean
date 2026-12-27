/-
  Annex D.9 (SvelteAsync), work package 08-async-11: async.abort.effect on the machine of `Pkg08Async11.lean`.

  All theorems are about a reaction of any kind: a synchronous derived, an async expression or async derived, a block,
  or an effect. `getAbortSignal()` can be called in each of them and changes no value (`signal_values`); the signal of
  an evaluation that a batch, a fork or the real world uses is not aborted (`held_live`, `current_live`), and the signal
  of every other one is (`aborted_iff`). `rerun_aborts`, `merge_aborts`, `commit_aborts` and `discard_aborts` say which
  signals each operation on batches and forks aborts, exactly, and `effects_aborts` those that the effects of a commit
  abort, which `effects_fresh` says do run; `dead_aborted` and `unread_aborted` are about destroyed
  reactions and disconnected deriveds.
-/
import SvelteAsync.Pkg08Async11Equal

namespace SvelteAsync.Pkg08Async11

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

/-! ## `getAbortSignal()` in every kind of reaction -/

/-- A body without its calls of `getAbortSignal()`. -/
def Body.erase : Body V → Body V
  | .ret v => .ret v
  | .src i k => .src i fun v => (k v).erase
  | .nod j k => .nod j fun v => (k v).erase
  | .sig k => k.erase

/-- A component without its calls of `getAbortSignal()`. -/
def Prog.erase (P : Prog V) : Prog V := { P with body := fun j => (P.body j).erase }

theorem erase_run (s : Nat → V) (r : Nat → Option V) :
    ∀ b : Body V, b.erase.run s r = (b.run s r).map fun x => { x with sig := false }
  | .ret v => rfl
  | .src i k => by
    simp only [Body.erase, Body.run, erase_run s r (k (s i)), Option.map_map]; rfl
  | .nod j k => by
    simp only [Body.erase, Body.run]
    cases r j with
    | none => rfl
    | some v => simp only [erase_run s r (k v), Option.map_map]; rfl
  | .sig k => by simp only [Body.erase, Body.run, erase_run s r k, Option.map_map]; rfl

theorem erase_den (P : Prog V) (v : View V) (j : Nat) : den P.erase v j = den P v j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [den, den]
    have h1 : (fun k => if _h : k < j then den P.erase v k else none) = fun k => if _h : k < j then den P v k else none := by
      funext k; split
      · exact ih k ‹_›
      · rfl
    simp only [h1]
    show (if P.kind j = .asy then v.asy j else Option.map Res.val ((P.body j).erase.run v.src _)) = _
    rw [erase_run, Option.map_map]; rfl

/-- **async.abort.effect**, "usable": in a reaction of any kind, a call of `getAbortSignal()` changes neither the
    values that an evaluation reads nor its result; what differs is only that the evaluation has a signal. -/
theorem signal_values (P : Prog V) (v : View V) (j : Nat) :
    nodeRun P.erase v j = (nodeRun P v j).map fun r => { r with sig := false } := by
  have : below P.erase v j = below P v j := by funext k; simp only [below, erase_den]
  unfold nodeRun; rw [this]; exact erase_run _ _ _

/-! ## The states between two operations -/

/-- The states between two operations of the machine, also in the middle of an input. -/
inductive Mid (P : Prog V) : St V → Prop
  | start : Mid P start0
  | begin {st : St V} (x : Input V) : Mid P st → Mid P (begin P st x)
  | validate {st : St V} (i : Nat) : Mid P st → Mid P (validate P st i)
  | act {st st' : St V} {l : List Nat} : Mid P st → act P st = some (l, st') → Mid P st'
  | drop {st : St V} (j : Nat) : Mid P st → Mid P (drop st j)

theorem mid_g {P : Prog V} {st : St V} (h : Mid P st) : G P st := by
  induction h with
  | start => exact g_start0 P
  | begin x _ ih => exact g_begin x ih
  | validate i _ ih => exact g_validate ih i
  | act _ ha ih => exact g_act ih ha
  | drop j _ ih => exact g_drop ih j

theorem mid_loop {P : Prog V} : ∀ (f : Nat) (l : List Nat) {st : St V}, Mid P st → Mid P (loop P f l st)
  | 0, _, _, h => h
  | f + 1, l, st, h => by
    have hv : Mid P (validateAll P l st) := foldl_inv (p := Mid P) (fun _ i h => .validate i h) _ _ h
    simp only [loop]
    split
    · exact hv
    · next ha => exact mid_loop f _ (.act hv ha)

/-- The machine goes through such states only. -/
theorem reach_mid {P : Prog V} {st : St V} (h : Reach P st) : Mid P st := by
  have hr : ∀ (l : List Nat) {st : St V}, Mid P st → Mid P (run P l st) := fun l st h =>
    foldl_inv (p := Mid P) (fun _ j h => by split; exact .drop j h; exact h) _ _ (mid_loop _ l h)
  induction h with
  | mount => exact hr _ .start
  | step x _ ih => exact hr _ (.begin x ih)

/-! ## Which signals an operation aborts -/

/-- Number `i` is that of an evaluation of `j` with a signal which an evaluation of `j` in the view `c` replaces, by
    sec-getabortsignal: the earlier one in the view of the same batch, and outside a fork the committed one and those
    of the earlier open batches included in the view. -/
def Replaced (c : Ctx V) (a : Acc V) (j i : Nat) : Prop :=
  (∃ e, a.ev j = some e ∧ e.sig = true ∧ e.id = i) ∨
  (c.spec = false ∧ ((∃ e, c.com j = some e ∧ e.sig = true ∧ e.id = i) ∨
    ∃ b ∈ c.incl, ∃ e, b.w.ev j = some e ∧ e.sig = true ∧ e.id = i))

theorem steps_aborts {P : Prog V} {c : Ctx V} {a0 a : Acc V} (h : Steps P c a0 a)
    (h0 : ∀ j e, a0.ev j = some e → e.id < a0.next) :
    a0.next ≤ a.next ∧ (∀ j, a.ev j = a0.ev j ∨ ∃ e, a.ev j = some e ∧ a0.next ≤ e.id) ∧
    ∀ i, i < a0.next →
      (i ∈ a.ab ↔ i ∈ a0.ab ∨ ∃ j e, a.ev j = some e ∧ a0.next ≤ e.id ∧ Replaced c a0 j i) := by
  induction h with
  | refl =>
    refine ⟨Nat.le_refl _, fun _ => .inl rfl, fun i _ => ⟨.inl, ?_⟩⟩
    rintro (h | ⟨j, e, h1, h2, _⟩)
    · exact h
    · exact absurd (h0 j e h1) (Nat.not_lt.2 h2)
  | @start b j r _ _ _ _ ih =>
    obtain ⟨hn, he, ha⟩ := ih
    have hnew : (start P c b j r).ev j = some ⟨b.next, r.deps, r.sig, r.val⟩ := upd_same _ _ _
    have hsame : ∀ k, k ≠ j → (start P c b j r).ev k = b.ev k := fun k hk => upd_ne _ _ hk
    refine ⟨Nat.le_succ_of_le hn, fun k => ?_, fun i hi => ?_⟩
    · by_cases hk : k = j
      · subst hk; exact .inr ⟨_, hnew, hn⟩
      · rw [hsame k hk]; exact he k
    · rw [mem_start_ab]
      have step : i ∈ b.ab → (i ∈ a0.ab ∨ ∃ k e, (start P c b j r).ev k = some e ∧ a0.next ≤ e.id ∧ Replaced c a0 k i) := by
        intro h
        rcases (ha i hi).1 h with h | ⟨k, e, h1, h2, h3⟩
        · exact .inl h
        · by_cases hk : k = j
          · subst hk; exact .inr ⟨k, _, hnew, hn, h3⟩
          · exact .inr ⟨k, e, (hsame k hk).trans h1, h2, h3⟩
      constructor
      · rintro (⟨e, h1, h2, h3⟩ | h | h)
        · rcases he j with h4 | ⟨e', h4, h5⟩
          · exact .inr ⟨j, _, hnew, hn, .inl ⟨e, h4 ▸ h1, h2, h3⟩⟩
          · rw [h1] at h4; cases h4; exact absurd (h3 ▸ h5) (Nat.not_le.2 hi)
        · exact .inr ⟨j, _, hnew, hn, .inr h⟩
        · exact step h
      · rintro (h | ⟨k, e, h1, h2, h3⟩)
        · exact .inr (.inr ((ha i hi).2 (.inl h)))
        · by_cases hk : k = j
          · subst hk
            rcases h3 with ⟨x, hx, h3⟩ | h3
            · rcases he k with h4 | ⟨e', h4, h5⟩
              · exact .inl ⟨x, h4.trans hx, h3⟩
              · exact .inr (.inr ((ha i hi).2 (.inr ⟨k, e', h4, h5, .inl ⟨x, hx, h3⟩⟩)))
            · exact .inr (.inl h3)
          · exact .inr (.inr ((ha i hi).2 (.inr ⟨k, e, (hsame k hk) ▸ h1, h2, h3⟩)))

/-- **async.abort.effect** with async.abort.rerun and async.abort.fork-speculative. Evaluating reactions in the view
    of a batch or fork `b` aborts exactly the signals of the evaluations that a new evaluation of the same reaction
    replaces (`Replaced`): in the view of a fork, only the earlier evaluation of this fork. -/
theorem rerun_aborts {P : Prog V} {st : St V} (h : Mid P st) {b : Batch V} (hb : b ∈ st.bs) :
    ∃ b' ∈ (validate P st b.id).bs, b'.id = b.id ∧ ∀ i, i < st.next →
      (i ∈ (validate P st b.id).ab ↔ i ∈ st.ab ∨
        ∃ j e, b'.w.ev j = some e ∧ st.next ≤ e.id ∧ Replaced (ctxOf P st b) (accOf st b) j i) := by
  have g := mid_g h
  obtain ⟨a, ha, he⟩ := validate_eq g hb
  rw [he]
  exact ⟨_, mem_put.2 (.inl ⟨b, hb, rfl, rfl⟩), rfl,
    (steps_aborts ha fun j e h => g.lt (g.blog b hb j e h)).2.2⟩

/-- A merge aborts exactly the signals of the evaluations of the earlier batch for which the later one has its own
    (sec-mergebatch, step 2). -/
theorem merge_aborts {P : Prog V} {st : St V} (h : Mid P st) {l e : Batch V} (he : e ∈ st.bs) (i : Nat) :
    i ∈ (merge P st l e).ab ↔ i ∈ st.ab ∨
      ∃ j x, e.w.ev j = some x ∧ x.sig = true ∧ x.id = i ∧ (l.w.ev j).isSome = true := by
  have g := mid_g h
  simp only [merge, List.mem_append, mem_sigsOf]
  constructor
  · rintro (⟨j, _, x, h1, h2⟩ | h)
    · split at h1
      · next h3 => exact .inr ⟨j, x, h1, h2.1, h2.2, h3⟩
      · cases h1
    · exact .inl h
  · rintro (h | ⟨j, x, h1, h2, h3, h4⟩)
    · exact .inr h
    · exact .inl ⟨j, g.rng (g.blog e he j x h1), x, by simp [h4, h1], h2, h3⟩

/-- A commit aborts exactly the signals of the committed evaluations for which the batch has its own
    (sec-getabortsignal, async.abort.fork-commit), and those of the reactions that do not exist any more
    (async.abort.destroy). -/
theorem commit_aborts {P : Prog V} {st : St V} (h : Mid P st) {b : Batch V} (hb : b ∈ st.bs) (i : Nat) :
    i ∈ (commitW P st b).ab ↔ i ∈ st.ab ∨
      (∃ j x, st.com.ev j = some x ∧ x.sig = true ∧ x.id = i ∧ (b.w.ev j).isSome = true) ∨
      ∃ j x, (b.w.over st.com).ev j = some x ∧ x.sig = true ∧ x.id = i ∧
        alive P ((b.w.over st.com).view P) j = false := by
  have g := mid_g h
  simp only [commitW, List.mem_append, mem_sigsOf]
  constructor
  · rintro ((⟨j, _, x, h1, h2⟩ | ⟨j, _, x, h1, h2⟩) | h)
    · split at h1
      · next h3 => exact .inr (.inl ⟨j, x, h1, h2.1, h2.2, h3⟩)
      · cases h1
    · split at h1
      · cases h1
      · next h3 => exact .inr (.inr ⟨j, x, h1, h2.1, h2.2, by simpa using h3⟩)
    · exact .inl h
  · rintro (h | ⟨j, x, h1, h2, h3, h4⟩ | ⟨j, x, h1, h2, h3, h4⟩)
    · exact .inr h
    · exact .inl (.inl ⟨j, g.rng (g.comlog j x h1), x, by simp [h4, h1], h2, h3⟩)
    · have hh : Has st j x := by
        rcases over_ev h1 with h1 | ⟨_, h1⟩
        · exact g.blog b hb j x h1
        · exact g.comlog j x h1
      exact .inl (.inr ⟨j, g.rng hh, x, by simp [h4, h1], h2, h3⟩)

/-- Discarding a fork aborts exactly the signals of its evaluations (async.abort.fork-discard). -/
theorem discard_aborts {P : Prog V} {st : St V} (h : Mid P st) {b : Batch V} (hb : b ∈ st.bs) (hf : b.fork = true)
    (i : Nat) : i ∈ (begin P st (.discard b.id)).ab ↔ i ∈ st.ab ∨
      ∃ j x, b.w.ev j = some x ∧ x.sig = true ∧ x.id = i := by
  have g := mid_g h
  have hd : discard P st b.id = { st with bs := st.bs.filter (·.id != b.id), ab := sigsOf P b.w.ev ++ st.ab } := by
    unfold discard
    cases h1 : st.bs.find? (fun x => x.id == b.id && x.fork) with
    | none => exact absurd (List.find?_eq_none.1 h1 b hb) (by simp [hf])
    | some x =>
      have h2 := List.find?_some h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      rw [g.eq (List.mem_of_find?_eq_some h1) hb h2.1]
  simp only [begin, hd, List.mem_append, mem_sigsOf]
  constructor
  · rintro (⟨j, _, x, h1⟩ | h)
    · exact .inr ⟨j, x, h1⟩
    · exact .inl h
  · rintro (h | ⟨j, x, h1, h2⟩)
    · exact .inr h
    · exact .inl ⟨j, g.rng (g.blog b hb j x h1), x, h1, h2⟩

/-! ## The signals after an input -/

/-- The signal of an evaluation that an open batch or a fork uses is not aborted. -/
theorem held_live {P : Prog V} {st : St V} (h : Reach P st) {b : Batch V} (hb : b ∈ st.bs) {j : Nat} {e : Eval V}
    (he : b.w.ev j = some e) : e.id ∉ st.ab := fun hi => by
  obtain ⟨c, hc, h1, _⟩ := (reach_g h).held b hb j e he hi
  rw [reach_mrg h c hc] at h1; cases h1

/-- **async.abort.effect.** After the mount and any inputs, with any batches and forks, for a reaction of any kind: the
    signal of an evaluation has been aborted if and only if no open batch and no fork uses the evaluation, and, if it
    is still the committed one, an evaluation outside a fork has replaced it. -/
theorem aborted_iff {P : Prog V} {st : St V} (h : Reach P st) {s : Start V} (hs : s ∈ st.log) (hsig : s.ev.sig = true) :
    s.ev.id ∈ st.ab ↔ (∀ b ∈ st.bs, b.w.ev s.node ≠ some s.ev) ∧
      (st.com.ev s.node = some s.ev → ∃ t ∈ st.log, t.node = s.node ∧ t.spec = false ∧ t.com = some s.ev) := by
  have g := reach_g h
  constructor
  · exact fun hi => ⟨fun b hb he => held_live h hb he hi, fun he => (g.comab _ _ he hi).1⟩
  · rintro ⟨h1, h2⟩
    apply Classical.byContradiction
    intro hi
    rcases g.lost s hs hsig hi with h3 | ⟨b, hb, h3⟩
    · obtain ⟨t, ht, _, h4, h5⟩ := h2 h3
      exact hi (g.repl t ht h4 _ h5 hsig)
    · exact h1 b hb h3

/-- The signal of the committed evaluation is aborted only while an open batch that is not a fork has its own
    evaluation of the reaction: evaluations in the views of forks abort nothing in the real world. -/
theorem current_live {P : Prog V} {st : St V} (h : Reach P st) {j : Nat} {e : Eval V} (he : st.com.ev j = some e)
    (hf : ∀ b ∈ st.bs, b.fork = false → b.w.ev j = none) : e.id ∉ st.ab := fun hi => by
  obtain ⟨_, c, hc, h1, h2⟩ := (reach_g h).comab j e he hi
  rw [hf c hc h1] at h2; cases h2

/-- An evaluation has a signal exactly when its body has called `getAbortSignal()` in its view. -/
theorem signal_requested {P : Prog V} {st : St V} (h : Reach P st) {s : Start V} (hs : s ∈ st.log) :
    ∃ r, nodeRun P s.view s.node = some r ∧ r.sig = s.ev.sig :=
  ⟨_, (reach_g h).logrun s hs, rfl⟩

/-! ## Destroyed reactions and disconnected deriveds -/

theorem evalsOf_drop {st : St V} {j k : Nat} {e : Eval V} :
    e ∈ evalsOf (drop st j) k ↔ k ≠ j ∧ e ∈ evalsOf st k := by
  simp only [mem_evalsOf]
  constructor
  · rintro (h | ⟨b, hb, h⟩)
    · exact ⟨(upd_none h).1, .inl (upd_none h).2⟩
    · simp only [drop, List.mem_map] at hb
      obtain ⟨y, hy, rfl⟩ := hb
      exact ⟨(upd_none h).1, .inr ⟨y, hy, (upd_none h).2⟩⟩
  · rintro ⟨hk, h | ⟨b, hb, h⟩⟩
    · exact .inl ((upd_ne _ _ hk).trans h)
    · exact .inr ⟨_, by simp only [drop, List.mem_map]; exact ⟨b, hb, rfl⟩, (upd_ne _ _ hk).trans h⟩

/-- Batch `b` without the evaluations of `j`. -/
def cut (j : Nat) (b : Batch V) : Batch V := { b with w := { b.w with ev := upd b.w.ev j none } }

theorem view_drop (P : Prog V) (st : St V) (j : Nat) (b : Batch V) :
    (viewW P (drop st j) (cut j b)).view P = (viewW P st b).view P := by
  have h1 : incl P (drop st j) (cut j b) = (incl P st b).map (cut j) := by
    simp only [incl, drop]
    rw [show (st.bs.map fun b => { b with w := { b.w with ev := upd b.w.ev j none } }) = st.bs.map (cut j) from rfl,
      List.filter_map, ← List.map_reverse]
    rfl
  have hw : ∀ a a' w w' : World V, a.wr = a'.wr → w.wr = w'.wr → (a.over w).wr = (a'.over w').wr :=
    fun a a' w w' h h' => by simp only [World.over, h, h']
  have hv : ∀ a a' w w' : World V, a.val = a'.val → w.val = w'.val → (a.over w).val = (a'.over w').val :=
    fun a a' w w' h h' => by simp only [World.over, h, h']
  have h2 : ∀ l : List (Batch V), ∀ w w' : World V, w.wr = w'.wr → w.val = w'.val →
      ((l.map (cut j)).foldr (fun a w => a.w.over w) w).wr = (l.foldr (fun a w => a.w.over w) w').wr ∧
      ((l.map (cut j)).foldr (fun a w => a.w.over w) w).val = (l.foldr (fun a w => a.w.over w) w').val := by
    intro l w w' h h'
    induction l with
    | nil => exact ⟨h, h'⟩
    | cons a l ih => exact ⟨hw _ _ _ _ rfl ih.1, hv _ _ _ _ rfl ih.2⟩
  have h3 := h2 (incl P st b) (drop st j).com st.com rfl rfl
  unfold viewW baseW World.view
  rw [h1, hw (cut j b).w b.w _ _ rfl h3.1, hv (cut j b).w b.w _ _ rfl h3.2]

/-- Reaction `j` exists in the real world or in the view of an open batch or fork. -/
def Lives (P : Prog V) (st : St V) (j : Nat) : Prop :=
  alive P (st.com.view P) j = true ∨ ∃ b ∈ st.bs, alive P ((viewW P st b).view P) j = true

/-- An evaluation of the real world, an open batch or a fork has read `j`. -/
def Read (P : Prog V) (st : St V) (j : Nat) : Prop :=
  ∃ k < P.n, ∃ e ∈ evalsOf st k, ∃ q ∈ e.deps, q.1 = Key.nod j

theorem lives_drop {P : Prog V} {st : St V} {i j : Nat} : Lives P (drop st i) j ↔ Lives P st j := by
  unfold Lives
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨b, hb, h⟩
    simp only [drop, List.mem_map] at hb
    obtain ⟨y, hy, rfl⟩ := hb
    exact ⟨y, hy, by rw [← view_drop P st i y]; exact h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨cut i b, by simp only [drop, List.mem_map]; exact ⟨b, hb, rfl⟩, by rw [view_drop]; exact h⟩

theorem gone_iff {P : Prog V} {st : St V} {j : Nat} : gone P st j = true ↔
    ¬Lives P st j ∨ (P.kind j = .sync ∧ ¬Read P st j ∧ ∃ e ∈ evalsOf st j, e.sig = true) := by
  have h1 : isRead P st j = true ↔ Read P st j := by
    simp only [isRead, Read, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  have h2 : isRead P st j = false ↔ ¬Read P st j := by rw [← h1]; simp
  simp only [gone, Lives, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true, h2, and_assoc, not_or, not_exists, not_and, Bool.not_eq_true]

/-- What is left after `prune`: evaluations of reactions that exist, and a synchronous derived with a signal only if
    an evaluation has read it. -/
theorem prune_kept {P : Prog V} {st : St V} (g : G P st) :
    ∀ j, (∃ e, e ∈ evalsOf (prune P st) j) → Lives P (prune P st) j ∧
      (P.kind j = .sync → (∃ e ∈ evalsOf (prune P st) j, e.sig = true) → Read P (prune P st) j) := by
  let f : St V → Nat → St V := fun st j => if gone P st j then drop st j else st
  have hdep : ∀ {st : St V}, G P st → ∀ k, ∀ e ∈ evalsOf st k, ∀ q ∈ e.deps, ∀ m, q.1 = .nod m → m < k := by
    intro st g k e he q hq m hm
    have hh : Has st k e := by
      rcases mem_evalsOf.1 he with h | ⟨b, hb, h⟩
      · exact g.comlog k e h
      · exact g.blog b hb k e h
    obtain ⟨s, hs, rfl, rfl⟩ := hh
    exact (run_deps _ _ (g.logrun s hs) q hq).2 m hm
  have main : ∀ (m : Nat) (st : St V), G P st →
      let st' := (List.range m).reverse.foldl f st
      G P st' ∧ (∀ k e, e ∈ evalsOf st' k → e ∈ evalsOf st k) ∧ (∀ k, m ≤ k → ∀ e, e ∈ evalsOf st k → e ∈ evalsOf st' k) ∧
      (∀ k, Lives P st' k ↔ Lives P st k) ∧
      ∀ j < m, (∃ e, e ∈ evalsOf st' j) → Lives P st' j ∧
        (P.kind j = .sync → (∃ e ∈ evalsOf st' j, e.sig = true) → Read P st' j) := by
    intro m
    induction m with
    | zero => exact fun st g => ⟨g, fun _ _ h => h, fun _ _ _ h => h, fun _ => Iff.rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro st g
      simp only [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
      have g1 : G P (f st m) := by dsimp only [f]; split; exact g_drop g m; exact g
      have hle : ∀ k e, e ∈ evalsOf (f st m) k → e ∈ evalsOf st k := by
        intro k e h; dsimp only [f] at h; split at h
        · exact (evalsOf_drop.1 h).2
        · exact h
      have hge : ∀ k, k ≠ m → ∀ e, e ∈ evalsOf st k → e ∈ evalsOf (f st m) k := by
        intro k hk e h; dsimp only [f]; split
        · exact evalsOf_drop.2 ⟨hk, h⟩
        · exact h
      have hlv : ∀ k, Lives P (f st m) k ↔ Lives P st k := by
        intro k; dsimp only [f]; split
        · exact lives_drop
        · exact Iff.rfl
      obtain ⟨g2, h1, h2, h3, h4⟩ := ih (f st m) g1
      refine ⟨g2, fun k e h => hle k e (h1 k e h),
        fun k hk e h => h2 k (Nat.le_of_succ_le hk) e (hge k (Nat.ne_of_gt hk) e h),
        fun k => (h3 k).trans (hlv k), fun j hj he => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact h4 j hj he
      · obtain ⟨e, he⟩ := he
        have hng : ¬gone P st j = true := by
          intro hg
          have h5 := h1 j e he
          dsimp only [f] at h5
          rw [ite_eq_left hg] at h5
          exact (evalsOf_drop.1 h5).1 rfl
        have hf : f st j = st := by dsimp only [f]; rw [ite_eq_right hng]
        rw [gone_iff] at hng
        refine ⟨(h3 j).2 ((hlv j).2 (Classical.byContradiction fun h => hng (.inl h))), fun hk => ?_⟩
        rintro ⟨x, hx, hxs⟩
        have hr : Read P st j := Classical.byContradiction fun h =>
          hng (.inr ⟨hk, h, x, hle j x (h1 j x hx), hxs⟩)
        obtain ⟨k, hk, y, hy, q, hq, hqj⟩ := hr
        have hlt := hdep g k y hy q hq j hqj
        exact ⟨k, hk, y, h2 k (Nat.le_of_lt hlt) y (hge k (Nat.ne_of_gt hlt) y hy), q, hq, hqj⟩
  intro j he
  obtain ⟨g', _, _, _, h⟩ := main P.n st g
  refine h j ?_ he
  obtain ⟨e, he⟩ := he
  rcases mem_evalsOf.1 he with h | ⟨b, hb, h⟩
  · exact g'.rng (g'.comlog j e h)
  · exact g'.rng (g'.blog b hb j e h)

theorem reach_kept {P : Prog V} {st : St V} (h : Reach P st) (j : Nat) (he : ∃ e, e ∈ evalsOf st j) :
    Lives P st j ∧ (P.kind j = .sync → (∃ e ∈ evalsOf st j, e.sig = true) → Read P st j) := by
  cases h with
  | mount => exact prune_kept (g_loop _ _ (g_start0 P)) j he
  | step x h => exact prune_kept (g_loop _ _ (g_begin x (reach_g h))) j he

theorem unused_aborted {P : Prog V} {st : St V} (h : Reach P st) {s : Start V} (hs : s ∈ st.log)
    (hsig : s.ev.sig = true) (hn : s.ev ∉ evalsOf st s.node) : s.ev.id ∈ st.ab :=
  (aborted_iff h hs hsig).2 ⟨fun b hb he => hn (mem_evalsOf.2 (.inr ⟨b, hb, he⟩)),
    fun he => absurd (mem_evalsOf.2 (.inl he)) hn⟩

/-- **async.abort.effect** with async.abort.destroy: when a reaction of any kind exists neither in the real world nor in
    the view of an open batch or fork, all its signals have been aborted. -/
theorem dead_aborted {P : Prog V} {st : St V} (h : Reach P st) {s : Start V} (hs : s ∈ st.log)
    (hsig : s.ev.sig = true) (hd : ¬Lives P st s.node) : s.ev.id ∈ st.ab :=
  unused_aborted h hs hsig fun he => hd (reach_kept h _ ⟨_, he⟩).1

/-- The signal of a synchronous derived that no evaluation reads any more, in no view, has been aborted
    (reactivity.abort.disconnect). -/
theorem unread_aborted {P : Prog V} {st : St V} (h : Reach P st) {s : Start V} (hs : s ∈ st.log)
    (hsig : s.ev.sig = true) (hk : P.kind s.node = .sync) (hr : ¬Read P st s.node) : s.ev.id ∈ st.ab :=
  unused_aborted h hs hsig fun he => hr ((reach_kept h _ ⟨_, he⟩).2 hk ⟨_, he, hsig⟩)

/-! ## Evaluations are up to date -/

theorem cur_start {P : Prog V} {c : Ctx V} {a : Acc V} {j : Nat} {r : Res V} :
    cur c (start P c a j r) j = some ⟨a.next, r.deps, r.sig, r.val⟩ := by simp [cur, start, upd]

/-- A visit leaves the reaction with an evaluation that is up to date in the view, if its body can run there. -/
theorem visit_due {P : Prog V} {c : Ctx V} {f j : Nat} {a : Acc V} {r : Res V} (hr : nodeRun P c.view j = some r) :
    due P c (visit P c (f + 1) j a) j = false := by
  simp only [visit]
  generalize checkDeps P c (visit P c f) j a = a1
  split
  · rw [hr]; dsimp only
    split
    · unfold due; rw [cur_start]
      simp only [Bool.not_eq_false']
      exact fresh_of_run hr
    · next h => simpa using h
  · next h => simpa using h

theorem due_false {P : Prog V} {c : Ctx V} {a : Acc V} {j : Nat} (h : due P c a j = false) :
    ∃ e, cur c a j = some e ∧ fresh P c.view e = true := by
  unfold due at h
  split at h
  · cases h
  · next e he => exact ⟨e, he, by simpa using h⟩

/-- After the reactions of a list have been brought up to date in a view, each one that can run there has an evaluation
    in the view that has read the values of the view. -/
theorem visitAll_fresh {P : Prog V} {c : Ctx V} {l : List Nat} (hl : ∀ k ∈ l, k < P.n) (a : Acc V) {j : Nat}
    {r : Res V} (hj : j ∈ l) (hr : nodeRun P c.view j = some r) :
    ∃ e, cur c (visitAll P c l a) j = some e ∧ fresh P c.view e = true := by
  induction l generalizing a with
  | nil => cases hj
  | cons i l ih =>
    simp only [visitAll, List.foldl_cons]
    rcases List.mem_cons.1 hj with rfl | hj
    · obtain ⟨e, he, hf⟩ := due_false (visit_due (f := j) (a := a) hr)
      have h := (visitAll_steps (c := c) l (visit P c (j + 1) j a) fun k hk => hl k (.tail _ hk)).keep he hf
      have h1 := h.1
      simp only [visitAll] at h1
      exact ⟨e, by unfold cur at he ⊢; rw [h1]; exact he, hf⟩
    · exact ih (fun k hk => hl k (.tail _ hk)) _ hj

/-- When a batch or fork has been validated, every async expression and block of its view that can run has an
    evaluation in the view that has read the values of the view. So an evaluation of which a value has changed has been
    replaced, and with `rerun_aborts` its signal has been aborted. -/
theorem validate_fresh {P : Prog V} {st : St V} {b : Batch V} {j : Nat} {r : Res V}
    (hj : j ∈ nodes P [.asy, .block] (ctxOf P st b).view) (hr : nodeRun P (ctxOf P st b).view j = some r) :
    ∃ e, cur (ctxOf P st b) (visitAll P (ctxOf P st b) (nodes P [.asy, .block] (ctxOf P st b).view) (accOf st b)) j =
      some e ∧ fresh P (ctxOf P st b).view e = true :=
  visitAll_fresh nodes_lt _ hj hr

/-! ## The effects of a commit -/

/-- The state of a commit when its effects run: the batch is part of the real world, and the forks of which every write
    is written by the batch are discarded. -/
def beforeEffects (P : Prog V) (st : St V) (b : Batch V) : St V := (covered P st b).foldl (discard P) (commitW P st b)

theorem beforeEffects_g {P : Prog V} {st : St V} (h : Mid P st) {b : Batch V} (hb : b ∈ st.bs)
    (hm : ∀ c ∈ st.bs, c.mrg = []) : G P (beforeEffects P st b) :=
  foldl_inv (p := G P) (fun _ i h => g_discard h i) _ _ (g_commitW (mid_g h) hb hm)

/-- **async.abort.effect**, effects. When the effects of a commit run, exactly the signals of the evaluations are
    aborted that a new evaluation of the same reaction, an effect or a synchronous derived that an effect reads,
    replaces in the real world. -/
theorem effects_aborts {P : Prog V} {st : St V} (h : Mid P st) {b : Batch V} (hb : b ∈ st.bs)
    (hm : ∀ c ∈ st.bs, c.mrg = []) (i : Nat) (hi : i < (beforeEffects P st b).next) :
    i ∈ (commit P st b).ab ↔ i ∈ (beforeEffects P st b).ab ∨
      ∃ j e x, (commit P st b).com.ev j = some e ∧ (beforeEffects P st b).next ≤ e.id ∧
        (beforeEffects P st b).com.ev j = some x ∧ x.sig = true ∧ x.id = i := by
  have g := beforeEffects_g h hb hm
  have hs := (steps_aborts (visitAll_steps (c := comCtx P (beforeEffects P st b))
    (nodes P [.eff] ((beforeEffects P st b).com.view P)) (comAcc (beforeEffects P st b)) nodes_lt)
    fun j e he => g.lt (g.comlog j e he)).2.2 i hi
  refine hs.trans (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨j, e, h1, h2, ⟨x, h3, h4⟩ | ⟨_, ⟨x, h3, _⟩ | ⟨_, h3, _⟩⟩⟩
    · exact ⟨j, e, x, h1, h2, h3, h4⟩
    · cases h3
    · cases h3
  · rintro ⟨j, e, x, h1, h2, h3, h4⟩
    exact ⟨j, e, h1, h2, .inl ⟨x, h3, h4⟩⟩

/-- After a commit, every effect that exists in the real world has an evaluation that has read the committed values. So
    an effect of which a value has changed has run again, and with `effects_aborts` the signal of its last run has been
    aborted. -/
theorem effects_fresh {P : Prog V} {st : St V} {b : Batch V} {j : Nat} {r : Res V}
    (hj : j ∈ nodes P [.eff] ((commit P st b).com.view P)) (hr : nodeRun P ((commit P st b).com.view P) j = some r) :
    ∃ e, (commit P st b).com.ev j = some e ∧ fresh P ((commit P st b).com.view P) e = true := by
  obtain ⟨e, he, hf⟩ := visitAll_fresh (c := comCtx P (beforeEffects P st b)) nodes_lt (comAcc (beforeEffects P st b)) hj hr
  refine ⟨e, ?_, hf⟩
  rcases cur_some he with h | ⟨y, hy, _⟩ | h
  · exact h
  · cases hy
  · cases h

end SvelteAsync.Pkg08Async11
