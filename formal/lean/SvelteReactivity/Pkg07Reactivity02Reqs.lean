/-
  Annex D.1, package 07-reactivity-02: the requirements about the teardown view
  (sec-teardown-view), one theorem each.

  Every theorem is about every read that a teardown makes in `flushT`, the history of a flush from any
  reachable state (`Anchor`), or in the history of an operation outside a flush, however many batches
  the flush has and however it ends. A read returns the value of its signal, a source or a derived, for
  some values `f` of the sources (`valueOf g f s`); the theorems say what `f` is.

  * `teardown_previous_values` (reactivity.effect.teardown-previous-values)
  * `teardown_own_writes`, `teardown_write_now` (reactivity.effect.teardown-own-writes)
  * `teardown_view_batches` (reactivity.effect.teardown-view-batches)
  * `teardown_outside_flush`, `teardown_outside_creation`, `teardown_sees_pending`
    (reactivity.effect.teardown-current-values-outside-flush)
  * `teardown_view_inv` (reactivity.inv.teardown-view)

  `ViewIs` describes `f` completely, so the value of a derived is determined too. The flushes are those
  in which no effect calls `flushSync()` (sec-flush): the views of nested flushes, which inherit the
  entries of the enclosing view (step 1 of sec-flushbatch), are not modelled.

  Clause references: sec-teardown-view, sec-teardownvalue, sec-teardownwrite, sec-recordpreviousvalue,
  sec-processbatch, sec-flushbatch, sec-runteardown, sec-destroyeffect.
-/
import SvelteReactivity.Pkg07Reactivity02Flush

namespace SvelteReactivity.Pkg07Reactivity02

open SvelteReactivity
open SvelteReactivity.TView (tdw)
open SvelteReactivity.Pkg05DerivedEffects06 (HE Phase Sees ReadsAs after lastW hist Anchor valueOf seenBefore
  seenDuring TH lastW_append hist_append after_after)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Batches in the history of a flush -/

/-- The entries of a part of a flush. -/
def Phase.log : Phase V → List (HE V)
  | .trav l => l
  | .commit l => l

/-- Whether the part is the run of the user effects of a batch (step 9 of sec-processbatch). -/
def Phase.isCommit : Phase V → Bool
  | .trav _ => false
  | .commit _ => true

/-- A teardown wrote source `i` in this history (sec-teardownwrite), possibly a value equal to the one
  that the source had. -/
def TdWrote (i : Nat) (l : List (HE V)) : Prop := ∃ w, HE.tw i w ∈ l

/-- An effect function wrote source `i` in this history, and changed it. -/
def EffWrote (i : Nat) (l : List (HE V)) : Prop := ∃ w, HE.uw i w ∈ l

/-- The batch that a flush processes at some point of its history (sec-processbatch): the values that
  the sources had before its first write (`start`), the history of the flush up to that moment
  (`before`), and the history since (`since`). -/
structure Batch (V : Type) where
  start : Nat → V
  before : List (HE V)
  since : List (HE V)

/-- After a traversal the batch is the same. The user effects of a batch write into the next batch
  (step 6 of sec-processbatch), which starts, with the values that the sources then have, when they
  start. `c` are the values of the sources when the flush starts. -/
def Batch.next (c : Nat → V) (b : Batch V) : Phase V → Batch V
  | .trav h => { b with since := b.since ++ h }
  | .commit h => ⟨after c (b.before ++ b.since), b.before ++ b.since, h⟩

/-- The batch being processed when the parts `ps` of a flush are over. `a` are the values that the
  sources had before the writes that the flush was started with. -/
def batchAt (a c : Nat → V) (ps : List (Phase V)) : Batch V := ps.foldl (Batch.next c) ⟨a, [], []⟩

theorem foldl_trav (c : Nat → V) : ∀ (ps : List (Phase V)) (b : Batch V), (∀ q ∈ ps, Phase.isCommit q = false) →
    ps.foldl (Batch.next c) b = { b with since := b.since ++ hist ps }
  | [], b, _ => by simp [hist]
  | .trav h :: ps, b, hq => by
    rw [List.foldl_cons, foldl_trav c ps _ (fun q h => hq q (List.mem_cons_of_mem _ h))]
    simp [Batch.next, hist]
  | .commit h :: ps, b, hq => by have := hq _ (List.mem_cons_self ..); cases this

theorem batch_hist (c : Nat → V) : ∀ (ps : List (Phase V)) (b : Batch V),
    (ps.foldl (Batch.next c) b).before ++ (ps.foldl (Batch.next c) b).since = b.before ++ b.since ++ hist ps
  | [], b => by simp [hist]
  | .trav h :: ps, b => by rw [List.foldl_cons, batch_hist c ps]; simp [Batch.next, hist]
  | .commit h :: ps, b => by rw [List.foldl_cons, batch_hist c ps]; simp [Batch.next, hist]

/-- The first batch of a flush: the batch of the writes made since the last flush, which started before
  the first of them (step 1 of sec-flushbatch). -/
theorem batchAt_first (a c : Nat → V) (ps : List (Phase V)) (h : ∀ q ∈ ps, Phase.isCommit q = false) :
    batchAt a c ps = ⟨a, [], hist ps⟩ := by
  unfold batchAt; rw [foldl_trav c ps _ h]; simp

/-- A later batch: it started when the user effects of the batch before it started (steps 6 and 11 of
  sec-processbatch), with the values that all the writes of the flush so far had left. -/
theorem batchAt_later (a c : Nat → V) (ps qs : List (Phase V)) (h : List (HE V))
    (hq : ∀ q ∈ qs, Phase.isCommit q = false) :
    batchAt a c (ps ++ .commit h :: qs) = ⟨after c (hist ps), hist ps, h ++ hist qs⟩ := by
  unfold batchAt
  rw [List.foldl_append, List.foldl_cons, foldl_trav c qs _ hq]
  have := batch_hist c ps ⟨a, [], []⟩
  simp only [List.nil_append] at this
  simp only [Batch.next, this]

/-- A batch is the first one, or it started with the values that the history before it left. -/
theorem batchAt_start (a c : Nat → V) (ps : List (Phase V)) :
    ((batchAt a c ps).start = a ∧ (batchAt a c ps).before = []) ∨
      (batchAt a c ps).start = after c (batchAt a c ps).before := by
  unfold batchAt
  suffices h : ∀ b : Batch V, ((b.start = a ∧ b.before = []) ∨ b.start = after c b.before) →
      (((ps.foldl (Batch.next c) b).start = a ∧ (ps.foldl (Batch.next c) b).before = []) ∨
        (ps.foldl (Batch.next c) b).start = after c (ps.foldl (Batch.next c) b).before) from h _ (Or.inl ⟨rfl, rfl⟩)
  induction ps with
  | nil => exact fun b h => h
  | cons p ps ih =>
    intro b h
    rw [List.foldl_cons]
    apply ih
    cases p with
    | trav _ => exact h
    | commit _ => exact Or.inr rfl

/-- The values of the sources that a teardown sees in the part `p` of a flush, when `b` is the batch
  being processed and `A` the history of the part before the read (`seenBefore`, `seenDuring`). -/
def seenIn (c : Nat → V) (b : Batch V) (p : Phase V) (A : List (HE V)) : Nat → V :=
  if Phase.isCommit p = true then seenDuring b.start (after c (b.before ++ b.since)) b.since A
  else seenBefore b.start (b.since ++ A)

/-! ### The last write of a history -/

theorem lastW_none {l : List (HE V)} {i : Nat} (h1 : ¬ TdWrote i l) (h2 : ¬ EffWrote i l) : lastW l i = none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have i1 : ¬ TdWrote i l := fun ⟨w, h⟩ => h1 ⟨w, List.mem_cons_of_mem _ h⟩
    have i2 : ¬ EffWrote i l := fun ⟨w, h⟩ => h2 ⟨w, List.mem_cons_of_mem _ h⟩
    cases x with
    | rd s v => simp only [lastW]; exact ih i1 i2
    | tw j v =>
      have : i ≠ j := fun e => h1 ⟨v, by rw [e]; exact List.mem_cons_self ..⟩
      simp [lastW, ih i1 i2, this]
    | uw j v =>
      have : i ≠ j := fun e => h2 ⟨v, by rw [e]; exact List.mem_cons_self ..⟩
      simp [lastW, ih i1 i2, this]

theorem lastW_some : ∀ {l : List (HE V)} {i : Nat} {b : Bool} {w : V}, lastW l i = some (b, w) →
    (if b = true then HE.tw i w else HE.uw i w) ∈ l
  | [], _, _, _, h => by simp [lastW] at h
  | .rd _ _ :: l, _, _, _, h => List.mem_cons_of_mem _ (lastW_some (l := l) h)
  | .tw j v :: l, i, b, w, h => by
    simp only [lastW] at h
    cases hl : lastW l i with
    | some x => rw [hl] at h; cases h; exact List.mem_cons_of_mem _ (lastW_some hl)
    | none =>
      rw [hl] at h
      dsimp only at h
      split at h
      · rename_i e; subst e; cases h; exact List.mem_cons_self ..
      · cases h
  | .uw j v :: l, i, b, w, h => by
    simp only [lastW] at h
    cases hl : lastW l i with
    | some x => rw [hl] at h; cases h; exact List.mem_cons_of_mem _ (lastW_some hl)
    | none =>
      rw [hl] at h
      dsimp only at h
      split at h
      · rename_i e; subst e; cases h; exact List.mem_cons_self ..
      · cases h

theorem not_td {l : List (HE V)} {i : Nat} (h : ¬ TdWrote i l) (w : V) : lastW l i ≠ some (true, w) :=
  fun e => h ⟨w, lastW_some e⟩

theorem not_eff {l : List (HE V)} {i : Nat} (h : ¬ EffWrote i l) (w : V) : lastW l i ≠ some (false, w) :=
  fun e => h ⟨w, by simpa using lastW_some e⟩

/-! ### What `seenIn` is -/

/-- The value of a source that no teardown wrote in the batch, and that no user effect of the round
  wrote, is the one it had when the batch started. -/
theorem seenIn_start (c : Nat → V) (b : Batch V) (p : Phase V) (A : List (HE V)) (i : Nat)
    (h1 : ¬ TdWrote i (b.since ++ A)) (h2 : Phase.isCommit p = true → ¬ EffWrote i A) :
    seenIn c b p A i = b.start i := by
  have hs : ∀ l, ¬ TdWrote i l → seenBefore b.start l i = b.start i := by
    intro l hl
    unfold seenBefore
    split
    · rename_i v e; exact absurd e (not_td hl v)
    · rfl
  unfold seenIn
  split
  · rename_i hp
    have hA : lastW A i = none := lastW_none (fun ⟨w, h⟩ => h1 ⟨w, List.mem_append_right _ h⟩) (h2 hp)
    unfold seenDuring
    rw [hA]
    exact hs _ (fun ⟨w, h⟩ => h1 ⟨w, List.mem_append_left _ h⟩)
  · exact hs _ h1

/-- The value of a source that a teardown wrote last is the written one, whichever batch of the flush
  the write was made in. -/
theorem seenIn_td (a c : Nat → V) (ps : List (Phase V)) (p : Phase V) (A : List (HE V)) (i : Nat) (w : V)
    (h : lastW (hist ps ++ A) i = some (true, w)) : seenIn c (batchAt a c ps) p A i = w := by
  have hb := batch_hist c ps ⟨a, [], []⟩
  simp only [List.nil_append] at hb
  have hb : (batchAt a c ps).before ++ (batchAt a c ps).since = hist ps := hb
  have hst := batchAt_start a c ps
  generalize batchAt a c ps = b at hb hst
  rw [← hb, lastW_append, lastW_append] at h
  have hstart : lastW b.before i = some (true, w) → b.start i = w := by
    intro hl
    rcases hst with ⟨_, h0⟩ | h0
    · rw [h0] at hl; cases hl
    · rw [h0]; simp only [after, hl]
  have hs : ∀ l, (match lastW l i with | some x => some x | none => lastW b.before i) = some (true, w) →
      seenBefore b.start l i = w := by
    intro l hl
    unfold seenBefore
    cases e : lastW l i with
    | none => rw [e] at hl; exact hstart hl
    | some x => rw [e] at hl; cases hl; rfl
  unfold seenIn
  split
  · unfold seenDuring
    cases e : lastW A i with
    | none => rw [e] at h; exact hs _ h
    | some x => rw [e] at h; cases h; rfl
  · refine hs _ ?_
    rw [lastW_append]
    cases e : lastW A i with
    | none => rw [e] at h; exact h
    | some x => rw [e] at h; exact h

/-- While the user effects of a batch run, the value of a source that one of them wrote last is the one
  it had when they started. -/
theorem seenIn_eff (c : Nat → V) (b : Batch V) (p : Phase V) (A : List (HE V)) (i : Nat) (w : V)
    (hp : Phase.isCommit p = true) (h : lastW A i = some (false, w)) :
    seenIn c b p A i = after c (b.before ++ b.since) i := by
  unfold seenIn seenDuring; rw [ite_eq_left hp, h]

/-- In a later batch, the value of a source that nothing wrote in the batch is the present one: the
  writes of the batches before it are not undone. -/
theorem seenIn_untouched (a c : Nat → V) (ps qs : List (Phase V)) (h A : List (HE V)) (p : Phase V) (i : Nat)
    (hq : ∀ q ∈ qs, Phase.isCommit q = false) (hn : lastW (h ++ hist qs ++ A) i = none) :
    seenIn c (batchAt a c (ps ++ .commit h :: qs)) p A i = after c (hist ps ++ h ++ hist qs ++ A) i := by
  have ht : ¬ TdWrote i (h ++ hist qs ++ A) ∧ ¬ EffWrote i (h ++ hist qs ++ A) := by
    constructor <;> rintro ⟨w, hw⟩ <;> obtain ⟨X, Y, e⟩ := List.append_of_mem hw <;>
      rw [e, lastW_append] at hn <;> cases hy : lastW Y i <;> simp [lastW, hy] at hn
  rw [batchAt_later a c ps qs h hq, seenIn_start]
  · simp only [List.append_assoc] at hn ⊢
    simp only [after, lastW_append (hist ps), hn]
  · exact ht.1
  · exact fun _ ⟨w, hw⟩ => ht.2 ⟨w, List.mem_append_right _ hw⟩

/-! ### The complete description of the view -/

/-- `f` are the values that the teardown view gives (reactivity.inv.teardown-view), when `b` is the batch
  being processed, `l` the history of the flush before the part `p` and `A` that of the part before the
  read. The three cases cover every source (`ViewIs.unique`), so nothing about `f` is left open:

  * `td`: the source was written last by a teardown: the value of that write;
  * `eff`: the user effects of the batch run and one of them wrote it last: its value when they started;
  * `start`: otherwise, its value when the batch started. This is also the case of a source that a
    teardown wrote in the batch and that an effect function has written again since, during the
    traversal (sec-recordpreviousvalue, step 3). -/
structure ViewIs (c : Nat → V) (b : Batch V) (p : Phase V) (l A : List (HE V)) (f : Nat → V) : Prop where
  td : ∀ i w, lastW (l ++ A) i = some (true, w) → f i = w
  eff : ∀ i w, Phase.isCommit p = true → lastW A i = some (false, w) → f i = after c l i
  start : ∀ i, (∀ w, lastW (b.since ++ A) i ≠ some (true, w)) →
    (Phase.isCommit p = true → ∀ w, lastW A i ≠ some (false, w)) → f i = b.start i

theorem batchAt_hist (a c : Nat → V) (ps : List (Phase V)) :
    (batchAt a c ps).before ++ (batchAt a c ps).since = hist ps := by
  have hb := batch_hist c ps ⟨a, [], []⟩
  simp only [List.nil_append] at hb
  exact hb

theorem seenIn_viewIs (a c : Nat → V) (ps : List (Phase V)) (p : Phase V) (A : List (HE V)) :
    ViewIs c (batchAt a c ps) p (hist ps) A (seenIn c (batchAt a c ps) p A) := by
  refine ⟨fun i w => seenIn_td a c ps p A i w, fun i w hp hw => ?_, fun i h1 h2 => ?_⟩
  · rw [seenIn_eff c _ p A i w hp hw, batchAt_hist]
  · generalize batchAt a c ps = b at h1 h2
    have hs : ∀ l, (∀ w, lastW l i ≠ some (true, w)) → seenBefore b.start l i = b.start i := by
      intro l hl
      unfold seenBefore
      split
      · rename_i v e; exact absurd e (hl v)
      · rfl
    unfold seenIn
    split
    · rename_i hp
      unfold seenDuring
      cases e : lastW A i with
      | none => exact hs _ (fun w hw => h1 w (by rw [lastW_append, e]; exact hw))
      | some x =>
        obtain ⟨t, w⟩ := x
        cases t with
        | true => exact absurd (by rw [lastW_append, e]) (h1 w)
        | false => exact absurd e (h2 hp w)
    · exact hs _ h1

/-- The description determines the values of all sources. -/
theorem ViewIs.unique {a c : Nat → V} {ps : List (Phase V)} {p : Phase V} {A : List (HE V)} {f f' : Nat → V}
    (h : ViewIs c (batchAt a c ps) p (hist ps) A f) (h' : ViewIs c (batchAt a c ps) p (hist ps) A f') :
    f = f' := by
  funext i
  by_cases h1 : ∃ w, lastW ((batchAt a c ps).since ++ A) i = some (true, w)
  · obtain ⟨w, hw⟩ := h1
    have : lastW (hist ps ++ A) i = some (true, w) := by
      rw [← batchAt_hist a c ps, List.append_assoc, lastW_append, hw]
    rw [h.td i w this, h'.td i w this]
  · by_cases h2 : Phase.isCommit p = true ∧ ∃ w, lastW A i = some (false, w)
    · obtain ⟨hp, w, hw⟩ := h2
      rw [h.eff i w hp hw, h'.eff i w hp hw]
    · have e1 := fun w hw => h1 ⟨w, hw⟩
      have e2 := fun hp w hw => h2 ⟨hp, w, hw⟩
      rw [h.start i e1 e2, h'.start i e1 e2]

/-! ### The reads of a flush -/

section
variable (g : Graph V) (Q : St V → List Nat)

theorem sees_at (c : Nat → V) : ∀ (P : List (Phase V)) (b : Batch V) (p : Phase V) (R : List (Phase V)),
    Sees g b.start (after c b.before) b.since (P ++ p :: R) →
    ReadsAs g (seenIn c (P.foldl (Batch.next c) b) p) (Phase.log p)
  | [], b, .trav h, R, hs => hs.1
  | [], b, .commit h, R, hs => by
    have := hs.1
    rw [after_after] at this
    exact this
  | .trav h :: P, b, p, R, hs => sees_at c P (b.next c (.trav h)) p R hs.2
  | .commit h :: P, b, p, R, hs => by
    refine sees_at c P (b.next c (.commit h)) p R ?_
    have := hs.2
    rw [after_after] at this
    exact this

variable (hgr : g.Acyclic) (hrm : g.Std) {st : St V} {a : Nat → V} (h : Anchor g st a) (n k : Nat)
include hgr hrm h

/-- Every read of a teardown of a flush returned the value of its signal for the values `seenIn` of the
  sources (sec-teardownvalue). -/
theorem reads_exact {P R : List (Phase V)} {p : Phase V} {A B : List (HE V)} {s : Sig} {v : V}
    (hf : flushT g Q n k st = P ++ p :: R) (hp : Phase.log p = A ++ .rd s v :: B) :
    v = valueOf g (seenIn st.src.val (batchAt a st.src.val P) p A) s := by
  have h1 := (flushT_sees g Q hgr hrm h n k).1
  rw [hf] at h1
  exact sees_at g st.src.val P ⟨a, [], []⟩ p R (by
    have h0 : after st.src.val [] = st.src.val := Pkg05DerivedEffects06.after_nil _
    simpa only [h0] using h1) A s v B hp

/-- **A teardown called by a flush sees the values from before the writes of the batch**
  (reactivity.effect.teardown-previous-values). Take any read of a teardown in a flush: the part `p`
  of the flush in which it is made, after the parts `P`, and the history `A` of the part before it. The
  read returned the value of its signal, a source or a derived, for values `f` of the sources; for
  every source that no teardown has written in the batch, and, when the read is made while the user
  effects of the batch run, that none of them has written, `f` is the value that the source had when
  the batch being flushed started (`batchAt`: before the writes made since the last flush for the first
  batch, `batchAt_first`). If this holds of every source, the signal has the value that it had then. -/
theorem teardown_previous_values {P R : List (Phase V)} {p : Phase V} {A B : List (HE V)} {s : Sig} {v : V}
    (hf : flushT g Q n k st = P ++ p :: R) (hp : Phase.log p = A ++ .rd s v :: B) :
    (∃ f, v = valueOf g f s ∧ ViewIs st.src.val (batchAt a st.src.val P) p (hist P) A f ∧
      ∀ i, ¬ TdWrote i ((batchAt a st.src.val P).since ++ A) →
      (Phase.isCommit p = true → ¬ EffWrote i A) → f i = (batchAt a st.src.val P).start i) ∧
    ((∀ i, ¬ TdWrote i ((batchAt a st.src.val P).since ++ A) ∧ (Phase.isCommit p = true → ¬ EffWrote i A)) →
      v = valueOf g (batchAt a st.src.val P).start s) := by
  have hv := reads_exact g Q hgr hrm h n k hf hp
  refine ⟨⟨_, hv, seenIn_viewIs a _ P p A, fun i h1 h2 => seenIn_start _ _ p A i h1 h2⟩, fun hall => ?_⟩
  rw [hv]
  congr 1
  funext i
  exact seenIn_start _ _ p A i (hall i).1 (hall i).2

/-- **Teardowns see the writes of teardowns** (reactivity.effect.teardown-own-writes). Take any read of
  a teardown in a flush, with `A` the history of its part before it. For every source whose last write
  in the flush so far was made by a teardown (the one that reads or one that ran before it, `w` being
  the value that the source then had, `teardown_write_now`), the read computes with the value `w`, which
  is also what the source holds; a derived is computed from these values. -/
theorem teardown_own_writes {P R : List (Phase V)} {p : Phase V} {A B : List (HE V)} {s : Sig} {v : V}
    (hf : flushT g Q n k st = P ++ p :: R) (hp : Phase.log p = A ++ .rd s v :: B) :
    ∃ f, v = valueOf g f s ∧ ViewIs st.src.val (batchAt a st.src.val P) p (hist P) A f ∧
      ∀ i w, lastW (hist P ++ A) i = some (true, w) →
      f i = w ∧ after st.src.val (hist P ++ A) i = w :=
  ⟨_, reads_exact g Q hgr hrm h n k hf hp, seenIn_viewIs a _ P p A, fun i w hw =>
    ⟨seenIn_td a st.src.val P p A i w hw, by simp only [after, hw]⟩⟩

omit hgr hrm h in
/-- The write of a teardown in the history (reactivity.effect.teardown-own-writes, "including a write of
  a value equal to the source's current value"): the entry has the value that the source holds after the
  write, the written value or, if its equality function finds the two equal, the present value, and
  whatever the view said of the source before, the next read of the same teardown gives that value. -/
theorem teardown_write_now (st : St V) (i : Nat) (w : V) (next : Eff V) :
    ∃ w', w' = (if g.srcEquals i w (st.src.val i) = true then st.src.val i else w) ∧
      (runTdS g (.write i w next) st).2 = .tw i w' :: (runTdS g next (tdw g st i w)).2 ∧
      (tdw g st i w).src.val i = w' ∧ (tdValue g (tdw g st i w) (.src i)).1 = w' := by
  refine ⟨(tdw g st i w).src.val i, (Pkg05DerivedEffects06.teardown_writes g st i w next).1, rfl, rfl, ?_⟩
  simp [tdValue, tdSrc, tdw]

/-- **Only the writes of the own batch are undone** (reactivity.effect.teardown-view-batches). Take a
  read of a teardown in a batch that is not the first one of its flush: `h'` is the history of the user
  effects of the batch before it, whose writes are the first of this batch, `P` that of the flush before
  them, `P'` the traversals of the batch that are over, and `A` that of the part before the read. For
  every source that nothing wrote in this batch, the read computes with the present value of the source,
  the writes of the batches before included; for every other source, unless a teardown (or a user effect
  of the round) wrote it, with the value that all the writes before this batch had left. -/
theorem teardown_view_batches {P P' R : List (Phase V)} {h' : List (HE V)} {p : Phase V} {A B : List (HE V)}
    {s : Sig} {v : V} (hf : flushT g Q n k st = P ++ .commit h' :: P' ++ p :: R)
    (hP : ∀ q ∈ P', Phase.isCommit q = false) (hp : Phase.log p = A ++ .rd s v :: B) :
    ∃ f, v = valueOf g f s ∧
      ViewIs st.src.val (batchAt a st.src.val (P ++ .commit h' :: P')) p (hist (P ++ .commit h' :: P')) A f ∧
      (∀ i, ¬ TdWrote i (h' ++ hist P' ++ A) → ¬ EffWrote i (h' ++ hist P' ++ A) →
        f i = after st.src.val (hist P ++ h' ++ hist P' ++ A) i) ∧
      (∀ i, ¬ TdWrote i (h' ++ hist P' ++ A) → (Phase.isCommit p = true → ¬ EffWrote i A) →
        f i = after st.src.val (hist P) i) := by
  refine ⟨_, reads_exact g Q hgr hrm h n k (P := P ++ .commit h' :: P') hf hp,
    seenIn_viewIs a _ _ p A, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · exact seenIn_untouched a st.src.val P P' h' A p i hP (lastW_none h1 h2)
  · rw [seenIn_start, batchAt_later a _ P P' h' hP]
    · rw [batchAt_later a _ P P' h' hP]; exact h1
    · exact h2

/-- **A teardown called outside a flush sees the current values**
  (reactivity.effect.teardown-current-values-outside-flush). In every reachable state, whatever writes
  are pending, every read of a teardown that the destruction of an effect calls (`$effect.root` cleanup,
  `unmount`), or that the suspension or resumption of an effect owned by a derived calls, returned the
  value of its signal for the values that the sources had at that moment: those of the state,
  changed by the writes made since the operation started. The operation is the one of the machine. -/
theorem teardown_outside_flush (e : Nat) :
    ((destroyTopS g e st).1 = destroyTop g e st ∧ ReadsAs g (after st.src.val) (vals g (destroyTopS g e st).2)) ∧
    ((suspendS g e st).1 = suspend g e st ∧ ReadsAs g (after st.src.val) (vals g (suspendS g e st).2)) ∧
    ((resumeOwnedS g e st).1 = resumeOwned g e st ∧
      ReadsAs g (after st.src.val) (vals g (resumeOwnedS g e st).2)) :=
  ⟨⟨(destroyTopS_both g e st).1, (outside_sees g hgr hrm h (destroyTopS_both g e st).2).1⟩,
   ⟨(suspendS_both g e st).1, (outside_sees g hgr hrm h (suspendS_both g e st).2).1⟩,
   ⟨(resumeOwnedS_both g e st).1, (outside_sees g hgr hrm h (resumeOwnedS_both g e st).2).1⟩⟩

/-- **An effect that is created and run outside a flush** (steps 5 and 6 of sec-createeffect;
  reactivity.effect.teardown-current-values-outside-flush): a root effect, and the pre effects below it,
  run at once. When a function below it throws, or a boundary destroys its content, teardowns run, and
  they see the current values too, the writes of the effect functions of the same creation included. -/
theorem teardown_outside_creation (e : Nat) :
    (runEffectS g e (fresh e st)).1 = runEffect g e (fresh e st) ∧
      ReadsAs g (after st.src.val) (vals g (runEffectS g e (fresh e st)).2) := by
  have hb := runEffectS_both g _ e (fresh e st) rfl
  exact ⟨hb.1, (outside_sees g hgr hrm h (SRun.pre g hb.2 (fresh_fs g e st))).1⟩

/-- **Also the writes that have not been flushed yet**
  (reactivity.effect.teardown-current-values-outside-flush): when a write that changes source `i` to `w`
  is made outside a flush and then an effect is destroyed, every read of its teardowns made before one
  of them writes `i` computes with `w`, and with the values that the other sources have. -/
theorem teardown_sees_pending (e i : Nat) (w : V) (hw : ¬ g.srcEquals i w (st.src.val i) = true)
    {A B : List (HE V)} {s : Sig} {v : V}
    (hr : vals g (destroyTopS g e (set g st i w)).2 = A ++ .rd s v :: B) (hA : lastW A i = none) :
    v = valueOf g (after (fset st.src.val i w) A) s ∧ after (fset st.src.val i w) A i = w := by
  have := (teardown_outside_flush g hgr hrm (Anchor.set i w h) e).1.2 A s v B hr
  rw [(TView.set_fields g st i w hw).1] at this
  refine ⟨this, ?_⟩
  simp only [after, hA, fset_same]

/-- **The teardown view** (reactivity.inv.teardown-view). In a flush from any reachable state, every
  read of a teardown returned the value of its signal for values `f` of the sources such that, for every
  source,

  1. if no teardown wrote it in the batch, nor a user effect since the user effects of the batch started,
     `f` is its value from when the batch started (the values that the writes of the batch replaced);
  2. if its last write in the flush was made by a teardown, `f` is that value;
  3. if the user effects of the batch run and its last write since they started was made by one of them,
     `f` is the value it had when they started;
  4. a batch that is not the first of the flush started with the values that the batches before it left.

  `ViewIs` adds the remaining case (a source that a teardown wrote and that an effect function has written
  again since, during the traversal: 1 applies), so that `f` is determined (`ViewIs.unique`).

  Outside a flush, a teardown sees the current values. And whatever a teardown reads and writes, no
  dependency of an effect or a derived, and no [[Reactions]] list, changes. -/
theorem teardown_view_inv :
    (∀ (P R : List (Phase V)) (p : Phase V) (A B : List (HE V)) (s : Sig) (v : V),
      flushT g Q n k st = P ++ p :: R → Phase.log p = A ++ .rd s v :: B →
      ∃ f, v = valueOf g f s ∧ ViewIs st.src.val (batchAt a st.src.val P) p (hist P) A f ∧ ∀ i,
        (¬ TdWrote i ((batchAt a st.src.val P).since ++ A) → (Phase.isCommit p = true → ¬ EffWrote i A) →
          f i = (batchAt a st.src.val P).start i) ∧
        (∀ w, lastW (hist P ++ A) i = some (true, w) → f i = w) ∧
        (∀ w, Phase.isCommit p = true → lastW A i = some (false, w) → f i = after st.src.val (hist P) i) ∧
        ((∃ q ∈ P, Phase.isCommit q = true) →
          (batchAt a st.src.val P).start = after st.src.val (batchAt a st.src.val P).before)) ∧
    (∀ e, ReadsAs g (after st.src.val) (vals g (destroyTopS g e st).2)) ∧
    (∀ (t : Eff V) (st' : St V), Known g st' →
      (runTd g t st').effDeps = st'.effDeps ∧ (runTd g t st').ds.deps = st'.ds.deps ∧
      (runTd g t st').ds.rx = st'.ds.rx) := by
  refine ⟨fun P R p A B s v hf hp => ⟨_, reads_exact g Q hgr hrm h n k hf hp,
      seenIn_viewIs a _ P p A, fun i => ⟨?_, ?_, ?_, ?_⟩⟩,
    fun e => (teardown_outside_flush g hgr hrm h e).1.2, fun t st' hk => ?_⟩
  · exact seenIn_start _ _ p A i
  · exact fun w => seenIn_td a _ P p A i w
  · intro w hc hw
    rw [seenIn_eff _ _ p A i w hc hw]
    have hb := batch_hist st.src.val P ⟨a, [], []⟩
    simp only [List.nil_append] at hb
    exact congrArg (fun l => after st.src.val l i) hb
  · rintro ⟨q, hq, hc⟩
    -- the last commit of `P`
    clear hf
    suffices hl : ∀ (P : List (Phase V)) (b : Batch V), (∃ q ∈ P, Phase.isCommit q = true) →
        (P.foldl (Batch.next st.src.val) b).start = after st.src.val (P.foldl (Batch.next st.src.val) b).before from
      hl P _ ⟨q, hq, hc⟩
    intro P
    induction P with
    | nil => intro b h; obtain ⟨q, hq, _⟩ := h; cases hq
    | cons x P ih =>
      intro b h
      rw [List.foldl_cons]
      by_cases hP : ∃ q ∈ P, Phase.isCommit q = true
      · exact ih _ hP
      · have hP' : ∀ q ∈ P, Phase.isCommit q = false := fun q hq => by
          cases hc : Phase.isCommit q with
          | false => rfl
          | true => exact absurd ⟨q, hq, hc⟩ hP
        rw [foldl_trav _ P _ hP']
        obtain ⟨q, hq, hc⟩ := h
        rcases List.mem_cons.mp hq with rfl | hq
        · cases q with
          | trav _ => cases hc
          | commit _ => rfl
        · rw [hP' q hq] at hc; cases hc
  · rw [← runTdA_eq g hgr hrm t st' hk]
    obtain ⟨a1, a2, a3, _⟩ := runTdA_records_nothing g t st'
    exact ⟨a1, a2, a3⟩

/-! ### Effects destroyed by effect functions -/

omit h in
/-- The effect functions of the machine cannot destroy an effect, but the view does not depend on who
  does it (reactivity.effect.teardown-previous-values, "is destroyed by the flush"): at every state of a
  traversal (`TH`: history `l` since the batch started with the values `a`), the teardowns of an effect
  that is destroyed there (sec-destroyeffect) read what `seenBefore` says. -/
theorem destroyed_in_traversal {st : St V} {a c : Nat → V} {l : List (HE V)} (ht : TH a c l st) (hk : Known g st)
    (e : Nat) : ReadsAs g (fun A => seenBefore a (l ++ A)) (vals g (destroyS g e st).2) :=
  (Pkg05DerivedEffects06.trav_reads g ht ((destroyS_srun g _ e st rfl).hrun g hgr hrm hk).1).2

omit h in
/-- The same while the user effects of a batch run (step 9 of sec-processbatch): `h1` is the history
  since they started. -/
theorem destroyed_in_commit {st st1 : St V} {a c : Nat → V} {l : List (HE V)} {h1 : List (HS V)}
    (ht : TH a c l st) (hk : Known g st) (hr : SRun g (TView.commitStart st) h1 st1) (e : Nat) :
    ReadsAs g (fun A => seenDuring a (after c l) l (vals g h1 ++ A)) (vals g (destroyS g e st1).2) := by
  have h2 := (SRun.append g hr (destroyS_srun g _ e st1 rfl)).hrun g hgr hrm (commitStart_known g hk)
  intro A s v B e2
  refine (Pkg05DerivedEffects06.commit_reads g ht h2.1).2 (vals g h1 ++ A) s v B ?_
  rw [vals_append, e2, List.append_assoc]

end

end SvelteReactivity.Pkg07Reactivity02
