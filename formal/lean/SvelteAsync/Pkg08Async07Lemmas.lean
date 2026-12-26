/-
  Annex D.9 (SvelteAsync), work package 08-async-07: lemmas on the lookup of runs, on evaluations, and on the
  validation of one batch (sec-async-batch-view).
-/
import SvelteAsync.Pkg08Async07Walk

namespace SvelteAsync.Full.Pkg08Async07

set_option linter.unusedSectionVars false

open SvelteReactivity (Sig)
open SvelteAsync (W srcVal)

variable {V : Type}

/-! ## Evaluations -/

section
variable [DecidableEq V]

/-- An evaluation that read the values of `o'` gives what an evaluation with `o'` gives
  (sec-async-dependency-tracking). -/
theorem run_det {o o' : Rd → V} : ∀ {p : Prg V} {d : List (Rd × V)} {v : V}, p.run o = (d, v) → okD o' d = true →
    p.run o' = (d, v) := by
  intro p
  induction p with
  | pure w => intro d v h _; exact h
  | read k c ih =>
    intro d v h hd
    simp only [Prg.run, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← h1] at hd
    simp only [okD, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hd
    have := ih (o k) (d := ((c (o k)).run o).1) (v := v) (by rw [← h2]) hd.2
    simp only [Prg.run, hd.1, this, h1]

/-- An evaluation with `o` read the values of `o`. (sec-async-dependency-tracking) -/
theorem run_ok {o : Rd → V} : ∀ {p : Prg V}, okD o (p.run o).1 = true := by
  intro p
  induction p with
  | pure w => rfl
  | read k c ih => simp only [okD, Prg.run, List.all_cons, decide_true, Bool.true_and]; exact ih _

end

/-! ## Lookup -/

section
variable [DecidableEq V]

theorem look_some {rs : List (Run V)} {p : Path V} {r : Run V} (h : look rs p = some r) : r ∈ rs ∧ r.inst.path = p :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem look_none {rs : List (Run V)} {p : Path V} : look rs p = none ↔ ∀ r ∈ rs, r.inst.path ≠ p := by
  simp [look, List.find?_eq_none]

theorem look_append {a b : List (Run V)} {p : Path V} : look (a ++ b) p = (look a p).or (look b p) := List.find?_append

theorem look_of_mem {rs : List (Run V)} {r : Run V} (h : r ∈ rs) : ∃ r', look rs r.inst.path = some r' := by
  cases hl : look rs r.inst.path with
  | some r' => exact ⟨r', rfl⟩
  | none => exact absurd rfl (look_none.1 hl r h)

theorem look_map {rs : List (Run V)} {p : Path V} {f : Run V → Run V} (hf : ∀ r, (f r).inst = r.inst) :
    look (rs.map f) p = (look rs p).map f := by
  simp only [look, List.find?_map]
  congr 2
  funext r
  simp [hf]

/-- Removing runs at other places does not change the lookup. (sec-async-terms) -/
theorem look_filter {rs : List (Run V)} {p : Path V} {f : Run V → Bool} (hf : ∀ r ∈ rs, r.inst.path = p → f r = true) :
    look (rs.filter f) p = look rs p := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have ih := ih (fun r' hr' => hf r' (List.mem_cons_of_mem _ hr'))
    by_cases hp : r.inst.path = p
    · simp [look, hf r List.mem_cons_self hp, hp]
    · by_cases hfr : f r = true
      · simp only [look, List.filter_cons, hfr, ite_true, List.find?_cons, decide_eq_false hp]
        exact ih
      · simp only [look, List.filter_cons, ite_eq_right hfr, List.find?_cons, decide_eq_false hp]
        exact ih

/-- The run at the place of `i` in a list that has at most one run for each instance of `l`. (sec-async-terms) -/
theorem look_filterMap {l : List (Inst V)} {f : Inst V → Option (Run V)} {i : Inst V}
    (hf : ∀ j r, f j = some r → r.inst.path = j.path) (hl : ∀ j ∈ l, j.path = i.path → j = i) (hi : i ∈ l) :
    look (l.filterMap f) i.path = f i := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    by_cases hj : j.path = i.path
    · have := hl j List.mem_cons_self hj; subst this
      cases hfj : f j with
      | some r => simp [look, hfj, hf j r hfj]
      | none =>
        rw [List.filterMap_cons, hfj]
        rw [look_none]
        intro r hr
        obtain ⟨j', hj', hr'⟩ := List.mem_filterMap.1 hr
        intro hp
        have : j' = j := hl j' (List.mem_cons_of_mem _ hj') (by rw [← hp, hf j' r hr'])
        subst this; rw [hfj] at hr'; cases hr'
    · have hi : i ∈ l := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd (by rw [h]) hj
        · exact h
      have ih := ih (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj')) hi
      cases hfj : f j with
      | some r =>
        rw [List.filterMap_cons, hfj]
        simp only [look, List.find?_cons, hf j r hfj, decide_eq_false hj]
        exact ih
      | none => rw [List.filterMap_cons, hfj]; exact ih

theorem setOut_inst (x : RId V) (o : Out V) (r : Run V) : (setOut x o r).inst = r.inst := by
  simp only [setOut]; split <;> rfl

theorem setOut_rid (x : RId V) (o : Out V) (r : Run V) : (setOut x o r).rid = r.rid := by
  simp only [setOut]; split <;> rfl

theorem setOut_deps (x : RId V) (o : Out V) (r : Run V) : (setOut x o r).deps = r.deps := by
  simp only [setOut]; split <;> rfl

theorem setOut_req (x : RId V) (o : Out V) (r : Run V) : (setOut x o r).req = r.req := by
  simp only [setOut]; split <;> rfl

theorem setOut_some {x : RId V} {o : Out V} {r : Run V} (h : r.out.isSome) : (setOut x o r).out.isSome := by
  simp only [setOut]; split
  · rfl
  · exact h

theorem hasRid_iff {rs : List (Run V)} {x : RId V} : hasRid rs x = true ↔ ∃ r ∈ rs, r.rid = x := by simp [hasRid]

theorem mem_lost {old new : List (Run V)} {x : RId V} :
    x ∈ lost old new ↔ ∃ r ∈ old, r.inst.sig = true ∧ hasRid new r.rid = false ∧ r.rid = x := by
  simp only [lost, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨r, ⟨a, b, c⟩, d⟩ => ⟨r, a, b, c, d⟩, fun ⟨r, a, b, c, d⟩ => ⟨r, ⟨a, b, c⟩, d⟩⟩

theorem mem_fresh {old new : List (Run V)} {r : Run V} : r ∈ fresh old new ↔ r ∈ new ∧ hasRid old r.rid = false := by
  simp [fresh]

end

section
variable [DecidableEq V] [Inhabited V]

/-! ## The runs of a batch after its validation -/

/-- A well-formed run: it is a run of an async expression of the template, at its own place, and an evaluation of its
  request read `deps` and gave `req` (sec-createasyncexpression). -/
def RW (A : App V) (r : Run V) : Prop :=
  (∃ σ, Selected A σ r.inst) ∧ r.inst.isAsync = true ∧ r.rid.path = r.inst.path ∧ ∃ o, r.inst.p.run o = (r.deps, r.req)

theorem RW.setOut {A : App V} {r : Run V} (h : RW A r) (x : RId V) (o : Out V) : RW A (setOut x o r) := by
  simpa only [RW, setOut_inst, setOut_rid, setOut_deps, setOut_req] using h

/-- A run at the place of an instance is a run of that part of the template. (sec-async-template-instantiation) -/
theorem RW.same {A : App V} {r : Run V} (h : RW A r) {σ : Sig → V} {i : Inst V} (hi : Selected A σ i)
    (hp : r.inst.path = i.path) : Same r.inst i := by
  obtain ⟨⟨σ', h⟩, _⟩ := h
  exact selected_same h hi hp

theorem Same.isAsync {i j : Inst V} (h : Same i j) : i.isAsync = j.isAsync := by simp only [Inst.isAsync, h.1]

theorem mkRun_rw {A : App V} {σ σ' : Sig → V} {i : Inst V} (hi : i ∈ asyncs A σ) (bid seq : Nat) : RW A (mkRun σ' bid seq i) :=
  ⟨⟨σ, (mem_asyncs.1 hi).1⟩, (mem_asyncs.1 hi).2, rfl, _, rfl⟩

theorem mkRun_ok (σ : Sig → V) (bid seq : Nat) (i : Inst V) : okR σ i (mkRun σ bid seq i) = true := run_ok

/-- A run that is kept for the instance `i` stays well-formed. (sec-async-batch-view) -/
theorem RW.move {A : App V} {r : Run V} (h : RW A r) {σ : Sig → V} {i : Inst V} (hi : i ∈ asyncs A σ)
    (hp : r.inst.path = i.path) : RW A { r with inst := i } := by
  have hs := h.same (mem_asyncs.1 hi).1 hp
  obtain ⟨_, _, h3, o, h4⟩ := h
  exact ⟨⟨σ, (mem_asyncs.1 hi).1⟩, (mem_asyncs.1 hi).2, by rw [← hp]; exact h3, o, by rw [← hs.2.2.1]; exact h4⟩

/-- What a valid run stands for: its request is the one that the current values give (async.expr.update). -/
theorem RW.req {A : App V} {r : Run V} (h : RW A r) {σ : Sig → V} (hr : okR σ r.inst r = true) :
    r.req = r.inst.p.eval (env σ r.inst.loc) := by
  obtain ⟨_, _, _, o, h4⟩ := h
  rw [Prg.eval, run_det h4 hr]

theorem pick_inst {σ : Sig → V} {old : Bool → Run V → Bool} {own base : List (Run V)} {bid seq : Nat} {i : Inst V} {r : Run V}
    (h : pick σ old own base bid seq i = some r) : r.inst = i := by
  simp only [pick] at h
  split at h
  · split at h <;> (cases h; rfl)
  · split at h
    · split at h
      · cases h
      · cases h; rfl
    · cases h; rfl

/-- What a validation leaves for the instance `i`: a run of the batch that was valid already, or a new one.
  (sec-async-batch-view) -/
theorem pick_cases {σ : Sig → V} {old : Bool → Run V → Bool} {own base : List (Run V)} {bid seq : Nat} {i : Inst V} {r : Run V}
    (h : pick σ old own base bid seq i = some r) :
    r = mkRun σ bid seq i ∨ ∃ r0 ∈ own, r0.inst.path = i.path ∧ okR σ i r0 = true ∧ r = { r0 with inst := i } := by
  simp only [pick] at h
  split at h
  · rename_i r0 hr0
    split at h
    · rename_i hok
      exact .inr ⟨r0, (look_some hr0).1, (look_some hr0).2, (Bool.and_eq_true_iff.1 hok).1, (Option.some.inj h).symm⟩
    · exact .inl (Option.some.inj h).symm
  · split at h
    · split at h
      · cases h
      · exact .inl (Option.some.inj h).symm
    · exact .inl (Option.some.inj h).symm

/-- When a validation keeps a run of the batch, it is valid and has not been superseded. (sec-async-await-block) -/
theorem pick_kept {σ : Sig → V} {old : Bool → Run V → Bool} {own base : List (Run V)} {bid seq : Nat} {i : Inst V} {r : Run V}
    (h : pick σ old own base bid seq i = some r) :
    r = mkRun σ bid seq i ∨ ∃ r0, look own i.path = some r0 ∧ old true r0 = false ∧ r = { r0 with inst := i } := by
  simp only [pick] at h
  split at h
  · rename_i r0 hr0
    split at h
    · rename_i hok
      exact .inr ⟨r0, hr0, by simpa using (Bool.and_eq_true_iff.1 hok).2, (Option.some.inj h).symm⟩
    · exact .inl (Option.some.inj h).symm
  · split at h
    · split at h
      · cases h
      · exact .inl (Option.some.inj h).symm
    · exact .inl (Option.some.inj h).symm

/-- When a batch gets no run for an instance, its view includes one, which has not been superseded.
  (sec-async-await-block) -/
theorem pick_none {σ : Sig → V} {old : Bool → Run V → Bool} {own base : List (Run V)} {bid seq : Nat} {i : Inst V}
    (h : pick σ old own base bid seq i = none) : ∃ r0, look base i.path = some r0 ∧ old false r0 = false := by
  simp only [pick] at h
  split at h
  · split at h <;> cases h
  · split at h
    · rename_i r0 hr0
      split at h
      · rename_i hok
        exact ⟨r0, hr0, by simpa using (Bool.and_eq_true_iff.1 hok).2⟩
      · cases h
    · cases h

theorem pick_ok {σ : Sig → V} {old : Bool → Run V → Bool} {own base : List (Run V)} {bid seq : Nat} {i : Inst V} {r : Run V}
    (h : pick σ old own base bid seq i = some r) : okR σ i r = true := by
  rcases pick_cases h with h | ⟨r0, _, _, h1, h2⟩
  · rw [h]; exact mkRun_ok _ _ _ _
  · rw [h2]; exact h1

/-- After the validation of a batch, its runs together with those that its view includes have a valid run for every async
  expression that exists in the view (async.batch.view, async.batch.new-content). -/
theorem valRuns_all {A : App V} {σ : Sig → V} {old : Bool → Run V → Bool} {own base : List (Run V)} {bid seq : Nat} {i : Inst V} (hi : i ∈ asyncs A σ) :
    ∃ r, look ((asyncs A σ).filterMap (pick σ old own base bid seq) ++ base) i.path = some r ∧ okR σ i r = true := by
  have hl : look ((asyncs A σ).filterMap (pick σ old own base bid seq)) i.path = pick σ old own base bid seq i :=
    look_filterMap (fun j r h => by rw [pick_inst h])
      (fun j hj hp => selected_eq (mem_asyncs.1 hj).1 (mem_asyncs.1 hi).1 hp) hi
  rw [look_append, hl]
  cases hp : pick σ old own base bid seq i with
  | some r => exact ⟨r, rfl, pick_ok hp⟩
  | none =>
    simp only [pick] at hp
    split at hp
    · split at hp <;> cases hp
    · split at hp
      · rename_i r hr
        split at hp
        · rename_i hok; exact ⟨r, by simp [hr], (Bool.and_eq_true_iff.1 hok).1⟩
        · cases hp
      · cases hp

/-! ## Views -/

/-- Views depend only on the ids and the writes of the batches. (sec-async-batch-view) -/
theorem view_congr {A : App V} {s t : St V} {a b : Batch V} (h1 : s.done = t.done) (h2 : s.bs.map Batch.key = t.bs.map Batch.key)
    (h3 : a.key = b.key) : view A s a = view A t b := by simp only [view, h1, h2, h3]

theorem baseOf_congr {recs : List (Run V)} {acc : List (Batch V)} {a b : Batch V} (h : a.key = b.key) :
    baseOf recs acc a = baseOf recs acc b := by
  simp only [baseOf]
  congr 5
  funext x
  simp only [earlier, h]

theorem mem_baseOf {recs : List (Run V)} {acc : List (Batch V)} {b : Batch V} {r : Run V} :
    r ∈ baseOf recs acc b ↔ (∃ a ∈ acc, earlier b a = true ∧ r ∈ a.runs) ∨ r ∈ recs := by
  simp only [baseOf, List.mem_append, List.mem_flatten, List.mem_map, List.mem_reverse, List.mem_filter]
  constructor
  · rintro (⟨_, ⟨a, ⟨h1, h2⟩, rfl⟩, h3⟩ | h)
    · exact .inl ⟨a, h1, h2, h3⟩
    · exact .inr h
  · rintro (⟨a, h1, h2, h3⟩ | h)
    · exact .inl ⟨_, ⟨a, ⟨h1, h2⟩, rfl⟩, h3⟩
    · exact .inr h

theorem nearest_none {bs : List (Batch V)} {c : Batch V} (h : nearest bs c = none) : ∀ a ∈ bs, earlier c a = false := by
  intro a ha
  rw [nearest, List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at h
  exact Bool.eq_false_iff.2 (h a ha)

/-- The view of a batch that includes no other batch has its writes over the committed ones (sec-async-batch-view). -/
theorem view_nearest {A : App V} {st : St V} {c : Batch V} (h : nearest st.bs c = none) :
    view A st c = sg A (c.ws ++ st.done) := by
  have hf : (st.bs.map Batch.key).filter (incl c.key) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
    exact Bool.eq_false_iff.1 (nearest_none h a ha)
  simp only [view, viewK, hf, List.map_nil, List.flatten_nil, List.append_nil]
  rfl

theorem base_nearest {recs : List (Run V)} {acc bs : List (Batch V)} {c : Batch V} (h : nearest bs c = none)
    (hs : ∀ a ∈ acc, a ∈ bs) : baseOf recs acc c = recs := by
  have hf : acc.filter (earlier c) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    exact Bool.eq_false_iff.1 (nearest_none h a (hs a ha))
  simp [baseOf, hf]

/-! ## The validation of all the batches -/

/-- What the validation of a list of batches gives (sec-commitbatch, steps 1 and 9.b): every batch keeps its id and its
  writes, and gets the runs `valRuns` for a list `acc` of batches among the validated ones; the runs that are not in
  the batch before start, and the signals of the runs that are not in it any more are aborted. -/
theorem valL_spec {A : App V} {st : St V} : ∀ (bs acc : List (Batch V)),
    (valL A st acc bs).1.map Batch.key = acc.map Batch.key ++ bs.map Batch.key ∧
    (∀ a ∈ acc, a ∈ (valL A st acc bs).1) ∧
    (∀ b' ∈ (valL A st acc bs).1, b' ∈ acc ∨ ∃ b ∈ bs, ∃ acc', (∀ a ∈ acc', a ∈ (valL A st acc bs).1) ∧
      b' = { b with runs := valRuns A st acc' b } ∧ ∀ r ∈ fresh b.runs (valRuns A st acc' b), r ∈ (valL A st acc bs).2.1) ∧
    (∀ b ∈ bs, ∃ acc', { b with runs := valRuns A st acc' b } ∈ (valL A st acc bs).1 ∧
      (∀ r ∈ fresh b.runs (valRuns A st acc' b), r ∈ (valL A st acc bs).2.1) ∧
      (∀ x ∈ lost b.runs (valRuns A st acc' b), x ∈ (valL A st acc bs).2.2)) ∧
    (∀ r ∈ (valL A st acc bs).2.1, ∃ b ∈ bs, ∃ acc', { b with runs := valRuns A st acc' b } ∈ (valL A st acc bs).1 ∧
      r ∈ fresh b.runs (valRuns A st acc' b)) := by
  intro bs
  induction bs with
  | nil =>
    intro acc
    refine ⟨by simp [valL], fun a h => h, fun b h => .inl h, fun b h => (by cases h), fun r h => (by cases h)⟩
  | cons b bs ih =>
    intro acc
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (acc ++ [{ b with runs := valRuns A st acc b }])
    simp only [valL]
    have hb : { b with runs := valRuns A st acc b } ∈ (valL A st (acc ++ [{ b with runs := valRuns A st acc b }]) bs).1 :=
      h2 _ (by simp)
    refine ⟨by rw [h1]; simp [Batch.key], fun a ha => h2 a (by simp [ha]), ?_, ?_, ?_⟩
    · intro b' hb'
      rcases h3 b' hb' with h | ⟨b0, hb0, acc', h, h', h''⟩
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · exact .inr ⟨b, List.mem_cons_self, acc, fun a ha => h2 a (by simp [ha]), List.mem_singleton.1 h,
            fun r hr => List.mem_append_left _ hr⟩
      · exact .inr ⟨b0, List.mem_cons_of_mem _ hb0, acc', h, h', fun r hr => List.mem_append_right _ (h'' r hr)⟩
    · intro b0 hb0
      rcases List.mem_cons.1 hb0 with rfl | hb0
      · exact ⟨acc, hb, fun r hr => List.mem_append_left _ hr, fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)⟩
      · obtain ⟨acc', q1, q2, q3⟩ := h4 b0 hb0
        exact ⟨acc', q1, fun r hr => List.mem_append_right _ (q2 r hr), fun x hx => List.mem_append_right _ (q3 x hx)⟩
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact ⟨b, List.mem_cons_self, acc, hb, hr⟩
      · obtain ⟨b0, hb0, acc', q⟩ := h5 r hr
        exact ⟨b0, List.mem_cons_of_mem _ hb0, acc', q⟩

theorem valL_length {A : App V} {st : St V} (acc bs : List (Batch V)) : (valL A st acc bs).1.length = acc.length + bs.length := by
  have := congrArg List.length (valL_spec (A := A) (st := st) bs acc).1
  simpa using this

/-! ## Boundaries that show their content -/

/-- A list of boundaries in which every boundary comes after the one that encloses it, given that those of `S` come
  before. (sec-createboundarycontent) -/
def Ord : List (Path V) → List (Inst V) → Prop
  | _, [] => True
  | S, u :: us => (u.path = [] ∨ u.unit ∈ S) ∧ Ord (u.path :: S) us

theorem Ord.mono : ∀ {us : List (Inst V)} {S S' : List (Path V)}, (∀ p ∈ S, p ∈ S') → Ord S us → Ord S' us := by
  intro us
  induction us with
  | nil => intros; trivial
  | cons u us ih =>
    intro S S' h ho
    refine ⟨ho.1.imp id (h _), ih (fun p hp => ?_) ho.2⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h p hp)

theorem Ord.append : ∀ {us vs : List (Inst V)} {S : List (Path V)}, Ord S us → Ord S vs → Ord S (us ++ vs) := by
  intro us
  induction us with
  | nil => intro vs S _ h; exact h
  | cons u us ih => intro vs S h h'; exact ⟨h.1, ih h.2 (h'.mono fun p hp => List.mem_cons_of_mem _ hp)⟩

theorem ord_walk {A : App V} {σ : Sig → V} {t : T V} : ∀ {c : Ctx V} {S : List (Path V)}, c.unit ∈ S →
    Ord S ((walk A σ t c).filter (fun i => i.kind == .unit)) := by
  induction t with
  | nil | tag _ | cnt => intros; trivial
  | aexp _ _ _ | awb _ _ _ | eff _ _ => intro c S _; simp only [walk]; trivial
  | el t ih => intro c S h; exact ih (c := c.push .inn) h
  | seq a b iha ihb =>
    intro c S h
    rw [walk, List.filter_append]
    exact (iha (c := c.push .l) h).append (ihb (c := c.push .r) h)
  | ifb p t e iht ihe =>
    intro c S h
    simp only [walk]
    split
    · exact iht (c := c.push .tt) h
    · exact ihe (c := c.push .ff) h
  | each p k t e iht ihe =>
    intro c S h
    simp only [walk]
    split
    · exact ihe (c := c.push .els) h
    · rename_i v vs _
      generalize (v :: vs).zipIdx = l
      induction l with
      | nil => trivial
      | cons x l ihl =>
        rw [List.flatMap_cons, List.filter_append]
        exact (iht (c := c.item k x.1 x.2) h).append ihl
  | bnd s t ih =>
    intro c S h
    rw [walk, List.filter_append]
    cases s with
    | false => exact ih (c := c.bnd false) h
    | true => exact ⟨.inr h, ih (c := c.bnd true) List.mem_cons_self⟩

theorem revealL_mono {recs : List (Run V)} : ∀ {us : List (Inst V)} {rev : List (Path V)},
    ∃ l, revealL recs us rev = rev ++ l ∧ ∀ p ∈ l, ∃ u ∈ us, u.path = p := by
  intro us
  induction us with
  | nil => intro rev; exact ⟨[], by simp [revealL], by simp⟩
  | cons u us ih =>
    intro rev
    simp only [revealL]
    split
    · obtain ⟨l, h, h'⟩ := ih (rev := rev ++ [u.path])
      refine ⟨u.path :: l, by rw [h]; simp, ?_⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨u, List.mem_cons_self, rfl⟩
      · obtain ⟨v, hv, e⟩ := h' p hp; exact ⟨v, List.mem_cons_of_mem _ hv, e⟩
    · obtain ⟨l, h, h'⟩ := ih (rev := rev)
      refine ⟨l, h, ?_⟩
      intro p hp
      obtain ⟨v, hv, e⟩ := h' p hp; exact ⟨v, List.mem_cons_of_mem _ hv, e⟩

theorem shows_iff {recs : List (Run V)} {rev : List (Path V)} {u : Inst V} :
    shows recs rev u = true ↔ u.path ∉ rev ∧ (u.path = [] ∨ u.unit ∈ rev) ∧ ownDone recs u.path = true := by
  simp [shows, and_assoc]

/-- A property of the shown boundaries that every boundary that starts to show keeps. (sec-createboundarycontent) -/
theorem revealL_ind {recs : List (Run V)} {P : List (Path V) → Prop} : ∀ {us : List (Inst V)} {rev : List (Path V)},
    (∀ u ∈ us, ∀ rev, P rev → shows recs rev u = true → P (rev ++ [u.path])) → P rev → P (revealL recs us rev) := by
  intro us
  induction us with
  | nil => intro rev _ h; exact h
  | cons u us ih =>
    intro rev h hP
    simp only [revealL]
    have h' := fun v hv => h v (List.mem_cons_of_mem _ hv)
    split
    · rename_i hs; exact ih h' (h u List.mem_cons_self rev hP hs)
    · exact ih h' hP

/-- After `revealL` no boundary is left that could show its content (sec-createboundarycontent, step 5). -/
theorem revealL_done {recs : List (Run V)} : ∀ {us P : List (Inst V)} {rev : List (Path V)},
    (∀ u ∈ P, shows recs rev u = false) → (∀ u ∈ P, u.path = [] ∨ u.unit ∈ P.map (·.path)) → Ord (P.map (·.path)) us →
    (∀ u ∈ P ++ us, ∀ v ∈ P ++ us, u.path = v.path → u = v) → ∀ u ∈ P ++ us, shows recs (revealL recs us rev) u = false := by
  intro us
  induction us with
  | nil => intro P rev h _ _ _ u hu; exact h u (by simpa using hu)
  | cons w us ih =>
    intro P rev h1 h2 h3 h4 u hu
    simp only [revealL]
    have hmem : ∀ v, v ∈ (w :: P) ++ us ↔ v ∈ P ++ w :: us := by
      intro v; simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro ((h | h) | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]
    refine ih (P := w :: P) ?_ ?_ h3.2 ?_ u ((hmem u).2 hu)
    · intro v hv
      split
      · rename_i hs
        rw [shows_iff] at hs
        rcases List.mem_cons.1 hv with rfl | hv
        · rw [Bool.eq_false_iff, ne_eq, shows_iff]; simp
        · have hv' := h1 v hv
          rw [Bool.eq_false_iff, ne_eq, shows_iff] at hv' ⊢
          rintro ⟨q1, q2, q3⟩
          simp only [List.mem_append, List.mem_singleton, not_or] at q1 q2
          apply hv'
          refine ⟨q1.1, ?_, q3⟩
          rcases q2 with q2 | q2 | q2
          · exact .inl q2
          · exact .inr q2
          · rcases h2 v hv with q | q
            · exact .inl q
            · obtain ⟨z, hz, hz'⟩ := List.mem_map.1 q
              have hzw : z = w := h4 z (by simp [hz]) w (by simp) (by rw [hz', q2])
              subst hzw
              have := h1 z hz
              rw [Bool.eq_false_iff, ne_eq, shows_iff] at this
              exact absurd hs this
      · rename_i hs
        rcases List.mem_cons.1 hv with rfl | hv
        · exact Bool.eq_false_iff.2 hs
        · exact h1 v hv
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · rcases h3.1 with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rcases h2 v hv with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
    · intro a ha b hb
      exact h4 a ((hmem a).1 ha) b ((hmem b).1 hb)

end

end SvelteAsync.Full.Pkg08Async07
