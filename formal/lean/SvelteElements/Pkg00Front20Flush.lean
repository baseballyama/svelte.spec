/-
  Annex D.12 (SvelteElements), package "00-front-20": which reactive statements of a component run in a
  flush of the machine of `Pkg91AnnexBLegacy04` (sec-legacy-reactive-client).

  * `marks_fire`: an event marks dirty every statement that depends on a binding that it invalidated.
  * `flush_runs`: from such a state, a flush runs exactly the statements of which the event or the flush
    invalidated a dependency, in the order of OrderReactiveStatements, on the final values.

  `SvelteLegacy.flush_spec` and `flush_spec2` are the corresponding theorems for any machine of
  statements. They assume that no binding is assigned by two statements; here only a binding that a
  statement both reads and assigns must have no other writer (`Comp.UniqueAssigns`).

  See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy04Reqs

namespace SvelteElements.Pkg00Front20

open SvelteLegacy
open SvelteLegacy.Pkg91AnnexBLegacy04
open SvelteLegacy.Pkg91AnnexBLegacy05 (Val Heap Bind VV veq O)

variable {g : Cfg}

/-! ## What an event marks -/

/-- Between `st` and `st'` no mark is lost, and every statement of the component that depends on a
    binding invalidated in between is marked dirty (sec-markreactions). -/
structure Marks (g : Cfg) (st st' : HState) : Prop where
  le : ∀ n, (st.rs.env n).2 ≤ (st'.rs.env n).2
  keep : ∀ r, st.rs.dirty r = true → st'.rs.dirty r = true
  hit : ∀ r ∈ g.c.order, ∀ n ∈ r.deps, (st.rs.env n).2 < (st'.rs.env n).2 → st'.rs.dirty r = true

theorem Marks.same {st st' : HState} (h : st'.rs = st.rs) : Marks g st st' where
  le n := by rw [h]; exact Nat.le_refl _
  keep r hr := by rw [h]; exact hr
  hit r _ n _ hn := by rw [h] at hn; exact absurd hn (Nat.lt_irrefl _)

theorem Marks.trans {st st1 st2 : HState} (h1 : Marks g st st1) (h2 : Marks g st1 st2) :
    Marks g st st2 where
  le n := Nat.le_trans (h1.le n) (h2.le n)
  keep r hr := h2.keep r (h1.keep r hr)
  hit r hr n hn hlt := by
    by_cases h : (st.rs.env n).2 < (st1.rs.env n).2
    · exact h2.keep r (h1.hit r hr n hn h)
    · exact h2.hit r hr n hn (Nat.lt_of_le_of_lt (Nat.le_of_not_lt h) hlt)

/-- What precedes the change does not touch the bindings. -/
theorem Marks.after {st st1 st' : HState} (h2 : Marks g st1 st') (h : st1.rs = st.rs) : Marks g st st' :=
  (Marks.same h).trans h2

theorem marks_store (st : HState) (n : String) (v : Val) : Marks g st (g.store st n v) := by
  refine ⟨(core_store st n v).le, ?_, ?_⟩
  · intro r hr
    unfold Cfg.store
    split
    · exact write_dirty_mono _ _ _ _ _ hr
    · exact hr
  · intro r hr m hm hlt
    have hmn : m = n := (core_store st n v).only m (Nat.ne_of_lt hlt)
    subst hmn
    rw [store_env] at hlt
    unfold Cfg.store
    cases hrc : g.c.reactive m
    · simp [hrc] at hlt
    · simp only [hrc, ↓reduceIte] at hlt ⊢
      unfold write
      split
      · rename_i he
        simp only [veq, beq_iff_eq] at he
        omega
      · simp [hr, hm]

theorem marks_invalidate (st : HState) (n : String) : Marks g st (g.invalidate st n) := by
  unfold Cfg.invalidate
  split
  · exact marks_store st n _
  · exact .same rfl

theorem marks_foldB (fs : List RFrame) : ∀ (L : List Bind) (st : HState),
    Marks g st (L.foldl (g.invalidateB fs) st)
  | [], _ => .same rfl
  | .inst n :: L, st => (marks_invalidate st n).trans (marks_foldB fs L _)
  | .ctx _ _ :: L, _ => (marks_foldB fs L _).after rfl

theorem marks_mutation (fs : List RFrame) (st : HState) (b : Bind) (sc : List SFrame) :
    Marks g st (g.afterMutation fs st b sc) := by
  unfold Cfg.afterMutation
  dsimp only
  rw [invalidate_fold_eq fs]
  refine Marks.trans ?_ (marks_foldB fs _ _)
  cases b with
  | inst n => exact marks_invalidate st n
  | ctx p x => exact marks_foldB fs _ st

theorem marks_execOp (callee : Nat → Val → HState → HState)
    (hc : ∀ i v st, Marks g st (callee i v st)) (fs : List RFrame) (st : HState) (o : Op) :
    Marks g st (g.execOp callee fs st o) := by
  unfold Cfg.execOp
  split
  · exact .same rfl
  cases o with
  | assign r ks e =>
    dsimp only
    split
    · exact .same rfl
    · split
      · exact .same rfl
      · split
        · exact .same rfl
        · split
          · exact .same rfl
          · exact (marks_foldB fs _ _).after rfl
      · split
        · exact .same rfl
        · exact (marks_store _ _ _).after rfl
      · split
        · exact .same rfl
        · split
          · exact .same rfl
          · split
            · exact .same rfl
            · exact (marks_mutation fs _ _ _).after rfl
            · exact (marks_mutation fs _ _ _).after rfl
  | method r ks m =>
    dsimp only
    split
    · split <;> exact .same rfl
    · exact .same rfl
  | call f a =>
    dsimp only
    split
    · exact (hc _ _ st).trans (.same rfl)
    · exact .same rfl

theorem marks_foldOps (callee : Nat → Val → HState → HState)
    (hc : ∀ i v st, Marks g st (callee i v st)) (fs : List RFrame) : ∀ (ops : List Op)
    (st : HState), Marks g st (ops.foldl (g.execOp callee fs) st)
  | [], _ => .same rfl
  | o :: ops, st => (marks_execOp callee hc fs st o).trans (marks_foldOps callee hc fs ops _)

theorem marks_callProc : ∀ (k i : Nat) (v : Val) (st : HState), Marks g st (g.callProc k i v st)
  | 0, _, _, _ => .same rfl
  | k + 1, i, v, st => by
    simp only [Cfg.callProc]
    split
    · exact (marks_foldOps _ (marks_callProc k) [] _ _).after rfl
    · exact .same rfl
    · exact .same rfl

/-- **An event marks every statement that depends on a binding that it invalidated**
    (legacy.reactive.rerun, sec-markreactions), however the handler reaches the assignment. -/
theorem marks_fire (m : MState) (ev : Event) : Marks g m.start (g.fire m ev) := by
  unfold Cfg.fire
  cases ev with
  | click k =>
    dsimp only
    split
    · exact marks_foldOps _ (marks_callProc depth) _ _ m.start
    · exact .same rfl
  | prop n v =>
    dsimp only
    split
    · exact (marks_store _ _ _).after rfl
    · exact .same rfl

/-! ## One run of a statement -/

/-- The body of a statement writes only the bindings that it assigns. -/
theorem body_writes (h : Heap) : ∀ r ∈ g.c.rstmts, ∀ env w, w ∈ g.body h r env → w.1 ∈ r.assigns := by
  intro r hr env w hw
  simp only [Comp.rstmts, List.mem_map, Prod.exists] at hr
  obtain ⟨s, i, hs, rfl⟩ := hr
  have hi := (List.mem_zipIdx_iff_getElem?.mp hs)
  simp only at hi
  simp only [Cfg.body, SvelteLegacy.stmtOf, hi] at hw ⊢
  cases s <;> simp_all [Stmt.reactiveRefs, SvelteLegacy.dedup]

/-- The body writes nothing, or one later state of a source. -/
theorem body_form (h : Heap) (r : RStmt) (env : String → VV) :
    g.body h r env = [] ∨ ∃ x v, g.body h r env = [(x, v)] ∧ Later (env x) v := by
  unfold Cfg.body
  split
  · exact .inr ⟨_, _, rfl, later_jsSet _ _⟩
  · exact .inr ⟨_, _, rfl, later_jsSet _ _⟩
  · exact .inl rfl

theorem runEffect_later (h : Heap) (r : RStmt) (st : RState VV) (hd : st.dirty r = true)
    (n : String) : (st.env n).2 ≤ ((runEffect veq g.c.order (g.body h) r st).env n).2 := by
  have := (stepR_later (g := g) h st r n).le
  simpa only [stepR, hd, ↓reduceIte] using this

/-- A run of `r` marks exactly the statements that depend on a binding that it invalidated. -/
theorem runEffect_dirty (h : Heap) (r : RStmt) (st : RState VV) (hr : st.ran r = false) (x : RStmt) :
    (runEffect veq g.c.order (g.body h) r st).dirty x = true ↔
      (x ≠ r ∧ st.dirty x = true) ∨ (x ∈ g.c.order ∧ ∃ d ∈ x.deps,
        (st.env d).2 < ((runEffect veq g.c.order (g.body h) r st).env d).2) := by
  simp only [runEffect, hr, Bool.false_eq_true, ↓reduceIte]
  rcases body_form (g := g) h r st.env with hb | ⟨y, v, hb, hl⟩
  · rw [hb]
    simp only [List.foldl_nil, Nat.lt_irrefl, and_false, exists_const, or_false]
    by_cases hx : x = r <;> simp [hx]
  · rw [hb]
    simp only [List.foldl_cons, List.foldl_nil, write]
    by_cases he : veq v (st.env y) = true
    · simp only [he, ↓reduceIte, Nat.lt_irrefl, and_false, exists_const, or_false]
      by_cases hx : x = r <;> simp [hx]
    · have hlt : (st.env y).2 < v.2 := by
        rcases hl with hl | hl
        · exact hl
        · subst hl; simp [veq] at he
      simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.contains_iff_mem]
      refine or_congr (by by_cases hx : x = r <;> simp [hx]) (and_congr_right fun _ => ?_)
      constructor
      · intro hd; exact ⟨y, hd, by simpa [upd] using hlt⟩
      · rintro ⟨d, hd, hlt'⟩
        by_cases hdy : d = y
        · exact hdy ▸ hd
        · simp [upd, hdy] at hlt'

/-! ## The first pass -/

/-- After the first pass visited `p`, with `q` still to be visited: `T` are the runs, on final values
    of their dependencies; a statement of which a dependency that it does not assign was invalidated
    since `st0`, or that was dirty in `st0`, has run or is still to be visited and dirty; and only
    statements that were dirty in `st0` or of which a dependency was invalidated ran or are dirty. -/
structure Visited (g : Cfg) (st0 : RState VV) (p q : List RStmt) (T : List (RStmt × (String → VV)))
    (st : RState VV) : Prop where
  trace : st.trace = st0.trace ++ T
  sub : (T.map Prod.fst).Sublist p
  ran : ∀ x, st.ran x = true ↔ x ∈ T.map Prod.fst
  fresh : ∀ e ∈ T, ∀ d ∈ e.1.deps, d ∉ e.1.assigns → e.2 d = st.env d
  wait : ∀ x, st.dirty x = true → x ∈ g.c.order ∧ (x ∈ q ∨ st.ran x = true)
  le : ∀ n, (st0.env n).2 ≤ (st.env n).2
  all : ∀ x ∈ g.c.order, (st0.dirty x = true ∨
      ∃ d ∈ x.deps, d ∉ x.assigns ∧ (st0.env d).2 < (st.env d).2) →
    x ∈ T.map Prod.fst ∨ (x ∈ q ∧ st.dirty x = true)
  only : ∀ x, (x ∈ T.map Prod.fst ∨ st.dirty x = true) →
    st0.dirty x = true ∨ ∃ d ∈ x.deps, (st0.env d).2 < (st.env d).2

theorem visit (ho : orderReactiveStatements g.c.rstmts = .ok g.c.order) (hu : g.c.UniqueAssigns)
    (h : Heap) {st0 : RState VV} {p q : List RStmt} {r : RStmt} {T : List (RStmt × (String → VV))}
    {st : RState VV} (he : g.c.order = p ++ r :: q) (hv : Visited g st0 p (r :: q) T st) :
    ∃ T', Visited g st0 (p ++ [r]) q T' (stepR veq g.c.order (g.body h) st r) := by
  have hg := (order_good ho).1
  have hmem := (order_perm ho).2
  have hro : r ∈ g.c.order := by rw [he]; simp
  have hrs : r ∈ g.c.rstmts := (hmem r).1 hro
  have hnd := he ▸ hg.nodup
  have hrp : r ∉ p := fun hp => (List.nodup_append.1 hnd).2.2 r hp r (by simp) rfl
  have hrq : r ∉ q := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hclosed : ∀ x ∈ p, ∀ s, Prereq g.c.rstmts x s → s ∈ p := hg.prefix_closed he
  have hranr : st.ran r = false := by
    cases hh : st.ran r with
    | false => rfl
    | true => exact absurd (hv.sub.subset ((hv.ran r).1 hh)) hrp
  unfold stepR
  split
  · rename_i hdr
    obtain ⟨h1, h2, h3, h4, _⟩ := runEffect_of_not_ran veq g.c.order (g.body h) r st hranr
    have hd := runEffect_dirty (g := g) h r st hranr
    have hl := runEffect_later (g := g) h r st hdr
    generalize runEffect veq g.c.order (g.body h) r st = st' at *
    have hframe : ∀ n, n ∉ r.assigns → st'.env n = st.env n := fun n hn =>
      h3 n (fun w hw hwn => hn (hwn ▸ body_writes h r hrs st.env w hw))
    -- a statement that depends on what `r` changed, and does not assign it, comes later
    have hlater : ∀ x ∈ g.c.order, ∀ d ∈ x.deps, d ∉ x.assigns → (st.env d).2 < (st'.env d).2 → x ∈ q := by
      intro x hxo d hdx hdna hlt
      have hda : d ∈ r.assigns := Decidable.byContradiction fun hn => by
        rw [hframe d hn] at hlt; exact Nat.lt_irrefl _ hlt
      have hpre : Prereq g.c.rstmts x r := ⟨d, hdx, hdna, hrs, hda⟩
      rw [he] at hxo
      rcases List.mem_append.mp hxo with hxp | hx
      · exact absurd (hclosed x hxp r hpre) hrp
      · rcases List.mem_cons.mp hx with rfl | hxq
        · exact absurd hda hdna
        · exact hxq
    have hmap : (T ++ [(r, st.env)]).map Prod.fst = T.map Prod.fst ++ [r] := by simp
    refine ⟨T ++ [(r, st.env)], ⟨by rw [h1, hv.trace, List.append_assoc], ?_, ?_, ?_, ?_,
      fun n => Nat.le_trans (hv.le n) (hl n), ?_, ?_⟩⟩
    · rw [hmap]; exact hv.sub.append (List.Sublist.refl _)
    · intro x
      rw [h2 x, hv.ran x, hmap, List.mem_append, List.mem_singleton, or_comm]
    · intro e he' d hd1 hna
      rcases List.mem_append.mp he' with he' | he'
      · have hdr' : d ∉ r.assigns := fun hda =>
          hrp (hclosed e.1 (hv.sub.subset (List.mem_map.2 ⟨e, he', rfl⟩)) r ⟨d, hd1, hna, hrs, hda⟩)
        rw [hframe d hdr', hv.fresh e he' d hd1 hna]
      · rw [List.mem_singleton] at he'; subst he'
        exact (hframe d hna).symm
    · intro x hx
      rcases (hd x).1 hx with ⟨hxr, hdx⟩ | ⟨hxo, d, hdx, hlt⟩
      · obtain ⟨hxo, hq | hr⟩ := hv.wait x hdx
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact absurd rfl hxr
          · exact ⟨hxo, .inl hq⟩
        · exact ⟨hxo, .inr ((h2 x).2 (.inr hr))⟩
      · refine ⟨hxo, ?_⟩
        by_cases hxa : d ∈ x.assigns
        · have hda : d ∈ r.assigns := Decidable.byContradiction fun hn => by
            rw [hframe d hn] at hlt; exact Nat.lt_irrefl _ hlt
          exact .inr ((h2 x).2 (.inl (hu x ((hmem x).1 hxo) r hrs d hdx hxa hda)))
        · exact .inl (hlater x hxo d hdx hxa hlt)
    · intro x hxo hx
      rw [hmap]
      by_cases hxr : x = r
      · exact .inl (by simp [hxr])
      have old : (st0.dirty x = true ∨ ∃ d ∈ x.deps, d ∉ x.assigns ∧ (st0.env d).2 < (st.env d).2) →
          x ∈ T.map Prod.fst ++ [r] ∨ (x ∈ q ∧ st'.dirty x = true) := by
        intro hx
        rcases hv.all x hxo hx with h | ⟨hq, hxd⟩
        · exact .inl (List.mem_append_left _ h)
        · exact .inr ⟨(List.mem_cons.mp hq).resolve_left hxr, h4 x hxr hxd⟩
      rcases hx with hx | ⟨d, hdx, hna, hlt⟩
      · exact old (.inl hx)
      · by_cases hlt1 : (st.env d).2 < (st'.env d).2
        · exact .inr ⟨hlater x hxo d hdx hna hlt1, (hd x).2 (.inr ⟨hxo, d, hdx, hlt1⟩)⟩
        · exact old (.inr ⟨d, hdx, hna, Nat.lt_of_lt_of_le hlt (Nat.le_of_not_lt hlt1)⟩)
    · intro x hx
      have old : (x ∈ T.map Prod.fst ∨ st.dirty x = true) →
          st0.dirty x = true ∨ ∃ d ∈ x.deps, (st0.env d).2 < (st'.env d).2 := fun hx =>
        (hv.only x hx).imp id fun ⟨d, hdx, hlt⟩ => ⟨d, hdx, Nat.lt_of_lt_of_le hlt (hl d)⟩
      rcases hx with hx | hx
      · rw [hmap] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact old (.inl hx)
        · rw [List.mem_singleton] at hx; subst hx; exact old (.inr hdr)
      · rcases (hd x).1 hx with ⟨_, hx⟩ | ⟨_, d, hdx, hlt⟩
        · exact old (.inr hx)
        · exact .inr ⟨d, hdx, Nat.lt_of_le_of_lt (hv.le d) hlt⟩
  · rename_i hdr
    refine ⟨T, ⟨hv.trace, hv.sub.trans (List.sublist_append_left _ _), hv.ran, hv.fresh, ?_, hv.le, ?_,
      hv.only⟩⟩
    · intro x hx
      obtain ⟨hxo, hq | hr⟩ := hv.wait x hx
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd hx hdr
        · exact ⟨hxo, .inl hq⟩
      · exact ⟨hxo, .inr hr⟩
    · intro x hxo hx
      rcases hv.all x hxo hx with h | ⟨hq, hxd⟩
      · exact .inl h
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd hxd hdr
        · exact .inr ⟨hq, hxd⟩

theorem visit_all (ho : orderReactiveStatements g.c.rstmts = .ok g.c.order) (hu : g.c.UniqueAssigns)
    (h : Heap) {st0 : RState VV} : ∀ (q p : List RStmt) (T : List (RStmt × (String → VV)))
    (st : RState VV), g.c.order = p ++ q → Visited g st0 p q T st →
      ∃ T', Visited g st0 g.c.order [] T' (q.foldl (stepR veq g.c.order (g.body h)) st)
  | [], p, T, st, he, hv => ⟨T, by rw [List.append_nil] at he; rw [he]; exact hv⟩
  | r :: q, p, T, st, he, hv => by
    obtain ⟨T1, h1⟩ := visit ho hu h he hv
    exact visit_all ho hu h q (p ++ [r]) T1 _ (by rw [he]; simp) h1

/-- **What a flush runs** (legacy.reactive.rerun, legacy.reactive.topological,
    legacy.reactive.once-per-flush), from a state `st` in which no statement has run. -/
theorem flush_runs (ho : orderReactiveStatements g.c.rstmts = .ok g.c.order) (hu : g.c.UniqueAssigns)
    (h : Heap) (st : RState VV) (hran : ∀ r, st.ran r = false)
    (hd : ∀ r, st.dirty r = true → r ∈ g.c.order) :
    ∃ T, (flush veq g.c.order (g.body h) st).trace = st.trace ++ T ∧
      (T.map Prod.fst).Sublist g.c.order ∧
      (∀ e ∈ T, ∀ d ∈ e.1.deps, d ∉ e.1.assigns →
        e.2 d = (flush veq g.c.order (g.body h) st).env d) ∧
      (∀ r ∈ g.c.order, (st.dirty r = true ∨ ∃ d ∈ r.deps, d ∉ r.assigns ∧
        (st.env d).2 < ((flush veq g.c.order (g.body h) st).env d).2) → r ∈ T.map Prod.fst) ∧
      (∀ r ∈ T.map Prod.fst, st.dirty r = true ∨ ∃ d ∈ r.deps,
        (st.env d).2 < ((flush veq g.c.order (g.body h) st).env d).2) := by
  obtain ⟨T, hv⟩ := visit_all ho hu h g.c.order [] [] st rfl
    ⟨by simp, by simp, fun x => by simp [hran x], fun _ h => by simp at h,
      fun x hx => ⟨hd x hx, .inl (hd x hx)⟩, fun _ => Nat.le_refl _, fun x hx h => .inr ⟨hx, by
        rcases h with h | ⟨_, _, _, h⟩
        · exact h
        · exact absurd h (Nat.lt_irrefl _)⟩, fun x h => .inl (by simpa using h)⟩
  obtain ⟨ht, henv, _⟩ := pass2_spec veq g.c.order (g.body h) g.c.order
    (g.c.order.foldl (stepR veq g.c.order (g.body h)) st)
    (fun x hx => ⟨(hv.wait x hx).1, (hv.wait x hx).2.resolve_left (by simp)⟩)
  have hf : (flush veq g.c.order (g.body h) st).env =
      (g.c.order.foldl (stepR veq g.c.order (g.body h)) st).env := henv
  refine ⟨T, ht.trans hv.trace, hv.sub, ?_, ?_, ?_⟩
  · rw [hf]; exact hv.fresh
  · intro r hr hx
    rw [hf] at hx
    exact (hv.all r hr hx).resolve_right fun h => by simp at h
  · intro r hr
    rw [hf]
    exact hv.only r (.inl hr)

end SvelteElements.Pkg00Front20
