/-
  Annex D.9 (SvelteAsync), work package 08-async-07: the invariants of the machine with blocks, for every reachable
  state. `Core`: every run is a run of an instance of the template; the real world has a valid run for exactly the async
  expressions that exist in it; what it shows has settled; every evaluation that requested a signal still belongs to a
  world or is aborted. `BOK`: the same for the view of every open batch. `WQ`: no boundary is left that could show its
  content, and the effects that are not deferred have run (sec-async-commit, sec-createboundarycontent).
-/
import SvelteAsync.Pkg08Async07Lemmas

namespace SvelteAsync.Full.Pkg08Async07

set_option linter.unusedSectionVars false

open SvelteReactivity (Sig)
open SvelteAsync (W srcVal)

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The evaluations that have started, in their order. (sec-createasyncexpression) -/
def startsOf (log : List (Ev V)) : List (Run V) := log.filterMap (fun e => match e with | .start r => some r | _ => none)

/-- The runs of the open batches. (sec-async-commit) -/
def batchRuns (bs : List (Batch V)) : List (Run V) := (bs.map (·.runs)).flatten

/-- The runs that some world still has. (sec-async-terms) -/
def held (st : St V) : List (Run V) := st.recs ++ st.aw ++ batchRuns st.bs

theorem mem_startsOf {log : List (Ev V)} {r : Run V} : r ∈ startsOf log ↔ Ev.start r ∈ log := by
  simp only [startsOf, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    cases e with
    | start r' => cases h; exact he
    | settle _ _ | commit _ | reveal _ | eff _ _ => cases h
  · intro h; exact ⟨_, h, rfl⟩

theorem startsOf_append (a b : List (Ev V)) : startsOf (a ++ b) = startsOf a ++ startsOf b := List.filterMap_append

theorem startsOf_starts (rs : List (Run V)) : startsOf (rs.map .start) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [startsOf, List.map_cons, List.filterMap_cons]; exact congrArg _ ih

theorem startsOf_other {l : List (Ev V)} (h : ∀ e ∈ l, ∀ r, e ≠ .start r) : startsOf l = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro r hr
  exact h _ (mem_startsOf.1 hr) r rfl

theorem mem_batchRuns {bs : List (Batch V)} {r : Run V} : r ∈ batchRuns bs ↔ ∃ b ∈ bs, r ∈ b.runs := by
  simp only [batchRuns, List.mem_flatten, List.mem_map]
  exact ⟨fun ⟨_, ⟨b, hb, e⟩, h⟩ => ⟨b, hb, e ▸ h⟩, fun ⟨b, hb, h⟩ => ⟨_, ⟨b, hb, rfl⟩, h⟩⟩

theorem mem_held {st : St V} {r : Run V} : r ∈ held st ↔ r ∈ st.recs ∨ r ∈ st.aw ∨ ∃ b ∈ st.bs, r ∈ b.runs := by
  simp only [held, List.mem_append, mem_batchRuns, or_assoc]

/-- The invariant of the runs, of the real world, of the log and of the signals (sec-async-commit,
  sec-createboundarycontent, sec-getabortsignal). -/
structure Core (A : App V) (st : St V) : Prop where
  rw_ : ∀ r ∈ held st, RW A r
  seq : ∀ r ∈ held st, r.rid.seq < st.nseq
  mem : ∀ r ∈ st.recs, r.inst ∈ asyncs A (world A st)
  all : ∀ i ∈ asyncs A (world A st), ∃ r, look st.recs i.path = some r ∧ okR (world A st) i r = true
  set : ∀ r ∈ st.recs, blocking st.rev r = true → r.out.isSome = true
  rev : ∀ u ∈ st.rev, u = [] ∨ ∃ i ∈ units A (world A st), i.path = u ∧ i.unit ∈ st.rev
  log : ∀ r ∈ startsOf st.log, r.rid.seq < st.nseq ∧ r.inst ∈ asyncs A r.view ∧ r.rid.path = r.inst.path
  sig : ∀ r ∈ startsOf st.log, r.inst.sig = true → r.rid ∈ st.aborted ∨ hasRid (held st) r.rid = true
  aw : ∀ r ∈ held st, isOp r = true → ∃ a s, look st.aw r.inst.path = some a ∧
    look (startsOf st.log).reverse r.inst.path = some s ∧ a.rid = s.rid
  eff : ∀ e ∈ st.effs, ∃ i σ, Selected A σ i ∧ i.kind = .eff ∧ i.path = e.path ∧
    ∃ o v, i.p.run o = (e.deps, v) ∧ Ev.eff i.id v ∈ st.log

/-- The invariant of the open batches: each has been validated in its view (sec-async-batch-view). -/
structure BOK (A : App V) (st : St V) : Prop where
  mem : ∀ b ∈ st.bs, ∀ r ∈ b.runs, r.inst ∈ asyncs A (view A st b) ∧ okR (view A st b) r.inst r = true
  all : ∀ b ∈ st.bs, ∃ acc, (∀ a ∈ acc, a ∈ st.bs) ∧ ∀ i ∈ asyncs A (view A st b), ∃ r,
    look (b.runs ++ baseOf st.recs acc b) i.path = some r ∧ okR (view A st b) i r = true
  aw : ∀ r ∈ st.aw, exists_ A st r.inst.path = true

/-- What holds of the real world once its boundaries and effects are up to date (sec-createboundarycontent, step 5). -/
structure WQ (A : App V) (st : St V) : Prop where
  done : ∀ u ∈ rootUnit :: units A (world A st), shows st.recs st.rev u = false
  effs : ∀ i ∈ liveEffs A (world A st) st.rev, ∃ e, st.effs.find? (fun e => decide (e.path = i.path)) = some e ∧
    okD (env (world A st) i.loc) e.deps = true
  only : ∀ e ∈ st.effs, ∃ i ∈ liveEffs A (world A st) st.rev, i.path = e.path

/-- A run that some world has is of the same part of the template as the evaluation that started it. (sec-async-terms) -/
theorem Core.same {A : App V} {st : St V} (h : Core A st) {r r' : Run V} (hr : r ∈ startsOf st.log) (hr' : r' ∈ held st)
    (e : r'.rid = r.rid) : Same r'.inst r.inst ∧ r'.inst.path = r.inst.path := by
  have h1 := (h.rw_ r' hr')
  have h2 := h.log r hr
  have hp : r'.inst.path = r.inst.path := by rw [← h1.2.2.1, e, h2.2.2]
  exact ⟨h1.same (mem_asyncs.1 h2.2.1).1 hp, hp⟩

/-! ## A new batch -/

theorem batchRuns_append (a b : List (Batch V)) : batchRuns (a ++ b) = batchRuns a ++ batchRuns b := by simp [batchRuns]

theorem held_addBatch {st : St V} {t : Nat} {ws : List (Nat × V)} : held (addBatch st t ws) = held st := by
  simp [held, addBatch, batchRuns]

theorem core_addBatch {A : App V} {st : St V} (h : Core A st) (t : Nat) (ws : List (Nat × V)) : Core A (addBatch st t ws) := by
  refine ⟨?_, ?_, h.mem, h.all, h.set, h.rev, h.log, ?_, ?_, h.eff⟩
  · rw [held_addBatch]; exact h.rw_
  · rw [held_addBatch]; exact h.seq
  · rw [held_addBatch]; exact h.sig
  · rw [held_addBatch]; exact h.aw

theorem wq_congr {A : App V} {s t : St V} (h : WQ A s) (h1 : t.done = s.done) (h2 : t.recs = s.recs) (h3 : t.rev = s.rev)
    (h4 : t.effs = s.effs) : WQ A t := by
  have hw : world A t = world A s := by simp only [world, h1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hw, h2, h3]; exact h.done
  · rw [hw, h3, h4]; exact h.effs
  · rw [hw, h3, h4]; exact h.only

/-! ## The settlement of a promise -/

theorem mem_held_record {st : St V} {x : RId V} {o : Out V} {r : Run V} (h : r ∈ held (record st x o)) :
    ∃ r0 ∈ held st, r = setOut x o r0 := by
  rcases mem_held.1 h with h | h | ⟨b, hb, h⟩
  · obtain ⟨r0, h0, e⟩ := List.mem_map.1 h; exact ⟨r0, mem_held.2 (.inl h0), e.symm⟩
  · obtain ⟨r0, h0, e⟩ := List.mem_map.1 h; exact ⟨r0, mem_held.2 (.inr (.inl h0)), e.symm⟩
  · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    obtain ⟨r0, h0, e⟩ := List.mem_map.1 h
    exact ⟨r0, mem_held.2 (.inr (.inr ⟨b0, hb0, h0⟩)), e.symm⟩

theorem startsOf_record {st : St V} {x : RId V} {o : Out V} : startsOf (record st x o).log = startsOf st.log := by
  show startsOf (st.log ++ [.settle x o]) = _
  rw [startsOf_append, startsOf_other (l := [.settle x o]) (by simp), List.append_nil]

theorem okR_setOut {σ : Sig → V} {i : Inst V} {x : RId V} {o : Out V} {r : Run V} : okR σ i (setOut x o r) = okR σ i r := by
  simp only [okR, setOut_deps]

theorem core_record {A : App V} {st : St V} (h : Core A st) (x : RId V) (o : Out V) : Core A (record st x o) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, h.rev, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨r0, h0, rfl⟩ := mem_held_record hr
    exact (h.rw_ r0 h0).setOut x o
  · intro r hr
    obtain ⟨r0, h0, rfl⟩ := mem_held_record hr
    rw [setOut_rid]; exact h.seq r0 h0
  · intro r hr
    obtain ⟨r0, h0, rfl⟩ := List.mem_map.1 hr
    rw [setOut_inst]; exact h.mem r0 h0
  · intro i hi
    obtain ⟨r, h1, h2⟩ := h.all i hi
    refine ⟨setOut x o r, ?_, okR_setOut.trans h2⟩
    show look (st.recs.map (setOut x o)) i.path = _
    rw [look_map (setOut_inst x o), h1]; rfl
  · intro r hr hb
    obtain ⟨r0, h0, rfl⟩ := List.mem_map.1 hr
    refine setOut_some (h.set r0 h0 ?_)
    simp only [blocking, setOut_inst] at hb ⊢; exact hb
  · rw [startsOf_record]; exact h.log
  · rw [startsOf_record]
    intro r hr hs
    refine (h.sig r hr hs).imp id fun hh => ?_
    obtain ⟨r', hr', e⟩ := hasRid_iff.1 hh
    refine hasRid_iff.2 ⟨setOut x o r', mem_held.2 ?_, by rw [setOut_rid, e]⟩
    rcases mem_held.1 hr' with hr' | hr' | ⟨b, hb, hr'⟩
    · exact .inl (List.mem_map_of_mem hr')
    · exact .inr (.inl (List.mem_map_of_mem hr'))
    · exact .inr (.inr ⟨_, List.mem_map_of_mem hb, List.mem_map_of_mem hr'⟩)
  · rw [startsOf_record]
    intro r hr ho
    obtain ⟨r0, h0, rfl⟩ := mem_held_record hr
    simp only [isOp, setOut_inst] at ho ⊢
    obtain ⟨a, s, h1, h2, h3⟩ := h.aw r0 h0 ho
    refine ⟨setOut x o a, s, ?_, h2, by rw [setOut_rid, h3]⟩
    show look (st.aw.map (setOut x o)) _ = _
    rw [look_map (setOut_inst x o), h1]; rfl
  · intro e he
    obtain ⟨i, σ, h1, h2, h3, o', v, h4, h5⟩ := h.eff e he
    exact ⟨i, σ, h1, h2, h3, o', v, h4, List.mem_append_left _ h5⟩

theorem record_key {st : St V} {x : RId V} {o : Out V} : (record st x o).bs.map Batch.key = st.bs.map Batch.key := by
  simp only [record, List.map_map]; rfl

theorem baseOf_map {recs : List (Run V)} {acc : List (Batch V)} {b : Batch V} {f : Run V → Run V} :
    baseOf (recs.map f) (acc.map (fun a => { a with runs := a.runs.map f })) { b with runs := b.runs.map f } =
      (baseOf recs acc b).map f := by
  simp only [baseOf, List.map_append, List.map_flatten, List.map_map, List.filter_map, ← List.map_reverse]
  rfl

theorem exists_congr {A : App V} {s t : St V} (h1 : t.done = s.done) (h2 : t.bs.map Batch.key = s.bs.map Batch.key) (p : Path V) :
    exists_ A t p = exists_ A s p := by
  have hv : ∀ r : St V, r.bs.any (fun b => (asyncs A (view A r b)).any (fun i => decide (i.path = p))) =
      (r.bs.map Batch.key).any (fun k => (asyncs A (viewK A r.done (r.bs.map Batch.key) k)).any (fun i => decide (i.path = p))) := by
    intro r; rw [List.any_map]; rfl
  simp only [exists_, world, h1, hv, h2]

theorem bok_record {A : App V} {st : St V} (h : BOK A st) (x : RId V) (o : Out V) : BOK A (record st x o) := by
  have hv : ∀ b : Batch V, view A (record st x o) { b with runs := b.runs.map (setOut x o) } = view A st b :=
    fun b => view_congr rfl record_key rfl
  refine ⟨?_, ?_, ?_⟩
  · intro b hb r hr
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    obtain ⟨r0, h0, rfl⟩ := List.mem_map.1 hr
    rw [hv, setOut_inst, okR_setOut]
    exact h.mem b0 hb0 r0 h0
  · intro b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    obtain ⟨acc, h1, h2⟩ := h.all b0 hb0
    refine ⟨acc.map (fun a => { a with runs := a.runs.map (setOut x o) }), ?_, ?_⟩
    · intro a ha
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
      exact List.mem_map_of_mem (h1 a0 ha0)
    · rw [hv]
      intro i hi
      obtain ⟨r, h3, h4⟩ := h2 i hi
      refine ⟨setOut x o r, ?_, okR_setOut.trans h4⟩
      show look (b0.runs.map (setOut x o) ++ baseOf (st.recs.map (setOut x o)) _ _) _ = _
      rw [baseOf_map, ← List.map_append, look_map (setOut_inst x o), h3]; rfl
  · intro r hr
    obtain ⟨r0, h0, rfl⟩ := List.mem_map.1 hr
    rw [setOut_inst]
    exact (exists_congr (s := st) (t := record st x o) rfl record_key _).trans (h.aw r0 h0)

/-! ## Boundaries and effects after a change of the real world -/

theorem post_log {A : App V} {st : St V} : ∃ l, (post A st).log = st.log ++ l ∧ (∀ e ∈ l, ∀ r, e ≠ .start r) ∧
    ∀ i ∈ liveEffs A (world A st) (post A st).rev, (effRec (world A st) st.effs i).2 = true →
      Ev.eff i.id (i.p.eval (env (world A st) i.loc)) ∈ l := by
  refine ⟨((post A st).rev.drop st.rev.length).map (fun u => Ev.reveal u) ++
    ((liveEffs A (world A st) (post A st).rev).filter (fun i => (effRec (world A st) st.effs i).2)).map
      (fun i => Ev.eff i.id (i.p.eval (env (world A st) i.loc))), List.append_assoc _ _ _, ?_, ?_⟩
  · intro e he r hr
    subst hr
    rcases List.mem_append.1 he with he | he <;> (obtain ⟨_, _, h⟩ := List.mem_map.1 he; cases h)
  · intro i hi hf
    refine List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, hf⟩, rfl⟩)

theorem core_post {A : App V} {st : St V} (h : Core A st) : Core A (post A st) := by
  obtain ⟨l, hl, hl1, hl2⟩ := post_log (A := A) (st := st)
  have hs : startsOf (post A st).log = startsOf st.log := by rw [hl, startsOf_append, startsOf_other hl1, List.append_nil]
  have hP : (∀ r ∈ st.recs, blocking (post A st).rev r = true → r.out.isSome = true) ∧
      (∀ u ∈ (post A st).rev, u = [] ∨ ∃ i ∈ units A (world A st), i.path = u ∧ i.unit ∈ (post A st).rev) := by
    refine revealL_ind (recs := st.recs) (us := rootUnit :: units A (world A st)) (rev := st.rev)
      (P := fun rev => (∀ r ∈ st.recs, blocking rev r = true → r.out.isSome = true) ∧
        ∀ u ∈ rev, u = [] ∨ ∃ i ∈ units A (world A st), i.path = u ∧ i.unit ∈ rev) ?_ ⟨h.set, h.rev⟩
    rintro u hu rev ⟨p1, p2⟩ hshow
    rw [shows_iff] at hshow
    constructor
    · intro r hr hb
      simp only [blocking, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_append, List.mem_singleton] at hb
      rcases hb.2 with hb2 | hb2
      · exact p1 r hr (by simp [blocking, hb.1, hb2])
      · have := List.all_eq_true.1 hshow.2.2 r hr
        simpa [hb.1, hb2] using this
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · rcases p2 v hv with hv | ⟨i, hi, h1, h2⟩
        · exact .inl hv
        · exact .inr ⟨i, hi, h1, List.mem_append_left _ h2⟩
      · rw [List.mem_singleton] at hv
        subst hv
        rcases hshow.2.1 with h0 | h0
        · exact .inl h0
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact .inl rfl
          · exact .inr ⟨u, hu, rfl, List.mem_append_left _ h0⟩
  refine ⟨h.rw_, h.seq, h.mem, h.all, hP.1, hP.2, by rw [hs]; exact h.log, by rw [hs]; exact h.sig, by rw [hs]; exact h.aw, ?_⟩
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have hi' := (List.mem_filter.1 hi).1
  have hnew : ∀ hf : (effRec (world A st) st.effs i).2 = true,
      (effRec (world A st) st.effs i).1 = ⟨i.path, (i.p.run (env (world A st) i.loc)).1⟩ →
      ∃ j σ, Selected A σ j ∧ j.kind = .eff ∧ j.path = (effRec (world A st) st.effs i).1.path ∧
        ∃ o v, j.p.run o = ((effRec (world A st) st.effs i).1.deps, v) ∧ Ev.eff j.id v ∈ (post A st).log := by
    intro hf he
    refine ⟨i, world A st, (mem_effects.1 hi').1, (mem_effects.1 hi').2, by rw [he], env (world A st) i.loc,
      i.p.eval (env (world A st) i.loc), by rw [he]; rfl, ?_⟩
    rw [hl]; exact List.mem_append_right _ (hl2 i hi hf)
  cases hfind : st.effs.find? (fun e => decide (e.path = i.path)) with
  | none => exact hnew (by simp [effRec, hfind]) (by simp [effRec, hfind])
  | some e0 =>
    by_cases hok : okD (env (world A st) i.loc) e0.deps = true
    · have e1 : (effRec (world A st) st.effs i).1 = e0 := by simp [effRec, hfind, hok]
      simp only [e1]
      obtain ⟨j, σ, h1, h2, h3, o, v, h4, h5⟩ := h.eff e0 (List.mem_of_find?_eq_some hfind)
      exact ⟨j, σ, h1, h2, h3, o, v, h4, by rw [hl]; exact List.mem_append_left _ h5⟩
    · exact hnew (by simp [effRec, hfind, hok]) (by simp [effRec, hfind, hok])

theorem effRec_path {σ : Sig → V} {es : List (ERec V)} {i : Inst V} : (effRec σ es i).1.path = i.path := by
  simp only [effRec]
  split
  · rename_i e he
    split
    · exact by simpa using List.find?_some he
    · rfl
  · rfl

theorem effRec_ok {σ : Sig → V} {es : List (ERec V)} {i : Inst V} : okD (env σ i.loc) (effRec σ es i).1.deps = true := by
  simp only [effRec]
  split
  · split
    · assumption
    · exact run_ok
  · exact run_ok

theorem units_uniq {A : App V} {σ : Sig → V} : ∀ u ∈ rootUnit :: units A σ, ∀ v ∈ rootUnit :: units A σ, u.path = v.path → u = v := by
  intro u hu v hv h
  rcases List.mem_cons.1 hu with rfl | hu <;> rcases List.mem_cons.1 hv with rfl | hv
  · rfl
  · exact absurd h.symm (selected_ne_root (mem_units.1 hv).1)
  · exact absurd h (selected_ne_root (mem_units.1 hu).1)
  · exact selected_eq (mem_units.1 hu).1 (mem_units.1 hv).1 h

theorem wq_post {A : App V} {st : St V} : WQ A (post A st) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    refine revealL_done (recs := st.recs) (us := rootUnit :: units A (world A st)) (P := []) (rev := st.rev)
      (by simp) (by simp) ?_ units_uniq u hu
    exact ⟨.inl rfl, ord_walk List.mem_cons_self⟩
  · intro i hi
    refine ⟨(effRec (world A st) st.effs i).1, ?_, effRec_ok⟩
    have hu : ∀ j ∈ liveEffs A (world A st) (post A st).rev, j.path = i.path → j = i := fun j hj h =>
      selected_eq (mem_effects.1 (List.mem_filter.1 hj).1).1 (mem_effects.1 (List.mem_filter.1 hi).1).1 h
    show ((liveEffs A (world A st) (post A st).rev).map (fun i => (effRec (world A st) st.effs i).1)).find? _ = _
    have hi : i ∈ liveEffs A (world A st) (post A st).rev := hi
    generalize liveEffs A (world A st) (post A st).rev = l at hi hu
    induction l with
    | nil => cases hi
    | cons j l ih =>
      rw [List.map_cons, List.find?_cons, effRec_path]
      by_cases hj : j.path = i.path
      · rw [decide_eq_true hj, hu j List.mem_cons_self hj]
      · rw [decide_eq_false hj]
        refine ih ?_ (fun k hk => hu k (List.mem_cons_of_mem _ hk))
        rcases List.mem_cons.1 hi with h | h
        · exact absurd (by rw [h]) hj
        · exact h
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    exact ⟨i, hi, effRec_path.symm⟩

theorem bok_post {A : App V} {st : St V} (h : BOK A st) : BOK A (post A st) := ⟨h.mem, h.all, h.aw⟩

/-! ## The commit of a batch -/

theorem mem_keep {A : App V} {σ : Sig → V} {rs : List (Run V)} {r : Run V} :
    r ∈ keep A σ rs ↔ ∃ i ∈ asyncs A σ, ∃ r0, look rs i.path = some r0 ∧ r = { r0 with inst := i } := by
  simp only [keep, List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨fun ⟨i, hi, r0, h, e⟩ => ⟨i, hi, r0, h, e.symm⟩, fun ⟨i, hi, r0, h, e⟩ => ⟨i, hi, r0, h, e.symm⟩⟩

theorem look_keep {A : App V} {σ : Sig → V} {rs : List (Run V)} {i : Inst V} (hi : i ∈ asyncs A σ) :
    look (keep A σ rs) i.path = (look rs i.path).map (fun r => { r with inst := i }) := by
  refine look_filterMap (f := fun i => (look rs i.path).map (fun r => { r with inst := i })) ?_ ?_ hi
  · intro j r h
    obtain ⟨r0, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · intro j hj hp; exact selected_eq (mem_asyncs.1 hj).1 (mem_asyncs.1 hi).1 hp

theorem startsOf_commit {A : App V} {st : St V} {c : Batch V} : startsOf (commitB A st c).log = startsOf st.log := by
  show startsOf (st.log ++ [.commit c.ids]) = _
  rw [startsOf_append, startsOf_other (l := [.commit c.ids]) (by simp), List.append_nil]

/-- The commit of a batch that includes no other batch and has no blocking pending work keeps the invariant: the values
  that the real world shows have settled (sec-commitbatch, steps 4 to 7). -/
theorem core_commit {A : App V} {st : St V} (h : Core A st) (hb : BOK A st) {c : Batch V} (hc : c ∈ st.bs)
    (hr : ready st.rev c = true) (hn : nearest st.bs c = none) : Core A (commitB A st c) := by
  have hsub : ∀ r0 ∈ c.runs ++ st.recs, r0 ∈ held st := by
    intro r0 h0
    rcases List.mem_append.1 h0 with h0 | h0
    · exact mem_held.2 (.inr (.inr ⟨c, hc, h0⟩))
    · exact mem_held.2 (.inl h0)
  have hrec : ∀ r ∈ (commitB A st c).recs, ∃ i ∈ asyncs A (sg A (c.ws ++ st.done)), ∃ r0 ∈ c.runs ++ st.recs,
      r0.inst.path = i.path ∧ Same r0.inst i ∧ r = { r0 with inst := i } := by
    intro r hr
    obtain ⟨i, hi, r0, h0, e⟩ := mem_keep.1 hr
    have := look_some h0
    exact ⟨i, hi, r0, this.1, this.2, (h.rw_ r0 (hsub r0 this.1)).same (mem_asyncs.1 hi).1 this.2, e⟩
  have hheld : ∀ r ∈ held (commitB A st c), ∃ r0 ∈ held st, r.rid = r0.rid ∧ r.inst.path = r0.inst.path ∧ isOp r = isOp r0 := by
    intro r hr
    rcases mem_held.1 hr with hr | hr | ⟨b, hb, hr⟩
    · obtain ⟨i, _, r0, h0, hp, hs, rfl⟩ := hrec r hr
      exact ⟨r0, hsub r0 h0, rfl, hp.symm, by simp only [isOp, hs.1]⟩
    · exact ⟨r, mem_held.2 (.inr (.inl hr)), rfl, rfl, rfl⟩
    · exact ⟨r, mem_held.2 (.inr (.inr ⟨b, (List.mem_filter.1 hb).1, hr⟩)), rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases mem_held.1 hr with hr | hr | ⟨b, hb, hr⟩
    · obtain ⟨i, hi, r0, h0, hp, _, rfl⟩ := hrec r hr
      exact (h.rw_ r0 (hsub r0 h0)).move hi hp
    · exact h.rw_ r (mem_held.2 (.inr (.inl hr)))
    · exact h.rw_ r (mem_held.2 (.inr (.inr ⟨b, (List.mem_filter.1 hb).1, hr⟩)))
  · intro r hr
    obtain ⟨r0, h0, e, _⟩ := hheld r hr
    rw [e]; exact h.seq r0 h0
  · intro r hr
    obtain ⟨i, hi, r0, _, _, _, rfl⟩ := hrec r hr
    exact hi
  · intro i hi
    obtain ⟨acc, h1, h2⟩ := hb.all c hc
    rw [base_nearest hn h1, view_nearest hn] at h2
    obtain ⟨r, h3, h4⟩ := h2 i hi
    refine ⟨{ r with inst := i }, ?_, h4⟩
    show look (keep A _ _) i.path = _
    exact (look_keep (σ := sg A (c.ws ++ st.done)) hi).trans (by rw [h3]; rfl)
  · intro r hr' hbl
    obtain ⟨i, hi, r0, h0, _, hs, rfl⟩ := hrec r hr'
    have hbl0 : blocking st.rev r0 = true := by
      simp only [blocking, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbl ⊢
      exact ⟨hs.1.trans hbl.1, by rw [hs.2.2.2.2.1]; exact (List.mem_filter.1 hbl.2).1⟩
    rcases List.mem_append.1 h0 with h0 | h0
    · have := List.all_eq_true.1 hr r0 h0
      simpa [hbl0] using this
    · exact h.set r0 h0 hbl0
  · intro u hu
    obtain ⟨hu1, hu2⟩ := List.mem_filter.1 hu
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hu2
    rcases hu2 with hu2 | ⟨i, hi, hiu⟩
    · exact .inl hu2
    · rcases h.rev u hu1 with h0 | ⟨j, hj, hju, hjr⟩
      · exact .inl h0
      · refine .inr ⟨i, hi, hiu, List.mem_filter.2 ⟨?_, ?_⟩⟩
        · rw [(selected_same (mem_units.1 hi).1 (mem_units.1 hj).1 (hiu.trans hju.symm)).2.2.2.2.1]; exact hjr
        · simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
          exact selected_unit (mem_units.1 hi).1
  · rw [startsOf_commit]; exact h.log
  · rw [startsOf_commit]
    intro r hr hs
    rcases h.sig r hr hs with h0 | h0
    · exact .inl (List.mem_append_left _ (List.mem_append_left _ h0))
    · obtain ⟨r', hr', e⟩ := hasRid_iff.1 h0
      by_cases hk : hasRid (commitB A st c).recs r.rid = true
      · obtain ⟨r'', h1, h2⟩ := hasRid_iff.1 hk
        exact .inr (hasRid_iff.2 ⟨r'', mem_held.2 (.inl h1), h2⟩)
      · have hk := Bool.eq_false_iff.2 hk
        rcases mem_held.1 hr' with hr' | hr' | ⟨b, hb, hr'⟩
        · have hs' := (h.same hr (mem_held.2 (.inl hr')) e).1
          exact .inl (List.mem_append_right _ (mem_lost.2 ⟨r', hr', hs'.2.2.2.1.trans hs, by rw [e]; exact hk, e⟩))
        · exact .inr (hasRid_iff.2 ⟨r', mem_held.2 (.inr (.inl hr')), e⟩)
        · have hs' := (h.same hr (mem_held.2 (.inr (.inr ⟨b, hb, hr'⟩))) e).1
          by_cases hid : b.id = c.id
          · refine .inl (List.mem_append_left _ (List.mem_append_right _ (mem_lost.2 ⟨r', ?_, hs'.2.2.2.1.trans hs, by rw [e]; exact hk, e⟩)))
            exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simpa using hid⟩, rfl⟩, hr'⟩
          · exact .inr (hasRid_iff.2 ⟨r', mem_held.2 (.inr (.inr ⟨b, List.mem_filter.2 ⟨hb, by simpa using hid⟩, hr'⟩)), e⟩)
  · rw [startsOf_commit]
    intro r hr ho
    obtain ⟨r0, h0, _, hp, he⟩ := hheld r hr
    rw [hp]; exact h.aw r0 h0 (he ▸ ho)
  · intro e he
    obtain ⟨i, σ, h1, h2, h3, o', v, h4, h5⟩ := h.eff e he
    exact ⟨i, σ, h1, h2, h3, o', v, h4, List.mem_append_left _ h5⟩

/-! ## A merge -/

theorem latestOp_mem {aw : List (Run V)} {x : RId V} (h : latestOp aw x = true) : ∃ r ∈ aw, r.rid = x := by
  obtain ⟨r, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  exact ⟨r, (look_some h1).1, of_decide_eq_true h2⟩

theorem core_merge {A : App V} {st : St V} (h : Core A st) {a c : Batch V} (ha : a ∈ st.bs) (hc : c ∈ st.bs)
    (hlt : a.id < c.id) : Core A (mergeB st a c) := by
  let m : Batch V := { a with ids := a.ids ++ c.ids, ws := c.ws ++ a.ws,
                              runs := c.runs ++ a.runs.filter (fun r => (look c.runs r.inst.path).isNone) }
  have hbs : ∀ b ∈ (mergeB st a c).bs, b = m ∨ b ∈ st.bs := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    split
    · exact .inl rfl
    · exact .inr (List.mem_filter.1 hx).1
  have hsub : ∀ r ∈ held (mergeB st a c), r ∈ held st := by
    intro r hr
    rcases mem_held.1 hr with hr | hr | ⟨b, hb, hr⟩
    · exact mem_held.2 (.inl hr)
    · exact mem_held.2 (.inr (.inl hr))
    · rcases hbs b hb with rfl | hb
      · rcases List.mem_append.1 hr with hr | hr
        · exact mem_held.2 (.inr (.inr ⟨c, hc, hr⟩))
        · exact mem_held.2 (.inr (.inr ⟨a, ha, (List.mem_filter.1 hr).1⟩))
      · exact mem_held.2 (.inr (.inr ⟨b, hb, hr⟩))
  have hm : m ∈ (mergeB st a c).bs := List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simp; omega⟩, by simp [m]⟩
  refine ⟨fun r hr => h.rw_ r (hsub r hr), fun r hr => h.seq r (hsub r hr), h.mem, h.all, h.set, h.rev, h.log, ?_,
    fun r hr => h.aw r (hsub r hr), h.eff⟩
  intro r hr hs
  rcases h.sig r hr hs with h0 | h0
  · exact .inl (List.mem_append_left _ h0)
  · obtain ⟨r', hr', e⟩ := hasRid_iff.1 h0
    rcases mem_held.1 hr' with hr' | hr' | ⟨b, hb, hr'⟩
    · exact .inr (hasRid_iff.2 ⟨r', mem_held.2 (.inl hr'), e⟩)
    · exact .inr (hasRid_iff.2 ⟨r', mem_held.2 (.inr (.inl hr')), e⟩)
    · skip
      have hs' := (h.same hr (mem_held.2 (.inr (.inr ⟨b, hb, hr'⟩))) e).1
      by_cases hid : b.id = a.id ∨ b.id = c.id
      · by_cases hk : hasRid m.runs r.rid = true
        · obtain ⟨r'', h1, h2⟩ := hasRid_iff.1 hk
          exact .inr (hasRid_iff.2 ⟨r'', mem_held.2 (.inr (.inr ⟨m, hm, h1⟩)), h2⟩)
        · by_cases hl : latestOp st.aw r.rid = true
          · obtain ⟨r'', h1, h2⟩ := latestOp_mem hl
            exact .inr (hasRid_iff.2 ⟨r'', mem_held.2 (.inr (.inl h1)), h2⟩)
          refine .inl (List.mem_append_right _ (List.mem_filter.2 ⟨mem_lost.2 ⟨r', ?_, hs'.2.2.2.1.trans hs, by rw [e]; exact Bool.eq_false_iff.2 hk, e⟩, by simpa using hl⟩))
          exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simpa using hid⟩, rfl⟩, hr'⟩
      · have hid := not_or.1 hid
        refine .inr (hasRid_iff.2 ⟨r', List.mem_append_right _ (mem_batchRuns.2 ⟨b, ?_, hr'⟩), e⟩)
        exact List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simpa using hid.2⟩, by simp [hid.1]⟩

/-! ## The validation -/

theorem mem_valRuns {A : App V} {st : St V} {acc : List (Batch V)} {b : Batch V} {r : Run V} (h : r ∈ valRuns A st acc b) :
    r.inst ∈ asyncs A (view A st b) ∧ okR (view A st b) r.inst r = true ∧ (r = mkRun (view A st b) b.id st.nseq r.inst ∨
      ∃ r0 ∈ b.runs, r0.inst.path = r.inst.path ∧ r = { r0 with inst := r.inst }) := by
  obtain ⟨i, hi, h⟩ := List.mem_filterMap.1 h
  have e := pick_inst h
  subst e
  refine ⟨hi, pick_ok h, (pick_cases h).imp id ?_⟩
  rintro ⟨r0, h1, h2, _, h3⟩
  exact ⟨r0, h1, h2, h3⟩

theorem validate_key {A : App V} {st : St V} : (validate A st).bs.map Batch.key = st.bs.map Batch.key :=
  (valL_spec (A := A) (st := st) st.bs []).1

/-- After a validation, the invariant holds, and every open batch is valid in its view (sec-commitbatch, step 1). -/
theorem core_validate {A : App V} {st : St V} (h : Core A st) : Core A (validate A st) ∧ BOK A (validate A st) := by
  obtain ⟨_, _, s3, s4, s5⟩ := valL_spec (A := A) (st := st) st.bs []
  have hv : ∀ (b : Batch V) (rs : List (Run V)), view A (validate A st) { b with runs := rs } = view A st b :=
    fun b rs => view_congr rfl validate_key rfl
  have hex : ∀ p, exists_ A (validate A st) p = exists_ A st p := exists_congr rfl validate_key
  have hbs : ∀ b' ∈ (validate A st).bs, ∃ b ∈ st.bs, ∃ acc, (∀ a ∈ acc, a ∈ (validate A st).bs) ∧
      b' = { b with runs := valRuns A st acc b } ∧ ∀ r ∈ fresh b.runs (valRuns A st acc b), r ∈ (valL A st [] st.bs).2.1 :=
    fun b' hb' => (s3 b' hb').resolve_left (by simp)
  have hstarts : startsOf (validate A st).log = startsOf st.log ++ (valL A st [] st.bs).2.1 := by
    show startsOf (st.log ++ _) = _
    rw [startsOf_append, startsOf_starts]
  have hrun : ∀ b ∈ st.bs, ∀ acc, ∀ r ∈ valRuns A st acc b, RW A r ∧ r.rid.seq < st.nseq + 1 := by
    intro b hb acc r hr
    obtain ⟨h1, _, h3⟩ := mem_valRuns hr
    rcases h3 with h3 | ⟨r0, h0, hp, h3⟩
    · rw [h3]; exact ⟨mkRun_rw h1 _ _, Nat.lt_succ_self _⟩
    · have hh := mem_held.2 (.inr (.inr ⟨b, hb, h0⟩))
      rw [h3]; exact ⟨(h.rw_ r0 hh).move h1 hp, Nat.lt_succ_of_lt (h.seq r0 hh)⟩
  have hnew : ∀ r ∈ (valL A st [] st.bs).2.1, ∃ b ∈ st.bs, ∃ acc, r ∈ valRuns A st acc b ∧ r = mkRun (view A st b) b.id st.nseq r.inst := by
    intro r hr
    obtain ⟨b, hb, acc, _, hf⟩ := s5 r hr
    obtain ⟨h1, h2⟩ := mem_fresh.1 hf
    refine ⟨b, hb, acc, h1, (mem_valRuns h1).2.2.resolve_right ?_⟩
    rintro ⟨r0, h0, _, e⟩
    rw [Bool.eq_false_iff] at h2
    exact h2 (hasRid_iff.2 ⟨r0, h0, by rw [e]⟩)
  have hheld : ∀ r ∈ held (validate A st), (∃ r0 ∈ held st, r0.rid = r.rid ∧ r0.inst.path = r.inst.path) ∨ r ∈ (valL A st [] st.bs).2.1 := by
    intro r hr
    rcases mem_held.1 hr with hr | hr | ⟨b', hb', hr⟩
    · exact .inl ⟨r, mem_held.2 (.inl hr), rfl, rfl⟩
    · rcases List.mem_append.1 (List.mem_filter.1 hr).1 with hr | hr
      · exact .inr (List.mem_reverse.1 (List.mem_filter.1 hr).1)
      · exact .inl ⟨r, mem_held.2 (.inr (.inl hr)), rfl, rfl⟩
    · obtain ⟨b, hb, acc, _, rfl, hf⟩ := hbs b' hb'
      rcases (mem_valRuns hr).2.2 with h3 | ⟨r0, h0, hp, h3⟩
      · refine .inr (hf r (mem_fresh.2 ⟨hr, Bool.eq_false_iff.2 fun hh => ?_⟩))
        obtain ⟨r1, h1, e⟩ := hasRid_iff.1 hh
        have := h.seq r1 (mem_held.2 (.inr (.inr ⟨b, hb, h1⟩)))
        rw [e, h3] at this
        exact Nat.lt_irrefl _ this
      · exact .inl ⟨r0, mem_held.2 (.inr (.inr ⟨b, hb, h0⟩)), by rw [h3], hp⟩
  have hrw : ∀ r ∈ held (validate A st), RW A r := by
    intro r hr
    rcases mem_held.1 hr with hr | hr | ⟨b', hb', hr⟩
    · exact h.rw_ r (mem_held.2 (.inl hr))
    · rcases List.mem_append.1 (List.mem_filter.1 hr).1 with hr | hr
      · obtain ⟨b, hb, acc, h1, _⟩ := hnew r (List.mem_reverse.1 (List.mem_filter.1 hr).1)
        exact (hrun b hb acc r h1).1
      · exact h.rw_ r (mem_held.2 (.inr (.inl hr)))
    · obtain ⟨b, hb, acc, _, rfl, _⟩ := hbs b' hb'
      exact (hrun b hb acc r hr).1
  have hlive : ∀ r ∈ held (validate A st), exists_ A st r.inst.path = true := by
    intro r hr
    rcases mem_held.1 hr with hr | hr | ⟨b', hb', hr⟩
    · refine Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨r.inst, h.mem r hr, by simp⟩))
    · exact (List.mem_filter.1 hr).2
    · obtain ⟨b, hb, acc, _, rfl, _⟩ := hbs b' hb'
      exact Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨b, hb, List.any_eq_true.2 ⟨r.inst, (mem_valRuns hr).1, by simp⟩⟩))
  refine ⟨⟨hrw, ?_, h.mem, h.all, h.set, h.rev, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro r hr
    rcases hheld r hr with ⟨r0, h0, e, _⟩ | hr
    · rw [← e]; exact Nat.lt_succ_of_lt (h.seq r0 h0)
    · obtain ⟨b, hb, acc, h1, _⟩ := hnew r hr
      exact (hrun b hb acc r h1).2
  · rw [hstarts]
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨h1, h2, h3⟩ := h.log r hr
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    · obtain ⟨b, hb, acc, h1, h2⟩ := hnew r hr
      refine ⟨(hrun b hb acc r h1).2, ?_, (hrun b hb acc r h1).1.2.2.1⟩
      have : r.view = view A st b := by rw [h2]; rfl
      rw [this]; exact (mem_valRuns h1).1
  · rw [hstarts]
    intro r hr hs
    rcases List.mem_append.1 hr with hr | hr
    · rcases h.sig r hr hs with h0 | h0
      · exact .inl (List.mem_append_left _ h0)
      · obtain ⟨r', hr', e⟩ := hasRid_iff.1 h0
        rcases mem_held.1 hr' with hr' | hr' | ⟨b, hb, hr'⟩
        · exact .inr (hasRid_iff.2 ⟨r', mem_held.2 (.inl hr'), e⟩)
        · have hs' := (h.same hr (mem_held.2 (.inr (.inl hr'))) e).1
          by_cases hk : hasRid (validate A st).aw r.rid = true
          · obtain ⟨r'', h4, h5⟩ := hasRid_iff.1 hk
            exact .inr (hasRid_iff.2 ⟨r'', mem_held.2 (.inr (.inl h4)), h5⟩)
          · exact .inl (List.mem_append_right _ (List.mem_append_right _
              (mem_lost.2 ⟨r', hr', hs'.2.2.2.1.trans hs, by rw [e]; exact Bool.eq_false_iff.2 hk, e⟩)))
        · skip
          have hs' := (h.same hr (mem_held.2 (.inr (.inr ⟨b, hb, hr'⟩))) e).1
          obtain ⟨acc, h1, _, h3⟩ := s4 b hb
          by_cases hk : hasRid (valRuns A st acc b) r.rid = true
          · obtain ⟨r'', h4, h5⟩ := hasRid_iff.1 hk
            exact .inr (hasRid_iff.2 ⟨r'', mem_held.2 (.inr (.inr ⟨_, h1, h4⟩)), h5⟩)
          · by_cases hl : latestOp (validate A st).aw r.rid = true
            · obtain ⟨r'', h1, h2⟩ := latestOp_mem hl
              exact .inr (hasRid_iff.2 ⟨r'', mem_held.2 (.inr (.inl h1)), h2⟩)
            exact .inl (List.mem_append_right _ (List.mem_append_left _ (List.mem_filter.2
              ⟨h3 _ (mem_lost.2 ⟨r', hr', hs'.2.2.2.1.trans hs, by rw [e]; exact Bool.eq_false_iff.2 hk, e⟩), by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.2 hl⟩)))
    · obtain ⟨b, hb, acc, h1, h2⟩ := s5 r hr
      exact .inr (hasRid_iff.2 ⟨r, mem_held.2 (.inr (.inr ⟨_, h1, (mem_fresh.1 h2).1⟩)), rfl⟩)
  · rw [hstarts]
    intro r hr ho
    have hop : ∀ r' : Run V, RW A r' → r'.inst.path = r.inst.path → isOp r' = true := by
      intro r' h1 h2
      obtain ⟨σ, h3⟩ := (hrw r hr).1
      have := h1.same h3 h2
      simp only [isOp, this.1]; exact ho
    have hstRW : ∀ r' ∈ (valL A st [] st.bs).2.1, RW A r' := by
      intro r' hr'
      obtain ⟨b, hb, acc, h1, _⟩ := hnew r' hr'
      exact (hrun b hb acc r' h1).1
    have hlook : look (validate A st).aw r.inst.path =
        (look (valL A st [] st.bs).2.1.reverse r.inst.path).or (look st.aw r.inst.path) := by
      show look (((valL A st [] st.bs).2.1.reverse.filter isOp ++ st.aw).filter (fun r => exists_ A st r.inst.path)) _ = _
      rw [look_filter (fun r' _ hp => by rw [hp]; exact hlive r hr), look_append,
        look_filter (fun r' hr' hp => hop r' (hstRW r' (List.mem_reverse.1 hr')) hp)]
    rw [hlook, List.reverse_append, look_append]
    cases hq : look (valL A st [] st.bs).2.1.reverse r.inst.path with
    | some a => exact ⟨a, a, rfl, rfl, rfl⟩
    | none =>
      rcases hheld r hr with ⟨r0, h0, _, hp⟩ | hr
      · have := h.aw r0 h0 (hop r0 (h.rw_ r0 h0) hp)
        rw [hp] at this
        simpa using this
      · exact absurd rfl (look_none.1 hq r (List.mem_reverse.2 hr))
  · intro e he
    obtain ⟨i, σ, h1, h2, h3, o', v, h4, h5⟩ := h.eff e he
    exact ⟨i, σ, h1, h2, h3, o', v, h4, List.mem_append_left _ h5⟩
  · intro b' hb' r hr
    obtain ⟨b, hb, acc, _, rfl, _⟩ := hbs b' hb'
    rw [hv]
    exact ⟨(mem_valRuns hr).1, (mem_valRuns hr).2.1⟩
  · intro b' hb'
    obtain ⟨b, hb, acc, h1, rfl, _⟩ := hbs b' hb'
    refine ⟨acc, h1, ?_⟩
    rw [hv]
    intro i hi
    exact valRuns_all hi
  · intro r hr
    rw [hex]; exact hlive r (mem_held.2 (.inr (.inl hr)))

/-! ## The reachable states -/

theorem conflict_spec {bs : List (Batch V)} {a b : Batch V} (h : findConflict bs = some (b, a)) :
    b ∈ bs ∧ a ∈ bs ∧ conflict b a = true := by
  obtain ⟨b', hb', h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a', ha', e⟩ := Option.map_eq_some_iff.1 h
  cases e
  have := List.mem_filter.1 (List.mem_of_getLast? ha')
  exact ⟨hb', this.1, this.2⟩

theorem earlier_lt {a b : Batch V} (h : earlier b a = true) : a.id < b.id := by
  simp only [earlier, incl, Batch.key, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

theorem nearest_spec {bs : List (Batch V)} {a c : Batch V} (h : nearest bs c = some a) : a ∈ bs ∧ earlier c a = true :=
  List.mem_filter.1 (List.mem_of_getLast? h)

/-- What one step of settlement does (sec-commitbatch): it merges two batches, and the real world stays as it is, or it
  commits a batch that has no blocking pending work and whose view includes no other batch. -/
theorem advance_cases {A : App V} {st st' : St V} (h : advance A st = some st') :
    (∃ a ∈ st.bs, ∃ c ∈ st.bs, a.id < c.id ∧ st' = validate A (mergeB st a c)) ∨
    (∃ c ∈ st.bs, ready st.rev c = true ∧ nearest st.bs c = none ∧ st' = validate A (post A (commitB A st c))) := by
  simp only [advance] at h
  split at h
  · rename_i b a hf
    obtain ⟨h1, h2, h3⟩ := conflict_spec hf
    simp only [conflict, Bool.and_eq_true] at h3
    exact .inl ⟨a, h2, b, h1, earlier_lt h3.1, (Option.some.inj h).symm⟩
  · split at h
    · rename_i c hf
      have hc := List.mem_of_find?_eq_some hf
      have hr := List.find?_some hf
      split at h
      · rename_i a hn
        obtain ⟨h1, h2⟩ := nearest_spec hn
        exact .inl ⟨a, h1, c, hc, earlier_lt h2, (Option.some.inj h).symm⟩
      · rename_i hn
        exact .inr ⟨c, hc, hr, hn, (Option.some.inj h).symm⟩
    · cases h

/-- The three invariants together. (sec-async-commit) -/
structure Inv (A : App V) (st : St V) : Prop where
  core : Core A st
  bok : BOK A st
  wq : WQ A st

theorem inv_validate {A : App V} {st : St V} (h : Core A st) (hw : WQ A st) : Inv A (validate A st) :=
  ⟨(core_validate h).1, (core_validate h).2, wq_congr hw rfl rfl rfl rfl⟩

theorem inv_advance {A : App V} {st st' : St V} (h : Inv A st) (e : advance A st = some st') : Inv A st' := by
  rcases advance_cases e with ⟨a, ha, c, hc, hlt, rfl⟩ | ⟨c, hc, hr, hn, rfl⟩
  · exact inv_validate (core_merge h.core ha hc hlt) (wq_congr h.wq rfl rfl rfl rfl)
  · exact inv_validate (core_post (core_commit h.core h.bok hc hr hn)) wq_post

theorem validate_length {A : App V} {st : St V} : (validate A st).bs.length = st.bs.length := by
  exact (valL_length (A := A) (st := st) [] st.bs).trans (Nat.zero_add _)

theorem filter_id_lt {bs : List (Batch V)} {c : Batch V} (hc : c ∈ bs) :
    (bs.filter (fun x => decide (x.id ≠ c.id))).length < bs.length := by
  have h1 := List.length_filter_le (fun x : Batch V => decide (x.id ≠ c.id)) bs
  refine Nat.lt_of_le_of_ne h1 fun h => ?_
  have := List.length_filter_eq_length_iff.1 h c hc
  simp at this

theorem advance_length {A : App V} {st st' : St V} (e : advance A st = some st') : st'.bs.length < st.bs.length := by
  rcases advance_cases e with ⟨a, ha, c, hc, hlt, rfl⟩ | ⟨c, hc, hr, hn, rfl⟩
  · rw [validate_length]
    show (List.map _ _).length < _
    rw [List.length_map]
    exact filter_id_lt hc
  · rw [validate_length]
    exact filter_id_lt hc

/-- Settlement ends: no batch is left that could be merged or committed (sec-settlerun, step 5). -/
theorem stab_quiet {A : App V} : ∀ (n : Nat) (st : St V), st.bs.length ≤ n → advance A (stab A n st) = none := by
  intro n
  induction n with
  | zero =>
    intro st h
    show advance A st = none
    cases e : advance A st with
    | none => rfl
    | some st' => have := advance_length e; omega
  | succ n ih =>
    intro st h
    simp only [stab]
    split
    · assumption
    · rename_i st' e
      have := advance_length e
      exact ih st' (by omega)

/-- What every step of settlement keeps, settlement keeps. (sec-settlerun, step 5) -/
theorem stab_ind {A : App V} {P : St V → Prop} (hP : ∀ st st', P st → advance A st = some st' → P st') :
    ∀ (n : Nat) (st : St V), P st → P (stab A n st) := by
  intro n
  induction n with
  | zero => intro st h; exact h
  | succ n ih =>
    intro st h
    simp only [stab]
    split
    · exact h
    · rename_i st' e; exact ih st' (hP st st' h e)

theorem core_mounted (A : App V) : Core A (mounted A) := by
  have hw : world A (mounted A) = sg A [] := rfl
  have hs : startsOf (mounted A).log = (mounted A).recs := startsOf_starts _
  have hmem : ∀ r ∈ held (mounted A), ∃ i ∈ asyncs A (sg A []), r = mkRun (sg A []) 0 0 i := by
    intro r hr
    have hr' : r ∈ (asyncs A (sg A [])).map (mkRun (sg A []) 0 0) := by
      rcases mem_held.1 hr with hr | hr | ⟨b, hb, _⟩
      · exact hr
      · exact (List.mem_filter.1 hr).1
      · cases hb
    obtain ⟨i, hi, e⟩ := List.mem_map.1 hr'
    exact ⟨i, hi, e.symm⟩
  have hrec : ∀ r ∈ (mounted A).recs, ∃ i ∈ asyncs A (sg A []), r = mkRun (sg A []) 0 0 i :=
    fun r hr => hmem r (mem_held.2 (.inl hr))
  have huniq : ∀ r ∈ (mounted A).recs, ∀ r' ∈ (mounted A).recs, r.inst.path = r'.inst.path → r = r' := by
    intro r hr r' hr' hp
    obtain ⟨i, hi, rfl⟩ := hrec r hr
    obtain ⟨j, hj, rfl⟩ := hrec r' hr'
    rw [selected_eq (mem_asyncs.1 hi).1 (mem_asyncs.1 hj).1 hp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := hmem r hr
    exact mkRun_rw hi _ _
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := hmem r hr
    exact Nat.one_pos
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := hrec r hr
    exact hi
  · intro i hi
    have hi' : mkRun (sg A []) 0 0 i ∈ (mounted A).recs := List.mem_map_of_mem hi
    obtain ⟨r, hr⟩ := look_of_mem hi'
    have := huniq r (look_some hr).1 _ hi' (look_some hr).2
    subst this
    exact ⟨_, hr, mkRun_ok _ _ _ _⟩
  · intro r _ hb
    simp [blocking, mounted] at hb
  · intro u hu; cases hu
  · rw [hs]
    intro r hr
    obtain ⟨i, hi, rfl⟩ := hrec r hr
    exact ⟨Nat.one_pos, hi, rfl⟩
  · rw [hs]
    intro r hr _
    exact .inr (hasRid_iff.2 ⟨r, mem_held.2 (.inl hr), rfl⟩)
  · rw [hs]
    intro r hr ho
    have hr' : r ∈ (mounted A).recs := by
      rcases mem_held.1 hr with hr | hr | ⟨b, hb, _⟩
      · exact hr
      · exact (List.mem_filter.1 hr).1
      · cases hb
    have haw : r ∈ (mounted A).aw := List.mem_filter.2 ⟨hr', ho⟩
    obtain ⟨a, ha⟩ := look_of_mem haw
    obtain ⟨s, hs⟩ := look_of_mem (List.mem_reverse.2 hr')
    refine ⟨a, s, ha, hs, ?_⟩
    rw [huniq a (List.mem_filter.1 (look_some ha).1).1 r hr' (look_some ha).2,
      huniq s (List.mem_reverse.1 (look_some hs).1) r hr' (look_some hs).2]
  · intro e he; cases he

theorem inv_init (A : App V) : Inv A (init A) := by
  refine ⟨core_post (core_mounted A), bok_post ⟨?_, ?_, ?_⟩, wq_post⟩
  · intro b hb; cases hb
  · intro b hb; cases hb
  · intro r hr
    obtain ⟨i, hi, e⟩ := List.mem_map.1 (List.mem_filter.1 hr).1
    refine Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨i, hi, ?_⟩))
    rw [← e]; simp [mkRun]

theorem inv_settle {A : App V} {st : St V} (h : Inv A st) : Inv A (settle A st) :=
  stab_ind (P := Inv A) (fun _ _ h e => inv_advance h e) _ _ h

theorem inv_step {A : App V} {st : St V} (h : Inv A st) (e : Event V) : Inv A (step A st e) := by
  cases e with
  | update t ws =>
    simp only [step]
    split
    · exact inv_settle (inv_validate (core_addBatch h.core t ws) (wq_congr h.wq rfl rfl rfl rfl))
    · exact h
  | settle x o =>
    simp only [step]
    split
    · exact inv_settle ⟨core_post (core_record h.core x o), bok_post (bok_record h.bok x o), wq_post⟩
    · exact h

/-- The invariants hold in every reachable state, and no batch is left that could be merged or committed
  (sec-async-commit, sec-createboundarycontent). -/
theorem reach_inv {A : App V} {st : St V} (h : Reach A st) : Inv A st ∧ advance A st = none := by
  induction h with
  | init => exact ⟨inv_init A, by simp [advance, init, post, mounted, findConflict]⟩
  | step e _ ih =>
    refine ⟨inv_step ih.1 e, ?_⟩
    cases e with
    | update t ws =>
      simp only [step]
      split
      · exact stab_quiet _ _ (Nat.le_refl _)
      · exact ih.2
    | settle x o =>
      simp only [step]
      split
      · exact stab_quiet _ _ (Nat.le_refl _)
      · exact ih.2

end SvelteAsync.Full.Pkg08Async07
