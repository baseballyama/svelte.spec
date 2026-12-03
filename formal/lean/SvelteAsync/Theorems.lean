/-
  Annex D.9 (SvelteAsync): the main theorems (sec-annex-d-async-theorems). Every theorem holds for
  every value type, every program (deriveds, requests, template) and every list of inputs; the
  outcomes of the asynchronous operations are arbitrary (they are inputs of the machine).
-/
import SvelteAsync.Invariants

namespace SvelteAsync

open SvelteReactivity (Sig)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Glitch freedom across batches -/

/-- **No torn reads** (async.batch.atomic, async.batch.wait, async.batch.commit; the property that
  sec-async-batches states for the DOM: it "never shows a state in which some content reflects a
  change while other content that depends on the same change is still waiting"). In every
  reachable state, the DOM is either not inserted or shows the committed state, and every
  committed value of an async expression was computed by a run whose request read exactly the
  committed values of the signals it read; its request is therefore the request evaluated on
  the committed source values. -/
theorem no_torn_reads (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) :
    (st.dom = none ∨ st.dom = some (renderWith A (sigma A st) st.shown)) ∧
    ∀ j c, st.shown j = some c →
      j < A.nA ∧ (∀ p ∈ c.deps, ov A (sigma A st) p.1 = p.2) ∧
        c.req = (A.areq j).eval (ov A (sigma A st)) := by
  obtain ⟨hb, _, _⟩ := reach_inv A hA h
  refine ⟨hb.dom, ?_⟩
  intro j c hc
  obtain ⟨hj, o, hd, hq⟩ := hb.shownWF j c hc
  have hcoh := hb.coh j c hc
  refine ⟨hj, (cons_iff _ _).mp hcoh, ?_⟩
  rw [hq]
  rw [hd] at hcoh
  exact (eval_of_cons o _ _ hcoh).symm

/-- **The root content waits** (async.initial.root-waits): once the DOM is inserted, every async
  expression has a committed value. -/
theorem root_waits (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st)
    (hd : st.dom ≠ none) : ∀ j < A.nA, ∃ c, st.shown j = some c := by
  intro j hj
  have := (reach_inv A hA h).1.mount hd j hj
  cases hs : st.shown j with
  | none => rw [hs] at this; cases this
  | some c => exact ⟨c, rfl⟩

/-! ## Commits -/

/-- **No batch is left without pending work** (sec-settlerun step 5, sec-annex-d-async-variants):
  in every reachable state, every batch that is not committed and is not a fork has a pending run.
  After every input, a batch whose work is done has been committed, or merged into the nearest
  earlier batch that is not a fork and writes a source it writes; a merged batch is committed only
  with that batch, once all of its work is done. This is async.batch.commit only for the batches
  that are not merged: a merged batch waits for the earlier batch's work, even work that does not
  depend on its own writes, as in the reference implementation (sec-annex-d-async-variants). -/
theorem pending_or_committed (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) :
    ∀ b ∈ st.bs, b.fork = false → ∃ r ∈ b.runs, r.out = none := by
  intro b hb hf
  have := (reach_inv A hA h).2.2 b hb
  unfold ready at this
  simp only [hf, Bool.not_false, Bool.true_and, List.all_eq_false] at this
  obtain ⟨r, hr, hn⟩ := this
  refine ⟨r, hr, ?_⟩
  cases ho : r.out with
  | none => rfl
  | some _ => rw [ho] at hn; simp at hn

/-- **No lost updates** (async.batch.commit, async.batch.supersede, async.fork.commit-order): when
  every run of every batch has settled, every batch that is not a fork has been committed, and the
  value of every source is the value of the write to it, among all the writes made by updates and
  by committed forks (`hist`), of the latest batch, whatever the order in which the promises
  settled. That the write of the latest batch wins is how `latest` reads the committed writes (the
  definition of the model, sec-async-commit), not a consequence; what the theorem proves is that no
  write recorded in `hist` is missing from the committed writes and that no batch is left. It says
  nothing about the intermediate states (async.batch.overlap), which only `Examples.lean` checks. -/
theorem no_lost_updates (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st)
    (hset : ∀ b ∈ st.bs, ∀ r ∈ b.runs, r.out.isSome = true) :
    (∀ b ∈ st.bs, b.fork = true) ∧ ∀ i,
      ((∀ w ∈ st.hist, w.src ≠ i) ∧ sigma A st i = A.init i) ∨
      (∃ w ∈ st.hist, w.src = i ∧ sigma A st i = w.val ∧ ∀ w' ∈ st.hist, w'.src = i → w'.bid ≤ w.bid) := by
  obtain ⟨hb, _, hnr⟩ := reach_inv A hA h
  have hforks : ∀ b ∈ st.bs, b.fork = true := by
    intro b hbm
    have := hnr b hbm
    unfold ready at this
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', List.all_eq_false] at this
    rcases this with hf | ⟨r, hr, hn⟩
    · exact hf
    · have := hset b hbm r hr; simp [this] at hn
  refine ⟨hforks, ?_⟩
  have hreal : realWs st = [] := by
    unfold realWs
    have : st.bs.filter (fun b => !b.fork) = [] := by
      rw [List.filter_eq_nil_iff]
      intro b hbm; simp [hforks b hbm]
    rw [this]; rfl
  intro i
  unfold sigma srcVal
  cases hl : latest st.done i with
  | none =>
    left
    refine ⟨?_, rfl⟩
    intro w hw hs
    obtain ⟨w', hw', hs', _⟩ := hb.h2 w hw
    rw [hreal, List.append_nil] at hw'
    exact latest_none hl w' hw' (hs'.trans hs)
  | some w =>
    right
    obtain ⟨hw, hs, hmax⟩ := latest_spec hl
    refine ⟨w, hb.h1 w hw, hs, rfl, ?_⟩
    intro w' hw' hs'
    obtain ⟨w'', hw'', hs'', hle⟩ := hb.h2 w' hw'
    rw [hreal, List.append_nil] at hw''
    exact Nat.le_trans hle (hmax w'' hw'' (hs''.trans hs'))

/-! ## Outcomes that are ignored -/

theorem revalJ_id (A : App V) (shown : Nat → Option (Shown V)) (ot o : Sig → V) (b : Batch V) (j : Nat)
    (h : okJ shown ot o b j) : revalJ A shown ot o b j = (b, []) := by
  unfold okJ at h
  unfold revalJ
  cases hr : ownRun b j with
  | some r =>
    rw [hr] at h
    simp only
    split
    · rfl
    · next hc => exact absurd h hc
  | none =>
    rw [hr] at h
    obtain ⟨c, hc, hcc⟩ := h
    unfold startJ
    rw [hc]
    simp only
    split
    · rfl
    · next hn => exact absurd hcc hn

theorem revalB_id (A : App V) (st : St V) (b : Batch V)
    (h : ∀ j < A.nA, okJ st.shown (ov A (ownView A st b)) (ov A (view A st b)) b j) :
    revalB A st b = (b, []) := by
  unfold revalB
  simp only
  have : ∀ (L : List Nat) (e : List Ev), (∀ j ∈ L, j < A.nA) →
      L.foldl (fun acc j =>
          let p := revalJ A st.shown (ov A (ownView A st b)) (ov A (view A st b)) acc.1 j; (p.1, acc.2 ++ p.2))
        (b, e) = (b, e) := by
    intro L
    induction L with
    | nil => intro e _; rfl
    | cons j L ih =>
      intro e hL
      simp only [List.foldl_cons]
      rw [revalJ_id A _ _ _ b j (h j (hL j (by simp)))]
      simp only [List.append_nil]
      exact ih e (fun x hx => hL x (by simp [hx]))
  exact this _ [] (fun j hj => List.mem_range.mp hj)

theorem revalAll_id (A : App V) (st : St V) (h : Valid A st) : revalAll A st = st := by
  unfold revalAll
  have hm : st.bs.map (revalB A st) = st.bs.map (fun b => (b, [])) :=
    List.map_congr_left (fun b hb => revalB_id A st b (h b hb))
  rw [hm]
  have hf : ∀ (l : List (Batch V)), (List.map (fun _ => ([] : List Ev)) l).flatten = [] := by
    intro l; induction l <;> simp_all
  simp only [List.map_map, Function.comp_def, hf, List.append_nil, List.map_id']

theorem stab_id (A : App V) (st : St V) (h : NoReady st) : ∀ n, stab A n st = st
  | 0 => rfl
  | n + 1 => by
    unfold stab
    have : st.bs.find? ready = none := by
      rw [List.find?_eq_none]
      intro b hb; simp [h b hb]
    rw [this]

/-- **Obsolete outcomes are ignored** (async.expr.destroyed, async.batch.supersede,
  async.abort.discard-outcome, sec-settlerun step 2): in a reachable state, the settlement of a
  promise whose run is not pending in a batch (it was made obsolete by a later run in its batch,
  by a merge, by a commit that made its batch validate again, or by `discard()`) changes nothing. -/
theorem obsolete_ignored (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) (r : Rid) (v : V)
    (hr : ∀ b ∈ st.bs, ∀ x ∈ b.runs, x.rid = r → x.out.isSome = true) :
    step A st (.resolve r v) = st := by
  obtain ⟨_, hV, hnr⟩ := reach_inv A hA h
  have hpre : pre st (.resolve r v) = st := by
    simp only [pre]
    have : st.bs.map (resolveIn r v) = st.bs := by
      conv => rhs; rw [← List.map_id st.bs]
      apply List.map_congr_left
      intro b hb
      unfold resolveIn
      have : b.runs.map (fun x => if x.rid = r ∧ x.out = none then { x with out := some v } else x) = b.runs := by
        conv => rhs; rw [← List.map_id b.runs]
        apply List.map_congr_left
        intro x hx
        split
        · next hc =>
          have := hr b hb x hx hc.1
          rw [hc.2] at this; cases this
        · rfl
      rw [this]
      rfl
    rw [this]
  unfold step
  rw [hpre, revalAll_id A st hV]
  exact stab_id A st hnr _

/-! ## The DOM changes only when a batch is committed -/

/-- A function on states that appends to the log, and changes the committed values and the DOM
  only when it appends a commit; once inserted, the DOM stays inserted (async.batch.wait,
  sec-annex-d-async-theorems). -/
def Quiet (f : St V → St V) : Prop :=
  ∀ st, ∃ ext, (f st).log = st.log ++ ext ∧ ((f st).dom = st.dom ∨ (f st).dom.isSome = true) ∧
    ((∀ ids, Ev.commit ids ∉ ext) →
      (f st).done = st.done ∧ (f st).shown = st.shown ∧ (f st).dom = st.dom)

theorem quiet_comp {f g : St V → St V} (hf : Quiet f) (hg : Quiet g) : Quiet (fun st => g (f st)) := by
  intro st
  obtain ⟨e1, h1, d1, q1⟩ := hf st
  obtain ⟨e2, h2, d2, q2⟩ := hg (f st)
  refine ⟨e1 ++ e2, by rw [h2, h1, List.append_assoc], ?_, ?_⟩
  · rcases d2 with d2 | d2
    · rw [d2]; exact d1
    · exact Or.inr d2
  · intro hn
    obtain ⟨a1, b1, c1⟩ := q1 (fun ids hm => hn ids (List.mem_append_left _ hm))
    obtain ⟨a2, b2, c2⟩ := q2 (fun ids hm => hn ids (List.mem_append_right _ hm))
    exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩

theorem quiet_of (f : St V → St V) (h : ∀ st, (∃ ext, (f st).log = st.log ++ ext) ∧
    (f st).done = st.done ∧ (f st).shown = st.shown ∧ (f st).dom = st.dom) : Quiet f := by
  intro st
  obtain ⟨⟨ext, he⟩, h1, h2, h3⟩ := h st
  exact ⟨ext, he, Or.inl h3, fun _ => ⟨h1, h2, h3⟩⟩

theorem quiet_revalAll (A : App V) : Quiet (revalAll A) :=
  quiet_of _ (fun _ => ⟨⟨_, rfl⟩, rfl, rfl, rfl⟩)

theorem quiet_commitB (A : App V) (c : Batch V) : Quiet (fun st => commitB A st c) := by
  intro st
  refine ⟨[.commit c.ids], rfl, Or.inr rfl, ?_⟩
  intro hn
  exact absurd (List.mem_singleton_self _) (hn c.ids)

theorem quiet_mergeSt (a c : Batch V) : Quiet (fun st => mergeSt st a c) :=
  quiet_of _ (fun _ => ⟨⟨_, rfl⟩, rfl, rfl, rfl⟩)

theorem quiet_advance (A : App V) (c : Batch V) : Quiet (fun st => advance A st c) := by
  intro st
  unfold advance
  cases A.variant with
  | model =>
    simp only
    cases nearest st.bs c with
    | some a => exact quiet_comp (quiet_mergeSt a c) (quiet_revalAll A) st
    | none => exact quiet_comp (quiet_commitB A c) (quiet_revalAll A) st
  | literal =>
    simp only
    unfold advanceLit
    simp only
    refine ⟨(((st.bs.filter (fun a => absorbs c a && decide (a.id ≠ c.id))).map (·.runs)).flatten.map
        (fun r => Ev.abort r.rid)) ++ [Ev.commit (List.foldl absorb c
      (st.bs.filter (fun a => absorbs c a && decide (a.id ≠ c.id)))).ids], ?_, Or.inr ?_, ?_⟩
    · simp [commitB]
    · simp [commitB]
    · intro hn
      exact absurd (List.mem_append_right _ (List.mem_singleton_self _)) (hn _)

theorem quiet_stab (A : App V) : ∀ n, Quiet (stab A n)
  | 0 => quiet_of _ (fun _ => ⟨⟨[], by simp [stab]⟩, rfl, rfl, rfl⟩)
  | n + 1 => by
    intro st
    unfold stab
    cases st.bs.find? ready with
    | none => exact ⟨[], by simp, Or.inl rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
    | some c => exact quiet_comp (quiet_advance A c) (quiet_stab A n) st

theorem quiet_pre (e : Event V) : Quiet (fun st => pre st e) := by
  apply quiet_of
  intro st
  cases e with
  | update t ws => simp only [pre]; split <;> exact ⟨⟨[], by simp [addBatch]⟩, rfl, rfl, rfl⟩
  | fork t ws => simp only [pre]; split <;> exact ⟨⟨[], by simp [addBatch]⟩, rfl, rfl, rfl⟩
  | commitFork t =>
    simp only [pre]
    cases findFork st t with
    | none => exact ⟨⟨[], by simp⟩, rfl, rfl, rfl⟩
    | some f => exact ⟨⟨_, rfl⟩, rfl, rfl, rfl⟩
  | discard t =>
    simp only [pre]
    cases findFork st t with
    | none => exact ⟨⟨[], by simp⟩, rfl, rfl, rfl⟩
    | some f => exact ⟨⟨_, rfl⟩, rfl, rfl, rfl⟩
  | resolve r v => exact ⟨⟨[], by simp [pre]⟩, rfl, rfl, rfl⟩

theorem quiet_step (A : App V) (e : Event V) : Quiet (fun st => step A st e) := by
  have hs : Quiet (settle A) := fun st => quiet_stab A (realCount st) st
  exact quiet_comp (quiet_comp (quiet_pre e) (quiet_revalAll A)) hs

/-- **Updates wait for their batch** (async.batch.wait, async.batch.effects, async.fork.speculative):
  an input that commits no batch changes neither the committed state nor the DOM; this holds for
  every state and both variants. -/
theorem step_wait (A : App V) (st : St V) (e : Event V) :
    ∃ ext, (step A st e).log = st.log ++ ext ∧
      ((∀ ids, Ev.commit ids ∉ ext) →
        (step A st e).done = st.done ∧ (step A st e).shown = st.shown ∧ (step A st e).dom = st.dom) := by
  obtain ⟨ext, h1, _, h3⟩ := quiet_step A e st
  exact ⟨ext, h1, h3⟩

/-- **Atomic application** (async.batch.atomic, async.batch.commit): when an input changes the DOM,
  it commits a batch, and the DOM then shows the whole committed state: every node at once, with
  the async values computed from the committed sources (`no_torn_reads`). -/
theorem batch_atomic (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) (e : Event V)
    (hd : (step A st e).dom ≠ st.dom) :
    (∃ ext ids, (step A st e).log = st.log ++ ext ∧ Ev.commit ids ∈ ext) ∧
      (step A st e).dom = some (renderWith A (sigma A (step A st e)) (step A st e).shown) := by
  obtain ⟨ext, h1, h2, h3⟩ := quiet_step A e st
  refine ⟨?_, ?_⟩
  · refine Classical.byContradiction (fun hn => ?_)
    have : ∀ ids, Ev.commit ids ∉ ext := fun ids hm => hn ⟨ext, ids, h1, hm⟩
    exact hd (h3 this).2.2
  · rcases h2 with h2 | h2
    · exact absurd h2 hd
    · rcases (no_torn_reads A hA (Reach.step e h)).1 with h4 | h4
      · rw [h4] at h2; cases h2
      · exact h4

end SvelteAsync
