/-
  Annex D.9 (SvelteAsync): forks that are not committed have no observable effect
  (sec-annex-d-async-theorems, sec-async-fork). The proof is a simulation: a state with a fork
  created at time `t` is related to the state of the same inputs without the fork (`Rel`), and every
  operation of the machine preserves the relation.
-/
import SvelteAsync.Theorems

namespace SvelteAsync

open SvelteReactivity (Sig)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The batches other than the one created at time `t` (sec-annex-d-async-theorems, the simulation
  `Rel`). -/
def fl (t : Nat) (bs : List (Batch V)) : List (Batch V) := bs.filter (fun b => decide (b.id ≠ t))

/-- An input that does not refer to the fork created at time `t`, and that creates its batch, if any,
  after it (sec-async-fork: the methods `commit()` and `discard()` of other forks, updates, other
  forks, and the settlement of any promise). -/
def Avoids (t : Nat) : Event V → Prop
  | .update t' _ => t < t'
  | .fork t' _ => t < t'
  | .commitFork t' => t' ≠ t
  | .discard t' => t' ≠ t
  | .resolve _ _ => True

/-- The relation between a state `sf` in which the fork created at time `t` exists (or has existed and
  was discarded) and the state `sn` of the same inputs without it: they have the same committed
  writes, committed values, DOM and history, the same batches besides the fork, and the batch of time
  `t`, if any, is a fork that is neither committed nor discarded (async.fork.speculative,
  async.fork.discard, sec-annex-d-async-theorems). -/
structure Rel (t : Nat) (sf sn : St V) : Prop where
  done : sf.done = sn.done
  shown : sf.shown = sn.shown
  dom : sf.dom = sn.dom
  hist : sf.hist = sn.hist
  bs : fl t sf.bs = sn.bs
  fork : ∀ b ∈ sf.bs, b.id = t → b.fork = true
  clock : sf.clock = max sn.clock (t + 1)

/-! ## Lists of batches without the fork -/

theorem fl_map (t : Nat) (f : Batch V → Batch V) (hf : ∀ b, (f b).id = b.id) (bs : List (Batch V)) :
    fl t (bs.map f) = (fl t bs).map f := by
  unfold fl
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro b _
  simp [hf b]

theorem filter_fl (t : Nat) (p : Batch V → Bool) (bs : List (Batch V))
    (h : ∀ b ∈ bs, p b = true → b.id ≠ t) : (fl t bs).filter p = bs.filter p := by
  unfold fl
  rw [List.filter_filter]
  apply List.filter_congr
  intro b hb
  by_cases hp : p b = true
  · simp [hp, h b hb hp]
  · simp [hp]

theorem fl_filter_comm (t : Nat) (q : Batch V → Bool) (bs : List (Batch V)) :
    fl t (bs.filter q) = (fl t bs).filter q := by
  unfold fl
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro b _
  exact Bool.and_comm _ _

theorem find?_fl (t : Nat) (p : Batch V → Bool) :
    ∀ (bs : List (Batch V)), (∀ b ∈ bs, p b = true → b.id ≠ t) → (fl t bs).find? p = bs.find? p
  | [], _ => rfl
  | b :: bs, h => by
    unfold fl
    by_cases hp : p b = true
    · have hid : b.id ≠ t := h b (by simp) hp
      rw [List.filter_cons_of_pos (by simpa using hid), List.find?_cons_of_pos hp,
        List.find?_cons_of_pos hp]
    · rw [List.find?_cons_of_neg hp]
      by_cases hid : b.id ≠ t
      · rw [List.filter_cons_of_pos (by simpa using hid), List.find?_cons_of_neg hp]
        exact find?_fl t p bs (fun x hx => h x (by simp [hx]))
      · rw [List.filter_cons_of_neg (by simpa using hid)]
        exact find?_fl t p bs (fun x hx => h x (by simp [hx]))

theorem mem_fl {t : Nat} {bs : List (Batch V)} {b : Batch V} (h : b ∈ fl t bs) : b ∈ bs ∧ b.id ≠ t := by
  unfold fl at h
  simpa using h

/-- A batch whose id is not `t`, or that is not a fork, is not the fork. -/
theorem Rel.ne {t : Nat} {sf sn : St V} (R : Rel t sf sn) {b : Batch V} (hb : b ∈ sf.bs)
    (hf : b.fork = false) : b.id ≠ t := by
  intro he
  have := R.fork b hb he
  rw [hf] at this; cases this

theorem Rel.folded_eq {t : Nat} {sf sn : St V} (R : Rel t sf sn) (b : Batch V) :
    folded sf b = folded sn b := by
  unfold SvelteAsync.folded
  rw [← R.bs, filter_fl]
  intro a ha he
  apply R.ne ha
  unfold earlierInter at he
  cases hf : a.fork with
  | false => rfl
  | true => simp [hf] at he

theorem Rel.view_eq {t : Nat} {sf sn : St V} (A : App V) (R : Rel t sf sn) (b : Batch V) :
    view A sf b = view A sn b := by
  unfold SvelteAsync.view
  rw [R.folded_eq b, R.done]

theorem Rel.ownView_eq {t : Nat} {sf sn : St V} (A : App V) (R : Rel t sf sn) (b : Batch V) :
    ownView A sf b = ownView A sn b := by
  unfold SvelteAsync.ownView
  rw [R.done]

theorem Rel.revalB_eq {t : Nat} {sf sn : St V} (A : App V) (R : Rel t sf sn) (b : Batch V) :
    revalB A sf b = revalB A sn b := by
  unfold SvelteAsync.revalB
  rw [R.view_eq A b, R.ownView_eq A b, R.shown]

theorem Rel.realCount_eq {t : Nat} {sf sn : St V} (R : Rel t sf sn) : realCount sf = realCount sn := by
  unfold SvelteAsync.realCount
  rw [← R.bs, filter_fl]
  intro b hb hf
  exact R.ne hb (by simpa using hf)

/-! ## Every operation preserves the relation -/

theorem revalB_id_eq (A : App V) (st : St V) (b : Batch V) : (revalB A st b).1.id = b.id := by
  have := revalB_skel A st b
  unfold skel at this
  exact (Prod.mk.inj this).1

theorem revalB_fork_eq (A : App V) (st : St V) (b : Batch V) : (revalB A st b).1.fork = b.fork := by
  have := revalB_skel A st b
  unfold skel at this
  simp only [Prod.mk.injEq] at this
  exact this.2.2.2

theorem rel_revalAll (A : App V) {t : Nat} {sf sn : St V} (R : Rel t sf sn) :
    Rel t (revalAll A sf) (revalAll A sn) where
  done := R.done
  shown := R.shown
  dom := R.dom
  hist := R.hist
  bs := by
    simp only [revalAll, List.map_map]
    rw [fl_map t (Prod.fst ∘ revalB A sf) (fun b => revalB_id_eq A sf b), R.bs]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply]
    rw [R.revalB_eq A b]
  fork := by
    intro b hb he
    simp only [revalAll, List.map_map, List.mem_map, Function.comp_apply] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    rw [revalB_fork_eq]
    exact R.fork b0 hb0 (by rw [← he, revalB_id_eq])
  clock := R.clock

theorem rel_commitB (A : App V) {t : Nat} {sf sn : St V} (R : Rel t sf sn) (c : Batch V) :
    Rel t (commitB A sf c) (commitB A sn c) := by
  have hshown : commitShown sf c = commitShown sn c := by
    funext j; unfold commitShown; rw [R.shown]
  refine ⟨?_, ?_, ?_, R.hist, ?_, ?_, R.clock⟩
  · simp [commitB, R.done]
  · simp [commitB, hshown]
  · simp only [commitB, render, sigma, R.done, hshown]
  · simp only [commitB]
    rw [fl_filter_comm, R.bs]
  · intro b hb he
    simp only [commitB, List.mem_filter] at hb
    exact R.fork b hb.1 he

theorem rel_mergeSt {t : Nat} {sf sn : St V} (R : Rel t sf sn) (a c : Batch V) (ha : a.id ≠ t) :
    Rel t (mergeSt sf a c) (mergeSt sn a c) := by
  have hid : ∀ x : Batch V, (if x.id = a.id then mergeInto a c else x).id = x.id := by
    intro x
    split
    · next h => simp [mergeInto, h]
    · rfl
  refine ⟨R.done, R.shown, R.dom, R.hist, ?_, ?_, R.clock⟩
  · simp only [mergeSt]
    rw [fl_map t _ hid, fl_filter_comm, R.bs]
  · intro b hb he
    simp only [mergeSt, List.mem_map, List.mem_filter] at hb
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hb
    have hxt : x.id = t := by rw [← hid x]; exact he
    have hxa : ¬ x.id = a.id := fun h => ha (h ▸ hxt)
    simp only [hxa, ↓reduceIte]
    exact R.fork x hx hxt

theorem Rel.nearest_eq {t : Nat} {sf sn : St V} (R : Rel t sf sn) (c : Batch V) :
    nearest sf.bs c = nearest sn.bs c := by
  unfold SvelteAsync.nearest
  rw [← R.bs, filter_fl]
  intro a ha he
  apply R.ne ha
  unfold earlierInter at he
  cases hf : a.fork with
  | false => rfl
  | true => simp [hf] at he

theorem rel_advance (A : App V) (hA : A.variant = .model) {t : Nat} {sf sn : St V} (R : Rel t sf sn)
    (c : Batch V) : Rel t (advance A sf c) (advance A sn c) := by
  unfold advance
  rw [hA]
  simp only
  rw [R.nearest_eq c]
  cases hn : nearest sn.bs c with
  | some a =>
    simp only
    have ha : a ∈ sn.bs := by
      unfold nearest at hn
      exact (List.mem_filter.mp (List.mem_of_getLast? hn)).1
    rw [← R.bs] at ha
    exact rel_revalAll A (rel_mergeSt R a c (mem_fl ha).2)
  | none => exact rel_revalAll A (rel_commitB A R c)

theorem rel_stab (A : App V) (hA : A.variant = .model) {t : Nat} :
    ∀ (n : Nat) {sf sn : St V}, Rel t sf sn → Rel t (stab A n sf) (stab A n sn)
  | 0, _, _, R => R
  | n + 1, sf, sn, R => by
    have hf : sf.bs.find? ready = sn.bs.find? ready := by
      rw [← R.bs, find?_fl]
      intro b hb hr
      exact R.ne hb (ready_fork hr)
    unfold stab
    rw [hf]
    cases hc : sn.bs.find? ready with
    | none => exact R
    | some c =>
      exact rel_stab A hA n (rel_advance A hA R c)

theorem rel_settle (A : App V) (hA : A.variant = .model) {t : Nat} {sf sn : St V} (R : Rel t sf sn) :
    Rel t (settle A sf) (settle A sn) := by
  unfold settle
  rw [R.realCount_eq]
  exact rel_stab A hA _ R

theorem rel_addBatch {t : Nat} {sf sn : St V} (R : Rel t sf sn) (t' : Nat) (ws : List (Nat × V))
    (fork : Bool) (ht : t < t') : Rel t (addBatch sf t' ws fork) (addBatch sn t' ws fork) := by
  have hne : (newBatch t' ws fork : Batch V).id ≠ t := by simp [newBatch]; omega
  refine ⟨R.done, R.shown, R.dom, ?_, ?_, ?_, ?_⟩
  · simp [addBatch, R.hist]
  · simp only [addBatch, fl, List.filter_append]
    rw [← R.bs]
    simp [fl, hne]
  · intro b hb he
    simp only [addBatch, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact R.fork b hb he
    · exact absurd he hne
  · simp only [addBatch]; omega

theorem rel_pre {t : Nat} {sf sn : St V} (R : Rel t sf sn) (e : Event V) (he : Avoids t e) :
    Rel t (pre sf e) (pre sn e) := by
  cases e with
  | update t' ws =>
    simp only [Avoids] at he
    simp only [pre]
    have hc : (sf.clock ≤ t') ↔ (sn.clock ≤ t') := by rw [R.clock]; omega
    by_cases h : sn.clock ≤ t'
    · simp only [hc.mpr h, h, ↓reduceIte]; exact rel_addBatch R t' ws false he
    · have h' : ¬ sf.clock ≤ t' := fun h' => h (hc.mp h')
      simp only [h, h', ↓reduceIte]; exact R
  | fork t' ws =>
    simp only [Avoids] at he
    simp only [pre]
    have hc : (sf.clock ≤ t') ↔ (sn.clock ≤ t') := by rw [R.clock]; omega
    by_cases h : sn.clock ≤ t'
    · simp only [hc.mpr h, h, ↓reduceIte]; exact rel_addBatch R t' ws true he
    · have h' : ¬ sf.clock ≤ t' := fun h' => h (hc.mp h')
      simp only [h, h', ↓reduceIte]; exact R
  | commitFork t' =>
    simp only [Avoids] at he
    have hf : findFork sf t' = findFork sn t' := by
      unfold findFork
      rw [← R.bs, find?_fl]
      intro b _ hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      rw [hb.2]; exact he
    simp only [pre]
    rw [hf]
    cases findFork sn t' with
    | none => exact R
    | some f =>
      have hid : ∀ b : Batch V, (if b.id = t' then { b with fork := false } else b).id = b.id := by
        intro b; split <;> rfl
      refine ⟨R.done, R.shown, R.dom, by simp [R.hist], ?_, ?_, R.clock⟩
      · simp only
        rw [fl_map t _ hid, R.bs]
      · intro b hb hbt
        simp only [List.mem_map] at hb
        obtain ⟨x, hx, rfl⟩ := hb
        have hxt : x.id = t := by rw [← hid x]; exact hbt
        have : ¬ x.id = t' := fun h => he (h.symm.trans hxt)
        simp only [this, ↓reduceIte]
        exact R.fork x hx hxt
  | discard t' =>
    simp only [Avoids] at he
    have hf : findFork sf t' = findFork sn t' := by
      unfold findFork
      rw [← R.bs, find?_fl]
      intro b _ hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      rw [hb.2]; exact he
    simp only [pre]
    rw [hf]
    cases findFork sn t' with
    | none => exact R
    | some f =>
      refine ⟨R.done, R.shown, R.dom, R.hist, ?_, ?_, R.clock⟩
      · simp only
        rw [fl_filter_comm, R.bs]
      · intro b hb hbt
        simp only [List.mem_filter] at hb
        exact R.fork b hb.1 hbt
  | resolve r v =>
    have hid : ∀ b : Batch V, (resolveIn r v b).id = b.id := fun _ => rfl
    refine ⟨R.done, R.shown, R.dom, R.hist, ?_, ?_, R.clock⟩
    · simp only [pre]
      rw [fl_map t _ hid, R.bs]
    · intro b hb hbt
      simp only [pre, List.mem_map] at hb
      obtain ⟨x, hx, rfl⟩ := hb
      exact R.fork x hx hbt

theorem rel_step (A : App V) (hA : A.variant = .model) {t : Nat} {sf sn : St V} (R : Rel t sf sn)
    (e : Event V) (he : Avoids t e) : Rel t (step A sf e) (step A sn e) :=
  rel_settle A hA (rel_revalAll A (rel_pre R e he))

theorem rel_exec (A : App V) (hA : A.variant = .model) {t : Nat} :
    ∀ (es : List (Event V)) {sf sn : St V}, Rel t sf sn → (∀ e ∈ es, Avoids t e) →
      Rel t (exec A sf es) (exec A sn es)
  | [], _, _, R, _ => R
  | e :: es, _, _, R, h =>
    rel_exec A hA es (rel_step A hA R e (h e (by simp))) (fun x hx => h x (by simp [hx]))

/-! ## Creating a fork -/

theorem reach_exec (A : App V) {st : St V} (h : Reach A st) :
    ∀ es : List (Event V), Reach A (exec A st es)
  | [] => h
  | e :: es => reach_exec A (Reach.step e h) es

/-- In a reachable state, validating the batches and the settlement loop change nothing. -/
theorem settle_revalAll_id (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) :
    settle A (revalAll A st) = st := by
  obtain ⟨_, hV, hN⟩ := reach_inv A hA h
  rw [revalAll_id A st hV]
  exact stab_id A st hN _

theorem rel_fork (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) {t : Nat}
    (ht : st.clock ≤ t) (ws : List (Nat × V)) : Rel t (step A st (.fork t ws)) st := by
  have hfresh := (reach_inv A hA h).1.fresh
  have R0 : Rel t (pre st (.fork t ws)) st := by
    simp only [pre, ht, ↓reduceIte]
    refine ⟨rfl, rfl, rfl, by simp [addBatch], ?_, ?_, by simp [addBatch]; omega⟩
    · simp only [addBatch, fl, List.filter_append]
      have : st.bs.filter (fun b => decide (b.id ≠ t)) = st.bs := by
        rw [List.filter_eq_self]
        intro b hb
        have := hfresh b hb
        simp only [decide_eq_true_eq]; omega
      rw [this]
      simp [newBatch]
    · intro b hb he
      simp only [addBatch, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · have := hfresh b hb; omega
      · rfl
  have := rel_settle A hA (rel_revalAll A R0)
  rw [settle_revalAll_id A hA h] at this
  exact this

/-! ## No batch of a given time -/

/-- No batch has id `t` (sec-annex-d-async-theorems: after `discard()`, no batch of the fork is
  left). -/
def NoId (t : Nat) (st : St V) : Prop := ∀ b ∈ st.bs, b.id ≠ t

theorem noId_revalAll (A : App V) {t : Nat} {st : St V} (h : NoId t st) : NoId t (revalAll A st) := by
  intro b hb
  simp only [revalAll, List.map_map, List.mem_map, Function.comp_apply] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  rw [revalB_id_eq]; exact h b0 hb0

theorem noId_advance (A : App V) {t : Nat} {st : St V} (h : NoId t st) (c : Batch V) :
    NoId t (advance A st c) := by
  unfold advance
  cases A.variant with
  | model =>
    simp only
    cases nearest st.bs c with
    | some a =>
      apply noId_revalAll
      intro b hb
      simp only [mergeSt, List.mem_map, List.mem_filter] at hb
      obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hb
      split
      · next he => simp only [mergeInto]; rw [← he]; exact h x hx
      · exact h x hx
    | none =>
      apply noId_revalAll
      intro b hb
      simp only [commitB, List.mem_filter] at hb
      exact h b hb.1
  | literal =>
    simp only [advanceLit, commitB]
    intro b hb
    simp only [List.mem_filter] at hb
    exact h b hb.1.1

theorem noId_stab (A : App V) {t : Nat} : ∀ (n : Nat) {st : St V}, NoId t st → NoId t (stab A n st)
  | 0, _, h => h
  | n + 1, st, h => by
    unfold stab
    cases hc : st.bs.find? ready with
    | none => exact h
    | some c => exact noId_stab A n (noId_advance A h c)

theorem exec_append_single (A : App V) :
    ∀ (st : St V) (es : List (Event V)) (e : Event V), exec A st (es ++ [e]) = step A (exec A st es) e
  | _, [], _ => rfl
  | st, x :: es, e => exec_append_single A (step A st x) es e

/-! ## The theorems -/

/-- **A fork is speculative** (async.fork.speculative, async.fork.reverted): in a reachable state,
  creating a fork changes neither the committed writes nor the committed values nor the DOM, and
  as long as it is neither committed nor discarded, every later input (`Avoids t`) has the same
  effect on them, on the history of writes and on the other batches as without the fork. -/
theorem fork_speculative (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st)
    {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V)) (es : List (Event V))
    (hes : ∀ e ∈ es, Avoids t e) :
    let sf := exec A st (.fork t ws :: es)
    let sn := exec A st es
    sf.done = sn.done ∧ sf.shown = sn.shown ∧ sf.dom = sn.dom ∧ sf.hist = sn.hist ∧
      sf.bs.filter (fun b => decide (b.id ≠ t)) = sn.bs := by
  have R := rel_exec A hA es (rel_fork A hA h ht ws) hes
  exact ⟨R.done, R.shown, R.dom, R.hist, R.bs⟩

/-- **Discarding a fork has no observable effect** (async.fork.discard): in a reachable state, a
  fork created at time `t`, followed by any inputs that do not commit or discard it and that create
  their batches after it, followed by `discard()`, leaves exactly the state that the same inputs
  leave without the fork, except for the log of abort signals and the clock: the same committed
  writes, committed values, DOM, history of writes and batches. Later updates therefore behave as
  if the fork had never existed. -/
theorem fork_discard (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st)
    {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V)) (es : List (Event V))
    (hes : ∀ e ∈ es, Avoids t e) :
    let sf := exec A st (.fork t ws :: es ++ [.discard t])
    let sn := exec A st es
    sf.done = sn.done ∧ sf.shown = sn.shown ∧ sf.dom = sn.dom ∧ sf.hist = sn.hist ∧ sf.bs = sn.bs := by
  have R := rel_exec A hA es (rel_fork A hA h ht ws) hes
  have hn := reach_exec A h es
  -- `discard()` removes the batch of time `t`
  have R1 : Rel t (pre (exec A st (.fork t ws :: es)) (.discard t)) (exec A st es) := by
    simp only [pre]
    cases hf : findFork (exec A st (.fork t ws :: es)) t with
    | none =>
      exact R
    | some f =>
      refine ⟨R.done, R.shown, R.dom, R.hist, ?_, ?_, R.clock⟩
      · simp only
        rw [← R.bs]
        unfold fl
        rw [List.filter_filter]
        apply List.filter_congr
        intro b _
        simp
      · intro b hb he
        simp only [List.mem_filter] at hb
        simp [he] at hb
  have R2 := rel_settle A hA (rel_revalAll A R1)
  rw [settle_revalAll_id A hA hn] at R2
  -- no batch of time `t` is left
  have hno : NoId t (step A (exec A st (.fork t ws :: es)) (.discard t)) := by
    have h0 : NoId t (pre (exec A st (.fork t ws :: es)) (.discard t)) := by
      intro b hb he
      simp only [pre] at hb
      cases hf : findFork (exec A st (.fork t ws :: es)) t with
      | none =>
        rw [hf] at hb
        have hfk := R.fork b hb he
        have : (exec A st (.fork t ws :: es)).bs.find? (fun b => b.fork && decide (b.id = t)) ≠ none := by
          intro hn
          rw [List.find?_eq_none] at hn
          have := hn b hb
          simp [hfk, he] at this
        exact this hf
      | some f =>
        rw [hf] at hb
        simp only [List.mem_filter] at hb
        simp [he] at hb
    exact noId_stab A _ (noId_revalAll A h0)
  have hexec : exec A st (.fork t ws :: es ++ [.discard t]) =
      step A (exec A st (.fork t ws :: es)) (.discard t) :=
    exec_append_single A st _ _
  simp only
  rw [hexec]
  refine ⟨R2.done, R2.shown, R2.dom, R2.hist, ?_⟩
  rw [← R2.bs]
  unfold fl
  change _ = List.filter (fun b => decide (b.id ≠ t))
    (step A (exec A st (.fork t ws :: es)) (.discard t)).bs
  symm
  rw [List.filter_eq_self]
  intro b hb
  exact decide_eq_true (hno b hb)

/-- **Discarding a fork aborts its evaluations** (async.abort.fork-discard): the abort signal of
  every run of the fork is aborted by `discard()`. -/
theorem discard_aborts (A : App V) (st : St V) (t : Nat) (f : Batch V) (hf : findFork st t = some f) :
    ∀ r ∈ f.runs, Ev.abort r.rid ∈ (step A st (.discard t)).log := by
  intro r hr
  obtain ⟨e1, h1, _⟩ := quiet_revalAll A (pre st (.discard t))
  obtain ⟨e2, h2, _⟩ := quiet_stab A (realCount (revalAll A (pre st (.discard t))))
    (revalAll A (pre st (.discard t)))
  have hp : (pre st (.discard t)).log = st.log ++ f.runs.map (fun r => Ev.abort r.rid) := by
    simp [pre, hf]
  show Ev.abort r.rid ∈ (settle A (revalAll A (pre st (.discard t)))).log
  unfold settle
  rw [h2, h1, hp]
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))

theorem pendingCount_eq_zero (st : St V) :
    pendingCount st = 0 ↔ ∀ b ∈ st.bs, ∀ r ∈ b.runs, r.out.isSome = true := by
  unfold pendingCount
  rw [List.sum_eq_zero_iff_forall_eq_nat]
  constructor
  · intro h b hb r hr
    have := h _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at this
    have := this r hr
    cases ho : r.out with
    | none => simp [ho] at this
    | some _ => rfl
  · intro h n hn
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro r hr
    have := h b hb r hr
    cases ho : r.out with
    | none => rw [ho] at this; cases this
    | some _ => simp

/-- **`$effect.pending()` and commits** (async.effect-pending.count, async.batch.commit): in a
  reachable state, when the count of pending runs that `$effect.pending()` reads in the root
  boundary is `0`, every batch that is not a fork has been committed; equivalently (the
  contrapositive), while a batch that is not a fork is not committed, the count is positive. The
  count can be positive when every such batch is committed: the runs of forks are counted too. -/
theorem effect_pending_zero (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) :
    pendingCount st = 0 → ∀ b ∈ st.bs, b.fork = true := by
  intro h0 b hb
  cases hf : b.fork with
  | true => rfl
  | false =>
    obtain ⟨r, hr, hn⟩ := pending_or_committed A hA h b hb hf
    have := (pendingCount_eq_zero st).mp h0 b hb r hr
    rw [hn] at this; cases this

end SvelteAsync
