/-
  Annex D.9 (SvelteAsync): the invariants of the reachable states and their preservation
  (sec-annex-d-async-invariants).
-/
import SvelteAsync.Lemmas

namespace SvelteAsync

open SvelteReactivity (Sig)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The writes of the batches that are not forks (sec-annex-d-async-invariants, `h2` and `h3`). -/
def realWs (st : St V) : List (W V) := ((st.bs.filter (fun b => !b.fork)).map (·.ws)).flatten

theorem mem_realWs {st : St V} {w : W V} : w ∈ realWs st ↔ ∃ b ∈ st.bs, b.fork = false ∧ w ∈ b.ws := by
  unfold realWs
  simp only [List.mem_flatten, List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨l, ⟨b, ⟨hb, hf⟩, rfl⟩, hw⟩
    exact ⟨b, hb, hf, hw⟩
  · rintro ⟨b, hb, hf, hw⟩
    exact ⟨b.ws, ⟨b, ⟨hb, hf⟩, rfl⟩, hw⟩

/-- The dependencies and request of a committed value, as recorded by the run that produced it
  (sec-commitbatch step 3, sec-annex-d-async-invariants). -/
def ShownWF (A : App V) (j : Nat) (c : Shown V) : Prop :=
  j < A.nA ∧ ∃ o : Sig → V, c.deps = ((A.areq j).reads o).map (fun s => (s, o s)) ∧ c.req = (A.areq j).eval o

/-- Every batch is valid (sec-annex-d-async-invariants): its current runs read the values of its
  view, and the committed value of every other expression read the values of its own view. -/
def Valid (A : App V) (st : St V) : Prop :=
  ∀ b ∈ st.bs, ∀ j < A.nA, okJ st.shown (ov A (ownView A st b)) (ov A (view A st b)) b j

/-- No batch that is not a fork is without pending work (async.batch.commit). -/
def NoReady (st : St V) : Prop := ∀ b ∈ st.bs, ready b = false

/-- The invariants that every operation preserves (sec-annex-d-async-invariants):
  * `runs`, `shownWF`: every run and every committed value records the request and the values
    that its request read with some oracle;
  * `coh`: every committed value read the committed source values (no torn read);
  * `dom`: the DOM is not inserted, or shows the committed state;
  * `mount`: once the DOM is inserted, every async expression has a committed value;
  * `ids`, `fresh`: batch ids are distinct and below the clock;
  * `h1`, `h2`, `h3`: every committed write was made, every write made is committed, pending in a
    batch that is not a fork, or replaced by a later write to the same source. -/
structure Base (A : App V) (st : St V) : Prop where
  runs : ∀ b ∈ st.bs, ∀ r ∈ b.runs, RunWF A r
  shownWF : ∀ j c, st.shown j = some c → ShownWF A j c
  coh : ∀ j c, st.shown j = some c → cons (ov A (sigma A st)) c.deps = true
  dom : st.dom = none ∨ st.dom = some (render A st)
  mount : st.dom ≠ none → ∀ j < A.nA, (st.shown j).isSome = true
  ids : (st.bs.map (·.id)).Nodup
  fresh : ∀ b ∈ st.bs, b.id < st.clock
  h1 : ∀ w ∈ st.done, w ∈ st.hist
  h2 : ∀ w ∈ st.hist, ∃ w' ∈ st.done ++ realWs st, w'.src = w.src ∧ w.bid ≤ w'.bid
  h3 : ∀ w ∈ realWs st, w ∈ st.hist

theorem nodup_id_eq {bs : List (Batch V)} (h : (bs.map (·.id)).Nodup) {a b : Batch V}
    (ha : a ∈ bs) (hb : b ∈ bs) (hid : a.id = b.id) : a = b := by
  induction bs with
  | nil => simp at ha
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd ⟨b, hb, hid.symm⟩ h.1
    · exact absurd ⟨a, ha, hid⟩ h.1
    · exact ih h.2 ha hb

/-! ## Validation of every batch -/

theorem earlierInter_skel {a a' b b' : Batch V} (ha : skel a' = skel a) (hb : skel b' = skel b) :
    earlierInter b' a' = earlierInter b a := by
  simp only [skel, Prod.mk.injEq] at ha hb
  simp [earlierInter, inter, ha.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.2.1]

theorem folded_map (st : St V) (g : Batch V → Batch V) (hg : ∀ b, skel (g b) = skel b) (b : Batch V) :
    folded { st with bs := st.bs.map g } (g b) = folded st b := by
  unfold folded
  simp only [List.filter_map, List.map_map]
  congr 1
  have h1 : (st.bs.filter (earlierInter (g b) ∘ g)) = st.bs.filter (earlierInter b) :=
    List.filter_congr (fun a _ => by simp only [Function.comp]; exact earlierInter_skel (hg a) (hg b))
  rw [h1]
  apply List.map_congr_left
  intro a _
  have := hg a
  simp only [skel, Prod.mk.injEq] at this
  simp [Function.comp, this.2.2.1]

theorem revalB_skel (A : App V) (st : St V) (b : Batch V) : skel (revalB A st b).1 = skel b :=
  (revalB_spec A st b).2.1

theorem revalAll_bs (A : App V) (st : St V) :
    (revalAll A st).bs = st.bs.map (fun b => (revalB A st b).1) := by
  simp [revalAll, List.map_map]

theorem view_revalAll (A : App V) (st : St V) (b : Batch V) :
    view A (revalAll A st) (revalB A st b).1 = view A st b := by
  unfold view
  have hws : (revalB A st b).1.ws = b.ws := by
    have := revalB_skel A st b
    simp only [skel, Prod.mk.injEq] at this
    exact this.2.2.1
  have hf : folded (revalAll A st) (revalB A st b).1 = folded st b := by
    have : revalAll A st = { revalAll A st with bs := st.bs.map (fun b => (revalB A st b).1) } := by
      rw [← revalAll_bs]
    rw [this]
    have := folded_map { revalAll A st with bs := st.bs } (fun b => (revalB A st b).1)
      (fun b => revalB_skel A st b) b
    simpa [folded] using this
  rw [hws, hf]
  rfl

theorem ownView_revalAll (A : App V) (st : St V) (b : Batch V) :
    ownView A (revalAll A st) (revalB A st b).1 = ownView A st b := by
  unfold ownView
  have hws : (revalB A st b).1.ws = b.ws := by
    have := revalB_skel A st b
    simp only [skel, Prod.mk.injEq] at this
    exact this.2.2.1
  rw [hws]
  rfl

theorem revalAll_valid (A : App V) (st : St V) : Valid A (revalAll A st) := by
  intro b' hb' j hj
  rw [revalAll_bs] at hb'
  simp only [List.mem_map] at hb'
  obtain ⟨b, _, rfl⟩ := hb'
  rw [view_revalAll, ownView_revalAll]
  exact (revalB_spec A st b).1 j hj

theorem revalAll_realWs (A : App V) (st : St V) {w : W V} : w ∈ realWs (revalAll A st) ↔ w ∈ realWs st := by
  simp only [mem_realWs, revalAll_bs, List.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hf, hw⟩
    have := revalB_skel A st b
    simp only [skel, Prod.mk.injEq] at this
    exact ⟨b, hb, this.2.2.2 ▸ hf, this.2.2.1 ▸ hw⟩
  · rintro ⟨b, hb, hf, hw⟩
    have := revalB_skel A st b
    simp only [skel, Prod.mk.injEq] at this
    exact ⟨_, ⟨b, hb, rfl⟩, this.2.2.2 ▸ hf, this.2.2.1 ▸ hw⟩

theorem revalAll_base (A : App V) (st : St V) (h : Base A st) : Base A (revalAll A st) where
  runs := by
    intro b' hb' r hr
    rw [revalAll_bs] at hb'
    simp only [List.mem_map] at hb'
    obtain ⟨b, hb, rfl⟩ := hb'
    rcases (revalB_spec A st b).2.2 r hr with hr | hr
    · exact h.runs b hb r hr
    · exact hr.1
  shownWF := h.shownWF
  coh := h.coh
  dom := h.dom
  mount := h.mount
  ids := by
    rw [revalAll_bs, List.map_map]
    have : ((fun b : Batch V => b.id) ∘ fun b => (revalB A st b).1) = (fun b => b.id) := by
      funext b
      have := revalB_skel A st b
      simp only [skel, Prod.mk.injEq] at this
      simp [this.1]
    rw [this]; exact h.ids
  fresh := by
    intro b' hb'
    rw [revalAll_bs] at hb'
    simp only [List.mem_map] at hb'
    obtain ⟨b, hb, rfl⟩ := hb'
    have := revalB_skel A st b
    simp only [skel, Prod.mk.injEq] at this
    rw [this.1]; exact h.fresh b hb
  h1 := h.h1
  h2 := by
    intro w hw
    obtain ⟨w', hw', h'⟩ := h.h2 w hw
    refine ⟨w', ?_, h'⟩
    simp only [List.mem_append] at hw' ⊢
    rcases hw' with hw' | hw'
    · exact Or.inl hw'
    · exact Or.inr ((revalAll_realWs A st).mpr hw')
  h3 := fun w hw => h.h3 w ((revalAll_realWs A st).mp hw)

/-! ## Committing and merging -/

theorem nodup_filter_ids {bs : List (Batch V)} (h : (bs.map (·.id)).Nodup) (q : Batch V → Bool) :
    ((bs.filter q).map (·.id)).Nodup :=
  List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h

theorem sigma_commitB (A : App V) (st : St V) (c : Batch V) (hf : folded st c = []) :
    sigma A (commitB A st c) = view A st c := by
  simp [sigma, view, commitB, hf]

/-- When no earlier batch is folded into the view of `c`, its own view is its view. -/
theorem ownView_of_folded (A : App V) (st : St V) (c : Batch V) (hf : folded st c = []) :
    ownView A st c = view A st c := by
  simp [ownView, view, hf]

theorem commitB_shown_some (A : App V) (st : St V) (c : Batch V)
    (hV : ∀ j < A.nA, okJ st.shown (ov A (view A st c)) (ov A (view A st c)) c j)
    (hr : ready c = true) {j : Nat} (hj : j < A.nA) :
    ∃ x, commitShown st c j = some x ∧ cons (ov A (view A st c)) x.deps = true ∧
      (commitShown st c j = st.shown j ∨ ∃ r ∈ c.runs, r.rid.expr = j ∧ x.deps = r.deps ∧ x.req = r.req) := by
  have hv := hV j hj
  unfold okJ at hv
  unfold commitShown
  cases ho : ownRun c j with
  | none =>
    rw [ho] at hv
    obtain ⟨x, hx, hc⟩ := hv
    exact ⟨x, hx, hc, Or.inl rfl⟩
  | some r =>
    rw [ho] at hv
    obtain ⟨hmem, hexpr⟩ := ownRun_mem ho
    have hout : r.out.isSome = true := by
      unfold ready at hr
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_true] at hr
      exact hr.2 r hmem
    cases hro : r.out with
    | none => rw [hro] at hout; simp at hout
    | some v =>
      refine ⟨⟨r.rid, r.req, v, r.deps⟩, ?_, hv, Or.inr ⟨r, hmem, hexpr, rfl, rfl⟩⟩
      simp [hro]

theorem commitB_base (A : App V) (st : St V) (c : Batch V) (h : Base A st)
    (hV : ∀ j < A.nA, okJ st.shown (ov A (view A st c)) (ov A (view A st c)) c j) (hc : c ∈ st.bs)
    (hr : ready c = true) (hf : folded st c = []) : Base A (commitB A st c) := by
  have hcf : c.fork = false := by
    unfold ready at hr; simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hr; exact hr.1
  have hσ := sigma_commitB A st c hf
  have hnA : ∀ j, A.nA ≤ j → commitShown st c j = st.shown j := by
    intro j hj
    unfold commitShown
    have : ownRun c j = none := ownRun_eq_none (fun r hr' hx => by
      have := (h.runs c hc r hr').1; omega)
    rw [this]
  constructor
  · intro b hb r hr'
    simp only [commitB, List.mem_filter] at hb
    exact h.runs b hb.1 r hr'
  · intro j x hx
    simp only [commitB] at hx
    by_cases hj : j < A.nA
    · obtain ⟨y, hy, _, hor⟩ := commitB_shown_some A st c hV hr hj
      rw [hy] at hx; injection hx with hx; subst hx
      rcases hor with hor | ⟨r, hrm, hre, hd, hq⟩
      · rw [hy] at hor; exact h.shownWF j y hor.symm
      · obtain ⟨_, o, ho1, ho2⟩ := h.runs c hc r hrm
        rw [hre] at ho1 ho2
        exact ⟨hj, o, hd ▸ ho1, hq ▸ ho2⟩
    · rw [hnA j (Nat.le_of_not_lt hj)] at hx
      exact h.shownWF j x hx
  · intro j x hx
    rw [hσ]
    simp only [commitB] at hx
    by_cases hj : j < A.nA
    · obtain ⟨y, hy, hcy, _⟩ := commitB_shown_some A st c hV hr hj
      rw [hy] at hx; injection hx with hx; subst hx; exact hcy
    · rw [hnA j (Nat.le_of_not_lt hj)] at hx
      exact absurd (h.shownWF j x hx).1 hj
  · right; rfl
  · intro _ j hj
    obtain ⟨y, hy, _, _⟩ := commitB_shown_some A st c hV hr hj
    simp [commitB, hy]
  · exact nodup_filter_ids h.ids _
  · intro b hb
    simp only [commitB, List.mem_filter] at hb
    exact h.fresh b hb.1
  · intro w hw
    simp only [commitB, List.mem_append] at hw
    rcases hw with hw | hw
    · exact h.h3 w (mem_realWs.mpr ⟨c, hc, hcf, hw⟩)
    · exact h.h1 w hw
  · intro w hw
    obtain ⟨w', hw', hs, hle⟩ := h.h2 w hw
    refine ⟨w', ?_, hs, hle⟩
    simp only [List.mem_append] at hw' ⊢
    rcases hw' with hw' | hw'
    · left; simp [commitB, hw']
    · obtain ⟨b, hb, hbf, hwb⟩ := mem_realWs.mp hw'
      by_cases hid : b.id = c.id
      · have := nodup_id_eq h.ids hb hc hid
        subst this
        left; simp [commitB, hwb]
      · right
        exact mem_realWs.mpr ⟨b, by simp [commitB, hb, hid], hbf, hwb⟩
  · intro w hw
    obtain ⟨b, hb, hbf, hwb⟩ := mem_realWs.mp hw
    simp only [commitB, List.mem_filter] at hb
    exact h.h3 w (mem_realWs.mpr ⟨b, hb.1, hbf, hwb⟩)

theorem mergeSt_base (A : App V) (st : St V) (a c : Batch V) (h : Base A st) (ha : a ∈ st.bs)
    (hc : c ∈ st.bs) (haf : a.fork = false) (hcf : c.fork = false) (hac : a.id < c.id) :
    Base A (mergeSt st a c) := by
  have hne : a.id ≠ c.id := Nat.ne_of_lt hac
  let g : Batch V → Batch V := fun x => if x.id = a.id then mergeInto a c else x
  have hbs : (mergeSt st a c).bs = (st.bs.filter (fun x => decide (x.id ≠ c.id))).map g := rfl
  have hgid : ∀ x, (g x).id = x.id := by
    intro x; simp only [g]; split
    · next hx => simp [mergeInto, hx]
    · rfl
  have hmem : ∀ y ∈ (mergeSt st a c).bs, (y = mergeInto a c) ∨ (y ∈ st.bs ∧ y.id ≠ a.id ∧ y.id ≠ c.id) := by
    intro y hy
    rw [hbs] at hy
    simp only [List.mem_map, List.mem_filter] at hy
    obtain ⟨x, ⟨hx, hxc⟩, rfl⟩ := hy
    simp only [g]
    split
    · left; rfl
    · next hxa => right; simp at hxc; exact ⟨hx, hxa, hxc⟩
  have hreal : ∀ w, w ∈ realWs (mergeSt st a c) ↔ w ∈ realWs st := by
    intro w
    simp only [mem_realWs]
    constructor
    · rintro ⟨y, hy, hyf, hw⟩
      rcases hmem y hy with rfl | ⟨hy, _, _⟩
      · simp only [mergeInto, List.mem_append] at hw
        rcases hw with hw | hw
        · exact ⟨c, hc, hcf, hw⟩
        · exact ⟨a, ha, haf, hw⟩
      · exact ⟨y, hy, hyf, hw⟩
    · rintro ⟨b, hb, hbf, hw⟩
      by_cases hbc : b.id = c.id
      · have := nodup_id_eq h.ids hb hc hbc; subst this
        refine ⟨mergeInto a b, ?_, by simp [mergeInto, haf], by simp [mergeInto, hw]⟩
        rw [hbs]; simp only [List.mem_map, List.mem_filter]
        exact ⟨a, ⟨ha, by simp [hne]⟩, by simp [g]⟩
      · by_cases hba : b.id = a.id
        · have := nodup_id_eq h.ids hb ha hba; subst this
          refine ⟨mergeInto b c, ?_, by simp [mergeInto, hbf], by simp [mergeInto, hw]⟩
          rw [hbs]; simp only [List.mem_map, List.mem_filter]
          exact ⟨b, ⟨hb, by simp [hne]⟩, by simp [g]⟩
        · refine ⟨b, ?_, hbf, hw⟩
          rw [hbs]; simp only [List.mem_map, List.mem_filter]
          exact ⟨b, ⟨hb, by simp [hbc]⟩, by simp [g, hba]⟩
  constructor
  · intro y hy r hr
    rcases hmem y hy with rfl | ⟨hy, _, _⟩
    · simp only [mergeInto, List.mem_append, List.mem_filter] at hr
      rcases hr with hr | ⟨hr, _⟩
      · exact h.runs c hc r hr
      · exact h.runs a ha r hr
    · exact h.runs y hy r hr
  · exact h.shownWF
  · exact h.coh
  · exact h.dom
  · exact h.mount
  · rw [hbs, List.map_map]
    have : ((fun b : Batch V => b.id) ∘ g) = (fun b => b.id) := funext hgid
    rw [this]; exact nodup_filter_ids h.ids _
  · intro y hy
    rcases hmem y hy with rfl | ⟨hy, _, _⟩
    · simpa [mergeInto, mergeSt] using h.fresh a ha
    · exact h.fresh y hy
  · exact h.h1
  · intro w hw
    obtain ⟨w', hw', h'⟩ := h.h2 w hw
    refine ⟨w', ?_, h'⟩
    simp only [List.mem_append] at hw' ⊢
    rcases hw' with hw' | hw'
    · exact Or.inl hw'
    · exact Or.inr ((hreal w').mpr hw')
  · intro w hw; exact h.h3 w ((hreal w).mp hw)

/-! ## Counting the batches that are not forks -/

theorem realCount_lt (bs : List (Batch V)) (g : Batch V → Batch V) (hg : ∀ b ∈ bs, (g b).fork = b.fork)
    (c : Batch V) (hc : c ∈ bs) (hcf : c.fork = false) :
    (((bs.filter (fun x => decide (x.id ≠ c.id))).map g).filter (fun b => !b.fork)).length <
      (bs.filter (fun b => !b.fork)).length := by
  rw [List.filter_map, List.length_map]
  have : (bs.filter (fun x => decide (x.id ≠ c.id))).filter ((fun b : Batch V => !b.fork) ∘ g) =
      (bs.filter (fun x => decide (x.id ≠ c.id))).filter (fun b => !b.fork) := by
    apply List.filter_congr
    intro x hx
    simp [Function.comp, hg x (List.mem_filter.mp hx).1]
  rw [this, List.filter_filter]
  have : (bs.filter (fun a => !a.fork && decide (a.id ≠ c.id))) =
      ((bs.filter (fun b => !b.fork)).filter (fun a => decide (a.id ≠ c.id))) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    exact Bool.and_comm _ _
  rw [this]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨c, List.mem_filter.mpr ⟨hc, by simp [hcf]⟩, by simp⟩

theorem realCount_revalAll (A : App V) (st : St V) : realCount (revalAll A st) = realCount st := by
  unfold realCount
  rw [revalAll_bs, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro b _
  have := revalB_skel A st b
  simp only [skel, Prod.mk.injEq] at this
  simp [Function.comp, this.2.2.2]

theorem realCount_commitB (A : App V) (st : St V) (c : Batch V) (hc : c ∈ st.bs) (hcf : c.fork = false) :
    realCount (commitB A st c) < realCount st := by
  have := realCount_lt st.bs id (fun _ _ => rfl) c hc hcf
  simpa [realCount, commitB] using this

theorem realCount_mergeSt (st : St V) (a c : Batch V) (hids : (st.bs.map (·.id)).Nodup) (ha : a ∈ st.bs)
    (hc : c ∈ st.bs) (hcf : c.fork = false) :
    realCount (mergeSt st a c) < realCount st := by
  apply realCount_lt st.bs _ _ c hc hcf
  intro x hx; split
  · next hxa =>
    have := nodup_id_eq hids hx ha hxa
    subst this
    simp [mergeInto]
  · rfl

/-! ## The settlement loop -/

theorem ready_fork {b : Batch V} (h : ready b = true) : b.fork = false := by
  unfold ready at h; simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact h.1

theorem advance_inv (A : App V) (hA : A.variant = .model) (st : St V) (c : Batch V) (h : Base A st)
    (hV : Valid A st) (hc : c ∈ st.bs) (hr : ready c = true) :
    Base A (advance A st c) ∧ Valid A (advance A st c) ∧ realCount (advance A st c) < realCount st := by
  have hcf := ready_fork hr
  unfold advance
  rw [hA]
  simp only
  cases hn : nearest st.bs c with
  | some a =>
    have ham := List.mem_of_getLast? hn
    simp only [List.mem_filter, earlierInter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq] at ham
    refine ⟨revalAll_base A _ (mergeSt_base A st a c h ham.1 hc ham.2.1.1 hcf ham.2.1.2),
      revalAll_valid A _, ?_⟩
    rw [realCount_revalAll]
    exact realCount_mergeSt st a c h.ids ham.1 hc hcf
  | none =>
    have hf : folded st c = [] := by
      unfold folded
      rw [List.getLast?_eq_none_iff.mp hn]
      rfl
    have hV' : ∀ j < A.nA, okJ st.shown (ov A (view A st c)) (ov A (view A st c)) c j := by
      intro j hj
      have := hV c hc j hj
      rwa [ownView_of_folded A st c hf] at this
    refine ⟨revalAll_base A _ (commitB_base A st c h hV' hc hr hf), revalAll_valid A _, ?_⟩
    rw [realCount_revalAll]
    exact realCount_commitB A st c hc hcf

theorem stab_inv (A : App V) (hA : A.variant = .model) :
    ∀ (n : Nat) (st : St V), Base A st → Valid A st → realCount st ≤ n →
      Base A (stab A n st) ∧ Valid A (stab A n st) ∧ NoReady (stab A n st)
  | 0, st, h, hV, hn => by
    refine ⟨h, hV, ?_⟩
    intro b hb
    have : (st.bs.filter (fun b => !b.fork)).length = 0 := Nat.le_zero.mp hn
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at this
    have := this b hb
    unfold ready
    simp only [Bool.not_eq_true'] at this
    simp [this]
  | n + 1, st, h, hV, hn => by
    unfold stab
    cases hf : st.bs.find? ready with
    | none =>
      refine ⟨h, hV, ?_⟩
      intro b hb
      have := List.find?_eq_none.mp hf b hb
      simpa using this
    | some c =>
      have hc := List.mem_of_find?_eq_some hf
      have hr := List.find?_some hf
      obtain ⟨h1, h2, h3⟩ := advance_inv A hA st c h hV hc hr
      exact stab_inv A hA n _ h1 h2 (by omega)

theorem settle_inv (A : App V) (hA : A.variant = .model) (st : St V) (h : Base A st) (hV : Valid A st) :
    Base A (settle A st) ∧ Valid A (settle A st) ∧ NoReady (settle A st) :=
  stab_inv A hA _ st h hV (Nat.le_refl _)

/-! ## Inputs -/

theorem addBatch_base (A : App V) (st : St V) (t : Nat) (ws : List (Nat × V)) (fork : Bool) (h : Base A st)
    (ht : st.clock ≤ t) : Base A (addBatch st t ws fork) := by
  have hreal : ∀ w, w ∈ realWs (addBatch st t ws fork) ↔
      w ∈ realWs st ∨ (fork = false ∧ w ∈ (newBatch t ws fork : Batch V).ws) := by
    intro w
    simp only [mem_realWs, addBatch, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨b, hb | rfl, hbf, hw⟩
      · exact Or.inl ⟨b, hb, hbf, hw⟩
      · exact Or.inr ⟨by simpa [newBatch] using hbf, hw⟩
    · rintro (⟨b, hb, hbf, hw⟩ | ⟨hf, hw⟩)
      · exact ⟨b, Or.inl hb, hbf, hw⟩
      · exact ⟨_, Or.inr rfl, by simpa [newBatch] using hf, hw⟩
  constructor
  · intro b hb r hr
    simp only [addBatch, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact h.runs b hb r hr
    · simp [newBatch] at hr
  · exact h.shownWF
  · exact h.coh
  · exact h.dom
  · exact h.mount
  · simp only [addBatch, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨h.ids, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    have := h.fresh x hx
    simp; omega
  · intro b hb
    simp only [addBatch, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · have := h.fresh b hb; simp only [addBatch]; omega
    · simp [addBatch, newBatch]
  · intro w hw
    have := h.h1 w hw
    simp only [addBatch]; split <;> simp [this]
  · intro w hw
    simp only [addBatch] at hw
    have key : w ∈ st.hist ∨ (fork = false ∧ w ∈ (newBatch t ws fork : Batch V).ws) := by
      split at hw
      · exact Or.inl hw
      · next hf =>
        simp only [List.mem_append] at hw
        rcases hw with hw | hw
        · exact Or.inl hw
        · exact Or.inr ⟨by simpa using hf, hw⟩
    rcases key with hw | hw
    · obtain ⟨w', hw', h'⟩ := h.h2 w hw
      refine ⟨w', ?_, h'⟩
      simp only [List.mem_append] at hw' ⊢
      rcases hw' with hw' | hw'
      · exact Or.inl hw'
      · exact Or.inr ((hreal w').mpr (Or.inl hw'))
    · exact ⟨w, List.mem_append_right _ ((hreal w).mpr (Or.inr hw)), rfl, Nat.le_refl _⟩
  · intro w hw
    rcases (hreal w).mp hw with hw | ⟨hf, hw⟩
    · have := h.h3 w hw
      simp only [addBatch]; split <;> simp [this]
    · subst hf; simp only [addBatch]; simp [hw]

theorem findFork_spec {st : St V} {t : Nat} {f : Batch V} (h : findFork st t = some f) :
    f ∈ st.bs ∧ f.fork = true ∧ f.id = t := by
  unfold findFork at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨hm, hp.1, hp.2⟩

theorem pre_base (A : App V) (st : St V) (e : Event V) (h : Base A st) : Base A (pre st e) := by
  cases e with
  | update t ws =>
    simp only [pre]; split
    · next ht => exact addBatch_base A st t ws false h ht
    · exact h
  | fork t ws =>
    simp only [pre]; split
    · next ht => exact addBatch_base A st t ws true h ht
    · exact h
  | commitFork t =>
    simp only [pre]
    cases hf : findFork st t with
    | none => exact h
    | some f =>
      obtain ⟨hfm, hff, hft⟩ := findFork_spec hf
      simp only
      let g : Batch V → Batch V := fun b => if b.id = t then { b with fork := false } else b
      have hmem : ∀ y, y ∈ st.bs.map g ↔ ∃ b ∈ st.bs, y = g b := by
        intro y; simp only [List.mem_map]; constructor
        · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
        · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
      have hg : ∀ b, (g b).id = b.id ∧ (g b).ws = b.ws ∧ (g b).runs = b.runs := by
        intro b; simp only [g]; split <;> simp
      have hreal : ∀ w, (∃ b ∈ st.bs.map g, b.fork = false ∧ w ∈ b.ws) ↔
          w ∈ realWs st ∨ w ∈ f.ws := by
        intro w
        simp only [mem_realWs, hmem]
        constructor
        · rintro ⟨y, ⟨b, hb, rfl⟩, hyf, hw⟩
          rw [(hg b).2.1] at hw
          by_cases hbt : b.id = t
          · have := nodup_id_eq h.ids hb hfm (hbt.trans hft.symm); subst this
            exact Or.inr hw
          · simp only [g, hbt, ↓reduceIte] at hyf
            exact Or.inl ⟨b, hb, hyf, hw⟩
        · rintro (⟨b, hb, hbf, hw⟩ | hw)
          · refine ⟨g b, ⟨b, hb, rfl⟩, ?_, (hg b).2.1 ▸ hw⟩
            simp only [g]; split <;> simp [hbf]
          · refine ⟨g f, ⟨f, hfm, rfl⟩, by simp [g, hft], (hg f).2.1 ▸ hw⟩
      constructor
      · intro y hy r hr
        obtain ⟨b, hb, rfl⟩ := (hmem y).mp hy
        rw [(hg b).2.2] at hr
        exact h.runs b hb r hr
      · exact h.shownWF
      · exact h.coh
      · exact h.dom
      · exact h.mount
      · simp only [List.map_map]
        have : ((fun b : Batch V => b.id) ∘ g) = (fun b => b.id) := funext (fun b => (hg b).1)
        rw [this]; exact h.ids
      · intro y hy
        obtain ⟨b, hb, rfl⟩ := (hmem y).mp hy
        rw [(hg b).1]; exact h.fresh b hb
      · intro w hw; exact List.mem_append_left _ (h.h1 w hw)
      · intro w hw
        simp only [List.mem_append] at hw
        rcases hw with hw | hw
        · obtain ⟨w', hw', h'⟩ := h.h2 w hw
          refine ⟨w', ?_, h'⟩
          simp only [List.mem_append] at hw' ⊢
          rcases hw' with hw' | hw'
          · exact Or.inl hw'
          · exact Or.inr (mem_realWs.mpr ((hreal w').mpr (Or.inl hw')))
        · exact ⟨w, List.mem_append_right _ (mem_realWs.mpr ((hreal w).mpr (Or.inr hw))), rfl, Nat.le_refl _⟩
      · intro w hw
        rcases (hreal w).mp (mem_realWs.mp hw) with hw | hw
        · exact List.mem_append_left _ (h.h3 w hw)
        · exact List.mem_append_right _ hw
  | discard t =>
    simp only [pre]
    cases hf : findFork st t with
    | none => exact h
    | some f =>
      obtain ⟨hfm, hff, hft⟩ := findFork_spec hf
      simp only
      have hreal : ∀ w, (∃ b ∈ st.bs.filter (fun b => decide (b.id ≠ t)), b.fork = false ∧ w ∈ b.ws) ↔
          w ∈ realWs st := by
        intro w
        simp only [mem_realWs, List.mem_filter]
        constructor
        · rintro ⟨b, ⟨hb, _⟩, hbf, hw⟩; exact ⟨b, hb, hbf, hw⟩
        · rintro ⟨b, hb, hbf, hw⟩
          refine ⟨b, ⟨hb, ?_⟩, hbf, hw⟩
          simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
          intro hbt
          have := nodup_id_eq h.ids hb hfm (hbt.trans hft.symm); subst this
          rw [hff] at hbf; cases hbf
      constructor
      · intro b hb r hr
        simp only [List.mem_filter] at hb
        exact h.runs b hb.1 r hr
      · exact h.shownWF
      · exact h.coh
      · exact h.dom
      · exact h.mount
      · exact nodup_filter_ids h.ids _
      · intro b hb; simp only [List.mem_filter] at hb; exact h.fresh b hb.1
      · exact h.h1
      · intro w hw
        obtain ⟨w', hw', h'⟩ := h.h2 w hw
        refine ⟨w', ?_, h'⟩
        simp only [List.mem_append] at hw' ⊢
        rcases hw' with hw' | hw'
        · exact Or.inl hw'
        · exact Or.inr (mem_realWs.mpr ((hreal w').mpr hw'))
      · intro w hw; exact h.h3 w ((hreal w).mp (mem_realWs.mp hw))
  | resolve r v =>
    simp only [pre]
    have hg : ∀ b : Batch V, (resolveIn r v b).id = b.id ∧ (resolveIn r v b).ws = b.ws ∧
        (resolveIn r v b).fork = b.fork := fun b => ⟨rfl, rfl, rfl⟩
    have hreal : ∀ w, (∃ b ∈ st.bs.map (resolveIn r v), b.fork = false ∧ w ∈ b.ws) ↔ w ∈ realWs st := by
      intro w
      simp only [mem_realWs, List.mem_map]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, hbf, hw⟩; exact ⟨b, hb, hbf, hw⟩
      · rintro ⟨b, hb, hbf, hw⟩; exact ⟨_, ⟨b, hb, rfl⟩, hbf, hw⟩
    constructor
    · intro y hy x hx
      simp only [List.mem_map] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      simp only [resolveIn, List.mem_map] at hx
      obtain ⟨x0, hx0, rfl⟩ := hx
      have := h.runs b hb x0 hx0
      split
      · exact this
      · exact this
    · exact h.shownWF
    · exact h.coh
    · exact h.dom
    · exact h.mount
    · simp only [List.map_map]
      exact h.ids
    · intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      exact h.fresh b hb
    · exact h.h1
    · intro w hw
      obtain ⟨w', hw', h'⟩ := h.h2 w hw
      refine ⟨w', ?_, h'⟩
      simp only [List.mem_append] at hw' ⊢
      rcases hw' with hw' | hw'
      · exact Or.inl hw'
      · exact Or.inr (mem_realWs.mpr ((hreal w').mpr hw'))
    · intro w hw; exact h.h3 w ((hreal w).mp (mem_realWs.mp hw))

/-- Every input preserves the invariants, and leaves every batch valid and no batch that is not a
  fork without pending work. -/
theorem step_inv (A : App V) (hA : A.variant = .model) (st : St V) (e : Event V) (h : Base A st) :
    Base A (step A st e) ∧ Valid A (step A st e) ∧ NoReady (step A st e) :=
  settle_inv A hA _ (revalAll_base A _ (pre_base A st e h)) (revalAll_valid A _)

theorem empty_base (A : App V) : Base A (St.empty : St V) where
  runs := by simp [St.empty]
  shownWF := by simp [St.empty]
  coh := by simp [St.empty]
  dom := Or.inl rfl
  mount := by simp [St.empty]
  ids := by simp [St.empty]
  fresh := by simp [St.empty]
  h1 := by simp [St.empty]
  h2 := by simp [St.empty]
  h3 := by simp [St.empty, realWs]

/-- The invariants hold in every reachable state (sec-annex-d-async-invariants). -/
theorem reach_inv (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) :
    Base A st ∧ Valid A st ∧ NoReady st := by
  induction h with
  | init => exact step_inv A hA _ _ (empty_base A)
  | step e _ ih => exact step_inv A hA _ e ih.1

end SvelteAsync
