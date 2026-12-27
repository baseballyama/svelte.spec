/-
  Annex D.9 (SvelteAsync), work package 06-props-12 (inspect.fork): the calls of a fork from its creation to
  its commit, stated with the writes of its function and the run of the same inputs without the fork. The
  theorems of `Pkg06Props12Thm.lean` about `commit()` speak about the batch of the fork in the state; here it
  is proved that this batch still exists, with the writes that the function made, whatever happened meanwhile.
-/
import SvelteAsync.Pkg06Props12Thm

namespace SvelteAsync.Pkg06Props12

open SvelteReactivity (Sig Prog)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## A pending fork keeps its writes -/

/-- Every fork of `st` is still a fork of `st'`, with the same writes. -/
def Keeps (st st' : St V) : Prop :=
  ∀ b ∈ st.bs, b.fork = true → ∃ b' ∈ st'.bs, b'.id = b.id ∧ b'.fork = true ∧ b'.ws = b.ws

theorem Keeps.refl (st : St V) : Keeps st st := fun b hb hf => ⟨b, hb, rfl, hf, rfl⟩

theorem Keeps.trans {a b c : St V} (h : Keeps a b) (h' : Keeps b c) : Keeps a c := by
  intro x hx hf
  obtain ⟨y, hy, h1, h2, h3⟩ := h x hx hf
  obtain ⟨z, hz, h4, h5, h6⟩ := h' y hy h2
  exact ⟨z, hz, h4.trans h1, h5, h6.trans h3⟩

theorem keeps_revalAll (A : App V) (st : St V) : Keeps st (revalAll A st) := by
  intro b hb hf
  have := revalB_skel A st b
  simp only [skel, Prod.mk.injEq] at this
  exact ⟨(revalB A st b).1, by rw [revalAll_bs]; exact List.mem_map.2 ⟨b, hb, rfl⟩, this.1,
    this.2.2.2.trans hf, this.2.2.1⟩

theorem fork_ne {A : App V} {st : St V} (B : Base A st) {b c : Batch V} (hb : b ∈ st.bs) (hc : c ∈ st.bs)
    (hf : b.fork = true) (hcf : c.fork = false) : b.id ≠ c.id := by
  intro he
  rw [nodup_id_eq B.ids hb hc he, hcf] at hf
  cases hf

theorem keeps_advance (A : App V) (hA : A.variant = .model) {st : St V} (B : Base A st) {c : Batch V}
    (hc : c ∈ st.bs) (hr : ready c = true) : Keeps st (advance A st c) := by
  have hcf := ready_fork hr
  unfold advance
  rw [hA]
  simp only
  cases hn : nearest st.bs c with
  | some a =>
    have ham := List.mem_of_getLast? hn
    simp only [List.mem_filter, earlierInter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq] at ham
    refine Keeps.trans ?_ (keeps_revalAll A _)
    intro b hb hf
    refine ⟨b, ?_, rfl, hf, rfl⟩
    simp only [mergeSt, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨b, ⟨hb, fork_ne B hb hc hf hcf⟩, by simp [fork_ne B hb ham.1 hf ham.2.1.1]⟩
  | none =>
    refine Keeps.trans ?_ (keeps_revalAll A _)
    intro b hb hf
    refine ⟨b, ?_, rfl, hf, rfl⟩
    simp only [commitB, List.mem_filter, decide_eq_true_eq]
    exact ⟨hb, fork_ne B hb hc hf hcf⟩

theorem keeps_stab (A : App V) (hA : A.variant = .model) :
    ∀ (n : Nat) {st : St V}, Base A st → Valid A st → Keeps st (stab A n st)
  | 0, st, _, _ => .refl st
  | n + 1, st, B, hV => by
    unfold stab
    cases hc : st.bs.find? ready with
    | none => exact .refl st
    | some c =>
      have hm := List.mem_of_find?_eq_some hc
      have hr := List.find?_some hc
      obtain ⟨B', hV', _⟩ := advance_inv A hA st c B hV hm hr
      exact (keeps_advance A hA B hm hr).trans (keeps_stab A hA n B' hV')

theorem keeps_step (A : App V) (hA : A.variant = .model) {st : St V} (B : Base A st) (e : Event V) :
    Keeps (pre st e) (step A st e) :=
  (keeps_revalAll A _).trans
    (keeps_stab A hA _ (revalAll_base A _ (pre_base A st e B)) (revalAll_valid A _))

/-- The fork created at time `t` is open, with the writes `ws`. -/
def Open (st : St V) (t : Nat) (ws : List (W V)) : Prop :=
  ∃ b ∈ st.bs, b.id = t ∧ b.fork = true ∧ b.ws = ws

theorem Keeps.open {st st' : St V} (h : Keeps st st') {t : Nat} {ws : List (W V)} (o : Open st t ws) :
    Open st' t ws := by
  obtain ⟨b, hb, h1, h2, h3⟩ := o
  obtain ⟨b', hb', h4, h5, h6⟩ := h b hb h2
  exact ⟨b', hb', h4.trans h1, h5, h6.trans h3⟩

theorem open_pre {st : St V} {t : Nat} {ws : List (W V)} (o : Open st t ws) {e : Event V} (he : Avoids t e) :
    Open (pre st e) t ws := by
  obtain ⟨b, hb, h1, h2, h3⟩ := o
  cases e with
  | update t' ws' =>
    simp only [pre]; split
    · exact ⟨b, List.mem_append_left _ hb, h1, h2, h3⟩
    · exact ⟨b, hb, h1, h2, h3⟩
  | fork t' ws' =>
    simp only [pre]; split
    · exact ⟨b, List.mem_append_left _ hb, h1, h2, h3⟩
    · exact ⟨b, hb, h1, h2, h3⟩
  | commitFork t' =>
    have hne : b.id ≠ t' := fun h => he (h.symm.trans h1)
    simp only [pre]; split
    · exact ⟨b, List.mem_map.2 ⟨b, hb, by simp [hne]⟩, h1, h2, h3⟩
    · exact ⟨b, hb, h1, h2, h3⟩
  | discard t' =>
    have hne : b.id ≠ t' := fun h => he (h.symm.trans h1)
    simp only [pre]; split
    · exact ⟨b, List.mem_filter.2 ⟨hb, by simp [hne]⟩, h1, h2, h3⟩
    · exact ⟨b, hb, h1, h2, h3⟩
  | resolve r v => exact ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩, h1, h2, h3⟩

/-- **A pending fork keeps its writes**, whatever is flushed, settled, committed or discarded meanwhile. -/
theorem open_exec {A : App V} (hA : A.variant = .model) {t : Nat} {ws : List (W V)} :
    ∀ (es : List (IEvent V)) {s : ISt V}, IReach A s → Open s.base t ws → (∀ e ∈ es, IAvoids t e) →
      Open (iexec A s es).base t ws
  | [], _, _, o, _ => o
  | e :: es, s, h, o, hes => by
    refine open_exec hA es (.step e h) ?_ (fun x hx => hes x (List.mem_cons_of_mem _ hx))
    cases e with
    | inspect _ => exact o
    | ev e =>
      exact (keeps_step A hA (reach_inv A hA (ireach_base h)).1 _).open
        (open_pre o (avoids_drop A s.base (hes _ List.mem_cons_self)))

theorem open_find {A : App V} {st : St V} (B : Base A st) {t : Nat} {ws : List (W V)} (o : Open st t ws) :
    ∃ f, findFork st t = some f ∧ f.ws = ws := by
  obtain ⟨b, hb, h1, h2, h3⟩ := o
  cases hf : findFork st t with
  | none =>
    have := List.find?_eq_none.1 hf b hb
    simp [h1, h2] at this
  | some f =>
    obtain ⟨hm, _, hid⟩ := findFork_spec hf
    exact ⟨f, rfl, by rw [nodup_id_eq B.ids hm hb (hid.trans h1.symm)]; exact h3⟩

/-! ## The values that the function of the fork wrote -/

theorem assign_other : ∀ (ws : List (Nat × V)) (src : Nat → V) {i : Nat}, (∀ p ∈ ws, p.1 ≠ i) →
    assign src ws i = src i
  | [], _, _, _ => rfl
  | p :: ws, src, i, h => by
    show assign (fun j => if j = p.1 then p.2 else src j) ws i = src i
    rw [assign_other ws _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    exact ite_eq_right (fun he => h p List.mem_cons_self he.symm)

/-- The write that a batch keeps for a source is the last one. -/
theorem assign_dedup : ∀ (ws : List (Nat × V)) (src : Nat → V) {p : Nat × V}, p ∈ dedup ws →
    assign src ws p.1 = p.2
  | [], _, _, h => by simp [dedup] at h
  | q :: ws, src, p, h => by
    show assign (fun j => if j = q.1 then q.2 else src j) ws p.1 = p.2
    unfold dedup at h
    split at h
    · exact assign_dedup ws _ h
    · next hno =>
      rcases List.mem_cons.1 h with rfl | h
      · rw [assign_other ws _ (fun x hx he => hno (List.any_eq_true.2 ⟨x, hx, by simp [he]⟩))]
        exact ite_eq_left rfl
      · exact assign_dedup ws _ h

theorem dedup_src : ∀ {ws : List (Nat × V)} {p : Nat × V}, p ∈ ws → ∃ q ∈ dedup ws, q.1 = p.1
  | [], _, h => by simp at h
  | r :: ws, p, h => by
    unfold dedup
    split
    · next hr =>
      rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨x, hx, he⟩ := List.any_eq_true.1 hr
        obtain ⟨q, hq, hqe⟩ := dedup_src hx
        exact ⟨q, hq, hqe.trans (by simpa using he)⟩
      · exact dedup_src h
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨q, hq, hqe⟩ := dedup_src h
        exact ⟨q, List.mem_cons_of_mem _ hq, hqe⟩

/-- What the sources are after `commit()`, given the state `s` in which the fork was created at time `t`
  with the writes `ws`, and the state `st` that the inputs since then reach without the fork: a source that
  the fork changed has the last value that the fork wrote, unless a later batch has written it
  (async.fork.commit-order); any other source is as in `st`. -/
def applied (A : App V) (s st : St V) (t : Nat) (ws : List (Nat × V)) (i : Nat) : V :=
  if i ∈ (keep (eagerSrc A s) ws).map (·.1) ∧ ∀ w ∈ st.hist, w.src = i → w.bid ≤ t then
    assign (eagerSrc A s) ws i
  else eagerSrc A st i

section
variable {A : App V} (hA : A.variant = .model) {s : ISt V} (h : IReach A s) {t : Nat}
  (ht : s.base.clock ≤ t) (ws : List (Nat × V)) (es : List (IEvent V)) (hes : ∀ e ∈ es, IAvoids t e)
include hA h ht hes

theorem fork_commit_src :
    eagerSrc A (pre (iexec A s (.ev (.fork t ws) :: es)).base (.commitFork t)) =
      applied A s.base (iexec A s es).base t ws := by
  have R := (irel_exec A hA es (irel_fork A hA h ht ws) hes).base
  have hr : Reach A (iexec A s (.ev (.fork t ws) :: es)).base := ireach_base (ireach_exec _ h)
  have o0 : Open (pre s.base (.fork t (keep (eagerSrc A s.base) ws))) t
      ((dedup (keep (eagerSrc A s.base) ws)).map (fun p => ⟨p.1, p.2, t⟩)) := by
    simp only [pre, ite_eq_left ht, addBatch]
    exact ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, rfl, rfl⟩
  have o := open_exec hA es (.step (.ev (.fork t ws)) h)
    ((keeps_step A hA (reach_inv A hA (ireach_base h)).1 _).open o0) hes
  obtain ⟨f, hf, hfw⟩ := open_find (reach_inv A hA hr).1 o
  have hhist := R.hist
  have hsrc := rel_eagerSrc A R
  funext i
  unfold applied
  split
  · next hi =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi.1
    obtain ⟨q, hq, hqe⟩ := dedup_src hp
    have hw : (⟨q.1, q.2, t⟩ : W V) ∈ f.ws := by rw [hfw]; exact List.mem_map.2 ⟨q, hq, rfl⟩
    have := commit_applies hA hr hf hw (by intro w' hw' hs'; exact hi.2 w' (hhist ▸ hw') (hs'.trans hqe))
    rw [← hqe, ← keep_assign, assign_dedup _ _ hq]
    exact this
  · next hi =>
    rw [← hsrc]
    apply commit_keeps hA hr hf
    by_cases hm : i ∈ (keep (eagerSrc A s.base) ws).map (·.1)
    · right
      have : ¬ ∀ w ∈ (iexec A s es).base.hist, w.src = i → w.bid ≤ t := fun x => hi ⟨hm, x⟩
      simp only [Classical.not_forall] at this
      obtain ⟨w, hw, hs, hb⟩ := this
      exact ⟨w, hhist ▸ hw, hs, Nat.lt_of_not_le hb⟩
    · left
      intro w hw he
      rw [hfw] at hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
      exact hm (List.mem_map.2 ⟨p, dedup_mem hp, he⟩)

/-- **The calls of a fork that is committed** (inspect.fork): in every reachable state, for all writes `ws`
  of the function of the fork and all inputs `es` before its commit, the calls are those of the inputs `es`
  without the fork, and then, made by `commit()`, exactly one `"update"` for each `$inspect` that reads a
  signal which the writes of the fork change, with the values that they give. -/
theorem fork_commit_calls :
    (iexec A s (.ev (.fork t ws) :: es ++ [.ev (.commitFork t)])).calls =
      (iexec A s es).calls ++
        ((iexec A s es).ins.filter (changed (world A (iexec A s es).base)
          (ov A (applied A s.base (iexec A s es).base t ws)))).map
          (fun I => ⟨I.id, false, vals (ov A (applied A s.base (iexec A s es).base t ws)) I.exprs⟩) := by
  have R := irel_exec A hA es (irel_fork A hA h ht ws) hes
  have hr : IReach A (iexec A s (.ev (.fork t ws) :: es)) := ireach_exec _ h
  have hw : world A (iexec A s (.ev (.fork t ws) :: es)).base = world A (iexec A s es).base :=
    congrArg (ov A) (rel_eagerSrc A R.base)
  have hw' : world A (pre (iexec A s (.ev (.fork t ws) :: es)).base (.commitFork t)) =
      ov A (applied A s.base (iexec A s es).base t ws) := by
    unfold world; rw [fork_commit_src hA h ht ws es hes]
  rw [iexec_append]
  have hc := commit_calls hA hr t
  simp only [hw, hw'] at hc
  show (istep A _ _).calls = _
  rw [hc]
  congr 1
  · exact R.calls
  · exact congrArg (fun l => (List.filter _ l).map _) R.ins

/-- **Committing the fork applies the write, which causes an `"update"` call** (inspect.fork), from the
  creation of the fork to its commit: if the function of the fork changes the source `i`, no batch created
  since then has written `i`, and `i` does not already have the value, then `commit()` calls the callback of
  every `$inspect` whose expressions read `i` exactly once, with `"update"` and the values of its expressions
  when `i` has the value written in the fork. -/
theorem fork_commit_update {i : Nat} (hi : assign (eagerSrc A s.base) ws i ≠ eagerSrc A s.base i)
    (hlast : ∀ w ∈ (iexec A s es).base.hist, w.src = i → w.bid ≤ t)
    (hne : assign (eagerSrc A s.base) ws i ≠ eagerSrc A (iexec A s es).base i)
    {I : Insp V} (hI : I ∈ (iexec A s es).ins)
    (hread : Sig.src i ∈ sigs (world A (iexec A s es).base) I.exprs) :
    ∃ new, (iexec A s (.ev (.fork t ws) :: es ++ [.ev (.commitFork t)])).calls = (iexec A s es).calls ++ new ∧
      ∃ src : Nat → V, src i = assign (eagerSrc A s.base) ws i ∧
        new.filter (fun c => decide (c.id = I.id)) = [⟨I.id, false, vals (ov A src) I.exprs⟩] := by
  have hm : i ∈ (keep (eagerSrc A s.base) ws).map (·.1) := by
    refine Classical.byContradiction (fun hno => hi ?_)
    rw [← keep_assign]
    exact assign_other _ _ (fun p hp he => hno (List.mem_map.2 ⟨p, hp, he⟩))
  have hv : applied A s.base (iexec A s es).base t ws i = assign (eagerSrc A s.base) ws i :=
    ite_eq_left ⟨hm, hlast⟩
  refine ⟨_, fork_commit_calls hA h ht ws es hes, _, hv, ?_⟩
  have hc : changed (world A (iexec A s es).base) (ov A (applied A s.base (iexec A s es).base t ws)) I = true := by
    rw [changed_iff]
    refine ⟨_, hread, ?_⟩
    show eagerSrc A _ i ≠ applied A _ _ t ws i
    rw [hv]
    exact fun he => hne he.symm
  have hn : ((iexec A s es).ins.map (·.id)).Nodup := by
    rw [ids_nodup (ireach_exec es h)]; exact List.nodup_range
  rw [List.filter_map]
  simp only [Function.comp_def]
  rw [filter_id hn _ hI hc]
  rfl

end

end SvelteAsync.Pkg06Props12
