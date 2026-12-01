/-
  Annex D.1: properties of Set, MarkReactions, effects and Flush.
-/
import SvelteReactivity.Effects

namespace SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Reachability -/

theorem affDer_of_direct {ds : DSt V} {s : Sig} {k : Nat} {d : Dep V}
    (hd : d ∈ ds.deps k) (hs : d.sig = s) : affDer ds s k = true := by
  rw [affDer, List.any_eq_true]
  exact ⟨⟨d, hd⟩, List.mem_attach _ _, by simp [hs]⟩

theorem affDer_of_trans {ds : DSt V} {s : Sig} {k j : Nat} {d : Dep V}
    (hd : d ∈ ds.deps k) (hs : d.sig = .der j) (hj : j < k) (ha : affDer ds s j = true) :
    affDer ds s k = true := by
  rw [affDer, List.any_eq_true]
  refine ⟨⟨d, hd⟩, List.mem_attach _ _, ?_⟩
  simp only [Bool.or_eq_true]
  right
  split
  · rename_i j' h; rw [hs] at h; cases h; simp [hj, ha]
  · rename_i i h; rw [hs] at h; cases h

theorem affDer_cases {ds : DSt V} {s : Sig} {k : Nat} (h : affDer ds s k = true) :
    ∃ d ∈ ds.deps k, d.sig = s ∨ ∃ j, d.sig = .der j ∧ affDer ds s j = true := by
  rw [affDer, List.any_eq_true] at h
  obtain ⟨⟨d, hd⟩, _, hp⟩ := h
  refine ⟨d, hd, ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with hp | hp
  · exact Or.inl hp
  · right
    split at hp
    · rename_i j h
      split at hp
      · exact ⟨j, h, hp⟩
      · cases hp
    · cases hp

theorem directDer_cases {ds : DSt V} {s : Sig} {k : Nat} (h : directDer ds s k = true) :
    ∃ d ∈ ds.deps k, d.sig = s := by
  simpa [directDer, List.any_eq_true] using h

/-- `j` depends on `s` through the recorded dependencies (the transitive dependents of a
  signal, i.e. what MarkReactions reaches through [[Reactions]]). -/
inductive DependsOn (ds : DSt V) (s : Sig) : Nat → Prop
  | direct {k : Nat} {d : Dep V} : d ∈ ds.deps k → d.sig = s → DependsOn ds s k
  | trans {k j : Nat} {d : Dep V} : d ∈ ds.deps k → d.sig = .der j → DependsOn ds s j →
      DependsOn ds s k

theorem DependsOn.affDer {ds ds' : DSt V} {s : Sig} {k : Nat} (hdeps : ds'.deps = ds.deps)
    (hb : ∀ x, ∀ d ∈ ds.deps x, ∀ j, d.sig = .der j → j < x) (h : DependsOn ds s k) :
    SvelteReactivity.affDer ds' s k = true := by
  induction h with
  | direct hd hs => exact affDer_of_direct (by rw [hdeps]; exact hd) hs
  | @trans k j d hd hs _ ih => exact affDer_of_trans (by rw [hdeps]; exact hd) hs (hb k d hd j hs) ih

theorem DependsOn.congr {ds ds' : DSt V} {s : Sig} {k : Nat} (hdeps : ds'.deps = ds.deps)
    (h : DependsOn ds' s k) : DependsOn ds s k := by
  induction h with
  | direct hd hs => exact .direct (by rw [← hdeps]; exact hd) hs
  | trans hd hs _ ih => exact .trans (by rw [← hdeps]; exact hd) hs ih

/-- The converse of `DependsOn.affDer`: MarkReactions reaches no derived that does not
  depend on the signal. -/
theorem DependsOn.of_affDer {ds : DSt V} {s : Sig} {k : Nat} (h : SvelteReactivity.affDer ds s k = true) :
    DependsOn ds s k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [SvelteReactivity.affDer, List.any_eq_true] at h
    obtain ⟨⟨d, hd⟩, _, hp⟩ := h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
    rcases hp with hp | hp
    · exact .direct hd hp
    · split at hp
      · rename_i j hj
        split at hp
        · rename_i hlt
          exact .trans hd hj (ih j hlt hp)
        · cases hp
      · cases hp

/-- Effect `e` depends on `s`, directly or through deriveds. -/
def EffDependsOn (st : St V) (s : Sig) (e : Nat) : Prop :=
  ∃ d ∈ st.effDeps e, d.sig = s ∨ ∃ j, d.sig = .der j ∧ DependsOn st.ds s j

/-! ### markStatus -/

theorem markStatus_clean {a b : Bool} {o : Status} (h : markStatus a b o = .clean) :
    a = false ∧ o = .clean := by
  cases a <;> cases b <;> cases o <;> simp_all [markStatus]

theorem markStatus_true (b : Bool) (o : Status) : markStatus true b o ≠ .clean := by
  cases b <;> cases o <;> simp [markStatus]

/-! ### Set -/

section
variable (g : Graph V)

theorem set_eq_self (st : St V) (i : Nat) (v : V) (h : v = st.src.val i) : set g st i v = st := by
  simp [set, h]

/-- The state right before MarkReactions in InternalSet (steps 5 and 2 of sec-internalset). -/
abbrev bump (st : St V) (i : Nat) (v : V) : St V :=
  { st with src := ⟨fset st.src.val i v, fset st.src.ver i (st.ds.wv + 1)⟩, ds := { st.ds with wv := st.ds.wv + 1 } }

theorem set_ne (st : St V) (i : Nat) (v : V) (h : v ≠ st.src.val i) :
    set g st i v = mark g (bump st i v) (.src i) := by
  simp [set, h, bump]

theorem set_log (st : St V) (i : Nat) (v : V) : (set g st i v).log = st.log := by
  by_cases h : v = st.src.val i
  · rw [set_eq_self g st i v h]
  · rw [set_ne g st i v h]; rfl

/-- The invariant of the deriveds is preserved by Set. -/
theorem set_good {st : St V} (hg : Good g st.src st.ds) (i : Nat) (v : V) :
    Good g (set g st i v).src (set g st i v).ds := by
  by_cases h : v = st.src.val i
  · rw [set_eq_self g st i v h]; exact hg
  rw [set_ne g st i v h]
  -- `cur` agrees with the old state on every signal other than `src i`
  have cv : ∀ s, s ≠ .src i →
      curVer (mark g (bump st i v) (.src i)).src (mark g (bump st i v) (.src i)).ds s
        = curVer st.src st.ds s ∧
      curVal (mark g (bump st i v) (.src i)).src (mark g (bump st i v) (.src i)).ds s
        = curVal st.src st.ds s := by
    intro s hs
    cases s with
    | src i' =>
      have : i' ≠ i := fun e => hs (by rw [e])
      simp [curVer, curVal, mark, bump, fset_ne _ _ this]
    | der j => exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    show fset st.src.ver i (st.ds.wv + 1) x ≤ st.ds.wv + 1
    simp only [fset_apply]; split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (hg.srcVer x)
  · intro j; exact Nat.le_succ_of_le (hg.derVer j)
  · intro x d hd; exact Nat.le_succ_of_le (hg.depVer x d hd)
  · intro x d hd hcur
    by_cases hs : d.sig = .src i
    · exfalso
      have := hg.depVer x d hd
      have hv' : curVer (mark g (bump st i v) (.src i)).src (mark g (bump st i v) (.src i)).ds (.src i)
          = st.ds.wv + 1 := by simp [curVer, mark, bump]
      rw [hs, hv'] at hcur; omega
    · rw [(cv _ hs).2]; exact hg.ghost x d hd (by rw [← (cv _ hs).1]; exact hcur)
  · exact hg.below
  · exact hg.trace
  · intro x hx
    obtain ⟨ha, hc⟩ := markStatus_clean hx
    obtain ⟨h1, h2⟩ := hg.clean x hc
    refine ⟨h1, fun d hd => ?_⟩
    obtain ⟨h3, h4⟩ := h2 d hd
    have hs : d.sig ≠ .src i := by
      intro e
      have := affDer_of_direct (ds := (bump st i v).ds) hd e
      rw [this] at ha; cases ha
    refine ⟨by rw [(cv _ hs).1]; exact h3, fun j hj => ?_⟩
    have haj : affDer (bump st i v).ds (.src i) j = false := by
      cases e : affDer (bump st i v).ds (.src i) j
      · rfl
      · have := affDer_of_trans (ds := (bump st i v).ds) hd hj
          (hg.below x d hd j hj) e
        rw [this] at ha; cases ha
    show markStatus _ _ _ = .clean
    rw [haj]; simp [markStatus, h4 j hj]

/-- Invariant of the schedule, relative to a list `R` of effects that will still be
  visited: every effect that is not clean is scheduled (or will be visited). -/
def SchedInvR (st : St V) (R : List Nat) : Prop :=
  ∀ e, st.effStatus e ≠ .clean → e < g.nEff ∧ (e ∈ st.sched ∨ e ∈ R)

/-- Every effect that is not clean is scheduled. -/
def SchedInv (st : St V) : Prop := SchedInvR g st []

theorem set_schedR {st : St V} {R : List Nat} (h : SchedInvR g st R) (i : Nat) (v : V) :
    SchedInvR g (set g st i v) R := by
  by_cases hv : v = st.src.val i
  · rw [set_eq_self g st i v hv]; exact h
  rw [set_ne g st i v hv]
  intro e he
  simp only [mark] at he ⊢
  split at he
  · rename_i hlt
    cases ha : affEff (bump st i v) (.src i) e
    · rw [ha] at he
      have := h e (by simpa [markStatus] using he)
      exact ⟨this.1, this.2.imp (fun m => List.mem_append_left _ m) id⟩
    · by_cases hd : st.effStatus e = .dirty
      · have := h e (by rw [hd]; simp)
        exact ⟨this.1, this.2.imp (fun m => List.mem_append_left _ m) id⟩
      · refine ⟨hlt, Or.inl (List.mem_append_right _ ?_)⟩
        rw [List.mem_filter]
        exact ⟨List.mem_range.mpr hlt, by simp [ha, hd]⟩
  · have := h e he
    exact ⟨this.1, this.2.imp (fun m => List.mem_append_left _ m) id⟩

/-- **Dirtiness propagation (deriveds).** After a Set that changes the value, every
  derived that transitively depends on the source is not clean, and every direct
  dependent is dirty. -/
theorem set_marks_deriveds {st : St V} (hg : Good g st.src st.ds) (i : Nat) (v : V)
    (hv : v ≠ st.src.val i) (k : Nat) (hd : DependsOn st.ds (.src i) k) :
    (set g st i v).ds.status k ≠ .clean := by
  rw [set_ne g st i v hv]
  show markStatus _ _ _ ≠ .clean
  rw [hd.affDer (ds := st.ds) (ds' := (bump st i v).ds) rfl hg.below]
  exact markStatus_true _ _

/-- A Set changes the status of no derived that does not depend on the source. -/
theorem set_keeps_deriveds {st : St V} (i : Nat) (v : V) (k : Nat)
    (hd : ¬ DependsOn st.ds (.src i) k) : (set g st i v).ds.status k = st.ds.status k := by
  by_cases hv : v = st.src.val i
  · rw [set_eq_self g st i v hv]
  rw [set_ne g st i v hv]
  show markStatus (affDer (bump st i v).ds (.src i) k) _ _ = _
  have ha : affDer (bump st i v).ds (.src i) k = false := by
    cases h : affDer (bump st i v).ds (.src i) k
    · rfl
    · exact absurd (DependsOn.congr (ds := st.ds) (ds' := (bump st i v).ds) rfl (DependsOn.of_affDer h)) hd
  rw [ha]
  simp [markStatus]

/-- A Set changes the status of, and schedules, no effect that does not depend on the
  source. -/
theorem set_keeps_effects {st : St V} (i : Nat) (v : V) (e : Nat)
    (hd : ¬ EffDependsOn st (.src i) e) :
    (set g st i v).effStatus e = st.effStatus e ∧ (e ∈ (set g st i v).sched → e ∈ st.sched) := by
  by_cases hv : v = st.src.val i
  · rw [set_eq_self g st i v hv]; exact ⟨rfl, id⟩
  rw [set_ne g st i v hv]
  have ha : affEff (bump st i v) (.src i) e = false := by
    cases h : affEff (bump st i v) (.src i) e
    · rfl
    · exfalso
      apply hd
      simp only [affEff, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨d, hdm, hp⟩ := h
      refine ⟨d, hdm, ?_⟩
      rcases hp with hp | hp
      · exact Or.inl hp
      · split at hp
        · rename_i j hj
          exact Or.inr ⟨j, hj, DependsOn.congr (ds := st.ds) (ds' := (bump st i v).ds) rfl (DependsOn.of_affDer hp)⟩
        · cases hp
  constructor
  · simp only [mark, ha]
    split <;> simp [markStatus]
  · intro hm
    simp only [mark] at hm
    rcases List.mem_append.mp hm with h | h
    · exact h
    · rw [List.mem_filter, ha] at h; simp at h

theorem set_marks_direct {st : St V} (i : Nat) (v : V) (hv : v ≠ st.src.val i) (k : Nat)
    (d : Dep V) (hd : d ∈ st.ds.deps k) (hs : d.sig = .src i) :
    (set g st i v).ds.status k = .dirty := by
  rw [set_ne g st i v hv]
  show markStatus _ _ _ = .dirty
  have h1 := affDer_of_direct (ds := (bump st i v).ds) hd hs
  have h2 : directDer (bump st i v).ds (.src i) k = true := by
    simp only [directDer, List.any_eq_true, decide_eq_true_eq]; exact ⟨d, hd, hs⟩
  rw [h1, h2]; rfl

/-- **Dirtiness propagation (effects).** After a Set that changes the value, every effect
  that depends on the source, directly or through deriveds, is not clean and is
  scheduled. -/
theorem set_schedules_effects {st : St V} (hg : Good g st.src st.ds) (hs : SchedInv g st)
    (i : Nat) (v : V) (hv : v ≠ st.src.val i) (e : Nat) (he : e < g.nEff)
    (hd : EffDependsOn st (.src i) e) :
    (set g st i v).effStatus e ≠ .clean ∧ e ∈ (set g st i v).sched := by
  rw [set_ne g st i v hv]
  have ha : affEff (bump st i v) (.src i) e = true := by
    obtain ⟨d, hdm, hds⟩ := hd
    simp only [affEff, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨d, hdm, ?_⟩
    rcases hds with hds | ⟨j, hj, hdj⟩
    · exact Or.inl hds
    · right; rw [hj]; exact hdj.affDer (ds := st.ds) (ds' := (bump st i v).ds) rfl hg.below
  simp only [mark, he, ite_true, ha]
  refine ⟨markStatus_true _ _, ?_⟩
  by_cases hdirty : st.effStatus e = .dirty
  · have := hs e (by rw [hdirty]; simp)
    exact List.mem_append_left _ (this.2.resolve_right (by simp))
  · apply List.mem_append_right
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr he, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ha, hdirty⟩

/-- A change gives the source a version that no recorded dependency has
  (reactivity.version.new-on-change). -/
theorem set_new_version {st : St V} (hg : Good g st.src st.ds) (i : Nat) (v : V)
    (hv : v ≠ st.src.val i) :
    (set g st i v).src.ver i = st.ds.wv + 1 ∧ st.src.ver i < (set g st i v).src.ver i ∧
    ∀ x, ∀ d ∈ st.ds.deps x, d.ver < (set g st i v).src.ver i := by
  rw [set_ne g st i v hv]
  refine ⟨by simp [mark], ?_, ?_⟩
  · show st.src.ver i < fset st.src.ver i (st.ds.wv + 1) i
    simp; exact Nat.lt_succ_of_le (hg.srcVer i)
  · intro x d hd
    show d.ver < fset st.src.ver i (st.ds.wv + 1) i
    simp; exact Nat.lt_succ_of_le (hg.depVer x d hd)

/-! ### Get -/

theorem get_good (hgr : g.Acyclic) {σ : Src V} {ds : DSt V} (hg : Good g σ ds) (s : Sig) :
    Good g σ (get g σ s ds).1 := by
  cases s with
  | src i => exact hg
  | der j => exact (upd_ok hgr j ds hg).1

/-- **Get is consistent (pull).** Under the invariant, Get of any signal returns its
  current mathematical value (reactivity.derived.pull, reactivity.derived.glitch-free). -/
theorem get_val (hgr : g.Acyclic) {σ : Src V} {ds : DSt V} (hg : Good g σ ds) (s : Sig) :
    (get g σ s ds).2 = trueVal g σ s := by
  cases s with
  | src i => rfl
  | der j =>
    obtain ⟨g1, c1, _⟩ := upd_ok hgr j ds hg
    simp [get, g1.clean_val hgr j c1, trueVal]

/-- **Memoization.** Get of a clean derived changes nothing (in particular, runs no
  function) and returns its current mathematical value (reactivity.derived.memo). -/
theorem get_clean (hgr : g.Acyclic) {σ : Src V} {ds : DSt V} (hg : Good g σ ds) (j : Nat)
    (hc : ds.status j = .clean) : get g σ (.der j) ds = (ds, trueDer g σ j) := by
  simp [get, upd_clean g σ j ds hc, hg.clean_val hgr j hc]

/-- **At most one evaluation per derived per Get** (reactivity.derived.glitch-free: each
  affected derived is evaluated at most once, whatever the number of paths). -/
theorem get_runs_le (hgr : g.Acyclic) {σ : Src V} {ds : DSt V} (hg : Good g σ ds) (s : Sig) (x : Nat) :
    (get g σ s ds).1.runs x ≤ ds.runs x + 1 := by
  cases s with
  | src i => exact Nat.le_succ _
  | der j => exact ((upd_ok hgr j ds hg).2.2.runs x).1

/-! ### Effects -/

theorem checkDepsTop_good (hgr : g.Acyclic) (σ : Src V) :
    ∀ (l : List (Dep V)) (ds : DSt V), Good g σ ds → Good g σ (checkDepsTop g σ l ds).2
  | [], ds, h => h
  | d :: rest, ds, h => by
    unfold checkDepsTop
    split
    · split
      · exact checkDepsTop_good hgr σ rest ds h
      · exact h
    · rename_i j _
      dsimp only
      have h1 := (upd_ok hgr j ds h).1
      split
      · exact checkDepsTop_good hgr σ rest _ h1
      · exact h1

theorem isDirtyEff_props (hgr : g.Acyclic) (st : St V) (e : Nat) (hg : Good g st.src st.ds) :
    (isDirtyEff g st e).2.src = st.src ∧ Good g st.src (isDirtyEff g st e).2.ds ∧
    (isDirtyEff g st e).2.sched = st.sched ∧ (isDirtyEff g st e).2.log = st.log ∧
    (∀ x, x ≠ e → (isDirtyEff g st e).2.effStatus x = st.effStatus x) ∧
    ((isDirtyEff g st e).1 = false → (isDirtyEff g st e).2.effStatus e = .clean) := by
  unfold isDirtyEff
  split
  · rename_i h; exact ⟨rfl, hg, rfl, rfl, fun _ _ => rfl, fun _ => h⟩
  · exact ⟨rfl, hg, rfl, rfl, fun _ _ => rfl, fun h => by simp at h⟩
  · split
    · exact ⟨rfl, hg, rfl, rfl, fun _ _ => rfl, fun h => by simp at h⟩
    · have hc := checkDepsTop_good g hgr st.src (st.effDeps e) st.ds hg
      dsimp only
      split
      · exact ⟨rfl, hc, rfl, rfl, fun _ _ => rfl, fun h => by simp at h⟩
      · exact ⟨rfl, hc, rfl, rfl, fun x hx => by simp [fset_ne _ _ hx], fun _ => by simp⟩

theorem execEff_props (hgr : g.Acyclic) (e : Nat) (R : List Nat) :
    ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    Good g st.src st.ds → SchedInvR g st R →
    Good g (execEff g e p acc ws st).1.src (execEff g e p acc ws st).1.ds ∧
    SchedInvR g (execEff g e p acc ws st).1 R ∧
    (execEff g e p acc ws st).1.log = st.log ∧
    (p.NoWrite → (execEff g e p acc ws st).1.sched = st.sched ∧ (execEff g e p acc ws st).2.2 = ws)
  | .done, acc, ws, st, hg, hs => ⟨hg, hs, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | .read s k, acc, ws, st, hg, hs => by
    simp only [execEff]
    have := execEff_props hgr e R (k (get g st.src s st.ds).2)
      (record acc s (curVer st.src (get g st.src s st.ds).1 s) (get g st.src s st.ds).2) ws
      { st with ds := (get g st.src s st.ds).1 } (get_good g hgr hg s) hs
    exact ⟨this.1, this.2.1, this.2.2.1, fun hn => this.2.2.2 (hn _)⟩
  | .write i v next, acc, ws, st, hg, hs => by
    simp only [execEff]
    have := execEff_props hgr e R next acc
      (if v ≠ st.src.val i ∧ st.effStatus e = .clean then ws ++ [i] else ws)
      (set g st i v) (set_good g hg i v) (set_schedR g hs i v)
    exact ⟨this.1, this.2.1, by rw [this.2.2.1, set_log], fun hn => absurd hn (by simp [Eff.NoWrite])⟩

theorem selfInval_props (e : Nat) (he : e < g.nEff) (R : List Nat) :
    ∀ (ws : List Nat) (st : St V), SchedInvR g st R →
    (selfInval e ws st).src = st.src ∧ (selfInval e ws st).ds = st.ds ∧
    (selfInval e ws st).log = st.log ∧ SchedInvR g (selfInval e ws st) R
  | [], st, h => ⟨rfl, rfl, rfl, h⟩
  | i :: ws, st, h => by
    unfold selfInval
    simp only [List.foldl_cons]
    have step : ∀ st' : St V, st'.src = st.src → st'.ds = st.ds → st'.log = st.log →
        SchedInvR g st' R →
        (List.foldl (fun st i =>
          if directEff st (.src i) e then scheduleEffect st e .dirty
          else if affEff st (.src i) e then scheduleEffect st e .maybeDirty
          else st) st' ws).src = st.src ∧
        (List.foldl (fun st i =>
          if directEff st (.src i) e then scheduleEffect st e .dirty
          else if affEff st (.src i) e then scheduleEffect st e .maybeDirty
          else st) st' ws).ds = st.ds ∧
        (List.foldl (fun st i =>
          if directEff st (.src i) e then scheduleEffect st e .dirty
          else if affEff st (.src i) e then scheduleEffect st e .maybeDirty
          else st) st' ws).log = st.log ∧
        SchedInvR g (List.foldl (fun st i =>
          if directEff st (.src i) e then scheduleEffect st e .dirty
          else if affEff st (.src i) e then scheduleEffect st e .maybeDirty
          else st) st' ws) R := by
      intro st' h1 h2 h3 h4
      have := selfInval_props e he R ws st' h4
      unfold selfInval at this
      exact ⟨this.1.trans h1, this.2.1.trans h2, this.2.2.1.trans h3, this.2.2.2⟩
    have hsch : ∀ (st' : St V) (s : Status), SchedInvR g st' R → SchedInvR g (scheduleEffect st' e s) R := by
      intro st' s h' x hx
      by_cases hxe : x = e
      · subst hxe; exact ⟨he, Or.inl (by simp [scheduleEffect])⟩
      · simp only [scheduleEffect, fset_ne _ _ hxe] at hx ⊢
        have := h' x hx
        exact ⟨this.1, this.2.imp (fun m => List.mem_append_left _ m) id⟩
    split
    · exact step _ rfl rfl rfl (hsch _ _ h)
    · split
      · exact step _ rfl rfl rfl (hsch _ _ h)
      · exact step _ rfl rfl rfl h

theorem runEff_props (hgr : g.Acyclic) (e : Nat) (he : e < g.nEff) (R : List Nat) (st : St V)
    (hg : Good g st.src st.ds) (hs : SchedInvR g st (e :: R)) :
    Good g (runEff g e st).src (runEff g e st).ds ∧ SchedInvR g (runEff g e st) R ∧
    (runEff g e st).log = st.log ++ [e] ∧
    ((g.eff e).NoWrite → (runEff g e st).sched = st.sched) := by
  have hs0 : SchedInvR g { st with effStatus := fset st.effStatus e .clean } R := by
    intro x hx
    by_cases hxe : x = e
    · subst hxe; simp at hx
    · simp only [fset_ne _ _ hxe] at hx
      have := hs x hx
      refine ⟨this.1, this.2.imp id (fun m => ?_)⟩
      simp only [List.mem_cons] at m
      exact m.resolve_left hxe
  obtain ⟨g1, s1, l1, n1⟩ := execEff_props g hgr e R (g.eff e) [] []
    { st with effStatus := fset st.effStatus e .clean } hg hs0
  dsimp only [runEff]
  generalize execEff g e (g.eff e) [] [] { st with effStatus := fset st.effStatus e .clean } = r
    at g1 s1 l1 n1 ⊢
  obtain ⟨st1, acc, ws⟩ := r
  simp only at g1 s1 l1 n1 ⊢
  have s2 : SchedInvR g { st1 with effDeps := fset st1.effDeps e (acc.map (fun d => ({ sig := d.sig, ver := curVer st1.src st1.ds d.sig, val := curVal st1.src st1.ds d.sig } : Dep V))), effRan := fset st1.effRan e true } R := s1
  split
  · rename_i hc
    obtain ⟨a1, a2, a3, a4⟩ := selfInval_props g e he R ws _ s2
    refine ⟨by rw [a1, a2]; exact g1, a4, by rw [a3]; exact congrArg (· ++ [e]) l1, fun hn => ?_⟩
    exfalso
    have := (n1 hn).2
    subst this
    simp at hc
  · exact ⟨g1, s2, by simp [l1], fun hn => (n1 hn).1⟩

theorem visit_props (hgr : g.Acyclic) (e : Nat) (he : e < g.nEff) (R : List Nat) (st : St V)
    (hg : Good g st.src st.ds) (hs : SchedInvR g st (e :: R)) :
    Good g (visit g st e).src (visit g st e).ds ∧ SchedInvR g (visit g st e) R ∧
    ((visit g st e).log = st.log ∨ (visit g st e).log = st.log ++ [e]) ∧
    ((∀ x, (g.eff x).NoWrite) → (visit g st e).sched = st.sched) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := isDirtyEff_props g hgr st e hg
  have hs1 : SchedInvR g (isDirtyEff g st e).2 (e :: R) := by
    intro x hx
    by_cases hxe : x = e
    · subst hxe
      by_cases hb : (isDirtyEff g st x).1 = false
      · rw [p6 hb] at hx; exact absurd rfl hx
      · have := hs x (by
          intro hc
          -- when the check says dirty, the status of `x` is not clean
          unfold isDirtyEff at hb
          rw [hc] at hb
          simp at hb)
        exact ⟨this.1, by rw [p3]; exact this.2⟩
    · rw [p5 x hxe] at hx
      have := hs x hx
      exact ⟨this.1, by rw [p3]; exact this.2⟩
  unfold visit
  generalize hr : isDirtyEff g st e = r at p1 p2 p3 p4 p5 p6 hs1
  obtain ⟨b, st'⟩ := r
  simp only at p1 p2 p3 p4 p5 p6 hs1 ⊢
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨by rw [p1]; exact p2, fun x hx => ?_, Or.inl p4, fun _ => p3⟩
    have := hs1 x hx
    refine ⟨this.1, this.2.imp id (fun m => ?_)⟩
    simp only [List.mem_cons] at m
    rcases m with m | m
    · subst m; exact absurd (p6 rfl) hx
    · exact m
  | true =>
    simp only [ite_true]
    obtain ⟨q1, q2, q3, q4⟩ := runEff_props g hgr e he R st' (by rw [p1]; exact p2) hs1
    exact ⟨q1, q2, Or.inr (by rw [q3, p4]), fun hn => by rw [q4 (hn e), p3]⟩

theorem foldl_visit_props (hgr : g.Acyclic) :
    ∀ (l : List Nat) (st : St V), (∀ e ∈ l, e < g.nEff) →
    Good g st.src st.ds → SchedInvR g st l →
    Good g (l.foldl (visit g) st).src (l.foldl (visit g) st).ds ∧
    SchedInvR g (l.foldl (visit g) st) [] ∧
    (∃ L, L.Sublist l ∧ (l.foldl (visit g) st).log = st.log ++ L) ∧
    ((∀ x, (g.eff x).NoWrite) → (l.foldl (visit g) st).sched = st.sched)
  | [], st, _, hg, hs => ⟨hg, hs, ⟨[], List.Sublist.slnil, by simp⟩, fun _ => rfl⟩
  | e :: l, st, hl, hg, hs => by
    simp only [List.foldl_cons]
    obtain ⟨v1, v2, v3, v4⟩ := visit_props g hgr e (hl e (by simp)) l st hg hs
    obtain ⟨w1, w2, ⟨L, hL, hlog⟩, w4⟩ :=
      foldl_visit_props hgr l (visit g st e) (fun x hx => hl x (by simp [hx])) v1 v2
    refine ⟨w1, w2, ?_, fun hn => by rw [w4 hn, v4 hn]⟩
    rcases v3 with v3 | v3
    · exact ⟨L, hL.cons e, by rw [hlog, v3]⟩
    · exact ⟨e :: L, hL.cons_cons e, by rw [hlog, v3]; simp⟩

theorem todo_nodup (st : St V) : (todo g st).Nodup :=
  List.nodup_range.sublist (List.filter_sublist)

theorem mem_todo {st : St V} {e : Nat} : e ∈ todo g st ↔ e < g.nEff ∧ e ∈ st.sched := by
  simp [todo, List.mem_filter, List.mem_range]

/-- Properties of one round of a flush. -/
theorem round_props (hgr : g.Acyclic) (st : St V) (hg : Good g st.src st.ds) (hs : SchedInv g st) :
    Good g (round g st).src (round g st).ds ∧ SchedInv g (round g st) ∧
    (∃ L, L.Nodup ∧ (∀ e ∈ L, e ∈ st.sched) ∧ (round g st).log = st.log ++ L) ∧
    ((∀ x, (g.eff x).NoWrite) → (round g st).sched = []) := by
  have hs0 : SchedInvR g { st with sched := [] } (todo g st) := by
    intro x hx
    have := hs x hx
    have hm : x ∈ st.sched := by simpa using this.2
    exact ⟨this.1, Or.inr (mem_todo g |>.mpr ⟨this.1, hm⟩)⟩
  obtain ⟨r1, r2, ⟨L, hL, hlog⟩, r4⟩ := foldl_visit_props g hgr (todo g st) { st with sched := [] }
    (fun e he => (mem_todo g |>.mp he).1) hg hs0
  refine ⟨r1, r2, ⟨L, (todo_nodup g st).sublist hL, fun e he => (mem_todo g |>.mp (hL.subset he)).2,
    hlog⟩, r4⟩

/-! ### Flush -/

theorem flush_ok_props (P : St V → Prop) (hstep : ∀ st, P st → P (round g st)) :
    ∀ (n : Nat) (st st' : St V), P st → flush g n st = .ok st' → P st' ∧ st'.sched = []
  | 0, st, st', h0, hf => by
    unfold flush at hf
    split at hf
    · rename_i h; cases hf; exact ⟨h0, h⟩
    · cases hf
  | n + 1, st, st', h0, hf => by
    unfold flush at hf
    split at hf
    · rename_i h; cases hf; exact ⟨h0, h⟩
    · exact flush_ok_props P hstep n _ st' (hstep _ h0) hf

theorem flush_depth_props (P : St V → Prop) (hstep : ∀ st, P st → P (round g st)) :
    ∀ (n : Nat) (st st' : St V), P st → flush g n st = .depthExceeded st' → P st'
  | 0, st, st', h0, hf => by
    unfold flush at hf
    split at hf
    · cases hf
    · cases hf; exact h0
  | n + 1, st, st', h0, hf => by
    unfold flush at hf
    split at hf
    · cases hf
    · exact flush_depth_props P hstep n _ st' (hstep _ h0) hf

/-- The invariant of the whole machine. -/
def Inv (st : St V) : Prop := Good g st.src st.ds ∧ SchedInv g st

theorem round_inv (hgr : g.Acyclic) (st : St V) (h : Inv g st) : Inv g (round g st) :=
  ⟨(round_props g hgr st h.1 h.2).1, (round_props g hgr st h.1 h.2).2.1⟩

theorem init_inv (vals : Nat → V) : Inv g (init g vals) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; simp [init]
  · intro j; simp [init]
  · intro x d hd; simp [init] at hd
  · intro x d hd; simp [init] at hd
  · intro x d hd; simp [init] at hd
  · intro x v hv; simp [init] at hv
  · intro x hx; simp [init] at hx
  · intro e he
    simp only [init] at he ⊢
    split at he
    · rename_i h; exact ⟨h, Or.inl (List.mem_range.mpr h)⟩
    · exact absurd rfl he

/-- The states reachable from an initial state by the operations of the model: Set from
  outside any reaction, Get from outside any reaction, and Flush. -/
inductive Reachable (g : Graph V) : St V → Prop
  | init (vals : Nat → V) : Reachable g (init g vals)
  | set {st : St V} (i : Nat) (v : V) : Reachable g st → Reachable g (set g st i v)
  | get {st : St V} (s : Sig) : Reachable g st → Reachable g { st with ds := (get g st.src s st.ds).1 }
  | flushOk {st st' : St V} (n : Nat) : Reachable g st → flush g n st = .ok st' → Reachable g st'
  | flushDepth {st st' : St V} (n : Nat) : Reachable g st → flush g n st = .depthExceeded st' →
      Reachable g st'

theorem reachable_inv (hgr : g.Acyclic) {st : St V} (h : Reachable g st) : Inv g st := by
  induction h with
  | init vals => exact init_inv g vals
  | set i v _ ih =>
    exact ⟨set_good g ih.1 i v, set_schedR g ih.2 i v⟩
  | get s _ ih => exact ⟨get_good g hgr ih.1 s, ih.2⟩
  | @flushOk st st' n _ hf ih => exact (flush_ok_props g (Inv g) (round_inv g hgr) n st st' ih hf).1
  | @flushDepth st st' n _ hf ih => exact flush_depth_props g (Inv g) (round_inv g hgr) n st st' ih hf

end

end SvelteReactivity
