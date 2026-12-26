/-
  Annex D.1, package 07-reactivity-06: the requirements, for every state that the machine meets.

  `Met g H st` says that the machine meets the state `st`, between two operations or in the middle of
  one (a flush, a teardown, a write of an effect), and that `H` is the history of the runs until then.
  Each theorem states one requirement for all graphs, programs and states.

  Clause references: sec-reactivity-reading, sec-get, sec-internalset, sec-markreactions,
  sec-commitdependencies, sec-isdirty, sec-updatederived, sec-reactivity-equality,
  sec-scheduleselfinvalidation, sec-reactivity-invariant-reruns.
-/
import SvelteReactivity.Pkg07Reactivity06Path

namespace SvelteReactivity.Pkg07Reactivity06

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects06 (directEff_src steps7_frame execEff_ws runEff_normal beforeFn)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V)

/-! ### The states of the machine -/

/-- The machine meets `st`, with the history `H`: there are steps from an initial state to it. -/
def Met (H : Hist) (st : St V) : Prop := ∃ vals L, Path g L (Hist.init, init g vals) (H, st)

variable {g}

theorem Met.path {H H' : Hist} {a b : St V} {L : List (Tr V)} (h : Met g H a) (p : Path g L (H, a) (H', b)) :
    Met g H' b := by
  obtain ⟨vals, L0, p0⟩ := h; exact ⟨vals, _, p0.append p⟩

/-- Every state between two operations is met. -/
theorem Met.of_reachable (hrm : g.Std) {st : St V} (h : Reachable g st) : ∃ H, Met g H st := by
  obtain ⟨vals, L, H, p⟩ := reachable_path g hrm h; exact ⟨H, vals, L, p⟩

/-- So is every state in the middle of an operation. -/
theorem Met.inside {L : List (Tr V)} {a b : Hist × St V} (p : Path g L a b) (h : Met g a.1 a.2) :
    ∀ t ∈ L, (∃ H, Met g H t.2.1) ∧ ∃ H, Met g H t.2.2 := by
  induction p with
  | nil _ => intro t ht; simp at ht
  | cons hm _ ih =>
    have h1 := h.path (.one hm)
    intro t ht
    rcases List.mem_cons.mp ht with ht | ht
    · subst ht; exact ⟨⟨_, h⟩, ⟨_, h1⟩⟩
    · exact ih h1 t ht

section
variable (hgr : g.Acyclic) (hrm : g.Std)
include hgr hrm

theorem Met.good {H : Hist} {st : St V} (h : Met g H st) : Good1 g H st := by
  obtain ⟨vals, _, p⟩ := h; exact path_good hgr hrm p (init_good1 g vals)

theorem Met.core {H : Hist} {st : St V} (h : Met g H st) : Core g st := (h.good hgr hrm).core

/-! ### reactivity.get.dynamic -/

/-- **The dependencies of a reaction are exactly the signals read by its most recent run**
  (reactivity.get.dynamic). For an effect, the signals that its last run read outside `untrack`, unless
  it was suspended since (sec-suspendownedeffects), whatever that run wrote, read inside `untrack` or
  threw. For a derived that has a value, the signals that its function reads when the reads are answered
  by the recorded values. -/
theorem get_dynamic {H : Hist} {st : St V} (h : Met g H st) :
    (∀ e, H.cut e = false → ∀ s, s ∈ sigs (st.effDeps e) ↔ s ∈ H.reads e) ∧
    ∀ k, (st.ds.val k).isSome → ∀ s, s ∈ sigs (st.ds.deps k) ↔ s ∈ (g.fn k).reads (oracle (st.ds.deps k)) := by
  have hg := h.good hgr hrm
  refine ⟨fun e hc s => ?_, fun k hv s => ?_⟩
  · rw [(hg.deps e).2 hc]; exact mem_firsts
  · rcases hg.core.tidy.order k with h0 | h0
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
      have := (hg.core.good.trace k v hv).2
      rw [h0] at this ⊢
      constructor
      · intro hs; simp [sigs] at hs
      · intro hs; have := this s hs; simp [lookup] at this
    · constructor
      · intro hs; rw [h0] at hs; exact mem_firsts.mp hs
      · intro hs; rw [h0]; exact mem_firsts.mpr hs

omit hgr in
/-- The run itself: after a run of `e` its dependencies are the reads of that run, in every state. -/
theorem run_reads (e : Nat) (st : St V) (s : Sig) :
    s ∈ sigs ((runEff g e st).effDeps e) ↔ s ∈ runReads g e st := by
  rw [runEff_firsts g hrm]; exact mem_firsts

/-! ### reactivity.get.dedupe -/

/-- **A signal that is read several times is recorded once, and its change invalidates once**
  (reactivity.get.dedupe): the dependencies of a reaction have no duplicates, no [[Reactions]] list has
  a reaction twice, and a write adds an effect to the schedule at most once. -/
theorem get_dedupe {H : Hist} {st : St V} (h : Met g H st) :
    (∀ e, (sigs (st.effDeps e)).Nodup) ∧ (∀ k, (sigs (st.ds.deps k)).Nodup) ∧ (∀ s, (st.ds.rx s).Nodup) ∧
    ∀ i v e, (set g st i v).sched.count e ≤ st.sched.count e + 1 := by
  have hg := h.good hgr hrm
  refine ⟨fun e => ?_, sigs_nodup g hg.core.tidy, hg.core.tidy.uniq, fun i v e => ?_⟩
  · cases hc : H.cut e
    · rw [(hg.deps e).2 hc]; exact nodup_firsts _
    · rw [(hg.deps e).1 hc]; exact List.nodup_nil
  · by_cases hv : g.srcEquals i v (st.src.val i) = true
    · rw [set_eq_self g st i v hv]; omega
    · rw [set_ne g st i v hv]
      show List.count e (st.sched ++ (List.range g.nEff).filter _) ≤ _
      rw [List.count_append]
      have : ∀ p : Nat → Bool, ((List.range g.nEff).filter p).count e ≤ 1 := fun p =>
        List.nodup_iff_count.mp (List.nodup_range.filter p) e
      have := this (fun e => affEff (bump st i v) (.src i) e && decide ((bump st i v).effStatus e ≠ .dirty))
      omega

/-! ### reactivity.get.tracks -/

/-- The last run of effect `e` read the source `i` outside `untrack`, or a derived that depends on it. -/
def Uses (H : Hist) (st : St V) (i e : Nat) : Prop :=
  ∃ s ∈ H.reads e, s = .src i ∨ ∃ j, s = .der j ∧ DependsOn st.ds (.src i) j

theorem uses_iff {H : Hist} {st : St V} (h : Met g H st) {e : Nat} (hc : H.cut e = false) (i : Nat) :
    Uses H st i e ↔ EffDependsOn st (.src i) e := by
  have hd := (get_dynamic hgr hrm h).1 e hc
  constructor
  · rintro ⟨s, hs, hp⟩
    obtain ⟨d, hm, rfl⟩ := List.mem_map.mp ((hd s).mpr hs)
    exact ⟨d, hm, hp⟩
  · rintro ⟨d, hm, hp⟩
    exact ⟨d.sig, (hd _).mp (List.mem_map.mpr ⟨d, hm, rfl⟩), hp⟩

omit hgr hrm in
theorem sched_grows (st : St V) (i : Nat) (v : V) (e : Nat) (he : e ∈ st.sched) : e ∈ (set g st i v).sched := by
  by_cases hv : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v hv]; exact he
  · rw [set_ne g st i v hv]; exact List.mem_append_left _ he

/-- **A tracked read makes a dependency, and nothing else does** (reactivity.get.tracks). When a write
  changes source `i`, MarkReactions, which follows the [[Reactions]] lists recursively (`setR`, for any
  sufficient depth `n`), invalidates (marks and schedules) an effect that exists, is not inert and was
  not dropped by a flush that ended early exactly if its last run read `i` outside `untrack`, or read so
  a derived that depends on `i`; the status and the schedule of any other effect do not change. -/
theorem get_tracks {st : St V} (hr : Reachable g st) : ∃ H, Met g H st ∧
    ∀ i v, ¬ g.srcEquals i v (st.src.val i) = true → ∃ N, ∀ n, N ≤ n →
      ∀ e, e < g.nEff → st.live e = true → e ∉ st.held → H.cut e = false →
        (Uses H st i e → (setR g none n st i v).effStatus e ≠ .clean ∧ e ∈ (setR g none n st i v).sched) ∧
        (¬ Uses H st i e → (setR g none n st i v).effStatus e = st.effStatus e ∧
          (e ∈ (setR g none n st i v).sched ↔ e ∈ st.sched)) := by
  obtain ⟨H, hm⟩ := Met.of_reachable hrm hr
  have hc := hm.core hgr hrm
  refine ⟨H, hm, fun i v hv => ?_⟩
  obtain ⟨N, hN⟩ := setR_eq g (Topo.of_good hc.good) hc.tidy hc.none i v
  refine ⟨N, fun n hn e he hl hh hcut => ?_⟩
  obtain ⟨_, h2, h3⟩ := (hN n hn).1
  rw [h2, h3, uses_iff hgr hrm hm hcut]
  refine ⟨propagation_effects hgr hrm hr i v hv e he hl hh, fun hd => ?_⟩
  obtain ⟨a, b⟩ := (propagation_exact st i v).2 e hd
  exact ⟨a, b, sched_grows st i v e⟩

/-- The same for the deriveds (reactivity.get.tracks): a write invalidates a derived exactly if the
  derived depends on the source through the reads of the last evaluations. -/
theorem get_tracks_derived {st : St V} (hr : Reachable g st) (i : Nat) (v : V)
    (hv : ¬ g.srcEquals i v (st.src.val i) = true) : ∃ N, ∀ n, N ≤ n → ∀ k,
      (DependsOn st.ds (.src i) k → (setR g none n st i v).ds.status k ≠ .clean) ∧
      (¬ DependsOn st.ds (.src i) k → (setR g none n st i v).ds.status k = st.ds.status k) := by
  have hc := reachable_core g hgr hrm hr
  obtain ⟨N, hN⟩ := setR_eq g (Topo.of_good hc.good) hc.tidy hc.none i v
  refine ⟨N, fun n hn k => ?_⟩
  rw [((hN n hn).1.1 k)]
  exact ⟨(propagation_deriveds hgr hrm hr i v hv).1 k, (propagation_exact st i v).1 k⟩

/-- **A write in the middle of a flush invalidates no reaction that did not read the signal**
  (reactivity.get.tracks): for every state that the machine meets, and for a write by the program or by
  the function of an effect `x` that runs. -/
theorem write_exact {H : Hist} {st : St V} (h : Met g H st) (i : Nat) (v : V) : ∃ N, ∀ n, N ≤ n → ∀ act,
    (∀ e, H.cut e = false → ¬ Uses H st i e → (setR g act n st i v).effStatus e = st.effStatus e ∧
      (e ∈ (setR g act n st i v).sched → e ∈ st.sched)) ∧
    ∀ k, ¬ DependsOn st.ds (.src i) k → (setR g act n st i v).ds.status k = st.ds.status k := by
  have hc := h.core hgr hrm
  obtain ⟨N, hN⟩ := setR_eq g (Topo.of_good hc.good) hc.tidy hc.none i v
  refine ⟨N, fun n hn act => ⟨fun e hcut hu => ?_, fun k hk => ?_⟩⟩
  · rw [uses_iff hgr hrm h hcut] at hu
    obtain ⟨a, b⟩ := (propagation_exact st i v).2 e hu
    cases act with
    | none => obtain ⟨_, h2, h3⟩ := (hN n hn).1; rw [h2, h3]; exact ⟨a, b⟩
    | some x =>
      obtain ⟨_, h2, h3⟩ := (hN n hn).2 x
      rw [h2, h3]
      constructor
      · by_cases hx : e = x
        · subst hx; exact setBy_status g e st i v
        · rw [setBy_status_ne g hx]; exact a
      · intro hm
        simp only [setBy, List.mem_filter] at hm
        exact b hm.1
  · have := (propagation_exact (g := g) st i v).1 k hk
    cases act with
    | none => rw [(hN n hn).1.1]; exact this
    | some x => rw [((hN n hn).2 x).1]; exact this

/-! ### reactivity.derived.maybe-dirty-check, reactivity.derived.check-order -/

omit hgr hrm in
theorem top (P : Nat → Prop) (hP : ∀ p, ¬ P p) (l : List (Dep V)) :
    ∀ d ∈ l, ∀ j, d.sig = .der j → ∀ p, P p → j ≤ p := fun _ _ _ _ p hp => absurd hp (hP p)

/-- **A `maybe-dirty` effect runs again only if one of its dependencies, once brought up to date, has a
  version different from the recorded one** (reactivity.derived.maybe-dirty-check), whether its last run
  completed or threw. The visit of a flush checks it; without such a dependency the effect does not run
  and becomes `clean`. -/
theorem maybe_dirty_check {H : Hist} {st : St V} (h : Met g H st) {e : Nat} (hs : st.effStatus e = .maybeDirty) :
    ((isDirtyEff g st e).1 = true ↔
      ∃ d ∈ st.effDeps e, curVer st.src (bring g st.src [] (st.effDeps e) st.ds) d.sig ≠ d.ver) ∧
    ((∀ d ∈ st.effDeps e, curVer st.src (bring g st.src [] (st.effDeps e) st.ds) d.sig = d.ver) →
      (visit g st e).log = st.log) := by
  have hc := h.core hgr hrm
  have h1 : (isDirtyEff g st e).1 = (checkAt g st.src [] (st.effDeps e) st.ds).1 := by
    unfold isDirtyEff; rw [hs]; dsimp only; rw [checkDepsTop_eq]
    split
    · rename_i hb; exact hb.symm
    · rename_i hb; exact (by simpa using hb : _ = false).symm
  have h2 : (isDirtyEff g st e).1 = true ↔ ∃ d ∈ st.effDeps e,
      curVer st.src (bring g st.src [] (st.effDeps e) st.ds) d.sig ≠ d.ver := by
    rw [h1]
    exact checkAt_iff g st.src hgr hrm [] NoP _ _ (top NoP (fun _ h => h) _)
      (fun d hd => (((h.good hgr hrm).known e).dep d hd).1) hc.good hc.conn
  refine ⟨h2, fun hall => ?_⟩
  have hf : ¬ (isDirtyEff g st e).1 = true := fun ht => by
    obtain ⟨d, hd, hne⟩ := h2.mp ht; exact hne (hall d hd)
  have hl : (isDirtyEff g st e).2.log = st.log := by
    unfold isDirtyEff; split
    · rfl
    · rfl
    · dsimp only; split <;> rfl
  unfold visit
  split
  · rfl
  · split
    · dsimp only; rw [ite_eq_right hf]; exact hl
    · rfl

/-- The same for a derived that has a value (reactivity.derived.maybe-dirty-check): UpdateDerived
  evaluates it exactly if a dependency, once brought up to date, has another version. -/
theorem maybe_dirty_check_derived {H : Hist} {st : St V} (h : Met g H st) (stk : Stk) {k : Nat}
    (hs : st.ds.status k = .maybeDirty) (hv : (st.ds.val k).isSome) :
    (upd g st.src stk k st.ds).runs k = st.ds.runs k + 1 ↔
      ∃ d ∈ st.ds.deps k, curVer st.src (bring g st.src stk (st.ds.deps k) st.ds) d.sig ≠ d.ver := by
  have hc := h.core hgr hrm
  rw [upd_runs g st.src hgr hrm stk k st.ds NoP hc.good hc.conn (fun _ h => h.elim)]
  have h1 : (isDirtyDer st.src k (fun stk' j _ ds' => upd g st.src stk' j ds') stk st.ds).1 =
      (checkAt g st.src stk (st.ds.deps k) st.ds).1 := by
    unfold isDirtyDer; rw [hs]; dsimp only
    rw [ite_eq_right (by simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp hv]),
      checkDeps_eq g st.src k stk _ _ (hc.good.below k)]
    split
    · rename_i hb; exact hb.symm
    · rename_i hb; exact (by simpa using hb : _ = false).symm
  rw [h1, ← checkAt_iff g st.src hgr hrm stk NoP _ _ (top NoP (fun _ h => h) _) (hc.good.depVer k) hc.good hc.conn]
  split
  · simp [*]
  · simp [*]

/-- What the check of the dependencies `l`, that starts in `ds`, does: `r` is its answer and the state
  after it. It brings up to date the dependencies of a prefix of `l`, in the order of `l`, and nothing
  after it; the prefix ends at the first dependency whose version changed, or is the whole list. -/
def InOrder (g : Graph V) (σ : Src V) (stk : Stk) (l : List (Dep V)) (ds : DSt V) (r : Bool × DSt V) : Prop :=
  (r.1 = true ∧ ∃ pre d post, l = pre ++ d :: post ∧ r.2 = bring g σ stk (pre ++ [d]) ds ∧
    (∀ p ∈ pre, curVer σ r.2 p.sig = p.ver) ∧ curVer σ r.2 d.sig ≠ d.ver) ∨
  (r.1 = false ∧ r.2 = bring g σ stk l ds ∧ ∀ p ∈ l, curVer σ r.2 p.sig = p.ver)

theorem checkAt_inOrder {σ : Src V} (stk : Stk) (l : List (Dep V)) (ds : DSt V) (hg : Good g σ ds) (hp : ConnP NoP ds) :
    InOrder g σ stk l ds (checkAt g σ stk l ds) := by
  obtain ⟨h1, h2⟩ := checkAt_split g σ hgr hrm stk NoP l ds (top NoP (fun _ h => h) l) hg hp
  cases hb : (checkAt g σ stk l ds).1
  · exact Or.inr ⟨hb, h2 hb⟩
  · exact Or.inl ⟨hb, h1 hb⟩

/-- **The check follows the order of the first reads and stops at the first change**
  (reactivity.derived.check-order), for an effect: the list that it follows is the signals that the last
  run read outside `untrack`, in the order in which the run first read them, and the deriveds after the
  first changed dependency are not touched. -/
theorem check_order {H : Hist} {st : St V} (h : Met g H st) {e : Nat} (hs : st.effStatus e = .maybeDirty)
    (hc : H.cut e = false) :
    sigs (st.effDeps e) = firsts (H.reads e) ∧
    InOrder g st.src [] (st.effDeps e) st.ds ((isDirtyEff g st e).1, (isDirtyEff g st e).2.ds) := by
  have hco := h.core hgr hrm
  refine ⟨((h.good hgr hrm).deps e).2 hc, ?_⟩
  have := checkAt_inOrder hgr hrm [] (st.effDeps e) st.ds hco.good hco.conn
  have e1 : ((isDirtyEff g st e).1, (isDirtyEff g st e).2.ds) = checkAt g st.src [] (st.effDeps e) st.ds := by
    unfold isDirtyEff; rw [hs]; dsimp only; rw [checkDepsTop_eq]
    split
    · rename_i hb; exact Prod.ext hb.symm rfl
    · rename_i hb; exact Prod.ext (by simpa using hb : _ = false).symm rfl
  rw [e1]; exact this

/-- The same for a derived (reactivity.derived.check-order). The status that IsDirty stores is not part
  of the statement (`ds'` is the state before step 5 of sec-isdirty). -/
theorem check_order_derived {H : Hist} {st : St V} (h : Met g H st) (stk : Stk) {k : Nat}
    (hs : st.ds.status k = .maybeDirty) (hv : (st.ds.val k).isSome) :
    (∀ s, s ∈ sigs (st.ds.deps k) ↔ s ∈ (g.fn k).reads (oracle (st.ds.deps k))) ∧
    (st.ds.deps k = [] ∨ sigs (st.ds.deps k) = firsts ((g.fn k).reads (oracle (st.ds.deps k)))) ∧
    ∃ ds', InOrder g st.src stk (st.ds.deps k) st.ds
        ((isDirtyDer st.src k (fun stk' j _ ds' => upd g st.src stk' j ds') stk st.ds).1, ds') ∧
      (isDirtyDer st.src k (fun stk' j _ ds' => upd g st.src stk' j ds') stk st.ds).2.runs = ds'.runs := by
  have hco := h.core hgr hrm
  refine ⟨(get_dynamic hgr hrm h).2 k hv, hco.tidy.order k, (checkAt g st.src stk (st.ds.deps k) st.ds).2, ?_⟩
  have := checkAt_inOrder hgr hrm stk (st.ds.deps k) st.ds hco.good hco.conn
  unfold isDirtyDer; rw [hs]; dsimp only
  rw [ite_eq_right (by simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp hv]),
    checkDeps_eq g st.src k stk _ _ (hco.good.below k)]
  generalize checkAt g st.src stk (st.ds.deps k) st.ds = r at this ⊢
  obtain ⟨b, ds'⟩ := r
  cases b <;> exact ⟨this, rfl⟩

/-! ### reactivity.derived.evaluated-by-dependents -/

/-- **The check of an effect evaluates the deriveds that it depends on**
  (reactivity.derived.evaluated-by-dependents). The write evaluates nothing. When a flush checks a
  `maybe-dirty` effect, each derived `k` whose source changed and that the check reaches (`pre`: all
  its dependencies, if none of them changed) is evaluated then, once. -/
theorem evaluated_by_dependents {H : Hist} {st : St V} (h : Met g H st) :
    (∀ i v, (set g st i v).ds.runs = st.ds.runs) ∧
    ∀ e, st.effStatus e = .maybeDirty → ∃ pre post, st.effDeps e = pre ++ post ∧
      ((isDirtyEff g st e).1 = false → post = []) ∧
      ((isDirtyEff g st e).1 = true → ∃ d, pre.getLast? = some d ∧ curVer st.src (isDirtyEff g st e).2.ds d.sig ≠ d.ver) ∧
      ∀ k, Sig.der k ∈ sigs pre → SrcStale st.src st.ds k → (isDirtyEff g st e).2.ds.runs k = st.ds.runs k + 1 := by
  refine ⟨fun i v => funext fun x => ((set_ds g st i v).1 x).2.2.2, fun e hs => ?_⟩
  have hco := h.core hgr hrm
  have e1 : ((isDirtyEff g st e).1, (isDirtyEff g st e).2.ds) = checkAt g st.src [] (st.effDeps e) st.ds := by
    unfold isDirtyEff; rw [hs]; dsimp only; rw [checkDepsTop_eq]
    split
    · rename_i hb; exact Prod.ext hb.symm rfl
    · rename_i hb; exact Prod.ext (by simpa using hb : _ = false).symm rfl
  have ho := checkAt_inOrder hgr hrm [] (st.effDeps e) st.ds hco.good hco.conn
  rw [← e1] at ho
  have ev : ∀ l k, SrcStale st.src st.ds k → Sig.der k ∈ sigs l →
      (bring g st.src [] l st.ds).runs k = st.ds.runs k + 1 := fun l k h1 h2 =>
    bring_evaluates g st.src hgr hrm [] NoP k l st.ds (top NoP (fun _ h => h) l) hco.good hco.conn h1 h2
  rcases ho with ⟨a, pre, d, post, b, c, _, c'⟩ | ⟨a, c, _⟩
  · refine ⟨pre ++ [d], post, by rw [b]; simp, fun hb => ?_, fun _ => ⟨d, by simp, c'⟩, fun k hk hst => ?_⟩
    · dsimp only at a; rw [a] at hb; cases hb
    · dsimp only at c; rw [c]; exact ev _ k hst hk
  · refine ⟨st.effDeps e, [], by simp, fun _ => rfl, fun hb => ?_, fun k hk hst => ?_⟩
    · dsimp only at a; rw [a] at hb; cases hb
    · dsimp only at c; rw [c]; exact ev _ k hst hk

omit hgr in
/-- **In a flush, deriveds are evaluated only while an effect is checked or runs, in the order in which
  the effects are checked** (reactivity.derived.evaluated-by-dependents): the traversal checks the
  effects in tree order, and so does the end of the batch for the user effects; every step that
  evaluates a derived is the check of an effect or the run of an effect. -/
theorem evaluated_in_order (st : St V) (H : Hist) :
    (∃ L H', Path g L (H, st) (H', pass g st) ∧ (checks L).Sublist (travList g) ∧
      ∀ t ∈ L, t.2.2.ds.runs ≠ t.2.1.ds.runs → ∃ e, t.1 = .check e ∨ t.1 = .run e) ∧
    ∃ L H', Path g L (H, st) (H', commit g st) ∧ (checks L).Sublist (userRun g st) ∧
      ∀ t ∈ L, t.2.2.ds.runs ≠ t.2.1.ds.runs → ∃ e, t.1 = .check e ∨ t.1 = .run e := by
  have key : ∀ (L : List (Tr V)) (a b : Hist × St V), Path g L a b → InFlush L →
      ∀ t ∈ L, t.2.2.ds.runs ≠ t.2.1.ds.runs → ∃ e, t.1 = .check e ∨ t.1 = .run e := by
    intro L a b p
    induction p with
    | nil _ => intro _ t ht; simp at ht
    | @cons l a b c L hm _ ih =>
      intro hf t ht hne
      rcases List.mem_cons.mp ht with h | h
      · subst h
        have hl : l.evaluates = true := by
          cases he : l.evaluates
          · exact absurd (micro_runs hrm hm he) hne
          · rfl
        have := (hf _ (List.mem_cons_self ..)).1
        cases l <;> simp_all [Lab.evaluates]
      · exact ih (fun t ht => hf t (List.mem_cons_of_mem _ ht)) t h hne
  obtain ⟨L1, H1, p1, q1, f1⟩ := pass_steps g st H
  obtain ⟨L2, H2, p2, q2, f2⟩ := commit_steps g st H
  exact ⟨⟨L1, H1, p1, q1, key L1 _ _ p1 f1⟩, ⟨L2, H2, p2, q2, key L2 _ _ p2 f2⟩⟩

/-! ### reactivity.derived.unread-not-evaluated -/

omit hgr hrm in
theorem NoReader.congr {k : Nat} {a b : DSt V} (h : NoReader k a) (hd : b.deps = a.deps) : NoReader k b := fun x => by
  rw [hd]; exact h x

theorem getEff_unread {σ : Src V} (stk : Stk) {k : Nat} (s : Sig) (hsk : s ≠ .der k) (ds : DSt V) (hg : Good g σ ds)
    (hp : ConnP NoP ds) (hn : NoReader k ds) (hn' : NoReader k (getEff g σ stk s ds).1) :
    (getEff g σ stk s ds).1.runs k = ds.runs k := by
  have key : UnQ σ k ds (getEff g σ stk s ds).1 := by
    cases s with
    | src i => exact Or.inl ⟨rfl, hn⟩
    | der j =>
      have hkj : k ≠ j := fun e => hsk (by rw [e])
      simp only [getEff, connGet_eq]
      split
      · have p1 := setConn_connP hp j
        have hP : ∀ p, (NoP p ∨ p = j) → j ≤ p := fun p h => h.elim (fun h => h.elim) (fun e => Nat.le_of_eq e.symm)
        have r2 := upd_unQ g σ hgr hrm stk k j hkj (setConn ds j) (fun x => NoP x ∨ x = j) (setConn_good hg j) p1 hP hn
        obtain ⟨g2, _⟩ := upd_ok hgr hrm stk j (setConn ds j) (fun x => NoP x ∨ x = j) (setConn_good hg j) p1 hP
        split
        · exact UnQ.trans (a := ds) (b := upd g σ stk j (setConn ds j)) r2 (UnQ.ofLinks (LinkStep.recon _ j))
            (recon_spec _ g2.below j).1.frame
        · exact r2
      · exact upd_unQ g σ hgr hrm stk k j hkj ds NoP hg hp (fun _ h => h.elim) hn
  exact key.elim (·.1) (fun ⟨y, hy, _⟩ => absurd hy (hn' y))

theorem getU_unread {σ : Src V} (stk : Stk) {k : Nat} (s : Sig) (hsk : s ≠ .der k) (ds : DSt V) (hg : Good g σ ds)
    (hp : ConnP NoP ds) (hn : NoReader k ds) (hn' : NoReader k (getU g σ stk s ds).1) :
    (getU g σ stk s ds).1.runs k = ds.runs k := by
  cases s with
  | src i => rfl
  | der j => exact upd_unread g σ hgr hrm stk k j (fun e => hsk (by rw [e])) ds NoP hg hp (fun _ h => h.elim) hn hn'

/-- While the function of effect `e` runs, something reads derived `k`: the function itself, inside or
  outside `untrack`, or a derived that is evaluated during the run. -/
def ReadIn (g : Graph V) (k e : Nat) : Eff V → List (Dep V) → St V → Prop
  | .done, _, _ => False
  | .throw, _, _ => False
  | .read s kp, acc, st =>
    let r := getEff g st.src [sigs acc ++ [s]] s st.ds
    s = .der k ∨ ¬ NoReader k r.1 ∨ ReadIn g k e (kp r.2) (record acc s (curVer st.src r.1 s) r.2) { st with ds := r.1 }
  | .readU s kp, acc, st =>
    let r := getU g st.src [sigs acc] s st.ds
    s = .der k ∨ ¬ NoReader k r.1 ∨ ReadIn g k e (kp r.2) acc { st with ds := r.1 }
  | .write i v next, acc, st => ReadIn g k e next acc (setBy g e st i v)

theorem execEff_unread (k e : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V), Core g st →
    NoReader k st.ds → ¬ ReadIn g k e p acc st →
    (execEff g e p acc ws st).1.ds.runs k = st.ds.runs k ∧ NoReader k (execEff g e p acc ws st).1.ds
  | .done, _, _, _, _, hn, _ => ⟨rfl, hn⟩
  | .throw, _, _, _, _, hn, _ => ⟨rfl, hn⟩
  | .read s kp, acc, ws, st, hc, hn, hr => by
    simp only [ReadIn, not_or, Classical.not_not] at hr
    obtain ⟨h1, h2, h3⟩ := hr
    obtain ⟨g1, p1, _⟩ := getEff_ok g hgr hrm st.src [sigs acc ++ [s]] s st.ds hc.good hc.conn
    have ho := getEff_op g st.src hgr hrm [sigs acc ++ [s]] s st.ds hc.good hc.conn
    simp only [execEff]
    obtain ⟨a, b⟩ := execEff_unread k e _ _ ws _ (hc.op g g1 p1 ho) h2 h3
    exact ⟨a.trans (getEff_unread hgr hrm _ s h1 st.ds hc.good hc.conn hn h2), b⟩
  | .readU s kp, acc, ws, st, hc, hn, hr => by
    simp only [ReadIn, not_or, Classical.not_not] at hr
    obtain ⟨h1, h2, h3⟩ := hr
    obtain ⟨g1, p1, _⟩ := getU_ok g hgr hrm st.src [sigs acc] s st.ds hc.good hc.conn
    have ho := getU_op g st.src hgr hrm [sigs acc] s st.ds hc.good hc.conn
    simp only [execEff]
    obtain ⟨a, b⟩ := execEff_unread k e _ _ ws _ (hc.op g g1 p1 ho) h2 h3
    exact ⟨a.trans (getU_unread hgr hrm _ s h1 st.ds hc.good hc.conn hn h2), b⟩
  | .write i v next, acc, ws, st, hc, hn, hr => by
    simp only [execEff]
    have hd := set_ds g st i v
    obtain ⟨a, b⟩ := execEff_unread k e next acc
      (if ¬ g.srcEquals i v (st.src.val i) = true ∧ (setBy g e st i v).effStatus e = .clean then ws ++ [i] else ws)
      (setBy g e st i v) (hc.setBy g e i v) (hn.congr hd.2.2.2.1) hr
    exact ⟨a.trans ((hd.1 k).2.2.2), b⟩

/-- Nothing reads derived `k` in the step `t`: no derived has it as a dependency when the step ends, a
  read by the program is a read of something else, an effect that is checked does not depend on it, and
  nothing reads it while an effect runs. -/
def Unread (g : Graph V) (k : Nat) (t : Tr V) : Prop :=
  NoReader k t.2.2.ds ∧ match t.1 with
    | .get s => s ≠ .der k
    | .check e => Sig.der k ∉ sigs (t.2.1.effDeps e)
    | .run e => ¬ ReadIn g k e (g.eff e) [] (runStart e t.2.1)
    | _ => True

omit hgr in
theorem runEff_runs (e : Nat) (st : St V) :
    (runEff g e st).ds.runs = (execEff g e (g.eff e) [] [] (runStart e st)).1.ds.runs := by
  unfold runEff
  dsimp only
  split
  · exact (linkEff_ver g e _ _ _ hrm).2.2.1
  · show (recheck _ _).ds.runs = _
    rw [(steps7_frame _ _ _ _).2.1]
    exact (linkEff_ver g e _ _ _ hrm).2.2.1

theorem micro_unread {l : Lab} {a b : Hist × St V} (hm : Micro g l a b) (hc : Core g a.2) (k : Nat)
    (hn : NoReader k a.2.ds) (hu : Unread g k (l, a.2, b.2)) : b.2.ds.runs k = a.2.ds.runs k := by
  obtain ⟨h1, h2⟩ := hu
  cases hl : l.evaluates with
  | false => rw [micro_runs hrm hm hl]
  | true =>
    cases hm with
    | get H st s =>
      cases s with
      | src i => rfl
      | der j =>
        exact upd_unread g st.src hgr hrm [] k j (fun e => h2 (by rw [e])) st.ds NoP hc.good hc.conn
          (fun _ h => h.elim) hn h1
    | check H st e =>
      have h1 : NoReader k (isDirtyEff g st e).2.ds := h1
      have h2 : Sig.der k ∉ sigs (st.effDeps e) := h2
      show (isDirtyEff g st e).2.ds.runs k = _
      have hd : (isDirtyEff g st e).2.ds = st.ds ∨
          (isDirtyEff g st e).2.ds = (checkAt g st.src [] (st.effDeps e) st.ds).2 := by
        unfold isDirtyEff; split
        · exact Or.inl rfl
        · exact Or.inl rfl
        · right; dsimp only; rw [checkDepsTop_eq]; split <;> rfl
      rcases hd with hd | hd
      · rw [hd]
      · rw [hd] at h1 ⊢
        have ho := checkAt_inOrder hgr hrm [] (st.effDeps e) st.ds hc.good hc.conn
        have : ∃ l', (∀ x ∈ sigs l', x ∈ sigs (st.effDeps e)) ∧
            (checkAt g st.src [] (st.effDeps e) st.ds).2 = bring g st.src [] l' st.ds := by
          rcases ho with ⟨_, pre, d, post, b, c, _⟩ | ⟨_, c, _⟩
          · refine ⟨pre ++ [d], fun x hx => ?_, c⟩
            rw [b]; simp only [sigs, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
            simp at hx; grind
          · exact ⟨_, fun _ h => h, c⟩
        obtain ⟨l', hs, he⟩ := this
        rw [he] at h1 ⊢
        exact (bring_unQ g st.src hgr hrm [] k NoP l' st.ds (top NoP (fun _ h => h) l') hc.good hc.conn
          (fun h => h2 (hs _ h)) hn).elim (·.1) (fun ⟨y, hy, _⟩ => absurd hy (h1 y))
    | run H st e w _ _ =>
      show (runEff g e st).ds.runs k = _
      rw [runEff_runs hrm]
      exact (execEff_unread hgr hrm k e (g.eff e) [] [] (runStart e st) (hc.same g rfl rfl rfl rfl) hn h2).1
    | set => simp [Lab.evaluates] at hl
    | create => simp [Lab.evaluates] at hl
    | destroy => simp [Lab.evaluates] at hl
    | suspend => simp [Lab.evaluates] at hl
    | resume => simp [Lab.evaluates] at hl
    | other => simp [Lab.evaluates] at hl

/-- **A derived that nothing reads is never evaluated again** (reactivity.derived.unread-not-evaluated).
  A write never evaluates a derived; and over any sequence of steps of the machine, whatever is written,
  flushed, created and destroyed, a derived that no derived has as a dependency at the start and that
  nothing reads in any step is not evaluated. -/
theorem unread_not_evaluated :
    (∀ (st : St V) i v, (set g st i v).ds.runs = st.ds.runs) ∧
    ∀ {H H' : Hist} {a b : St V} {L : List (Tr V)}, Met g H a → Path g L (H, a) (H', b) → ∀ k, NoReader k a.ds →
      (∀ t ∈ L, Unread g k t) → b.ds.runs k = a.ds.runs k := by
  refine ⟨fun st i v => funext fun x => ((set_ds g st i v).1 x).2.2.2, ?_⟩
  have key : ∀ {L : List (Tr V)} {a b : Hist × St V}, Path g L a b → Good1 g a.1 a.2 → ∀ k, NoReader k a.2.ds →
      (∀ t ∈ L, Unread g k t) → b.2.ds.runs k = a.2.ds.runs k := by
    intro L a b p
    induction p with
    | nil _ => intro _ _ _ _; rfl
    | cons hm _ ih =>
      intro hg k hn hu
      have h1 := hu _ (List.mem_cons_self ..)
      rw [ih (micro_good hgr hrm hm hg) k h1.1 (fun t ht => hu t (List.mem_cons_of_mem _ ht))]
      exact micro_unread hgr hrm hm hg.core k hn h1
  intro H H' a b L hm p
  exact key p (hm.good hgr hrm)

/-! ### reactivity.version.derived-keeps-version, reactivity.inv.equality-cutoff -/

/-- **A derived that is evaluated again to an equal value keeps its version**
  (reactivity.version.derived-keeps-version). `k` has the value `v` and the source it read changed, so
  UpdateDerived evaluates it; the new value is the value of its function for the current sources
  (`trueDer`), and if it is equal to `v` by the equality function of `k`, the version and the value stay. -/
theorem derived_keeps_version {H : Hist} {st : St V} (h : Met g H st) (stk : Stk) {k : Nat} {v : V}
    (hst : SrcStale st.src st.ds k) (hv : st.ds.val k = some v)
    (heq : g.derEquals k (trueDer g st.src k) v = true) :
    (upd g st.src stk k st.ds).runs k = st.ds.runs k + 1 ∧ (upd g st.src stk k st.ds).ver k = st.ds.ver k ∧
    (upd g st.src stk k st.ds).val k = some v := by
  have hc := h.core hgr hrm
  have h1 := (upd_op g st.src hgr hrm stk k st.ds NoP hc.good hc.conn (fun _ h => h.elim)).cut k v hv heq
  have h2 := bring_evaluates g st.src hgr hrm stk NoP k [⟨.der k, 0, v⟩] st.ds (top NoP (fun _ h => h) _)
    hc.good hc.conn hst (by simp [sigs])
  exact ⟨by simpa [bring] using h2, h1.2, h1.1.trans hv⟩

/-- The dependency `d` did not change since it was recorded: its version is the recorded one, and, if it
  is a derived, it is up to date or its value for the current sources is equal to the one it has. -/
def Unchanged (g : Graph V) (st : St V) (d : Dep V) : Prop :=
  curVer st.src st.ds d.sig = d.ver ∧ ∀ j, d.sig = .der j → OK st.src st.ds j ∨
    ∃ v, st.ds.val j = some v ∧ g.derEquals j (trueDer g st.src j) v = true

theorem unchanged_bring {H : Hist} {st : St V} (h : Met g H st) (stk : Stk) (l : List (Dep V)) {d : Dep V}
    (hd : Unchanged g st d) : curVer st.src (bring g st.src stk l st.ds) d.sig = d.ver := by
  have hc := h.core hgr hrm
  obtain ⟨_, _, ⟨_, hf⟩, ho, _⟩ := bring_ok g st.src hgr hrm stk NoP l st.ds (top NoP (fun _ h => h) l) hc.good hc.conn
  obtain ⟨h1, h2⟩ := hd
  cases hs : d.sig with
  | src i => rw [hs] at h1; exact h1
  | der j =>
    rw [hs] at h1
    refine Eq.trans ?_ h1
    rcases h2 j hs with h2 | ⟨v, hv, he⟩
    · exact (hf.ok j h2).2.1
    · exact (ho.cut j v hv he).2

/-- **A reaction whose only changed dependencies are deriveds that keep their version is not run again**
  (reactivity.version.derived-keeps-version, reactivity.inv.equality-cutoff): the visit of a flush does
  not run such an effect, and UpdateDerived does not evaluate such a derived. -/
theorem equality_cutoff {H : Hist} {st : St V} (h : Met g H st) :
    (∀ e, st.effStatus e ≠ .dirty → (∀ d ∈ st.effDeps e, Unchanged g st d) →
      (isDirtyEff g st e).1 = false ∧ (visit g st e).log = st.log) ∧
    ∀ stk k, st.ds.status k = .maybeDirty → (st.ds.val k).isSome → (∀ d ∈ st.ds.deps k, Unchanged g st d) →
      (upd g st.src stk k st.ds).runs k = st.ds.runs k := by
  refine ⟨fun e hs hall => ?_, fun stk k hs hv hall => ?_⟩
  · cases hst : st.effStatus e with
    | dirty => exact absurd hst hs
    | clean =>
      have h1 : isDirtyEff g st e = (false, st) := by unfold isDirtyEff; rw [hst]
      refine ⟨by rw [h1], ?_⟩
      unfold visit; rw [h1]; simp
    | maybeDirty =>
      obtain ⟨h1, h2⟩ := maybe_dirty_check hgr hrm h hst
      refine ⟨?_, h2 (fun d hd => unchanged_bring hgr hrm h [] _ (hall d hd))⟩
      cases hb : (isDirtyEff g st e).1
      · rfl
      · obtain ⟨d, hd, hne⟩ := h1.mp hb
        exact absurd (unchanged_bring hgr hrm h [] _ (hall d hd)) hne
  · have h1 := maybe_dirty_check_derived hgr hrm h stk hs hv
    have hc := h.core hgr hrm
    have h2 := upd_runs g st.src hgr hrm stk k st.ds NoP hc.good hc.conn (fun _ h => h.elim)
    split at h2
    · obtain ⟨d, hd, hne⟩ := h1.mp h2
      exact absurd (unchanged_bring hgr hrm h stk _ (hall d hd)) hne
    · exact h2

/-- **A write that reaches an effect only through deriveds whose value stays equal does not run it**
  (reactivity.inv.equality-cutoff). `e` is a clean effect, a write changes `i`, which `e` did not read,
  and each derived that `e` read has, for the new sources, a value equal to the one it has. When the
  next flush visits `e` it does not run it. -/
theorem write_cutoff {st : St V} (hr : Reachable g st) {e : Nat} (he : e < g.nEff) (hd : st.dead e = false)
    (hcl : st.effStatus e = .clean) (hnf : e ∉ st.failed) (i : Nat) (v : V)
    (hsrc : Sig.src i ∉ sigs (st.effDeps e))
    (hder : ∀ j, Sig.der j ∈ sigs (st.effDeps e) → ∃ w, st.ds.val j = some w ∧
      g.derEquals j (trueDer g (set g st i v).src j) w = true) :
    (isDirtyEff g (set g st i v) e).1 = false ∧ (visit g (set g st i v) e).log = st.log := by
  obtain ⟨H, hm⟩ := Met.of_reachable hrm (Reachable.set i v hr)
  obtain ⟨_, _, _, hef, _⟩ := reachable_inv g hgr hrm hr
  have hcur := (hef.clean e he hd hcl hnf).2
  obtain ⟨k1, _, _, _, _, k6, k7, _⟩ := set_ds g st i v
  have h1 := (equality_cutoff hgr hrm hm).1 e (fun hs => ?_) (fun d hdm => ?_)
  · exact ⟨h1.1, h1.2.trans (set_log g st i v)⟩
  · by_cases hv : g.srcEquals i v (st.src.val i) = true
    · rw [set_eq_self g st i v hv, hcl] at hs; cases hs
    · rw [set_ne g st i v hv] at hs
      have hs : (if e < g.nEff then markStatus (affEff (bump st i v) (.src i) e)
        (directEff (bump st i v) (.src i) e) (st.effStatus e) else st.effStatus e) = .dirty := hs
      rw [ite_eq_left he] at hs
      rcases markStatus_dirty_iff.mp hs with h | ⟨_, h⟩
      · rw [hcl] at h; cases h
      · exact hsrc (directEff_src h)
  · rw [k6] at hdm
    obtain ⟨c1, _⟩ := hcur d hdm
    have hs : d.sig ∈ sigs (st.effDeps e) := List.mem_map.mpr ⟨d, hdm, rfl⟩
    refine ⟨?_, fun j hj => Or.inr ?_⟩
    · cases hj : d.sig with
      | src j =>
        rw [hj] at c1 hs
        refine Eq.trans ?_ c1
        exact k7 j (fun e => hsrc (e ▸ hs))
      | der j => rw [hj] at c1; exact ((k1 j).2.1).trans c1
    · rw [hj] at hs
      obtain ⟨w, h1, h2⟩ := hder j hs
      exact ⟨w, (k1 j).1.trans h1, h2⟩

/-! ### reactivity.inv.no-spurious-reruns -/

/-- **An effect runs again only if a signal that its last run read outside `untrack` changed since that
  run started** (reactivity.inv.no-spurious-reruns). The runs of a reachable state are those of a
  history `H`, in order. A run of an effect that already ran since it was created (`again`) happens only
  because a flush found it dirty, and then a signal that the previous run read outside `untrack` had, at
  that time, a version allocated after that run started (`RunRec.Caused`); or because the derived that
  owns the effect was connected again (`.resumed`, sec-resumeownedeffects), which is required by
  reactivity.derived.disconnect-owned-effects. -/
theorem no_spurious_reruns {st : St V} (hr : Reachable g st) : ∃ H, Met g H st ∧ H.runs.map (·.eff) = st.log ∧
    ∀ r ∈ H.runs, r.again = true → r.why = .resumed ∨
      (r.why = .checked ∧ ∃ s ∈ r.reads, r.start < r.seen s) := by
  obtain ⟨H, hm⟩ := Met.of_reachable hrm hr
  have hg := hm.good hgr hrm
  refine ⟨H, hm, hg.log, fun r hr ha => ?_⟩
  obtain ⟨h1, h2⟩ := hg.runs r hr
  cases hw : r.why with
  | created => rw [h1 hw] at ha; cases ha
  | resumed => exact Or.inl rfl
  | checked =>
    refine Or.inr ⟨rfl, (h2 hw).resolve_left ?_⟩
    rw [ha]; intro h; cases h

/-- **The writes of the teardowns before the run do not run the effect again**
  (reactivity.inv.no-spurious-reruns): the run starts after the teardown of the effect and of its
  children (`beforeFn`), and the next check answers true only for a signal that this run read and that
  got its version after that. -/
theorem teardown_writes {H : Hist} {st : St V} (h : Met g H st) {e : Nat} (hd : st.dead e = false)
    (hb : (isDirtyEff g (runEff g e (beforeFn g e st)) e).1 = true) :
    ∃ s ∈ runReads g e (beforeFn g e st), (beforeFn g e st).ds.wv <
      curVer (isDirtyEff g (runEff g e (beforeFn g e st)) e).2.src
        (isDirtyEff g (runEff g e (beforeFn g e st)) e).2.ds s := by
  obtain ⟨L, H1, p, _⟩ := ((destroyKids_steps g (destroyable g e) e st).then (runTeardown_steps g false e _)) H
  have hg := (h.path p).good hgr hrm
  have hd' : (beforeFn g e st).dead e = false := by
    unfold beforeFn; rw [runTeardown_dead, destroyKids_below g _ e st e (Nat.le_refl e)]; exact hd
  have hg1 : Good1 g { H1 with why := fset H1.why e (some .resumed) } (beforeFn g e st) := by
    refine ⟨hg.core, hg.known, fun x hx => ?_, fun x hx => ?_, hg.deps, hg.runs, hg.log⟩
    · dsimp only at hx ⊢
      by_cases hxe : x = e
      · subst hxe; rw [fset_same] at hx; cases hx
      · rw [fset_ne _ _ hxe] at hx; exact hg.why x hx
    · dsimp only at hx ⊢
      by_cases hxe : x = e
      · subst hxe; rw [fset_same] at hx; cases hx
      · rw [fset_ne _ _ hxe] at hx; exact hg.made x hx
  have hg2 := micro_good hgr hrm (Micro.run (g := g) _ _ e .resumed hd' (fset_same ..)) hg1
  rcases (isDirtyEff_known1 hgr hrm hg2 e).2 hb with h | h
  · simp at h
  · simpa using h

/-! ### reactivity.set.self-invalidation -/

/-- A pair (signal, version) is added unless the signal is there. -/
def addVer (l : List (Sig × Nat)) (p : Sig × Nat) : List (Sig × Nat) := if p.1 ∈ l.map (·.1) then l else l ++ [p]

/-- The reads outside `untrack` that the function of effect `e` makes, with the version that each read
  saw, by the recursion of `execEff`. -/
def readVers (g : Graph V) (e : Nat) : Eff V → List (Dep V) → St V → List (Sig × Nat)
  | .done, _, _ => []
  | .throw, _, _ => []
  | .read s k, acc, st =>
    let r := getEff g st.src [sigs acc ++ [s]] s st.ds
    (s, curVer st.src r.1 s) :: readVers g e (k r.2) (record acc s (curVer st.src r.1 s) r.2) { st with ds := r.1 }
  | .write i v next, acc, st => readVers g e next acc (setBy g e st i v)
  | .readU s k, acc, st =>
    let r := getU g st.src [sigs acc] s st.ds
    readVers g e (k r.2) acc { st with ds := r.1 }

omit hgr hrm in
theorem execEff_vers (e : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    (execEff g e p acc ws st).2.1.map (fun d => (d.sig, d.ver)) =
      (readVers g e p acc st).foldl addVer (acc.map (fun d => (d.sig, d.ver)))
  | .done, _, _, _ => rfl
  | .throw, _, _, _ => rfl
  | .read s k, acc, ws, st => by
    simp only [execEff, readVers]
    rw [execEff_vers e, List.foldl_cons]
    congr 1
    unfold SvelteReactivity.record addVer
    have : (List.map (fun d : Dep V => (d.sig, d.ver)) acc).map (·.1) = sigs acc := by simp [sigs, Function.comp_def]
    rw [this]
    by_cases h : s ∈ sigs acc
    · rw [ite_eq_left h, ite_eq_left (lookup_isSome_iff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (lookup_isSome_iff.mp h'))]
      simp
  | .readU s k, acc, ws, st => by simp only [execEff, readVers]; rw [execEff_vers e]
  | .write i v next, acc, ws, st => by simp only [execEff, readVers]; rw [execEff_vers e]

omit hgr hrm in
theorem addVer_first : ∀ (l : List (Sig × Nat)) (a : List (Sig × Nat)) (p : Sig × Nat), p ∈ l.foldl addVer a →
    p ∈ a ∨ ∃ pre post, l = pre ++ p :: post ∧ ∀ q ∈ pre, q.1 ≠ p.1
  | [], _, _, h => Or.inl h
  | q :: l, a, p, h => by
    rw [List.foldl_cons] at h
    rcases addVer_first l _ p h with h1 | ⟨pre, post, h1, h2⟩
    · unfold addVer at h1; split at h1
      · exact Or.inl h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · exact Or.inl h1
        · rw [List.mem_singleton] at h1; subst h1
          exact Or.inr ⟨[], l, rfl, fun q hq => by simp at hq⟩
    · by_cases hq : q.1 = p.1
      · -- `q` was read first, so `p` is recorded only if it was there before
        have keep : ∀ (l a : List (Sig × Nat)), (∃ x ∈ a, x.1 = p.1 ∧ x ≠ p) → (∀ x ∈ a, x.1 = p.1 → x ≠ p) →
            p ∉ l.foldl addVer a := by
          intro l
          induction l with
          | nil => intro a _ h2 hp; exact h2 p hp rfl rfl
          | cons y l ih =>
            intro a h1 h2
            rw [List.foldl_cons]
            unfold addVer
            split
            · exact ih a h1 h2
            · rename_i hy
              obtain ⟨x, hx, hx1, hx2⟩ := h1
              refine ih _ ⟨x, List.mem_append_left _ hx, hx1, hx2⟩ (fun z hz hz1 => ?_)
              rcases List.mem_append.mp hz with hz | hz
              · exact h2 z hz hz1
              · rw [List.mem_singleton] at hz; subst hz
                exact absurd (List.mem_map.mpr ⟨x, hx, hx1.trans hz1.symm⟩) hy
        by_cases hpa : p ∈ a
        · exact Or.inl hpa
        by_cases hqp : q = p
        · subst hqp; exact Or.inr ⟨[], l, rfl, fun q hq => by simp at hq⟩
        exfalso
        have h3 : ∃ x ∈ addVer a q, x.1 = p.1 ∧ x ≠ p := by
          unfold addVer; split
          · rename_i hm
            obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hm
            exact ⟨x, hx, hx1.trans hq, fun e => hpa (e ▸ hx)⟩
          · exact ⟨q, by simp, hq, hqp⟩
        refine keep l _ h3 (fun x hx _ e => ?_) h
        subst e
        unfold addVer at hx; split at hx
        · exact hpa hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hpa hx
          · rw [List.mem_singleton] at hx; exact hqp hx.symm
      · exact Or.inr ⟨q :: pre, post, by rw [h1]; rfl, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hq) (h2 x)⟩

omit hgr in
/-- **The recorded version of a dependency is the one that the first read of it in the run saw**
  (reactivity.set.self-invalidation), whatever the run wrote and read before and after. -/
theorem first_read_version (e : Nat) (st : St V) {d : Dep V} (hd : d ∈ (runEff g e st).effDeps e) :
    ∃ pre post, readVers g e (g.eff e) [] (runStart e st) = pre ++ (d.sig, d.ver) :: post ∧ ∀ q ∈ pre, q.1 ≠ d.sig := by
  rw [runEff_deps g hrm, fset_same] at hd
  have : (d.sig, d.ver) ∈ (execEff g e (g.eff e) [] [] (runStart e st)).2.1.map (fun d => (d.sig, d.ver)) :=
    List.mem_map.mpr ⟨d, hd, rfl⟩
  rw [execEff_vers] at this
  exact (addVer_first _ _ _ this).resolve_left (by simp)

omit hgr hrm in
/-- Steps 7.c and 7.d of sec-updatereaction leave the effect clean or schedule it. -/
theorem steps7_sched (e : Nat) (acc : List (Dep V)) (ws : List Nat) (st : St V) (hc : st.effStatus e = .clean)
    (h : (recheck e (selfInvalIf e acc ws st)).effStatus e ≠ .clean) :
    e ∈ (recheck e (selfInvalIf e acc ws st)).sched := by
  have h1 : ∀ (l : List Nat) (a : St V), (a.effStatus e ≠ .clean → e ∈ a.sched) →
      ((selfInval e l a).effStatus e ≠ .clean → e ∈ (selfInval e l a).sched) := by
    intro l
    induction l with
    | nil => intro a h; exact h
    | cons i l ih =>
      intro a ha
      refine ih (siStep e a i) ?_
      unfold siStep
      split
      · intro _; simp [scheduleEffect]
      · split
        · intro _; simp [scheduleEffect]
        · exact ha
  have h2 : (selfInvalIf e acc ws st).effStatus e ≠ .clean → e ∈ (selfInvalIf e acc ws st).sched := by
    unfold selfInvalIf
    split
    · exact h1 ws st (fun h => absurd hc h)
    · intro h; exact absurd hc h
  unfold recheck at h ⊢
  split
  · simp [scheduleEffect]
  · rename_i hr; rw [ite_eq_right hr] at h; exact h2 h

/-- **Self-invalidation through deriveds, both ways** (reactivity.set.self-invalidation). `u` is the
  state in which the function of the effect `e` starts, and `b` the state in which the run ends, without
  an exception. The run changed no source on which `e` depends directly at its end. Then IsDirty for `e`
  answers true if and only if one of its dependencies, brought up to date, has a version different from
  the recorded one, which is the version that the first read of it saw (`first_read_version`); and if it
  does, the effect is scheduled. So a write after the first read of a derived runs the effect again if
  it changes the derived, also if the run read the derived again; a write before the first read does
  not. -/
theorem self_invalidation_derived {R : List Nat} {e : Nat} (he : e < g.nEff) {u : St V} (hi : InvR g u (e :: R))
    (hd : u.dead e = false) (hx : (runEff g e u).exc = false)
    (hw : ∀ i, (runEff g e u).src.ver i ≠ u.src.ver i → Sig.src i ∉ sigs ((runEff g e u).effDeps e)) :
    ((isDirtyEff g (runEff g e u) e).1 = true ↔ ∃ d ∈ (runEff g e u).effDeps e,
      curVer (runEff g e u).src (bring g (runEff g e u).src [] ((runEff g e u).effDeps e) (runEff g e u).ds) d.sig ≠ d.ver) ∧
    ((isDirtyEff g (runEff g e u) e).1 = true → e ∈ (runEff g e u).sched) := by
  obtain ⟨hg, hc, _, hef, _, _, _⟩ := runEff_ok g hgr hrm e he R u hd hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1
  have hde : (runEff g e u).dead e = false := by rw [St.life_dead (runEff_life g e u)]; exact hd
  obtain ⟨_, st4, h4, hr4⟩ := runEff_normal g e u hx
  obtain ⟨w1, _, _, w4⟩ := execEff_ws g e (g.eff e) [] [] (runStart e u) (by simp [runStart]) hi.1.srcVer
  generalize hx' : execEff g e (g.eff e) [] [] (runStart e u) = r at h4 w1 w4
  have hcl : (commitEff g e r.2.1 r.1).effStatus e = .clean := w1
  obtain ⟨f1, f2, f3⟩ := steps7_frame e r.2.1 r.2.2 (commitEff g e r.2.1 r.1)
  obtain ⟨_, _, _, s4⟩ := steps7_status hgr hrm e r.2.1 r.2.2 (commitEff g e r.2.1 r.1) hcl
  have s5 := steps7_sched e r.2.1 r.2.2 (commitEff g e r.2.1 r.1) hcl
  rw [← h4] at f1 f2 f3 s4 s5
  have hs4 : (runEff g e u).effStatus = st4.effStatus ∧ (runEff g e u).sched = st4.sched ∧
      (runEff g e u).effDeps = st4.effDeps ∧ (runEff g e u).src = st4.src ∧ (runEff g e u).ds = st4.ds ∧
      e ∉ (runEff g e u).failed := by rw [hr4]; simp
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hs4
  -- a `dirty` effect has a recorded version that is not current
  have hdirty : (runEff g e u).effStatus e = .dirty → ∃ d ∈ (runEff g e u).effDeps e,
      curVer (runEff g e u).src (runEff g e u).ds d.sig ≠ d.ver := by
    intro hs
    rw [q1] at hs
    rcases s4 hs with ⟨i, hiw, hdir⟩ | hst
    · exfalso
      refine hw i ?_ ?_
      · rw [q4, f1]; exact (w4 i hiw).resolve_left (by simp)
      · rw [q3, f3]; exact directEff_src hdir
    · unfold staleDeps at hst
      rw [List.any_eq_true] at hst
      obtain ⟨d, hm, hne⟩ := hst
      exact ⟨d, by rw [q3, f3]; exact hm, by rw [q4, q5, f1, f2]; simpa using hne⟩
  generalize runEff g e u = b at *
  obtain ⟨_, _, ⟨_, hf⟩, ho, _⟩ := bring_ok g b.src hgr hrm [] NoP (b.effDeps e) b.ds (top NoP (fun _ h => h) _) hg hc
  have hsch : (isDirtyEff g b e).1 = true → e ∈ b.sched := by
    intro hb
    rw [q2]; refine s5 ?_
    rw [← q1]; intro hcl'
    unfold isDirtyEff at hb; rw [hcl'] at hb; cases hb
  refine ⟨?_, hsch⟩
  cases hst : b.effStatus e with
  | clean =>
    have h1 : (isDirtyEff g b e).1 = false := by unfold isDirtyEff; rw [hst]
    rw [h1]
    refine ⟨fun h => (by cases h), fun ⟨d, hdm, hne⟩ => ?_⟩
    obtain ⟨_, hcur⟩ := hef.clean e he hde hst q6
    obtain ⟨c1, c2⟩ := hcur d hdm
    exfalso; apply hne
    cases hs : d.sig with
    | src i => rw [hs] at c1; exact c1
    | der j => rw [hs] at c1; exact (hf.ok j (c2 j hs)).2.1.trans c1
  | dirty =>
    have h1 : (isDirtyEff g b e).1 = true := by unfold isDirtyEff; rw [hst]
    rw [h1]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    obtain ⟨d, hdm, hne⟩ := hdirty hst
    exact ⟨d, hdm, ho.differs g b.src hgr hrm (hef.ver e d hdm) hne⟩
  | maybeDirty =>
    have h1 : (isDirtyEff g b e).1 = (checkAt g b.src [] (b.effDeps e) b.ds).1 := by
      unfold isDirtyEff; rw [hst]; dsimp only; rw [checkDepsTop_eq]
      split
      · rename_i hb; exact hb.symm
      · rename_i hb; exact (by simpa using hb : _ = false).symm
    rw [h1]
    exact checkAt_iff g b.src hgr hrm [] NoP _ _ (top NoP (fun _ h => h) _) (hef.ver e) hg hc

omit hgr hrm in
/-- **A write to a source that the effect does not depend on after the run does not schedule it**
  (reactivity.set.self-invalidation): ScheduleSelfInvalidation passes over such a write. -/
theorem self_write_ignored {st : St V} {e i : Nat} (h : ¬ EffDependsOn st (.src i) e) : siStep e st i = st := by
  have h1 : affEff st (.src i) e = false := by
    cases ha : affEff st (.src i) e
    · rfl
    · exact absurd (affEff_dependsOn ha) h
  have h2 : directEff st (.src i) e = false := by
    cases ha : directEff st (.src i) e
    · rfl
    · obtain ⟨d, hm, hs⟩ := List.mem_map.mp (directEff_src ha)
      exact absurd ⟨d, hm, Or.inl hs⟩ h
  unfold siStep; simp [h1, h2]

end

end

end SvelteReactivity.Pkg07Reactivity06
