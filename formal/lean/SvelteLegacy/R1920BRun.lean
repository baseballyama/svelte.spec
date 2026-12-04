/-
  Annex D (SvelteLegacy, area "r1920b"): `run` of `svelte/legacy` on the client (legacy.api.run,
  legacy.api.run-recursive, sec-legacy-run), on the effect machine of
  SvelteLegacy/LegacyFullLifecycle.lean. See spec/93-annex-d-formal/11-legacy.md
  (sec-annex-d-legacy-r1920b).

  `run(fn)` creates an effect of kind `pre` that calls `fn` (legacy.api.run), in a component of
  either mode; migrated components are in runes mode, where MarkReactions step 1.a does not apply
  (sec-markreactions) and an effect that changes a source it depends on is scheduled again
  (ScheduleSelfInvalidation, sec-reactivity-self-invalidation, reactivity.set.self-invalidation).
  legacy.api.run-recursive adds: when a run writes a signal that marks the effect itself dirty
  again, the runtime emits `legacy_recursive_reactive_block` and does not run the effect again
  because of that write.

  The model: a run of a `run` entry records its new dependencies (CommitDependencies,
  sec-commitdependencies), and its writes mark the other entries through their recorded edges
  and the entry itself through the edges of its previous run (`old`), which are the edges that
  exist while it runs (sec-reactivity-self-invalidation: "while the effect runs, the edge from the
  source to the effect may not exist yet"). When a write marked the entry, the warning is emitted
  and the mark is dropped (legacy.api.run-recursive); otherwise, if the run changed a source it now
  depends on, ScheduleSelfInvalidation schedules it again. Other entries run in runes mode too
  (`runRunes`: ScheduleSelfInvalidation when a run changes a source it reads); the theorems about
  whole batches assume that they write no source they read (`NoSelf`), and then they are the
  entries of the legacy machine (`runRunes_eq`, `runEff`).
-/
import SvelteLegacy.LegacyFullLifecycle

set_option linter.unusedSimpArgs false

namespace SvelteLegacy.LegacyFull
namespace R1920B

variable {S V : Type} [DecidableEq S] [DecidableEq V]

/-- A write `s = v` made by the `run` entry `i` (InternalSet, sec-internalset; MarkReactions in runes
    mode, sec-markreactions, without step 1.a): the other entries are marked through their recorded
    edges, the entry itself through `old`, the edges of its previous run, which are the edges that
    exist while it runs. -/
def write1Run (effs : List (Eff S)) (ph : Phase) (i : Nat) (old : List S) (st : LState S V)
    (w : S × V) : LState S V :=
  if st.env w.1 = some w.2 then st
  else { st with
    env := fun s => if s = w.1 then some w.2 else st.env s
    stale := fun j => st.stale j ||
      (decide (w.1 ∈ (if j = i then old else st.deps j)) && markNow effs ph i j)
    next := fun j => st.next j ||
      (decide (w.1 ∈ (if j = i then old else st.deps j)) && markNext ph) }

/-- The state in which a run of entry `i` makes its writes (RunEffect, sec-runeffect; the same as in
    `runEff`): the entry is clean, its dependencies are recorded (sec-commitdependencies), and the
    run and the values it reads are logged. -/
def pre1 (effs : List (Eff S)) (i : Nat) (st : LState S V) : LState S V :=
  { st with
    stale := setAt st.stale i false
    next := setAt st.next i false
    deps := setAt st.deps i ((readsAt effs i).filter fun s => (st.env s).isSome)
    trace := st.trace ++ [i]
    seen := st.seen ++ [(readsAt effs i).map st.env] }

/-- The run of the `run` entry `i` before the wrapper's check: the writes of `body` from `pre1`. -/
def runBody (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V)) (ph : Phase) (i : Nat)
    (st : LState S V) : LState S V :=
  (body i st.env).foldl (write1Run effs ph i (st.deps i)) (pre1 effs i st)

theorem runEff_pre1 (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V)) (ph : Phase)
    (i : Nat) (st : LState S V) :
    runEff effs body ph i st = (body i st.env).foldl (write1 effs ph i) (pre1 effs i st) := rfl

/-- A run of the `run` entry `i` (legacy.api.run, legacy.api.run-recursive): the run of `runBody`;
    then, if a write marked the entry itself, the warning `legacy_recursive_reactive_block` (the
    Boolean) and the mark is dropped, so that the write does not run it again; otherwise, if the
    run changed a source it now depends on, ScheduleSelfInvalidation (sec-scheduleselfinvalidation)
    schedules it again in the same flush (`markNow` in the current batch, `markNext` in the next
    one, as for the writes of the phase). -/
def runRun (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V)) (ph : Phase) (i : Nat)
    (st : LState S V) : LState S V × Bool :=
  let st2 := runBody effs body ph i st
  if st2.stale i || st2.next i then
    ({ st2 with stale := setAt st2.stale i false, next := setAt st2.next i false }, true)
  else if (effSigs st.env (body i st.env)).any
      (fun s => decide (s ∈ (readsAt effs i).filter fun t => (st.env t).isSome)) then
    ({ st2 with stale := setAt st2.stale i (markNow effs ph i i),
                next := setAt st2.next i (markNext ph) }, false)
  else (st2, false)

/-! ## A run compared with the legacy run -/

/-- Two states that agree except on whether entry `i` is dirty or marked. -/
def AgreeX (i : Nat) (a b : LState S V) : Prop :=
  a.env = b.env ∧ a.deps = b.deps ∧ a.trace = b.trace ∧ a.seen = b.seen ∧
    ∀ j, j ≠ i → a.stale j = b.stale j ∧ a.next j = b.next j

section
variable (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V))

/-- The writes of a `run` entry and of the legacy machine agree except on the entry itself, which
    is marked exactly when a write changed a source of `old`. -/
theorem writesRun_agree (ph : Phase) (i : Nat) (old : List S) :
    ∀ (ws : List (S × V)) (a b : LState S V), AgreeX i a b →
      AgreeX i (ws.foldl (write1Run effs ph i old) a) (ws.foldl (write1 effs ph i) b) ∧
      (ws.foldl (write1Run effs ph i old) a).stale i =
        (a.stale i || (decide (∃ s ∈ effSigs a.env ws, s ∈ old) && markNow effs ph i i)) ∧
      (ws.foldl (write1Run effs ph i old) a).next i =
        (a.next i || (decide (∃ s ∈ effSigs a.env ws, s ∈ old) && markNext ph))
  | [], a, b, h => by simp [h, effSigs]
  | w :: ws, a, b, h => by
    obtain ⟨he, hd, ht, hs, hj⟩ := h
    simp only [List.foldl_cons]
    by_cases hw : a.env w.1 = some w.2
    · have hw' : b.env w.1 = some w.2 := by rw [← he]; exact hw
      have ea : write1Run effs ph i old a w = a := by simp [write1Run, hw]
      have eb : write1 effs ph i b w = b := by simp [write1, hw']
      rw [ea, eb]
      obtain ⟨h1, h2, h3⟩ := writesRun_agree ph i old ws a b ⟨he, hd, ht, hs, hj⟩
      refine ⟨h1, ?_, ?_⟩
      · rw [h2, effSigs_cons]; simp [hw]
      · rw [h3, effSigs_cons]; simp [hw]
    · have hw' : ¬ b.env w.1 = some w.2 := by rw [← he]; exact hw
      have hag : AgreeX i (write1Run effs ph i old a w) (write1 effs ph i b w) := by
        simp only [write1Run, write1, hw, hw', ite_false]
        refine ⟨by rw [he], hd, ht, hs, ?_⟩
        intro j hji
        obtain ⟨hs1, hn1⟩ := hj j hji
        simp [hji, hs1, hn1, hd]
      obtain ⟨h1, h2, h3⟩ := writesRun_agree ph i old ws _ _ hag
      refine ⟨h1, ?_, ?_⟩
      · rw [h2, effSigs_cons]
        simp only [write1Run, hw, ite_false, ite_true]
        cases hm : markNow effs ph i i <;> cases ha : a.stale i <;>
          by_cases hw1 : w.1 ∈ old <;> simp [hm, ha, hw1]
      · rw [h3, effSigs_cons]
        simp only [write1Run, hw, ite_false, ite_true]
        cases hm : markNext ph <;> cases ha : a.next i <;>
          by_cases hw1 : w.1 ∈ old <;> simp [hm, ha, hw1]

omit [DecidableEq S] [DecidableEq V] in
/-- In every phase a write that reaches an entry marks it, in the current batch or the next
    (sec-markreactions, sec-processbatch, sec-scheduleeffect). -/
theorem marks_self (ph : Phase) (i : Nat) : (markNow effs ph i i || markNext ph) = true := by
  cases ph <;> simp [markNow, markNext]

/-- **The warning** (legacy.api.run-recursive): a run of a `run` entry emits
    `legacy_recursive_reactive_block` exactly when it changed a source that its previous run
    recorded (an edge that exists while it runs). -/
theorem runRun_warns_iff (ph : Phase) (i : Nat) (st : LState S V) :
    (runRun effs body ph i st).2 = true ↔ ∃ s ∈ effSigs st.env (body i st.env), s ∈ st.deps i := by
  obtain ⟨_, h2, h3⟩ := writesRun_agree effs ph i (st.deps i) (body i st.env) (pre1 effs i st)
    (pre1 effs i st) ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  have hm := marks_self effs ph i
  have e1 : (pre1 effs i st).stale i = false := by simp [pre1, setAt]
  have e2 : (pre1 effs i st).next i = false := by simp [pre1, setAt]
  have e3 : (pre1 effs i st).env = st.env := rfl
  rw [e1, e3] at h2; rw [e2, e3] at h3
  have hb : ((runBody effs body ph i st).stale i || (runBody effs body ph i st).next i) =
      decide (∃ s ∈ effSigs st.env (body i st.env), s ∈ st.deps i) := by
    unfold runBody; rw [h2, h3]
    by_cases hx : ∃ s ∈ effSigs st.env (body i st.env), s ∈ st.deps i
    · simp only [decide_eq_true hx, Bool.false_or, Bool.true_and]; simpa using hm
    · simp [decide_eq_false hx]
  unfold runRun
  simp only []
  rw [hb]
  by_cases hx : ∃ s ∈ effSigs st.env (body i st.env), s ∈ st.deps i
  · simp [decide_eq_true hx, hx]
  · simp only [decide_eq_false hx, Bool.false_eq_true, ite_false]
    constructor
    · intro h; split at h <;> simp at h
    · intro h; exact absurd h hx

/-- **No re-run because of the write** (legacy.api.run-recursive): after a run of a `run` entry that
    emitted the warning, the entry is neither dirty nor marked for the next batch, whatever it
    wrote. -/
theorem run_recursive_clean (ph : Phase) (i : Nat) (st : LState S V)
    (hw : (runRun effs body ph i st).2 = true) :
    (runRun effs body ph i st).1.stale i = false ∧ (runRun effs body ph i st).1.next i = false := by
  unfold runRun at hw ⊢
  simp only [] at hw ⊢
  by_cases hc : ((runBody effs body ph i st).stale i || (runBody effs body ph i st).next i) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; simp [setAt]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hw
    split at hw <;> simp at hw

/-- **The legacy reactive statement it replaces** (legacy.api.run, legacy.api.run-recursive,
    legacy.lifecycle.self-write): a run of a `run` entry whose dependencies are those its previous
    run recorded (every run after the first when its reads exist) is exactly the run of the legacy
    machine (`runEff`, where MarkReactions step 1.a keeps an effect from marking itself), whether it
    emits the warning or not. -/
theorem runRun_eq_legacy (ph : Phase) (i : Nat) (st : LState S V)
    (hd : st.deps i = (readsAt effs i).filter fun s => (st.env s).isSome) :
    (runRun effs body ph i st).1 = runEff effs body ph i st := by
  obtain ⟨⟨e1, e2, e3, e4, e5⟩, _, _⟩ :=
    writesRun_agree effs ph i (st.deps i) (body i st.env) (pre1 effs i st)
      (pre1 effs i st) ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  have cl := runEff_self_clean effs body ph i st
  rw [runEff_pre1] at cl ⊢
  have hw := runRun_warns_iff effs body ph i st
  -- equality of states from equality of fields
  have key : ∀ (x y : LState S V), x.env = y.env → x.deps = y.deps → x.trace = y.trace →
      x.seen = y.seen → x.stale = y.stale → x.next = y.next → x = y := by
    intro x y a b c d e f
    cases x; cases y; simp_all
  have hiff : (effSigs st.env (body i st.env)).any
      (fun s => decide (s ∈ (readsAt effs i).filter fun t => (st.env t).isSome)) =
      decide (∃ s ∈ effSigs st.env (body i st.env), s ∈ st.deps i) := by
    rw [hd]; apply Bool.eq_iff_iff.mpr; simp [List.any_eq_true]
  have hb : ((runBody effs body ph i st).stale i || (runBody effs body ph i st).next i) =
      decide (∃ s ∈ effSigs st.env (body i st.env), s ∈ st.deps i) := by
    by_cases hx : ∃ s ∈ effSigs st.env (body i st.env), s ∈ st.deps i
    · have : (runRun effs body ph i st).2 = true := hw.mpr hx
      unfold runRun at this; simp only [] at this
      split at this
      · rename_i hc; rw [decide_eq_true hx]; exact hc
      · split at this <;> simp at this
    · have : (runRun effs body ph i st).2 = false := by
        cases h : (runRun effs body ph i st).2
        · rfl
        · exact absurd (hw.mp h) hx
      unfold runRun at this; simp only [] at this
      rw [decide_eq_false hx]
      split at this
      · simp at this
      · rename_i hc; simpa using hc
  unfold runRun
  simp only []
  unfold runBody at hb ⊢
  split
  · apply key <;> try assumption
    · funext j; by_cases hj : j = i
      · subst hj; simp [setAt, cl.1]
      · simp [setAt, hj, (e5 j hj).1]
    · funext j; by_cases hj : j = i
      · subst hj; simp [setAt, cl.2]
      · simp [setAt, hj, (e5 j hj).2]
  · rename_i hn
    rw [hiff]
    have hx : ¬ ∃ s ∈ effSigs st.env (body i st.env), s ∈ st.deps i := by
      intro hx; apply hn; rw [hb]; simp [hx]
    simp only [decide_eq_false hx, Bool.false_eq_true, ite_false]
    apply key <;> try assumption
    · funext j; by_cases hj : j = i
      · subst hj
        have h' : ¬ ((List.foldl (write1Run effs ph j (st.deps j)) (pre1 effs j st) (body j st.env)).stale j = true) := by
          intro h''; apply hn; simp [h'']
        simp at h'; rw [h', cl.1]
      · exact (e5 j hj).1
    · funext j; by_cases hj : j = i
      · subst hj
        have h' : ¬ ((List.foldl (write1Run effs ph j (st.deps j)) (pre1 effs j st) (body j st.env)).next j = true) := by
          intro h''; apply hn; simp [h'']
        simp at h'; rw [h', cl.2]
      · exact (e5 j hj).2

/-- A run that changes no source of its previous edges is the legacy run up to the
    self-invalidation of the runes mode. -/
theorem runBody_eq_of_nohit (ph : Phase) (i : Nat) (st : LState S V)
    (hx : ¬ ∃ s ∈ effSigs st.env (body i st.env), s ∈ st.deps i) :
    runBody effs body ph i st = runEff effs body ph i st := by
  obtain ⟨⟨e1, e2, e3, e4, e5⟩, h2, h3⟩ :=
    writesRun_agree effs ph i (st.deps i) (body i st.env) (pre1 effs i st)
      (pre1 effs i st) ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  have cl := runEff_self_clean effs body ph i st
  rw [runEff_pre1] at cl ⊢
  unfold runBody
  have hp1 : (pre1 effs i st).stale i = false := by simp [pre1, setAt]
  have hp2 : (pre1 effs i st).next i = false := by simp [pre1, setAt]
  have hpe : (pre1 effs i st).env = st.env := rfl
  rw [hp1, hpe, decide_eq_false hx] at h2
  rw [hp2, hpe, decide_eq_false hx] at h3
  simp only [Bool.false_and, Bool.or_false] at h2 h3
  have key : ∀ (x y : LState S V), x.env = y.env → x.deps = y.deps → x.trace = y.trace →
      x.seen = y.seen → x.stale = y.stale → x.next = y.next → x = y := by
    intro x y a b c d e f
    cases x; cases y; simp_all
  apply key <;> try assumption
  · funext j; by_cases hj : j = i
    · subst hj; rw [h2, cl.1]
    · exact (e5 j hj).1
  · funext j; by_cases hj : j = i
    · subst hj; rw [h3, cl.2]
    · exact (e5 j hj).2

/-- A changed source is the target of one of the writes. -/
theorem effSigs_sub : ∀ (env : S → Option V) (ws : List (S × V)) (s : S),
    s ∈ effSigs env ws → ∃ w ∈ ws, w.1 = s
  | _, [], _, h => by simp [effSigs] at h
  | env, w :: ws, s, h => by
    rw [effSigs_cons] at h
    split at h
    · obtain ⟨w', hw', he⟩ := effSigs_sub env ws s h
      exact ⟨w', List.mem_cons_of_mem _ hw', he⟩
    · rcases List.mem_cons.mp h with h | h
      · exact ⟨w, List.mem_cons_self .., h.symm⟩
      · obtain ⟨w', hw', he⟩ := effSigs_sub _ ws s h
        exact ⟨w', List.mem_cons_of_mem _ hw', he⟩

/-- A run of an entry that is not a `run` effect, in a runes-mode component (RunEffect,
    sec-runeffect; MarkReactions without step 1.a, sec-markreactions; ScheduleSelfInvalidation,
    sec-scheduleselfinvalidation): a write that reaches the entry through an edge of its previous
    run leaves it dirty; otherwise, a change of a source it now depends on schedules it again. -/
def runRunes (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V)) (ph : Phase) (i : Nat)
    (st : LState S V) : LState S V :=
  let st2 := runBody effs body ph i st
  if st2.stale i || st2.next i then st2
  else if (effSigs st.env (body i st.env)).any
      (fun s => decide (s ∈ (readsAt effs i).filter fun t => (st.env t).isSome)) then
    { st2 with stale := setAt st2.stale i (markNow effs ph i i), next := setAt st2.next i (markNext ph) }
  else st2

/-- An entry that writes no source it reads (`hw`) and whose previous edges are among its reads
    (`hd`) is run in runes mode exactly as by the legacy machine. -/
theorem runRunes_eq (ph : Phase) (i : Nat) (st : LState S V)
    (hw : ∀ w ∈ body i st.env, w.1 ∉ readsAt effs i) (hd : ∀ s ∈ st.deps i, s ∈ readsAt effs i) :
    runRunes effs body ph i st = runEff effs body ph i st := by
  have hx : ¬ ∃ s ∈ effSigs st.env (body i st.env), s ∈ st.deps i := by
    rintro ⟨s, hs, hsd⟩
    obtain ⟨w, hw', rfl⟩ := effSigs_sub _ _ s hs
    exact hw w hw' (hd _ hsd)
  have hany : (effSigs st.env (body i st.env)).any
      (fun s => decide (s ∈ (readsAt effs i).filter fun t => (st.env t).isSome)) = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨s, hs, hm⟩ := List.any_eq_true.mp h
    obtain ⟨w, hw', rfl⟩ := effSigs_sub _ _ s hs
    exact hw w hw' (List.mem_filter.mp (of_decide_eq_true hm)).1
  have hb := (runRun_warns_iff effs body ph i st)
  have hc : ((runBody effs body ph i st).stale i || (runBody effs body ph i st).next i) = false := by
    rw [runBody_eq_of_nohit effs body ph i st hx]
    have := runEff_self_clean effs body ph i st
    simp [this.1, this.2]
  unfold runRunes
  simp only []
  rw [hc, hany]
  simp only [Bool.false_eq_true, ite_false]
  exact runBody_eq_of_nohit effs body ph i st hx

/-- **The first run** (legacy.api.run with reactivity.set.self-invalidation): a `run` entry that has
    not run yet has no edge while it runs, so its writes cannot mark it and it emits no warning;
    when it changes a source that it reads (and that exists), ScheduleSelfInvalidation schedules
    it again: in the batch that the next flush processes during `mount`, in the next batch of the
    flush otherwise. -/
theorem run_first_self (ph : Phase) (i : Nat) (st : LState S V) (hd : st.deps i = [])
    (hx : ∃ s ∈ effSigs st.env (body i st.env), s ∈ readsAt effs i ∧ (st.env s).isSome) :
    (runRun effs body ph i st).2 = false ∧
      (runRun effs body ph i st).1.stale i = markNow effs ph i i ∧
      (runRun effs body ph i st).1.next i = markNext ph := by
  have hw : (runRun effs body ph i st).2 = false := by
    cases h : (runRun effs body ph i st).2
    · rfl
    · obtain ⟨s, _, hs⟩ := (runRun_warns_iff effs body ph i st).mp h
      rw [hd] at hs; exact absurd hs (List.not_mem_nil)
  refine ⟨hw, ?_⟩
  have hnot : ¬ ((runBody effs body ph i st).stale i || (runBody effs body ph i st).next i) = true := by
    intro hc
    have : (runRun effs body ph i st).2 = true := by
      unfold runRun; simp only []; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    rw [hw] at this; exact absurd this (by decide)
  have hany : (effSigs st.env (body i st.env)).any
      (fun s => decide (s ∈ (readsAt effs i).filter fun t => (st.env t).isSome)) = true := by
    obtain ⟨s, hs, hr, he⟩ := hx
    exact List.any_eq_true.mpr ⟨s, hs, by simp [hr, he]⟩
  unfold runRun
  simp only []
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), ite_eq_left_of_eq_true _ _ (eq_true hany)]
  simp [setAt]

end

/-! ## The machine with `run` entries -/

/-- The entries that are `run` effects (`isRun i`) are run by `runRun`; the others by the legacy
    machine. The second component collects the entries whose run emitted the warning, in order. -/
def runX (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V)) (isRun : Nat → Bool)
    (ph : Phase) (i : Nat) (p : LState S V × List Nat) : LState S V × List Nat :=
  if isRun i then
    let r := runRun effs body ph i p.1
    (r.1, if r.2 then p.2 ++ [i] else p.2)
  else (runRunes effs body ph i p.1, p.2)

section
variable (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V)) (isRun : Nat → Bool)

/-- TraverseEffectTree step 2.e (sec-traverseeffecttree) with `runX`. -/
def travStepX (p : LState S V × List Nat) (i : Nat) : LState S V × List Nat :=
  if !userAt effs i && p.1.stale i then runX effs body isRun .traverse i p else p

/-- RunUserEffects step 1.d (sec-runusereffects) with `runX`. -/
def userStepX (p : LState S V × List Nat) (i : Nat) : LState S V × List Nat :=
  if userAt effs i && p.1.stale i then runX effs body isRun .user i p else p

/-- The creation of an entry (sec-createeffect step 5) with `runX`. -/
def createStepX (p : LState S V × List Nat) (i : Nat) : LState S V × List Nat :=
  if !userAt effs i then runX effs body isRun .create i p else p

/-- ProcessBatch (sec-processbatch) with `runX`. -/
def batchX (p : LState S V × List Nat) : LState S V × List Nat :=
  let q := (List.range effs.length).foldl (userStepX effs body isRun)
    ((List.range effs.length).foldl (travStepX effs body isRun) p)
  (endBatch q.1, q.2)

/-- The synchronous part of `mount` (sec-mount) with `runX`. -/
def creationX (p : LState S V × List Nat) : LState S V × List Nat :=
  (List.range effs.length).foldl (createStepX effs body isRun) p

/-- FlushBatch (sec-flushbatch) with `runX`, at most `fuel` batches. -/
def flushX : Nat → LState S V × List Nat → LState S V × List Nat
  | 0, p => p
  | f + 1, p => if pending effs p.1 then flushX f (batchX effs body isRun p) else p

/-- The entries other than `run` entries never write a source they read (the template, the
    instance script): their self-invalidation (runes mode) cannot happen, so the legacy run is
    theirs too. -/
def NoSelf : Prop :=
  ∀ i, isRun i = false → ∀ env, ∀ w ∈ body i env, w.1 ∉ readsAt effs i

/-- The state of the machine after `mount` when every source exists: every source exists, every
    `run` entry has run and recorded its reads, and every entry recorded only sources it reads. -/
def RanInv (st : LState S V) : Prop :=
  (∀ s, (st.env s).isSome = true) ∧ (∀ i, isRun i = true → st.deps i = readsAt effs i) ∧
    ∀ i, ∀ s ∈ st.deps i, s ∈ readsAt effs i

omit [DecidableEq S] [DecidableEq V] in
theorem filter_all (st : LState S V) (h : ∀ s, (st.env s).isSome = true) (l : List S) :
    l.filter (fun s => (st.env s).isSome) = l := by
  rw [List.filter_eq_self]; intro a _; exact h a

theorem write1_isSome (ph : Phase) (i : Nat) (st : LState S V) (w : S × V)
    (h : ∀ s, (st.env s).isSome = true) : ∀ s, ((write1 effs ph i st w).env s).isSome = true := by
  intro s; unfold write1; split
  · exact h s
  · simp only []; split <;> simp_all

theorem writes_isSome (ph : Phase) (i : Nat) :
    ∀ (ws : List (S × V)) (st : LState S V), (∀ s, (st.env s).isSome = true) →
      ∀ s, ((ws.foldl (write1 effs ph i) st).env s).isSome = true
  | [], _, h => h
  | w :: ws, st, h => writes_isSome ph i ws _ (write1_isSome effs ph i st w h)

theorem runEff_ranInv (ph : Phase) (i : Nat) (st : LState S V) (h : RanInv effs isRun st) :
    RanInv effs isRun (runEff effs body ph i st) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold runEff; apply writes_isSome; exact h.1
  · intro j hj
    by_cases hji : j = i
    · subst hji; rw [runEff_deps_self, filter_all st h.1]
    · rw [runEff_deps_other effs body ph i j st hji]; exact h.2.1 j hj
  · intro j s hs
    by_cases hji : j = i
    · subst hji; rw [runEff_deps_self, filter_all st h.1] at hs; exact hs
    · rw [runEff_deps_other effs body ph i j st hji] at hs; exact h.2.2 j s hs

/-- A non-`run` entry that writes no source it reads: the runes run is the legacy run. -/
theorem runX_eq (hns : NoSelf effs body isRun) (ph : Phase) (i : Nat) (p : LState S V × List Nat)
    (h : RanInv effs isRun p.1) : (runX effs body isRun ph i p).1 = runEff effs body ph i p.1 := by
  unfold runX
  cases hr : isRun i
  · simp only [Bool.false_eq_true, ite_false]
    exact runRunes_eq effs body ph i p.1 (hns i hr p.1.env) (h.2.2 i)
  · simp only [ite_true]
    apply runRun_eq_legacy
    rw [filter_all p.1 h.1]; exact h.2.1 i hr

theorem runX_ranInv (hns : NoSelf effs body isRun) (ph : Phase) (i : Nat) (p : LState S V × List Nat)
    (h : RanInv effs isRun p.1) : RanInv effs isRun (runX effs body isRun ph i p).1 := by
  rw [runX_eq effs body isRun hns ph i p h]; exact runEff_ranInv effs body isRun ph i p.1 h

theorem travX_fold (hns : NoSelf effs body isRun) :
    ∀ (L : List Nat) (p : LState S V × List Nat), RanInv effs isRun p.1 →
      (L.foldl (travStepX effs body isRun) p).1 = L.foldl (travStep effs body) p.1 ∧
      RanInv effs isRun (L.foldl (travStepX effs body isRun) p).1
  | [], p, h => ⟨rfl, h⟩
  | j :: L, p, h => by
    simp only [List.foldl_cons]
    have e : (travStepX effs body isRun p j).1 = travStep effs body p.1 j := by
      unfold travStepX travStep; split
      · exact runX_eq effs body isRun hns .traverse j p h
      · rfl
    have hi : RanInv effs isRun (travStepX effs body isRun p j).1 := by
      unfold travStepX; split
      · exact runX_ranInv effs body isRun hns .traverse j p h
      · exact h
    obtain ⟨h1, h2⟩ := travX_fold hns L _ hi
    exact ⟨by rw [h1, e], h2⟩

theorem userX_fold (hns : NoSelf effs body isRun) :
    ∀ (L : List Nat) (p : LState S V × List Nat), RanInv effs isRun p.1 →
      (L.foldl (userStepX effs body isRun) p).1 = L.foldl (userStep effs body) p.1 ∧
      RanInv effs isRun (L.foldl (userStepX effs body isRun) p).1
  | [], p, h => ⟨rfl, h⟩
  | j :: L, p, h => by
    simp only [List.foldl_cons]
    have e : (userStepX effs body isRun p j).1 = userStep effs body p.1 j := by
      unfold userStepX userStep; split
      · exact runX_eq effs body isRun hns .user j p h
      · rfl
    have hi : RanInv effs isRun (userStepX effs body isRun p j).1 := by
      unfold userStepX; split
      · exact runX_ranInv effs body isRun hns .user j p h
      · exact h
    obtain ⟨h1, h2⟩ := userX_fold hns L _ hi
    exact ⟨by rw [h1, e], h2⟩

/-- **After `mount`, `run` is a legacy reactive statement** (legacy.api.run,
    legacy.api.run-recursive): once every `run` entry has run and every source exists, a batch of
    the machine with `run` entries in a runes-mode component is the batch of the legacy machine of
    sec-annex-d-legacy-full, so `batch_trace`, `batch_once`, `batch_runs_stale` and every other
    theorem about `batch` hold for it, and the invariant is kept. -/
theorem batchX_eq (hns : NoSelf effs body isRun) (p : LState S V × List Nat)
    (h : RanInv effs isRun p.1) :
    (batchX effs body isRun p).1 = batch effs body p.1 ∧ RanInv effs isRun (batchX effs body isRun p).1 := by
  obtain ⟨t1, t2⟩ := travX_fold effs body isRun hns (List.range effs.length) p h
  obtain ⟨u1, u2⟩ := userX_fold effs body isRun hns (List.range effs.length) _ t2
  refine ⟨?_, ?_⟩
  · unfold batchX batch userPhase traverse
    simp only []
    rw [u1, t1]
  · unfold batchX; simp only []
    exact ⟨u2.1, u2.2⟩

/-- **Flushes after `mount`** (legacy.api.run): the flush of the machine with `run` entries is the
    flush of the legacy machine (`flushL`), batch for batch. -/
theorem flushX_eq (hns : NoSelf effs body isRun) :
    ∀ (f : Nat) (p : LState S V × List Nat), RanInv effs isRun p.1 →
      (flushX effs body isRun f p).1 = flushL effs body f p.1
  | 0, _, _ => rfl
  | f + 1, p, h => by
    simp only [flushX, flushL]
    split
    · obtain ⟨e, hi⟩ := batchX_eq effs body isRun hns p h
      rw [flushX_eq hns f _ hi, e]
    · rfl

/-- **`run` runs before the DOM is updated** (legacy.api.run: `fn` runs before the DOM of the
    component is created or updated): after `mount`, in every batch, the entries that run outside
    the user effects run in tree order, so a `run` entry placed before the template entry runs
    before it in every batch in which both run. -/
theorem run_before_template (hns : NoSelf effs body isRun) (p : LState S V × List Nat)
    (h : RanInv effs isRun p.1) (r t : Nat) (_hr : userAt effs r = false) (_ht : userAt effs t = false)
    (hrt : r < t) :
    ∃ T1 T2, (batchX effs body isRun p).1.trace = p.1.trace ++ T1 ++ T2 ∧
      T1.Pairwise (· < ·) ∧ (∀ x ∈ T2, userAt effs x = true) ∧
      (r ∈ T1 → t ∈ T1 → ∃ A B C, T1 = A ++ r :: B ++ t :: C) := by
  rw [(batchX_eq effs body isRun hns p h).1]
  obtain ⟨T1, T2, he, _, p1, _, _, u2⟩ := batch_once effs body p.1
  refine ⟨T1, T2, he, p1, u2, ?_⟩
  intro hr1 ht1
  obtain ⟨A, C', rfl⟩ := List.append_of_mem ht1
  have hrA : r ∈ A := by
    rcases List.mem_append.mp hr1 with h | h
    · exact h
    · rcases List.mem_cons.mp h with h | h
      · omega
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp p1).2.1).1 r h
        omega
  obtain ⟨A1, B1, rfl⟩ := List.append_of_mem hrA
  exact ⟨A1, B1, C', by simp⟩

end

end R1920B
end SvelteLegacy.LegacyFull
