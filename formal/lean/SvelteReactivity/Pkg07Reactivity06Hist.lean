/-
  Annex D.1, package 07-reactivity-06: the history of the runs, and why each run happened.

  `Micro` are the steps that a machine operation is made of, and `Hist` is what an observer of the steps
  writes down: for each effect, WriteVersion when its last run started, the signals that this run read
  outside `untrack`, and whether the effect was created since; and one record for each run (`RunRec`).
  `Just`, an invariant of the steps, says of every run of an effect that ran before since it was
  created, that a signal read by the previous run had got a new version after that run started when the
  flush decided to run the effect again (reactivity.inv.no-spurious-reruns). `execTrail` lists the reads
  of a run, and the dependencies that the run records are their first occurrences
  (reactivity.get.dynamic, reactivity.get.dedupe).

  Clause references: sec-runeffect, sec-updatereaction, sec-commitdependencies, sec-adddependency,
  sec-isdirty, sec-createeffect, sec-destroyeffect, sec-suspendownedeffects, sec-internalset,
  sec-newversion.
-/
import SvelteReactivity.Pkg07Reactivity06Mark
import SvelteReactivity.Pkg05DerivedEffects06Self

namespace SvelteReactivity.Pkg07Reactivity06

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects06 (directEff_src linkEff_wv steps7_frame)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V)

/-! ### The reads of a run -/

/-- The reads that the function of effect `e` makes, in order, by the recursion of `execEff`; the flag
  says whether the read is outside `untrack`. -/
def execTrail (e : Nat) : Eff V → List (Dep V) → St V → List (Bool × Sig)
  | .done, _, _ => []
  | .read s k, acc, st =>
    let r := getEff g st.src [sigs acc ++ [s]] s st.ds
    (true, s) :: execTrail e (k r.2) (record acc s (curVer st.src r.1 s) r.2) { st with ds := r.1 }
  | .write i v next, acc, st => execTrail e next acc (setBy g e st i v)
  | .readU s k, acc, st =>
    let r := getU g st.src [sigs acc] s st.ds
    (false, s) :: execTrail e (k r.2) acc { st with ds := r.1 }
  | .throw, _, _ => []

/-- The signals of the reads outside `untrack`. -/
def tracked (l : List (Bool × Sig)) : List Sig := (l.filter (·.1)).map (·.2)

/-- **A run records the first occurrences of its tracked reads** (reactivity.get.dynamic,
  reactivity.get.dedupe): each signal that it read outside `untrack` once, in the order of the first
  reads, and nothing else, whatever the run wrote, read inside `untrack` or threw. -/
theorem execEff_acc (e : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    sigs (execEff g e p acc ws st).2.1 = (tracked (execTrail g e p acc st)).foldl addNew (sigs acc)
  | .done, _, _, _ => rfl
  | .throw, _, _, _ => rfl
  | .read s k, acc, ws, st => by
    simp only [execEff, execTrail]
    rw [execEff_acc e]
    rw [sigs_record]; rfl
  | .readU s k, acc, ws, st => by
    simp only [execEff, execTrail]
    rw [execEff_acc e]; rfl
  | .write i v next, acc, ws, st => by
    simp only [execEff, execTrail]
    rw [execEff_acc e]

/-- The reads outside `untrack` of the run of `e` that starts in `st`. -/
def runReads (e : Nat) (st : St V) : List Sig := tracked (execTrail g e (g.eff e) [] (runStart e st))

theorem commitVers_std (hrm : g.Std) (acc : List (Dep V)) (st : St V) : commitVers g acc st = acc := by
  unfold commitVers; rw [hrm.1]

/-- The [[Deps]] of an effect after its run, normal or not (sec-updatereaction). -/
theorem runEff_deps (hrm : g.Std) (e : Nat) (st : St V) :
    (runEff g e st).effDeps = fset (execEff g e (g.eff e) [] [] (runStart e st)).1.effDeps e
      (execEff g e (g.eff e) [] [] (runStart e st)).2.1 := by
  unfold runEff
  dsimp only
  split
  · simp only [commitAbrupt, commitVers_std g hrm]
  · show (recheck _ _).effDeps = _
    rw [(steps7_frame _ _ _ _).2.2]
    simp only [commitEff, commitVers_std g hrm]

/-- **The dependencies of an effect are exactly the signals read by its most recent run**
  (reactivity.get.dynamic), each once (reactivity.get.dedupe), in the order of the first reads. -/
theorem runEff_firsts (hrm : g.Std) (e : Nat) (st : St V) :
    sigs ((runEff g e st).effDeps e) = firsts (runReads g e st) := by
  rw [runEff_deps g hrm, fset_same, execEff_acc]; rfl

/-! ### The invariants of a state -/

/-- The invariants of the deriveds and of connection, and [[Reactions]] lists that are the recorded
  dependencies; an effect with no number does not exist. -/
structure Core (st : St V) : Prop where
  good : Good g st.src st.ds
  conn : ConnP NoP st.ds
  tidy : Tidy g (EdgeE st) st.ds
  none : ∀ e, g.nEff ≤ e → st.dead e = true

theorem set_tidy {E : Nat → Sig → Prop} {st : St V} (h : Tidy g E st.ds) (i : Nat) (v : V) :
    Tidy g E (set g st i v).ds := by
  obtain ⟨_, h1, h2, h3, _⟩ := set_ds g st i v
  exact h.same h2 h1 h3

theorem set_life (st : St V) (i : Nat) (v : V) : (set g st i v).dead = st.dead ∧
    (set g st i v).effDeps = st.effDeps ∧ (set g st i v).log = st.log := by
  refine ⟨?_, (set_ds g st i v).2.2.2.2.2.1, set_log g st i v⟩
  by_cases h : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v h]
  · rw [set_ne g st i v h]; rfl

theorem Core.set {st : St V} (h : Core g st) (i : Nat) (v : V) : Core g (set g st i v) := by
  obtain ⟨l1, l2, _⟩ := set_life g st i v
  refine ⟨set_good g h.good h.conn i v, set_connP g h.conn i v, ?_, by rw [l1]; exact h.none⟩
  have : EdgeE (SvelteReactivity.set g st i v) = EdgeE st := by unfold EdgeE; rw [l1, l2]
  rw [this]; exact set_tidy g h.tidy i v

theorem Core.setBy {st : St V} (h : Core g st) (e i : Nat) (v : V) : Core g (setBy g e st i v) :=
  let h' := h.set g i v
  ⟨h'.good, h'.conn, h'.tidy, h'.none⟩

theorem Core.op {st : St V} (h : Core g st) {ds' : DSt V} (h1 : Good g st.src ds') (h2 : ConnP NoP ds')
    (h3 : Op g st.src st.ds ds') : Core g { st with ds := ds' } :=
  ⟨h1, h2, h3.tidy _ h.tidy, h.none⟩

/-- States with the same sources, deriveds, dependencies and existing effects. -/
theorem Core.same {st st' : St V} (h : Core g st) (h1 : st'.src = st.src) (h2 : st'.ds = st.ds)
    (h3 : st'.effDeps = st.effDeps) (h4 : st'.dead = st.dead) : Core g st' := by
  refine ⟨by rw [h1, h2]; exact h.good, by rw [h2]; exact h.conn, ?_, by rw [h4]; exact h.none⟩
  have : EdgeE st' = EdgeE st := by unfold EdgeE; rw [h3, h4]
  rw [this, h2]; exact h.tidy

/-- Steps 4.a and 4.b of CommitDependencies (sec-commitdependencies): the effect `e` recorded `new`, or
  no longer exists. -/
theorem Core.link (hrm : g.Std) {st st' : St V} (h : Core g st) (e : Nat) (new : List Sig)
    (h1 : st'.src = st.src) (h2 : st'.ds = linkEff g e (sigs (st.effDeps e)) new st.ds)
    (h3 : ∀ s ∈ new, EdgeE st' e s) (h4 : ∀ x, x ≠ e → st'.dead x = st.dead x ∧ st'.effDeps x = st.effDeps x)
    (h5 : st'.dead e = st.dead e ∨ st'.dead e = true) : Core g st' := by
  have hgc : Good g st.src (linkEff g e (sigs (st.effDeps e)) new st.ds) ∧
      ConnP NoP (linkEff g e (sigs (st.effDeps e)) new st.ds) := by
    generalize sigs (st.effDeps e) = old
    unfold linkEff
    rw [hrm.1]
    obtain ⟨e1, w1, c1, s1, _⟩ := addsEff_spec e old new st.ds
    generalize new.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) st.ds = ds1 at e1 w1 c1 s1
    obtain ⟨B, hB⟩ := exists_bound old
    have hr := removesEff_spec e new B old ds1 hB
    generalize old.foldl (fun a s => if s ∈ new then a else removeR .spec [new] s (.eff e) a) ds1 = ds2 at hr
    have conn1 : ∀ m, st.ds.conn m = true → ds1.conn m = true := fun m h => by rw [c1]; exact h
    refine ⟨hr.good (h.good.keep_all (fun x => (e1 x).1) w1 (fun x => (e1 x).2) conn1), ?_⟩
    have hc1 : ∀ x, ds1.conn x = true → ¬ NoP x → Rx.der x ≠ Rx.eff e → C1 ds1 x := by
      intro x hx hP _
      rw [c1] at hx
      exact C1.mono (h.conn x hx hP) (e1 x).1.2.2.1 (fun _ _ h => s1 _ _ h) (fun _ _ _ _ h => conn1 _ h)
    intro x hx hP
    exact hr.connP NoP hc1 x hx hP (by simp)
  refine ⟨by rw [h1, h2]; exact hgc.1, by rw [h2]; exact hgc.2, ?_, fun x hx => ?_⟩
  · rw [h2]
    refine linkEff_tidy g e _ new st.ds h.good.below h.tidy (fun s hs => hs.2) h3 (fun x hx s hs => ?_)
    obtain ⟨a, b⟩ := h4 x hx
    exact ⟨by rw [a]; exact hs.1, by rw [b]; exact hs.2⟩
  · by_cases he : x = e
    · subst he; exact h5.elim (fun h' => h'.trans (h.none x hx)) id
    · rw [(h4 x he).1]; exact h.none x hx

theorem linkEff_ver (e : Nat) (old new : List Sig) (ds : DSt V) (hrm : g.Std) :
    (linkEff g e old new ds).ver = ds.ver ∧ (linkEff g e old new ds).wv = ds.wv ∧
    (linkEff g e old new ds).runs = ds.runs ∧ (linkEff g e old new ds).deps = ds.deps ∧
    (linkEff g e old new ds).val = ds.val := by
  unfold linkEff
  rw [hrm.1]
  obtain ⟨e1, w1, _⟩ := addsEff_spec e old new ds
  generalize new.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds = ds1 at e1 w1
  obtain ⟨B, hB⟩ := exists_bound old
  have hr := removesEff_spec e new B old ds1 hB
  generalize old.foldl (fun a s => if s ∈ new then a else removeR .spec [new] s (.eff e) a) ds1 = ds2 at hr
  exact ⟨by rw [hr.ver]; exact funext fun x => (e1 x).1.2.1, by rw [hr.wv, w1],
    by rw [hr.runs]; exact funext fun x => (e1 x).1.2.2.2, by rw [hr.deps]; exact funext fun x => (e1 x).1.2.2.1,
    by rw [hr.val]; exact funext fun x => (e1 x).1.1⟩

/-! ### What is known of one effect -/

/-- What the machine knows of effect `x`, whose last run started when WriteVersion was `start` and read
  `reads` outside `untrack` (`ran`: it has run since it was created). -/
structure Known1 (st : St V) (x start : Nat) (reads : List Sig) (ran : Bool) : Prop where
  le : start ≤ st.ds.wv
  /-- Every recorded dependency was read by the last run, and still has the recorded version unless it
    got a new one after the run started. -/
  dep : ∀ d ∈ st.effDeps x, d.ver ≤ st.ds.wv ∧ d.sig ∈ reads ∧
    (curVer st.src st.ds d.sig = d.ver ∨ start < curVer st.src st.ds d.sig)
  /-- A `dirty` effect has not run, or a signal that its last run read has got a new version since the
    run started. -/
  dirty : st.effStatus x = .dirty → ran = false ∨ ∃ s ∈ reads, start < curVer st.src st.ds s

variable {g}

theorem Known1.op {st : St V} {x start : Nat} {reads : List Sig} {ran : Bool} (h : Known1 st x start reads ran)
    {ds' : DSt V} (ho : Op g st.src st.ds ds') : Known1 { st with ds := ds' } x start reads ran := by
  refine ⟨Nat.le_trans h.le ho.wv, fun d hd => ?_, fun hs => ?_⟩
  · obtain ⟨a, b, c⟩ := h.dep d hd
    refine ⟨Nat.le_trans a ho.wv, b, ?_⟩
    show curVer st.src ds' d.sig = d.ver ∨ start < curVer st.src ds' d.sig
    have := h.le
    rcases ho.cur d.sig with e | e
    · rw [e]; exact c
    · exact Or.inr (by omega)
  · refine (h.dirty hs).imp id (fun ⟨s, hs, hlt⟩ => ⟨s, hs, ?_⟩)
    show start < curVer st.src ds' s
    have := h.le
    rcases ho.cur s with e | e <;> omega

/-- A change of what `Known1` does not mention, or of versions that stay. -/
theorem Known1.same {st st' : St V} {x start : Nat} {reads : List Sig} {ran : Bool}
    (h : Known1 st x start reads ran) (h1 : st'.src = st.src) (h2 : st'.ds.ver = st.ds.ver)
    (h3 : st'.ds.wv = st.ds.wv) (h4 : st'.effDeps x = st.effDeps x ∨ st'.effDeps x = [])
    (h5 : st'.effStatus x = .dirty → st.effStatus x = .dirty) : Known1 st' x start reads ran := by
  have hc : curVer st'.src st'.ds = curVer st.src st.ds := by
    funext s; cases s <;> simp [curVer, h1, h2]
  refine ⟨by rw [h3]; exact h.le, fun d hd => ?_, fun hs => by rw [hc]; exact h.dirty (h5 hs)⟩
  rw [hc, h3]
  rcases h4 with h4 | h4
  · rw [h4] at hd; exact h.dep d hd
  · rw [h4] at hd; simp at hd

/-- The versions after a write (sec-newversion). -/
theorem set_ver {st : St V} (i : Nat) (v : V) (hv : ¬ g.srcEquals i v (st.src.val i) = true) :
    (∀ s, curVer (set g st i v).src (set g st i v).ds s = if s = .src i then st.ds.wv + 1 else curVer st.src st.ds s) ∧
    (set g st i v).ds.wv = st.ds.wv + 1 := by
  rw [set_ne g st i v hv]
  refine ⟨fun s => ?_, rfl⟩
  cases s with
  | src j =>
    show fset st.src.ver i (st.ds.wv + 1) j = _
    rw [fset_apply]; simp [curVer]
  | der j => simp [curVer, mark]

theorem Known1.set {st : St V} {x start : Nat} {reads : List Sig} {ran : Bool} (h : Known1 st x start reads ran)
    (i : Nat) (v : V) : Known1 (set g st i v) x start reads ran := by
  by_cases hv : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v hv]; exact h
  obtain ⟨h1, h2⟩ := set_ver (g := g) (st := st) i v hv
  have hd := (set_life g st i v).2.1
  have hle := h.le
  refine ⟨by omega, fun d hm => ?_, fun hs => ?_⟩
  · rw [hd] at hm
    obtain ⟨a, b, c⟩ := h.dep d hm
    refine ⟨by omega, b, ?_⟩
    rw [h1]; split
    · exact Or.inr (by omega)
    · exact c
  · have old : ran = false ∨ (∃ s ∈ reads, start < curVer st.src st.ds s) →
        ran = false ∨ ∃ s ∈ reads, start < curVer (SvelteReactivity.set g st i v).src (SvelteReactivity.set g st i v).ds s := by
      refine fun h' => h'.imp id (fun ⟨s, hs, hlt⟩ => ⟨s, hs, ?_⟩)
      rw [h1]; split <;> omega
    rw [set_ne g st i v hv] at hs
    have h' : (if x < g.nEff then markStatus (affEff (bump st i v) (.src i) x)
        (directEff (bump st i v) (.src i) x) (st.effStatus x) else st.effStatus x) = .dirty := hs
    split at h'
    · rcases markStatus_dirty h' with ⟨_, h2'⟩ | h2'
      · obtain ⟨d, hm, hds⟩ := List.mem_map.mp (directEff_src h2')
        have hm : d ∈ st.effDeps x := hm
        refine Or.inr ⟨.src i, by rw [← hds]; exact (h.dep d hm).2.1, ?_⟩
        rw [h1]; simp; omega
      · exact old (h.dirty h2')
    · exact old (h.dirty h')

theorem Known1.setBy {st : St V} {x start : Nat} {reads : List Sig} {ran : Bool} (h : Known1 st x start reads ran)
    (e i : Nat) (v : V) : Known1 (setBy g e st i v) x start reads ran := by
  have h' := h.set (g := g) i v
  refine ⟨h'.le, h'.dep, fun hs => ?_⟩
  by_cases hx : x = e
  · subst hx
    rw [setBy_status] at hs
    refine (h.dirty hs).imp id (fun ⟨s, hs, hlt⟩ => ⟨s, hs, ?_⟩)
    show start < curVer (SvelteReactivity.set g st i v).src (SvelteReactivity.set g st i v).ds s
    by_cases hv : g.srcEquals i v (st.src.val i) = true
    · rw [set_eq_self g st i v hv]; exact hlt
    · have := h.le
      rw [(set_ver (g := g) i v hv).1]; split <;> omega
  · rw [setBy_status_ne g hx] at hs; exact h'.dirty hs

/-! ### One run -/

section
variable (hgr : g.Acyclic) (hrm : g.Std)
include hgr hrm

/-- What holds while the function of `e` runs: `w0` is WriteVersion when the run started; the versions
  that the first reads saw (`acc`) are current unless the signal got a new version in the run, and every
  write of the list `ws` gave its source a version of the run. -/
structure InRun (e w0 : Nat) (st : St V) (acc : List (Dep V)) (ws : List Nat) : Prop where
  core : Core g st
  le : w0 ≤ st.ds.wv
  clean : st.effStatus e = .clean
  acc : ∀ d ∈ acc, d.ver ≤ st.ds.wv ∧
    (curVer st.src st.ds d.sig = d.ver ∨ w0 < curVer st.src st.ds d.sig)
  ws : ∀ i ∈ ws, w0 < st.src.ver i

omit hgr hrm in
theorem InRun.op {e w0 : Nat} {st : St V} {acc : List (Dep V)} {ws : List Nat} (h : InRun (g := g) e w0 st acc ws)
    {ds' : DSt V} (h1 : Good g st.src ds') (h2 : ConnP NoP ds') (ho : Op g st.src st.ds ds') :
    InRun (g := g) e w0 { st with ds := ds' } acc ws := by
  refine ⟨h.core.op g h1 h2 ho, Nat.le_trans h.le ho.wv, h.clean, fun d hd => ?_, h.ws⟩
  obtain ⟨a, b⟩ := h.acc d hd
  refine ⟨Nat.le_trans a ho.wv, ?_⟩
  show curVer st.src ds' d.sig = d.ver ∨ w0 < curVer st.src ds' d.sig
  have := h.le
  rcases ho.cur d.sig with c | c
  · rw [c]; exact b
  · exact Or.inr (by omega)

/-- The function of `e` keeps what is known of the other effects, and of the run. -/
theorem execEff_known (e w0 : Nat) : ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V),
    InRun (g := g) e w0 st acc ws →
    InRun (g := g) e w0 (execEff g e p acc ws st).1 (execEff g e p acc ws st).2.1 (execEff g e p acc ws st).2.2 ∧
    (execEff g e p acc ws st).1.effDeps = st.effDeps ∧ (execEff g e p acc ws st).1.dead = st.dead ∧
    (execEff g e p acc ws st).1.log = st.log ∧
    ∀ x start reads ran, Known1 st x start reads ran → Known1 (execEff g e p acc ws st).1 x start reads ran
  | .done, _, _, _, h => ⟨h, rfl, rfl, rfl, fun _ _ _ _ h => h⟩
  | .throw, acc, ws, st, h =>
    ⟨⟨h.core.same g rfl rfl rfl rfl, h.le, h.clean, h.acc, h.ws⟩, rfl, rfl, rfl,
      fun _ _ _ _ h => h.same rfl rfl rfl (Or.inl rfl) id⟩
  | .read s k, acc, ws, st, h => by
    simp only [execEff]
    obtain ⟨g1, p1, _⟩ := getEff_ok g hgr hrm st.src [sigs acc ++ [s]] s st.ds h.core.good h.core.conn
    have ho := getEff_op g st.src hgr hrm [sigs acc ++ [s]] s st.ds h.core.good h.core.conn
    have h1 := h.op g1 p1 ho
    generalize getEff g st.src [sigs acc ++ [s]] s st.ds = r at g1 p1 ho h1 ⊢
    have h2 : InRun (g := g) e w0 { st with ds := r.1 } (record acc s (curVer st.src r.1 s) r.2) ws := by
      refine ⟨h1.core, h1.le, h1.clean, fun d hd => ?_, h1.ws⟩
      unfold SvelteReactivity.record at hd
      split at hd
      · exact h1.acc d hd
      · rcases List.mem_append.mp hd with hd | hd
        · exact h1.acc d hd
        · rw [List.mem_singleton] at hd; subst hd
          refine ⟨?_, Or.inl rfl⟩
          cases s with
          | src i => exact g1.srcVer i
          | der j => exact g1.derVer j
    obtain ⟨a, b, c, l, d⟩ := execEff_known e w0 (k r.2) _ ws _ h2
    exact ⟨a, b, c, l, fun x start reads ran hk => d x start reads ran (hk.op ho)⟩
  | .readU s k, acc, ws, st, h => by
    simp only [execEff]
    obtain ⟨g1, p1, _⟩ := getU_ok g hgr hrm st.src [sigs acc] s st.ds h.core.good h.core.conn
    have ho := getU_op g st.src hgr hrm [sigs acc] s st.ds h.core.good h.core.conn
    have h1 := h.op g1 p1 ho
    generalize getU g st.src [sigs acc] s st.ds = r at g1 p1 ho h1 ⊢
    obtain ⟨a, b, c, l, d⟩ := execEff_known e w0 (k r.2) acc ws _ h1
    exact ⟨a, b, c, l, fun x start reads ran hk => d x start reads ran (hk.op ho)⟩
  | .write i v next, acc, ws, st, h => by
    simp only [execEff]
    have h2 : InRun (g := g) e w0 (setBy g e st i v) acc
        (if ¬ g.srcEquals i v (st.src.val i) = true ∧ (setBy g e st i v).effStatus e = .clean then ws ++ [i] else ws) := by
      by_cases hv : g.srcEquals i v (st.src.val i) = true
      · have : (if ¬ g.srcEquals i v (st.src.val i) = true ∧ (setBy g e st i v).effStatus e = .clean
            then ws ++ [i] else ws) = ws := by simp [hv]
        rw [this, setBy_self g e st i v hv]; exact h
      · obtain ⟨v1, v2⟩ := set_ver (g := g) (st := st) i v hv
        have hle := h.le
        have hmono : ∀ j, w0 < st.src.ver j → w0 < (setBy g e st i v).src.ver j := by
          intro j hj
          have := v1 (.src j)
          simp only [curVer] at this
          show w0 < (set g st i v).src.ver j
          rw [this]; split <;> omega
        refine ⟨h.core.setBy g e i v, ?_, by rw [setBy_status]; exact h.clean, fun d hd => ?_, fun j hj => ?_⟩
        · show w0 ≤ (set g st i v).ds.wv
          omega
        · obtain ⟨a, b⟩ := h.acc d hd
          refine ⟨by show d.ver ≤ (set g st i v).ds.wv; omega, ?_⟩
          show curVer (set g st i v).src (set g st i v).ds d.sig = d.ver ∨ w0 < curVer (set g st i v).src (set g st i v).ds d.sig
          rw [v1]; split
          · exact Or.inr (by omega)
          · exact b
        · have : j ∈ ws ∨ j = i := by
            split at hj
            · simpa using hj
            · exact Or.inl hj
          rcases this with hj | hj
          · exact hmono j (h.ws j hj)
          · subst hj
            have := v1 (.src j)
            simp only [curVer, ite_true] at this
            show w0 < (set g st j v).src.ver j
            omega
    obtain ⟨a, b, c, l, d⟩ := execEff_known e w0 next acc _ _ h2
    obtain ⟨l1, l2, l3⟩ := set_life g st i v
    exact ⟨a, b.trans l2, c.trans l1, l.trans l3, fun x start reads ran hk => d x start reads ran (hk.setBy e i v)⟩

/-- What the end of a run does to the statuses (steps 7.c and 7.d of sec-updatereaction): `e` becomes
  `dirty` only if it depends directly on a source that it wrote, or if a recorded version is not
  current; nothing else changes for the other effects. -/
theorem steps7_status (e : Nat) (acc : List (Dep V)) (ws : List Nat) (st : St V) (hc : st.effStatus e = .clean) :
    (∀ x, x ≠ e → (recheck e (selfInvalIf e acc ws st)).effStatus x = st.effStatus x) ∧
    (recheck e (selfInvalIf e acc ws st)).dead = st.dead ∧ (recheck e (selfInvalIf e acc ws st)).log = st.log ∧
    ((recheck e (selfInvalIf e acc ws st)).effStatus e = .dirty →
      (∃ i ∈ ws, directEff st (.src i) e = true) ∨ staleDeps st e = true) := by
  have h1 : ∀ (l : List Nat) (a : St V), a.src = st.src → a.ds = st.ds → a.effDeps = st.effDeps →
      a.dead = st.dead → a.log = st.log → (∀ x, x ≠ e → a.effStatus x = st.effStatus x) →
      (a.effStatus e = .dirty → ∃ i ∈ ws, directEff st (.src i) e = true) → (∀ i ∈ l, i ∈ ws) →
      (∀ x, x ≠ e → (selfInval e l a).effStatus x = st.effStatus x) ∧ (selfInval e l a).src = st.src ∧
      (selfInval e l a).ds = st.ds ∧ (selfInval e l a).effDeps = st.effDeps ∧ (selfInval e l a).dead = st.dead ∧
      (selfInval e l a).log = st.log ∧
      ((selfInval e l a).effStatus e = .dirty → ∃ i ∈ ws, directEff st (.src i) e = true) := by
    intro l
    induction l with
    | nil => intro a a1 a2 a3 a4 a5 a6 a7 _; exact ⟨a6, a1, a2, a3, a4, a5, a7⟩
    | cons i l ih =>
      intro a a1 a2 a3 a4 a5 a6 a7 hl
      have hl' : ∀ i ∈ l, i ∈ ws := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      show (∀ x, x ≠ e → (selfInval e l (siStep e a i)).effStatus x = _) ∧ (selfInval e l (siStep e a i)).src = _ ∧
        (selfInval e l (siStep e a i)).ds = _ ∧ (selfInval e l (siStep e a i)).effDeps = _ ∧
        (selfInval e l (siStep e a i)).dead = _ ∧ (selfInval e l (siStep e a i)).log = _ ∧
        ((selfInval e l (siStep e a i)).effStatus e = .dirty → _)
      have hdir : directEff a (.src i) e = directEff st (.src i) e := by unfold directEff; rw [a2, a3]
      unfold siStep
      split
      · rename_i hd
        refine ih _ a1 a2 a3 a4 a5 (fun x hx => ?_) (fun _ => ⟨i, hl i (List.mem_cons_self ..), by rw [← hdir]; exact hd⟩) hl'
        simp only [scheduleEffect, fset_ne _ _ hx]; exact a6 x hx
      · split
        · refine ih _ a1 a2 a3 a4 a5 (fun x hx => ?_) (fun hs => a7 ?_) hl'
          · simp only [scheduleEffect, fset_ne _ _ hx]; exact a6 x hx
          · simp only [scheduleEffect, fset_same] at hs
            split at hs
            · assumption
            · cases hs
        · exact ih a a1 a2 a3 a4 a5 a6 a7 hl'
  have h2 : (∀ x, x ≠ e → (selfInvalIf e acc ws st).effStatus x = st.effStatus x) ∧ (selfInvalIf e acc ws st).src = st.src ∧
      (selfInvalIf e acc ws st).ds = st.ds ∧ (selfInvalIf e acc ws st).effDeps = st.effDeps ∧
      (selfInvalIf e acc ws st).dead = st.dead ∧ (selfInvalIf e acc ws st).log = st.log ∧
      ((selfInvalIf e acc ws st).effStatus e = .dirty → ∃ i ∈ ws, directEff st (.src i) e = true) := by
    unfold selfInvalIf
    split
    · exact h1 ws st rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun h => by rw [hc] at h; cases h) (fun _ h => h)
    · exact ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, fun h => by rw [hc] at h; cases h⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  unfold recheck
  split
  · rename_i hh
    refine ⟨fun x hx => ?_, b5, b6, fun _ => Or.inr ?_⟩
    · simp only [scheduleEffect, fset_ne _ _ hx]; exact b1 x hx
    · have := hh.2
      unfold staleDeps at this ⊢
      rw [b2, b3, b4] at this; exact this
  · exact ⟨b1, b5, b6, fun h => Or.inl (b7 h)⟩

/-- **One run of `e`** (sec-runeffect): the invariants, what is known of the other effects, and what is
  known of `e` afterwards, for the run that starts now. -/
theorem runEff_known (e : Nat) {st : St V} (h : Core g st) (hd : st.dead e = false) :
    Core g (runEff g e st) ∧ (runEff g e st).dead = st.dead ∧ (runEff g e st).log = st.log ++ [e] ∧
    (∀ x start reads ran, x ≠ e → Known1 st x start reads ran → Known1 (runEff g e st) x start reads ran) ∧
    Known1 (runEff g e st) e st.ds.wv (runReads g e st) true ∧
    (∀ x, x ≠ e → (runEff g e st).effDeps x = st.effDeps x) := by
  have h0 : InRun (g := g) e st.ds.wv (runStart e st) [] [] :=
    ⟨h.same g rfl rfl rfl rfl, Nat.le_refl _, by simp [runStart], fun d hd => by simp at hd, fun i hi => by simp at hi⟩
  obtain ⟨a, b, c, l, k⟩ := execEff_known hgr hrm e st.ds.wv (g.eff e) [] [] (runStart e st) h0
  have hreads : ∀ d ∈ (execEff g e (g.eff e) [] [] (runStart e st)).2.1, d.sig ∈ runReads g e st := by
    intro d hm
    have : d.sig ∈ sigs (execEff g e (g.eff e) [] [] (runStart e st)).2.1 := List.mem_map.mpr ⟨d, hm, rfl⟩
    rw [execEff_acc] at this
    exact mem_firsts.mp this
  have hstart : ∀ x start reads ran, x ≠ e → Known1 st x start reads ran → Known1 (runStart e st) x start reads ran :=
    fun x start reads ran hx hk => hk.same rfl rfl rfl (Or.inl rfl) (fun hs => by
      simpa [runStart, fset_ne _ _ hx] using hs)
  unfold runEff
  dsimp only
  generalize execEff g e (g.eff e) [] [] (runStart e st) = r at a b c l k hreads
  have hb : r.1.effDeps = st.effDeps := b
  have hc : r.1.dead = st.dead := c
  have hl : r.1.log = st.log := l
  -- CommitDependencies
  obtain ⟨v1, v2, _, _, _⟩ := linkEff_ver g e (sigs (r.1.effDeps e)) (sigs r.2.1) r.1.ds hrm
  have commit : ∀ st' : St V, st'.src = r.1.src → st'.ds = linkEff g e (sigs (r.1.effDeps e)) (sigs r.2.1) r.1.ds →
      st'.effDeps = fset r.1.effDeps e r.2.1 → st'.dead = r.1.dead →
      Core g st' ∧ curVer st'.src st'.ds = curVer r.1.src r.1.ds ∧ st'.ds.wv = r.1.ds.wv := by
    intro st' h1 h2 h3 h4
    refine ⟨a.core.link g hrm e (sigs r.2.1) h1 h2 (fun s hs => ⟨by rw [h4, hc]; exact hd, by rw [h3, fset_same]; exact hs⟩)
      (fun x hx => ⟨by rw [h4], by rw [h3, fset_ne _ _ hx]⟩) (Or.inl (by rw [h4])), ?_, by rw [h2, v2]⟩
    funext s; cases s <;> simp [curVer, h1, h2, v1]
  have others : ∀ st' : St V, st'.src = r.1.src → st'.ds = linkEff g e (sigs (r.1.effDeps e)) (sigs r.2.1) r.1.ds →
      st'.effDeps = fset r.1.effDeps e r.2.1 → (∀ x, x ≠ e → st'.effStatus x = r.1.effStatus x) →
      ∀ x start reads ran, x ≠ e → Known1 st x start reads ran → Known1 st' x start reads ran :=
    fun st' h1 h2 h3 h4 x start reads ran hx hk =>
      (k x start reads ran (hstart x start reads ran hx hk)).same h1 (by rw [h2, v1]) (by rw [h2, v2])
        (Or.inl (by rw [h3, fset_ne _ _ hx])) (fun hs => by rw [← h4 x hx]; exact hs)
  have self : ∀ st' : St V, curVer st'.src st'.ds = curVer r.1.src r.1.ds → st'.ds.wv = r.1.ds.wv →
      st'.effDeps = fset r.1.effDeps e r.2.1 →
      (st'.effStatus e = .dirty → ∃ s ∈ runReads g e st, st.ds.wv < curVer r.1.src r.1.ds s) →
      Known1 st' e st.ds.wv (runReads g e st) true := by
    intro st' h1 h2 h3 h4
    refine ⟨by rw [h2]; exact a.le, fun d hm => ?_, fun hs => Or.inr (by rw [h1]; exact h4 hs)⟩
    rw [h3, fset_same] at hm
    rw [h1, h2]
    exact ⟨(a.acc d hm).1, hreads d hm, (a.acc d hm).2⟩
  split
  · -- the function threw
    have cv := commitVers_std g hrm r.2.1 r.1
    obtain ⟨c1, c2, c3⟩ := commit { commitAbrupt g e r.2.1 r.1 with
      log := (commitAbrupt g e r.2.1 r.1).log ++ [e], failed := (commitAbrupt g e r.2.1 r.1).failed ++ [e] } rfl rfl
      (by simp only [commitAbrupt, cv]) rfl
    refine ⟨c1, hc, by simp [commitAbrupt, hl], others _ rfl rfl (by simp only [commitAbrupt, cv]) (fun _ _ => rfl),
      self _ c2 c3 (by simp only [commitAbrupt, cv]) (fun hs => ?_), fun x hx => ?_⟩
    · have hs : r.1.effStatus e = .dirty := hs
      rw [a.clean] at hs; cases hs
    · simp only [commitAbrupt]; rw [fset_ne _ _ hx, hb]
  · have cv := commitVers_std g hrm r.2.1 r.1
    have hcl : (commitEff g e r.2.1 r.1).effStatus e = .clean := a.clean
    obtain ⟨f1, f2, f3⟩ := steps7_frame e r.2.1 r.2.2 (commitEff g e r.2.1 r.1)
    obtain ⟨s1, s2, s3, s4⟩ := steps7_status hgr hrm e r.2.1 r.2.2 (commitEff g e r.2.1 r.1) hcl
    generalize recheck e (selfInvalIf e r.2.1 r.2.2 (commitEff g e r.2.1 r.1)) = st4 at f1 f2 f3 s1 s2 s3 s4
    have hdeps : st4.effDeps = fset r.1.effDeps e r.2.1 := by rw [f3]; simp only [commitEff, cv]
    obtain ⟨c1, c2, c3⟩ := commit { st4 with log := st4.log ++ [e], failed := st4.failed.filter (· ≠ e) } f1 f2 hdeps s2
    refine ⟨c1, s2.trans hc, by show st4.log ++ [e] = _; rw [s3]; simp [commitEff, hl],
      others _ f1 f2 hdeps s1, self _ c2 c3 hdeps (fun hs => ?_), fun x hx => ?_⟩
    · have hcd : (commitEff g e r.2.1 r.1).effDeps e = r.2.1 := by simp only [commitEff, cv, fset_same]
      have hcv : ∀ s, curVer (commitEff g e r.2.1 r.1).src (commitEff g e r.2.1 r.1).ds s = curVer r.1.src r.1.ds s := by
        intro s; cases s <;> simp [curVer, commitEff, v1]
      rcases s4 hs with ⟨i, hi, hdir⟩ | hst
      · obtain ⟨d, hm, hds⟩ := List.mem_map.mp (directEff_src hdir)
        rw [hcd] at hm
        exact ⟨.src i, by rw [← hds]; exact hreads d hm, a.ws i hi⟩
      · unfold staleDeps at hst
        rw [List.any_eq_true] at hst
        obtain ⟨d, hm, hne⟩ := hst
        rw [hcd] at hm
        rw [hcv] at hne
        exact ⟨d.sig, hreads d hm, (a.acc d hm).2.resolve_left (by simpa using hne)⟩
    · show st4.effDeps x = _
      rw [hdeps, fset_ne _ _ hx, hb]

end

end

end SvelteReactivity.Pkg07Reactivity06
