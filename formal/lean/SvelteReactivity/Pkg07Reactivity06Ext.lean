/-
  Annex D.1, package 07-reactivity-06: tracking on the extended machine (`MachineEffects.lean`), for what
  the base machine leaves out: deriveds that read inside `untrack`, that throw or that catch the
  exception of a read, and effects that create effects, call `flushSync()`, assign deriveds or ask for
  `$effect.tracking()` while they run.

  * `derived_records`, `derived_deps_ext`: the dependencies of a derived are the first occurrences of the
    reads that its last evaluation made outside `untrack`, and no signal that it read inside `untrack` only.
  * `ext_run_reads`: the dependencies of an effect are the first occurrences of the reads that its own
    function made outside `untrack`: not the reads of the effects that ran inside the run.
  * `ext_write_tracks`: a write makes an up-to-date effect dirty and schedules it exactly if the effect
    depends on the source.

  Clause references: sec-get, sec-adddependency, sec-untrack, sec-commitdependencies, sec-updatereaction,
  sec-markreactions, sec-internalset, sec-isdirty.
-/
import SvelteReactivity.Pkg07Reactivity06Nested
import SvelteReactivity.Pkg07Reactivity06Upd

namespace SvelteReactivity.Pkg07Reactivity06

open SvelteReactivity
open SvelteReactivity.XM

set_option linter.unusedSectionVars false

variable {V X R : Type} [Inhabited V] [DecidableEq V]

/-! ### Deriveds -/

theorem lookupX_iff {W : Type} {l : List (Dep W)} {s : Sig} : (lookup l s).isSome = true ↔ s ∈ sigs l := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨d, hd, hds, _⟩ := lookup_mem hv
    exact List.mem_map.mpr ⟨d, hd, hds⟩
  · intro h
    obtain ⟨d, hd, hds⟩ := List.mem_map.mp h
    rw [← hds]; exact lookup_isSome_of_mem hd

theorem sigs_recordX (acc : List (Dep (Except X V))) (s : Sig) (ver : Nat) (x : Except X V) :
    sigs (recordX acc s ver x) = addNew (sigs acc) s := by
  unfold recordX addNew
  by_cases h : s ∈ sigs acc
  · rw [ite_eq_left h, ite_eq_left (lookupX_iff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (lookupX_iff.mp h'))]
    simp [sigs]

/-- The reads that the function of derived `k` makes outside `untrack`, in order, with repetitions, by the
  recursion of `runX`: also those before an exception, and those after one that the function caught. -/
def trailX (k : Nat) (rec : XRec V X R k) : XProg V X → DS V X R → List Sig
  | .ret _, _ => []
  | .throw _, _ => []
  | .read s k', st => s :: trailX k rec (k' (getIn k rec s st).2) (getIn k rec s st).1
  | .readU s k', st => trailX k rec (k' (getIn k rec s st).2) (getIn k rec s st).1
  | .signal next, st => trailX k rec next st

theorem runX_firsts (k : Nat) (rec : XRec V X R k) : ∀ (p : XProg V X) (acc uacc : List (Dep (Except X V)))
    (rq : Bool) (st : DS V X R),
    sigs (runX k rec p acc uacc rq st).acc = (trailX k rec p st).foldl addNew (sigs acc)
  | .ret _, _, _, _, _ => rfl
  | .throw _, _, _, _, _ => rfl
  | .read s k', acc, uacc, rq, st => by
    simp only [runX, trailX]
    rw [runX_firsts k rec, sigs_recordX]; rfl
  | .readU s k', acc, uacc, rq, st => by
    simp only [runX, trailX]
    rw [runX_firsts k rec]
  | .signal next, acc, uacc, rq, st => by
    simp only [runX, trailX]
    rw [runX_firsts k rec]

/-- **An evaluation of a derived records the signals that it reads outside `untrack`, each once, in the
  order of the first reads** (reactivity.get.tracks, reactivity.get.dynamic, reactivity.get.dedupe),
  whether the function returns or throws. -/
theorem derived_records (g : XGraph V X R) (k : Nat) (rec : XRec V X R k) (st : DS V X R) :
    sigs ((executeX g k rec st).deps k) = firsts (trailX k rec (g.fn k) (abortD g k .rerun st)) ∧
    (sigs ((executeX g k rec st).deps k)).Nodup := by
  have h : sigs ((executeX g k rec st).deps k) = firsts (trailX k rec (g.fn k) (abortD g k .rerun st)) := by
    unfold executeX commitX
    dsimp only
    split <;> (simp only [fset_same]; rw [runX_firsts]; rfl)
  exact ⟨h, by rw [h]; exact nodup_firsts _⟩

/-- **The dependencies of a derived are the signals that its last evaluation read outside `untrack`**
  (reactivity.get.dynamic, reactivity.get.tracks), in every state of the extended machine: the reads that
  its function makes when the tracked reads are answered by the recorded values (or exceptions), and the
  untracked ones by the values that the evaluation read inside `untrack`. The derived holds a value or an
  exception, and the value was not assigned. -/
theorem derived_deps_ext {g : XGraph V X R} (hg : g.Acyclic) {st : DS V X R} (h : DReach g st) {k : Nat}
    (hv : (st.dval k).isSome = true) (ha : st.asg k = false) (s : Sig) :
    s ∈ sigs (st.deps k) ↔ s ∈ (g.fn k).treads (oracleR (st.deps k)) (oracleR (st.ureads k)) := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨_, h2, h3⟩ := (dreach_inv g hg h).1.replay k r hr ha
  constructor
  · intro hs
    obtain ⟨d, hd, hds⟩ := List.mem_map.mp hs
    rw [← hds]; exact h3 d hd
  · exact fun hs => lookupX_iff.mp (h2 s hs)

/-! ### Effects -/

variable (g : MG V X R)

/-- The reads that the rest `p` of the function of the run in progress makes outside `untrack`, in order,
  with repetitions, by the recursion of `go`. What the effects that `p` creates or flushes read is not in
  it. -/
def trailE : Nat → EP V X → MS V X R → List Sig
  | 0, _, _ => []
  | _ + 1, .done _, _ => []
  | _ + 1, .throw, _ => []
  | n + 1, .read s k, st =>
    (if tracksTop g st = true then [s] else []) ++
      trailE n (k (readE g (tracksTop g st) s st).2) (readE g (tracksTop g st) s st).1
  | n + 1, .readU s k, st => trailE n (k (readE g false s st).2) (readE g false s st).1
  | n + 1, .write i v next, st => trailE n next (wr g (tracksTop g st) st i v)
  | n + 1, .assign d v next, st => trailE n next (asgE g d v st)
  | n + 1, .spawn t next, st => trailE n next (go g n (.spawn t) st)
  | n + 1, .flush next, st => trailE n next (go g n .flush st)
  | n + 1, .signal next, st => trailE n next (setRq st)
  | n + 1, .tracking k, st => trailE n (k (tracksTop g st)) st

/-- The effect and the reads of the innermost run. -/
theorem frs_top {st st' : MS V X R} {f : Fr V X} {fs : List (Fr V X)} (h : st.stk = f :: fs)
    (he : frs st' = frs st) : ∃ f' fs', st'.stk = f' :: fs' ∧ f'.e = f.e ∧ f'.acc = f.acc := by
  unfold frs at he
  rw [h] at he
  cases h' : st'.stk with
  | nil => rw [h'] at he; cases he
  | cons f' fs' =>
    rw [h'] at he
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at he
    exact ⟨f', fs', rfl, he.1.1, he.1.2⟩

theorem readE_top (b : Bool) (s : Sig) {st : MS V X R} {f : Fr V X} {fs : List (Fr V X)} (h : st.stk = f :: fs) :
    ∃ f' fs', (readE g b s st).1.stk = f' :: fs' ∧ f'.e = f.e ∧
      sigs f'.acc = (if b = true then [s] else []).foldl addNew (sigs f.acc) := by
  unfold readE
  dsimp only
  rw [drainD_stk]
  cases b with
  | false => exact ⟨f, fs, by simpa using h, rfl, by simp⟩
  | true =>
    simp only [ite_true]
    unfold recordTop
    simp only [h]
    exact ⟨_, _, rfl, rfl, by simp [sigs_recordX]⟩

variable (hg : g.x.Acyclic)
include hg

/-- The rest of a function that ends normally ends in `commitRun` of its run, which has recorded what it had
  and the first occurrences of the new reads. -/
theorem exec_trail (n : Nat) : ∀ (p : EP V X) (st : MS V X R), XM.Good g st → (go g n (.exec p) st).exc = false →
    ∀ f fs, st.stk = f :: fs → ∃ td s f' fs', go g n (.exec p) st = commitRun g td s ∧ s.stk = f' :: fs' ∧
      f'.e = f.e ∧ sigs f'.acc = (trailE g n p st).foldl addNew (sigs f.acc) := by
  induction n with
  | zero => intro p st _ hx; rw [go] at hx; cases hx
  | succ n ih =>
    intro p st hs hx f fs hf
    have next : ∀ (q : EP V X) (st1 : MS V X R) (l : List Sig), XM.Good g st1 → (go g n (.exec q) st1).exc = false →
        (∃ f1 fs1, st1.stk = f1 :: fs1 ∧ f1.e = f.e ∧ sigs f1.acc = l.foldl addNew (sigs f.acc)) →
        ∃ td s f' fs', go g n (.exec q) st1 = commitRun g td s ∧ s.stk = f' :: fs' ∧ f'.e = f.e ∧
          sigs f'.acc = (l ++ trailE g n q st1).foldl addNew (sigs f.acc) := by
      rintro q st1 l h1 h2 ⟨f1, fs1, a, b, c⟩
      obtain ⟨td, s, f', fs', p1, p2, p3, p4⟩ := ih q st1 h1 h2 f1 fs1 a
      exact ⟨td, s, f', fs', p1, p2, p3.trans b, by rw [p4, c, List.foldl_append]⟩
    have same : ∀ {st1 : MS V X R}, frs st1 = frs st →
        ∃ f1 fs1, st1.stk = f1 :: fs1 ∧ f1.e = f.e ∧ sigs f1.acc = ([] : List Sig).foldl addNew (sigs f.acc) := by
      intro st1 he
      obtain ⟨f1, fs1, a, b, c⟩ := frs_top hf he
      exact ⟨f1, fs1, a, b, by rw [c]; rfl⟩
    cases p with
    | done td => rw [go]; exact ⟨td, st, f, fs, rfl, hf, rfl, rfl⟩
    | throw => rw [go] at hx; rw [(abruptRun_ok g hg hs).2] at hx; cases hx
    | read s k =>
      rw [go] at hx ⊢
      exact next _ _ _ (readE_keep g hg hs (tracksTop g st) s).good hx (readE_top g _ s hf)
    | readU s k =>
      rw [go] at hx ⊢
      have h := readE_top g false s hf
      simp only [Bool.false_eq_true, ite_false] at h
      exact next _ _ [] (readE_keep g hg hs false s).good hx h
    | write i v nx =>
      rw [go] at hx ⊢
      exact next _ _ [] (wr_keep g hs (tracksTop g st) i v).good hx (same (wr_rk g _ st i v).frs)
    | assign d v nx =>
      rw [go] at hx ⊢
      exact next _ _ [] (asgE_keep g hg hs d v).good hx (same (asgE_rk g d v st).frs)
    | signal nx =>
      rw [go] at hx ⊢
      exact next _ _ [] (setRq_keep g hs).good hx (same (setRq_rk st).frs)
    | tracking k =>
      rw [go] at hx ⊢
      exact next _ _ [] hs hx (same rfl)
    | spawn t nx =>
      rw [go] at hx ⊢
      have p1 := (go_post g hg n (.spawn t) hs).1
      by_cases hx1 : (go g n (.spawn t) st).exc = true
      · simp only [hx1, ↓reduceIte] at hx
        rw [(abruptRun_ok g hg p1.good).2] at hx; cases hx
      · simp only [hx1, Bool.false_eq_true, ↓reduceIte] at hx ⊢
        exact next _ _ [] p1.good hx (same (spawn_keeps_reads g hg hs n t (by simpa using hx1)))
    | flush nx =>
      rw [go] at hx ⊢
      have p1 := (go_post g hg n .flush hs).1
      by_cases hx1 : (go g n .flush st).exc = true
      · simp only [hx1, ↓reduceIte] at hx
        rw [(abruptRun_ok g hg p1.good).2] at hx; cases hx
      · simp only [hx1, Bool.false_eq_true, ↓reduceIte] at hx ⊢
        exact next _ _ [] p1.good hx (same (flush_keeps_reads g hg hs n (by simpa using hx1)))

omit hg in
/-- Step 7.b of sec-updatereaction: the dependencies are the reads of the run record. -/
theorem commitRun_deps (td : Option (List (Nat × V))) {s : MS V X R} {f : Fr V X} {fs : List (Fr V X)}
    (h : s.stk = f :: fs) {r : ER V X} (hr : (commitRun g td s).effs f.e = some r) (hd : r.dead = false) :
    r.deps = f.acc := by
  unfold commitRun at hr
  simp only [h] at hr
  cases h0 : s.effs f.e with
  | none => simp only [h0] at hr; cases hr
  | some r0 =>
    simp only [h0] at hr
    by_cases hd0 : r0.dead = true
    · exfalso
      simp only [hd0, ↓reduceIte] at hr
      split at hr
      · rw [wrList_effs] at hr; simp only [h0, Option.some.injEq] at hr; subst hr; rw [hd0] at hd; cases hd
      · simp only [h0, Option.some.injEq] at hr; subst hr; rw [hd0] at hd; cases hd
    · rw [ite_eq_right hd0] at hr
      split at hr
      · unfold schedule at hr
        split at hr <;> (simp only [oset, ite_true, Option.some.injEq] at hr; subst hr; rfl)
      · simp only [oset, ite_true, Option.some.injEq] at hr; subst hr; rfl

/-- **The dependencies of an effect are the signals that its own function read outside `untrack`**
  (reactivity.get.dynamic, reactivity.get.dedupe), each once, in the order of the first reads, whatever
  the function does between the reads: it may create effects that run at once, call `flushSync()`, write and
  assign, and the runs nested in it, at any depth, add nothing. `e` is the effect that starts to run in `u`
  (`startRun`), and it was not destroyed when the run ended normally. -/
theorem ext_run_reads (n e : Nat) (p : EP V X) {u : MS V X R} (hs : XM.Good g (startRun g e u))
    (he : (u.effs e).isSome = true) (hx : (go g n (.exec p) (startRun g e u)).exc = false) {r : ER V X}
    (hr : (go g n (.exec p) (startRun g e u)).effs e = some r) (hd : r.dead = false) :
    sigs r.deps = firsts (trailE g n p (startRun g e u)) ∧ (sigs r.deps).Nodup := by
  have h0 := startRun_frs g (st := u) he
  have hstk : ∃ f fs, (startRun g e u).stk = f :: fs ∧ f.e = e ∧ f.acc = [] := by
    unfold frs at h0
    cases h' : (startRun g e u).stk with
    | nil => rw [h'] at h0; cases h0
    | cons f fs =>
      rw [h'] at h0
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h0
      exact ⟨f, fs, rfl, h0.1.1, h0.1.2⟩
  obtain ⟨f, fs, h1, h2, h3⟩ := hstk
  obtain ⟨td, s, f', fs', a, b, c, d⟩ := exec_trail g hg n p _ hs hx f fs h1
  rw [a, ← h2, ← c] at hr
  have h4 := commitRun_deps g td b hr hd
  have h5 : sigs r.deps = firsts (trailE g n p (startRun g e u)) := by
    rw [h4, d, h3]; rfl
  exact ⟨h5, by rw [h5]; exact nodup_firsts _⟩

/-! ### Writes -/

omit hg in
/-- A derived that depends on a source that changed is no longer up to date. -/
theorem reach_stale {d : DS V X R} {x : XGraph V X R} (hi : XM.Inv x d) (i : Nat) (v : V)
    (hv : x.srcEquals i v (d.sval i) = false) : ∀ s, XM.fresh d s → reachB d (.src i) s = true →
      (∀ j, s = .der j → ¬ XM.fresh (setS x i v d) (.der j))
  | .src _, _, _ => fun j hj => by cases hj
  | .der j, hf, hr => by
    intro j' hj'; cases hj'
    have hset : setS x i v d = { d with sval := fset d.sval i v, sver := fset d.sver i (d.wv + 1), wv := d.wv + 1 } := by
      unfold setS; rw [ite_eq_right (by simp [hv])]
    intro hf'
    rw [XM.fresh_der] at hf hf'
    obtain ⟨_, _, h3⟩ := hf
    obtain ⟨_, _, h3'⟩ := hf'
    rw [reachB] at hr
    simp only [reduceCtorEq, decide_false, Bool.false_or, List.any_eq_true] at hr
    obtain ⟨dp, hdp, hr⟩ := hr
    have h4 := h3 dp hdp
    have h4' := h3' dp (by rw [hset]; exact hdp)
    cases hs : dp.sig with
    | src i' =>
      rw [hs] at hr h4 h4'
      have hii : i' = i := by simpa using hr
      subst hii
      have e1 : d.sver i' = dp.ver := h4.1
      have e2 : (setS x i' v d).sver i' = dp.ver := h4'.1
      rw [hset] at e2
      simp only [fset_same] at e2
      have := hi.sverLe i'
      omega
    | der m =>
      rw [hs] at hr h4 h4'
      obtain ⟨hmj, hfm⟩ := h4.2 m rfl
      obtain ⟨_, hfm'⟩ := h4'.2 m rfl
      simp only [hmj, dite_true] at hr
      exact reach_stale hi i v hv (.der m) hfm hr m rfl hfm'
termination_by s => sigRank s
decreasing_by all_goals simp [sigRank]; omega

omit hg in
theorem mem_foldl_schedule (l : List Nat) : ∀ (st : MS V X R) (e : Nat),
    e ∈ (l.foldl schedule st).sched ↔ e ∈ st.sched ∨ e ∈ l := by
  induction l with
  | nil => intro st e; simp
  | cons a l ih =>
    intro st e
    rw [List.foldl_cons, ih, List.mem_cons]
    have : e ∈ (schedule st a).sched ↔ e ∈ st.sched ∨ e = a := by
      unfold schedule
      split
      · rename_i h
        constructor
        · exact Or.inl
        · rintro (h1 | h1)
          · exact h1
          · rw [h1]; exact h
      · simp
    rw [this, or_assoc]

omit hg in
/-- The dependencies of effect `e` lead to the source `i`: it is one of them, or a derived among them
  depends on it (sec-markreactions). -/
def UsesX (st : MS V X R) (i e : Nat) : Prop :=
  ∃ r, st.effs e = some r ∧ ∃ d ∈ r.deps, reachB st.d (.src i) d.sig = true

/-- **A write invalidates exactly the effects that depend on the source** (reactivity.get.tracks), on the
  extended machine. A write by the program, or by the function of the run in progress (`inRun`), changes
  source `i`; `e` is an effect that exists, does not run, and whose dependencies were up to date. If its
  dependencies lead to `i` (`UsesX`), it is dirty after the write and scheduled in the current batch;
  otherwise it stays up to date, and it is scheduled only if it was. -/
theorem ext_write_tracks {st : MS V X R} (hs : XM.Good g st) (hsv : g.server = false) (inRun : Bool) (i : Nat) (v : V)
    (hv : g.x.srcEquals i v (st.d.sval i) = false) {e : Nat} (hl : st.live e = true) (hrun : st.running e = false)
    (hclean : st.dirtyB e = false) :
    (UsesX st i e → (wr g inRun st i v).dirtyB e = true ∧ e ∈ (wr g inRun st i v).sched) ∧
    (¬ UsesX st i e → (wr g inRun st i v).dirtyB e = false ∧ (e ∈ (wr g inRun st i v).sched ↔ e ∈ st.sched)) := by
  obtain ⟨r, hr, hd⟩ := live_some hl
  have hn : e < st.next := hs.2.1 e (by rw [hr]; rfl)
  have hc := (dirtyB_false_iff hr).mp hclean
  have hi := (dreach_inv g.x hg hs.1).1
  -- the state after the write
  have hsh : (wr g inRun st i v).effs = st.effs ∧ (wr g inRun st i v).d = setS g.x i v st.d ∧
      (e ∈ (wr g inRun st i v).sched ↔ e ∈ st.sched ∨ (e ∈ affected st (.src i))) := by
    have key : ∀ (S : MS V X R), S.effs = st.effs → S.next = st.next → S.d = setS g.x i v st.d → S.stk = st.stk →
        S.sched = st.sched →
        (if inRun = true then addWrite (markRun S (.src i)) i else markAll S (.src i)).effs = st.effs ∧
        (if inRun = true then addWrite (markRun S (.src i)) i else markAll S (.src i)).d = setS g.x i v st.d ∧
        (e ∈ (if inRun = true then addWrite (markRun S (.src i)) i else markAll S (.src i)).sched ↔
          e ∈ st.sched ∨ e ∈ affected st (.src i)) := by
      intro S e1 e2 e3 e4 e5
      have haf : affected S (.src i) = affected st (.src i) := by
        have : ∀ s, reachB (setS g.x i v st.d) (.src i) s = reachB st.d (.src i) s :=
          reachB_congr (st := st.d) (by unfold setS; split <;> rfl) _
        unfold affected
        rw [e1, e2, e3]
        simp only [this]
      split
      · have hadd : ∀ (T : MS V X R), (addWrite T i).effs = T.effs ∧ (addWrite T i).d = T.d ∧
            (addWrite T i).sched = T.sched := by
          intro T; unfold addWrite; split <;> exact ⟨rfl, rfl, rfl⟩
        obtain ⟨a1, a2, a3⟩ := hadd (markRun S (.src i))
        obtain ⟨l', h1, _⟩ := markRun_eq S (.src i)
        refine ⟨a1.trans (by rw [h1]; exact e1), a2.trans (by rw [h1]; exact e3), ?_⟩
        rw [a3]
        unfold markRun
        rw [mem_foldl_schedule, List.mem_filter, haf, e5]
        have htop : topEff S ≠ some e := by
          unfold topEff
          unfold MS.running at hrun
          rw [e4]
          cases hstk : st.stk with
          | nil => simp
          | cons f fs => rw [hstk] at hrun; simp at hrun; simp [hrun.1]
        simp [htop]
      · obtain ⟨l', h1, _⟩ := markAll_eq S (.src i)
        refine ⟨by rw [h1]; exact e1, by rw [h1]; exact e3, ?_⟩
        unfold markAll
        rw [mem_foldl_schedule, haf, e5]
    obtain ⟨b, hb, _⟩ := ensureBatch_eq st
    unfold wr
    rw [ite_eq_right (by simp [hv]), ite_eq_right (by simp [hsv])]
    dsimp only
    rw [hb]
    exact key _ rfl rfl rfl rfl rfl
  obtain ⟨h1, h2, h3⟩ := hsh
  have haff : e ∈ affected st (.src i) ↔ UsesX st i e := by
    constructor
    · intro h
      unfold affected at h
      have := (List.mem_filter.mp h).2
      rw [hr] at this
      simp only [hd, Bool.not_false, Bool.true_and, List.any_eq_true] at this
      exact ⟨r, hr, this⟩
    · rintro ⟨r', hr', dp, hdp, hre⟩
      rw [hr] at hr'; cases hr'
      exact mem_affected hr hn hd hdp hre
  refine ⟨fun hu => ⟨?_, h3.mpr (Or.inr (haff.mpr hu))⟩, fun hu => ⟨?_, ?_⟩⟩
  · obtain ⟨r', hr', dp, hdp, hre⟩ := hu
    rw [hr] at hr'; cases hr'
    cases hb : (wr g inRun st i v).dirtyB e
    · exfalso
      have hc' := (dirtyB_false_iff (h1 ▸ hr)).mp hb
      obtain ⟨c1, c2⟩ := hc.2.2 dp hdp
      obtain ⟨c1', c2'⟩ := hc'.2.2 dp hdp
      rw [h2] at c1' c2'
      cases hsg : dp.sig with
      | src i' =>
        rw [hsg] at hre c1 c1'
        have hii : i' = i := by rw [reachB] at hre; simpa using hre
        subst hii
        have hset : (setS g.x i' v st.d).sver i' = st.d.wv + 1 := by
          unfold setS; rw [ite_eq_right (by simp [hv])]; simp
        have e1 : st.d.sver i' = dp.ver := c1
        have e2 : (setS g.x i' v st.d).sver i' = dp.ver := c1'
        rw [hset] at e2
        have := hi.sverLe i'
        omega
      | der j =>
        rw [hsg] at hre c2 c2'
        exact reach_stale hi i v hv (.der j) c2 hre j rfl c2'
    · rfl
  · cases hb : (wr g inRun st i v).dirtyB e
    · rfl
    · exfalso
      obtain ⟨f1, f2, f3⟩ := setS_fields g i v st.d
      rcases dirty_change (.src i) h1 (by rw [h2]; exact f1) (fun i' hi' => by rw [h2]; exact f2 i' hi')
        (fun m _ => by rw [h2]; exact f3 m) e hb with h | ⟨r', hr', dp, hdp, hre⟩
      · rw [hclean] at h; cases h
      · exact hu ⟨r', hr', dp, hdp, hre⟩
  · rw [h3, haff]
    exact ⟨fun h => h.resolve_right hu, Or.inl⟩

end SvelteReactivity.Pkg07Reactivity06
