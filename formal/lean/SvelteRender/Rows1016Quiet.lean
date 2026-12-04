/-
  Annex D.6 (SvelteRender), rows 10, 14, 15 and 16 of the coverage table
  (sec-annex-d-render-rows-1016-quiet): the operations of the reactivity machine of Annex D.1 other
  than SuspendOwnedEffects, ResumeOwnedEffects and CreateEffect of a top-level effect keep the
  instance tree settled.

  `SvelteRender/LinkDestroy.lean` proves the lifetime of the instance tree on the machine of Annex
  D.1 for the states reached from the mount by DestroyEffect only, from the hypothesis `Settled`
  (every effect of the tree that exists holds the teardown of its run, step 8 of sec-runeffect).
  This file proves that `Settled`, with the facts about the machine that keep it, is an invariant
  of every state reached from the state after the first flush of a mount by any sequence of the
  operations of the machine that apply to the effects of an instance tree: Set (sec-set,
  sec-internalset, sec-markreactions), Get outside any reaction (sec-get), a flush with any round
  limit (sec-flush; from such a state every flush completes at once, `quiet_flush`, so its other
  outcomes do not occur), DestroyEffect of the root, of
  an effect or of a branch effect of the tree (sec-destroyeffect: `unmount`, step 4 of
  sec-updatebranchslot), PauseEffect (sec-pauseeffect steps 1 and 2) and ResumeEffect
  (sec-resumeeffect). So the lifetime theorem holds for every interleaving of these operations
  (`machine_ops_lifetime`), and the operations other than DestroyEffect run no callback and no
  teardown (`machine_ops_silent`).

  All of this is on the graph `graphOf` of sec-annex-d-render-link, whose effect functions read no
  signal. That is an assumption of the encoding, not a requirement: it holds for `onMount`
  (lifecycle.onmount.untracked) but not for an `$effect` that reads state, which Set makes run
  again. On `graphOf`, Set, Get and a flush cannot touch the effects of the tree, so
  `machine_ops_silent` and the cases Set, Get and flush of `quiet_op` follow from the encoding.
  `SvelteRender/Rows1016Deps.lean` drops the assumption: on a graph whose user effects read
  signals, every effect that exists and has run holds the teardown of its last run in every state
  reached from the initial state (`tree_ranTd`).

  SuspendOwnedEffects (sec-suspendownedeffects) applies only to the effects owned by a derived,
  and the effects of an instance tree are not owned by a derived, so `QOp` has no suspension. The
  machine of Annex D.1 lets any effect be suspended; `suspend_unsettles` records what happens then:
  the teardown is called once, and `Settled` fails only because D.1 represents the teardown that
  does nothing of step 1.d by null (an artefact of that encoding).
  ResumeOwnedEffects applies only to suspended effects. CreateEffect of a top-level effect
  (`createTop`) applies to the root effect only after `unmount`, and is a new mount.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-rows-1016-quiet).
-/
import SvelteRender.LinkDestroy
import SvelteReactivity.TraceProofs

namespace SvelteRender.Link

open SvelteRender.Comp
open SvelteReactivity (St Event fset fset_ne fset_same)

set_option linter.unusedSectionVars false

variable {K V : Type} {M : Type} [Inhabited M] [DecidableEq M]

/-! ## Frames of the operations -/

/-- The fields of a state of the machine that decide whether a flush runs anything
    (sec-processbatch, sec-flushbatch): the scheduled effects, whether a batch is being traversed
    again, whether an exception propagates, the [[Deps]] and the [[Status]] of the effects. -/
structure Fr (a b : St M) : Prop where
  sched : b.sched = a.sched
  mid : b.mid = a.mid
  exc : b.exc = a.exc
  deps : b.effDeps = a.effDeps
  status : b.effStatus = a.effStatus

theorem Fr.refl (a : St M) : Fr a a := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Fr.trans {a b c : St M} (h₁ : Fr a b) (h₂ : Fr b c) : Fr a c :=
  ⟨h₂.sched.trans h₁.sched, h₂.mid.trans h₁.mid, h₂.exc.trans h₁.exc, h₂.deps.trans h₁.deps,
    h₂.status.trans h₁.status⟩

section
variable (rs : List Row)

local notation "G" => (graphOf rs : SvelteReactivity.Graph M)

/-- The teardown that an effect of the graph holds is the one that its run returned (TdOK of
    Annex D.1), which is the teardown that reads and writes nothing (sec-runteardown). -/
theorem tdok_done {st : St M} (h : SvelteReactivity.TdOK G st) {e : Nat}
    {p : SvelteReactivity.Eff M} (hp : st.td e = some p) : p = .done := by
  obtain ⟨acc, hacc⟩ := h e p hp
  simp only [graphOf] at hacc
  split at hacc
  · cases hacc; rfl
  · cases hacc

/-- RunTeardown (sec-runteardown) of an effect of the graph changes only its [[Teardown]] and the
    events. -/
theorem runTeardown_frame (d : Bool) (e : Nat) (st : St M) (h : SvelteReactivity.TdOK G st) :
    Fr st (SvelteReactivity.runTeardown G d e st) ∧
      SvelteReactivity.TdOK G (SvelteReactivity.runTeardown G d e st) ∧
      (SvelteReactivity.runTeardown G d e st).dead = st.dead := by
  unfold SvelteReactivity.runTeardown
  split
  · exact ⟨Fr.refl st, h, rfl⟩
  · rename_i p hp
    rw [tdok_done rs h hp]
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun x q hq => ?_, rfl⟩
    simp only [SvelteReactivity.runTd] at hq
    by_cases hx : x = e
    · subst hx; simp at hq
    · rw [fset_ne _ _ hx] at hq; exact h x q hq

/-- DestroyEffect (sec-destroyeffect) of an effect of the graph keeps the fields of `Fr` and the
    teardowns held to those that runs returned. -/
theorem destroy_frame : ∀ (n e : Nat) (st : St M), (G).nEff - e = n → SvelteReactivity.TdOK G st →
    Fr st (SvelteReactivity.destroy G e st) ∧ SvelteReactivity.TdOK G (SvelteReactivity.destroy G e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn hok
  rw [SvelteReactivity.destroy_eq]
  have hk : Fr st (SvelteReactivity.destroyKids G (fun c => decide ((G).kind c ≠ .root)) e st) ∧
      SvelteReactivity.TdOK G (SvelteReactivity.destroyKids G (fun c => decide ((G).kind c ≠ .root)) e st) := by
    unfold SvelteReactivity.destroyKids
    exact SvelteReactivity.foldl_induct (I := fun (a : St M) => Fr st a ∧ SvelteReactivity.TdOK G a) _ _
      ⟨Fr.refl st, hok⟩ (by
      intro b c hc hb
      dsimp only
      split
      · have := (SvelteReactivity.mem_children G).mp hc
        obtain ⟨h1, h2⟩ := ih ((G).nEff - c) (by omega) c b rfl hb.2
        exact ⟨hb.1.trans h1, h2⟩
      · exact hb)
  obtain ⟨hk1, hk2⟩ := hk
  unfold SvelteReactivity.destroyTail
  generalize SvelteReactivity.destroyKids G (fun c => decide ((G).kind c ≠ .root)) e st = a at hk1 hk2
  have hok2 : SvelteReactivity.TdOK G
      ({ a with ds := SvelteReactivity.linkEff G e (SvelteReactivity.sigs (a.effDeps e)) [] a.ds,
                dead := fset a.dead e true } : St M) := fun x p hp => hk2 x p hp
  obtain ⟨f1, f2, _⟩ := runTeardown_frame rs true e _ hok2
  have f1' : Fr a (SvelteReactivity.runTeardown G true e
      ({ a with ds := SvelteReactivity.linkEff G e (SvelteReactivity.sigs (a.effDeps e)) [] a.ds,
                dead := fset a.dead e true } : St M)) :=
    ⟨f1.sched, f1.mid, f1.exc, f1.deps, f1.status⟩
  exact ⟨hk1.trans (f1'.trans ⟨rfl, rfl, rfl, rfl, rfl⟩), fun x p hp => f2 x p hp⟩

theorem destroyTop_frame (e : Nat) (st : St M) (hok : SvelteReactivity.TdOK G st) :
    Fr st (SvelteReactivity.destroyTop G e st) := by
  unfold SvelteReactivity.destroyTop
  split
  · exact Fr.refl st
  · exact (destroy_frame rs _ e st rfl hok).1

/-- PauseEffect (sec-pauseeffect, steps 1 and 2) changes only [[Inert]] and the roots of paused
    subtrees. -/
theorem pause_shape (e : Nat) (st : St M) :
    ∃ P I : Nat → Bool, SvelteReactivity.pause G e st = { st with paused := P, inert := I } := by
  unfold SvelteReactivity.pause
  split
  · exact ⟨st.paused, st.inert, rfl⟩
  · obtain ⟨I, h1, _⟩ := SvelteReactivity.pauseRec_shape G _ e { st with paused := fset st.paused e true } rfl
    exact ⟨fset st.paused e true, I, h1⟩

/-- ResumeEffect (sec-resumeeffect) when every effect that exists is clean: it changes only
    [[Inert]] and the roots of paused subtrees, and schedules nothing (ScheduleEffect is called only
    for an effect that is not clean, step 2). -/
theorem resumeRec_shape (top : Nat) : ∀ (n e : Nat) (st : St M), (G).nEff - e = n →
    (∀ j, j < (G).nEff → st.dead j = false → st.effStatus j = .clean) →
    ∃ I : Nat → Bool, SvelteReactivity.resumeRec G top e st = { st with inert := I } := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn hc
  rw [SvelteReactivity.resumeRec_eq]
  split
  · exact ⟨st.inert, rfl⟩
  · have h0 : ∃ I : Nat → Bool,
        (if st.inert e = true then
          (if (({ st with inert := fset st.inert e false } : St M).effStatus e ≠ .clean ∧
              ({ st with inert := fset st.inert e false } : St M).dead e = false ∧ e < (G).nEff) then
            SvelteReactivity.scheduleEffect ({ st with inert := fset st.inert e false } : St M) e .maybeDirty
          else ({ st with inert := fset st.inert e false } : St M))
        else st) = { st with inert := I } := by
      split
      · split
        · rename_i hcond
          exact absurd (hc e hcond.2.2 hcond.2.1) hcond.1
        · exact ⟨_, rfl⟩
      · exact ⟨st.inert, rfl⟩
    obtain ⟨I0, h0⟩ := h0
    rw [h0]
    refine SvelteReactivity.foldl_induct (I := fun (a : St M) => ∃ I : Nat → Bool, a = { st with inert := I }) _ _
      ⟨I0, rfl⟩ ?_
    intro a c hcm ⟨I, ha⟩
    have := (SvelteReactivity.mem_children G).mp hcm
    subst ha
    obtain ⟨I', h1⟩ := ih ((G).nEff - c) (by omega) c { st with inert := I } rfl (fun j h1 h2 => hc j h1 h2)
    exact ⟨I', h1⟩

end

/-! ## Quiet states of the machine for an instance tree -/

section quiet
variable (effs : List (Comp.Eff K V))

local notation "G" => (graphOf (rows effs) : SvelteReactivity.Graph M)

/-- A state of the machine for the graph of an instance tree after its first flush and the
    operations of `QOp`: reachable (sec-reactivity-invariants), settled (every effect that exists
    holds the teardown of its run, step 8 of sec-runeffect), no exception propagating, no batch
    being traversed again, nothing scheduled (sec-scheduleeffect), no effect with a dependency
    (on `graphOf` no effect function reads a signal, an assumption of the encoding of
    sec-annex-d-render-link), and every effect that exists clean
    (sec-reactivity-effect-records). -/
structure Quiet (st : St M) : Prop where
  reach : SvelteReactivity.Reachable G st
  settled : Settled (M := M) effs st
  exc : st.exc = false
  mid : st.mid = false
  sched : st.sched = []
  deps : ∀ j, st.effDeps j = []
  clean : ∀ j, j < (rows effs).length → st.dead j = false → st.effStatus j = .clean

/-- The operations of the machine of Annex D.1 that apply to the effects of an instance tree from
    outside a flush: Set (sec-set), Get outside any reaction (sec-get), a flush with a round limit
    (sec-flush), DestroyEffect (sec-destroyeffect: `unmount`, step 4 of sec-updatebranchslot),
    PauseEffect (sec-pauseeffect) and ResumeEffect (sec-resumeeffect). -/
inductive QOp (M : Type) where
  | set (i : Nat) (v : M)
  | get (s : SvelteReactivity.Sig)
  | flush (n : Nat)
  | destroy (q : Nat)
  | pause (e : Nat)
  | resume (e : Nat)

/-- The state after an operation (sec-set, sec-get, sec-flush, sec-destroyeffect,
    sec-pauseeffect, sec-resumeeffect); a flush keeps the state it ends in, whatever its outcome
    (from a quiet state the outcome is always `.ok`, `quiet_flush`). -/
def QOp.run : QOp M → St M → St M
  | .set i v, st => SvelteReactivity.set G st i v
  | .get s, st => { st with ds := (SvelteReactivity.get G st.src s st.ds).1 }
  | .flush n, st => match SvelteReactivity.flush G n st with
    | .ok s => s
    | .depthExceeded s => s
    | .error s => s
  | .destroy q, st => SvelteReactivity.destroyTop G q st
  | .pause e, st => SvelteReactivity.pause G e st
  | .resume e, st => SvelteReactivity.resume G e st

/-- Whether an operation is DestroyEffect (sec-destroyeffect). -/
def QOp.isDestroy : QOp M → Bool
  | .destroy _ => true
  | _ => false

/-- DestroyEffect is applied to the nodes of the tree (`Node`: the root, an effect, or a branch
    effect, sec-annex-d-render-link). -/
def QOp.Ok : QOp M → Prop
  | .destroy q => ∃ s, Node effs q s
  | _ => True

theorem quiet_tdok {st : St M} (h : Quiet effs st) : SvelteReactivity.TdOK G st :=
  (SvelteReactivity.reachable_life G h.reach).2

/-- A flush from a quiet state completes at once (sec-flushbatch step 3: no batch has anything
    scheduled), and leaves the effects as they were. -/
theorem quiet_flush {st : St M} (h : Quiet effs st) (n : Nat) :
    SvelteReactivity.flush G n st =
      .ok { st with flushing := false, tview := st.prev, mid := false, exc := false, prev := fun _ => none } := by
  unfold SvelteReactivity.flush
  cases n with
  | zero =>
    simp only [SvelteReactivity.flushLoop, h.sched, true_and, ite_true]
  | succ n =>
    simp only [SvelteReactivity.flushLoop, h.sched, true_and, ite_true]

/-- Set (sec-set, sec-internalset, sec-markreactions) in a quiet state: no effect depends on the
    source, so MarkReactions schedules and marks no effect. -/
theorem quiet_set {st : St M} (h : Quiet effs st) (i : Nat) (v : M) :
    Fr st (SvelteReactivity.set G st i v) ∧ (SvelteReactivity.set G st i v).dead = st.dead ∧
      (SvelteReactivity.set G st i v).td = st.td ∧ (SvelteReactivity.set G st i v).ev = st.ev := by
  unfold SvelteReactivity.set
  split
  · exact ⟨Fr.refl st, rfl, rfl, rfl⟩
  · unfold SvelteReactivity.mark
    have ha : ∀ s e, SvelteReactivity.affEff ({ st with
        src := ⟨fset st.src.val i v, fset st.src.ver i (st.ds.wv + 1)⟩,
        ds := { st.ds with wv := st.ds.wv + 1 },
        prev := SvelteReactivity.recPrev st i, tview := SvelteReactivity.recView st i } : St M) s e = false := by
      intro s e; simp [SvelteReactivity.affEff, h.deps e]
    refine ⟨⟨?_, rfl, rfl, rfl, ?_⟩, rfl, rfl, rfl⟩
    · simp [ha]
    · funext e
      simp only [ha, SvelteReactivity.markStatus, Bool.false_eq_true, ite_false, ite_self]

/-- **Every operation keeps the state quiet** (sec-set, sec-get, sec-flush, sec-destroyeffect,
    sec-pauseeffect, sec-resumeeffect): from a quiet state, every operation of `QOp` whose
    DestroyEffect applies to a node of the tree leaves a quiet state, so the effects that exist
    keep the teardowns of their runs (`Settled`). The operations other than DestroyEffect keep
    [[Destroyed]], [[Teardown]] and the events as they were. -/
theorem quiet_op {st : St M} (h : Quiet effs st) (o : QOp M) (ho : o.Ok effs) :
    Quiet effs (o.run effs st) ∧
      (o.isDestroy = false → (o.run effs st).dead = st.dead ∧ (o.run effs st).td = st.td ∧
        (o.run effs st).ev = st.ev) := by
  cases o with
  | set i v =>
    obtain ⟨f, hd, ht, he⟩ := quiet_set effs h i v
    refine ⟨⟨.set i v h.reach, fun j hj hdj => ?_, f.exc.trans h.exc, f.mid.trans h.mid,
      f.sched.trans h.sched,
      fun j => by show (SvelteReactivity.set G st i v).effDeps j = []; rw [f.deps]; exact h.deps j,
      fun j hj hdj => by
        show (SvelteReactivity.set G st i v).effStatus j = .clean
        rw [f.status]; exact h.clean j hj (by rw [← hd]; exact hdj)⟩,
      fun _ => ⟨hd, ht, he⟩⟩
    show (SvelteReactivity.set G st i v).td j = _
    rw [ht]; exact h.settled j hj (by rw [← hd]; exact hdj)
  | get s =>
    exact ⟨⟨.get s h.reach, h.settled, h.exc, h.mid, h.sched, h.deps, h.clean⟩,
      fun _ => ⟨rfl, rfl, rfl⟩⟩
  | flush n =>
    have hf := quiet_flush effs h n
    have hr : QOp.run effs (.flush n) st =
        { st with flushing := false, tview := st.prev, mid := false, exc := false, prev := fun _ => none } := by
      simp only [QOp.run, hf]
    rw [hr]
    exact ⟨⟨.flushOk n h.reach hf, h.settled, rfl, rfl, h.sched, h.deps, h.clean⟩,
      fun _ => ⟨rfl, rfl, rfl⟩⟩
  | destroy q =>
    obtain ⟨s, hn⟩ := ho
    obtain ⟨hr, hS, _⟩ := machine_destroy effs h.reach h.settled hn
    have f := destroyTop_frame (rows effs) q st (quiet_tdok effs h)
    refine ⟨⟨hr, hS, f.exc.trans h.exc, f.mid.trans h.mid, f.sched.trans h.sched,
      fun j => by show (SvelteReactivity.destroyTop G q st).effDeps j = []; rw [f.deps]; exact h.deps j,
      fun j hj hdj => ?_⟩, fun hq => by cases hq⟩
    show (SvelteReactivity.destroyTop G q st).effStatus j = .clean
    rw [f.status]
    apply h.clean j hj
    -- a destroyed effect stays destroyed (sec-destroyeffect)
    cases hst : st.dead j with
    | false => rfl
    | true =>
      exfalso
      have g := destroyD effs h.reach h.settled hn
      rcases Nat.lt_or_ge j q with h1 | h1
      · have := (g.outside j (Or.inl h1)).1
        simp only [QOp.run] at hdj
        rw [this, hst] at hdj; cases hdj
      · rcases Nat.lt_or_ge j (q + s) with h2 | h2
        · have := (g.inside j h1 h2).1
          simp only [QOp.run] at hdj
          rw [this] at hdj; cases hdj
        · have := (g.outside j (Or.inr h2)).1
          simp only [QOp.run] at hdj
          rw [this, hst] at hdj; cases hdj
  | pause e =>
    obtain ⟨P, I, hp⟩ := pause_shape (rows effs) e st
    have hr : QOp.run effs (.pause e) st = { st with paused := P, inert := I } := hp
    rw [hr]
    exact ⟨⟨by rw [← hr]; exact .pause e h.reach, h.settled, h.exc, h.mid, h.sched, h.deps, h.clean⟩,
      fun _ => ⟨rfl, rfl, rfl⟩⟩
  | resume e =>
    obtain ⟨I, hp⟩ := resumeRec_shape (rows effs) e _ e { st with paused := fset st.paused e false } rfl
      (fun j hj hdj => h.clean j hj hdj)
    have hr : QOp.run effs (.resume e) st = { st with paused := fset st.paused e false, inert := I } := hp
    rw [hr]
    exact ⟨⟨by rw [← hr]; exact .resume e h.reach, h.settled, h.exc, h.mid, h.sched, h.deps, h.clean⟩,
      fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The events of one operation from a quiet state: the teardowns that it runs, followed by those
    still to run, are a permutation of those that were to run (reactivity.inv.teardown-once). -/
theorem quiet_op_ev {st : St M} (h : Quiet effs st) (o : QOp M) (ho : o.Ok effs) :
    ∃ evs, (o.run effs st).ev = st.ev ++ evs ∧
      (evs.filterMap (tdOfEv (rows effs) : Event → Option (Comp.Ev K V)) ++
        pend (K := K) (V := V) effs (o.run effs st)).Perm (pend (K := K) (V := V) effs st) := by
  cases hd : o.isDestroy with
  | false =>
    obtain ⟨h1, _, h3⟩ := (quiet_op effs h o ho).2 hd
    refine ⟨[], by rw [h3, List.append_nil], ?_⟩
    have : pend (K := K) (V := V) effs (o.run effs st) = pend (K := K) (V := V) effs st := by
      unfold pend
      apply fm_congr
      intro j _
      simp [liveTd, h1]
    rw [this]; simp
  | true =>
    cases o with
    | destroy q =>
      obtain ⟨s, hn⟩ := ho
      obtain ⟨_, _, g⟩ := machine_destroy effs h.reach h.settled hn
      obtain ⟨e₁, h1, h1'⟩ := g.ev
      exact ⟨e₁, h1, by rw [h1']; exact pend_perm effs g (node_le effs hn)⟩
    | _ => cases hd

/-- **Any sequence of operations keeps the state quiet** (sec-set, sec-get, sec-flush,
    sec-destroyeffect, sec-pauseeffect, sec-resumeeffect, reactivity.inv.teardown-once): from a
    quiet state, every sequence of operations of `QOp` leaves a quiet state (in particular a
    reachable settled state), and the teardowns that run, followed by those still to run, are a
    permutation of those that were to run. -/
theorem quiet_ops : ∀ (os : List (QOp M)) {st : St M}, Quiet effs st → (∀ o ∈ os, o.Ok effs) →
    let st' := os.foldl (fun a o => o.run effs a) st
    Quiet effs st' ∧ ∃ evs, st'.ev = st.ev ++ evs ∧
      (evs.filterMap (tdOfEv (rows effs) : Event → Option (Comp.Ev K V)) ++
        pend (K := K) (V := V) effs st').Perm (pend (K := K) (V := V) effs st)
  | [], st, h, _ => ⟨h, [], by simp, by simp⟩
  | o :: os, st, h, ho => by
    have ho0 : o.Ok effs := ho o (by simp)
    have hq1 := (quiet_op effs h o ho0).1
    obtain ⟨e₁, h1, h1'⟩ := quiet_op_ev effs h o ho0
    obtain ⟨hq2, evs, he, hp⟩ := quiet_ops os hq1 (fun x hx => ho x (by simp [hx]))
    refine ⟨hq2, e₁ ++ evs, ?_, ?_⟩
    · simp only [List.foldl_cons]; rw [he, h1, List.append_assoc]
    · simp only [List.foldl_cons]
      rw [List.filterMap_append, List.append_assoc]
      exact (hp.append_left _).trans h1'

end quiet

/-! ## From the mount -/

section comp
variable [DecidableEq K] {caller : List (Option (CMap K V))} {opt : Option (CMap K V)} {t : Tmpl K V}

theorem flushLoop_ok_sched (g : SvelteReactivity.Graph M) : ∀ (n : Nat) (st st' : St M),
    SvelteReactivity.flushLoop g n st = .ok st' → st'.sched = [] ∧ st'.mid = false
  | 0, st, st', h => by
    simp only [SvelteReactivity.flushLoop] at h
    split at h
    · rename_i hc; cases h; exact hc
    · cases h
  | n + 1, st, st', h => by
    simp only [SvelteReactivity.flushLoop] at h
    split at h
    · rename_i hc; cases h; exact hc
    · split at h
      · cases h
      · exact flushLoop_ok_sched g n _ st' h

theorem flush_ok_sched (g : SvelteReactivity.Graph M) (n : Nat) (st st' : St M)
    (h : SvelteReactivity.flush g n st = .ok st') : st'.sched = [] := by
  unfold SvelteReactivity.flush at h
  split at h
  · rename_i s hs; cases h; exact (flushLoop_ok_sched g n _ s hs).1
  · cases h
  · cases h

/-- **The state after the first flush of a mount is quiet** (sec-mount, sec-flush). -/
theorem quiet_mount (σ : Nat → Option Nat) (vals : Nat → M) (k : Nat) :
    ∃ st, SvelteReactivity.flush (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M)
        (k + 2) (SvelteReactivity.init (graphOf (rows (mount σ caller opt t).2)) vals) = .ok st ∧
      Mounted (mount σ caller opt t).2 st ∧ Quiet (M := M) (mount σ caller opt t).2 st := by
  obtain ⟨st, hf, hr, hM, _⟩ := machine_mount (M := M) (caller := caller) (opt := opt) (t := t) σ vals k
  exact ⟨st, hf, hM, ⟨hr, fun j hj _ => hM.td j hj, hM.exc, hM.mid, flush_ok_sched _ _ _ _ hf,
    hM.deps, fun j hj _ => (hM.live j hj).2.2⟩⟩

/-- **Settled in every state of the machine reached from a mount** (sec-mount, sec-flush, sec-set,
    sec-get, sec-destroyeffect, sec-pauseeffect, sec-resumeeffect): after `mount` and
    `flushSync()` on the machine of Annex D.1, on the graph `graphOf` whose effects read no signal,
    every sequence of Set, Get, flushes (with any round limit; each completes at once,
    `quiet_flush`), DestroyEffect of nodes of the tree, PauseEffect and ResumeEffect leaves a
    reachable state in which every effect of the tree that exists holds
    the teardown of its run, nothing is scheduled and every effect that exists is clean; every
    flush from such a state completes (`quiet_flush`). This is the hypothesis of `destroyD`,
    `machine_destroy` and `machine_destroys` (sec-annex-d-render-link), so they hold after any such
    sequence. -/
theorem machine_ops_settled (σ : Nat → Option Nat) (vals : Nat → M) (k : Nat) (os : List (QOp M))
    (ho : ∀ o ∈ os, o.Ok (mount σ caller opt t).2) :
    ∃ st, SvelteReactivity.flush (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M)
        (k + 2) (SvelteReactivity.init (graphOf (rows (mount σ caller opt t).2)) vals) = .ok st ∧
      let st' := os.foldl (fun a o => o.run (mount σ caller opt t).2 a) st
      SvelteReactivity.Reachable (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) st' ∧
      Settled (M := M) (mount σ caller opt t).2 st' ∧ Quiet (M := M) (mount σ caller opt t).2 st' := by
  obtain ⟨st, hf, _, hq⟩ := quiet_mount (M := M) (caller := caller) (opt := opt) (t := t) σ vals k
  refine ⟨st, hf, ?_⟩
  have := (quiet_ops (K := K) (V := V) (M := M) (mount σ caller opt t).2 os hq ho).1
  exact ⟨this.reach, this.settled, this⟩

/-- **Operations other than DestroyEffect run nothing on `graphOf`** (sec-markreactions,
    sec-flush): in every quiet state, Set, Get, a flush, PauseEffect and ResumeEffect record no
    event of the machine. This follows from the encoding: on `graphOf` no effect function reads a
    signal, so no effect of the tree depends on one. It holds for `onMount`
    (lifecycle.onmount.untracked), not for an `$effect` that reads state, which Set makes run
    again (`SvelteRender/Rows1016Deps.lean`). -/
theorem machine_ops_silent (effs : List (Comp.Eff K V)) {st : St M} (h : Quiet effs st) (o : QOp M)
    (hd : o.isDestroy = false) :
    (o.run effs st).ev = st.ev ∧ (o.run effs st).dead = st.dead ∧ (o.run effs st).td = st.td := by
  obtain ⟨h1, h2, h3⟩ := (quiet_op effs h o (by cases o <;> simp_all [QOp.isDestroy, QOp.Ok])).2 hd
  exact ⟨h3, h1, h2⟩

/-- **The lifetime of the instance tree under every operation of the machine** (sec-mount,
    sec-flush, sec-set, sec-destroyeffect, sec-pauseeffect, sec-resumeeffect,
    sec-updatebranchslot step 4, sec-unmount; lifecycle.ondestroy, lifecycle.onmount.cleanup,
    reactivity.inv.teardown-once): after `mount` and `flushSync()` on the machine of Annex D.1, any
    sequence of Set, Get, flushes, PauseEffect, ResumeEffect and DestroyEffect of effects and
    branches of the tree, followed by `unmount` (DestroyEffect of the root effect), leaves a
    reachable state in which no effect of the tree exists, and the teardowns that run are a
    permutation of those of the instance tree (`tdL (flushL _).2`): each runs exactly once. This
    extends `machine_lifetime` (DestroyEffect only) to every interleaving with the other
    operations. -/
theorem machine_ops_lifetime (σ : Nat → Option Nat) (vals : Nat → M) (k : Nat) (os : List (QOp M))
    (ho : ∀ o ∈ os, o.Ok (mount σ caller opt t).2) :
    ∃ st, SvelteReactivity.flush (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M)
        (k + 2) (SvelteReactivity.init (graphOf (rows (mount σ caller opt t).2)) vals) = .ok st ∧
      let st' := (os ++ [QOp.destroy 0]).foldl (fun (a : St M) (o : QOp M) => o.run (mount σ caller opt t).2 a) st
      SvelteReactivity.Reachable (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) st' ∧
      (∀ j, j < (rows (mount σ caller opt t).2).length → st'.dead j = true) ∧
      ∃ evs, st'.ev = st.ev ++ evs ∧
        (evs.filterMap (tdOfEv (rows (mount σ caller opt t).2) : Event → Option (Comp.Ev K V))).Perm
          (tdL (flushL (mount σ caller opt t).2).2) := by
  obtain ⟨st, hf, hM, hq⟩ := quiet_mount (M := M) (caller := caller) (opt := opt) (t := t) σ vals k
  refine ⟨st, hf, ?_⟩
  intro st'
  have hall : ∀ o ∈ os ++ [QOp.destroy 0], o.Ok (mount σ caller opt t).2 := by
    intro o hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ho o hx
    · exact ⟨_, .root⟩
  obtain ⟨hq', evs, he, hp⟩ := quiet_ops (K := K) (V := V) (M := M) (mount σ caller opt t).2 _ hq hall
  have hdead : ∀ j, j < (rows (mount σ caller opt t).2).length → st'.dead j = true := by
    intro j hj
    have hst' : st' = SvelteReactivity.destroyTop
        (graphOf (rows (mount σ caller opt t).2) : SvelteReactivity.Graph M) 0
        (os.foldl (fun a o => o.run (mount σ caller opt t).2 a) st) := by
      simp [st', List.foldl_append, QOp.run]
    have hq1 := (quiet_ops (K := K) (V := V) (M := M) (mount σ caller opt t).2 os hq ho).1
    have g := destroyD (K := K) (V := V) (mount σ caller opt t).2 hq1.reach hq1.settled .root
    rw [hst']
    exact (g.inside j (Nat.zero_le _) (by omega)).1
  refine ⟨hq'.reach, hdead, evs, he, ?_⟩
  rw [pend_dead _ st' hdead, List.append_nil, pend_mounted _ st hM, tdsOf_flushL] at hp
  exact hp

/-- **SuspendOwnedEffects and `Settled`** (sec-suspendownedeffects step 1): the machine of Annex
    D.1 lets any effect be suspended between flushes (an over-approximation of the effects owned by
    deriveds). In a mounted state, suspending a user effect of the tree that holds a teardown calls
    that teardown once (the event `.suspend`, step 1.b) and leaves the effect existing. Step 1.d
    gives it a teardown that does nothing; D.1 represents that function by null, so `Settled`,
    which compares [[Teardown]] with the teardown of the row, fails. This is an artefact of that
    encoding, not a second call of the teardown. `QOp` has no suspension because
    SuspendOwnedEffects applies only to effects owned by a derived, and the effects of an instance
    tree are not. -/
theorem suspend_unsettles (effs : List (Comp.Eff K V)) {st : St M} (hM : Mounted effs st) {j : Nat}
    (hj : j < (rows effs).length) (hu : (rowAt (rows effs) j).kind = .user)
    (htd : (rowAt (rows effs) j).td = true) :
    (SvelteReactivity.suspend (graphOf (rows effs)) j st).dead j = false ∧
      (SvelteReactivity.suspend (graphOf (rows effs)) j st).ev = st.ev ++ [.suspend j] ∧
      (SvelteReactivity.suspend (graphOf (rows effs)) j st).td j = none ∧
      ¬ Settled (M := M) effs (SvelteReactivity.suspend (graphOf (rows effs)) j st) := by
  have hd := (hM.live j hj).1
  have ht : st.td j = some .done := by rw [hM.td j hj]; simp [graphOf, htd]
  have hkids : SvelteReactivity.children (graphOf (rows effs) : SvelteReactivity.Graph M) j = [] :=
    leaf_rows effs j hu
  have hs : SvelteReactivity.suspend (graphOf (rows effs)) j st =
      SvelteReactivity.destroyKids (graphOf (rows effs)) (fun c => decide ((graphOf (rows effs) : SvelteReactivity.Graph M).kind c ≠ .root)) j
        { st with td := fset st.td j none, ev := st.ev ++ [.suspend j],
                  ds := SvelteReactivity.linkEff (graphOf (rows effs)) j (SvelteReactivity.sigs (st.effDeps j)) [] st.ds,
                  effDeps := fset st.effDeps j [],
                  susp := fset st.susp j true,
                  kidsGen := fset st.kidsGen j (st.kidsGen j + 1) } := by
    simp [SvelteReactivity.suspend, hd, ht, SvelteReactivity.runTd, graphOf]
  have hk : ∀ a : St M, SvelteReactivity.destroyKids (graphOf (rows effs)) (fun c => decide ((graphOf (rows effs) : SvelteReactivity.Graph M).kind c ≠ .root)) j a = a := by
    intro a; unfold SvelteReactivity.destroyKids; rw [hkids]; rfl
  rw [hs, hk]
  refine ⟨hd, rfl, by simp, fun hS => ?_⟩
  have := hS j hj hd
  simp [graphOf, htd] at this

end comp

end SvelteRender.Link
