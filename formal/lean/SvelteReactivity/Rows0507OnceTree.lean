/-
  Annex D.1, rows 05 and 07 of sec-annex-d-coverage (sec-annex-d-lean-rows-05-07-once): the
  run-once bound of reactivity.inv.termination ("If no effect writes a source, each effect runs at
  most once per flush") on the base machine (`Lifecycle.lean`), for every effect tree of that
  machine (fixed by the graph, sec-annex-d-lean-simplifications): effects
  that create effects (block, render, `pre`, branch and root effects that run when created, and
  `user` effects that are scheduled), DestroyEffectChildren, the branch children that a block
  effect keeps, error boundaries (an effect function may throw), teardowns, and flushes that
  complete, reach the round limit, or end with an exception that no boundary handles.

  An effect that a run of its parent destroys and creates again is a new effect of the
  specification (sec-createeffect), which the model numbers as the destroyed one; so the bound is
  stated on the events: between two runs of an effect in one flush, the effect is created again
  (`OnceEvents`). The once automaton (`onceRun`) accepts the events of a flush exactly when this
  holds (`onceRun_once`).

  The proof is an invariant of every state of the flush (`OInv`): every effect that has run in the
  flush since it was last created is destroyed or clean. Nothing in a flush that writes no source
  makes a clean effect not clean: MarkReactions is not called (no Set), ScheduleSelfInvalidation has
  no write to follow (step 7.c of sec-updatereaction), and step 7.d does not apply, since a run that
  changes no source leaves every dependency it recorded with the recorded version (`runEff_ns`,
  from the invariant `RunInv` of `RunProofs.lean`); a run that throws leaves the effect clean
  (step 8 of sec-updatereaction). An effect runs only when a visit finds it dirty (IsDirty,
  sec-isdirty) or when it has just been created (CreateEffect, step 5 of sec-createeffect).

  Clause references: reactivity.inv.termination, sec-flush, sec-flushbatch, sec-processbatch,
  sec-traverseeffecttree, sec-runusereffects, sec-runeffect, sec-updatereaction, sec-createeffect,
  sec-destroyeffect, sec-destroyeffectchildren, sec-runteardown, sec-handleerror,
  sec-invokeerrorboundary, sec-isdirty, sec-scheduleeffect.
-/
import SvelteReactivity.Theorems

namespace SvelteReactivity.Once

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Effect functions that write no source -/

/-- A function of an effect or a teardown that sets no source on any path (sec-set): it may read
  (sec-get), read inside `untrack` (sec-untrack) and throw (sec-reactivity-errors). This is the
  hypothesis "no effect writes a source" of reactivity.inv.termination; unlike `Eff.NoWrite`, it
  allows exceptions, so that error boundaries (sec-invokeerrorboundary) take part in the flush. -/
def NoSetE : Eff V → Prop
  | .done => True
  | .read _ k => ∀ v, NoSetE (k v)
  | .write _ _ _ => False
  | .readU _ k => ∀ v, NoSetE (k v)
  | .throw => True

/-- No effect function and no teardown of the graph sets a source (reactivity.inv.termination;
  the teardowns of sec-runteardown, step 8 of sec-runeffect). -/
def NoSets (g : Graph V) : Prop :=
  (∀ e, NoSetE (g.eff e)) ∧ ∀ e acc p, g.teardown e acc = some p → NoSetE p

/-- Every teardown that an effect holds sets no source ([[Teardown]], sec-runteardown). -/
def TdNS (st : St V) : Prop := ∀ e p, st.td e = some p → NoSetE p

/-! ### The once automaton -/

/-- The lifecycle events (`St.ev`) that are neither a creation (sec-createeffect) nor a run
  (sec-runeffect). -/
def quietEv : Event → Bool
  | .create _ => false
  | .run _ _ => false
  | _ => true

/-- One event of the once automaton (reactivity.inv.termination): `r e` tells whether effect `e`
  has run since it was last created (sec-createeffect), in the flush so far. A run of such an
  effect is rejected. -/
def onceStep (r : Nat → Bool) : Event → Option (Nat → Bool)
  | .create e => some (fset r e false)
  | .run e _ => if r e = true then none else some (fset r e true)
  | _ => some r

/-- The once automaton on a list of events (reactivity.inv.termination; `onceStep` for each event,
  sec-createeffect, sec-runeffect). -/
def onceRun (r : Nat → Bool) : List Event → Option (Nat → Bool)
  | [] => some r
  | x :: l => (onceStep r x).bind (fun r' => onceRun r' l)

/-- **The run-once property of a list of events** (reactivity.inv.termination: each effect runs at
  most once per flush): between two runs of an effect, the effect is created again
  (sec-createeffect), so the two runs are runs of two different effects of the specification. -/
def OnceEvents (L : List Event) : Prop :=
  ∀ (A B C : List Event) (e : Nat) (b b' : Bool),
    L = A ++ .run e b :: (B ++ .run e b' :: C) → Event.create e ∈ B

theorem onceRun_append (r : Nat → Bool) :
    ∀ (l1 l2 : List Event), onceRun r (l1 ++ l2) = (onceRun r l1).bind (fun r' => onceRun r' l2)
  | [], _ => rfl
  | x :: l1, l2 => by
    show (onceStep r x).bind (fun r' => onceRun r' (l1 ++ l2)) =
      ((onceStep r x).bind (fun r' => onceRun r' l1)).bind (fun r' => onceRun r' l2)
    cases onceStep r x with
    | none => rfl
    | some r' => exact onceRun_append r' l1 l2

theorem onceRun_quiet (r : Nat → Bool) :
    ∀ (l : List Event), (∀ x ∈ l, quietEv x = true) → onceRun r l = some r
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x (List.mem_cons_self ..)
    have hs : onceStep r x = some r := by
      cases x <;> simp_all [quietEv, onceStep]
    show (onceStep r x).bind (fun r' => onceRun r' l) = some r
    rw [hs]
    exact onceRun_quiet r l (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- An effect that has run since its last creation runs again only after it is created again. -/
theorem onceRun_rerun (e : Nat) (b' : Bool) (C : List Event) :
    ∀ (B : List Event) (r : Nat → Bool), r e = true →
      (onceRun r (B ++ .run e b' :: C)).isSome = true → Event.create e ∈ B
  | [], r, hr, h => by
    simp [onceRun, onceStep, hr] at h
  | x :: B, r, hr, h => by
    by_cases hx : x = .create e
    · subst hx; exact List.mem_cons_self ..
    refine List.mem_cons_of_mem _ ?_
    change ((onceStep r x).bind (fun r' => onceRun r' (B ++ .run e b' :: C))).isSome = true at h
    cases hs : onceStep r x with
    | none => rw [hs] at h; simp at h
    | some r' =>
      rw [hs] at h
      have hr' : r' e = true := by
        cases x with
        | create c =>
          simp only [onceStep, Option.some.injEq] at hs; subst hs
          have : e ≠ c := fun h' => hx (by rw [h'])
          rw [fset_ne _ _ this]; exact hr
        | run c bc =>
          simp only [onceStep] at hs
          split at hs
          · cases hs
          · rename_i hrc
            simp only [Option.some.injEq] at hs; subst hs
            by_cases hec : e = c
            · subst hec; exact absurd hr hrc
            · rw [fset_ne _ _ hec]; exact hr
        | teardown _ _ => simp only [onceStep, Option.some.injEq] at hs; subst hs; exact hr
        | destroy _ => simp only [onceStep, Option.some.injEq] at hs; subst hs; exact hr
        | suspend _ => simp only [onceStep, Option.some.injEq] at hs; subst hs; exact hr
      exact onceRun_rerun e b' C B r' hr' h

/-- **The once automaton decides the run-once property**: if it accepts the events of a flush,
  between two runs of an effect the effect is created again. -/
theorem onceRun_once (L : List Event) (r : Nat → Bool) (r' : Nat → Bool)
    (h : onceRun r L = some r') : OnceEvents L := by
  intro A B C e b b' hL
  subst hL
  rw [onceRun_append] at h
  cases hA : onceRun r A with
  | none => rw [hA] at h; cases h
  | some ra =>
    rw [hA] at h
    change ((onceStep ra (.run e b)).bind (fun r' => onceRun r' (B ++ .run e b' :: C))) = some r' at h
    simp only [onceStep] at h
    split at h
    · cases h
    · simp only [Option.bind_some] at h
      exact onceRun_rerun e b' C B (fset ra e true) (by simp) (by rw [h]; rfl)

/-! ### The frame of the deriveds -/

/-- The frame of the deriveds of a step that sets no source (reactivity.derived.memo,
  reactivity.derived.glitch-free): a derived that is up to date (`OK`, its value with the
  recorded versions of its dependencies current) keeps its value, version, dependencies and run
  count; the run count of a derived grows by at most one, and a derived whose function ran is up
  to date afterwards. -/
structure DFr (σ : Src V) (ds ds' : DSt V) : Prop where
  ok : ∀ x, OK σ ds x → Keep ds ds' x
  runs : ∀ x, ds.runs x ≤ ds'.runs x ∧ ds'.runs x ≤ ds.runs x + 1 ∧
    (ds'.runs x ≠ ds.runs x → OK σ ds' x)

theorem DFr.refl (σ : Src V) (ds : DSt V) : DFr σ ds ds :=
  ⟨fun _ _ => Keep.refl _ _, fun _ => ⟨Nat.le_refl _, Nat.le_succ _, fun h => absurd rfl h⟩⟩

theorem DFr.trans {σ : Src V} {ds₁ ds₂ ds₃ : DSt V} (h₁ : DFr σ ds₁ ds₂) (h₂ : DFr σ ds₂ ds₃) :
    DFr σ ds₁ ds₃ := by
  refine ⟨fun x hx => (h₁.ok x hx).trans (h₂.ok x (OK.keep h₁.ok hx)), fun x => ?_⟩
  obtain ⟨a1, b1, c1⟩ := h₁.runs x
  obtain ⟨a2, b2, c2⟩ := h₂.runs x
  refine ⟨Nat.le_trans a1 a2, ?_, fun hne => ?_⟩
  · by_cases h12 : ds₂.runs x = ds₁.runs x
    · omega
    · have := (h₂.ok x (c1 h12)).2.2.2; omega
  · by_cases h23 : ds₃.runs x = ds₂.runs x
    · have h12 : ds₂.runs x ≠ ds₁.runs x := by omega
      exact OK.keep h₂.ok (c1 h12)
    · exact c2 h23

theorem DFr.of_keep {σ : Src V} {ds ds' : DSt V} (h : ∀ x, Keep ds ds' x) : DFr σ ds ds' :=
  ⟨fun x _ => h x, fun x => by
    have := (h x).2.2.2
    exact ⟨by omega, by omega, fun hne => absurd this hne⟩⟩

theorem DFr.of_frame {σ : Src V} {b : Nat} {ds ds' : DSt V} (h : Frame σ b ds ds') : DFr σ ds ds' :=
  ⟨h.ok, fun x => ⟨(h.runs x).1, (h.runs x).2.1, (h.runs x).2.2.1⟩⟩

/-- Step 4 of CommitDependencies for an effect (sec-commitdependencies), and the removal of a
  destroyed effect from the [[Reactions]] of its dependencies (step 3 of sec-destroyeffect): only
  [[Reactions]], [[Connected]] and statuses change (sec-removereaction, steps 2.a and 2.c). -/
theorem linkEff_keep (g : Graph V) (hrm : g.Std) (e : Nat) (old new : List Sig) (ds : DSt V) :
    ∀ x, Keep ds (linkEff g e old new ds) x := by
  unfold linkEff
  rw [hrm.1]
  obtain ⟨e1, _⟩ := addsEff_spec e old new ds
  generalize new.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds = ds1 at e1
  obtain ⟨B, hB⟩ := exists_bound old
  have hr := removesEff_spec e new B old ds1 hB
  generalize old.foldl (fun a s => if s ∈ new then a else removeR .spec [new] s (.eff e) a) ds1 = ds2 at hr
  intro x
  exact (e1 x).1.trans ⟨by rw [hr.val], by rw [hr.ver], by rw [hr.deps], by rw [hr.runs]⟩

/-! ### The invariant of a flush -/

/-- The invariant (reactivity.inv.termination): every effect that has run in the flush since it
  was last created is destroyed ([[Destroyed]], sec-destroyeffect) or clean ([[Status]],
  sec-reactivity-effect-records). -/
def OInv (st : St V) (r : Nat → Bool) : Prop :=
  ∀ e, r e = true → st.dead e = true ∨ st.effStatus e = .clean

/-- A step of the machine that sets no source (sec-set) and whose events the once automaton
  accepts, keeping the invariant. -/
def OStep (st st' : St V) : Prop :=
  st'.src = st.src ∧ DFr st.src st.ds st'.ds ∧
  ∀ r, OInv st r → ∃ L r', st'.ev = st.ev ++ L ∧ onceRun r L = some r' ∧ OInv st' r'

theorem OStep.refl (st : St V) : OStep st st :=
  ⟨rfl, DFr.refl _ _, fun r h => ⟨[], r, by simp, rfl, h⟩⟩

theorem OStep.trans {st₁ st₂ st₃ : St V} (h₁ : OStep st₁ st₂) (h₂ : OStep st₂ st₃) : OStep st₁ st₃ := by
  refine ⟨h₂.1.trans h₁.1, h₁.2.1.trans (by rw [← h₁.1]; exact h₂.2.1), fun r hr => ?_⟩
  obtain ⟨L1, r1, e1, o1, i1⟩ := h₁.2.2 r hr
  obtain ⟨L2, r2, e2, o2, i2⟩ := h₂.2.2 r1 i1
  exact ⟨L1 ++ L2, r2, by rw [e2, e1, List.append_assoc], by rw [onceRun_append, o1]; exact o2, i2⟩

theorem OStep.of_eq {st st' : St V} (h1 : st'.ev = st.ev) (h2 : st'.dead = st.dead)
    (h3 : st'.effStatus = st.effStatus) (h4 : st'.src = st.src) (h5 : st'.ds = st.ds) : OStep st st' :=
  ⟨h4, by rw [h5]; exact DFr.refl _ _, fun r h => ⟨[], r, by simp [h1], rfl, fun e he => by rw [h2, h3]; exact h e he⟩⟩

/-- A step that creates and runs no effect, never makes a clean effect not clean, and destroys
  but never creates (sec-runteardown, sec-destroyeffect, sec-isdirty, sec-invokeerrorboundary). -/
structure Quiet (st st' : St V) : Prop where
  clean : ∀ x, st.effStatus x = .clean → st'.effStatus x = .clean
  dead : ∀ x, st.dead x = true → st'.dead x = true
  ev : ∃ L, st'.ev = st.ev ++ L ∧ ∀ x ∈ L, quietEv x = true
  src : st'.src = st.src
  dfr : DFr st.src st.ds st'.ds

theorem Quiet.refl (st : St V) : Quiet st st :=
  ⟨fun _ h => h, fun _ h => h, ⟨[], by simp, fun _ h => by simp at h⟩, rfl, DFr.refl _ _⟩

theorem Quiet.trans {st₁ st₂ st₃ : St V} (h₁ : Quiet st₁ st₂) (h₂ : Quiet st₂ st₃) : Quiet st₁ st₃ := by
  obtain ⟨L1, e1, q1⟩ := h₁.ev
  obtain ⟨L2, e2, q2⟩ := h₂.ev
  exact ⟨fun x h => h₂.clean x (h₁.clean x h), fun x h => h₂.dead x (h₁.dead x h),
    ⟨L1 ++ L2, by rw [e2, e1, List.append_assoc], fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact q1 x hx
      · exact q2 x hx⟩, h₂.src.trans h₁.src, h₁.dfr.trans (by rw [← h₁.src]; exact h₂.dfr)⟩

theorem Quiet.of_eq {st st' : St V} (h1 : st'.ev = st.ev) (h2 : st'.dead = st.dead)
    (h3 : st'.effStatus = st.effStatus) (h4 : st'.src = st.src) (h5 : st'.ds = st.ds) : Quiet st st' :=
  ⟨fun x h => by rw [h3]; exact h, fun x h => by rw [h2]; exact h, ⟨[], by simp [h1], fun _ h => by simp at h⟩,
   h4, by rw [h5]; exact DFr.refl _ _⟩

theorem Quiet.ostep {st st' : St V} (h : Quiet st st') : OStep st st' := by
  refine ⟨h.src, h.dfr, fun r hr => ?_⟩
  obtain ⟨L, e1, q1⟩ := h.ev
  refine ⟨L, r, e1, onceRun_quiet r L q1, fun e he => ?_⟩
  rcases hr e he with h1 | h1
  · exact Or.inl (h.dead e h1)
  · exact Or.inr (h.clean e h1)

section
variable (g : Graph V)

/-! ### Teardowns and destruction -/

/-- A teardown that sets no source changes nothing (sec-runteardown; its reads record nothing,
  reactivity.get.teardown-untracked). -/
theorem runTd_ns : ∀ (p : Eff V) (st : St V), NoSetE p → runTd g p st = st
  | .done, _, _ => rfl
  | .read _ k, st, h => by simp only [runTd]; exact runTd_ns _ st (h _)
  | .readU _ k, st, h => by simp only [runTd]; exact runTd_ns _ st (h _)
  | .throw, _, _ => rfl
  | .write _ _ _, _, h => h.elim

theorem runTeardown_q (d : Bool) (e : Nat) (st : St V) (ht : TdNS st) :
    Quiet st (runTeardown g d e st) ∧ TdNS (runTeardown g d e st) := by
  unfold runTeardown
  split
  · exact ⟨Quiet.refl st, ht⟩
  · rename_i p hp
    rw [runTd_ns g p _ (ht e p hp)]
    refine ⟨⟨fun _ h => h, fun _ h => h, ⟨[.teardown e d], rfl, fun x hx => by
      simp at hx; subst hx; rfl⟩, rfl, DFr.refl _ _⟩, fun x q hq => ?_⟩
    by_cases hxe : x = e
    · subst hxe; simp at hq
    · simp only [fset_ne _ _ hxe] at hq; exact ht x q hq

theorem destroyTail_q (hrm : g.Std) (e : Nat) (st : St V) (ht : TdNS st) :
    Quiet st (destroyTail g e st) ∧ TdNS (destroyTail g e st) := by
  unfold destroyTail
  let st2 : St V := { st with ds := linkEff g e (sigs (st.effDeps e)) [] st.ds,
                              dead := fset st.dead e true }
  have q2 : Quiet st st2 := ⟨fun _ h => h, fun x h => by
    show fset st.dead e true x = true
    by_cases hxe : x = e
    · subst hxe; simp
    · rw [fset_ne _ _ hxe]; exact h, ⟨[], by simp [st2], fun _ h => by simp at h⟩, rfl,
    DFr.of_keep (linkEff_keep g hrm e _ _ st.ds)⟩
  obtain ⟨q3, t3⟩ := runTeardown_q g true e st2 ht
  refine ⟨q2.trans (q3.trans ⟨fun _ h => h, fun _ h => h, ⟨[.destroy e], rfl, fun x hx => by
    simp at hx; subst hx; rfl⟩, rfl, DFr.refl _ _⟩), t3⟩

theorem destroy_q (hrm : g.Std) : ∀ (n e : Nat) (st : St V), g.nEff - e = n → TdNS st →
    Quiet st (destroy g e st) ∧ TdNS (destroy g e st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn ht
  rw [destroy_eq]
  have hk : Quiet st (destroyKids g (fun c => decide (g.kind c ≠ .root)) e st) ∧
      TdNS (destroyKids g (fun c => decide (g.kind c ≠ .root)) e st) := by
    unfold destroyKids
    exact foldl_induct (I := fun (a : St V) => Quiet st a ∧ TdNS a) _ _ ⟨Quiet.refl st, ht⟩ (by
      intro b c hc hb
      dsimp only
      split
      · have := ((mem_children g).mp hc)
        obtain ⟨q, t⟩ := ih (g.nEff - c) (by omega) c b rfl hb.2
        exact ⟨hb.1.trans q, t⟩
      · exact hb)
  obtain ⟨q, t⟩ := destroyTail_q g hrm e _ hk.2
  exact ⟨hk.1.trans q, t⟩

theorem destroyKids_q (hrm : g.Std) (P : Nat → Bool) (e : Nat) (st : St V) (ht : TdNS st) :
    Quiet st (destroyKids g P e st) ∧ TdNS (destroyKids g P e st) := by
  unfold destroyKids
  exact foldl_induct (I := fun (a : St V) => Quiet st a ∧ TdNS a) _ _ ⟨Quiet.refl st, ht⟩ (by
    intro b c _ hb
    split
    · obtain ⟨q, t⟩ := destroy_q g hrm _ c b rfl hb.2
      exact ⟨hb.1.trans q, t⟩
    · exact hb)

/-! ### Error boundaries -/

theorem boundaryUp_q (hrm : g.Std) : ∀ (a : Nat) (st : St V), TdNS st →
    Quiet st (boundaryUp g a st) ∧ TdNS (boundaryUp g a st) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro st ht
  unfold boundaryUp
  split
  · split
    · obtain ⟨q, t⟩ := destroyKids_q g hrm (fun c => decide (g.kind c ≠ .root)) a
        { st with exc := false, kidsGen := fset st.kidsGen a (st.kidsGen a + 1) } ht
      exact ⟨(Quiet.of_eq (st := st)
        (st' := { st with exc := false, kidsGen := fset st.kidsGen a (st.kidsGen a + 1) })
        rfl rfl rfl rfl rfl).trans q, t⟩
    · exact ⟨Quiet.refl st, ht⟩
  · split
    · exact ⟨Quiet.refl st, ht⟩
    · split
      · split
        · exact ⟨Quiet.refl st, ht⟩
        · exact ih _ (by assumption) st ht
      · exact ⟨Quiet.refl st, ht⟩

theorem invokeBoundary_q (hrm : g.Std) (a : Nat) (st : St V) (ht : TdNS st) :
    Quiet st (invokeBoundary g a st) ∧ TdNS (invokeBoundary g a st) := by
  unfold invokeBoundary
  split
  · exact ⟨Quiet.of_eq rfl rfl rfl rfl rfl, ht⟩
  · exact boundaryUp_q g hrm a st ht

/-- HandleError (sec-handleerror) creates and runs nothing: it destroys effects (step 5.c of
  sec-createeffect, sec-invokeerrorboundary). -/
theorem handleError_q (hrm : g.Std) (e : Nat) (st : St V) (ht : TdNS st) :
    Quiet st (handleError g e st) ∧ TdNS (handleError g e st) := by
  unfold handleError
  split
  · obtain ⟨q1, t1⟩ := destroy_q g hrm _ e { st with exc := false } rfl ht
    have q0 : Quiet st { st with exc := false } := Quiet.of_eq rfl rfl rfl rfl rfl
    dsimp only
    split
    · exact ⟨q0.trans (q1.trans (Quiet.of_eq rfl rfl rfl rfl rfl)), t1⟩
    · rename_i p _
      obtain ⟨q2, t2⟩ := invokeBoundary_q g hrm p { destroy g e { st with exc := false } with exc := true } t1
      exact ⟨q0.trans (q1.trans ((Quiet.of_eq (st := destroy g e { st with exc := false })
        (st' := { destroy g e { st with exc := false } with exc := true }) rfl rfl rfl rfl rfl).trans q2)), t2⟩
  · exact invokeBoundary_q g hrm e st ht

/-! ### The run of an effect -/

/-- The run of the function of an effect that sets no source (step 6 of sec-updatereaction) keeps
  the invariant of the run with no changed source, writes nothing, and changes no status. -/
theorem execEff_ns (hgr : g.Acyclic) (hrm : g.Std) (e : Nat) (R : List Nat) :
    ∀ (p : Eff V) (acc : List (Dep V)) (ws : List Nat) (st : St V), NoSetE p →
    RunInv g e R [] st acc ws →
    RunInv g e R [] (execEff g e p acc ws st).1 (execEff g e p acc ws st).2.1
        (execEff g e p acc ws st).2.2 ∧
      (execEff g e p acc ws st).2.2 = ws ∧ (execEff g e p acc ws st).1.effStatus = st.effStatus ∧
      (execEff g e p acc ws st).1.src = st.src ∧ DFr st.src st.ds (execEff g e p acc ws st).1.ds
  | .done, acc, ws, st, _, h => ⟨h, rfl, rfl, rfl, DFr.refl _ _⟩
  | .throw, acc, ws, st, _, h =>
    ⟨⟨h.good, h.conn, h.sched, h.eff.of_eq' g rfl rfl rfl rfl rfl rfl rfl, h.acc, h.ws⟩, rfl, rfl, rfl,
      DFr.refl _ _⟩
  | .write _ _ _, _, _, _, hn, _ => hn.elim
  | .read s k, acc, ws, st, hn, h => by
    simp only [execEff]
    obtain ⟨g1, p1, ⟨b, f1, c1⟩, v1, o1⟩ :=
      getEff_ok g hgr hrm st.src [sigs acc ++ [s]] s st.ds h.good h.conn
    generalize getEff g st.src [sigs acc ++ [s]] s st.ds = r at g1 p1 f1 c1 v1 o1
    have hin : ∀ d ∈ acc, inRuns .spec [sigs acc ++ [s]] d.sig = true :=
      fun d hd => inRuns_head _ _ _ (List.mem_append_left _ (mem_sigs hd))
    have hacc := (h.acc.dop h.good g1 f1 c1 hin).addDep s r.2 v1
      (by cases s <;> simp [curVer, g1.srcVer, g1.derVer]) (fun j hj => ⟨(o1 j hj).2, (o1 j hj).1⟩)
    have h' : RunInv g e R [] { st with ds := r.1 } (SvelteReactivity.record acc s (curVer st.src r.1 s) r.2) ws :=
      ⟨g1, p1, h.sched, h.eff.dop (TopFrame.of_frame f1 c1), hacc, h.ws⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := execEff_ns hgr hrm e R (k r.2) _ ws _ (hn _) h'
    exact ⟨a1, a2, a3, a4, (DFr.of_frame f1).trans a5⟩
  | .readU s k, acc, ws, st, hn, h => by
    simp only [execEff]
    obtain ⟨g1, p1, ⟨b, f1, c1⟩⟩ := getU_ok g hgr hrm st.src [sigs acc] s st.ds h.good h.conn
    generalize getU g st.src [sigs acc] s st.ds = r at g1 p1 f1 c1
    have hin : ∀ d ∈ acc, inRuns .spec [sigs acc] d.sig = true :=
      fun d hd => inRuns_head _ _ _ (mem_sigs hd)
    have h' : RunInv g e R [] { st with ds := r.1 } acc ws :=
      ⟨g1, p1, h.sched, h.eff.dop (TopFrame.of_frame f1 c1), h.acc.dop h.good g1 f1 c1 hin, h.ws⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := execEff_ns hgr hrm e R (k r.2) acc ws _ (hn _) h'
    exact ⟨a1, a2, a3, a4, (DFr.of_frame f1).trans a5⟩

/-- **A run that sets no source leaves its effect clean** (steps 5 to 8 of sec-updatereaction):
  step 5 of sec-runeffect makes it clean, ScheduleSelfInvalidation has no write (step 7.c), every
  dependency that the run recorded still has its recorded version, so step 7.d does not schedule
  it, and a run that throws skips both (step 8). No other status changes. -/
theorem runEff_ns (hgr : g.Acyclic) (hrm : g.Std) (e : Nat) (R : List Nat) (st : St V)
    (hde : st.dead e = false) (hg : Good g st.src st.ds) (hc : ConnP NoP st.ds)
    (hs : SchedInvR g st (e :: R)) (hef : EffGood g st) (hn : NoSetE (g.eff e)) :
    (runEff g e st).effStatus = fset st.effStatus e .clean ∧ (runEff g e st).src = st.src ∧
    DFr st.src st.ds (runEff g e st).ds := by
  have hs0 : SchedInvR g (runStart e st) R := by
    intro x hx hl
    by_cases hxe : x = e
    · subst hxe; simp [runStart] at hx
    · simp only [runStart, fset_ne _ _ hxe] at hx
      have := hs x hx hl
      refine ⟨this.1, this.2.imp id (fun m => ?_)⟩
      simp only [List.mem_cons] at m
      exact m.resolve_left hxe
  have h0 : RunInv g e R [] (runStart e st) [] [] := by
    refine ⟨hg, hc, hs0, ⟨hef.ver, hef.ghost, hef.conn, ?_, hef.trace, hef.exact, ?_⟩, fun d hd => by simp at hd,
      fun _ i hi => by simp at hi⟩
    rotate_left 1
    · intro x hx hdx hst hX
      have hxe : x ≠ e := fun h => hX (Or.inl h)
      exact hef.ran x hx hdx (by simpa [runStart, fset_ne _ _ hxe] using hst) (fun h => hX (Or.inr h))
    intro x hx hdx hcl hX
    have hxe : x ≠ e := fun h => hX (Or.inl h)
    exact hef.clean x hx hdx (by simpa [runStart, fset_ne _ _ hxe] using hcl) (fun h => hX (Or.inr h))
  obtain ⟨ri, hws, hst, hsrc, hdf⟩ := execEff_ns g hgr hrm e R (g.eff e) [] [] _ hn h0
  have hlf := execEff_life g e (g.eff e) [] [] (runStart e st)
  unfold runEff
  generalize execEff g e (g.eff e) [] [] (runStart e st) = r at ri hws hst hlf hsrc hdf
  obtain ⟨st1, acc, ws⟩ := r
  simp only at ri hws hst hlf hsrc hdf ⊢
  subst hws
  have hst' : st1.effStatus = fset st.effStatus e .clean := hst
  have hsrc' : st1.src = st.src := hsrc
  have hdf' : DFr st.src st.ds st1.ds := hdf
  have hdl : DFr st.src st.ds (linkEff g e (sigs (st1.effDeps e)) (sigs acc) st1.ds) :=
    hdf'.trans (DFr.of_keep (linkEff_keep g hrm e _ _ st1.ds))
  split
  · exact ⟨hst', hsrc', hdl⟩
  · have hl1 : st1.dead = st.dead := St.life_dead hlf
    have hcv : commitVers g acc st1 = acc := by unfold commitVers; rw [hrm.1]
    have hold : ∀ s ∈ sigs (st1.effDeps e), Rx.eff e ∈ st1.ds.rx s := by
      intro s hs'
      simp only [sigs, List.mem_map] at hs'
      obtain ⟨d, hd, rfl⟩ := hs'
      exact (ri.eff.conn e (by rw [hl1]; exact hde) d hd).1
    obtain ⟨k2, _⟩ := linkEff_spec g hrm e (sigs (st1.effDeps e)) (sigs acc) st1.ds hold
    have cv2 : curVer st1.src (linkEff g e (sigs (st1.effDeps e)) (sigs acc) st1.ds) =
        curVer st1.src st1.ds := by
      funext s; cases s <;> simp [curVer, (k2 _).2.1]
    have hsi : selfInvalIf e acc [] (commitEff g e acc st1) = commitEff g e acc st1 := by
      unfold selfInvalIf; simp
    have hsd : staleDeps (commitEff g e acc st1) e = false := by
      simp only [staleDeps, List.any_eq_false, bne_iff_ne, ne_eq, Classical.not_not]
      intro d hd
      simp only [commitEff, fset_same, hcv] at hd
      show curVer st1.src (linkEff g e (sigs (st1.effDeps e)) (sigs acc) st1.ds) d.sig = d.ver
      rw [cv2]
      rcases (ri.acc d hd).2.2.1 with h | h
      · exact h
      · exact (Tainted.nil h).elim
    have hrc : recheck e (commitEff g e acc st1) = commitEff g e acc st1 := by
      unfold recheck; rw [hsd]; simp
    refine ⟨?_, ?_, ?_⟩
    · show (recheck e (selfInvalIf e acc [] (commitEff g e acc st1))).effStatus = _
      rw [hsi, hrc]
      exact hst'
    · show (recheck e (selfInvalIf e acc [] (commitEff g e acc st1))).src = _
      rw [hsi, hrc]
      exact hsrc'
    · show DFr st.src st.ds (recheck e (selfInvalIf e acc [] (commitEff g e acc st1))).ds
      rw [hsi, hrc]
      exact hdl

end

end SvelteReactivity.Once
