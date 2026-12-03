/-
  Annex D (SvelteLegacy, legacy-full): `beforeUpdate` and `afterUpdate` (sec-legacy-lifecycle) and
  the template and child components of legacy components, as an effect machine over a tree of
  legacy component instances.

  Each instance contributes, in tree order (sec-createeffect, sec-legacy-lifecycle-client): its
  instance script, the effect of its reactive statements (kind render,
  sec-legacy-reactive-client), the `pre` effect of its `beforeUpdate` callbacks, the effects of its child components, the render
  effect of its template, and the `user` effects of `onMount` (sec-onmount) and of its
  `afterUpdate` callbacks. The machine runs these effects as ProcessBatch does
  (sec-processbatch): a traversal in tree order that runs the dirty block, render and pre effects
  (TraverseEffectTree, sec-traverseeffecttree), then the dirty user effects in tree order
  (RunUserEffects, sec-runusereffects). A write marks the effects that depend on the written
  source except the effect that makes it (MarkReactions step 1.a in legacy mode,
  sec-markreactions); during the traversal, an effect that the traversal has already visited
  runs in the next batch (TraversalUpdates, reactivity.effect.invalidated-during-traversal), and a
  write made by a user effect goes to the next batch (sec-scheduleeffect step 3,
  reactivity.effect.invalidated-during-user-effects). An effect's dependencies are those it read
  in its last run (CommitDependencies, sec-commitdependencies), so a source created after the run
  (a store subscription created by the template) is not one of them (legacy.lifecycle.store).

  See spec/93-annex-d-formal/11-legacy.md (sec-annex-d-legacy-full).
-/

namespace SvelteLegacy.LegacyFull

/-! ## Effects and states -/

/-- The kinds of the entries of the machine (sec-reactivity-effect-kinds, sec-createeffect): the
    instance script (it runs once, when the instance is created, and is not an effect), and the
    effects of kind `pre`, render and `user`. -/
inductive EKind where
  | script
  | pre
  | render
  | user
deriving DecidableEq, Repr, Inhabited

/-- Whether an entry is a `user` effect (sec-traverseeffecttree step 2.d). -/
def EKind.isUser : EKind → Bool
  | .user => true
  | _ => false

/-- An entry of the effect tree, in tree order: its kind and the sources that a run of it reads
    when they exist (the update signals of `beforeUpdate` and `afterUpdate`,
    sec-legacy-lifecycle-client; the dependencies of a reactive statement or of the template). -/
structure Eff (S : Type) where
  kind : EKind
  reads : List S

/-- The state of the machine (sec-processbatch, sec-markreactions):

* `env s`: the value of source `s`, `none` while the source does not exist yet;
* `stale i`: effect `i` is dirty and runs when the current batch reaches it;
* `next i`: effect `i` is marked for the next batch of the same flush (TraversalUpdates and
  writes made by user effects, sec-processbatch steps 7 and 11);
* `deps i`: the dependencies that the last run of `i` recorded (sec-commitdependencies);
* `trace`: the runs so far, by position in tree order;
* `seen`: for each run, the values of the sources that it reads, as it reads them. -/
structure LState (S V : Type) where
  env : S → Option V
  stale : Nat → Bool
  next : Nat → Bool
  deps : Nat → List S
  trace : List Nat
  seen : List (List (Option V))

/-- When a write is made (sec-markreactions, sec-processbatch): while instances are created
    (`create`, sec-createeffect step 5, writes schedule in the batch that the next flush
    processes), during the traversal of a batch (`traverse`, TraversalUpdates), or while the user
    effects of a batch run (`user`, sec-runusereffects). -/
inductive Phase where
  | create
  | traverse
  | user
deriving DecidableEq, Repr

variable {S V : Type} [DecidableEq S] [DecidableEq V]

/-- The function `f` with position `i` set to `a`. -/
def setAt {α : Type} (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun j => if j = i then a else f j

/-- Whether the entry at position `j` is a user effect (sec-traverseeffecttree step 2.d). -/
def userAt (effs : List (Eff S)) (j : Nat) : Bool := ((effs[j]?).map (·.kind.isUser)).getD false

/-- The sources that the entry at position `i` reads when they exist. -/
def readsAt (effs : List (Eff S)) (i : Nat) : List S := ((effs[i]?).map (·.reads)).getD []

/-- Whether a write made by effect `i` in phase `ph` makes effect `j` run in the current batch
    (sec-markreactions step 1.d, sec-processbatch, reactivity.effect.invalidated-during-traversal):
    during creation, every marked effect is scheduled in the batch of the next flush; during the
    traversal, the effects that the traversal has not visited yet and the user effects (collected,
    sec-traverseeffecttree step 2.d, and checked by IsDirty in RunUserEffects); during the user
    effects, none (sec-scheduleeffect step 3, reactivity.effect.invalidated-during-user-effects). -/
def markNow (effs : List (Eff S)) : Phase → Nat → Nat → Bool
  | .create, _, _ => true
  | .traverse, i, j => decide (i < j) || userAt effs j
  | .user, _, _ => false

/-- Whether a write made in phase `ph` marks effects for the next batch (sec-processbatch step 7
    for the traversal, sec-scheduleeffect step 3 for the user effects). -/
def markNext : Phase → Bool
  | .create => false
  | _ => true

/-- A write `s = v` made by effect `i` (or by an event handler, `i` outside the tree) in phase
    `ph` (InternalSet, sec-internalset): if the value is the current one nothing happens (step 1,
    with the equality of the source, here equality of values); otherwise the value is stored and
    every effect that recorded `s` as a dependency is marked (step 7, MarkReactions,
    sec-markreactions), except `i` itself (step 1.a: legacy mode). -/
def write1 (effs : List (Eff S)) (ph : Phase) (i : Nat) (st : LState S V) (w : S × V) :
    LState S V :=
  if st.env w.1 = some w.2 then st
  else { st with
    env := fun s => if s = w.1 then some w.2 else st.env s
    stale := fun j => st.stale j || (decide (j ≠ i) && decide (w.1 ∈ st.deps j) && markNow effs ph i j)
    next := fun j => st.next j || (decide (j ≠ i) && decide (w.1 ∈ st.deps j) && markNext ph) }

/-- A run of effect `i` (RunEffect, sec-runeffect; UpdateReaction, sec-updatereaction): the effect
    becomes clean, records as dependencies the sources among its reads that exist
    (sec-commitdependencies), and makes the writes that `body` (the JavaScript of the callbacks,
    a parameter) gives for the current values, in order. -/
def runEff (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V)) (ph : Phase) (i : Nat)
    (st : LState S V) : LState S V :=
  (body i st.env).foldl (write1 effs ph i)
    { st with
      stale := setAt st.stale i false
      next := setAt st.next i false
      deps := setAt st.deps i ((readsAt effs i).filter fun s => (st.env s).isSome)
      trace := st.trace ++ [i]
      seen := st.seen ++ [(readsAt effs i).map st.env] }

section
variable (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V))

/-- A step of the traversal (TraverseEffectTree step 2.e, sec-traverseeffecttree): a dirty
    entry that is not a user effect runs. -/
def travStep (st : LState S V) (i : Nat) : LState S V :=
  if !userAt effs i && st.stale i then runEff effs body .traverse i st else st

/-- A step of RunUserEffects (step 1.d, sec-runusereffects): a dirty user effect runs. -/
def userStep (st : LState S V) (i : Nat) : LState S V :=
  if userAt effs i && st.stale i then runEff effs body .user i st else st

/-- A step of the creation of the instances (sec-createeffect step 5, sec-legacy-lifecycle-client):
    every entry that is not a user effect runs when it is created; user effects wait for the
    next flush (reactivity.effect.user-after-mount). -/
def createStep (st : LState S V) (i : Nat) : LState S V :=
  if !userAt effs i then runEff effs body .create i st else st

/-- The traversal of a batch (step 5 of ProcessBatch, sec-processbatch). -/
def traverse (st : LState S V) : LState S V := (List.range effs.length).foldl (travStep effs body) st

/-- The user effects of a batch (step 9 of ProcessBatch, RunUserEffects). -/
def userPhase (st : LState S V) : LState S V := (List.range effs.length).foldl (userStep effs body) st

/-- The end of a batch (sec-processbatch steps 7 and 11): the effects marked for the next batch
    are its dirty effects. -/
def endBatch (st : LState S V) : LState S V := { st with stale := st.next, next := fun _ => false }

/-- One batch (ProcessBatch, sec-processbatch). -/
def batch (st : LState S V) : LState S V := endBatch (userPhase effs body (traverse effs body st))

/-- Whether some effect is dirty (FlushBatch step 3, sec-flushbatch). -/
def pending (st : LState S V) : Bool := (List.range effs.length).any st.stale

/-- A flush (FlushBatch, sec-flushbatch): batches until none has dirty effects, at most `fuel`
    of them (the round limit, batch.depth-limit). -/
def flushL : Nat → LState S V → LState S V
  | 0, st => st
  | f + 1, st => if pending effs st then flushL f (batch effs body st) else st

/-- The state before `mount` (sec-mount): the initial values of the sources, every entry dirty,
    nothing recorded. -/
def start (env : S → Option V) : LState S V :=
  { env, stale := fun _ => true, next := fun _ => false, deps := fun _ => [], trace := [], seen := [] }

/-- The synchronous part of `mount` (sec-mount, sec-legacy-lifecycle-client): the instances are
    created in tree order, running their scripts and their `pre` and render effects. -/
def creation (st : LState S V) : LState S V := (List.range effs.length).foldl (createStep effs body) st

/-- The writes of an event handler (sec-internalset, outside any effect): they mark the effects
    that recorded the written sources for the next flush. -/
def external (ws : List (S × V)) (st : LState S V) : LState S V :=
  ws.foldl (write1 effs .create effs.length) st

end

/-- The sources that a list of writes made in order from `env` changes (InternalSet step 1,
    sec-internalset). -/
def effSigs : (S → Option V) → List (S × V) → List S
  | _, [] => []
  | env, w :: ws =>
    if env w.1 = some w.2 then effSigs env ws
    else w.1 :: effSigs (fun s => if s = w.1 then some w.2 else env s) ws

theorem effSigs_cons (env : S → Option V) (w : S × V) (ws : List (S × V)) :
    effSigs env (w :: ws) = if env w.1 = some w.2 then effSigs env ws
      else w.1 :: effSigs (fun s => if s = w.1 then some w.2 else env s) ws := rfl

/-! ## Frame lemmas -/

section
variable (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V))

theorem write1_trace (ph : Phase) (i : Nat) (st : LState S V) (w : S × V) :
    (write1 effs ph i st w).trace = st.trace := by
  unfold write1; split <;> rfl

theorem write1_deps (ph : Phase) (i : Nat) (st : LState S V) (w : S × V) :
    (write1 effs ph i st w).deps = st.deps := by
  unfold write1; split <;> rfl

theorem write1_stale_mono (ph : Phase) (i j : Nat) (st : LState S V) (w : S × V)
    (h : st.stale j = true) : (write1 effs ph i st w).stale j = true := by
  unfold write1; split
  · exact h
  · simp [h]

theorem write1_next_mono (ph : Phase) (i j : Nat) (st : LState S V) (w : S × V)
    (h : st.next j = true) : (write1 effs ph i st w).next j = true := by
  unfold write1; split
  · exact h
  · simp [h]

theorem write1_stale_self (ph : Phase) (i : Nat) (st : LState S V) (w : S × V) :
    (write1 effs ph i st w).stale i = st.stale i := by
  unfold write1; split
  · rfl
  · simp

theorem write1_next_self (ph : Phase) (i : Nat) (st : LState S V) (w : S × V) :
    (write1 effs ph i st w).next i = st.next i := by
  unfold write1; split
  · rfl
  · simp

theorem writes_trace (ph : Phase) (i : Nat) :
    ∀ (ws : List (S × V)) (st : LState S V), (ws.foldl (write1 effs ph i) st).trace = st.trace
  | [], _ => rfl
  | w :: ws, st => by
    simp only [List.foldl_cons]; rw [writes_trace ph i ws, write1_trace]

theorem writes_deps (ph : Phase) (i : Nat) :
    ∀ (ws : List (S × V)) (st : LState S V), (ws.foldl (write1 effs ph i) st).deps = st.deps
  | [], _ => rfl
  | w :: ws, st => by
    simp only [List.foldl_cons]; rw [writes_deps ph i ws, write1_deps]

theorem writes_stale_mono (ph : Phase) (i j : Nat) :
    ∀ (ws : List (S × V)) (st : LState S V), st.stale j = true →
      (ws.foldl (write1 effs ph i) st).stale j = true
  | [], _, h => h
  | w :: ws, st, h => writes_stale_mono ph i j ws _ (write1_stale_mono effs ph i j st w h)

theorem writes_next_mono (ph : Phase) (i j : Nat) :
    ∀ (ws : List (S × V)) (st : LState S V), st.next j = true →
      (ws.foldl (write1 effs ph i) st).next j = true
  | [], _, h => h
  | w :: ws, st, h => writes_next_mono ph i j ws _ (write1_next_mono effs ph i j st w h)

theorem writes_stale_self (ph : Phase) (i : Nat) :
    ∀ (ws : List (S × V)) (st : LState S V),
      (ws.foldl (write1 effs ph i) st).stale i = st.stale i
  | [], _ => rfl
  | w :: ws, st => by
    simp only [List.foldl_cons]; rw [writes_stale_self ph i ws, write1_stale_self]

theorem writes_next_self (ph : Phase) (i : Nat) :
    ∀ (ws : List (S × V)) (st : LState S V),
      (ws.foldl (write1 effs ph i) st).next i = st.next i
  | [], _ => rfl
  | w :: ws, st => by
    simp only [List.foldl_cons]; rw [writes_next_self ph i ws, write1_next_self]

theorem runEff_trace (ph : Phase) (i : Nat) (st : LState S V) :
    (runEff effs body ph i st).trace = st.trace ++ [i] := by
  unfold runEff; rw [writes_trace]

theorem runEff_deps_self (ph : Phase) (i : Nat) (st : LState S V) :
    (runEff effs body ph i st).deps i = (readsAt effs i).filter fun s => (st.env s).isSome := by
  unfold runEff; rw [writes_deps]; simp [setAt]

theorem runEff_deps_other (ph : Phase) (i j : Nat) (st : LState S V) (h : j ≠ i) :
    (runEff effs body ph i st).deps j = st.deps j := by
  unfold runEff; rw [writes_deps]; simp [setAt, h]

theorem runEff_stale_other (ph : Phase) (i j : Nat) (st : LState S V) (h : j ≠ i)
    (hs : st.stale j = true) : (runEff effs body ph i st).stale j = true := by
  unfold runEff
  apply writes_stale_mono
  simp [setAt, h, hs]

theorem runEff_next_other (ph : Phase) (i j : Nat) (st : LState S V) (h : j ≠ i)
    (hs : st.next j = true) : (runEff effs body ph i st).next j = true := by
  unfold runEff
  apply writes_next_mono
  simp [setAt, h, hs]

/-- **No self-invalidation in legacy mode** (MarkReactions step 1.a, sec-markreactions;
    legacy.lifecycle.self-write). After a run of an effect, the effect is clean and is not marked
    for the next batch, whatever it wrote: its own writes do not make it run again. `write1`
    transcribes step 1.a as the condition `j ≠ i`, so this theorem checks that the run and the
    fold of its writes preserve that transcription; it does not derive step 1.a. -/
theorem runEff_self_clean (ph : Phase) (i : Nat) (st : LState S V) :
    (runEff effs body ph i st).stale i = false ∧ (runEff effs body ph i st).next i = false := by
  unfold runEff
  rw [writes_stale_self, writes_next_self]
  simp [setAt]

/-! ## Folds over the positions -/

omit [DecidableEq S] [DecidableEq V] in
/-- A fold of steps that each append nothing or their own position to the trace. -/
theorem foldl_trace_sub (f : LState S V → Nat → LState S V) (P : Nat → Prop)
    (hf : ∀ st i, (f st i).trace = st.trace ∨ ((f st i).trace = st.trace ++ [i] ∧ P i)) :
    ∀ (L : List Nat) (st : LState S V), ∃ T, (L.foldl f st).trace = st.trace ++ T ∧
      T.Sublist L ∧ ∀ x ∈ T, P x
  | [], st => ⟨[], by simp⟩
  | i :: L, st => by
    obtain ⟨T, hT, hsub, hP⟩ := foldl_trace_sub f P hf L (f st i)
    rcases hf st i with h | ⟨h, hi⟩
    · refine ⟨T, ?_, hsub.cons i, hP⟩
      simp only [List.foldl_cons]; rw [hT, h]
    · refine ⟨i :: T, ?_, hsub.cons_cons i, ?_⟩
      · simp only [List.foldl_cons]; rw [hT, h]; simp
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hi
        · exact hP x hx

omit [DecidableEq S] [DecidableEq V] in
/-- A fold of steps that append to the trace keeps the trace as a prefix. -/
theorem foldl_trace_prefix (f : LState S V → Nat → LState S V)
    (hf : ∀ st i, ∃ T, (f st i).trace = st.trace ++ T) :
    ∀ (L : List Nat) (st : LState S V), ∃ T, (L.foldl f st).trace = st.trace ++ T
  | [], st => ⟨[], by simp⟩
  | i :: L, st => by
    obtain ⟨T1, h1⟩ := hf st i
    obtain ⟨T2, h2⟩ := foldl_trace_prefix f hf L (f st i)
    exact ⟨T1 ++ T2, by simp only [List.foldl_cons]; rw [h2, h1, List.append_assoc]⟩

omit [DecidableEq S] [DecidableEq V] in
/-- A fold over a list without repetitions runs position `i` if `i` is dirty when the fold
    starts, the steps at other positions keep it dirty, and the step at `i` runs it. -/
theorem foldl_runs (f : LState S V → Nat → LState S V) (i : Nat)
    (hpre : ∀ st j, j ≠ i → st.stale i = true → (f st j).stale i = true)
    (hfire : ∀ st, st.stale i = true → ∃ T, (f st i).trace = st.trace ++ i :: T)
    (hmono : ∀ st j, ∃ T, (f st j).trace = st.trace ++ T) :
    ∀ (L : List Nat) (st : LState S V), i ∈ L → L.Nodup → st.stale i = true →
      ∃ A B, (L.foldl f st).trace = st.trace ++ A ++ i :: B
  | [], _, h, _, _ => absurd h (List.not_mem_nil)
  | j :: L, st, hm, hnd, hs => by
    simp only [List.foldl_cons]
    by_cases hj : j = i
    · subst hj
      obtain ⟨T, hT⟩ := hfire st hs
      obtain ⟨T2, h2⟩ := foldl_trace_prefix f hmono L (f st j)
      exact ⟨[], T ++ T2, by rw [h2, hT]; simp⟩
    · have hm' : i ∈ L := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h.symm hj
        · exact h
      obtain ⟨T1, h1⟩ := hmono st j
      obtain ⟨A, B, hAB⟩ := foldl_runs f i hpre hfire hmono L (f st j) hm'
        (List.nodup_cons.mp hnd).2 (hpre st j hj hs)
      exact ⟨T1 ++ A, B, by rw [hAB, h1]; simp⟩

theorem travStep_trace (st : LState S V) (i : Nat) :
    (travStep effs body st i).trace = st.trace ∨
      ((travStep effs body st i).trace = st.trace ++ [i] ∧ userAt effs i = false) := by
  unfold travStep
  split
  · rename_i h
    right
    refine ⟨runEff_trace effs body _ _ _, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact h.1
  · left; rfl

theorem userStep_trace (st : LState S V) (i : Nat) :
    (userStep effs body st i).trace = st.trace ∨
      ((userStep effs body st i).trace = st.trace ++ [i] ∧ userAt effs i = true) := by
  unfold userStep
  split
  · rename_i h
    right
    refine ⟨runEff_trace effs body _ _ _, ?_⟩
    simp only [Bool.and_eq_true] at h
    exact h.1
  · left; rfl

theorem createStep_trace (st : LState S V) (i : Nat) :
    (createStep effs body st i).trace =
      st.trace ++ (if userAt effs i then [] else [i]) := by
  unfold createStep
  cases h : userAt effs i <;> simp [runEff_trace]

omit [DecidableEq S] [DecidableEq V] in
theorem step_prefix_of {f : LState S V → Nat → LState S V} {P : Nat → Prop}
    (hf : ∀ st i, (f st i).trace = st.trace ∨ ((f st i).trace = st.trace ++ [i] ∧ P i)) :
    ∀ st i, ∃ T, (f st i).trace = st.trace ++ T := by
  intro st i
  rcases hf st i with h | ⟨h, _⟩
  · exact ⟨[], by simp [h]⟩
  · exact ⟨[i], h⟩

theorem travStep_stale_other (st : LState S V) (i j : Nat) (h : j ≠ i) (hs : st.stale i = true) :
    (travStep effs body st j).stale i = true := by
  unfold travStep; split
  · exact runEff_stale_other effs body _ _ _ _ (Ne.symm h) hs
  · exact hs

theorem userStep_stale_other (st : LState S V) (i j : Nat) (h : j ≠ i) (hs : st.stale i = true) :
    (userStep effs body st j).stale i = true := by
  unfold userStep; split
  · exact runEff_stale_other effs body _ _ _ _ (Ne.symm h) hs
  · exact hs

theorem createStep_stale_other (st : LState S V) (i j : Nat) (h : j ≠ i) (hs : st.stale i = true) :
    (createStep effs body st j).stale i = true := by
  unfold createStep; split
  · exact runEff_stale_other effs body _ _ _ _ (Ne.symm h) hs
  · exact hs

/-- The traversal never clears a dirty user effect (it only runs the other effects). -/
theorem travStep_stale_user (st : LState S V) (i j : Nat) (hu : userAt effs i = true)
    (hs : st.stale i = true) : (travStep effs body st j).stale i = true := by
  by_cases h : j = i
  · subst h; unfold travStep; simp [hu, hs]
  · exact travStep_stale_other effs body st i j h hs

theorem createStep_stale_user (st : LState S V) (i j : Nat) (hu : userAt effs i = true)
    (hs : st.stale i = true) : (createStep effs body st j).stale i = true := by
  by_cases h : j = i
  · subst h; unfold createStep; simp [hu, hs]
  · exact createStep_stale_other effs body st i j h hs

omit [DecidableEq S] [DecidableEq V] in
theorem foldl_stale_pres (f : LState S V → Nat → LState S V) (i : Nat)
    (hf : ∀ st j, st.stale i = true → (f st j).stale i = true) :
    ∀ (L : List Nat) (st : LState S V), st.stale i = true → (L.foldl f st).stale i = true
  | [], _, h => h
  | j :: L, st, h => foldl_stale_pres f i hf L (f st j) (hf st j h)

/-! ## Batches -/

theorem pairwise_lt_of_sublist_range {T : List Nat} {n : Nat} {p : Nat → Bool}
    (h : T.Sublist ((List.range n).filter p)) : T.Pairwise (· < ·) :=
  List.pairwise_lt_range.sublist (h.trans List.filter_sublist)

/-- **Order in a batch** (reactivity.effect.order-update, legacy.lifecycle.reactive-before,
    legacy.lifecycle.nesting, sec-processbatch). The runs of a batch are first some of the
    entries that are not user effects, in tree order, then some of the user effects, in tree
    order; so no entry runs twice in a batch, and every `pre` and render effect that runs comes
    before every user effect that runs. -/
theorem batch_trace (st : LState S V) :
    ∃ T1 T2, (batch effs body st).trace = st.trace ++ T1 ++ T2 ∧
      T1.Sublist ((List.range effs.length).filter fun i => !userAt effs i) ∧
      T2.Sublist ((List.range effs.length).filter fun i => userAt effs i) := by
  obtain ⟨T1, h1, s1, p1⟩ := foldl_trace_sub (travStep effs body) (fun i => userAt effs i = false)
    (travStep_trace effs body) (List.range effs.length) st
  obtain ⟨T2, h2, s2, p2⟩ := foldl_trace_sub (userStep effs body) (fun i => userAt effs i = true)
    (userStep_trace effs body) (List.range effs.length) (traverse effs body st)
  refine ⟨T1, T2, ?_, ?_, ?_⟩
  · show (userPhase effs body (traverse effs body st)).trace = _
    unfold userPhase; rw [h2]; unfold traverse; rw [h1]
  · have := s1.filter (fun i => !userAt effs i)
    rwa [List.filter_eq_self.mpr (by intro x hx; simp [p1 x hx])] at this
  · have := s2.filter (fun i => userAt effs i)
    rwa [List.filter_eq_self.mpr (by intro x hx; simp [p2 x hx])] at this

/-- **At most once per batch** (legacy.lifecycle.self-write, reactivity.effect.order-update). In
    one batch, every entry runs at most once, and the runs are in tree order within each of the
    two phases. -/
theorem batch_once (st : LState S V) :
    ∃ T1 T2, (batch effs body st).trace = st.trace ++ T1 ++ T2 ∧ (T1 ++ T2).Nodup ∧
      T1.Pairwise (· < ·) ∧ T2.Pairwise (· < ·) ∧
      (∀ i ∈ T1, userAt effs i = false) ∧ (∀ i ∈ T2, userAt effs i = true) := by
  obtain ⟨T1, T2, h, s1, s2⟩ := batch_trace effs body st
  have p1 := pairwise_lt_of_sublist_range s1
  have p2 := pairwise_lt_of_sublist_range s2
  have u1 : ∀ i ∈ T1, userAt effs i = false := fun i hi => by
    have := (List.mem_filter.mp (s1.subset hi)).2; simpa using this
  have u2 : ∀ i ∈ T2, userAt effs i = true := fun i hi => (List.mem_filter.mp (s2.subset hi)).2
  refine ⟨T1, T2, h, ?_, p1, p2, u1, u2⟩
  rw [List.nodup_append]
  refine ⟨p1.imp Nat.ne_of_lt, p2.imp Nat.ne_of_lt, ?_⟩
  intro a ha b hb hab
  subst hab
  have := u1 a ha; rw [u2 a hb] at this; exact absurd this (by decide)

/-- **Dirty effects run** (reactivity.effect.order-update, legacy.lifecycle.before-update,
    legacy.lifecycle.after-update, legacy.lifecycle.triggers). An entry of the tree that is dirty
    when a batch starts runs in it: in the traversal if it is not a user effect, among the user
    effects otherwise. -/
theorem batch_runs_stale (st : LState S V) (i : Nat) (hi : i < effs.length)
    (hs : st.stale i = true) :
    ∃ A B, (batch effs body st).trace = st.trace ++ A ++ i :: B := by
  have hnd := List.nodup_range (n := effs.length)
  have hmem : i ∈ List.range effs.length := List.mem_range.mpr hi
  cases hu : userAt effs i
  · obtain ⟨A, B, hAB⟩ := foldl_runs (travStep effs body) i
      (fun st j h hs => travStep_stale_other effs body st i j h hs)
      (fun st hs => ⟨[], by unfold travStep; simp [hu, hs, runEff_trace]⟩)
      (step_prefix_of (travStep_trace effs body)) _ st hmem hnd hs
    obtain ⟨T, hT⟩ := foldl_trace_prefix (userStep effs body) (step_prefix_of (userStep_trace effs body))
      (List.range effs.length) (traverse effs body st)
    refine ⟨A, B ++ T, ?_⟩
    show (userPhase effs body (traverse effs body st)).trace = _
    unfold userPhase; rw [hT]; unfold traverse; rw [hAB]; simp
  · have hs' : (traverse effs body st).stale i = true :=
      foldl_stale_pres (travStep effs body) i (fun st j h => travStep_stale_user effs body st i j hu h)
        _ st hs
    obtain ⟨T, hT⟩ := foldl_trace_prefix (travStep effs body) (step_prefix_of (travStep_trace effs body))
      (List.range effs.length) st
    obtain ⟨A, B, hAB⟩ := foldl_runs (userStep effs body) i
      (fun st j h hs => userStep_stale_other effs body st i j h hs)
      (fun st hs => ⟨[], by unfold userStep; simp [hu, hs, runEff_trace]⟩)
      (step_prefix_of (userStep_trace effs body)) _ _ hmem hnd hs'
    refine ⟨T ++ A, B, ?_⟩
    show (userPhase effs body (traverse effs body st)).trace = _
    unfold userPhase; rw [hAB]; unfold traverse; rw [hT]; simp

/-! ## Writes -/

theorem write1_next_of_change (ph : Phase) (i b : Nat) (s : S) (hb : b ≠ i)
    (hn : markNext ph = true) (st : LState S V) (w : S × V) (hs : s ∈ st.deps b)
    (h : (write1 effs ph i st w).env s ≠ st.env s) : (write1 effs ph i st w).next b = true := by
  unfold write1 at h ⊢
  by_cases hne : st.env w.1 = some w.2
  · simp [hne] at h
  · simp only [hne, ite_false] at h ⊢
    by_cases hsw : s = w.1
    · subst hsw; simp [hb, hs, hn]
    · simp [hsw] at h

theorem writes_next_of_change (ph : Phase) (i b : Nat) (s : S) (hb : b ≠ i) (hn : markNext ph = true) :
    ∀ (ws : List (S × V)) (st : LState S V), s ∈ st.deps b →
      ((ws.foldl (write1 effs ph i) st).env s ≠ st.env s ∨ st.next b = true) →
      (ws.foldl (write1 effs ph i) st).next b = true
  | [], st, _, h => by
    rcases h with h | h
    · exact absurd rfl h
    · exact h
  | w :: ws, st, hs, h => by
    simp only [List.foldl_cons] at h ⊢
    apply writes_next_of_change ph i b s hb hn ws (write1 effs ph i st w)
    · rw [write1_deps]; exact hs
    · rcases h with h | h
      · by_cases he : (write1 effs ph i st w).env s = st.env s
        · left; rw [he]; exact h
        · right; exact write1_next_of_change effs ph i b s hb hn st w hs he
      · right; exact write1_next_mono effs ph i b st w h

/-- **A write of a user effect marks for the next batch** (sec-scheduleeffect step 3,
    reactivity.effect.invalidated-during-user-effects, legacy.lifecycle.self-write). When the run of
    a user effect `a` (an `afterUpdate` callback) changes a source that another effect `b`
    recorded (an update signal of the `beforeUpdate` callbacks), `b` is marked for the next
    batch. -/
theorem userRun_marks_next (st : LState S V) (a b : Nat) (s : S) (hb : b ≠ a)
    (hs : s ∈ st.deps b) (hch : (runEff effs body .user a st).env s ≠ st.env s) :
    (runEff effs body .user a st).next b = true := by
  unfold runEff at hch ⊢
  apply writes_next_of_change effs .user a b s hb rfl
  · simp [setAt, hb, hs]
  · left; exact hch

theorem userStep_next_nonuser (st : LState S V) (b j : Nat) (hb : userAt effs b = false)
    (h : st.next b = true) : (userStep effs body st j).next b = true := by
  unfold userStep
  split
  · rename_i hj
    have hjb : b ≠ j := by
      intro e; subst e; simp [hb] at hj
    exact runEff_next_other effs body _ _ _ _ hjb h
  · exact h

theorem userStep_run (st : LState S V) (i : Nat) (hu : userAt effs i = true)
    (hs : st.stale i = true) : userStep effs body st i = runEff effs body .user i st := by
  unfold userStep; simp [hu, hs]

/-- **afterUpdate writes run beforeUpdate again** (legacy.lifecycle.self-write). If, in the user
    effects of a batch, the run of a user effect `a` changes a source that a non-user effect `b`
    (the `beforeUpdate` effect, or the template) recorded, then `b` is dirty when the next batch
    of the same flush starts, so it runs again before the flush ends (`batch_runs_stale`). -/
theorem user_write_reruns (st : LState S V) (A B : List Nat) (a b : Nat) (s : S)
    (hsplit : List.range effs.length = A ++ a :: B)
    (hua : userAt effs a = true) (hub : userAt effs b = false)
    (hstale : (A.foldl (userStep effs body) (traverse effs body st)).stale a = true)
    (hs : s ∈ (A.foldl (userStep effs body) (traverse effs body st)).deps b)
    (hch : (runEff effs body .user a (A.foldl (userStep effs body) (traverse effs body st))).env s ≠
      (A.foldl (userStep effs body) (traverse effs body st)).env s) :
    (batch effs body st).stale b = true := by
  have hab : b ≠ a := by intro e; subst e; rw [hua] at hub; exact absurd hub (by decide)
  have h1 := userRun_marks_next effs body _ a b s hab hs hch
  show (userPhase effs body (traverse effs body st)).next b = true
  unfold userPhase
  rw [hsplit, List.foldl_append, List.foldl_cons]
  have hstep := userStep_run effs body _ a hua hstale
  rw [hstep]
  clear hsplit
  generalize runEff effs body .user a (A.foldl (userStep effs body) (traverse effs body st)) = st' at h1
  induction B generalizing st' with
  | nil => exact h1
  | cons j B ih => exact ih _ (userStep_next_nonuser effs body st' b j hub h1)

/-- A property of states preserved by every run: source `s` exists and is a recorded
    dependency of `b`, which reads it. -/
theorem runEff_keeps_dep (ph : Phase) (i b : Nat) (s : S) (hr : s ∈ readsAt effs b) (st : LState S V)
    (hd : s ∈ st.deps b) (he : (st.env s).isSome) :
    s ∈ (runEff effs body ph i st).deps b ∧ ((runEff effs body ph i st).env s).isSome := by
  have henv : ∀ (ws : List (S × V)) (t : LState S V), (t.env s).isSome →
      ((ws.foldl (write1 effs ph i) t).env s).isSome := by
    intro ws
    induction ws with
    | nil => intro t h; exact h
    | cons w ws ih =>
      intro t h
      apply ih
      unfold write1; split
      · exact h
      · simp only; split <;> simp_all
  constructor
  · by_cases hib : b = i
    · subst hib
      rw [runEff_deps_self]; simp [hr, he]
    · rw [runEff_deps_other effs body ph i b st hib]; exact hd
  · unfold runEff; exact henv _ _ he

omit [DecidableEq S] [DecidableEq V] in
theorem steps_keep_dep (f : LState S V → Nat → LState S V) (b : Nat) (s : S)
    (hf : ∀ t i, s ∈ t.deps b → (t.env s).isSome → s ∈ (f t i).deps b ∧ ((f t i).env s).isSome) :
    ∀ (L : List Nat) (t : LState S V), s ∈ t.deps b → (t.env s).isSome →
      s ∈ (L.foldl f t).deps b ∧ ((L.foldl f t).env s).isSome
  | [], _, h1, h2 => ⟨h1, h2⟩
  | i :: L, t, h1, h2 => by
    obtain ⟨a, c⟩ := hf t i h1 h2
    exact steps_keep_dep f b s hf L _ a c

/-- **afterUpdate writes run beforeUpdate again, from the start of a batch**
    (legacy.lifecycle.self-write). Let `a` be a user effect (an `afterUpdate` effect) that is
    dirty when a batch starts, and `b` an entry that is not a user effect (the `beforeUpdate`
    effect, a template, reactive statements) that reads a source `s` that exists and that `b`
    recorded. If every run of `a` writes `s` once with a value different from its current one,
    then `b` is dirty when the next batch of the same flush starts. Unlike `user_write_reruns`,
    the hypotheses are about the state at the start of the batch. -/
theorem after_update_write_reruns (st : LState S V) (a b : Nat) (s : S)
    (ha : a < effs.length) (hua : userAt effs a = true) (hub : userAt effs b = false)
    (hstale : st.stale a = true) (hr : s ∈ readsAt effs b) (hd : s ∈ st.deps b)
    (he : (st.env s).isSome)
    (hbody : ∀ env : S → Option V, ∃ v, body a env = [(s, v)] ∧ env s ≠ some v) :
    (batch effs body st).stale b = true := by
  have hkeep : ∀ (f : LState S V → Nat → LState S V),
      (∀ t i, f t i = t ∨ ∃ ph, f t i = runEff effs body ph i t) →
      ∀ t i, s ∈ t.deps b → (t.env s).isSome → s ∈ (f t i).deps b ∧ ((f t i).env s).isSome := by
    intro f hf t i h1 h2
    rcases hf t i with e | ⟨ph, e⟩
    · rw [e]; exact ⟨h1, h2⟩
    · rw [e]; exact runEff_keeps_dep effs body ph i b s hr t h1 h2
  have htrav : ∀ t i, travStep effs body t i = t ∨ ∃ ph, travStep effs body t i = runEff effs body ph i t := by
    intro t i; unfold travStep; split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  have huser : ∀ t i, userStep effs body t i = t ∨ ∃ ph, userStep effs body t i = runEff effs body ph i t := by
    intro t i; unfold userStep; split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  have hmem : a ∈ List.range effs.length := List.mem_range.mpr ha
  obtain ⟨A, B, hsplit⟩ := List.append_of_mem hmem
  have hnd : (A ++ a :: B).Nodup := hsplit ▸ List.nodup_range
  have haA : a ∉ A := by
    intro h
    exact (List.nodup_append.mp hnd).2.2 a h a List.mem_cons_self rfl
  obtain ⟨h1, h2⟩ := steps_keep_dep (travStep effs body) b s (hkeep _ htrav) _ st hd he
  obtain ⟨h3, h4⟩ := steps_keep_dep (userStep effs body) b s (hkeep _ huser) A _ h1 h2
  have hst1 : (traverse effs body st).stale a = true :=
    foldl_stale_pres (travStep effs body) a
      (fun t j h => travStep_stale_user effs body t a j hua h) _ _ hstale
  have hst2 : (A.foldl (userStep effs body) (traverse effs body st)).stale a = true := by
    have : ∀ (L : List Nat) (t : LState S V), a ∉ L → t.stale a = true →
        (L.foldl (userStep effs body) t).stale a = true := by
      intro L
      induction L with
      | nil => intro t _ h; exact h
      | cons j L ih =>
        intro t hn h
        simp only [List.foldl_cons]
        apply ih _ (fun hm => hn (List.mem_cons_of_mem _ hm))
        have hja : a ≠ j := fun e => hn (e ▸ List.mem_cons_self)
        exact userStep_stale_other effs body t a j (Ne.symm hja) h
    exact this A _ haA hst1
  refine user_write_reruns effs body st A B a b s hsplit hua hub hst2 h3 ?_
  obtain ⟨v, hb, hne⟩ := hbody (A.foldl (userStep effs body) (traverse effs body st)).env
  unfold runEff
  rw [hb]
  simp only [List.foldl_cons, List.foldl_nil, write1]
  simp only [hne, ↓reduceIte]
  intro h
  exact hne h.symm

theorem write1_stale_iff (i j : Nat) (hj : j ≠ i) (st : LState S V) (w : S × V) :
    (write1 effs .create i st w).stale j = true ↔
      st.stale j = true ∨ (st.env w.1 ≠ some w.2 ∧ w.1 ∈ st.deps j) := by
  unfold write1
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h, hj, markNow]

/-- **Event handlers schedule exactly the dependents** (legacy.lifecycle.triggers,
    legacy.state.assignment, sec-internalset). After the writes of an event handler, an effect of
    the tree is dirty exactly when it was dirty before or one of the writes changes a source that
    it recorded. (Assignments to variables that are not legacy state are not writes of the
    machine at all; that they mark nothing is a modelling choice, not a consequence of this
    theorem.) -/
theorem external_stale_iff (ws : List (S × V)) (st : LState S V) (j : Nat) (hj : j < effs.length) :
    (external effs ws st).stale j = true ↔
      st.stale j = true ∨ ∃ s ∈ effSigs st.env ws, s ∈ st.deps j := by
  unfold external
  have hji : j ≠ effs.length := Nat.ne_of_lt hj
  induction ws generalizing st with
  | nil => simp [effSigs]
  | cons w ws ih =>
    simp only [List.foldl_cons]
    refine (ih (write1 effs .create effs.length st w)).trans ?_
    rw [write1_stale_iff effs _ _ hji, write1_deps, effSigs_cons]
    by_cases h : st.env w.1 = some w.2
    · have : write1 effs .create effs.length st w = st := by unfold write1; simp [h]
      rw [this]; simp [h]
    · have henv : (write1 effs .create effs.length st w).env =
          fun s => if s = w.1 then some w.2 else st.env s := by unfold write1; simp [h]
      rw [henv]
      simp only [h, ite_false, ne_eq, not_false_eq_true, true_and, List.mem_cons,
        exists_eq_or_imp]
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1

/-! ## Mounting -/

theorem createSteps_trace :
    ∀ (L : List Nat) (st : LState S V),
      (L.foldl (createStep effs body) st).trace = st.trace ++ L.filter fun i => !userAt effs i
  | [], st => by simp
  | i :: L, st => by
    simp only [List.foldl_cons]
    rw [createSteps_trace L, createStep_trace]
    cases h : userAt effs i <;> simp [h]

/-- **Creation** (reactivity.effect.pre-during-init, legacy.lifecycle.before-update,
    legacy.lifecycle.order). During `mount`, before it returns, every entry that is not a user
    effect runs exactly once, in tree order, whatever the callbacks write: the scripts, the
    reactive statements, the `beforeUpdate` callbacks and the templates of every instance. -/
theorem creation_trace (env : S → Option V) :
    (creation effs body (start env)).trace =
      (List.range effs.length).filter fun i => !userAt effs i := by
  unfold creation; rw [createSteps_trace]; rfl

theorem userSteps_all :
    ∀ (L : List Nat) (st : LState S V), L.Nodup → (∀ i ∈ L, userAt effs i = true → st.stale i = true) →
      (L.foldl (userStep effs body) st).trace = st.trace ++ L.filter fun i => userAt effs i
  | [], st, _, _ => by simp
  | i :: L, st, hnd, h => by
    simp only [List.foldl_cons]
    have hni := (List.nodup_cons.mp hnd).1
    cases hu : userAt effs i
    · have : userStep effs body st i = st := by unfold userStep; simp [hu]
      rw [this, userSteps_all L st (List.nodup_cons.mp hnd).2
        (fun k hk hku => h k (List.mem_cons_of_mem _ hk) hku)]
      simp [hu]
    · have hs := h i List.mem_cons_self hu
      have : userStep effs body st i = runEff effs body .user i st := by unfold userStep; simp [hu, hs]
      rw [this, userSteps_all L _ (List.nodup_cons.mp hnd).2, runEff_trace]
      · simp [hu]
      · intro k hk hku
        have hki : k ≠ i := fun e => hni (e ▸ hk)
        exact runEff_stale_other effs body _ _ _ _ hki (h k (List.mem_cons_of_mem _ hk) hku)

/-- **Initialization** (legacy.lifecycle.order, legacy.lifecycle.after-update,
    reactivity.effect.order-mount, sec-legacy-lifecycle-client). `mount` runs every entry that is
    not a user effect once, in tree order; the first batch of the following flush then runs some
    of those again (only those that a write during creation invalidated), and then every user
    effect exactly once, in tree order: the `onMount` and `afterUpdate` callbacks of every
    instance. -/
theorem init_trace (env : S → Option V) :
    ∃ T1, (batch effs body (creation effs body (start env))).trace =
      (List.range effs.length).filter (fun i => !userAt effs i) ++ T1 ++
        (List.range effs.length).filter (fun i => userAt effs i) ∧
      T1.Sublist ((List.range effs.length).filter fun i => !userAt effs i) := by
  have hstale0 : ∀ i, userAt effs i = true → (creation effs body (start env)).stale i = true := by
    intro i hu
    exact foldl_stale_pres (createStep effs body) i
      (fun st j h => createStep_stale_user effs body st i j hu h) _ _ rfl
  obtain ⟨T1, h1, s1, p1⟩ := foldl_trace_sub (travStep effs body) (fun i => userAt effs i = false)
    (travStep_trace effs body) (List.range effs.length) (creation effs body (start env))
  have hstale1 : ∀ i, userAt effs i = true → (traverse effs body (creation effs body (start env))).stale i = true :=
    fun i hu => foldl_stale_pres (travStep effs body) i
      (fun st j h => travStep_stale_user effs body st i j hu h) _ _ (hstale0 i hu)
  refine ⟨T1, ?_, ?_⟩
  · show (userPhase effs body (traverse effs body _)).trace = _
    unfold userPhase
    rw [userSteps_all effs body _ _ List.nodup_range (fun i _ hu => hstale1 i hu)]
    unfold traverse; rw [h1, creation_trace]
  · have := s1.filter (fun i => !userAt effs i)
    rwa [List.filter_eq_self.mpr (by intro x hx; simp [p1 x hx])] at this

/-- **The dependencies of a run** (sec-commitdependencies, legacy.lifecycle.update-signals). A
    run records as dependencies the sources among its reads that exist when it runs. -/
theorem runEff_records (ph : Phase) (i : Nat) (st : LState S V) (s : S) :
    s ∈ (runEff effs body ph i st).deps i ↔ s ∈ readsAt effs i ∧ (st.env s).isSome := by
  rw [runEff_deps_self]; simp

/-- **Only recorded dependencies are marked** (legacy.lifecycle.store,
    legacy.lifecycle.update-signals). A write to a source that an effect did not record (for
    example a store subscription that the template created after the `beforeUpdate` callbacks
    last ran) does not mark it. -/
theorem write1_unrecorded (ph : Phase) (i j : Nat) (st : LState S V) (w : S × V)
    (h : w.1 ∉ st.deps j) :
    (write1 effs ph i st w).stale j = st.stale j ∧ (write1 effs ph i st w).next j = st.next j := by
  unfold write1; split
  · exact ⟨rfl, rfl⟩
  · simp [h]

end

end SvelteLegacy.LegacyFull
