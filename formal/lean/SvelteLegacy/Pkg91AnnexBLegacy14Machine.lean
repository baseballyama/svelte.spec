/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-14): facts about the effect machine of
  SvelteLegacy/LegacyFullLifecycle.lean that the component API needs (sec-processbatch, sec-flushbatch):
  an effect that is not marked has seen the current values of its sources (`Inv`), after `mount`, after
  writes from outside, and after every flush; and what a flush without writes does.
-/
import SvelteLegacy.Pkg91AnnexBLegacy14

namespace SvelteLegacy.Pkg91AnnexBLegacy14

open SvelteLegacy.LegacyFull

section
variable {S V : Type} [DecidableEq S] [DecidableEq V]
variable (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V))

/-- Every source exists; every run has its values; and if entry `i` is not marked, its last run recorded
    all its sources and has read their current values. -/
structure Inv (i : Nat) (st : LState S V) : Prop where
  total : ∀ s, (st.env s).isSome = true
  len : st.trace.length = st.seen.length
  fresh : st.stale i = false → st.next i = false →
    st.deps i = readsAt effs i ∧ lastSeen i st = some ((readsAt effs i).map st.env)

/-- Entry `i` writes none of the sources that it reads. -/
def Calm (i : Nat) : Prop := ∀ env, ∀ w ∈ body i env, w.1 ∉ readsAt effs i

theorem write1_frame (ph : Phase) (j : Nat) (st : LState S V) (w : S × V) :
    (write1 effs ph j st w).trace = st.trace ∧ (write1 effs ph j st w).seen = st.seen ∧
      (write1 effs ph j st w).deps = st.deps := by
  unfold write1; split <;> exact ⟨rfl, rfl, rfl⟩

theorem writes_seen (ph : Phase) (j : Nat) :
    ∀ (ws : List (S × V)) (st : LState S V), (ws.foldl (write1 effs ph j) st).seen = st.seen
  | [], _ => rfl
  | w :: ws, st => by
    simp only [List.foldl_cons]; rw [writes_seen ph j ws, (write1_frame effs ph j st w).2.1]

theorem write1_total (ph : Phase) (j : Nat) (st : LState S V) (w : S × V)
    (h : ∀ s, (st.env s).isSome = true) : ∀ s, ((write1 effs ph j st w).env s).isSome = true := by
  intro s; unfold write1; split
  · exact h s
  · simp only []; split
    · rfl
    · exact h s

theorem write1_inv (ph : Phase) (i j : Nat) (st : LState S V) (w : S × V) (h : Inv effs i st)
    (hj : j ≠ i ∨ w.1 ∉ readsAt effs i) : Inv effs i (write1 effs ph j st w) := by
  obtain ⟨f1, f2, f3⟩ := write1_frame effs ph j st w
  refine ⟨write1_total effs ph j st w h.total, by rw [f1, f2]; exact h.len, ?_⟩
  intro hs hn
  have hs0 : st.stale i = false := by
    cases e : st.stale i
    · rfl
    · rw [write1_stale_mono effs ph j i st w e] at hs; exact absurd hs (by decide)
  have hn0 : st.next i = false := by
    cases e : st.next i
    · rfl
    · rw [write1_next_mono effs ph j i st w e] at hn; exact absurd hn (by decide)
  obtain ⟨hd, hl⟩ := h.fresh hs0 hn0
  refine ⟨by rw [f3]; exact hd, ?_⟩
  have e : lastSeen i (write1 effs ph j st w) = lastSeen i st := by unfold lastSeen; rw [f1, f2]
  rw [e, hl]
  congr 1
  by_cases hw : st.env w.1 = some w.2
  · unfold write1; rw [ite_eq_left hw]
  · have hmem : w.1 ∉ readsAt effs i := by
      rcases hj with hji | h'
      · intro hm
        rw [← hd] at hm
        unfold write1 at hs hn
        rw [ite_eq_right hw] at hs hn
        simp only [hs0, hn0, Bool.false_or, decide_eq_true hm, decide_eq_true (Ne.symm hji),
          Bool.true_and] at hs hn
        cases ph <;> simp [markNow, markNext] at hs hn
      · exact h'
    apply List.map_congr_left
    intro s hs'
    unfold write1; rw [ite_eq_right hw]
    have : s ≠ w.1 := fun e => hmem (e ▸ hs')
    simp [this]

theorem writes_inv (ph : Phase) (i j : Nat) :
    ∀ (ws : List (S × V)) (st : LState S V), Inv effs i st →
      (j ≠ i ∨ ∀ w ∈ ws, w.1 ∉ readsAt effs i) → Inv effs i (ws.foldl (write1 effs ph j) st)
  | [], _, h, _ => h
  | w :: ws, st, h, hj => by
    simp only [List.foldl_cons]
    apply writes_inv ph i j ws
    · exact write1_inv effs ph i j st w h (hj.imp id fun h => h w List.mem_cons_self)
    · exact hj.imp id fun h w hw => h w (List.mem_cons_of_mem _ hw)

omit [DecidableEq S] [DecidableEq V] in
theorem lastSeen_snoc (i j : Nat) (st : LState S V) (l : List (Option V))
    (hl : st.trace.length = st.seen.length) (st' : LState S V)
    (h1 : st'.trace = st.trace ++ [j]) (h2 : st'.seen = st.seen ++ [l]) :
    lastSeen i st' = if j = i then some l else lastSeen i st := by
  unfold lastSeen
  rw [h1, h2, List.zip_append hl]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem runEff_seen (ph : Phase) (j : Nat) (st : LState S V) :
    (runEff effs body ph j st).seen = st.seen ++ [(readsAt effs j).map st.env] := by
  unfold runEff; rw [writes_seen]

/-- Runs keep the invariant. -/
theorem runEff_inv (i : Nat) (hc : Calm effs body i) (ph : Phase) (j : Nat) (st : LState S V)
    (h : Inv effs i st) : Inv effs i (runEff effs body ph j st) := by
  unfold runEff
  apply writes_inv
  · refine ⟨h.total, by simp [h.len], ?_⟩
    intro hs hn
    by_cases hj : i = j
    · subst hj
      refine ⟨?_, ?_⟩
      · simp only [setAt, ite_true]
        rw [List.filter_eq_self]; intro a _; exact h.total a
      · rw [lastSeen_snoc i i st _ h.len _ rfl rfl]; simp
    · simp only [setAt, hj, ite_false] at hs hn ⊢
      obtain ⟨hd, hl⟩ := h.fresh hs hn
      refine ⟨hd, ?_⟩
      rw [lastSeen_snoc i j st _ h.len _ rfl rfl, ite_eq_right (Ne.symm hj)]; exact hl
  · by_cases hj : j = i
    · subst hj; exact .inr (hc st.env)
    · exact .inl hj

theorem runEff_total (ph : Phase) (j : Nat) (st : LState S V) (h : ∀ s, (st.env s).isSome = true) :
    ∀ s, ((runEff effs body ph j st).env s).isSome = true := by
  unfold runEff
  have : ∀ (ws : List (S × V)) (t : LState S V), (∀ s, (t.env s).isSome = true) →
      ∀ s, ((ws.foldl (write1 effs ph j) t).env s).isSome = true := by
    intro ws; induction ws with
    | nil => intro t h; exact h
    | cons w ws ih => intro t h; exact ih _ (write1_total effs ph j t w h)
  exact this _ _ h

/-- A property that every step of a fold keeps. -/
theorem fold_keeps {α β : Type} (P : β → Prop) (f : β → α → β) (hf : ∀ b a, P b → P (f b a)) :
    ∀ (L : List α) (b : β), P b → P (L.foldl f b)
  | [], _, h => h
  | a :: L, b, h => fold_keeps P f hf L (f b a) (hf b a h)

theorem travStep_or (st : LState S V) (j : Nat) :
    travStep effs body st j = st ∨ travStep effs body st j = runEff effs body .traverse j st := by
  unfold travStep; split <;> simp

theorem userStep_or (st : LState S V) (j : Nat) :
    userStep effs body st j = st ∨ userStep effs body st j = runEff effs body .user j st := by
  unfold userStep; split <;> simp

theorem createStep_or (st : LState S V) (j : Nat) :
    createStep effs body st j = st ∨ createStep effs body st j = runEff effs body .create j st := by
  unfold createStep; split <;> simp

/-- A property that every run keeps is kept by the phases of a batch and by the creation. -/
theorem phases_keep (P : LState S V → Prop)
    (h : ∀ ph j st, P st → P (runEff effs body ph j st)) (st : LState S V) (h0 : P st) :
    P (traverse effs body st) ∧ P (userPhase effs body (traverse effs body st)) ∧
      P (creation effs body st) := by
  have ht : P (traverse effs body st) := by
    apply fold_keeps P _ _ _ _ h0
    intro b a hb
    rcases travStep_or effs body b a with e | e <;> rw [e]
    · exact hb
    · exact h _ _ _ hb
  refine ⟨ht, ?_, ?_⟩
  · apply fold_keeps P _ _ _ _ ht
    intro b a hb
    rcases userStep_or effs body b a with e | e <;> rw [e]
    · exact hb
    · exact h _ _ _ hb
  · apply fold_keeps P _ _ _ _ h0
    intro b a hb
    rcases createStep_or effs body b a with e | e <;> rw [e]
    · exact hb
    · exact h _ _ _ hb

/-! ## Marks -/

theorem writes_stale_same (ph : Phase) (i j : Nat) (hm : markNow effs ph j i = false) :
    ∀ (ws : List (S × V)) (st : LState S V), (ws.foldl (write1 effs ph j) st).stale i = st.stale i
  | [], _ => rfl
  | w :: ws, st => by
    simp only [List.foldl_cons]
    rw [writes_stale_same ph i j hm ws]
    unfold write1; split
    · rfl
    · simp [hm]

theorem runEff_stale_same (ph : Phase) (i j : Nat) (hj : i ≠ j) (hm : markNow effs ph j i = false)
    (st : LState S V) : (runEff effs body ph j st).stale i = st.stale i := by
  unfold runEff; rw [writes_stale_same effs ph i j hm]; simp [setAt, hj]

/-- After the traversal and the user effects of a batch, an entry that is not a user effect is not marked
    for the batch. -/
theorem batch_clean (i : Nat) (hi : i < effs.length) (hu : userAt effs i = false) (st : LState S V) :
    (userPhase effs body (traverse effs body st)).stale i = false := by
  have htrav : (traverse effs body st).stale i = false := by
    unfold traverse
    obtain ⟨A, B, hAB⟩ := List.append_of_mem (List.mem_range.mpr hi)
    have hpw := List.pairwise_lt_range (n := effs.length)
    rw [hAB] at hpw
    have hB : ∀ b ∈ B, i < b := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1
    rw [hAB, List.foldl_append, List.foldl_cons]
    have h1 : ∀ t : LState S V, (travStep effs body t i).stale i = false := by
      intro t; unfold travStep; split
      · exact (runEff_self_clean effs body _ i t).1
      · rename_i h; simpa [hu] using h
    have h2 : ∀ (B : List Nat), (∀ b ∈ B, i < b) → ∀ t : LState S V, t.stale i = false →
        (B.foldl (travStep effs body) t).stale i = false := by
      intro B; induction B with
      | nil => intro _ t ht; exact ht
      | cons b B ih =>
        intro hB t ht
        apply ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
        have hb := hB b List.mem_cons_self
        rcases travStep_or effs body t b with e | e <;> rw [e]
        · exact ht
        · rw [runEff_stale_same effs body _ i b (by omega) (by simp [markNow, hu]; omega)]; exact ht
    exact h2 B hB _ (h1 _)
  unfold userPhase
  apply fold_keeps (fun t : LState S V => t.stale i = false) _ _ _ _ htrav
  intro t j ht
  unfold userStep; split
  · rename_i h
    have hj : i ≠ j := by
      intro e; subst e; simp [hu] at h
    rw [runEff_stale_same effs body _ i j hj rfl]; exact ht
  · exact ht

/-- Nothing is marked for a later batch: the state between two flushes. -/
def Rest (st : LState S V) : Prop := ∀ j, st.next j = false

/-- A batch keeps the invariant and ends at rest. -/
theorem batch_inv (i : Nat) (hi : i < effs.length) (hu : userAt effs i = false)
    (hc : Calm effs body i) (st : LState S V) (h : Inv effs i st) :
    Inv effs i (batch effs body st) ∧ Rest (batch effs body st) := by
  have h2 := (phases_keep effs body (Inv effs i) (fun ph j st h => runEff_inv effs body i hc ph j st h)
    st h).2.1
  have hs := batch_clean effs body i hi hu st
  exact ⟨⟨h2.total, h2.len, fun hs' _ => h2.fresh hs hs'⟩, fun _ => rfl⟩

theorem flushL_inv (i : Nat) (hi : i < effs.length) (hu : userAt effs i = false)
    (hc : Calm effs body i) : ∀ (f : Nat) (st : LState S V), Inv effs i st → Rest st →
      Inv effs i (flushL effs body f st) ∧ Rest (flushL effs body f st)
  | 0, _, h, hr => ⟨h, hr⟩
  | f + 1, st, h, hr => by
    unfold flushL; split
    · obtain ⟨a, b⟩ := batch_inv effs body i hi hu hc st h
      exact flushL_inv i hi hu hc f _ a b
    · exact ⟨h, hr⟩

/-- A property that every run and the end of a batch keep is kept by a flush. -/
theorem flushL_keeps (P : LState S V → Prop) (h : ∀ ph j st, P st → P (runEff effs body ph j st))
    (he : ∀ st, P st → P (endBatch st)) : ∀ (f : Nat) (st : LState S V), P st → P (flushL effs body f st)
  | 0, _, h0 => h0
  | f + 1, st, h0 => by
    unfold flushL; split
    · exact flushL_keeps P h he f _ (he _ (phases_keep effs body P h st h0).2.1)
    · exact h0

theorem external_inv (i : Nat) (hi : i < effs.length) (ws : List (S × V)) (st : LState S V)
    (h : Inv effs i st) : Inv effs i (external effs ws st) :=
  writes_inv effs .create i effs.length ws st h (.inl (by omega))

theorem writes_create_next (j : Nat) (st : LState S V) (hr : Rest st) :
    ∀ ws : List (S × V), Rest (ws.foldl (write1 effs .create j) st) := by
  intro ws
  apply fold_keeps Rest _ _ _ _ hr
  intro t w ht k
  unfold write1; split
  · exact ht k
  · simp [ht k, markNext]

theorem external_rest (ws : List (S × V)) (st : LState S V) (h : Rest st) :
    Rest (external effs ws st) := writes_create_next effs _ st h ws

theorem creation_rest (st : LState S V) (h : Rest st) : Rest (creation effs body st) := by
  unfold creation
  apply fold_keeps Rest _ _ _ _ h
  intro t j ht
  rcases createStep_or effs body t j with e | e <;> rw [e]
  · exact ht
  · unfold runEff
    apply writes_create_next
    intro k; simp only [setAt]; split
    · rfl
    · exact ht k

omit [DecidableEq S] [DecidableEq V] in
/-- After a flush that has completed, entry `i` has seen the current values. -/
theorem settled_seen (i : Nat) (hi : i < effs.length) (st : LState S V) (h : Inv effs i st) (hr : Rest st)
    (hp : pending effs st = false) : lastSeen i st = some ((readsAt effs i).map st.env) := by
  refine (h.fresh ?_ (hr i)).2
  unfold pending at hp
  have := List.any_eq_false.mp hp i (List.mem_range.mpr hi)
  simpa using this

/-- After `mount` an entry that is not a user effect, and that only user effects follow, has seen the
    current values, without a flush. -/
theorem creation_seen (i : Nat) (hi : i < effs.length) (hu : userAt effs i = false)
    (hafter : ∀ j, i < j → j < effs.length → userAt effs j = true)
    (hc : Calm effs body i) (st : LState S V) (h : Inv effs i st) (hr : Rest st) :
    lastSeen i (creation effs body st) =
        some ((readsAt effs i).map (creation effs body st).env) ∧
      (creation effs body st).stale i = false := by
  have hinv := (phases_keep effs body (Inv effs i) (fun ph j st h => runEff_inv effs body i hc ph j st h)
    st h).2.2
  have hs : (creation effs body st).stale i = false := by
    unfold creation
    obtain ⟨A, B, hAB⟩ := List.append_of_mem (List.mem_range.mpr hi)
    have hpw := List.pairwise_lt_range (n := effs.length)
    rw [hAB] at hpw
    have hB : ∀ b ∈ B, userAt effs b = true := fun b hb =>
      hafter b ((List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 b hb)
        (List.mem_range.mp (by rw [hAB]; simp [hb]))
    rw [hAB, List.foldl_append, List.foldl_cons]
    have h2 : ∀ (B : List Nat), (∀ b ∈ B, userAt effs b = true) → ∀ t : LState S V,
        B.foldl (createStep effs body) t = t := by
      intro B; induction B with
      | nil => intro _ t; rfl
      | cons b B ih =>
        intro hB t
        have : createStep effs body t b = t := by unfold createStep; simp [hB b List.mem_cons_self]
        rw [List.foldl_cons, this]
        exact ih (fun x hx => hB x (List.mem_cons_of_mem _ hx)) t
    rw [h2 B hB]
    unfold createStep; simp only [hu, Bool.not_false, ite_true]
    exact (runEff_self_clean effs body _ i _).1
  exact ⟨(hinv.fresh hs (creation_rest effs body st hr i)).2, hs⟩

/-! ## Sources that no effect writes -/

theorem writes_env_other (ph : Phase) (j : Nat) (s : S) :
    ∀ (ws : List (S × V)) (st : LState S V), (∀ w ∈ ws, w.1 ≠ s) →
      (ws.foldl (write1 effs ph j) st).env s = st.env s
  | [], _, _ => rfl
  | w :: ws, st, h => by
    simp only [List.foldl_cons]
    rw [writes_env_other ph j s ws _ (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    unfold write1; split
    · rfl
    · simp [Ne.symm (h w List.mem_cons_self)]

/-- No entry writes `s`. -/
def Unwritten (s : S) : Prop := ∀ i env, ∀ w ∈ body i env, w.1 ≠ s

theorem runEff_env_other (s : S) (h : Unwritten body s) (ph : Phase) (j : Nat) (st : LState S V) :
    (runEff effs body ph j st).env s = st.env s := by
  unfold runEff; rw [writes_env_other effs ph j s _ _ (h j st.env)]

theorem flushL_env (s : S) (h : Unwritten body s) (f : Nat) (st : LState S V) :
    (flushL effs body f st).env s = st.env s :=
  flushL_keeps effs body (fun t => t.env s = st.env s)
    (fun ph j t ht => by rw [runEff_env_other effs body s h]; exact ht) (fun _ h => h) f st rfl

theorem creation_env (s : S) (h : Unwritten body s) (st : LState S V) :
    (creation effs body st).env s = st.env s :=
  (phases_keep effs body (fun t => t.env s = st.env s)
    (fun ph j t ht => by rw [runEff_env_other effs body s h]; exact ht) st rfl).2.2

/-! ## Runs -/

theorem flushL_trace_prefix (f : Nat) (st : LState S V) :
    ∃ T, (flushL effs body f st).trace = st.trace ++ T :=
  flushL_keeps effs body (fun t => ∃ T, t.trace = st.trace ++ T)
    (fun ph j t ⟨T, hT⟩ => ⟨T ++ [j], by rw [runEff_trace, hT, List.append_assoc]⟩)
    (fun _ h => h) f st ⟨[], by simp⟩

/-- A marked entry runs in the next flush. -/
theorem flushL_runs (f : Nat) (st : LState S V) (i : Nat) (hi : i < effs.length)
    (hs : st.stale i = true) : ∃ A B, (flushL effs body (f + 1) st).trace = st.trace ++ A ++ i :: B := by
  have hp : pending effs st = true :=
    List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, hs⟩
  unfold flushL; rw [ite_eq_left hp]
  obtain ⟨A, B, h⟩ := batch_runs_stale effs body st i hi hs
  obtain ⟨T, hT⟩ := flushL_trace_prefix effs body f (batch effs body st)
  exact ⟨A, B ++ T, by rw [hT, h]; simp⟩

theorem creation_user_stale (env : S → Option V) (i : Nat) (hu : userAt effs i = true) :
    (creation effs body (start env)).stale i = true :=
  foldl_stale_pres (createStep effs body) i (fun st j h => createStep_stale_user effs body st i j hu h) _ _ rfl

/-- When no entry writes, one batch completes the flush. -/
theorem quiet_settles (hq : ∀ i env, body i env = []) (f : Nat) (st : LState S V) (hr : Rest st) :
    pending effs (flushL effs body (f + 1) st) = false := by
  unfold flushL; split
  · have hr' : Rest (userPhase effs body (traverse effs body st)) := by
      apply (phases_keep effs body Rest _ st hr).2.1
      intro ph j t ht k
      unfold runEff; rw [hq]
      simp only [List.foldl_nil, setAt]; split
      · rfl
      · exact ht k
    have hb : pending effs (batch effs body st) = false := by
      unfold pending; rw [List.any_eq_false]
      intro j _
      show ¬ (userPhase effs body (traverse effs body st)).next j = true
      rw [hr' j]; decide
    cases f with
    | zero => exact hb
    | succ f => unfold flushL; simp [hb]
  · rename_i h; simpa using h

/-- A flush of a machine without marks does nothing. -/
theorem flushL_idle (f : Nat) (st : LState S V) (h : pending effs st = false) :
    flushL effs body f st = st := by
  cases f with
  | zero => rfl
  | succ f => unfold flushL; simp [h]

end
end SvelteLegacy.Pkg91AnnexBLegacy14
