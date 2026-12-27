/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-14): `run` of `svelte/legacy` (legacy.api.run,
  sec-legacy-run), on the client and on the server. A component is a script that calls `run`,
  `$effect.pre`, `$effect` and assigns its state, and a template. The client half runs on the machine with
  `run` entries of SvelteLegacy/R1920BRun.lean (`creationX`, `flushX`); the server half executes the same
  script in order.
-/
import SvelteLegacy.R1920BRun
import SvelteLegacy.Pkg91AnnexBLegacy14Machine

set_option linter.unusedSectionVars false

namespace SvelteLegacy.Pkg91AnnexBLegacy14
namespace Run

open SvelteLegacy.LegacyFull
open SvelteLegacy.LegacyFull.R1920B

/-- A function given to `run` or to an effect: the state variables that it reads, and the assignments that it
    makes, as a function of the values at its start (user code, a parameter). -/
structure Fn (V : Type) where
  label : String
  reads : List String
  writes : (String → V) → List (String × V)

/-- A statement of the instance script: an assignment of a state variable, `run(fn)`, `$effect.pre(fn)`, or
    `$effect(fn)`. -/
inductive Stmt (V : Type) where
  | assign (x : String) (f : (String → V) → V)
  | run (f : Fn V)
  | pre (f : Fn V)
  | effect (f : Fn V)

/-- A component in runes mode: its state with the initial values, its script, and the state variables that the
    template shows. -/
structure Prog (V : Type) where
  vars : List (String × V)
  script : List (Stmt V)
  shows : List String

section
variable {V : Type}

/-! ## The client -/

/-- Whether a statement does its work after the template has been created. -/
def Stmt.late : Stmt V → Bool
  | .effect _ => true
  | _ => false

/-- The function of a statement. -/
def Stmt.fn : Stmt V → Fn V
  | .assign x f => { label := "", reads := [], writes := fun env => [(x, f env)] }
  | .run f | .pre f | .effect f => f

def Stmt.isRun : Stmt V → Bool
  | .run _ => true
  | _ => false

/-- The kind of the entry of a statement: `run(fn)` creates an effect of kind `pre` (legacy.api.run). -/
def Stmt.kind : Stmt V → EKind
  | .assign .. => .script
  | .run _ | .pre _ => .pre
  | .effect _ => .user

/-- The statements that run during the script, in order. -/
def Prog.early (p : Prog V) : List (Stmt V) := p.script.filter (!·.late)

/-- An entry of the machine: a statement, or the template. -/
def Prog.entries (p : Prog V) : List (Option (Stmt V)) :=
  p.early.map some ++ [none] ++ (p.script.filter (·.late)).map some

/-- The position of the template. -/
def Prog.tpl (p : Prog V) : Nat := p.early.length

def Prog.effs (p : Prog V) : List (Eff String) :=
  p.entries.map fun
    | some s => ⟨s.kind, s.fn.reads⟩
    | none => ⟨.render, p.shows⟩

variable [Inhabited V]

def value (env : String → Option V) (s : String) : V := (env s).getD default

def Prog.body (p : Prog V) (i : Nat) (env : String → Option V) : List (String × V) :=
  match p.entries[i]? with
  | some (some s) => s.fn.writes (value env)
  | _ => []

def Prog.isRun (p : Prog V) (i : Nat) : Bool :=
  match p.entries[i]? with
  | some (some s) => s.isRun
  | _ => false

def Prog.env0 (p : Prog V) (x : String) : V := (p.vars.lookup x).getD default

variable [DecidableEq V]

/-- The state of the machine, and the entries that gave the warning (legacy.api.run-recursive). -/
abbrev St (V : Type) := LState String V × List Nat

/-- `mount` (sec-mount): the script runs, then the template is created. -/
def Prog.mount (p : Prog V) : St V :=
  creationX p.effs p.body p.isRun (start fun x => some (p.env0 x), [])

/-- Assignments of an event handler. -/
def Prog.write (p : Prog V) (ws : List (String × V)) (st : St V) : St V := (external p.effs ws st.1, st.2)

/-- `flushSync()` (sec-flush). -/
def Prog.flush (p : Prog V) (st : St V) : St V := flushX p.effs p.body p.isRun rounds st

/-! ## The server -/

/-- The server: the values of the variables, and the calls so far with the values that they read. -/
structure SSt (V : Type) where
  env : String → V
  calls : List (String × List V)

/-- Assignments in order. -/
def store (env : String → V) (ws : List (String × V)) : String → V :=
  ws.foldl (fun env w s => if s = w.1 then w.2 else env s) env

/-- A statement of the script on the server: `run(fn)` calls `fn` (legacy.api.run); effects do nothing
    (sec-effects). -/
def sstep (st : SSt V) : Stmt V → SSt V
  | .assign x f => { st with env := store st.env [(x, f st.env)] }
  | .run f => { env := store st.env (f.writes st.env), calls := st.calls ++ [(f.label, f.reads.map st.env)] }
  | .pre _ | .effect _ => st

/-- The script on the server. -/
def Prog.server (p : Prog V) : SSt V := p.script.foldl sstep ⟨p.env0, []⟩

/-! ## The runs of the machine with `run` entries -/

theorem agree_setAt {i : Nat} {a b : LState String V} (h : AgreeX i a b) (x y : Bool) :
    AgreeX i { a with stale := setAt a.stale i x, next := setAt a.next i y } b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, fun j hj => by simp [setAt, hj, h5 j hj]⟩

variable (effs : List (Eff String)) (body : Nat → (String → Option V) → List (String × V)) (isRun : Nat → Bool)

/-- A run of either kind of entry agrees with a run of the legacy machine except on the marks of the entry
    itself. -/
theorem runX_agree (ph : Phase) (i : Nat) (p : St V) :
    AgreeX i (runX effs body isRun ph i p).1 (runEff effs body ph i p.1) := by
  have h : AgreeX i (runBody effs body ph i p.1) (runEff effs body ph i p.1) := by
    rw [runEff_pre1]
    exact (writesRun_agree effs ph i (p.1.deps i) (body i p.1.env) (pre1 effs i p.1) (pre1 effs i p.1)
      ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩).1
  unfold runX; split
  · simp only [runRun]
    split
    · exact agree_setAt h _ _
    · split
      · exact agree_setAt h _ _
      · exact h
  · simp only [runRunes]
    split
    · exact h
    · split
      · exact agree_setAt h _ _
      · exact h

theorem runX_trace (ph : Phase) (i : Nat) (p : St V) :
    (runX effs body isRun ph i p).1.trace = p.1.trace ++ [i] := by
  rw [(runX_agree effs body isRun ph i p).2.2.1, runEff_trace]

/-- The runs keep `Inv` for an entry that writes nothing it reads. -/
theorem runX_inv (r : Nat) (hc : Calm effs body r) (ph : Phase) (i : Nat) (p : St V) (h : Inv effs r p.1) :
    Inv effs r (runX effs body isRun ph i p).1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := runX_agree effs body isRun ph i p
  have hb := runEff_inv effs body r hc ph i p.1 h
  have hl : lastSeen r (runX effs body isRun ph i p).1 = lastSeen r (runEff effs body ph i p.1) := by
    unfold lastSeen; rw [h3, h4]
  refine ⟨by rw [h1]; exact hb.total, by rw [h3, h4]; exact hb.len, fun hs hn => ?_⟩
  rw [h1, h2, hl]
  by_cases e : r = i
  · subst e
    exact hb.fresh (runEff_self_clean effs body ph r p.1).1 (runEff_self_clean effs body ph r p.1).2
  · exact hb.fresh (by rw [← (h5 r e).1]; exact hs) (by rw [← (h5 r e).2]; exact hn)

theorem createStepX_or (p : St V) (i : Nat) :
    (userAt effs i = true ∧ createStepX effs body isRun p i = p) ∨
      (userAt effs i = false ∧ createStepX effs body isRun p i = runX effs body isRun .create i p) := by
  unfold createStepX; cases userAt effs i <;> simp

theorem creationX_trace : ∀ (L : List Nat) (p : St V),
    (L.foldl (createStepX effs body isRun) p).1.trace = p.1.trace ++ L.filter fun i => !userAt effs i
  | [], p => by simp
  | i :: L, p => by
    rw [List.foldl_cons, creationX_trace L]
    rcases createStepX_or effs body isRun p i with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · simp [h]
    · rw [runX_trace]; simp [h]

/-- Every source exists, and every entry has recorded sources among its reads; after `mount` the entries that
    are not user effects have recorded all of them. -/
theorem creationX_deps : ∀ (L : List Nat) (p : St V), (∀ s, (p.1.env s).isSome = true) →
    (∀ i, p.1.deps i = [] ∨ p.1.deps i = readsAt effs i) →
    let q := L.foldl (createStepX effs body isRun) p
    (∀ s, (q.1.env s).isSome = true) ∧ (∀ i, q.1.deps i = [] ∨ q.1.deps i = readsAt effs i) ∧
      ∀ i, (i ∈ L ∧ userAt effs i = false) ∨ p.1.deps i = readsAt effs i → q.1.deps i = readsAt effs i
  | [], p, h1, h2 => ⟨h1, h2, fun i h => by simpa using h⟩
  | j :: L, p, h1, h2 => by
    simp only [List.foldl_cons]
    rcases createStepX_or effs body isRun p j with ⟨hu, e⟩ | ⟨hu, e⟩ <;> rw [e]
    · obtain ⟨a, b, c⟩ := creationX_deps L p h1 h2
      refine ⟨a, b, fun i h => c i ?_⟩
      rcases h with ⟨hm, hi⟩ | h
      · rcases List.mem_cons.mp hm with rfl | hm
        · rw [hu] at hi; cases hi
        · exact .inl ⟨hm, hi⟩
      · exact .inr h
    · obtain ⟨g1, g2, _, _, _⟩ := runX_agree effs body isRun .create j p
      have hdj : (runX effs body isRun .create j p).1.deps j = readsAt effs j := by
        rw [g2, runEff_deps_self, filter_all p.1 h1]
      have hdo : ∀ i, i ≠ j → (runX effs body isRun .create j p).1.deps i = p.1.deps i := by
        intro i hi; rw [g2, runEff_deps_other effs body _ _ _ _ hi]
      have ht : ∀ s, ((runX effs body isRun .create j p).1.env s).isSome = true := by
        rw [g1]; exact runEff_total effs body .create j p.1 h1
      obtain ⟨a, b, c⟩ := creationX_deps L _ ht (fun i => by
        by_cases hi : i = j
        · subst hi; exact .inr hdj
        · rw [hdo i hi]; exact h2 i)
      refine ⟨a, b, fun i h => c i ?_⟩
      by_cases hi : i = j
      · subst hi; exact .inr hdj
      · rcases h with ⟨hm, hu'⟩ | h
        · rcases List.mem_cons.mp hm with e | hm
          · exact absurd e hi
          · exact .inl ⟨hm, hu'⟩
        · right; rw [hdo i hi]; exact h

theorem writes_env_of_unchanged (ph : Phase) (i j : Nat) (hdep : List String) :
    ∀ (ws : List (String × V)) (st : LState String V), st.deps j = hdep →
      (∀ s ∈ effSigs st.env ws, s ∉ hdep) →
      (ws.foldl (write1 effs ph i) st).stale j = st.stale j ∧ (ws.foldl (write1 effs ph i) st).next j = st.next j
  | [], _, _, _ => ⟨rfl, rfl⟩
  | w :: ws, st, hd, h => by
    rw [effSigs_cons] at h
    simp only [List.foldl_cons]
    by_cases hw : st.env w.1 = some w.2
    · rw [ite_eq_left hw] at h
      have e : write1 effs ph i st w = st := by unfold write1; rw [ite_eq_left hw]
      rw [e]; exact writes_env_of_unchanged ph i j hdep ws st hd h
    · rw [ite_eq_right hw] at h
      have h1 : w.1 ∉ st.deps j := by rw [hd]; exact h _ List.mem_cons_self
      obtain ⟨m1, m2⟩ := write1_unrecorded effs ph i j st w h1
      have henv : (write1 effs ph i st w).env = fun s => if s = w.1 then some w.2 else st.env s := by
        unfold write1; rw [ite_eq_right hw]
      obtain ⟨a, b⟩ := writes_env_of_unchanged ph i j hdep ws (write1 effs ph i st w)
        (by rw [write1_deps]; exact hd)
        (by rw [henv]; exact fun s hs => h s (List.mem_cons_of_mem _ hs))
      exact ⟨a.trans m1, b.trans m2⟩

/-- An entry whose sources no entry writes, and that is not marked, does not run in a flush. -/
theorem flushL_not_run (r : Nat) (hw : ∀ i env, ∀ w ∈ body i env, w.1 ∉ readsAt effs r)
    (f : Nat) (st : LState String V) (hs : st.stale r = false) (hn : st.next r = false)
    (hd : ∀ s ∈ st.deps r, s ∈ readsAt effs r) :
    ∃ T, (flushL effs body f st).trace = st.trace ++ T ∧ r ∉ T := by
  have hstep : ∀ ph j (t : LState String V), j ≠ r → (t.stale r = false ∧ t.next r = false ∧
      (∀ s ∈ t.deps r, s ∈ readsAt effs r)) →
      ((runEff effs body ph j t).stale r = false ∧ (runEff effs body ph j t).next r = false ∧
        (∀ s ∈ (runEff effs body ph j t).deps r, s ∈ readsAt effs r)) := by
    intro ph j t hj ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold runEff
      rw [(writes_env_of_unchanged effs ph j r (t.deps r) _ _ (by simp [setAt, Ne.symm hj]) ?_).1]
      · simp [setAt, Ne.symm hj, h1]
      · intro s hs hsd
        obtain ⟨w, hw', rfl⟩ := effSigs_sub _ _ s hs
        exact hw j _ w hw' (h3 _ hsd)
    · unfold runEff
      rw [(writes_env_of_unchanged effs ph j r (t.deps r) _ _ (by simp [setAt, Ne.symm hj]) ?_).2]
      · simp [setAt, Ne.symm hj, h2]
      · intro s hs hsd
        obtain ⟨w, hw', rfl⟩ := effSigs_sub _ _ s hs
        exact hw j _ w hw' (h3 _ hsd)
    · rw [runEff_deps_other effs body ph j r t (Ne.symm hj)]; exact h3
  let P : LState String V → Prop := fun t => (t.stale r = false ∧ t.next r = false ∧
    (∀ s ∈ t.deps r, s ∈ readsAt effs r)) ∧ ∃ T, t.trace = st.trace ++ T ∧ r ∉ T
  have hrun : ∀ ph j t, j ≠ r → P t → P (runEff effs body ph j t) := by
    intro ph j t hj ⟨a, T, hT, hr⟩
    exact ⟨hstep ph j t hj a, T ++ [j], by rw [runEff_trace, hT, List.append_assoc],
      by simp [hr, Ne.symm hj]⟩
  have hbatch : ∀ t, P t → P (batch effs body t) := by
    intro t ht
    have h1 : P (traverse effs body t) := by
      apply fold_keeps P _ _ _ _ ht
      intro t j ht
      by_cases hj : j = r
      · subst hj
        have : travStep effs body t j = t := by unfold travStep; simp [ht.1.1]
        rw [this]; exact ht
      · rcases travStep_or effs body t j with e | e <;> rw [e]
        · exact ht
        · exact hrun _ _ _ hj ht
    have h2 : P (userPhase effs body (traverse effs body t)) := by
      apply fold_keeps P _ _ _ _ h1
      intro t j ht
      by_cases hj : j = r
      · subst hj
        have : userStep effs body t j = t := by unfold userStep; simp [ht.1.1]
        rw [this]; exact ht
      · rcases userStep_or effs body t j with e | e <;> rw [e]
        · exact ht
        · exact hrun _ _ _ hj ht
    exact ⟨⟨h2.1.2.1, rfl, h2.1.2.2⟩, h2.2⟩
  have : ∀ f t, P t → P (flushL effs body f t) := by
    intro f; induction f with
    | zero => intro t h; exact h
    | succ f ih => intro t h; unfold flushL; split
                   · exact ih _ (hbatch t h)
                   · exact h
  exact (this f st ⟨⟨hs, hn, hd⟩, [], by simp, by simp⟩).2

end

/-! ## The requirement -/

section
variable {V : Type} [Inhabited V] [DecidableEq V] (p : Prog V)

/-- The effects that are not created by `run` assign no variable that they read. (Such an effect runs again by
    ScheduleSelfInvalidation, sec-scheduleselfinvalidation, which is not a matter of `run`.) -/
def Prog.Tame : Prop := ∀ s ∈ p.script, s.isRun = false → ∀ env, ∀ w ∈ s.fn.writes env, w.1 ∉ s.fn.reads

theorem entries_early (j : Nat) (hj : j < p.early.length) : p.entries[j]? = some (some p.early[j]) := by
  unfold Prog.entries
  rw [List.append_assoc, List.getElem?_append_left (by simpa using hj)]; simp [hj]

theorem entries_tpl : p.entries[p.tpl]? = some none := by
  unfold Prog.entries
  rw [List.append_assoc, List.getElem?_append_right (by simp [Prog.tpl])]; simp [Prog.tpl]

theorem effs_get (j : Nat) : p.effs[j]? = (p.entries[j]?).map fun
    | some s => ⟨s.kind, s.fn.reads⟩
    | none => ⟨.render, p.shows⟩ := by unfold Prog.effs; rw [List.getElem?_map]

theorem run_reads (r : Nat) (f : Fn V) (h : p.entries[r]? = some (some (.run f))) :
    readsAt p.effs r = f.reads ∧ userAt p.effs r = false ∧ p.isRun r = true := by
  refine ⟨by unfold readsAt; rw [effs_get, h]; rfl, by unfold userAt; rw [effs_get, h]; rfl, ?_⟩
  unfold Prog.isRun; rw [h]; rfl

theorem entries_mem (j : Nat) (s : Stmt V) (h : p.entries[j]? = some (some s)) : s ∈ p.script := by
  have := List.mem_of_getElem? h
  unfold Prog.entries Prog.early at this
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_singleton] at this
  rcases this with (⟨a, ⟨ha, _⟩, e⟩ | e) | ⟨a, ⟨ha, _⟩, e⟩
  · cases e; exact ha
  · cases e
  · cases e; exact ha

/-- A call `run(fn)` in the script: its entry is before the template. -/
theorem run_entry (f : Fn V) (h : Stmt.run f ∈ p.script) :
    ∃ r, r < p.tpl ∧ p.entries[r]? = some (some (.run f)) := by
  have : Stmt.run f ∈ p.early := List.mem_filter.mpr ⟨h, rfl⟩
  obtain ⟨r, hr, e⟩ := List.getElem_of_mem this
  exact ⟨r, hr, by rw [entries_early p r hr, e]⟩

theorem tpl_lt' : p.tpl < p.effs.length := by
  unfold Prog.effs Prog.entries Prog.tpl; simp

theorem userAt_early (j : Nat) (hj : j ≤ p.tpl) : userAt p.effs j = false := by
  unfold userAt; rw [effs_get]
  rcases Nat.lt_or_eq_of_le hj with h | h
  · rw [entries_early p j h]
    have := (List.mem_filter.mp (List.getElem_mem h : p.early[j] ∈ p.early)).2
    cases hs : p.early[j] with
    | effect f => rw [hs] at this; simp [Stmt.late] at this
    | _ => simp [Stmt.kind, EKind.isUser]
  · rw [h, entries_tpl]; rfl

theorem userAt_late (j : Nat) (h1 : p.tpl < j) (h2 : j < p.effs.length) : userAt p.effs j = true := by
  unfold userAt; rw [effs_get]
  have hj : j < p.entries.length := by simpa [Prog.effs] using h2
  unfold Prog.entries Prog.tpl at *
  rw [List.append_assoc, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map]
  obtain ⟨m, hm⟩ : ∃ m, j - p.early.length = m + 1 := ⟨j - p.early.length - 1, by omega⟩
  rw [hm, List.singleton_append, List.getElem?_cons_succ]
  simp only [List.length_append, List.length_map, List.length_singleton] at hj
  have hlt : m < (p.script.filter (·.late)).length := by omega
  have := (List.mem_filter.mp (List.getElem_mem hlt)).2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
  cases hs : (p.script.filter (·.late))[m] with
  | effect f => rfl
  | _ => rw [hs] at this; simp [Stmt.late] at this

theorem noSelf (h : p.Tame) : NoSelf p.effs p.body p.isRun := by
  intro i hi env w hw
  unfold Prog.body at hw
  split at hw
  · rename_i s hs
    have hr : readsAt p.effs i = s.fn.reads := by unfold readsAt; rw [effs_get, hs]; rfl
    rw [hr]
    unfold Prog.isRun at hi; rw [hs] at hi
    exact h s (entries_mem p i s hs) hi _ w hw
  · exact absurd hw List.not_mem_nil

/-- The states of the component after `mount`, after assignments of event handlers and after flushes. -/
inductive Reach : St V → Prop where
  | mount : Reach p.mount
  | write (ws : List (String × V)) (st : St V) : Reach st → Reach (p.write ws st)
  | flush (st : St V) : Reach st → Reach (p.flush st)

theorem ranInv_flush (h : p.Tame) : ∀ (f : Nat) (st : St V), RanInv p.effs p.isRun st.1 →
    RanInv p.effs p.isRun (flushX p.effs p.body p.isRun f st).1
  | 0, _, hr => hr
  | f + 1, st, hr => by
    unfold flushX; split
    · exact ranInv_flush h f _ (batchX_eq p.effs p.body p.isRun (noSelf p h) st hr).2
    · exact hr

theorem runX_rest (i : Nat) (st : St V) (h : Rest st.1) :
    Rest (runX p.effs p.body p.isRun .create i st).1 := by
  intro j
  by_cases hj : j = i
  · subst hj
    have hb : (runBody p.effs p.body .create j st.1).next j = false := by
      have := (writesRun_agree p.effs .create j (st.1.deps j) (p.body j st.1.env) (pre1 p.effs j st.1)
        (pre1 p.effs j st.1) ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩).2.2
      unfold runBody; rw [this]; simp [pre1, setAt, markNext]
    unfold runX; split
    · simp only [runRun]
      split
      · simp [setAt]
      · split
        · simp [setAt, markNext]
        · exact hb
    · simp only [runRunes]
      split
      · exact hb
      · split
        · simp [setAt, markNext]
        · exact hb
  · rw [((runX_agree p.effs p.body p.isRun .create i st).2.2.2.2 j hj).2]
    unfold runEff
    exact writes_create_next p.effs i _ (fun k => by
      simp only [setAt]; split
      · rfl
      · exact h k) _ j

theorem flushL_rest (effs : List (Eff String)) (body : Nat → (String → Option V) → List (String × V)) :
    ∀ (f : Nat) (st : LState String V), Rest st → Rest (flushL effs body f st)
  | 0, _, h => h
  | f + 1, st, h => by
    unfold flushL; split
    · exact flushL_rest effs body f _ (fun _ => rfl)
    · exact h

theorem mount_ran : RanInv p.effs p.isRun p.mount.1 ∧ Rest p.mount.1 := by
  constructor
  · obtain ⟨a, b, c⟩ := creationX_deps p.effs p.body p.isRun (List.range p.effs.length)
      (start fun x => some (p.env0 x), []) (fun _ => rfl) (fun _ => .inl rfl)
    refine ⟨a, fun i hi => c i (.inl ?_), fun i s hs => ?_⟩
    · unfold Prog.isRun at hi
      split at hi
      · rename_i s hs
        cases s with
        | run f =>
          refine ⟨List.mem_range.mpr ?_, (run_reads p i f hs).2.1⟩
          have := (List.getElem?_eq_some_iff.mp hs).1
          simpa [Prog.effs] using this
        | _ => simp [Stmt.isRun] at hi
      · cases hi
    · rcases b i with e | e
      · have e' : p.mount.1.deps i = [] := e
        rw [e'] at hs; exact absurd hs List.not_mem_nil
      · have e' : p.mount.1.deps i = readsAt p.effs i := e
        rw [e'] at hs; exact hs
  · unfold Prog.mount creationX
    refine fold_keeps (fun q : St V => Rest q.1) _ (fun q i hq => ?_) _ _ (fun _ => rfl)
    rcases createStepX_or p.effs p.body p.isRun q i with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact hq
    · exact runX_rest p i q hq

theorem reach_ran (h : p.Tame) (st : St V) (hst : Reach p st) :
    RanInv p.effs p.isRun st.1 ∧ Rest st.1 := by
  induction hst with
  | mount => exact mount_ran p
  | write ws st _ ih =>
    refine ⟨⟨?_, ?_, ?_⟩, external_rest _ ws st.1 ih.2⟩
    · exact writes_isSome p.effs .create _ ws st.1 ih.1.1
    · intro i hi
      show (external p.effs ws st.1).deps i = _
      unfold external; rw [writes_deps]; exact ih.1.2.1 i hi
    · intro i s hs
      have hs' : s ∈ (external p.effs ws st.1).deps i := hs
      unfold external at hs'; rw [writes_deps] at hs'; exact ih.1.2.2 i s hs'
  | flush st _ ih =>
    refine ⟨ranInv_flush p h rounds st ih.1, ?_⟩
    show Rest (flushX _ _ _ rounds st).1
    rw [flushX_eq p.effs p.body p.isRun (noSelf p h) rounds st ih.1]
    exact flushL_rest _ _ _ _ ih.2

theorem reach_inv (h : p.Tame) (r : Nat) (f : Fn V) (hr : p.entries[r]? = some (some (.run f)))
    (hc : ∀ env, ∀ w ∈ f.writes env, w.1 ∉ f.reads) (st : St V) (hst : Reach p st) :
    Inv p.effs r st.1 := by
  obtain ⟨e1, e2, _⟩ := run_reads p r f hr
  have hlt : r < p.effs.length := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    simpa [Prog.effs] using this
  have hcalm : Calm p.effs p.body r := by
    intro env w hw
    rw [e1]; unfold Prog.body at hw; rw [hr] at hw; exact hc _ w hw
  induction hst with
  | mount =>
    unfold Prog.mount creationX
    refine fold_keeps (fun q : St V => Inv p.effs r q.1) _ (fun q i hq => ?_) _ _
      ⟨fun _ => rfl, rfl, fun h => by simp [start] at h⟩
    rcases createStepX_or p.effs p.body p.isRun q i with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact hq
    · exact runX_inv p.effs p.body p.isRun r hcalm .create i q hq
  | write ws st _ ih => exact external_inv p.effs r hlt ws st.1 ih
  | flush st hst ih =>
    show Inv p.effs r (flushX _ _ _ rounds st).1
    rw [flushX_eq p.effs p.body p.isRun (noSelf p h) rounds st (reach_ran p h st hst).1]
    exact (flushL_inv p.effs p.body r hlt e2 hcalm rounds st.1 ih (reach_ran p h st hst).2).1

/-- **`run` during `mount`** (legacy.api.run: `fn` runs before the DOM of the component is created). `mount` runs every
    statement of the script that is not an `$effect` and then creates the template, each exactly once and in
    order. So `fn` has been called once, at its place in the script, before the template exists. -/
theorem run_mount (f : Fn V) (h : Stmt.run f ∈ p.script) :
    p.mount.1.trace = List.range (p.tpl + 1) ∧
    ∃ r A B, p.entries[r]? = some (some (.run f)) ∧ p.mount.1.trace = A ++ r :: B ∧
      p.tpl ∈ B ∧ p.tpl ∉ A ∧ r ∉ A ∧ r ∉ B := by
  have ht : p.mount.1.trace = List.range (p.tpl + 1) := by
    unfold Prog.mount creationX
    rw [creationX_trace]
    show [] ++ _ = _
    obtain ⟨n, hn⟩ : ∃ n, p.effs.length = p.tpl + 1 + n := ⟨p.effs.length - (p.tpl + 1), by have := tpl_lt' p; omega⟩
    rw [List.nil_append, hn, List.range_add, List.filter_append]
    have e1 : (List.range (p.tpl + 1)).filter (fun i => !userAt p.effs i) = List.range (p.tpl + 1) := by
      rw [List.filter_eq_self]
      intro x hx
      rw [userAt_early p x (by have := List.mem_range.mp hx; omega)]; rfl
    have e2 : ((List.range n).map (p.tpl + 1 + ·)).filter (fun i => !userAt p.effs i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hy := List.mem_range.mp hy
      rw [userAt_late p _ (by omega) (by omega)]; decide
    rw [e1, e2, List.append_nil]
  refine ⟨ht, ?_⟩
  obtain ⟨r, hr, he⟩ := run_entry p f h
  have hnd := List.nodup_range (n := p.tpl + 1)
  have hpw := List.pairwise_lt_range (n := p.tpl + 1)
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (List.mem_range.mpr (by omega : r < p.tpl + 1))
  rw [hAB] at hnd hpw
  have hA : ∀ a ∈ A, a < r := fun a ha => (List.pairwise_append.mp hpw).2.2 a ha r List.mem_cons_self
  have hB : ∀ b ∈ B, r < b := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1
  refine ⟨r, A, B, he, by rw [ht, hAB], ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : p.tpl ∈ A ++ r :: B := by rw [← hAB]; exact List.mem_range.mpr (by omega)
    rcases List.mem_append.mp this with h | h
    · have := hA _ h; omega
    · rcases List.mem_cons.mp h with h | h
      · omega
      · exact h
  · have := hA _ h; omega
  · have := hA _ h; omega
  · have := hB _ h; omega

/-- **`run` again** (legacy.api.run: `fn` runs again whenever a signal it read changes, before the DOM is updated).
    In every state of the component, when assignments change the value of a variable that `fn` read
    (`effSigs` are the variables whose value they change), the next flush runs `fn`, and the template has not
    been updated in this flush before that. -/
theorem run_again (h : p.Tame) (r : Nat) (f : Fn V) (hr : p.entries[r]? = some (some (.run f)))
    (hrt : r < p.tpl) (st : St V) (hst : Reach p st) (ws : List (String × V))
    (hch : ∃ s ∈ effSigs st.1.env ws, s ∈ f.reads) :
    ∃ A B, (p.flush (p.write ws st)).1.trace = st.1.trace ++ A ++ r :: B ∧ p.tpl ∉ A := by
  obtain ⟨e1, e2, e3⟩ := run_reads p r f hr
  have hlt : r < p.effs.length := Nat.lt_trans hrt (tpl_lt' p)
  have hran := (reach_ran p h st hst).1
  have hran' := (reach_ran p h _ (Reach.write ws st hst)).1
  have hs : (p.write ws st).1.stale r = true := by
    obtain ⟨s, hs, hm⟩ := hch
    exact (external_stale_iff p.effs ws st.1 r hlt).mpr
      (.inr ⟨s, hs, by rw [hran.2.1 r e3, e1]; exact hm⟩)
  have hf : (p.flush (p.write ws st)).1 = flushL p.effs p.body (999 + 1) (p.write ws st).1 :=
    flushX_eq p.effs p.body p.isRun (noSelf p h) rounds _ hran'
  have hp : pending p.effs (p.write ws st).1 = true :=
    List.any_eq_true.mpr ⟨r, List.mem_range.mpr hlt, hs⟩
  have htr : (p.write ws st).1.trace = st.1.trace := writes_trace p.effs .create _ ws st.1
  obtain ⟨A, B, hAB⟩ := batch_runs_stale p.effs p.body _ r hlt hs
  obtain ⟨T1, T2, hT, _, hp1, _, _, hu2⟩ := batch_once p.effs p.body (p.write ws st).1
  have hrT : r ∈ T1 := by
    have : A ++ r :: B = T1 ++ T2 := by
      rw [hAB, List.append_assoc, List.append_assoc] at hT
      exact List.append_cancel_left hT
    have : r ∈ T1 ++ T2 := by rw [← this]; simp
    rcases List.mem_append.mp this with h | h
    · exact h
    · rw [hu2 r h] at e2; cases e2
  obtain ⟨A1, B1, rfl⟩ := List.append_of_mem hrT
  obtain ⟨T, hT'⟩ := flushL_trace_prefix p.effs p.body 999 (batch p.effs p.body (p.write ws st).1)
  refine ⟨A1, B1 ++ T2 ++ T, ?_, fun ht => ?_⟩
  · rw [hf]; unfold flushL; rw [ite_eq_left hp, hT', hT, htr]; simp
  · have := (List.pairwise_append.mp hp1).2.2 _ ht r List.mem_cons_self
    omega

/-- **Not otherwise** (legacy.api.run): when the assignments change no variable that `fn` read, `fn` was up to date,
    and no function of the component assigns such a variable, the next flush does not run `fn`. -/
theorem run_not_again (h : p.Tame) (r : Nat) (f : Fn V) (hr : p.entries[r]? = some (some (.run f)))
    (hrt : r < p.tpl) (st : St V) (hst : Reach p st) (hup : st.1.stale r = false) (ws : List (String × V))
    (hch : ∀ s ∈ effSigs st.1.env ws, s ∉ f.reads)
    (hw : ∀ s ∈ p.script, ∀ env, ∀ w ∈ s.fn.writes env, w.1 ∉ f.reads) :
    ∃ T, (p.flush (p.write ws st)).1.trace = st.1.trace ++ T ∧ r ∉ T := by
  obtain ⟨e1, _, e3⟩ := run_reads p r f hr
  have hlt : r < p.effs.length := Nat.lt_trans hrt (tpl_lt' p)
  obtain ⟨hran, hrest⟩ := reach_ran p h st hst
  obtain ⟨hran', hrest'⟩ := reach_ran p h _ (Reach.write ws st hst)
  have hs : (p.write ws st).1.stale r = false := by
    cases e : (p.write ws st).1.stale r with
    | false => rfl
    | true =>
      rcases (external_stale_iff p.effs ws st.1 r hlt).mp e with h' | ⟨s, hs, hm⟩
      · rw [hup] at h'; cases h'
      · rw [hran.2.1 r e3, e1] at hm; exact absurd hm (hch s hs)
  have hbody : ∀ i env, ∀ w ∈ p.body i env, w.1 ∉ readsAt p.effs r := by
    intro i env w hm
    rw [e1]
    unfold Prog.body at hm
    split at hm
    · rename_i s hs; exact hw s (entries_mem p i s hs) _ w hm
    · exact absurd hm List.not_mem_nil
  obtain ⟨T, hT, hrT⟩ := flushL_not_run p.effs p.body r hbody rounds (p.write ws st).1 hs (hrest' r) (hran'.2.2 r)
  refine ⟨T, ?_, hrT⟩
  have hf : (p.flush (p.write ws st)).1 = flushL p.effs p.body rounds (p.write ws st).1 :=
    flushX_eq p.effs p.body p.isRun (noSelf p h) rounds _ hran'
  rw [hf, hT]
  congr 1
  exact writes_trace p.effs .create _ ws st.1

/-- **`fn` has seen every change** (legacy.api.run), also those that other functions of the component make during a
    flush: in every state without pending effects, the last run of `fn` read the current values. (For a
    function that assigns no variable that it reads; the others are legacy.api.run-recursive.) -/
theorem run_current (h : p.Tame) (r : Nat) (f : Fn V) (hr : p.entries[r]? = some (some (.run f)))
    (hc : ∀ env, ∀ w ∈ f.writes env, w.1 ∉ f.reads) (st : St V) (hst : Reach p st)
    (hp : pending p.effs st.1 = false) : lastSeen r st.1 = some (f.reads.map st.1.env) := by
  have hlt : r < p.effs.length := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    simpa [Prog.effs] using this
  rw [← (run_reads p r f hr).1]
  exact settled_seen p.effs r hlt st.1 (reach_inv p h r f hr hc st hst) (reach_ran p h st hst).2 hp

/-- **`run` on the server** (legacy.api.run: `fn` is called once, immediately). Rendering calls exactly the functions
    given to `run`, one time each, in the order of the script; and for each call `run(fn)`, with `A` before
    it and `B` after it in the script, `fn` reads the values after `A`, and `B` starts from the values that
    `fn` has assigned. -/
theorem run_server :
    p.server.calls.map (·.1) = p.script.filterMap (fun | .run f => some f.label | _ => none) ∧
    ∀ A B f, p.script = A ++ Stmt.run f :: B →
      let before := A.foldl sstep ⟨p.env0, []⟩
      p.server = B.foldl sstep
        ⟨store before.env (f.writes before.env), before.calls ++ [(f.label, f.reads.map before.env)]⟩ := by
  constructor
  · have : ∀ (l : List (Stmt V)) (st : SSt V), (l.foldl sstep st).calls.map (·.1) =
        st.calls.map (·.1) ++ l.filterMap (fun | .run f => some f.label | _ => none) := by
      intro l; induction l with
      | nil => simp
      | cons s l ih =>
        intro st
        rw [List.foldl_cons, ih]
        cases s <;> simp [sstep]
    have := this p.script ⟨p.env0, []⟩
    simpa [Prog.server] using this
  · intro A B f h
    unfold Prog.server; rw [h, List.foldl_append]; rfl

end
end Run
end SvelteLegacy.Pkg91AnnexBLegacy14
