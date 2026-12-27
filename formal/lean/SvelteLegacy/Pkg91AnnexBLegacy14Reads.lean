/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-14): `run` of `svelte/legacy` with functions that do not
  read the same variables in every run (legacy.api.run, sec-legacy-run: `fn` runs again "whenever a signal
  it read changes"). The machine is that of SvelteLegacy/LegacyFullLifecycle.lean (sec-processbatch,
  sec-markreactions), except that the reads of an entry are a function of the values: a run records what
  it has read (sec-commitdependencies), and only that.
-/
import SvelteLegacy.Pkg91AnnexBLegacy14Run

set_option linter.unusedSectionVars false

namespace SvelteLegacy.Pkg91AnnexBLegacy14
namespace Reads

open SvelteLegacy.LegacyFull (Phase setAt markNext)

/-- An entry of the effect tree: a function given to `run` (`isRun`), to `$effect.pre` or to `$effect` (`user`),
    or the template. What it reads and assigns are functions of the values at its start (user code,
    parameters). -/
structure Ent (V : Type) where
  label : String
  user : Bool := false
  isRun : Bool := false
  reads : (String → V) → List String
  writes : (String → V) → List (String × V)

/-- A component: its state, its script (calls of `run`, `$effect.pre` and `$effect`), and the variables that
    the template shows. -/
structure Prog (V : Type) where
  vars : List (String × V)
  script : List (Ent V)
  shows : List String

section
variable {V : Type}

/-- The template (sec-mount): a render effect. -/
def Prog.template (p : Prog V) : Ent V := { label := "", reads := fun _ => p.shows, writes := fun _ => [] }

/-- The entries in tree order: `$effect`s wait until the template has been created
    (reactivity.effect.user-after-mount). -/
def Prog.entries (p : Prog V) : List (Ent V) :=
  p.script.filter (!·.user) ++ p.template :: p.script.filter (·.user)

/-- The position of the template. -/
def Prog.tpl (p : Prog V) : Nat := (p.script.filter (!·.user)).length

/-- The state: the values, the marks for the current and for the next batch, the variables that the last run
    of each entry read, the runs with the values that they read, and the values at the start of the last
    run of each entry. -/
structure St (V : Type) where
  env : String → V
  stale : Nat → Bool
  next : Nat → Bool
  deps : Nat → List String
  trace : List (Nat × List V)
  last : Nat → Option (String → V)

variable (es : List (Ent V))

def userAt (j : Nat) : Bool := ((es[j]?).map (·.user)).getD false
def runAt (j : Nat) : Bool := ((es[j]?).map (·.isRun)).getD false

/-- Whether a write by entry `i` makes entry `j` run in the current batch (sec-markreactions,
    sec-processbatch). -/
def now : Phase → Nat → Nat → Bool
  | .create, _, _ => true
  | .traverse, i, j => decide (i < j) || userAt es j
  | .user, _, _ => false

/-- Whether a write by entry `i` may mark `j`: a `run` entry does not mark itself (legacy.api.run-recursive). -/
def other (i j : Nat) : Bool := decide (j ≠ i) || !runAt es i

variable [DecidableEq V]

/-- A write (sec-internalset): the entries whose last run read the variable are marked. -/
def write1 (ph : Phase) (i : Nat) (st : St V) (w : String × V) : St V :=
  if st.env w.1 = w.2 then st
  else { st with
    env := fun s => if s = w.1 then w.2 else st.env s
    stale := fun j => st.stale j || (other es i j && decide (w.1 ∈ st.deps j) && now es ph i j)
    next := fun j => st.next j || (other es i j && decide (w.1 ∈ st.deps j) && markNext ph) }

/-- The state when the function of entry `i` has read its variables. -/
def begin_ (e : Ent V) (i : Nat) (st : St V) : St V :=
  { st with
    stale := setAt st.stale i false
    next := setAt st.next i false
    deps := setAt st.deps i (e.reads st.env)
    trace := st.trace ++ [(i, (e.reads st.env).map st.env)]
    last := setAt st.last i (some st.env) }

/-- A run (sec-runeffect, sec-commitdependencies). -/
def runEnt (ph : Phase) (i : Nat) (st : St V) : St V :=
  match es[i]? with
  | some e => (e.writes st.env).foldl (write1 es ph i) (begin_ e i st)
  | none => st

def createStep (st : St V) (i : Nat) : St V := if !userAt es i then runEnt es .create i st else st
def travStep (st : St V) (i : Nat) : St V := if !userAt es i && st.stale i then runEnt es .traverse i st else st
def userStep (st : St V) (i : Nat) : St V := if userAt es i && st.stale i then runEnt es .user i st else st

def traverse (st : St V) : St V := (List.range es.length).foldl (travStep es) st
def userPhase (st : St V) : St V := (List.range es.length).foldl (userStep es) st

/-- ProcessBatch (sec-processbatch). -/
def batch (st : St V) : St V :=
  let q := userPhase es (traverse es st)
  { q with stale := q.next, next := fun _ => false }

def pending (st : St V) : Bool := (List.range es.length).any st.stale

/-- FlushBatch (sec-flushbatch), at most `f` batches (batch.depth-limit). -/
def flushN : Nat → St V → St V
  | 0, st => st
  | f + 1, st => if pending es st then flushN f (batch es st) else st

variable [Inhabited V]

def Prog.start (p : Prog V) : St V :=
  { env := fun x => (p.vars.lookup x).getD default, stale := fun _ => true, next := fun _ => false,
    deps := fun _ => [], trace := [], last := fun _ => none }

/-- `mount` (sec-mount). -/
def Prog.mount (p : Prog V) : St V := (List.range p.entries.length).foldl (createStep p.entries) p.start

/-- Assignments of an event handler. -/
def Prog.write (p : Prog V) (ws : List (String × V)) (st : St V) : St V :=
  ws.foldl (write1 p.entries .create p.entries.length) st

/-- `flushSync()` (sec-flush). -/
def Prog.flush (p : Prog V) (st : St V) : St V := flushN p.entries rounds st

/-- The states of the component. -/
inductive Reach (p : Prog V) : St V → Prop where
  | mount : Reach p p.mount
  | write (ws : List (String × V)) (st : St V) : Reach p st → Reach p (p.write ws st)
  | flush (st : St V) : Reach p st → Reach p (p.flush st)

/-! ## Writes and runs -/

theorem write1_frame (ph : Phase) (i : Nat) (st : St V) (w : String × V) :
    (write1 es ph i st w).deps = st.deps ∧ (write1 es ph i st w).trace = st.trace ∧
      (write1 es ph i st w).last = st.last := by
  unfold write1; split <;> exact ⟨rfl, rfl, rfl⟩

theorem writes_frame (ph : Phase) (i : Nat) : ∀ (ws : List (String × V)) (st : St V),
    (ws.foldl (write1 es ph i) st).deps = st.deps ∧ (ws.foldl (write1 es ph i) st).trace = st.trace ∧
      (ws.foldl (write1 es ph i) st).last = st.last
  | [], _ => ⟨rfl, rfl, rfl⟩
  | w :: ws, st => by
    obtain ⟨a, b, c⟩ := writes_frame ph i ws (write1 es ph i st w)
    obtain ⟨a', b', c'⟩ := write1_frame es ph i st w
    exact ⟨a.trans a', b.trans b', c.trans c'⟩

theorem writes_stale (ph : Phase) (i j : Nat) : ∀ (ws : List (String × V)) (st : St V), st.stale j = true →
    (ws.foldl (write1 es ph i) st).stale j = true
  | [], _, h => h
  | w :: ws, st, h => by
    apply writes_stale ph i j ws
    unfold write1; split
    · exact h
    · simp [h]

theorem writes_not_now (ph : Phase) (i j : Nat) (hn : now es ph i j = false) :
    ∀ (ws : List (String × V)) (st : St V), (ws.foldl (write1 es ph i) st).stale j = st.stale j
  | [], _ => rfl
  | w :: ws, st => by
    rw [List.foldl_cons, writes_not_now ph i j hn ws]
    unfold write1; split
    · rfl
    · simp [hn]

theorem writes_next (i : Nat) : ∀ (ws : List (String × V)) (st : St V),
    (ws.foldl (write1 es .create i) st).next = st.next
  | [], _ => rfl
  | w :: ws, st => by
    rw [List.foldl_cons, writes_next i ws]
    unfold write1; split
    · rfl
    · simp [markNext]

/-- Entry `r` is marked, or its last run has read the current values. -/
def Fresh (r : Nat) (st : St V) : Prop :=
  st.stale r = true ∨ st.next r = true ∨ ∃ env, st.last r = some env ∧ ∀ s ∈ st.deps r, env s = st.env s

/-- Writes keep `Fresh`, if the writer is another entry or does not write what `r` has read. -/
theorem writes_fresh (ph : Phase) (i r : Nat) : ∀ (ws : List (String × V)) (st : St V), Fresh r st →
    (r ≠ i ∨ ∀ w ∈ ws, w.1 ∉ st.deps r) → Fresh r (ws.foldl (write1 es ph i) st)
  | [], _, h, _ => h
  | w :: ws, st, h, hw => by
    rw [List.foldl_cons]
    apply writes_fresh ph i r ws
    · unfold write1; split
      · exact h
      · rcases h with h | h | ⟨env, h1, h2⟩
        · exact .inl (by simp [h])
        · exact .inr (.inl (by simp [h]))
        · by_cases hd : w.1 ∈ st.deps r
          · have hr : r ≠ i := by
              rcases hw with hw | hw
              · exact hw
              · exact absurd hd (hw w List.mem_cons_self)
            cases ph
            · exact .inl (by simp [other, hr, hd, now])
            · exact .inr (.inl (by simp [other, hr, hd, markNext]))
            · exact .inr (.inl (by simp [other, hr, hd, markNext]))
          · refine .inr (.inr ⟨env, h1, fun s hs => ?_⟩)
            have : s ≠ w.1 := fun e => hd (e ▸ hs)
            simp [this, h2 s hs]
    · rcases hw with hw | hw
      · exact .inl hw
      · right; intro w' hw'; rw [(write1_frame es ph i st w).1]; exact hw w' (List.mem_cons_of_mem _ hw')

theorem runEnt_trace (ph : Phase) (i : Nat) (hi : i < es.length) (st : St V) :
    (runEnt es ph i st).trace = st.trace ++ [(i, (es[i].reads st.env).map st.env)] := by
  unfold runEnt; rw [List.getElem?_eq_getElem hi]
  exact (writes_frame es ph i _ _).2.1

theorem runEnt_stale (ph : Phase) (i j : Nat) (hj : j ≠ i) (st : St V) (h : st.stale j = true) :
    (runEnt es ph i st).stale j = true := by
  unfold runEnt; split
  · exact writes_stale es ph i j _ _ (by simp [begin_, setAt, hj, h])
  · exact h

/-! ## The invariant -/

/-- What every run keeps: the variables recorded for an entry are those that its last run read. -/
def Recorded (st : St V) : Prop :=
  ∀ i e env, es[i]? = some e → st.last i = some env → st.deps i = e.reads env

theorem runEnt_recorded (ph : Phase) (i : Nat) (st : St V) (h : Recorded es st) :
    Recorded es (runEnt es ph i st) := by
  unfold runEnt; split
  · rename_i e he
    intro j e' env hj hl
    obtain ⟨f1, _, f3⟩ := writes_frame es ph i (e.writes st.env) (begin_ e i st)
    rw [f3] at hl; rw [f1]
    by_cases hji : j = i
    · subst hji
      rw [he] at hj
      simp [begin_, setAt] at hl hj ⊢
      rw [← hl, hj]
    · simp [begin_, setAt, hji] at hl ⊢
      exact h j e' env hj hl
  · exact h

/-- The function of `r` assigns nothing that it reads in the same run (otherwise legacy.api.run-recursive
    applies). -/
def Calm (e : Ent V) : Prop := ∀ env, ∀ w ∈ e.writes env, w.1 ∉ e.reads env

theorem runEnt_fresh (r : Nat) (e : Ent V) (hr : es[r]? = some e) (hc : Calm e) (ph : Phase) (i : Nat)
    (st : St V) (h : Fresh r st) : Fresh r (runEnt es ph i st) := by
  unfold runEnt; split
  · rename_i e' he
    apply writes_fresh
    · by_cases hi : r = i
      · exact .inr (.inr ⟨st.env, by simp [begin_, setAt, hi], fun _ _ => rfl⟩)
      · simpa [Fresh, begin_, setAt, hi] using h
    · by_cases hi : r = i
      · subst hi
        right
        have : e' = e := by rw [he] at hr; exact Option.some.inj hr
        subst this
        simpa [begin_, setAt] using hc st.env
      · exact .inl hi
  · exact h

theorem createStep_or (st : St V) (i : Nat) :
    createStep es st i = st ∨ createStep es st i = runEnt es .create i st := by
  unfold createStep; split <;> simp

theorem travStep_or (st : St V) (i : Nat) :
    travStep es st i = st ∨ travStep es st i = runEnt es .traverse i st := by
  unfold travStep; split <;> simp

theorem userStep_or (st : St V) (i : Nat) :
    userStep es st i = st ∨ userStep es st i = runEnt es .user i st := by
  unfold userStep; split <;> simp

/-- What every run keeps holds after the phases of a batch and after `mount`. -/
theorem phases (P : St V → Prop) (h : ∀ ph i st, P st → P (runEnt es ph i st)) (st : St V) (h0 : P st) :
    P (userPhase es (traverse es st)) ∧ P ((List.range es.length).foldl (createStep es) st) := by
  constructor
  · apply fold_keeps P _ (fun b a hb => ?_) _ _ (fold_keeps P _ (fun b a hb => ?_) _ _ h0)
    · rcases userStep_or es b a with e | e <;> rw [e]
      · exact hb
      · exact h _ _ _ hb
    · rcases travStep_or es b a with e | e <;> rw [e]
      · exact hb
      · exact h _ _ _ hb
  · apply fold_keeps P _ (fun b a hb => ?_) _ _ h0
    rcases createStep_or es b a with e | e <;> rw [e]
    · exact hb
    · exact h _ _ _ hb

/-- An entry that the traversal has reached is not marked for the batch when its user effects have run. -/
theorem batch_clean (r : Nat) (hr : r < es.length) (hu : userAt es r = false) (st : St V) : (userPhase es (traverse es st)).stale r = false := by
  have hself : ∀ (ws : List (String × V)) (t : St V), t.stale r = false →
      (ws.foldl (write1 es .traverse r) t).stale r = false := by
    intro ws t h
    rw [writes_not_now es .traverse r r (by simp [now, hu]) ws t]; exact h
  have hown : ∀ t : St V, (travStep es t r).stale r = false := by
    intro t
    unfold travStep
    cases h : t.stale r
    · simp [h]
    · simp only [hu, Bool.not_false, Bool.true_and, ite_true]
      unfold runEnt; rw [List.getElem?_eq_getElem hr]
      exact hself _ _ (by simp [begin_, setAt])
  have hoth : ∀ ph j (t : St V), j ≠ r → now es ph j r = false → t.stale r = false →
      (runEnt es ph j t).stale r = false := by
    intro ph j t hj hn h
    unfold runEnt; split
    · rw [writes_not_now es ph j r hn]; simp [begin_, setAt, Ne.symm hj, h]
    · exact h
  have ht : (traverse es st).stale r = false := by
    unfold traverse
    obtain ⟨A, B, hAB⟩ := List.append_of_mem (List.mem_range.mpr hr)
    have hpw := List.pairwise_lt_range (n := es.length)
    rw [hAB] at hpw ⊢
    rw [List.foldl_append, List.foldl_cons]
    have hB : ∀ b ∈ B, r < b := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1
    generalize hx : travStep es (A.foldl (travStep es) st) r = x
    have h0 : x.stale r = false := by rw [← hx]; exact hown _
    clear hx hAB hpw
    induction B generalizing x with
    | nil => exact h0
    | cons b B ih =>
      rw [List.foldl_cons]
      have hb := hB b List.mem_cons_self
      apply ih (fun c hc => hB c (List.mem_cons_of_mem _ hc))
      rcases travStep_or es x b with e | e <;> rw [e]
      · exact h0
      · exact hoth _ _ _ (by omega) (by simp [now, hu]; omega) h0
  unfold userPhase
  apply fold_keeps (fun t : St V => t.stale r = false) _ (fun t j h => ?_) _ _ ht
  by_cases hj : j = r
  · subst hj; unfold userStep; simp [hu, h]
  · rcases userStep_or es t j with e | e <;> rw [e]
    · exact h
    · exact hoth _ _ _ hj rfl h

/-- The invariant of a `run` entry in every state between operations. -/
structure Good (r : Nat) (st : St V) : Prop where
  recorded : Recorded es st
  ran : (st.last r).isSome = true
  rest : ∀ j, st.next j = false

theorem runEnt_ran (ph : Phase) (i r : Nat) (st : St V) (h : (st.last r).isSome = true) :
    ((runEnt es ph i st).last r).isSome = true := by
  unfold runEnt; split
  · rw [(writes_frame es ph i _ _).2.2]
    by_cases hr : r = i <;> simp [begin_, setAt, hr, h]
  · exact h

theorem flushN_keeps (P : St V → Prop) (hb : ∀ st, P st → P (batch es st)) :
    ∀ (f : Nat) (st : St V), P st → P (flushN es f st)
  | 0, _, h => h
  | f + 1, st, h => by
    unfold flushN; split
    · exact flushN_keeps P hb f _ (hb st h)
    · exact h

end

section
variable {V : Type} [Inhabited V] [DecidableEq V] (p : Prog V)

theorem tpl_lt : p.tpl < p.entries.length := by unfold Prog.tpl Prog.entries; simp

/-- The entries before the template are the `run`s and `$effect.pre`s of the script, in order. -/
theorem entry_early (r : Nat) (e : Ent V) (h : p.entries[r]? = some e) (hr : r < p.tpl) :
    userAt p.entries r = false ∧ e ∈ p.script := by
  unfold Prog.tpl at hr
  have h' := h
  unfold Prog.entries at h'
  rw [List.getElem?_append_left hr] at h'
  have := List.mem_filter.mp (List.mem_of_getElem? h')
  exact ⟨by unfold userAt; rw [h]; simpa using this.2, this.1⟩

theorem reach_good (r : Nat) (hr : r < p.tpl) (st : St V) (h : Reach p st) : Good p.entries r st := by
  have hlt : r < p.entries.length := Nat.lt_trans hr (tpl_lt p)
  have hu : userAt p.entries r = false :=
    (entry_early p r _ (List.getElem?_eq_getElem hlt) hr).1
  induction h with
  | mount =>
    refine ⟨(phases p.entries _ (runEnt_recorded p.entries) p.start (fun _ _ _ _ h => by cases h)).2, ?_, ?_⟩
    · unfold Prog.mount
      obtain ⟨A, B, hAB⟩ := List.append_of_mem (List.mem_range.mpr hlt)
      rw [hAB, List.foldl_append, List.foldl_cons]
      apply fold_keeps (fun t : St V => (t.last r).isSome = true)
      · intro t j ht
        rcases createStep_or p.entries t j with e | e <;> rw [e]
        · exact ht
        · exact runEnt_ran _ _ _ _ _ ht
      · unfold createStep; simp only [hu, Bool.not_false, ite_true]
        unfold runEnt; rw [List.getElem?_eq_getElem hlt]
        simp only []
        rw [(writes_frame p.entries .create r _ _).2.2]; simp [begin_, setAt]
    · unfold Prog.mount
      apply fold_keeps (fun t : St V => ∀ j, t.next j = false) _ (fun t j ht => ?_) _ _ (fun _ => rfl)
      rcases createStep_or p.entries t j with e | e <;> rw [e]
      · exact ht
      · unfold runEnt; split
        · rw [writes_next]; intro k; simp only [begin_, setAt]; split
          · rfl
          · exact ht k
        · exact ht
  | write ws st _ ih =>
    obtain ⟨f1, _, f3⟩ := writes_frame p.entries .create p.entries.length ws st
    refine ⟨fun i e env hi hl => ?_, ?_, ?_⟩
    · unfold Prog.write at hl ⊢; rw [f3] at hl; rw [f1]; exact ih.recorded i e env hi hl
    · unfold Prog.write; rw [f3]; exact ih.ran
    · unfold Prog.write; rw [writes_next]; exact ih.rest
  | flush st _ ih =>
    apply flushN_keeps p.entries (Good p.entries r) (fun t ht => ?_) rounds st ih
    have h1 := (phases p.entries _ (runEnt_recorded p.entries) t ht.recorded).1
    have h2 := (phases p.entries (fun t : St V => (t.last r).isSome = true)
      (fun ph i st h => runEnt_ran p.entries ph i r st h) t ht.ran).1
    exact ⟨h1, h2, fun _ => rfl⟩

/-- Writes from outside mark an entry when they change a variable that it has recorded. -/
theorem write_marks (r : Nat) (hr : r < p.entries.length) (s : String) : ∀ (ws : List (String × V)) (st : St V),
    s ∈ st.deps r → (p.write ws st).env s ≠ st.env s → (p.write ws st).stale r = true
  | [], _, _, h => absurd rfl h
  | w :: ws, st, hs, h => by
    unfold Prog.write at h ⊢
    rw [List.foldl_cons] at h ⊢
    by_cases e : (write1 p.entries .create p.entries.length st w).env s = st.env s
    · exact write_marks r hr s ws _ (by rw [(write1_frame _ _ _ st w).1]; exact hs)
        (by rw [e]; exact h)
    · apply writes_stale
      unfold write1 at e ⊢
      split
      · rename_i h'; rw [ite_eq_left h'] at e; exact absurd rfl e
      · rename_i h'
        rw [ite_eq_right h'] at e
        have hw : s = w.1 := by
          by_cases hw : s = w.1
          · exact hw
          · simp [hw] at e
        have hne : r ≠ p.entries.length := by omega
        simp [other, hne, now, ← hw, hs]

/-- **`run` again, with any reads** (legacy.api.run). In every state of the component the function `fn` of `run`
    (entry `r`) has run, the last time with some values `env`, in which it has read the variables
    `e.reads env`; other runs may have read others. When assignments change the value of one of these, the
    next flush runs `fn`, and the template has not been updated in this flush before that. -/
theorem reads_again (r : Nat) (e : Ent V) (hr : p.entries[r]? = some e) (hrt : r < p.tpl) (st : St V)
    (hst : Reach p st) : ∃ env, st.last r = some env ∧
      ∀ ws, (∃ s ∈ e.reads env, (p.write ws st).env s ≠ st.env s) →
        ∃ A x B, (p.flush (p.write ws st)).trace = st.trace ++ A ++ (r, x) :: B ∧ p.tpl ∉ A.map (·.1) := by
  have hg := reach_good p r hrt st hst
  have hlt : r < p.entries.length := Nat.lt_trans hrt (tpl_lt p)
  obtain ⟨env, he⟩ := Option.isSome_iff_exists.mp hg.ran
  refine ⟨env, he, fun ws ⟨s, hs, hch⟩ => ?_⟩
  have hu := (entry_early p r e hr hrt).1
  have hstale := write_marks p r hlt s ws st (by rw [hg.recorded r e env hr he]; exact hs) hch
  have htr : (p.write ws st).trace = st.trace := (writes_frame _ _ _ ws st).2.1
  generalize p.write ws st = q at hstale htr
  have hpre : ∀ (P : St V → Prop), (∀ ph i t, i < p.entries.length → P t → P (runEnt p.entries ph i t)) →
      ∀ (step : St V → Nat → St V) (ph : Phase), (∀ t j, step t j = t ∨ step t j = runEnt p.entries ph j t) →
      ∀ L : List Nat, (∀ j ∈ L, j < p.entries.length) → ∀ t, P t → P (L.foldl step t) := by
    intro P hP step ph hstep L
    induction L with
    | nil => intro _ t h; exact h
    | cons j L ih =>
      intro hL t h
      rw [List.foldl_cons]
      apply ih (fun k hk => hL k (List.mem_cons_of_mem _ hk))
      rcases hstep t j with e | e <;> rw [e]
      · exact h
      · exact hP _ _ _ (hL j List.mem_cons_self) h
  have hext : ∀ T0 ph i (t : St V), i < p.entries.length → (∃ T, t.trace = T0 ++ T) →
      ∃ T, (runEnt p.entries ph i t).trace = T0 ++ T := by
    intro T0 ph i t hi ⟨T, hT⟩
    rw [runEnt_trace p.entries ph i hi, hT, List.append_assoc]; exact ⟨_, rfl⟩
  -- the traversal
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (List.mem_range.mpr hlt)
  have hpw := List.pairwise_lt_range (n := p.entries.length)
  have hin : ∀ j ∈ A ++ r :: B, j < p.entries.length := by rw [← hAB]; intro j hj; exact List.mem_range.mp hj
  rw [hAB] at hpw
  have hA : ∀ a ∈ A, a < r := fun a ha => (List.pairwise_append.mp hpw).2.2 a ha r List.mem_cons_self
  have h1 : ∀ (L : List Nat), (∀ a ∈ L, a < r) → ∀ t : St V, t.stale r = true →
      (L.foldl (travStep p.entries) t).stale r = true ∧
        ∃ T, (L.foldl (travStep p.entries) t).trace = t.trace ++ T ∧ ∀ x ∈ T, x.1 < r := by
    intro L; induction L with
    | nil => intro _ t h; exact ⟨h, [], by simp, by simp⟩
    | cons a L ih =>
      intro hL t h
      have ha := hL a List.mem_cons_self
      rw [List.foldl_cons]
      rcases travStep_or p.entries t a with e | e <;> rw [e]
      · exact ih (fun k hk => hL k (List.mem_cons_of_mem _ hk)) t h
      · obtain ⟨a1, T, a2, a3⟩ := ih (fun k hk => hL k (List.mem_cons_of_mem _ hk)) _
          (runEnt_stale p.entries .traverse a r (by omega) t h)
        refine ⟨a1, _, by rw [a2, runEnt_trace p.entries _ a (by omega), List.append_assoc], ?_⟩
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rw [List.mem_singleton.mp hx]; exact ha
        · exact a3 x hx
  obtain ⟨s1, T, hT, hTr⟩ := h1 A hA q hstale
  have htrav : ∃ T', (traverse p.entries q).trace = q.trace ++ T ++ (r, (p.entries[r].reads
      (A.foldl (travStep p.entries) q).env).map (A.foldl (travStep p.entries) q).env) :: T' := by
    unfold traverse; rw [hAB, List.foldl_append, List.foldl_cons]
    have : travStep p.entries (A.foldl (travStep p.entries) q) r =
        runEnt p.entries .traverse r (A.foldl (travStep p.entries) q) := by
      generalize A.foldl (travStep p.entries) q = u at s1
      unfold travStep; simp [hu, s1]
    rw [this]
    obtain ⟨T', h⟩ := hpre (fun t => ∃ T', t.trace = (runEnt p.entries .traverse r
        (A.foldl (travStep p.entries) q)).trace ++ T') (hext _) _ .traverse (travStep_or p.entries) B
      (fun j hj => hin j (by simp [hj])) (runEnt p.entries .traverse r (A.foldl (travStep p.entries) q)) ⟨[], by simp⟩
    refine ⟨T', ?_⟩
    rw [h, runEnt_trace p.entries _ r hlt, hT]; simp
  obtain ⟨T1, hT1⟩ := htrav
  -- the rest of the flush
  have hrest : ∃ T', (p.flush q).trace = (traverse p.entries q).trace ++ T' := by
    have hp : pending p.entries q = true := List.any_eq_true.mpr ⟨r, List.mem_range.mpr hlt, hstale⟩
    show ∃ T', (flushN p.entries (999 + 1) q).trace = _
    unfold flushN; rw [ite_eq_left hp]
    have hall : ∀ j ∈ List.range p.entries.length, j < p.entries.length := fun j hj => List.mem_range.mp hj
    have hup := fun (T0 : List (Nat × List V)) t (h : ∃ T, t.trace = T0 ++ T) =>
      hpre (fun t => ∃ T, t.trace = T0 ++ T) (hext T0) _ .user (userStep_or p.entries) _ hall t h
    have hbt := fun (T0 : List (Nat × List V)) t (h : ∃ T, t.trace = T0 ++ T) =>
      hup T0 _ (hpre (fun t => ∃ T, t.trace = T0 ++ T) (hext T0) _ .traverse (travStep_or p.entries) _ hall t h)
    exact flushN_keeps p.entries (fun t => ∃ T, t.trace = (traverse p.entries q).trace ++ T)
      (fun t ht => hbt _ t ht) 999 _ (hup _ _ ⟨[], by simp⟩)
  obtain ⟨T2, hT2⟩ := hrest
  refine ⟨T, (p.entries[r].reads (A.foldl (travStep p.entries) q).env).map (A.foldl (travStep p.entries) q).env,
    T1 ++ T2, by rw [hT2, hT1, htr]; simp, fun h => ?_⟩
  obtain ⟨x, hx, hx'⟩ := List.mem_map.mp h
  have := hTr x hx; omega

/-- **`fn` has seen every change, with any reads** (legacy.api.run), also those that other functions of the
    component make during a flush: in every state without pending effects, the variables that the last run of
    `fn` read had the values that they have now. (For a function that assigns nothing that it reads; the
    others are legacy.api.run-recursive.) -/
theorem reads_current (r : Nat) (e : Ent V) (hr : p.entries[r]? = some e) (hrt : r < p.tpl)
    (hc : Calm e) (st : St V) (hst : Reach p st)
    (hp : pending p.entries st = false) :
    ∃ env, st.last r = some env ∧ ∀ s ∈ e.reads env, env s = st.env s := by
  have hlt : r < p.entries.length := Nat.lt_trans hrt (tpl_lt p)
  have hu := (entry_early p r e hr hrt).1
  have hf : Fresh r st := by
    clear hp
    induction hst with
    | mount => exact (phases p.entries (Fresh r) (runEnt_fresh p.entries r e hr hc) p.start (.inl rfl)).2
    | write ws st _ ih => exact writes_fresh p.entries .create p.entries.length r ws st ih (.inl (by omega))
    | flush st hst ih =>
      apply flushN_keeps p.entries (Fresh r) (fun t ht => ?_) rounds st ih
      have h1 := (phases p.entries (Fresh r) (runEnt_fresh p.entries r e hr hc) t ht).1
      rcases h1 with h | h | h
      · rw [batch_clean p.entries r hlt hu t] at h; cases h
      · exact .inl h
      · exact .inr (.inr h)
  have hg := reach_good p r hrt st hst
  rcases hf with h | h | ⟨env, h1, h2⟩
  · have := List.any_eq_false.mp hp r (List.mem_range.mpr hlt)
    exact absurd h this
  · rw [hg.rest r] at h; cases h
  · exact ⟨env, h1, by rw [← hg.recorded r e env hr h1]; exact h2⟩

end
end Reads
end SvelteLegacy.Pkg91AnnexBLegacy14
