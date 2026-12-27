/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-16): the update signals of a legacy component instance
  (legacy.lifecycle.update-signals, sec-legacy-lifecycle-client), in every execution of every program: which
  signals the `beforeUpdate` and `afterUpdate` callbacks record, that a change of one of them makes the
  callbacks run and nothing else does, and what counts as a change of the props of an immutable instance.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy16Runs

namespace SvelteLegacy.Pkg91AnnexBLegacy16

open SvelteLegacy.LegacyFull (Phase setAt)
open Pkg91AnnexBLegacy07 (Val O seq)
open Pkg91AnnexBLegacy13

variable {p : Prog}

/-! ## Versions and contents -/

/-- `m'` comes after `m`: no version is smaller, and a location with the same version has the same content. -/
def Later (m m' : Mem) : Prop := ∀ s, m.wv s ≤ m'.wv s ∧ (m'.wv s = m.wv s → m'.env s = m.env s)

theorem Later.refl (m : Mem) : Later m m := fun _ => ⟨Nat.le_refl _, fun _ => rfl⟩

theorem Later.trans {a b c : Mem} (h : Later a b) (h' : Later b c) : Later a c := fun s =>
  ⟨Nat.le_trans (h s).1 (h' s).1, fun hc => by
    have h1 := (h s).1; have h2 := (h' s).1
    exact ((h' s).2 (by omega)).trans ((h s).2 (by omega))⟩

theorem later_write (m : Mem) (w : Src × Cell) : Later m (m.write w) := fun s => ⟨write_le m w s, write_same m⟩

theorem later_fold : ∀ (ws : W) (m : Mem), Later m (ws.foldl Mem.write m)
  | [], m => .refl m
  | w :: ws, m => (later_write m w).trans (later_fold ws _)

theorem later_ensure (need : List Src) (m : Mem) : Later m (ensure p need m) := by
  unfold ensure
  generalize rders p = ls
  induction ls generalizing need with
  | nil => exact .refl m
  | cons l ls ih =>
    unfold ensureR
    split
    · refine (ih (dneeds p l ++ need)).trans ?_
      rcases recomp_or l (ensureR p ls (dneeds p l ++ need) m) with ⟨h, _⟩ | h <;> rw [h]
      · exact .refl _
      · exact later_fold _ _
    · exact ih _

theorem later_wr (a : Option Nat) (ph : Phase) (st : St) (w : Src × Cell) : Later st.mem (wr p a ph st w).mem := by
  unfold wr
  split
  · exact .refl _
  · exact later_write st.mem w

theorem later_stfold {β : Type} {f : St → β → St} (hf : ∀ st b, Later st.mem (f st b).mem) : ∀ (L : List β) (st : St),
    Later st.mem (L.foldl f st).mem
  | [], st => .refl st.mem
  | b :: L, st => (hf st b).trans (later_stfold hf L _)

theorem later_doStep (a : Option Nat) (ph : Phase) (tr : Bool) (st : St) (s : Step) :
    Later st.mem (doStep p a ph tr st s).mem := by
  unfold doStep
  exact (later_ensure _ _).trans (later_stfold (later_wr a ph) _ { st with mem := _, deps := _ })

theorem later_run (ph : Phase) (e : Nat) (l : Lab) (st : St) : Later st.mem (run p ph e l st).mem :=
  (later_ensure (p := p) (obs p l st.mem.env) st.mem).trans
    (later_stfold (later_doStep (some e) ph (Role.tracks l.role)) (steps p l) (begin p e l st))

theorem later_visit (ph : Phase) (st : St) (e : Nat) : Later st.mem (visit p ph e st).mem := by
  unfold visit
  split
  · exact .refl _
  · split
    · split
      · exact (later_ensure (p := p) (st.deps e) st.mem).trans (later_run ph e _ (check p e st))
      · exact later_ensure _ _
    · exact .refl _

theorem later_event (ev : Pkg91AnnexBLegacy13.Ev) (st : St) : Later st.mem (Pkg91AnnexBLegacy16.event p ev st).mem := by
  unfold Pkg91AnnexBLegacy16.event
  rw [tabulate_eq]
  exact later_stfold (later_doStep _ _ _) _ st

theorem later_batch (st : St) : Later st.mem (batch p st).mem := by
  unfold batch
  rw [tabulate_eq]
  have h1 : Later st.mem (traverse p st).mem := later_stfold (fun st e => by
    split
    · exact .refl _
    · exact later_visit _ _ _) _ st
  have h2 : Later (between (traverse p st)).mem (userPhase p (between (traverse p st))).mem := later_stfold (fun st e => by
    split
    · exact later_visit _ _ _
    · exact .refl _) _ _
  exact h1.trans h2

theorem later_flush : ∀ (f : Nat) (st : St), Later st.mem (flush p f st).mem
  | 0, st => .refl _
  | f + 1, st => by
    unfold flush
    split
    · exact (later_batch st).trans (later_flush f _)
    · exact .refl _

/-! ## The update signals -/

/-- **Imports are not among the update signals** (legacy.lifecycle.update-signals), although a mutated import has
    a source. -/
theorem signals_imports (hw : p.Wf) {l : Lab} (hl : l ∈ p.entries .client) {env : E} {x : String}
    (hx : (p.comp l.i).mutImport x = true) : Src.var l.i x ∉ signals p l env := by
  simp only [Comp.mutImport, Bool.and_eq_true, Bool.not_eq_true'] at hx
  obtain ⟨⟨⟨h1, _⟩, h3⟩, _⟩ := hx
  rw [mem_signals]
  rintro (⟨y, h, h4, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h⟩ | ⟨_, ⟨a, ha, h | h⟩ | ⟨_, _, _, h⟩⟩)
  · cases h4
    rcases h with ⟨h, _⟩ | h
    · rw [h3] at h; cases h
    · simp only [Comp.implicit, Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [h1] at h; exact absurd h.1.2 (by decide)
  · cases h
  · cases h
  · rcases mem_sigT h with ⟨y, _, h⟩ | ⟨_, _, h⟩
    · obtain ⟨o, h1, h2 | h2⟩ := sig_cases h
      · cases h2
      · unfold argsAt at ha
        split at ha
        · rename_i q hq
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
          simp only [Src.var.injEq] at h2
          exact owner_ne hw.distinct hl hq _ y (h1 ▸ h2.1.symm)
        · cases ha
    · cases h
  · obtain ⟨_, _, h⟩ := nestedProxy_signal h; cases h
  · cases h

/-- The label of the list of callbacks at an entry. -/
theorem at_lab {e i : Nat} {k : Which} (h : At p e i k.role) :
    ∃ l, lab p e = some l ∧ l.i = i ∧ (l.role = .before ∨ l.role = .after) ∧ cbsOf p .client l = k.cbs p i := by
  obtain ⟨l, h1, rfl, h2⟩ := h
  refine ⟨l, h1, rfl, ?_, ?_⟩ <;> cases k <;> simp_all [Which.role, cbsOf, Which.cbs]

theorem list_active {l : Lab} (h : l.role = .before ∨ l.role = .after) : Role.active l.role = true := by
  rcases h with h | h <;> rw [h] <;> rfl

/-- **The callbacks record the update signals that exist when they run** (legacy.lifecycle.update-signals). In
    every state of every execution, what the effect of a list of callbacks has recorded is: the update signals
    in the state at the start of its last run, and signals that the code of its callbacks reads. So a signal
    that did not exist then (a store subscription first read by the template, say) is not among them. -/
theorem signals_recorded (hw : p.Wf) {u : Bool} {st : St} (h : Exec p u st) {e : Nat} {l : Lab}
    (hl : lab p e = some l) (hr : l.role = .before ∨ l.role = .after) {v : Src → Nat} (hv : st.snap e = some v) :
    ∃ env D, lastRun e st.hist = some env ∧ st.deps e = signals p l env ++ D ∧
      ∀ s ∈ D, ∃ cb ∈ cbsOf p .client l, s ∈ cb.logs.flatMap (sig p l.i) ∨
        ∃ t ∈ cb.body, ∃ env', s ∈ stmtReads p l.i env' t := by
  obtain ⟨env, D, h1, h2, h3⟩ := ((h.inv hw).eff e l hl (list_active hr) (by simp)).ran v hv
  refine ⟨env, D, h1, ?_, fun s hs => ?_⟩
  · rw [h2]; unfold obs; rcases hr with hr | hr <;> rw [hr]
  · obtain ⟨t, ht, env', hs⟩ := h3 s hs
    have : ∃ k, t ∈ callSteps p l.i k 0 (cbsOf p .client l) := by
      unfold steps at ht
      unfold cbsOf
      rcases hr with hr | hr <;> simp only [hr] at ht ⊢ <;> exact ⟨_, ht⟩
    obtain ⟨k, ht⟩ := this
    rcases mem_callSteps ht with ⟨cb, hc, c, rfl⟩ | ⟨cb, hc, h4⟩
    · exact ⟨cb, hc, Or.inl hs⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h4
      exact ⟨cb, hc, Or.inr ⟨x, hx, env', hs⟩⟩

/-! ## A change of a recorded signal, and nothing else, makes the callbacks run -/

theorem pending_mark {st : St} {e : Nat} {l : Lab} (hl : lab p e = some l) (ha : Role.active l.role = true)
    (h : st.mark e = true) : pending p st = true := by
  unfold pending
  exact List.any_eq_true.mpr ⟨e, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hl).1, by simp [isActive, hl, ha, h]⟩

theorem settled_mark {st : St} (h : pending p st = false) {e : Nat} {l : Lab} (hl : lab p e = some l)
    (ha : Role.active l.role = true) : st.mark e = false := by
  cases hm : st.mark e
  · rfl
  · rw [pending_mark hl ha hm] at h; cases h

/-- After a flush that ended, every effect has run. -/
theorem settled_ran (hw : p.Wf) {st : St} (h : Exec p false st) (hs : pending p st = false) {e : Nat} {l : Lab}
    (hl : lab p e = some l) (ha : Role.active l.role = true) : ∃ v, st.snap e = some v := by
  rcases ((h.inv hw).eff e l hl ha (by simp)).ok with h1 | ⟨h1, _⟩ | ⟨v, h1, _⟩
  · rw [settled_mark hs hl ha] at h1; cases h1
  · cases h1
  · exact ⟨v, h1⟩

def Grow (st st' : St) : Prop := ∃ T, st'.hist = T ++ st.hist

theorem Grow.trans {a b c : St} : Grow a b → Grow b c → Grow a c
  | ⟨T, h⟩, ⟨T', h'⟩ => ⟨T' ++ T, by rw [h', h, List.append_assoc]⟩

theorem ran_grow {e : Nat} {a b c : St} : Ran e a b → Grow b c → Ran e a c
  | ⟨T, h, x, h1, h2⟩, ⟨T', h'⟩ => ⟨T' ++ T, by rw [h', h, List.append_assoc], x, List.mem_append_right _ h1, h2⟩

theorem grow_ran {e : Nat} {a b c : St} : Grow a b → Ran e b c → Ran e a c
  | ⟨T, h⟩, ⟨T', h', x, h1, h2⟩ => ⟨T' ++ T, by rw [h', h, List.append_assoc], x, List.mem_append_left _ h1, h2⟩

theorem NotRan.grow {e : Nat} {a b : St} : NotRan e a b → Grow a b
  | ⟨T, h, _⟩ => ⟨T, h⟩

/-- In each flush an effect runs or does not run. -/
theorem flush_ran {e : Nat} {l : Lab} (hl : lab p e = some l) (ha : Role.active l.role = true) : ∀ (f : Nat) {st : St},
    Exec p false st → Ran e st (flush p f st) ∨ NotRan e st (flush p f st)
  | 0, st, _ => Or.inr ⟨[], rfl, fun _ h => by cases h⟩
  | f + 1, st, h => by
    unfold flush
    split
    · obtain ⟨s, h1, h2, h3⟩ := batch_visit h hl
      have hb : Ran e st (batch p st) ∨ NotRan e st (batch p st) :=
        (visit_runs (ph := phaseOf l) hl ha s).2.imp (fun hv => ran_grow (grow_ran h2.hist.grow hv) h3.hist.grow)
          fun hv => (h2.hist.trans hv).trans h3.hist
      have hf := flush_ran hl ha f (exec_batch h)
      rcases hb, hf with ⟨hb | hb, hf | hf⟩
      · exact Or.inl (grow_ran (let ⟨T, h, _⟩ := hb; ⟨T, h⟩) hf)
      · exact Or.inl (ran_grow hb hf.grow)
      · exact Or.inl (grow_ran hb.grow hf)
      · exact Or.inr (hb.trans hf)
    · exact Or.inr ⟨[], rfl, fun _ h => by cases h⟩

/-- **What decides whether the callbacks run** (legacy.lifecycle.update-signals, sec-isdirty). In a batch each
    effect is visited once. It runs if and only if, at that visit, a write has marked it and one of the signals that it had
    recorded has another version than at the end of its last run (or it has never run). The versions are compared
    when all these signals, the values of props and the version of props among them, are up to date. -/
theorem batch_runs_iff (hw : p.Wf) {st : St} (h : Exec p false st) {e : Nat} {l : Lab} (hl : lab p e = some l)
    (ha : Role.active l.role = true) : ∃ s, Exec p l.role.isUser s ∧ Same e st s ∧
      Fresh p (check p e s).mem (st.deps e) ∧
      (Ran e st (batch p st) ↔ s.mark e = true ∧
        ∀ v, st.snap e = some v → ∃ g ∈ st.deps e, (check p e s).mem.wv g ≠ v g) := by
  obtain ⟨s, h1, h2, h3⟩ := batch_visit h hl
  obtain ⟨h4, h5⟩ := visit_runs (ph := phaseOf l) hl ha s
  have hd : (check p e s).deps e = st.deps e := h2.deps
  have hs : (check p e s).snap e = st.snap e := h2.snap
  refine ⟨s, h1, h2, by rw [← h2.deps]; exact ensure_fresh hw _ (h1.inv hw).g.mem, ?_⟩
  have hch : changed (check p e s) e = true ↔ ∀ v, st.snap e = some v → ∃ g ∈ st.deps e, (check p e s).mem.wv g ≠ v g := by
    unfold changed
    rw [hs, hd]
    cases st.snap e with
    | none => simp
    | some v => simp
  rw [← hch, ← h4]
  constructor
  · intro hr
    refine h5.elim id fun hn => ?_
    obtain ⟨T, a1, x, a2, a3⟩ := hr
    obtain ⟨T', b1, b2⟩ := (h2.hist.trans hn).trans h3.hist
    rw [b1] at a1
    rw [← List.append_cancel_right a1] at a2
    exact absurd a3 (b2 x a2)
  · exact fun hr => ran_grow (grow_ran h2.hist.grow hr) h3.hist.grow

/-- A marked effect with a recorded signal of another version runs in the next flush. -/
theorem marked_runs {st : St} (h : Exec p false st) {e : Nat} {l : Lab} (hl : lab p e = some l)
    (ha : Role.active l.role = true) (hm : st.mark e = true)
    (hc : ∀ v, st.snap e = some v → ∃ g ∈ st.deps e, v g < st.mem.wv g) (f : Nat) : Ran e st (flush p (f + 1) st) := by
  obtain ⟨s, h1, h2, h3⟩ := batch_visit h hl
  have hr : Ran e s (visit p (phaseOf l) e s) := by
    refine (visit_runs hl ha s).1.mpr ⟨h2.mark hm, ?_⟩
    unfold changed
    rw [show (check p e s).snap e = st.snap e from h2.snap]
    cases hv : st.snap e with
    | none => rfl
    | some v =>
      obtain ⟨g, h4, h5⟩ := hc v hv
      refine List.any_eq_true.mpr ⟨g, by rw [show (check p e s).deps e = st.deps e from h2.deps]; exact h4, ?_⟩
      have h6 := h2.le g
      have h7 : s.mem.wv g ≤ (check p e s).mem.wv g := ensure_le _ _ g
      simp only [decide_eq_true_eq]; omega
  have hb : Ran e st (batch p st) := ran_grow (grow_ran h2.hist.grow hr) h3.hist.grow
  unfold flush
  rw [pending_mark hl ha hm, ite_eq_left rfl]
  refine ran_grow hb ?_
  rcases flush_ran hl ha f (exec_batch h) with ⟨T, h, _⟩ | h
  · exact ⟨T, h⟩
  · exact h.grow

/-- **A change of an update signal makes the callbacks run** (legacy.lifecycle.update-signals): if an event
    changes the content of a variable, a subscription or a property that the list has recorded, every callback
    of the list is called in the next flush, whatever other code writes in it. -/
theorem change_calls (hw : p.Wf) {st : St} (h : Exec p false st) {e i : Nat} {k : Which} (ha : At p e i k.role) {s : Src}
    (hs : s ∈ st.deps e) (hp : Plain p s) {ev : Pkg91AnnexBLegacy13.Ev}
    (hc : (Pkg91AnnexBLegacy16.event p ev st).mem.env s ≠ st.mem.env s) (f : Nat) :
    Called p i k st (flush p (f + 1) (Pkg91AnnexBLegacy16.event p ev st)) := by
  obtain ⟨l, hl, _, hr, _⟩ := at_lab ha
  have hact := list_active hr
  have h1 := h.event ev
  have hsame := same_event (p := p) e ev st
  have hlt : st.mem.wv s < (Pkg91AnnexBLegacy16.event p ev st).mem.wv s := by
    have h2 := later_event (p := p) ev st s
    rcases Nat.lt_or_eq_of_le h2.1 with h3 | h3
    · exact h3
    · exact absurd (h2.2 h3.symm) hc
  have hle := ((h.inv hw).eff e l hl hact (by simp)).le
  have hsv : ∀ v, (Pkg91AnnexBLegacy16.event p ev st).snap e = some v → v s < (Pkg91AnnexBLegacy16.event p ev st).mem.wv s :=
    fun v hv => Nat.lt_of_le_of_lt (hle v (hsame.snap ▸ hv) s) hlt
  have hmem : s ∈ (Pkg91AnnexBLegacy16.event p ev st).deps e := hsame.deps ▸ hs
  have hm : (Pkg91AnnexBLegacy16.event p ev st).mark e = true := by
    rcases ((h1.inv hw).eff e l hl hact (by simp)).ok with h2 | ⟨h2, _⟩ | ⟨v, h2, h3⟩
    · exact h2
    · cases h2
    · have := hsv v h2; have := h3 s hmem hp; omega
  exact Ran.called h (exec_flush _ h1) ha (grow_ran hsame.hist.grow
    (marked_runs h1 hl hact hm (fun v hv => ⟨s, hmem, hsv v hv⟩) f))

/-- `change_calls` in the words of the clause: an update signal that existed when the callbacks last ran, and is a
    variable (legacy state, an implicit binding, or a variable of the parent in an attribute), a store
    subscription, or a property of a state proxy in the value of a prop. -/
theorem update_signal_calls (hw : p.Wf) {st : St} (h : Exec p false st) (hs : pending p st = false) {e i : Nat} {k : Which}
    (ha : At p e i k.role) : ∃ l env, lab p e = some l ∧ l.i = i ∧ lastRun e st.hist = some env ∧
      ∀ s ∈ signals p l env, (∀ j x, s ≠ .prop j x) → (∀ j, s ≠ .ver j) → ∀ (ev : Pkg91AnnexBLegacy13.Ev),
        (Pkg91AnnexBLegacy16.event p ev st).mem.env s ≠ st.mem.env s → ∀ f,
          Called p i k st (flush p (f + 1) (Pkg91AnnexBLegacy16.event p ev st)) := by
  obtain ⟨l, hl, hi, hr, _⟩ := at_lab ha
  obtain ⟨v, hv⟩ := settled_ran hw h hs hl (list_active hr)
  obtain ⟨env, D, h1, h2, _⟩ := signals_recorded hw h hl hr hv
  refine ⟨l, env, hl, hi, h1, fun s hs h3 h4 ev hc f => ?_⟩
  exact change_calls hw h ha (by rw [h2]; exact List.mem_append_left _ hs)
    (plain_of h3 h4 (not_plain_prev (signals_signal hs))) hc f

/-- **A write marks every list that depends on it** (sec-markreactions): if a write by other code than effect `e`
    changes a location that a signal recorded by `e` depends on, through any number of props, `e` is marked, or
    scheduled for the next batch while the user effects run. `batch_runs_iff` then says whether it runs. -/
theorem write_marks {a : Option Nat} {ph : Phase} {st : St} {w : Src × Cell} {e : Nat} (hn : a ≠ some e)
    (hc : st.mem.env w.1 ≠ some w.2) (hd : w.1 ∈ clos p st.mem.der (st.deps e)) :
    (wr p a ph st w).mark e = true ∨ (ph = .user ∧ (wr p a ph st w).next e = true) := by
  unfold wr
  rw [ite_eq_right hc]
  cases ph
  · exact Or.inl (by simp [hd, hn])
  · exact Or.inl (by simp [hd, hn])
  · exact Or.inr ⟨rfl, by simp [hd, hn]⟩

/-- **An assignment of the component to its own prop makes the callbacks run** (legacy.lifecycle.update-signals:
    the deriveds of the declared props that are not bound are update signals), if the component is not immutable. (An
    assignment to a bound prop is one to a variable of the parent, for `change_calls`.) For an immutable
    component see `immutable_change_calls`. -/
theorem own_prop_calls (hw : p.Wf) {st : St} (h : Exec p false st) (hs : pending p st = false) {e i : Nat} {k : Which}
    (ha : At p e i k.role) (him : (p.comp i).immutable = false) {x : String} (hx : (p.comp i).props.contains x = true)
    (hb : bindOf p i x = none)
    {ev : Pkg91AnnexBLegacy13.Ev} {a : Expr} (hev : evStmts p ev = (i, [.set x a]))
    (hc : let env := (ensure p (sigC p i st.mem.env a) st.mem).env
      env (.prop i x) ≠ some (setCell false env (.prop i x) (evalE p i env a))) (f : Nat) :
    Called p i k st (flush p (f + 1) (Pkg91AnnexBLegacy16.event p ev st)) := by
  obtain ⟨l, hl, rfl, hr, _⟩ := at_lab ha
  have hact := list_active hr
  have h1 := h.event ev
  have hsame := same_event (p := p) e ev st
  obtain ⟨v, hv⟩ := settled_ran hw h hs hl hact
  have hd : Src.prop l.i x ∈ st.deps e := by
    obtain ⟨env, D, _, h2, _⟩ := signals_recorded hw h hl hr hv
    rw [h2]
    exact List.mem_append_left _ (mem_signals.mpr (Or.inr (Or.inr (Or.inr ⟨him, Or.inr ⟨x, hx, hb, rfl⟩⟩))))
  have hle := ((h.inv hw).eff e l hl hact (by simp)).le v hv (.prop l.i x)
  have hkey : (Pkg91AnnexBLegacy16.event p ev st).mark e = true ∧
      st.mem.wv (.prop l.i x) < (Pkg91AnnexBLegacy16.event p ev st).mem.wv (.prop l.i x) := by
    unfold Pkg91AnnexBLegacy16.event
    rw [tabulate_eq, hev]
    simp only [stmtSteps, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, doStep, stmtReads]
    have hsrc : src p l.i x = .prop l.i x := by unfold src srcAt; rw [owner_unbound hb]; exact ite_eq_left hx
    simp only [stmtW, assignW, hsrc, immAt, him, List.foldl_cons, List.foldl_nil]
    dsimp only at hc
    have hle2 := ensure_le (p := p) (sigC p l.i st.mem.env a) st.mem (.prop l.i x)
    unfold wr
    rw [ite_eq_right hc]
    refine ⟨by simp [clos, closR_sub hd], ?_⟩
    dsimp only
    refine Nat.lt_of_le_of_lt hle2 ?_
    rw [assign_wv]
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (write_changes (w := (.prop l.i x, _)) _ hc).symm
  refine Ran.called h (exec_flush _ h1) ha (grow_ran hsame.hist.grow
    (marked_runs h1 hl hact hkey.1 (fun v' hv' => ⟨.prop l.i x, hsame.deps ▸ hd, ?_⟩) f))
  rw [hsame.snap, hv] at hv'
  cases hv'
  exact Nat.lt_of_le_of_lt hle hkey.2

/-- In a part of an execution effect `e` runs, or it does not and what it recorded stays. -/
def Kept (e : Nat) (st st' : St) : Prop :=
  Ran e st st' ∨ (NotRan e st st' ∧ st'.deps e = st.deps e ∧ st'.snap e = st.snap e)

theorem Same.kept {e : Nat} {a b : St} (h : Same e a b) : Kept e a b := Or.inr ⟨h.hist, h.deps, h.snap⟩

theorem Kept.grow {e : Nat} {a b : St} : Kept e a b → Grow a b
  | Or.inl ⟨T, h, _⟩ => ⟨T, h⟩
  | Or.inr h => h.1.grow

theorem Kept.trans {e : Nat} {a b c : St} (h : Kept e a b) (h' : Kept e b c) : Kept e a c := by
  rcases h with h | h
  · exact Or.inl (ran_grow h h'.grow)
  · rcases h' with h' | h'
    · exact Or.inl (grow_ran h.1.grow h')
    · exact Or.inr ⟨h.1.trans h'.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem kept_visit {ph : Phase} {e : Nat} {l : Lab} (hl : lab p e = some l) (ha : Role.active l.role = true) (st : St) :
    Kept e st (visit p ph e st) := by
  by_cases hc : st.mark e = true ∧ changed (check p e st) e = true
  · exact Or.inl ((visit_runs hl ha st).1.mpr hc)
  · refine Or.inr ⟨(visit_runs hl ha st).2.resolve_left fun h => hc ((visit_runs hl ha st).1.mp h), ?_⟩
    unfold visit
    rw [hl]
    simp only [ha, Bool.true_and]
    split
    · rename_i hm
      split
      · rename_i hc'; exact absurd ⟨hm, hc'⟩ hc
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem kept_flush {e : Nat} {l : Lab} (hl : lab p e = some l) (ha : Role.active l.role = true) : ∀ (f : Nat) {st : St},
    Exec p false st → Kept e st (flush p f st)
  | 0, st, _ => (Same.refl e st).kept
  | f + 1, st, h => by
    unfold flush
    split
    · obtain ⟨s, _, h2, h3⟩ := batch_visit h hl
      exact ((h2.kept.trans (kept_visit hl ha s)).trans h3.kept).trans (kept_flush hl ha f (exec_batch h))
    · exact (Same.refl e st).kept

theorem settled_hold (hw : p.Wf) {st : St} (h : Exec p false st) (hs : pending p st = false) {e : Nat} {l : Lab}
    (hl : lab p e = some l) (hq : Quiet p l) : Hold p e st := by
  rcases h.quiet hw e l hl hq (by simp) with h1 | ⟨h1, _⟩ | h1
  · rw [settled_mark hs hl (list_active hq.1)] at h1; cases h1
  · cases h1
  · exact h1

/-- **Every change of an update signal makes the callbacks run** (legacy.lifecycle.update-signals), those of
    the values of props that are passed on through several components included, for callbacks that write nothing
    themselves: after an event and a flush that ended, the callbacks have been called, or they have not and every
    signal that the list had recorded is up to date and has the content that it had before. -/
theorem called_or_same (hw : p.Wf) {st : St} (h : Exec p false st) (hs : pending p st = false) {e i : Nat} {k : Which}
    (ha : At p e i k.role) (hq : ∀ cb ∈ k.cbs p i, cb.body = []) (ev : Pkg91AnnexBLegacy13.Ev) (f : Nat)
    (hs' : pending p (flush p f (Pkg91AnnexBLegacy16.event p ev st)) = false) :
    let st' := flush p f (Pkg91AnnexBLegacy16.event p ev st)
    Called p i k st st' ∨
      (NotRan e st st' ∧ Fresh p st'.mem (st.deps e) ∧ ∀ s ∈ st.deps e, st'.mem.env s = st.mem.env s) := by
  obtain ⟨l, hl, rfl, hr, hcb⟩ := at_lab ha
  have hq : Quiet p l := ⟨hr, by rw [hcb]; exact hq⟩
  have h1 := h.event ev
  have h2 := exec_flush f h1
  rcases (same_event (p := p) e ev st).kept.trans (kept_flush hl (list_active hr) f h1) with h3 | ⟨h3, h4, h5⟩
  · exact Or.inl (h3.called h h2 ha)
  · obtain ⟨v, a1, a2, _⟩ := settled_hold hw h hs hl hq
    obtain ⟨v', b1, b2, b3⟩ := settled_hold hw h2 hs' hl hq
    rw [h5, a1] at b1; cases b1
    rw [h4] at b2 b3
    exact Or.inr ⟨h3, b3, fun s hd =>
      ((later_event ev st).trans (later_flush f _) s).2 ((b2 s hd).trans (a2 s hd).symm)⟩

/-! ## The props of an immutable instance -/

theorem mine_at {e i : Nat} {k : Which} (h : At p e i k.role) : mine p i e = true := by
  obtain ⟨l, hl, h1, hr, _⟩ := at_lab h
  exact (mine_lab hl).mpr ⟨h1, hr⟩

/-- An immutable component records the version of its props, and no other signal of its props. -/
theorem ver_recorded (hw : p.Wf) {u : Bool} {st : St} (h : Exec p u st) {e i : Nat} {k : Which} (ha : At p e i k.role)
    (him : (p.comp i).immutable = true) {v : Src → Nat} (hv : st.snap e = some v) : Src.ver i ∈ st.deps e := by
  obtain ⟨l, hl, rfl, hr, _⟩ := at_lab ha
  obtain ⟨env, D, _, h2, _⟩ := signals_recorded hw h hl hr hv
  rw [h2]
  exact List.mem_append_left _ (ver_signals him env)

/-- **What a check of the callbacks of an immutable component compares** (legacy.lifecycle.update-signals): the
    values of its props now with those at the start of the previous run of its callbacks. If the props get a new version, some prop
    is not the same (not StrictEquals to it); if they do not, every prop is the same. -/
theorem immutable_previous (hw : p.Wf) {u : Bool} {st : St} (h : Exec p u st) {e i : Nat} {k : Which} (ha : At p e i k.role)
    (him : (p.comp i).immutable = true) {v : Src → Nat} (hv : st.snap e = some v) :
    ∃ env, lastOf p i st.hist = some env ∧
      let m := (check p e st).mem
      (m.wv (.ver i) = st.mem.wv (.ver i) ∧ props p i m.env = props p i env) ∨
      (m.wv (.ver i) = st.mem.wv (.ver i) + 1 ∧ propsChanged (some (.vals (props p i env))) (props p i m.env) = true) := by
  have hi := h.inv hw
  have hd := ver_recorded hw h ha him hv
  have hme := mine_at ha
  obtain ⟨l, hl, rfl, hr, _⟩ := at_lab ha
  obtain ⟨env0, _, h1, _⟩ := signals_recorded hw h hl hr hv
  obtain ⟨env, h2, _⟩ := lastOf_since hme h1
  have hp := hi.g.prev l.i him
  rw [h2] at hp
  refine ⟨env, h2, ?_⟩
  dsimp only
  have hm : MInv p (check p e st).mem := ensure_minv hi.g.mem
  obtain ⟨l', a1, a2, a3⟩ := ver_lab hl him
  have hcur : (check p e st).mem.env (.prev l.i) = some (.vals (props p l.i (check p e st).mem.env)) := by
    rw [← a3]
    exact fresh_cur hm a1 a2 (by rw [a3]; exact hd) (ensure_fresh hw _ hi.g.mem)
  rcases ensure_ver hw l.i (st.deps e) st.mem with ⟨c1, c2⟩ | ⟨c1, vs, c2, c3⟩
  · refine Or.inl ⟨c2, ?_⟩
    have := hcur.symm.trans (c1.trans hp)
    simpa using this
  · refine Or.inr ⟨c1, ?_⟩
    have := c2.symm.trans hcur
    simp only [Option.some.injEq, Cell.vals.injEq] at this
    rw [hp, this] at c3
    exact c3

/-- **When the props of an immutable component count as changed for a list of callbacks**
    (legacy.lifecycle.update-signals): when the list is checked, the recorded version of the props is another one if and only if
    the values of the props now, or those at a run of the callbacks of the component since the last run of this
    list, are not those at the last run of this list. (NaN is never the same as itself.) -/
theorem immutable_changed_iff (hw : p.Wf) {u : Bool} {st : St} (h : Exec p u st) {e i : Nat} {k : Which}
    (ha : At p e i k.role) (him : (p.comp i).immutable = true) {v : Src → Nat} (hv : st.snap e = some v) :
    ∃ env, lastRun e st.hist = some env ∧
      let m := (check p e st).mem
      ((∃ env' ∈ m.env :: since p i e st.hist, props p i env' ≠ props p i env) → m.wv (.ver i) ≠ v (.ver i)) ∧
      ((∀ x ∈ props p i env, x ≠ .nan) → m.wv (.ver i) ≠ v (.ver i) →
        ∃ env' ∈ m.env :: since p i e st.hist, props p i env' ≠ props p i env) := by
  obtain ⟨envn, h1, h2⟩ := immutable_previous hw h ha him hv
  have hme := mine_at ha
  obtain ⟨l, hl, rfl, hr, _⟩ := at_lab ha
  have hE := (h.inv hw).eff e l hl (list_active hr) (by simp)
  obtain ⟨env, _, h3, _⟩ := signals_recorded hw h hl hr hv
  obtain ⟨c1, c2⟩ := hE.cmp v hv him hme env h3
  have hle := hE.le v hv (.ver l.i)
  obtain ⟨envn', h4, h5⟩ := lastOf_since hme h3
  rw [h1] at h4; cases h4
  refine ⟨env, h3, ?_⟩
  dsimp only at h2 ⊢
  -- with the version of the last run, the previous run of the callbacks had the props of that run
  have hn : st.mem.wv (.ver l.i) = v (.ver l.i) → props p l.i envn = props p l.i env := fun hv => by
    rcases h5 with rfl | h5
    · rfl
    · exact c1 hv _ h5
  constructor
  · rintro ⟨env', h6, h7⟩ hc
    rcases h2 with ⟨h2, h8⟩ | ⟨h2, _⟩
    · have hs := h2.symm.trans hc
      rcases List.mem_cons.mp h6 with rfl | h6
      · exact h7 (h8.trans (hn hs))
      · exact h7 (c1 hs _ h6)
    · omega
  · intro hnan hc
    refine Classical.byContradiction fun hno => hc ?_
    have hall : ∀ env' ∈ (check p e st).mem.env :: since p l.i e st.hist, props p l.i env' = props p l.i env :=
      fun env' hm => Classical.byContradiction fun hne => hno ⟨env', hm, hne⟩
    have hs := c2 (fun env' hm => hall env' (List.mem_cons_of_mem _ hm)) hnan
    rcases h2 with ⟨h2, _⟩ | ⟨h2, h8⟩
    · exact h2.trans hs
    · have h9 : propsChanged (some (.vals (props p l.i envn))) (props p l.i (check p e st).mem.env) = false := by
        refine propsChanged_false.mpr ⟨(hn hs).trans (hall _ List.mem_cons_self).symm, ?_⟩
        rw [hall _ List.mem_cons_self]; exact hnan
      rw [h9] at h8; cases h8

theorem since_nil {i e : Nat} : ∀ {h : List (Nat × E)}, (∀ x ∈ h, mine p i x.1 = true → x.1 = e) → since p i e h = []
  | [], _ => rfl
  | x :: h, hx => by
    unfold since
    split
    · rfl
    · rename_i hne
      split
      · rename_i hm; exact absurd (hx x List.mem_cons_self hm) hne
      · exact since_nil fun y hy => hx y (List.mem_cons_of_mem _ hy)

/-- **The props of an immutable component are considered changed only when some prop is not the same as at the
    previous run** (legacy.lifecycle.update-signals), for a component with one list of callbacks: at a check, the
    version of the props is another one if and only if the props are not those at the last run of the list. -/
theorem immutable_single (hw : p.Wf) {u : Bool} {st : St} (h : Exec p u st) {e i : Nat} {k : Which}
    (ha : At p e i k.role) (him : (p.comp i).immutable = true) (h1 : ∀ j, mine p i j = true → j = e)
    {v : Src → Nat} (hv : st.snap e = some v) :
    ∃ env, lastRun e st.hist = some env ∧ ((∀ x ∈ props p i env, x ≠ .nan) →
      ((check p e st).mem.wv (.ver i) ≠ v (.ver i) ↔ props p i (check p e st).mem.env ≠ props p i env)) := by
  obtain ⟨env, h2, h3, h4⟩ := immutable_changed_iff hw h ha him hv
  rw [since_nil fun x _ => h1 x.1] at h3 h4
  refine ⟨env, h2, fun hn => ⟨fun hc => ?_, fun hc => h3 ⟨_, List.mem_singleton_self _, hc⟩⟩⟩
  obtain ⟨env', h5, h6⟩ := h4 hn hc
  rw [List.mem_singleton.mp h5] at h6; exact h6

/-- **When the callbacks of an immutable component run** (legacy.lifecycle.update-signals): at the visit of a
    batch, the list runs if and only if it is marked, and another signal that it recorded has another version,
    or the props now, or those at a run of the callbacks of the component since the last run of this list, are
    not the same as at that last run. -/
theorem immutable_runs_iff (hw : p.Wf) {st : St} (h : Exec p false st) (hs : pending p st = false) {e i : Nat} {k : Which}
    (ha : At p e i k.role) (him : (p.comp i).immutable = true) {env : E} (hl : lastRun e st.hist = some env)
    (hn : ∀ x ∈ props p i env, x ≠ .nan) (ev : Pkg91AnnexBLegacy13.Ev) :
    ∃ v s u, st.snap e = some v ∧ Exec p u s ∧ Same e (Pkg91AnnexBLegacy16.event p ev st) s ∧
      (Ran e (Pkg91AnnexBLegacy16.event p ev st) (batch p (Pkg91AnnexBLegacy16.event p ev st)) ↔ s.mark e = true ∧
        ((∃ g ∈ st.deps e, g ≠ .ver i ∧ (check p e s).mem.wv g ≠ v g) ∨
          ∃ env' ∈ (check p e s).mem.env :: since p i e s.hist, props p i env' ≠ props p i env)) := by
  obtain ⟨l, hlab, hi, hr, _⟩ := at_lab ha
  have hact := list_active hr
  obtain ⟨v, hv⟩ := settled_ran hw h hs hlab hact
  have h1 := h.event ev
  have hsame := same_event (p := p) e ev st
  obtain ⟨s, h2, h3, _, h4⟩ := batch_runs_iff hw h1 hlab hact
  rw [hsame.snap, hsame.deps] at h4
  have hvs : s.snap e = some v := h3.snap.trans (hsame.snap.trans hv)
  obtain ⟨env1, h5, h6, h7⟩ := immutable_changed_iff hw h2 ha him hvs
  have hlast : ∀ {a b : St}, NotRan e a b → lastRun e b.hist = lastRun e a.hist := by
    rintro a b ⟨T, h1, h2⟩
    have : T.find? (fun x => x.1 == e) = none := List.find?_eq_none.mpr fun x hx => by simpa using h2 x hx
    rw [h1]; simp [lastRun, List.find?_append, this]
  rw [hlast h3.hist, hlast hsame.hist, hl] at h5
  cases h5
  have hd := ver_recorded hw h ha him hv
  refine ⟨v, s, _, hv, h2, h3, h4.trans (and_congr Iff.rfl ?_)⟩
  constructor
  · intro hc
    obtain ⟨g, g1, g2⟩ := hc v hv
    by_cases hg : g = .ver i
    · subst hg; exact Or.inr (h7 hn g2)
    · exact Or.inl ⟨g, g1, hg, g2⟩
  · rintro hc v' hv'
    rw [hv] at hv'; cases hv'
    rcases hc with ⟨g, g1, _, g2⟩ | hc
    · exact ⟨g, g1, g2⟩
    · exact ⟨_, hd, h6 hc⟩

/-- After a flush that ended, the props of an immutable component are those at the last run of each list of its
    callbacks that writes nothing itself. -/
theorem immutable_settled (hw : p.Wf) {st : St} (h : Exec p false st) (hs : pending p st = false) {e i : Nat} {k : Which}
    (ha : At p e i k.role) (him : (p.comp i).immutable = true) (hq : ∀ cb ∈ k.cbs p i, cb.body = []) :
    ∃ env, lastRun e st.hist = some env ∧ props p i st.mem.env = props p i env := by
  have hi := h.inv hw
  have hme := mine_at ha
  obtain ⟨l, hl, rfl, hr, hcb⟩ := at_lab ha
  obtain ⟨v, h1, h2, h3⟩ := settled_hold hw h hs hl ⟨hr, by rw [hcb]; exact hq⟩
  have hd := ver_recorded hw h ha him h1
  obtain ⟨env, _, h4, _⟩ := signals_recorded hw h hl hr h1
  obtain ⟨envn, h5, h6⟩ := lastOf_since hme h4
  have hc := ((hi.eff e l hl (list_active hr) (by simp)).cmp v h1 him hme env h4).1 (h2 _ hd)
  obtain ⟨l', a1, a2, a3⟩ := ver_lab hl him
  have hp := fresh_cur hi.g.mem a1 a2 (by rw [a3]; exact hd) h3
  rw [a3, hi.g.prev l.i him, h5] at hp
  simp only [Option.map_some, Option.some.injEq, Cell.vals.injEq] at hp
  refine ⟨env, h4, hp.symm.trans ?_⟩
  rcases h6 with rfl | h6
  · rfl
  · exact hc _ h6

/-- **If a prop of an immutable component is not the same after an event as before it, the callbacks run**
    (legacy.lifecycle.update-signals), whoever changed it, the component itself included: for callbacks that
    write nothing themselves, in every flush that ended. -/
theorem immutable_change_calls (hw : p.Wf) {st : St} (h : Exec p false st) (hs : pending p st = false) {e i : Nat}
    {k : Which} (ha : At p e i k.role) (him : (p.comp i).immutable = true) (hq : ∀ cb ∈ k.cbs p i, cb.body = [])
    (ev : Pkg91AnnexBLegacy13.Ev) (f : Nat) (hs' : pending p (flush p f (Pkg91AnnexBLegacy16.event p ev st)) = false)
    (hc : props p i (flush p f (Pkg91AnnexBLegacy16.event p ev st)).mem.env ≠ props p i st.mem.env) :
    Called p i k st (flush p f (Pkg91AnnexBLegacy16.event p ev st)) := by
  have h1 := h.event ev
  have h2 := exec_flush f h1
  obtain ⟨l, hl, _, hr, _⟩ := at_lab ha
  rcases (same_event (p := p) e ev st).kept.trans (kept_flush hl (list_active hr) f h1) with h3 | ⟨⟨T, h3, h4⟩, _⟩
  · exact h3.called h h2 ha
  · exfalso
    obtain ⟨env, a1, a2⟩ := immutable_settled hw h hs ha him hq
    obtain ⟨env', b1, b2⟩ := immutable_settled hw h2 hs' ha him hq
    have : T.find? (fun x => x.1 == e) = none := List.find?_eq_none.mpr fun x hx => by simpa using h4 x hx
    rw [h3] at b1
    have h5 : lastRun e (T ++ st.hist) = lastRun e st.hist := by simp [lastRun, List.find?_append, this]
    rw [h5, a1] at b1; cases b1
    exact hc (b2.trans a2.symm)

end SvelteLegacy.Pkg91AnnexBLegacy16
