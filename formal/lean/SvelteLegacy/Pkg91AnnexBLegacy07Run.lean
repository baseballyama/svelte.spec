/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-07): how the machine of `Pkg91AnnexBLegacy07`
  runs: which entries a flush runs and what they log (`mem_flushRuns`, `flush_log`), that nothing is
  dirty after a flush (`flush_quiet`), and what each operation does to the versions of the signals.
-/
import SvelteLegacy.Pkg91AnnexBLegacy07

namespace SvelteLegacy.Pkg91AnnexBLegacy07

open SvelteCore SvelteLegacy.LegacyFull

/-! ## Equality of the values of the model -/

theorem isUndefined_iff (v : Val) : isUndefined O v = true ↔ v = .undef := by
  cases v <;> simp [isUndefined, O, valTypeOf]

theorem isUndefined_false_iff (v : Val) : isUndefined O v = false ↔ v ≠ .undef := by
  cases v <;> simp [isUndefined, O, valTypeOf]

/-- Whether a value is an object. -/
def Val.isObj : Val → Bool
  | .obj _ => true
  | _ => false

theorem isObj_iff (v : Val) : v.isObj = true ↔ ∃ a, v = .obj a := by
  cases v <;> simp [Val.isObj]

/-- SafeEquals (sec-safeequals) on the values of the model: the same value, not an object. -/
theorem safeEquals_iff (a b : Val) : safeEquals O a b = true ↔ a = b ∧ a.isObj = false := by
  cases a <;> cases b <;> simp [safeEquals, O, seq, valTypeOf, Val.isObj] <;>
    first | rfl | (intro h; subst h; rfl) | skip

/-- StrictEquals (sec-strictequals) on the values of the model: the same value, not NaN. -/
theorem strictEquals_iff (a b : Val) : strictEquals O a b = true ↔ a = b ∧ a ≠ .nan := by
  simp [strictEquals, O, seq]

theorem legacyEquals_eq {imm : Bool} {a b : Val} (h : legacyEquals O imm a b = true) : a = b := by
  cases imm
  · exact ((safeEquals_iff a b).mp (by simpa [legacyEquals] using h)).1
  · exact ((strictEquals_iff a b).mp (by simpa [legacyEquals] using h)).1

/-- A write to a source or derived always leaves it with the written value. -/
theorem jsSet_val (imm : Bool) (cur : Val × Nat) (v : Val) : (jsSet O imm cur v).1 = v := by
  unfold jsSet
  split
  · rename_i h; exact (legacyEquals_eq h).symm
  · rfl

theorem jsSet_le (imm : Bool) (cur : Val × Nat) (v : Val) : cur.2 ≤ (jsSet O imm cur v).2 := by
  unfold jsSet; split <;> simp

/-- A write invalidates exactly when the equality function says that the value is not Equal
    (InternalSet step 1, sec-internalset). -/
theorem jsSet_ver_iff (imm : Bool) (cur : Val × Nat) (v : Val) :
    (jsSet O imm cur v).2 ≠ cur.2 ↔ legacyEquals O imm v cur.1 = false := by
  unfold jsSet
  cases h : legacyEquals O imm v cur.1 <;> simp

theorem jsSet_keeps_or (imm : Bool) (cur : Val × Nat) (v : Val) :
    jsSet O imm cur v = cur ∨ cur.2 < (jsSet O imm cur v).2 := by
  unfold jsSet
  cases h : legacyEquals O imm v cur.1 <;> simp

theorem not_equal_of_ne {imm : Bool} {a b : Val} (h : a ≠ b) : legacyEquals O imm a b = false := by
  cases hh : legacyEquals O imm a b
  · rfl
  · exact absurd (legacyEquals_eq hh) h

theorem not_equal_of_obj {a b : Val} (h : a.isObj = true) : legacyEquals O false a b = false := by
  cases hh : legacyEquals O false a b
  · rfl
  · have := ((safeEquals_iff a b).mp (by simpa [legacyEquals] using hh)).2
    rw [h] at this; cases this

theorem propGet_fst (c v : Val) : (propGet O c v).1 = if v = .undef then c else v := by
  unfold propGet
  by_cases h : v = .undef
  · simp [h, (isUndefined_iff .undef).mpr rfl]
  · simp [h, (isUndefined_false_iff v).mpr h]

theorem propGet_snd (c v : Val) : (propGet O c v).2 = if v = .undef then c else .undef := by
  unfold propGet
  by_cases h : v = .undef
  · simp [h, (isUndefined_iff .undef).mpr rfl]
  · simp only [h, (isUndefined_false_iff v).mpr h, ite_false, Bool.false_eq_true]; rfl

section
variable (P : Prog)

/-! ## The runs of a flush -/

/-- The run of the entry at position `i` in the given phase of a flush whose settled state is `s`,
    if it runs. -/
def runOf (s : St) (user : Bool) (i : Nat) : Option Ev :=
  match P.entries[i]? with
  | none => none
  | some e =>
    if decide (e.kind = .user) = user ∧ stale P s i e = true then some (.run i (vals P s e)) else none

/-- The runs of a flush of `st`, in order: the traversal and then the user effects. -/
def flushRuns (st : St) : List Ev :=
  (List.range P.entries.length).filterMap (runOf P (settle P st) false) ++
    (List.range P.entries.length).filterMap (runOf P (settle P st) true)

/-- Two states with the same objects, sources and cells. -/
structure Same (s t : St) : Prop where
  heap : t.heap = s.heap
  srcs : t.srcs = s.srcs
  cells : t.cells = s.cells

theorem Same.rfl' (s : St) : Same s s := ⟨rfl, rfl, rfl⟩

theorem Same.trans' {s t u : St} (h : Same s t) (g : Same t u) : Same s u :=
  ⟨g.heap.trans h.heap, g.srcs.trans h.srcs, g.cells.trans h.cells⟩

variable {P}

theorem Same.ver {s t : St} (h : Same s t) : ver t = ver s := by
  funext x; cases x <;> simp [Pkg91AnnexBLegacy07.ver, h.srcs, h.cells]

theorem Same.vals {s t : St} (h : Same s t) (e : Entry) : vals P t e = vals P s e := by
  simp [Pkg91AnnexBLegacy07.vals, propVal, getter, passedVal, h.heap, h.srcs, h.cells]

theorem Same.stale {s t : St} (h : Same s t) (i : Nat) (hl : t.last i = s.last i) (e : Entry) :
    stale P t i e = stale P s i e := by
  simp [Pkg91AnnexBLegacy07.stale, h.ver, hl]

theorem Same.runOf {s t : St} (h : Same s t) (u : Bool) (i : Nat) (hl : t.last i = s.last i) :
    runOf P t u i = runOf P s u i := by
  unfold Pkg91AnnexBLegacy07.runOf
  cases P.entries[i]? with
  | none => rfl
  | some e => simp only [h.stale i hl e, h.vals e]

variable (P)

theorem visit_spec (u : Bool) (st : St) (i : Nat) :
    Same st (visit P u st i) ∧
      (visit P u st i).log = st.log ++ (runOf P st u i).toList ∧
      ∀ k, (visit P u st i).last k =
        if k = i ∧ (runOf P st u i).isSome = true then some (ver st) else st.last k := by
  unfold visit runOf
  cases P.entries[i]? with
  | none => simp [Same.rfl']
  | some e =>
    by_cases h : decide (e.kind = .user) = u ∧ stale P st i e = true
    · simp only [ite_eq_left h]
      refine ⟨⟨rfl, rfl, rfl⟩, by simp [runEntry], fun k => by simp [runEntry]⟩
    · simp only [ite_eq_right h]
      exact ⟨Same.rfl' _, by simp, fun k => by simp⟩

theorem visits_spec (u : Bool) : ∀ (L : List Nat) (st : St), L.Nodup →
    Same st (L.foldl (visit P u) st) ∧
      (L.foldl (visit P u) st).log = st.log ++ L.filterMap (runOf P st u) ∧
      ∀ k, (L.foldl (visit P u) st).last k =
        if k ∈ L ∧ (runOf P st u k).isSome = true then some (ver st) else st.last k
  | [], st, _ => ⟨Same.rfl' _, by simp, fun k => by simp⟩
  | i :: L, st, hnd => by
    obtain ⟨hs, hl, hk⟩ := visit_spec P u st i
    obtain ⟨hi, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hs', hl', hk'⟩ := visits_spec u L (visit P u st i) hnd'
    have hne : ∀ k ∈ L, k ≠ i := fun k hk e => hi (e ▸ hk)
    have hro : ∀ k ∈ L, runOf P (visit P u st i) u k = runOf P st u k := fun k hkL =>
      hs.runOf u k (by rw [hk]; simp [hne k hkL])
    refine ⟨hs.trans' hs', ?_, fun k => ?_⟩
    · simp only [List.foldl_cons]
      rw [hl', hl, List.append_assoc]
      congr 1
      have hfm : L.filterMap (runOf P (visit P u st i) u) = L.filterMap (runOf P st u) := by
        clear hl' hk' hs' hnd hnd' hi hne
        induction L with
        | nil => rfl
        | cons a t ih =>
          simp only [List.filterMap_cons, hro a (by simp)]
          rw [ih (fun k hk => hro k (by simp [hk]))]
      rw [hfm]
      cases h : runOf P st u i <;> simp [h]
    · simp only [List.foldl_cons]
      rw [hk', hk, hs.ver]
      by_cases hkL : k ∈ L
      · rw [hro k hkL]; simp [hkL, hne k hkL]
      · by_cases hki : k = i
        · subst hki; simp [hkL]
        · simp [hkL, hki]

theorem phases_disjoint (s : St) (i : Nat) (h : (runOf P s false i).isSome = true) :
    runOf P s true i = none := by
  unfold runOf at h ⊢
  cases he : P.entries[i]? with
  | none => rfl
  | some e =>
    rw [he] at h
    by_cases hu : e.kind = .user <;> simp [hu] at h ⊢

/-- The state of a flush before step 5 of CreateLegacyProp. -/
theorem flush_core (st : St) : ∃ s, flush P st = endFlush P s ∧ Same (settle P st) s ∧
    s.log = st.log ++ flushRuns P st ∧
    ∀ k, s.last k = if k < P.entries.length ∧
        ((runOf P (settle P st) false k).isSome = true ∨ (runOf P (settle P st) true k).isSome = true)
      then some (ver (settle P st)) else st.last k := by
  have hnd : (List.range P.entries.length).Nodup := List.nodup_range
  obtain ⟨h1, l1, k1⟩ := visits_spec P false _ (settle P st) hnd
  obtain ⟨h2, l2, k2⟩ := visits_spec P true _
    ((List.range P.entries.length).foldl (visit P false) (settle P st)) hnd
  have hro : ∀ k, runOf P ((List.range P.entries.length).foldl (visit P false) (settle P st)) true k =
      runOf P (settle P st) true k := by
    intro k
    by_cases hr : k ∈ List.range P.entries.length ∧ (runOf P (settle P st) false k).isSome = true
    · rw [phases_disjoint P _ k hr.2]
      have := phases_disjoint P (settle P st) k hr.2
      unfold runOf at this ⊢
      have hf := hr.2
      unfold runOf at hf
      cases he : P.entries[k]? with
      | none => rfl
      | some e =>
        rw [he] at hf
        by_cases hu : e.kind = .user <;> simp [hu] at hf ⊢
    · exact h1.runOf true k (by rw [k1, ite_eq_right hr])
  refine ⟨_, rfl, h1.trans' h2, ?_, fun k => ?_⟩
  · rw [l2, l1]
    unfold flushRuns
    have : (List.range P.entries.length).filterMap
        (runOf P ((List.range P.entries.length).foldl (visit P false) (settle P st)) true) =
        (List.range P.entries.length).filterMap (runOf P (settle P st) true) := by
      congr 1; funext k; exact hro k
    rw [this, List.append_assoc]
    rfl
  · rw [k2, hro, k1, h1.ver]
    have hl : (settle P st).last k = st.last k := rfl
    rw [hl]
    by_cases hk : k < P.entries.length <;>
      cases (runOf P (settle P st) false k).isSome <;> cases (runOf P (settle P st) true k).isSome <;>
      simp [hk]

/-- **What a flush logs** (sec-flush): exactly the runs `flushRuns`. -/
theorem flush_log (st : St) : (flush P st).log = st.log ++ flushRuns P st := by
  obtain ⟨s, h, _, hl, _⟩ := flush_core P st
  rw [h]; exact hl

theorem flush_heap (st : St) : (flush P st).heap = st.heap := by
  obtain ⟨s, h, hs, _, _⟩ := flush_core P st
  rw [h]; exact hs.heap

theorem flush_srcs (st : St) : (flush P st).srcs = st.srcs := by
  obtain ⟨s, h, hs, _, _⟩ := flush_core P st
  rw [h]; exact hs.srcs

theorem flush_passedVal (st : St) (j : Nat) : passedVal P (flush P st) j = passedVal P st j := by
  simp [passedVal, flush_heap, flush_srcs]

theorem flush_cells (st : St) (r : Bool) (j : Nat) :
    (flush P st).cells r j =
      if r = false ∧ passedVal P st j ≠ .undef then { freshCell P st r j with fb := .undef }
      else freshCell P st r j := by
  obtain ⟨s, h, hs, _, _⟩ := flush_core P st
  rw [h]
  have hp : passedVal P s j = passedVal P st j := by
    simp only [passedVal, hs.heap, hs.srcs]; rfl
  have hc : s.cells r j = freshCell P st r j := by rw [hs.cells]; rfl
  simp only [endFlush, hp, hc]
  by_cases hu : passedVal P st j = .undef
  · simp [hu, (isUndefined_iff .undef).mpr rfl]
  · simp [hu, (isUndefined_false_iff _).mpr hu]

theorem flush_val (st : St) (r : Bool) (j : Nat) :
    ((flush P st).cells r j).val = (freshCell P st r j).val ∧
      ((flush P st).cells r j).seen = (freshCell P st r j).seen := by
  rw [flush_cells]; split <;> exact ⟨rfl, rfl⟩

theorem flush_ver (st : St) : ver (flush P st) = ver (settle P st) := by
  funext s
  cases s with
  | src x => simp only [ver, flush_srcs]; rfl
  | prop j => simp only [ver, (flush_val P st false j).1]; rfl
  | raw j => simp only [ver, (flush_val P st true j).1]; rfl

/-! ## Quiet states -/

/-- Nothing is dirty: every derived is up to date, and every entry has run since the last change of
    each signal that it reads. This holds after every flush (`flush_quiet`). -/
structure Quiet (st : St) : Prop where
  cells : ∀ r j, cellStale P st r j = false
  entries : ∀ i e, P.entries[i]? = some e → stale P st i e = false

variable {P}

theorem cellStale_false_iff (st : St) (r : Bool) (j : Nat) :
    cellStale P st r j = false ↔
      ∀ x ∈ cellDeps P r j, (st.srcs x).2 = (st.cells r j).seen x := by
  simp [cellStale]

theorem cellStale_iff (st : St) (r : Bool) (j : Nat) :
    cellStale P st r j = true ↔
      ∃ x ∈ cellDeps P r j, (st.srcs x).2 ≠ (st.cells r j).seen x := by
  simp [cellStale]

theorem fresh_seen (st : St) (r : Bool) (j x : Nat) (hx : x ∈ cellDeps P r j) :
    (st.srcs x).2 = (freshCell P st r j).seen x := by
  unfold freshCell
  split
  · rfl
  · rename_i h
    exact (cellStale_false_iff st r j).mp (by simpa using h) x hx

variable (P)

theorem runOf_isSome (s : St) (i : Nat) (e : Entry) (he : P.entries[i]? = some e) :
    ((runOf P s false i).isSome = true ∨ (runOf P s true i).isSome = true) ↔
      stale P s i e = true := by
  unfold runOf
  rw [he]
  by_cases hu : e.kind = .user <;> cases hs : stale P s i e <;> simp [hu, hs]

/-- **After a flush, nothing is dirty** (sec-flush), whatever the state before it. -/
theorem flush_quiet (st : St) : Quiet P (flush P st) := by
  constructor
  · intro r j
    rw [cellStale_false_iff]
    intro x hx
    rw [flush_srcs, (flush_val P st r j).2]
    exact fresh_seen st r j x hx
  · intro i e he
    have hlt : i < P.entries.length := by
      rcases Nat.lt_or_ge i P.entries.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at he; cases he
    obtain ⟨s, h, hs, _, hk⟩ := flush_core P st
    have hl : (flush P st).last i = s.last i := by rw [h]; rfl
    unfold stale
    rw [hl, hk, flush_ver]
    simp only [hlt, true_and, runOf_isSome P _ i e he]
    by_cases hst : stale P (settle P st) i e = true
    · simp [hst]
    · simp only [hst]
      have : stale P (settle P st) i e = false := by simpa using hst
      unfold stale at this
      exact this

/-- **Which entries a flush runs, and with which values.** -/
theorem mem_flushRuns (st : St) (i : Nat) (vs : List Val) :
    Ev.run i vs ∈ flushRuns P st ↔
      ∃ e, P.entries[i]? = some e ∧ stale P (settle P st) i e = true ∧ vs = vals P (settle P st) e := by
  have key : ∀ u, Ev.run i vs ∈ (List.range P.entries.length).filterMap (runOf P (settle P st) u) ↔
      ∃ e, P.entries[i]? = some e ∧ decide (e.kind = .user) = u ∧
        stale P (settle P st) i e = true ∧ vs = vals P (settle P st) e := by
    intro u
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨k, _, hk⟩
      unfold runOf at hk
      cases he : P.entries[k]? with
      | none => rw [he] at hk; cases hk
      | some e =>
        rw [he] at hk
        simp only at hk
        split at hk
        · rename_i h
          simp only [Option.some.injEq, Ev.run.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          exact ⟨e, he, h.1, h.2, rfl⟩
        · cases hk
    · rintro ⟨e, he, h1, h2, rfl⟩
      have hlt : i < P.entries.length := by
        rcases Nat.lt_or_ge i P.entries.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at he; cases he
      exact ⟨i, List.mem_range.mpr hlt, by unfold runOf; rw [he]; simp [h1, h2]⟩
  unfold flushRuns
  rw [List.mem_append, key, key]
  constructor
  · rintro (⟨e, h, _, h'⟩ | ⟨e, h, _, h'⟩) <;> exact ⟨e, h, h'⟩
  · rintro ⟨e, h, h'⟩
    cases hu : decide (e.kind = .user)
    · exact .inl ⟨e, h, hu, h'⟩
    · exact .inr ⟨e, h, hu, h'⟩

/-- The value of a prop does not change when step 5 of CreateLegacyProp is performed. -/
theorem propVal_flush (st : St) (j : Nat) : propVal P (flush P st) j = propVal P (settle P st) j := by
  unfold propVal
  split
  · have hp : passedVal P (settle P st) j = passedVal P st j := rfl
    simp only [getter, Bool.false_eq_true, ite_false, flush_passedVal, hp, propGet_fst]
    by_cases hu : passedVal P st j = .undef
    · simp only [hu, ite_true, flush_cells]; simp only [ne_eq, not_true, and_false, ite_false]; rfl
    · simp [hu]
  · rw [(flush_val P st false j).1]; rfl

theorem vals_flush (st : St) (e : Entry) : vals P (flush P st) e = vals P (settle P st) e := by
  unfold vals
  have h : (settle P st).heap = st.heap := rfl
  have h' : (settle P st).srcs = st.srcs := rfl
  simp only [propVal_flush, flush_heap, flush_srcs, h, h']

/-- Entry `i` runs in the flush of `st`, and logs the values that the flushed state has. -/
def Runs (st : St) (i : Nat) (e : Entry) : Prop :=
  Ev.run i (vals P (flush P st) e) ∈ flushRuns P st

theorem runs_iff_stale (st : St) (i : Nat) (e : Entry) (he : P.entries[i]? = some e) :
    Runs P st i e ↔ stale P (settle P st) i e = true := by
  unfold Runs
  rw [mem_flushRuns, vals_flush]
  constructor
  · rintro ⟨e', he', h, _⟩
    rw [he] at he'; cases he'; exact h
  · intro h; exact ⟨e, he, h, rfl⟩

/-- An entry that does not run logs nothing at all in the flush. -/
theorem not_runs (st : St) (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (h : ¬ Runs P st i e)
    (vs : List Val) : Ev.run i vs ∉ flushRuns P st := by
  rw [runs_iff_stale P st i e he] at h
  rw [mem_flushRuns]
  rintro ⟨e', he', h', _⟩
  rw [he] at he'; cases he'; exact h h'

/-- **An entry runs exactly when a signal that it reads has changed** since the last flush
    (sec-isdirty). -/
theorem runs_iff {st st1 : St} (hq : Quiet P st) (hl : st1.last = st.last) (i : Nat) (e : Entry)
    (he : P.entries[i]? = some e) :
    Runs P st1 i e ↔ ∃ s ∈ sigs P e, ver (settle P st1) s ≠ ver st s := by
  rw [runs_iff_stale P st1 i e he]
  have hst := hq.entries i e he
  unfold stale at hst ⊢
  have hl' : (settle P st1).last i = st.last i := by
    show st1.last i = _; rw [hl]
  rw [hl']
  cases hf : st.last i with
  | none => rw [hf] at hst; cases hst
  | some f =>
    rw [hf] at hst
    simp only [List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not] at hst
    simp only [List.any_eq_true, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨s, hs, h⟩; exact ⟨s, hs, by rw [hst s hs]; exact h⟩
    · rintro ⟨s, hs, h⟩; exact ⟨s, hs, by rw [← hst s hs]; exact h⟩

/-! ## Versions grow -/

/-- `st'` comes after `st`: each signal has the same value and version, or a greater version. -/
structure After (st st' : St) : Prop where
  srcs : ∀ x, st'.srcs x = st.srcs x ∨ (st.srcs x).2 < (st'.srcs x).2
  cells : ∀ r j, (st'.cells r j).val = (st.cells r j).val ∨ (st.cells r j).val.2 < (st'.cells r j).val.2

variable {P}

theorem After.refl (st : St) : After st st := ⟨fun _ => .inl rfl, fun _ _ => .inl rfl⟩

theorem After.trans {a b c : St} (h : After a b) (g : After b c) : After a c := by
  constructor
  · intro x
    rcases h.srcs x with h1 | h1 <;> rcases g.srcs x with g1 | g1
    · exact .inl (g1.trans h1)
    · exact .inr (h1 ▸ g1)
    · exact .inr (g1 ▸ h1)
    · exact .inr (Nat.lt_trans h1 g1)
  · intro r j
    rcases h.cells r j with h1 | h1 <;> rcases g.cells r j with g1 | g1
    · exact .inl (g1.trans h1)
    · exact .inr (h1 ▸ g1)
    · exact .inr (g1 ▸ h1)
    · exact .inr (Nat.lt_trans h1 g1)

theorem After.ver_le {a b : St} (h : After a b) (s : Sig) : ver a s ≤ ver b s := by
  cases s with
  | src x => exact (h.srcs x).elim (fun e => Nat.le_of_eq (by simp [ver, e])) Nat.le_of_lt
  | prop j => exact (h.cells false j).elim (fun e => Nat.le_of_eq (by simp [ver, e])) Nat.le_of_lt
  | raw j => exact (h.cells true j).elim (fun e => Nat.le_of_eq (by simp [ver, e])) Nat.le_of_lt

variable (P)

theorem freshCell_after (st : St) (r : Bool) (j : Nat) :
    (freshCell P st r j).val = (st.cells r j).val ∨
      (st.cells r j).val.2 < (freshCell P st r j).val.2 := by
  unfold freshCell
  split
  · exact jsSet_keeps_or _ _ _
  · exact .inl rfl

theorem settle_after (st : St) : After st (settle P st) :=
  ⟨fun _ => .inl rfl, fun r j => freshCell_after P st r j⟩

theorem refresh_after (st : St) (j : Nat) : After st (refresh P st j) := by
  refine ⟨fun _ => .inl rfl, fun r i => ?_⟩
  simp only [refresh]
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; exact freshCell_after P st false i
  · exact .inl rfl

theorem flush_after (st : St) : After st (flush P st) := by
  refine ⟨fun x => .inl (by rw [flush_srcs]), fun r j => ?_⟩
  rw [(flush_val P st r j).1]; exact freshCell_after P st r j

theorem writeSrc_after (st : St) (x : Nat) (path : List String) (w : Val) :
    After st (writeSrc P st x path w) := by
  cases path with
  | nil =>
    refine ⟨fun y => ?_, fun _ _ => .inl rfl⟩
    simp only [writeSrc]
    split
    · rename_i h; subst h; exact jsSet_keeps_or _ _ _
    · exact .inl rfl
  | cons k ks =>
    simp only [writeSrc]
    split
    · exact After.refl st
    · refine ⟨fun y => ?_, fun _ _ => .inl rfl⟩
      simp only
      split
      · rename_i h; subst h; exact jsSet_keeps_or _ _ _
      · exact .inl rfl

theorem setter_after (st : St) (j : Nat) (w : Val) : After st (setter P st j w) := by
  unfold setter
  split
  · exact writeSrc_after P st _ _ _
  · exact After.refl st

theorem override_after (st : St) (j : Nat) (w : Val) : After st (override P st j w) := by
  refine ⟨fun _ => .inl rfl, fun r i => ?_⟩
  simp only [override]
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; exact jsSet_keeps_or _ _ _
  · exact .inl rfl

theorem heap_after (st : St) (h : Heap) : After st { st with heap := h } :=
  ⟨fun _ => .inl rfl, fun _ _ => .inl rfl⟩

theorem step_after (st : St) (op : Op) : After st (step P st op) := by
  cases op with
  | write x path w => exact writeSrc_after P st x path w
  | assign j w =>
    simp only [step, assignProp]
    split
    · exact setter_after P st j w
    · exact (refresh_after P st j).trans (override_after P _ j w)
  | mutate j path w =>
    simp only [step, mutateProp]
    split
    · exact refresh_after P st j
    · rename_i a k _
      refine (refresh_after P st j).trans
        ((heap_after _ (putProp (refresh P st j).heap a k w)).trans ?_)
      split
      · exact setter_after P _ j _
      · exact override_after P _ j _
  | read j => exact ⟨(refresh_after P st j).srcs, (refresh_after P st j).cells⟩
  | flush => exact flush_after P st

theorem steps_after : ∀ (ops : List Op) (st : St), After st (steps P st ops)
  | [], st => After.refl st
  | op :: ops, st => (step_after P st op).trans (steps_after ops (step P st op))

theorem steps_append (st : St) (a b : List Op) : steps P st (a ++ b) = steps P (steps P st a) b :=
  List.foldl_append

/-! ## Operations between flushes do not run entries -/

theorem writeSrc_last (st : St) (x : Nat) (path : List String) (w : Val) :
    (writeSrc P st x path w).last = st.last ∧ (writeSrc P st x path w).cells = st.cells ∧
      (writeSrc P st x path w).log = st.log := by
  cases path with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks => simp only [writeSrc]; split <;> exact ⟨rfl, rfl, rfl⟩

theorem setter_last (st : St) (j : Nat) (w : Val) :
    (setter P st j w).last = st.last ∧ (setter P st j w).cells = st.cells ∧
      (setter P st j w).log = st.log := by
  unfold setter
  split
  · exact writeSrc_last P st _ _ _
  · exact ⟨rfl, rfl, rfl⟩

theorem assignProp_last (st : St) (j : Nat) (w : Val) :
    (assignProp P st j w).last = st.last ∧ (assignProp P st j w).log = st.log := by
  unfold assignProp
  split
  · exact ⟨(setter_last P st j w).1, (setter_last P st j w).2.2⟩
  · exact ⟨rfl, rfl⟩

theorem mutateProp_last (st : St) (j : Nat) (path : List String) (w : Val) :
    (mutateProp P st j path w).last = st.last ∧ (mutateProp P st j path w).log = st.log := by
  unfold mutateProp
  simp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨(setter_last P _ j _).1, (setter_last P _ j _).2.2⟩
    · exact ⟨rfl, rfl⟩

theorem step_last (st : St) (op : Op) (h : op ≠ .flush) : (step P st op).last = st.last := by
  cases op with
  | write x path w => exact (writeSrc_last P st x path w).1
  | assign j w => exact (assignProp_last P st j w).1
  | mutate j path w => exact (mutateProp_last P st j path w).1
  | read j => rfl
  | flush => exact absurd rfl h

theorem steps_last : ∀ (ops : List Op) (st : St), Op.flush ∉ ops → (steps P st ops).last = st.last
  | [], _, _ => rfl
  | op :: ops, st, h => by
    have h1 : op ≠ .flush := fun e => h (by simp [e])
    have h2 : Op.flush ∉ ops := fun e => h (by simp [e])
    show (steps P (step P st op) ops).last = _
    rw [steps_last ops _ h2, step_last P st op h1]

end

end SvelteLegacy.Pkg91AnnexBLegacy07
