/-
  Annex D.1, reactivity values: a model of one derived over sources with what the machine of
  `Theorems.lean` leaves out of deriveds: reads inside `untrack` (derived.deps.untrack),
  exceptions as values (derived.error, reactivity.derived.error-value), overrides of writable
  deriveds (sec-derived-override, sec-assignderived), equality that relates distinct values
  (signed zero, reactivity.equality.signed-zero-derived), and deriveds on the server
  (sec-derived-runtime-server: derived.server, derived.server.memo, derived.server.error,
  derived.server.override, derived.server.outside-render).

  The derived reads sources only (no other derived) and has no owner, no reactions and no
  connection; what this file proves about it is what a read of the derived returns, which
  evaluations it performs, and which writes make it change ([[Version]]).
-/
import SvelteReactivity.ValuesDomain

namespace SvelteReactivity.Values

set_option linter.unusedSectionVars false

/-- The function of a derived (sec-derived): `read i k` is Get of source `i` (tracked),
  `readU i k` a Get inside `untrack` (sec-untrack: Untracking true, no dependency is recorded),
  `ret v` returns `v`, `throw x` throws `x`. -/
inductive DFn (V X : Type) where
  | ret (v : V)
  | read (i : Nat) (k : V → DFn V X)
  | readU (i : Nat) (k : V → DFn V X)
  | throw (x : X)

namespace DFn
variable {V X : Type}

/-- The completion of the function when the sources have the values `σ`: a value or an
  exception (ECMA-262 completion records) (sec-executederived). -/
def run (σ : Nat → V) : DFn V X → Except X V
  | ret v => .ok v
  | read i k => run σ (k (σ i))
  | readU i k => run σ (k (σ i))
  | throw x => .error x

/-- The tracked reads of an evaluation (AddDependency, sec-adddependency): the sources read
  outside `untrack`, in order. -/
def deps (σ : Nat → V) : DFn V X → List Nat
  | ret _ => []
  | read i k => i :: deps σ (k (σ i))
  | readU i k => deps σ (k (σ i))
  | throw _ => []

/-- All reads of an evaluation, tracked or not (sec-untrack). -/
def allReads (σ : Nat → V) : DFn V X → List Nat
  | ret _ => []
  | read i k => i :: allReads σ (k (σ i))
  | readU i k => i :: allReads σ (k (σ i))
  | throw _ => []

/-- A function without reads inside `untrack` (sec-untrack). -/
def Tracked : DFn V X → Prop
  | ret _ => True
  | read _ k => ∀ v, Tracked (k v)
  | readU _ _ => False
  | throw _ => True

/-- The completion depends only on the values of the sources that the evaluation reads. -/
theorem run_congr (σ τ : Nat → V) : ∀ (f : DFn V X), (∀ i ∈ allReads σ f, σ i = τ i) →
    run σ f = run τ f ∧ allReads σ f = allReads τ f
  | ret _, _ => ⟨rfl, rfl⟩
  | throw _, _ => ⟨rfl, rfl⟩
  | read i k, h => by
    have hi : σ i = τ i := h i (by simp [allReads])
    have := run_congr σ τ (k (σ i)) (fun j hj => h j (by simp [allReads, hj]))
    simp only [run, allReads, ← hi]; exact ⟨this.1, by rw [this.2]⟩
  | readU i k, h => by
    have hi : σ i = τ i := h i (by simp [allReads])
    have := run_congr σ τ (k (σ i)) (fun j hj => h j (by simp [allReads, hj]))
    simp only [run, allReads, ← hi]; exact ⟨this.1, by rw [this.2]⟩

theorem deps_sub_allReads (σ : Nat → V) : ∀ (f : DFn V X), ∀ i ∈ deps σ f, i ∈ allReads σ f
  | ret _, _, h => by simp [deps] at h
  | throw _, _, h => by simp [deps] at h
  | read j k, i, h => by
    simp only [deps, List.mem_cons] at h; simp only [allReads, List.mem_cons]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (deps_sub_allReads σ _ i h)
  | readU j k, i, h => by
    simp only [deps] at h; simp only [allReads, List.mem_cons]
    exact Or.inr (deps_sub_allReads σ _ i h)

/-- For a function without reads inside `untrack`, the tracked reads are all the reads. -/
theorem deps_eq_allReads (σ : Nat → V) : ∀ (f : DFn V X), f.Tracked → deps σ f = allReads σ f
  | ret _, _ => rfl
  | throw _, _ => rfl
  | read i k, h => by simp only [deps, allReads, deps_eq_allReads σ _ (h (σ i))]
  | readU _ _, h => absurd h id

end DFn

/-- The state of the sources and of one derived (sec-reactivity-sources,
  sec-reactivity-derived-records): the values and versions of the sources, WriteVersion, and the
  derived's [[Value]] (`none`: uninitialized; an exception is kept as the value,
  reactivity.derived.error-value), [[Version]], [[Deps]] (source and version), whether its value
  is an override (instrumentation), and how many times its function ran (instrumentation). -/
structure DSys (V X : Type) where
  val : Nat → V
  ver : Nat → Nat
  wv : Nat
  dval : Option (Except X V)
  dver : Nat
  deps : List (Nat × Nat)
  over : Bool
  runs : Nat

variable {V X : Type} [DecidableEq V] [DecidableEq X]

namespace DSys

/-- Whether the derived must be evaluated before it is read (IsDirty of a derived,
  sec-isdirty): it never ran, or a dependency has another version. -/
def dirty (s : DSys V X) : Bool := s.dval.isNone || s.deps.any (fun d => s.ver d.1 != d.2)

/-- Set(source, v) (sec-internalset) with the equality `eq` of the sources: a value equal to the
  current one is not a change. -/
def setSrc (eq : V → V → Bool) (s : DSys V X) (i : Nat) (v : V) : DSys V X :=
  if eq v (s.val i) then s else
  { s with val := fset s.val i v, ver := fset s.ver i (s.wv + 1), wv := s.wv + 1 }

/-- Whether two completions are equal for SetDerivedValue (step 2 of sec-setderivedvalue):
  values by the derived's [[Equals]] `deq`; an exception is never equal to a previous value. -/
def same (deq : V → V → Bool) : Option (Except X V) → Except X V → Bool
  | some (.ok old), .ok v => deq v old
  | _, _ => false

/-- UpdateDerived for a dirty derived (sec-updatederived, sec-executederived,
  sec-setderivedvalue): the function runs on the current values; the tracked reads become
  [[Deps]] with their versions; the result (a value or an exception) is kept as the value unless
  [[Equals]] finds it equal to the previous value, in which case the derived keeps its value and
  its version; otherwise it gets a new version. An override is discarded. -/
def update (deq : V → V → Bool) (f : DFn V X) (s : DSys V X) : DSys V X :=
  let r := f.run s.val
  let deps := (f.deps s.val).map (fun i => (i, s.ver i))
  if same deq s.dval r then { s with deps := deps, over := false, runs := s.runs + 1 }
  else { s with dval := some r, dver := s.wv + 1, wv := s.wv + 1, deps := deps, over := false,
                runs := s.runs + 1 }

/-- Get(d) (sec-get): brings the derived up to date if it is dirty, and returns its value or
  throws its exception (derived.error). -/
def get (deq : V → V → Bool) (f : DFn V X) (s : DSys V X) : Except X V × DSys V X :=
  let s := if s.dirty then update deq f s else s
  ((s.dval.getD (f.run s.val)), s)

/-- AssignDerived(d, value) (sec-assignderived): step 2 evaluates a derived that needs it, step 3
  compares the assigned value with the up-to-date value by IsStrictlyEqual (`seq`), step 4 sets
  the value and marks the derived changed (a new version). -/
def assign (deq seq : V → V → Bool) (f : DFn V X) (s : DSys V X) (w : V) : DSys V X :=
  let s := if s.dirty then update deq f s else s
  match s.dval with
  | some (.ok cur) => if seq w cur then s else { s with dval := some (.ok w), dver := s.wv + 1, wv := s.wv + 1, over := true }
  | _ => { s with dval := some (.ok w), dver := s.wv + 1, wv := s.wv + 1, over := true }

/-- AssignDerived as the reference implementation (svelte 5.59.2) performs it: step 3 before
  step 2, comparing with the value the derived had before its dependencies changed
  (sec-derived-override, NOTE). Only for the counterexample of `ValuesExamples.lean`. -/
def assignRef (deq seq : V → V → Bool) (f : DFn V X) (s : DSys V X) (w : V) : DSys V X :=
  match s.dval with
  | some (.ok cur) => if seq w cur then s else
      let s := if s.dirty then update deq f s else s
      { s with dval := some (.ok w), dver := s.wv + 1, wv := s.wv + 1, over := true }
  | _ =>
    let s := if s.dirty then update deq f s else s
    { s with dval := some (.ok w), dver := s.wv + 1, wv := s.wv + 1, over := true }

/-- The initial state: the sources have the given values and version 0, the derived never ran (sec-createderived). -/
def init (vals : Nat → V) : DSys V X := ⟨vals, fun _ => 0, 0, none, 0, [], false, 0⟩

end DSys

/-- The states reachable by Sets of sources, reads of the derived and assignments (sec-set, sec-get, sec-assignderived). -/
inductive DReach (eq deq seq : V → V → Bool) (f : DFn V X) : DSys V X → Prop
  | init (vals : Nat → V) : DReach eq deq seq f (DSys.init vals)
  | set {s} (i : Nat) (v : V) : DReach eq deq seq f s → DReach eq deq seq f (s.setSrc eq i v)
  | get {s} : DReach eq deq seq f s → DReach eq deq seq f (s.get deq f).2
  | assign {s} (w : V) : DReach eq deq seq f s → DReach eq deq seq f (s.assign deq seq f w)

namespace DSys

theorem update_runs (deq : V → V → Bool) (f : DFn V X) (s : DSys V X) :
    (update deq f s).runs = s.runs + 1 ∧ (update deq f s).val = s.val ∧ (update deq f s).ver = s.ver ∧
    (update deq f s).deps = (f.deps s.val).map (fun i => (i, s.ver i)) ∧
    (update deq f s).over = false ∧ (update deq f s).dval.isSome := by
  unfold update
  dsimp only
  split
  · rename_i h
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only
    cases hd : s.dval with
    | none => simp [same, hd] at h
    | some _ => rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem update_clean (deq : V → V → Bool) (f : DFn V X) (s : DSys V X) :
    (update deq f s).dirty = false := by
  obtain ⟨_, _, hver, hdeps, _, hsome⟩ := update_runs deq f s
  simp only [dirty, hver, hdeps, Bool.or_eq_false_iff]
  refine ⟨by simpa using hsome, by simp⟩

/-- **Memoization** (derived.memo): a read of a derived that is not dirty returns its value and
  changes nothing; in particular its function does not run. -/
theorem get_clean (deq : V → V → Bool) (f : DFn V X) (s : DSys V X) (h : s.dirty = false) :
    s.get deq f = (s.dval.getD (f.run s.val), s) := by
  simp [get, h]

/-- **A read evaluates at most once** (derived.memo): after a read, the derived is not dirty, so
  a second read with no write in between changes nothing and runs nothing. -/
theorem get_get (deq : V → V → Bool) (f : DFn V X) (s : DSys V X) :
    ((s.get deq f).2.get deq f) = ((s.get deq f).1, (s.get deq f).2) ∧
    (s.get deq f).2.runs ≤ s.runs + 1 := by
  by_cases h : s.dirty = true
  · have hc := update_clean deq f s
    have hr := (update_runs deq f s).1
    simp only [get, h, hc, ite_true, Bool.false_eq_true, ite_false]
    simp [hr]
  · simp only [Bool.not_eq_true] at h
    rw [get_clean deq f _ h]
    simp [get_clean deq f _ h]

/-- **A write to a source that is not a dependency changes nothing** (sec-isdirty): when the
  derived is clean and no entry of its [[Deps]] is source `i`, writing `i` leaves it clean, and the
  next read returns the kept value without running the function, although the function would now
  give another result. `untrack_read_not_dep` derives the hypothesis on [[Deps]] for a source read
  inside `untrack` (derived.deps.untrack, sec-untrack). -/
theorem untrack_not_dep (eq deq : V → V → Bool) (f : DFn V X) (s : DSys V X) (i : Nat) (v : V)
    (hc : s.dirty = false) (hi : ∀ d ∈ s.deps, d.1 ≠ i) :
    (s.setSrc eq i v).dirty = false ∧ (s.setSrc eq i v).get deq f = (s.dval.getD (f.run (s.setSrc eq i v).val), s.setSrc eq i v) ∧
    (s.setSrc eq i v).dval = s.dval := by
  have hd : (s.setSrc eq i v).dirty = false := by
    unfold setSrc
    split
    · exact hc
    · simp only [dirty] at hc ⊢
      simp only [Bool.or_eq_false_iff, List.any_eq_false] at hc ⊢
      refine ⟨hc.1, fun d hd => ?_⟩
      have := hc.2 d hd
      rw [fset_ne _ _ (hi d hd)]; exact this
  refine ⟨hd, ?_, ?_⟩
  · rw [get_clean deq f _ hd]
    unfold setSrc; split <;> rfl
  · unfold setSrc; split <;> rfl

/-- **A source read only inside `untrack` is not a dependency** (derived.deps.untrack,
  sec-untrack). Let the derived be `untrack(() => s_i)` followed by a function `k` of the value
  read, whose own evaluation does not read `s_i` outside `untrack`. After an evaluation
  (UpdateDerived), [[Deps]] do not contain `i`: a write to `s_i` leaves the derived clean, and the
  next read returns the kept result without running the function again, although `k` of the new
  value may give another result. -/
theorem untrack_read_not_dep (eq deq : V → V → Bool) (i : Nat) (k : V → DFn V X) (s : DSys V X)
    (v : V) (hk : i ∉ (k (s.val i)).deps s.val) :
    let t := update deq (.readU i k) s
    (t.setSrc eq i v).dirty = false ∧ ((t.setSrc eq i v).get deq (.readU i k)).1 = (t.get deq (.readU i k)).1 ∧
      ((t.setSrc eq i v).get deq (.readU i k)).2.runs = t.runs := by
  intro t
  have hc : t.dirty = false := update_clean deq _ s
  have hi : ∀ d ∈ t.deps, d.1 ≠ i := by
    intro d hd
    rw [(update_runs deq (.readU i k) s).2.2.2.1] at hd
    simp only [DFn.deps, List.mem_map] at hd
    obtain ⟨j, hj, rfl⟩ := hd
    exact fun h => hk (h ▸ hj)
  obtain ⟨hd, hg, hv⟩ := untrack_not_dep eq deq (.readU i k) t i v hc hi
  refine ⟨hd, ?_, ?_⟩
  · rw [hg, get_clean deq _ _ hc]
    have hs : (t.dval).isSome = true := (update_runs deq (.readU i k) s).2.2.2.2.2
    cases h : t.dval with
    | none => rw [h] at hs; cases hs
    | some r => rfl
  · rw [hg]; unfold setSrc; split <;> rfl

/-- The invariant of the reachable states: versions are at most WriteVersion, and a value that is
  not an override is the result of the function for some values `τ` of the sources (those of its
  evaluation), every source that this evaluation read is a recorded dependency, and every recorded
  dependency that still has its version still has its value in `τ` (sec-isdirty, sec-executederived). -/
def Inv (f : DFn V X) (s : DSys V X) : Prop :=
  (∀ i, s.ver i ≤ s.wv) ∧ (∀ d ∈ s.deps, d.2 ≤ s.wv) ∧
  (s.dval.isSome = true → s.over = false → ∃ τ : Nat → V, s.dval = some (f.run τ) ∧
    (∀ i ∈ f.allReads τ, ∃ d ∈ s.deps, d.1 = i) ∧ ∀ d ∈ s.deps, s.ver d.1 = d.2 → s.val d.1 = τ d.1)

theorem update_inv (deq : V → V → Bool) (f : DFn V X) (hf : f.Tracked)
    (hdeq : ∀ v w, deq v w = true → v = w) (s : DSys V X) (h : Inv f s) :
    Inv f (update deq f s) := by
  obtain ⟨h1, h2, _⟩ := h
  have key : ∀ (dv : Option (Except X V)) (dver' wv' : Nat), s.wv ≤ wv' → dv = some (f.run s.val) →
      Inv f ⟨s.val, s.ver, wv', dv, dver', (f.deps s.val).map (fun i => (i, s.ver i)), false, s.runs + 1⟩ := by
    intro dv dver' wv' hw hdv
    refine ⟨fun i => Nat.le_trans (h1 i) hw, ?_, ?_⟩
    · intro d hd; simp at hd; obtain ⟨i, _, rfl⟩ := hd; exact Nat.le_trans (h1 i) hw
    · intro _ _
      refine ⟨s.val, hdv, ?_, ?_⟩
      · intro i hi
        rw [← DFn.deps_eq_allReads s.val f hf] at hi
        exact ⟨(i, s.ver i), by simp; exact ⟨i, hi, rfl, rfl⟩, rfl⟩
      · intro d _ _; rfl
  unfold update
  dsimp only
  split
  · rename_i hs
    apply key _ _ _ (Nat.le_refl _)
    cases hd : s.dval with
    | none => simp [same, hd] at hs
    | some old =>
      rw [hd] at hs
      cases old with
      | error _ => simp [same] at hs
      | ok o =>
        cases hr : f.run s.val with
        | error _ => rw [hr] at hs; simp [same] at hs
        | ok v => rw [hr] at hs; simp [same] at hs; rw [hdeq v o hs]
  · exact key _ _ _ (Nat.le_succ _) rfl

theorem reach_inv (eq deq seq : V → V → Bool) (f : DFn V X) (hf : f.Tracked)
    (hdeq : ∀ v w, deq v w = true → v = w) {s : DSys V X} (hr : DReach eq deq seq f s) : Inv f s := by
  induction hr with
  | init vals => exact ⟨fun _ => Nat.le_refl _, by simp [init], by simp [init]⟩
  | @set s i v _ ih =>
    unfold setSrc
    split
    · exact ih
    · obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨fun j => ?_, fun d hd => Nat.le_succ_of_le (h2 d hd), fun hs ho => ?_⟩
      · by_cases hj : j = i
        · subst hj; simp [fset]
        · simp only [fset_ne _ _ hj]; exact Nat.le_succ_of_le (h1 j)
      · obtain ⟨τ, e1, e2, e3⟩ := h3 hs ho
        refine ⟨τ, e1, e2, fun d hd hv => ?_⟩
        by_cases hj : d.1 = i
        · exfalso
          simp only [hj, fset_same] at hv
          have := h2 d hd; omega
        · simp only [fset_ne _ _ hj] at hv ⊢; exact e3 d hd hv
  | @get s _ ih =>
    simp only [get]
    split
    · exact update_inv deq f hf hdeq s ih
    · exact ih
  | @assign s w _ ih =>
    have hs : Inv f (if s.dirty then update deq f s else s) := by
      split
      · exact update_inv deq f hf hdeq s ih
      · exact ih
    unfold assign
    dsimp only
    generalize (if s.dirty then update deq f s else s) = t at hs ⊢
    obtain ⟨h1, h2, h3⟩ := hs
    have hov : Inv f { t with dval := some (.ok w), dver := t.wv + 1, wv := t.wv + 1, over := true } :=
      ⟨fun i => Nat.le_succ_of_le (h1 i), fun d hd => Nat.le_succ_of_le (h2 d hd), by simp⟩
    split
    · split
      · exact ⟨h1, h2, h3⟩
      · exact hov
    · exact hov

/-- **Consistency of a derived without untracked reads** (reactivity.inv.derived-value,
  derived.read.current, derived.error): if the derived's [[Equals]] relates only identical values
  (it is not StrictEquals on a function that can return both `+0` and `-0`, see Theorem Z), and
  the derived holds no override after the read, a read returns, in every reachable state, the
  completion of its function on the current values of the sources: its value, or the exception
  it throws. -/
theorem get_consistent (eq deq seq : V → V → Bool) (f : DFn V X) (hf : f.Tracked)
    (hdeq : ∀ v w, deq v w = true → v = w) {s : DSys V X} (hr : DReach eq deq seq f s)
    (hov : (s.get deq f).2.over = false) :
    (s.get deq f).1 = f.run s.val := by
  have hinv := reach_inv eq deq seq f hf hdeq (DReach.get hr)
  have hclean : (s.get deq f).2.dirty = false := by
    simp only [get]; split
    · exact update_clean deq f s
    · rename_i h; simpa using h
  have hval : (s.get deq f).2.val = s.val := by
    simp only [get]; split
    · exact (update_runs deq f s).2.1
    · rfl
  obtain ⟨_, _, h3⟩ := hinv
  have hsome : (s.get deq f).2.dval.isSome = true := by
    simp only [dirty, Bool.or_eq_false_iff] at hclean
    simpa using hclean.1
  obtain ⟨τ, e1, e2, e3⟩ := h3 hsome hov
  have hcur : ∀ d ∈ (s.get deq f).2.deps, (s.get deq f).2.ver d.1 = d.2 := by
    simp only [dirty, Bool.or_eq_false_iff, List.any_eq_false] at hclean
    intro d hd; have := hclean.2 d hd; simpa using this
  have hagree : ∀ i ∈ f.allReads τ, τ i = s.val i := by
    intro i hi
    obtain ⟨d, hd, rfl⟩ := e2 i hi
    rw [← hval]; exact (e3 d hd (hcur d hd)).symm
  have hrun := (DFn.run_congr τ s.val f hagree).1
  show ((s.get deq f).2.dval.getD _) = _
  rw [e1, hrun]
  rfl

/-- After an assignment, the derived is not dirty: the assignment evaluated it if needed, and
  keeps its dependencies (derived.override). -/
theorem assign_clean (deq seq : V → V → Bool) (f : DFn V X) (s : DSys V X) (w : V) :
    (s.assign deq seq f w).dirty = false := by
  have ht : (if s.dirty then update deq f s else s).dirty = false := by
    split
    · exact update_clean deq f s
    · rename_i h; simpa using h
  unfold assign
  generalize (if s.dirty then update deq f s else s) = t at ht ⊢
  simp only [dirty, Bool.or_eq_false_iff, List.any_eq_false] at ht ⊢
  split
  · split
    · exact ht
    · exact ⟨by simp, ht.2⟩
  · exact ⟨by simp, ht.2⟩

/-- **An assignment overrides** (derived.override, derived.override.stale): after
  AssignDerived(d, w), a read returns `w`, unless `w` is strictly equal to the up-to-date value of
  the derived `t` (then the read returns that value, and nothing changed). The up-to-date value is
  computed before the comparison (step 2 of sec-assignderived), so the assigned value holds even
  if it equals the value the derived had before its dependencies changed. -/
theorem assign_get (deq seq : V → V → Bool) (f : DFn V X) (s t : DSys V X) (w : V)
    (ht : (if s.dirty then update deq f s else s) = t) :
    ((s.assign deq seq f w).get deq f).1 =
      (match t.dval with
       | some (.ok cur) => if seq w cur then .ok cur else .ok w
       | _ => .ok w) := by
  rw [get_clean deq f _ (assign_clean deq seq f s w)]
  unfold assign
  dsimp only
  rw [ht]
  cases h : t.dval with
  | none => simp
  | some r =>
    cases r with
    | error _ => simp
    | ok cur => by_cases hs : seq w cur = true <;> simp [hs, h]

/-- **An override holds until a dependency changes, then the derived is evaluated again**
  (derived.override.reset): after an assignment, a Set that changes a source the derived depends
  on makes it dirty, and the next read runs the function on the current values and discards the
  override. -/
theorem override_reset (eq deq seq : V → V → Bool) (f : DFn V X) (s : DSys V X) (w : V) (i : Nat)
    (v : V) (hdep : ∃ d ∈ (s.assign deq seq f w).deps, d.1 = i ∧ d.2 ≤ (s.assign deq seq f w).wv)
    (hch : eq v ((s.assign deq seq f w).val i) = false) :
    let t := (s.assign deq seq f w).setSrc eq i v
    t.dirty = true ∧ (t.get deq f).2.over = false ∧ (t.get deq f).2.runs = t.runs + 1 := by
  intro t
  have hd : t.dirty = true := by
    obtain ⟨d, hd, hi, hle⟩ := hdep
    simp only [t, setSrc, hch, Bool.false_eq_true, ↓reduceIte, dirty, Bool.or_eq_true, List.any_eq_true]
    refine Or.inr ⟨d, hd, ?_⟩
    simp [hi]; omega
  refine ⟨hd, ?_, ?_⟩
  · simp only [get, hd, ite_true]; exact (update_runs deq f t).2.2.2.2.1
  · simp only [get, hd, ite_true]; exact (update_runs deq f t).1

/-- **Signed zero in a derived** (reactivity.equality.signed-zero-derived, step 2 of
  sec-setderivedvalue): when the evaluation of a dirty derived gives a result that its [[Equals]]
  finds equal to its value (for StrictEquals, `-0` for a value `+0`), the derived keeps its value
  and its version. -/
theorem update_keeps_equal (deq : V → V → Bool) (f : DFn V X) (s : DSys V X) (old v : V)
    (hold : s.dval = some (.ok old)) (hv : f.run s.val = .ok v) (he : deq v old = true) :
    (update deq f s).dval = some (.ok old) ∧ (update deq f s).dver = s.dver := by
  unfold update
  simp [same, hold, hv, he]

/-- **An exception is kept as the value** (derived.error, reactivity.derived.error-value): a
  read of a dirty derived whose function throws returns the exception, and the derived is not
  dirty afterwards; every later read with no write in between, and every read after writes to
  sources that are not dependencies, rethrows the same exception without running the function
  again (the writes are `ws`; a write to a dependency makes the derived dirty, and the function
  runs again, `override_reset` for the analogous case of an override). -/
theorem get_error (eq deq : V → V → Bool) (f : DFn V X) (s : DSys V X) (x : X)
    (hd : s.dirty = true) (hx : f.run s.val = .error x) (ws : List (Nat × V))
    (hws : ∀ w ∈ ws, ∀ d ∈ (s.get deq f).2.deps, d.1 ≠ w.1) :
    let t := ws.foldl (fun t w => t.setSrc eq w.1 w.2) (s.get deq f).2
    (s.get deq f).1 = .error x ∧ (s.get deq f).2.dirty = false ∧
      t.get deq f = (.error x, t) ∧ t.runs = s.runs + 1 := by
  have h1 : (s.get deq f).1 = .error x := by
    simp only [get, hd, ite_true]
    unfold update
    simp [same, hx]
  have hdv : (s.get deq f).2.dval = some (.error x) := by
    simp only [get, hd, ite_true]
    unfold update
    simp [same, hx]
  have h2 : (s.get deq f).2.dirty = false := by
    simp only [get, hd, ite_true]; exact update_clean deq f s
  have hr : (s.get deq f).2.runs = s.runs + 1 := by
    simp only [get, hd, ite_true]; exact (update_runs deq f s).1
  -- the writes keep the derived clean, its value, its dependencies and its runs
  have key : ∀ (ws : List (Nat × V)) (t : DSys V X), t.dirty = false → t.dval = some (.error x) →
      (∀ w ∈ ws, ∀ d ∈ t.deps, d.1 ≠ w.1) →
      let t' := ws.foldl (fun t w => t.setSrc eq w.1 w.2) t
      t'.dirty = false ∧ t'.dval = some (.error x) ∧ t'.runs = t.runs := by
    intro ws
    induction ws with
    | nil => intro t hc hv _; exact ⟨hc, hv, rfl⟩
    | cons w ws ih =>
      intro t hc hv hw
      obtain ⟨hc', _, hv'⟩ := untrack_not_dep eq deq f t w.1 w.2 hc (fun d hd => hw w (by simp) d hd)
      have hdeps : (t.setSrc eq w.1 w.2).deps = t.deps := by unfold setSrc; split <;> rfl
      have hruns : (t.setSrc eq w.1 w.2).runs = t.runs := by unfold setSrc; split <;> rfl
      have := ih (t.setSrc eq w.1 w.2) hc' (hv'.trans hv)
        (fun w' hw' d hd => hw w' (by simp [hw']) d (hdeps ▸ hd))
      exact ⟨this.1, this.2.1, this.2.2.trans hruns⟩
  obtain ⟨hc3, hv3, hr3⟩ := key ws _ h2 hdv hws
  refine ⟨h1, h2, ?_, hr3.trans hr⟩
  rw [get_clean deq f _ hc3, hv3]
  rfl

end DSys

/-! ### Deriveds on the server (sec-derived-runtime-server) -/

/-- A derived on the server (sec-derived-runtime-server): whether it was created during the
  rendering of a component (`inRender`) or outside it (at the top level of a Svelte module), its
  value once evaluated (`none`: not evaluated, or its last evaluation threw), the value assigned
  to it, if any, and how many times its function ran (instrumentation). The sources are plain
  values: nothing is scheduled on the server (sec-reactivity-server). -/
structure SDer (V : Type) where
  inRender : Bool
  memo : Option V
  assigned : Option V
  runs : Nat

namespace SDer

/-- A read (derived.server, derived.server.memo, derived.server.error, derived.server.override,
  derived.server.outside-render): the assigned value if any; otherwise, for a derived created
  outside a render, the function evaluated on the current values of the sources; otherwise the
  memoized value; otherwise the function is evaluated on the current values of the sources, and
  its value is memoized (an exception is thrown and not memoized: whether a later read calls the
  function again is implementation-defined, and the model calls it again). -/
def get (f : DFn V X) (σ : Nat → V) (d : SDer V) : Except X V × SDer V :=
  match d.assigned with
  | some w => (.ok w, d)
  | none =>
    if d.inRender then
      match d.memo with
      | some v => (.ok v, d)
      | none =>
        match f.run σ with
        | .ok v => (.ok v, { d with memo := some v, runs := d.runs + 1 })
        | .error x => (.error x, { d with runs := d.runs + 1 })
    else (f.run σ, { d with runs := d.runs + 1 })

/-- An assignment sets the value of later reads (derived.server.override). -/
def assign (d : SDer V) (w : V) : SDer V := { d with assigned := some w }

/-- **Server memoization** (derived.server, derived.server.memo): for a derived created during a
  render, the first read evaluates the function with the current values; after an evaluation
  that completes normally, every later read returns the same value, whatever the sources hold
  then, and the function does not run again. -/
theorem get_memo (f : DFn V X) (σ τ : Nat → V) (v : V) (hv : f.run σ = .ok v) :
    let d1 := (get f σ ⟨true, none, none, 0⟩).2
    (get f σ ⟨true, none, none, 0⟩).1 = .ok v ∧ get f τ d1 = (.ok v, d1) ∧ d1.runs = 1 := by
  simp [get, hv]

/-- **Server override** (derived.server.override): after an assignment, every read returns the
  assigned value, whatever the sources hold, until the next assignment. -/
theorem get_assigned (f : DFn V X) (σ : Nat → V) (d : SDer V) (w : V) :
    get f σ (d.assign w) = (.ok w, d.assign w) := by
  simp [get, assign]

/-- **Server exceptions** (derived.server.error): if the function throws with the current values
  of the sources, the read throws the same value, and so does every later read that no
  assignment precedes while the values are unchanged. -/
theorem get_error (f : DFn V X) (σ : Nat → V) (x : X) (hx : f.run σ = .error x) (b : Bool) (n : Nat) :
    (get f σ ⟨b, none, none, n⟩).1 = .error x ∧ (get f σ (get f σ ⟨b, none, none, n⟩).2).1 = .error x := by
  cases b <;> simp [get, hx]

/-- **Deriveds created outside a render** (derived.server.outside-render): every read that no
  assignment precedes returns the function of the current values of the sources, so a read after
  the sources changed sees the new values. -/
theorem get_outside (f : DFn V X) (d : SDer V) (hr : d.inRender = false) (ha : d.assigned = none)
    (σ τ : Nat → V) :
    (get f σ d).1 = f.run σ ∧ (get f τ (get f σ d).2).1 = f.run τ := by
  simp [get, hr, ha]

end SDer

end SvelteReactivity.Values
