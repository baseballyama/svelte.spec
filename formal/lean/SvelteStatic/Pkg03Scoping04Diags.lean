/-
  Annex D.3 (SvelteStatic), package 03-scoping-04: the errors and the warning of
  ClassifyDollarReferences (sec-classifydollarreferences steps e to h), for the diagnostics of a
  component as a whole (`checkCtx`, of which `check` is an instance) and in both directions.

  * `storeDiags_scoped`, `storeDiags_global`, `storeDiags_conflict`, `storeDiags_module`: what
    `storeDiags` reports for one name;
  * `Views`: the references that `check` judges at a position: those of the component, and the name
    of a class expression, which counts as a reference (scope.dollar.class-expression);
  * `check_scoped_iff` (store.sub.scoped), `check_global_iff` (store.sub.global,
    scope.dollar.global-reference), `check_module_iff` (store.sub.module-script),
    `check_conflict_iff` (store.sub.rune-conflict): the diagnostics of `check` with these codes;
  * `scoped_error`, `global_error`, `module_error`, `conflict_warning`: the statement of each
    requirement, that the diagnostic is reported or the component rejected at an earlier step;
  * `store_reference_accepted`: a store subscription outside the module script whose store name is
    not shadowed has none of the errors (store.sub.declared-store, store.sub.global,
    store.sub.runes-false).
-/
import SvelteStatic.Pkg03Scoping04Clean
import SvelteStatic.Pkg03Scoping04Class

namespace SvelteStatic.Pkg03Scoping04

open SvelteCore SvelteStatic.Pkg03Scoping04.Clean

/-! ## The conditions of the steps -/

/-- `r` is a store subscription of the component (sec-classifydollarreferences steps a and d). -/
def Sub (x : Ctx) (r : RefOcc) : Prop := r ∈ x.refs ∧ r.isStoreSub x.syn x.st x.opts x.c = true

/-- The store name resolves, at the position of the reference, to a binding that is declared neither
    in the module scope nor in the instance scope (sec-classifydollarreferences step e): a binding
    declared inside the JavaScript fragment, or one of another scope of the template. -/
def Scoped (x : Ctx) (r : RefOcc) : Prop :=
  (x.st.site r.ref.span).storeNameLocal = true ∨
    ∃ b, resolve r.occ.env (storeName r.name) = some b ∧ b.scope ≠ .module ∧ b.scope ≠ .instance

/-- The store name of `n` is an *IdentifierName* (sec-classifydollarreferences step f). -/
def Named (x : Ctx) (n : String) : Prop := isIdentifierName x.st (storeName n) = true

/-- The runes option is not `false`, the store name of `n` is not declared at the top level, and it
    starts with an ASCII lowercase letter (sec-classifydollarreferences step g.i). -/
def LowerGlobal (x : Ctx) (n : String) : Prop :=
  ¬RunesOff x.syn x.opts x.c ∧ topDecl x.st x.c n = none ∧
    ∃ ch, (storeName n).toList.head? = some ch ∧ isAsciiLower ch = true

/-- No reference with the name `n` stops ClassifyDollarReferences before step g.ii. -/
def Passes (x : Ctx) (n : String) : Prop :=
  (∀ r, Sub x r → r.name = n → ¬Scoped x r) ∧ Named x n ∧ ¬LowerGlobal x n

/-- `r` is the first reference with the name `n` (the position of an error for a name). -/
def First (x : Ctx) (n : String) (r : RefOcc) : Prop :=
  ((x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter (·.name == n)).head? = some r

theorem First.sub {x : Ctx} {n : String} {r : RefOcc} (h : First x n r) : Sub x r ∧ r.name = n := by
  have hm := List.mem_of_mem_head? (by unfold First at h; rw [h]; rfl)
  rw [List.mem_filter, List.mem_filter] at hm
  exact ⟨hm.1, by simpa using hm.2⟩

theorem first_exists {x : Ctx} {r : RefOcc} (h : Sub x r) : ∃ r', First x r.name r' := by
  have hm : r ∈ (x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter (·.name == r.name) :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr h, by simp⟩
  unfold First
  cases hl : (x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter (·.name == r.name) with
  | nil => rw [hl] at hm; cases hm
  | cons a l => exact ⟨a, rfl⟩

/-! ## The steps for one name -/

section
variable (x : Ctx) (n : String)

/-- The references with the name `n` that are store subscriptions. -/
def named : List RefOcc :=
  (x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter (·.name == n)

/-- The errors of step e. -/
def stepE : List Diagnostic := (named x n).filterMap fun r =>
  if (x.st.site r.ref.span).storeNameLocal then
    some (diag .store_invalid_scoped_subscription r.ref.span) else
  match resolve r.occ.env (dropChars n 1) with
  | some b => if b.scope != .module && b.scope != .instance then
      some (diag .store_invalid_scoped_subscription r.ref.span) else none
  | none => none

/-- The error of step f. -/
def stepF : List Diagnostic := if !isIdentifierName x.st (dropChars n 1) then
  ((named x n).take 1).map (fun r => diag .global_reference_invalid r.ref.span) else []

/-- The error of step g.i. -/
def stepGi : List Diagnostic :=
  if effectiveRunes x.syn x.opts x.c != some false &&
      (resolve (instanceScopeEnv x.st x.c) (dropChars n 1)).isNone &&
      ((dropChars n 1).toList.head?.any isAsciiLower) then
    ((named x n).take 1).map (fun r => diag .global_reference_invalid r.ref.span) else []

/-- The warnings of step g.ii. -/
def stepGii : List Diagnostic :=
  if effectiveRunes x.syn x.opts x.c != some false &&
      (resolve (instanceScopeEnv x.st x.c) (dropChars n 1)).isSome && isBaseRuneName n then
    (named x n).filterMap (fun r => if x.parentIsCall r then
      some (diag .store_rune_conflict r.ref.span) else none)
  else []

/-- The errors of step h. -/
def stepH : List Diagnostic := (named x n).filterMap fun r =>
  if r.occ.place == .moduleScript && !(isBaseRuneName n && x.isCallee r) then
    some (diag .store_invalid_subscription r.ref.span) else none

/-- `storeDiags` is the sequence of the steps: a step that throws ends the algorithm
    (sec-classifydollarreferences). -/
theorem storeDiags_eq : x.storeDiags n =
    if !(stepE x n).isEmpty then stepE x n else if !(stepF x n).isEmpty then stepF x n
    else if !(stepGi x n).isEmpty then stepGi x n else stepGii x n ++ stepH x n := rfl

variable {x n}

theorem mem_named {r : RefOcc} : r ∈ named x n ↔ Sub x r ∧ r.name = n := by
  unfold named Sub
  rw [List.mem_filter, List.mem_filter]; simp

theorem mem_stepE {d : Diagnostic} : d ∈ stepE x n ↔
    ∃ r, Sub x r ∧ r.name = n ∧ Scoped x r ∧ d = diag .store_invalid_scoped_subscription r.ref.span := by
  unfold stepE
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨hs, rfl⟩ := mem_named.mp hr
    split at h
    · rename_i hl; cases h; exact ⟨r, hs, rfl, .inl hl, rfl⟩
    · split at h
      · rename_i b hb
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
          cases h; exact ⟨r, hs, rfl, .inr ⟨b, hb, hc⟩, rfl⟩
        · cases h
      · cases h
  · rintro ⟨r, hs, rfl, hsc, rfl⟩
    refine ⟨r, mem_named.mpr ⟨hs, rfl⟩, ?_⟩
    split
    · rfl
    · rename_i hl
      rcases hsc with h | ⟨b, hb, h1, h2⟩
      · exact absurd h hl
      · unfold storeName at hb
        rw [hb]; simp [h1, h2]

theorem take_head {l : List RefOcc} {d : Diagnostic} {c : Code} :
    d ∈ (l.take 1).map (fun r => diag c r.ref.span) ↔
      ∃ r, l.head? = some r ∧ d = diag c r.ref.span := by
  cases l with
  | nil => simp
  | cons a l => simp

theorem mem_stepF {d : Diagnostic} : d ∈ stepF x n ↔
    ¬Named x n ∧ ∃ r, First x n r ∧ d = diag .global_reference_invalid r.ref.span := by
  unfold stepF Named storeName
  cases h : isIdentifierName x.st (dropChars n 1) with
  | true => simp
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true, true_and]
    exact take_head

theorem runesNotOff : (effectiveRunes x.syn x.opts x.c != some false) = true ↔
    ¬RunesOff x.syn x.opts x.c := by
  unfold RunesOff; simp

theorem mem_stepGi {d : Diagnostic} : d ∈ stepGi x n ↔
    LowerGlobal x n ∧ ∃ r, First x n r ∧ d = diag .global_reference_invalid r.ref.span := by
  have hc : (effectiveRunes x.syn x.opts x.c != some false &&
      (resolve (instanceScopeEnv x.st x.c) (dropChars n 1)).isNone &&
      ((dropChars n 1).toList.head?.any isAsciiLower)) = true ↔ LowerGlobal x n := by
    rw [Bool.and_eq_true, Bool.and_eq_true, runesNotOff, Option.isNone_iff_eq_none]
    unfold LowerGlobal topDecl storeName
    rw [and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    cases (dropChars n 1).toList.head? <;> simp
  unfold stepGi
  split
  · rename_i h; rw [take_head]; simp only [hc.mp h, true_and]; rfl
  · rename_i h
    simp only [List.not_mem_nil, false_iff]
    exact fun h' => h (hc.mpr h'.1)

theorem mem_stepGii {d : Diagnostic} : d ∈ stepGii x n ↔
    ¬RunesOff x.syn x.opts x.c ∧ (∃ b, topDecl x.st x.c n = some b) ∧ isBaseRuneName n = true ∧
      ∃ r, Sub x r ∧ r.name = n ∧ x.parentIsCall r = true ∧
        d = diag .store_rune_conflict r.ref.span := by
  unfold stepGii
  split
  · rename_i h
    rw [Bool.and_eq_true, Bool.and_eq_true, runesNotOff, Option.isSome_iff_exists] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h2' : ∃ b, topDecl x.st x.c n = some b := h2
    simp only [h1, h2', h3, not_false_eq_true, true_and, List.mem_filterMap]
    constructor
    · rintro ⟨r, hr, h⟩
      split at h
      · rename_i hp; cases h
        exact ⟨r, (mem_named.mp hr).1, (mem_named.mp hr).2, hp, rfl⟩
      · cases h
    · rintro ⟨r, h1, h2, hp, rfl⟩
      exact ⟨r, mem_named.mpr ⟨h1, h2⟩, by simp [hp]⟩
  · rename_i h
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨h1, h2, h3, _⟩
    refine h ?_
    rw [Bool.and_eq_true, Bool.and_eq_true, runesNotOff, Option.isSome_iff_exists]
    exact ⟨⟨h1, h2⟩, h3⟩

theorem mem_stepH {d : Diagnostic} : d ∈ stepH x n ↔
    ∃ r, Sub x r ∧ r.name = n ∧ r.occ.place = .moduleScript ∧
      ¬(isBaseRuneName n = true ∧ x.isCallee r = true) ∧
      d = diag .store_invalid_subscription r.ref.span := by
  have hp : ∀ p : Place, (p == .moduleScript) = true ↔ p = .moduleScript := by
    intro p; cases p <;> decide
  unfold stepH
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    split at h
    · rename_i hc
      rw [Bool.and_eq_true, hp, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true] at hc
      cases h
      exact ⟨r, (mem_named.mp hr).1, (mem_named.mp hr).2, hc.1, hc.2, rfl⟩
    · cases h
  · rintro ⟨r, h1, h2, h3, h4, rfl⟩
    refine ⟨r, mem_named.mpr ⟨h1, h2⟩, ?_⟩
    rw [ite_eq_left]
    rw [Bool.and_eq_true, hp, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true]
    exact ⟨h3, h4⟩

theorem isEmpty_false {α : Type} {l : List α} : (!l.isEmpty) = true ↔ ∃ d, d ∈ l := by
  cases l with
  | nil => simp
  | cons a l => simp only [List.isEmpty_cons, Bool.not_false, true_iff]; exact ⟨a, List.mem_cons_self⟩

/-- A name of a store subscription whose steps e, f and g.i report nothing passes them. -/
theorem passes_iff {r : RefOcc} (hr : Sub x r) (hn : r.name = n) :
    Passes x n ↔ (∀ d, d ∉ stepE x n) ∧ (∀ d, d ∉ stepF x n) ∧ ∀ d, d ∉ stepGi x n := by
  obtain ⟨r', hf⟩ := first_exists hr
  rw [hn] at hf
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun d hd => ?_, fun d hd => (mem_stepF.mp hd).1 h2, fun d hd => h3 (mem_stepGi.mp hd).1⟩
    obtain ⟨r, hs, hn, hsc, _⟩ := mem_stepE.mp hd
    exact h1 r hs hn hsc
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun r hs hn hsc => h1 _ (mem_stepE.mpr ⟨r, hs, hn, hsc, rfl⟩),
      Classical.byContradiction fun h => h2 _ (mem_stepF.mpr ⟨h, r', hf, rfl⟩),
      fun h => h3 _ (mem_stepGi.mpr ⟨h, r', hf, rfl⟩)⟩

/-- The four cases of `storeDiags`. -/
theorem mem_storeDiags {d : Diagnostic} : d ∈ x.storeDiags n ↔
    d ∈ stepE x n ∨ ((∀ e, e ∉ stepE x n) ∧ (d ∈ stepF x n ∨ ((∀ e, e ∉ stepF x n) ∧
      (d ∈ stepGi x n ∨ ((∀ e, e ∉ stepGi x n) ∧ (d ∈ stepGii x n ∨ d ∈ stepH x n)))))) := by
  rw [storeDiags_eq]
  have no : ∀ {l : List Diagnostic}, ¬(!l.isEmpty) = true ↔ ∀ e, e ∉ l := by
    intro l; rw [isEmpty_false]; simp
  split
  · rename_i h
    exact ⟨.inl, fun h' => h'.elim id fun h' => absurd h (no.mpr h'.1)⟩
  · rename_i h
    have he := no.mp h
    simp only [he, not_false_eq_true, implies_true, true_and, false_or]
    split
    · rename_i h
      exact ⟨.inl, fun h' => h'.elim id fun h' => absurd h (no.mpr h'.1)⟩
    · rename_i h
      have hf := no.mp h
      simp only [hf, not_false_eq_true, implies_true, true_and, false_or]
      split
      · rename_i h
        exact ⟨.inl, fun h' => h'.elim id fun h' => absurd h (no.mpr h'.1)⟩
      · rename_i h
        have hg := no.mp h
        simp only [hg, not_false_eq_true, implies_true, true_and, false_or, List.mem_append]

/-- Step e for one name (store.sub.scoped): every reference whose store name is shadowed. -/
theorem storeDiags_scoped {s : Span} :
    diag .store_invalid_scoped_subscription s ∈ x.storeDiags n ↔
      ∃ r, Sub x r ∧ r.name = n ∧ Scoped x r ∧ r.ref.span = s := by
  have h1 : diag .store_invalid_scoped_subscription s ∉ stepF x n :=
    fun h => by obtain ⟨_, r, _, h⟩ := mem_stepF.mp h; cases h
  have h2 : diag .store_invalid_scoped_subscription s ∉ stepGi x n :=
    fun h => by obtain ⟨_, r, _, h⟩ := mem_stepGi.mp h; cases h
  have h3 : diag .store_invalid_scoped_subscription s ∉ stepGii x n :=
    fun h => by obtain ⟨_, _, _, r, _, _, _, h⟩ := mem_stepGii.mp h; cases h
  have h4 : diag .store_invalid_scoped_subscription s ∉ stepH x n :=
    fun h => by obtain ⟨r, _, _, _, _, h⟩ := mem_stepH.mp h; cases h
  rw [mem_storeDiags]
  simp only [h1, h2, h3, h4, or_self, and_false, or_false]
  rw [mem_stepE]
  refine exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h]⟩
  cases h; rfl

/-- Steps f and g.i for one name (store.sub.global): one error, at the first reference. -/
theorem storeDiags_global {s : Span} :
    diag .global_reference_invalid s ∈ x.storeDiags n ↔
      (∀ r, Sub x r → r.name = n → ¬Scoped x r) ∧ (¬Named x n ∨ LowerGlobal x n) ∧
        ∃ r, First x n r ∧ r.ref.span = s := by
  have h1 : diag .global_reference_invalid s ∉ stepE x n :=
    fun h => by obtain ⟨r, _, _, _, h⟩ := mem_stepE.mp h; cases h
  have h3 : diag .global_reference_invalid s ∉ stepGii x n :=
    fun h => by obtain ⟨_, _, _, r, _, _, _, h⟩ := mem_stepGii.mp h; cases h
  have h4 : diag .global_reference_invalid s ∉ stepH x n :=
    fun h => by obtain ⟨r, _, _, _, _, h⟩ := mem_stepH.mp h; cases h
  have hE : (∀ e, e ∉ stepE x n) ↔ ∀ r, Sub x r → r.name = n → ¬Scoped x r :=
    ⟨fun h r hs hn hsc => h _ (mem_stepE.mpr ⟨r, hs, hn, hsc, rfl⟩), fun h e he => by
      obtain ⟨r, hs, hn, hsc, _⟩ := mem_stepE.mp he; exact h r hs hn hsc⟩
  have hsp : ∀ r : RefOcc, diag .global_reference_invalid s =
      diag .global_reference_invalid r.ref.span ↔ r.ref.span = s :=
    fun r => ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩
  rw [mem_storeDiags]
  simp only [h1, h3, h4, or_self, and_false, or_false, false_or, hE]
  refine and_congr_right fun _ => ?_
  rw [mem_stepF, mem_stepGi]
  simp only [hsp]
  constructor
  · rintro (⟨h, h'⟩ | ⟨_, h, h'⟩)
    · exact ⟨.inl h, h'⟩
    · exact ⟨.inr h, h'⟩
  · rintro ⟨h, r, hr, hs⟩
    by_cases hN : Named x n
    · refine .inr ⟨fun e he => (mem_stepF.mp he).1 hN, ?_, r, hr, hs⟩
      exact h.resolve_left (fun h => h hN)
    · exact .inl ⟨hN, r, hr, hs⟩

/-- Step g.ii for one name (store.sub.rune-conflict). -/
theorem storeDiags_conflict {s : Span} :
    diag .store_rune_conflict s ∈ x.storeDiags n ↔
      Passes x n ∧ ¬RunesOff x.syn x.opts x.c ∧ (∃ b, topDecl x.st x.c n = some b) ∧
        isBaseRuneName n = true ∧
        ∃ r, Sub x r ∧ r.name = n ∧ x.parentIsCall r = true ∧ r.ref.span = s := by
  have h1 : diag .store_rune_conflict s ∉ stepE x n :=
    fun h => by obtain ⟨r, _, _, _, h⟩ := mem_stepE.mp h; cases h
  have h2 : diag .store_rune_conflict s ∉ stepF x n :=
    fun h => by obtain ⟨_, r, _, h⟩ := mem_stepF.mp h; cases h
  have h3 : diag .store_rune_conflict s ∉ stepGi x n :=
    fun h => by obtain ⟨_, r, _, h⟩ := mem_stepGi.mp h; cases h
  have h4 : diag .store_rune_conflict s ∉ stepH x n :=
    fun h => by obtain ⟨r, _, _, _, _, h⟩ := mem_stepH.mp h; cases h
  rw [mem_storeDiags]
  simp only [h1, h2, h3, h4, or_false, false_or]
  rw [mem_stepGii]
  constructor
  · rintro ⟨e1, e2, e3, h5, h6, h7, r, hs, hn, hp, h⟩
    exact ⟨(passes_iff hs hn).mpr ⟨e1, e2, e3⟩, h5, h6, h7, r, hs, hn, hp, by cases h; rfl⟩
  · rintro ⟨hP, h5, h6, h7, r, hs, hn, hp, rfl⟩
    obtain ⟨e1, e2, e3⟩ := (passes_iff hs hn).mp hP
    exact ⟨e1, e2, e3, h5, h6, h7, r, hs, hn, hp, rfl⟩

/-- Step h for one name (store.sub.module-script). -/
theorem storeDiags_module {s : Span} :
    diag .store_invalid_subscription s ∈ x.storeDiags n ↔
      Passes x n ∧ ∃ r, Sub x r ∧ r.name = n ∧ r.occ.place = .moduleScript ∧
        ¬(isBaseRuneName n = true ∧ x.isCallee r = true) ∧ r.ref.span = s := by
  have h1 : diag .store_invalid_subscription s ∉ stepE x n :=
    fun h => by obtain ⟨r, _, _, _, h⟩ := mem_stepE.mp h; cases h
  have h2 : diag .store_invalid_subscription s ∉ stepF x n :=
    fun h => by obtain ⟨_, r, _, h⟩ := mem_stepF.mp h; cases h
  have h3 : diag .store_invalid_subscription s ∉ stepGi x n :=
    fun h => by obtain ⟨_, r, _, h⟩ := mem_stepGi.mp h; cases h
  have h4 : diag .store_invalid_subscription s ∉ stepGii x n :=
    fun h => by obtain ⟨_, _, _, r, _, _, _, h⟩ := mem_stepGii.mp h; cases h
  rw [mem_storeDiags]
  simp only [h1, h2, h3, h4, false_or]
  rw [mem_stepH]
  constructor
  · rintro ⟨e1, e2, e3, r, hs, hn, hp, hc, h⟩
    exact ⟨(passes_iff hs hn).mpr ⟨e1, e2, e3⟩, r, hs, hn, hp, hc, by cases h; rfl⟩
  · rintro ⟨hP, r, hs, hn, hp, hc, rfl⟩
    obtain ⟨e1, e2, e3⟩ := (passes_iff hs hn).mp hP
    exact ⟨e1, e2, e3, r, hs, hn, hp, hc, rfl⟩

end

/-! ## The diagnostics of `check` -/

/-- Every diagnostic of ClassifyDollarReferences is about a store subscription of its name. -/
theorem storeDiags_named {x : Ctx} {n : String} {d : Diagnostic} (h : d ∈ x.storeDiags n) :
    ∃ r, Sub x r ∧ r.name = n := by
  rw [mem_storeDiags] at h
  rcases h with h | ⟨_, h | ⟨_, h | ⟨_, h | h⟩⟩⟩
  · obtain ⟨r, h1, h2, _⟩ := mem_stepE.mp h; exact ⟨r, h1, h2⟩
  · obtain ⟨_, r, h, _⟩ := mem_stepF.mp h; exact ⟨r, h.sub⟩
  · obtain ⟨_, r, h, _⟩ := mem_stepGi.mp h; exact ⟨r, h.sub⟩
  · obtain ⟨_, _, _, r, h1, h2, _⟩ := mem_stepGii.mp h; exact ⟨r, h1, h2⟩
  · obtain ⟨r, h1, h2, _⟩ := mem_stepH.mp h; exact ⟨r, h1, h2⟩

/-- ClassifyDollarReferences is performed for every name of the dollar references
    (sec-classifydollarreferences step 1). -/
theorem mem_checkStores {x : Ctx} {d : Diagnostic} : d ∈ x.checkStores ↔ ∃ n, d ∈ x.storeDiags n := by
  unfold Ctx.checkStores
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨n, _, h⟩; exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    obtain ⟨r, hs, hn⟩ := storeDiags_named h
    refine ⟨n, ?_, h⟩
    unfold Ctx.storeNames
    rw [List.mem_eraseDups]
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr hs, hn⟩

/-- The references that `check` judges at the position `s`: those of the component, or those of the
    component and the name of a class expression at `s`, which counts as a reference at that position
    (scope.dollar.class-expression). -/
def Views (x y : Ctx) (s : Span) : Prop := y = x ∨ ∃ k ∈ x.classRefs, y = x.withRef k ∧ k.ref.span = s

theorem Views.same {x y : Ctx} {s : Span} (h : Views x y s) :
    y.syn = x.syn ∧ y.st = x.st ∧ y.opts = x.opts ∧ y.c = x.c := by
  rcases h with rfl | ⟨k, _, rfl, _⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The diagnostics for the context `x`: the rules of `check`. `check` is this function for the
    context `mkCtx`, which holds the references of the component in the scopes of `refOccs`. -/
def checkCtx (x : Ctx) : List Diagnostic := (x.base ++ x.checkClassNames).filter (!x.suppressed ·)

theorem check_eq (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    check syn st o c = checkCtx (mkCtx syn st o c) := rfl

theorem mem_checkCtx {x : Ctx} {d : Diagnostic} (h : d ∈ x.base ++ x.checkClassNames)
    (he : d.severity = .error) : d ∈ checkCtx x :=
  List.mem_filter.mpr ⟨h, by simp [suppressed_error _ d he]⟩

section
variable (x : Ctx)

/-- The errors of ClassifyDollarReferences in `check` (sec-diagnostic-codes). -/
theorem mem_check_error {code : Code} (hw : watched code = true) (he : code.severity = .error)
    (s : Span) : diag code s ∈ checkCtx x ↔ ∃ y, Views x y s ∧
      (diag code s ∈ y.checkGlobalRefs ∨ ∃ n, diag code s ∈ y.storeDiags n) := by
  have hb : ∀ y : Ctx, diag code s ∈ y.base ↔
      (diag code s ∈ y.checkGlobalRefs ∨ ∃ n, diag code s ∈ y.storeDiags n) := fun y => by
    rw [mem_base_iff y (d := diag code s) hw, mem_checkStores]
  have hp : code ≠ .dollar_prefix_invalid := by intro h; rw [h] at hw; cases hw
  constructor
  · intro h
    unfold checkCtx at h
    rcases List.mem_append.mp (List.mem_filter.mp h).1 with h | h
    · exact ⟨_, .inl rfl, (hb _).mp h⟩
    · unfold Ctx.checkClassNames at h
      obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
      unfold Ctx.classNameDiags at h
      dsimp only at h
      split at h
      · rw [List.mem_singleton] at h; cases h; exact absurd rfl hp
      · obtain ⟨h, hs⟩ := List.mem_filter.mp h
        rw [Bool.and_eq_true, decide_eq_true_eq] at hs
        exact ⟨_, .inr ⟨k, hk, rfl, hs.2.symm⟩, (hb _).mp h⟩
  · rintro ⟨y, hy, h⟩
    have h := (hb y).mpr h
    rcases hy with rfl | ⟨k, hk, rfl, hs⟩
    · exact mem_checkCtx (List.mem_append_left _ h) he
    · refine mem_checkCtx (List.mem_append_right _ ?_) he
      unfold Ctx.checkClassNames
      refine List.mem_flatMap.mpr ⟨k, hk, ?_⟩
      unfold Ctx.classNameDiags
      have hm : diag code s ∈ (x.withRef k).base.filter
          (fun d => d.severity == .error && decide (d.span = k.ref.span)) := by
        refine List.mem_filter.mpr ⟨h, ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by rw [show (diag code s).severity = .error from he]; decide, hs.symm⟩
      dsimp only
      split
      · rename_i hemp; rw [List.isEmpty_iff] at hemp; rw [hemp] at hm; cases hm
      · exact hm

theorem not_global {x : Ctx} {code : Code} (h : code ≠ .global_reference_invalid) (s : Span) :
    diag code s ∉ x.checkGlobalRefs := by
  intro hd
  rw [checkGlobalRefs_iff] at hd
  obtain ⟨r, _, _, _, he⟩ := hd
  exact h (congrArg Diagnostic.code he)

/-- **store.sub.scoped**, in both directions: `check` reports `store_invalid_scoped_subscription` at
    `s` exactly when a store subscription at `s` has a store name that resolves there to a binding
    declared neither at the top level of the module script nor at that of the instance script. -/
theorem check_scoped_iff (s : Span) :
    diag .store_invalid_scoped_subscription s ∈ checkCtx x ↔
      ∃ y, Views x y s ∧ ∃ r, Sub y r ∧ Scoped y r ∧ r.ref.span = s := by
  rw [mem_check_error x rfl rfl]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  simp only [not_global (x := y) (code := .store_invalid_scoped_subscription) (by decide) s,
    false_or, storeDiags_scoped]
  constructor
  · rintro ⟨n, r, h1, _, h⟩; exact ⟨r, h1, h⟩
  · rintro ⟨r, h1, h⟩; exact ⟨r.name, r, h1, rfl, h⟩

/-- **store.sub.global**, in both directions: `check` reports `global_reference_invalid` at `s`
    exactly for a reference of scope.dollar.global-reference, or when `s` is the position of the first
    reference of a name whose store name is no *IdentifierName* or is an undeclared name that starts
    with an ASCII lowercase letter, the runes option not being `false`, and none of whose references
    is an error of store.sub.scoped. -/
theorem check_global_iff (s : Span) :
    diag .global_reference_invalid s ∈ checkCtx x ↔
      ∃ y, Views x y s ∧
        (diag .global_reference_invalid s ∈ y.checkGlobalRefs ∨
          ∃ n, (∀ r, Sub y r → r.name = n → ¬Scoped y r) ∧ (¬Named y n ∨ LowerGlobal y n) ∧
            ∃ r, First y n r ∧ r.ref.span = s) := by
  rw [mem_check_error x rfl rfl]
  simp only [storeDiags_global]

/-- **store.sub.module-script**, in both directions: `check` reports `store_invalid_subscription` at
    `s` exactly when a store subscription at `s` occurs in the module script, is not a rune name that
    is the callee of a call (step h), and its name has none of the errors of the earlier steps. -/
theorem check_module_iff (s : Span) :
    diag .store_invalid_subscription s ∈ checkCtx x ↔
      ∃ y, Views x y s ∧ ∃ r, Sub y r ∧ Passes y r.name ∧
        r.occ.place = .moduleScript ∧ ¬(isBaseRuneName r.name = true ∧ y.isCallee r = true) ∧
        r.ref.span = s := by
  rw [mem_check_error x rfl rfl]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  simp only [not_global (x := y) (code := .store_invalid_subscription) (by decide) s, false_or,
    storeDiags_module]
  constructor
  · rintro ⟨n, hP, r, h1, rfl, h⟩; exact ⟨r, h1, hP, h⟩
  · rintro ⟨r, h1, hP, h⟩; exact ⟨r.name, hP, r, h1, rfl, h⟩

/-- **store.sub.rune-conflict**, in both directions: `check` reports `store_rune_conflict` at `s`
    exactly when a store subscription at `s` has a rune name, its store name is declared at the top
    level, its parent node is a call expression, the runes option is not `false`, no reference of
    the name is an error of an earlier step, and no `svelte-ignore` comment suppresses the warning. -/
theorem check_conflict_iff (s : Span) :
    diag .store_rune_conflict s ∈ checkCtx x ↔
      (∃ r, Sub x r ∧ isBaseRuneName r.name = true ∧
        (∃ b, topDecl x.st x.c r.name = some b) ∧ x.parentIsCall r = true ∧
        ¬RunesOff x.syn x.opts x.c ∧ Passes x r.name ∧ r.ref.span = s) ∧
      x.suppressed (diag .store_rune_conflict s) = false := by
  have hcls : diag .store_rune_conflict s ∉ x.checkClassNames := by
    intro h
    unfold Ctx.checkClassNames at h
    obtain ⟨k, _, h⟩ := List.mem_flatMap.mp h
    unfold Ctx.classNameDiags at h
    dsimp only at h
    split at h
    · rw [List.mem_singleton] at h; cases h
    · have := (List.mem_filter.mp h).2
      rw [Bool.and_eq_true] at this
      exact absurd this.1 (by
        show ¬((Severity.warning == Severity.error) = true)
        decide)
  unfold checkCtx
  rw [List.mem_filter, List.mem_append, Bool.not_eq_true']
  simp only [hcls, or_false]
  refine and_congr_left fun _ => ?_
  rw [mem_base_iff _ (d := diag .store_rune_conflict s) rfl, mem_checkStores]
  simp only [not_global (x := x) (code := .store_rune_conflict) (by decide) s,
    false_or, storeDiags_conflict]
  constructor
  · rintro ⟨n, hP, ho, hd, hn, r, hs, rfl, hp, hsp⟩
    exact ⟨r, hs, hn, hd, hp, ho, hP, hsp⟩
  · rintro ⟨r, hs, hn, hd, hp, ho, hP, hsp⟩
    exact ⟨r.name, hP, ho, hd, hn, r, hs, rfl, hp, hsp⟩

/-! ## The requirements -/

variable {x : Ctx}

/-- The store name of a rune name is an *IdentifierName* (sec-rune-names), whatever the Unicode
    answers of the oracle are. -/
theorem rune_named {n : String} (h : isBaseRuneName n = true) : Named x n := by
  have hm : n ∈ Rune.baseNames := by simpa [isBaseRuneName] using h
  have key : ∀ n ∈ Rune.baseNames, (∀ ch ∈ (storeName n).toList, ch.toNat < 128) ∧
      isIdentifierName { boundNames := fun _ => [], site := fun _ => ⟨[], .other, false, false⟩ }
        (storeName n) = true := by decide
  unfold Named
  rw [isIdentifierName_ascii _ _ _ (key n hm).1]
  exact (key n hm).2

/-- **store.sub.scoped**: a store subscription whose store name resolves, at its position, to a
    binding declared neither at the top level of the module script nor at that of the instance
    script is rejected with `store_invalid_scoped_subscription` there. -/
theorem scoped_error {r : RefOcc} (hr : r ∈ x.refs)
    (hs : r.isStoreSub x.syn x.st x.opts x.c = true) (h : Scoped x r) :
    diag .store_invalid_scoped_subscription r.ref.span ∈ checkCtx x :=
  (check_scoped_iff x _).mpr ⟨_, .inl rfl, r, ⟨hr, hs⟩, h, rfl⟩

/-- **store.sub.scoped for a name of the template**: the scope chain of a fragment is searched from
    the inside, so the store name of a reference is shadowed when a scope of the template between the
    reference and the scripts declares it: an each item, a snippet parameter, a `{@const}` tag, a
    declaration tag, a `{:then}` value, a snippet block, a `let:` directive. -/
theorem scoped_by_frame {r : RefOcc} {pre post : Env} {fr : Frame} {b : Binding}
    (he : r.occ.env = pre ++ fr :: post) (hp : ∀ f ∈ pre, f.lookup (storeName r.name) = none)
    (hb : fr.lookup (storeName r.name) = some b) (h1 : b.scope ≠ .module)
    (h2 : b.scope ≠ .instance) : Scoped x r :=
  .inr ⟨b, by rw [he, resolve_append_of_none hp]; simp [resolve, hb], h1, h2⟩

/-- **store.sub.global**, the early error: a dollar reference of the component that is not a rune
    name, whose store name is not declared at the top level and starts with an ASCII lowercase
    letter, the runes option not being `false`; or whose store name is not an *IdentifierName*, with
    any runes option. The component is rejected with `global_reference_invalid`, at the first
    reference of the name, unless one of the references of the name is an error of store.sub.scoped,
    with which it is rejected then. -/
theorem global_error {r : RefOcc} (hr : r ∈ x.refs) (hd : r.isDollar = true)
    (h : ¬Named x r.name ∨
      (isBaseRuneName r.name = false ∧ LowerGlobal x r.name)) :
    ((∀ r' ∈ x.refs, r'.name = r.name → ¬Scoped x r') →
      ∃ r' ∈ x.refs, r'.name = r.name ∧
        diag .global_reference_invalid r'.ref.span ∈ checkCtx x) ∧
      ∃ d ∈ checkCtx x, d.severity = .error ∧
        (d.code = .global_reference_invalid ∨ d.code = .store_invalid_scoped_subscription) := by
  have hn : isBaseRuneName r.name = false := by
    rcases h with h | h
    · cases hn : isBaseRuneName r.name with
      | false => rfl
      | true => exact absurd (rune_named hn) h
    · exact h.1
  have hs : Sub x r := ⟨hr, isStoreSub_iff.mpr ⟨hd, .inr (.inl hn)⟩⟩
  obtain ⟨r', hf⟩ := first_exists hs
  have key : (∀ q, Sub x q → q.name = r.name → ¬Scoped x q) →
      diag .global_reference_invalid r'.ref.span ∈ checkCtx x := fun hq =>
    (check_global_iff x _).mpr ⟨_, .inl rfl, .inr ⟨r.name, hq, h.imp id (·.2), r', hf, rfl⟩⟩
  constructor
  · intro hq
    exact ⟨r', hf.sub.1.1, hf.sub.2, key fun q h1 h2 => hq q h1.1 h2⟩
  · by_cases hq : ∀ q, Sub x q → q.name = r.name → ¬Scoped x q
    · exact ⟨_, key hq, rfl, .inl rfl⟩
    · simp only [Classical.not_forall, Classical.not_not] at hq
      obtain ⟨q, h1, _, h3⟩ := hq
      exact ⟨_, scoped_error h1.1 h1.2 h3, rfl, .inr rfl⟩

/-- **store.sub.module-script**: a store subscription in the module script, other than a rune name
    that is the callee of a call (sec-classifydollarreferences step h), is rejected: with
    `store_invalid_subscription` at its position when its name has none of the errors of the earlier
    steps, and otherwise with the code of that step. -/
theorem module_error {r : RefOcc} (hr : r ∈ x.refs)
    (hs : r.isStoreSub x.syn x.st x.opts x.c = true) (hp : r.occ.place = .moduleScript)
    (hc : ¬(isBaseRuneName r.name = true ∧ x.isCallee r = true)) :
    (Passes x r.name →
      diag .store_invalid_subscription r.ref.span ∈ checkCtx x) ∧
      ∃ d ∈ checkCtx x, d.severity = .error ∧ watched d.code = true := by
  have hsub : Sub x r := ⟨hr, hs⟩
  have h1 : Passes x r.name →
      diag .store_invalid_subscription r.ref.span ∈ checkCtx x := fun hP =>
    (check_module_iff x _).mpr ⟨_, .inl rfl, r, hsub, hP, hp, hc, rfl⟩
  refine ⟨h1, ?_⟩
  by_cases hP : Passes x r.name
  · exact ⟨_, h1 hP, rfl, rfl⟩
  · by_cases hq : ∀ q, Sub x q → q.name = r.name → ¬Scoped x q
    · have hg : ¬Named x r.name ∨ LowerGlobal x r.name := by
        by_cases hN : Named x r.name
        · exact .inr (Classical.byContradiction fun h => hP ⟨hq, hN, h⟩)
        · exact .inl hN
      obtain ⟨r', hf⟩ := first_exists hsub
      exact ⟨_, (check_global_iff x _).mpr
        ⟨_, .inl rfl, .inr ⟨r.name, hq, hg, r', hf, rfl⟩⟩, rfl, rfl⟩
    · simp only [Classical.not_forall, Classical.not_not] at hq
      obtain ⟨q, h1, _, h3⟩ := hq
      exact ⟨_, scoped_error h1.1 h1.2 h3, rfl, rfl⟩

/-- **store.sub.rune-conflict**: a store subscription with a rune name whose store name is declared
    at the top level and whose parent node is a call expression, the runes option not being `false`,
    gets the warning `store_rune_conflict`, unless a `svelte-ignore` comment suppresses it or the
    component is rejected with `store_invalid_scoped_subscription` for a reference of the same
    name. -/
theorem conflict_warning {r : RefOcc} (hr : r ∈ x.refs)
    (hs : r.isStoreSub x.syn x.st x.opts x.c = true) (hn : isBaseRuneName r.name = true) {b : Binding}
    (hd : topDecl x.st x.c r.name = some b) (hp : x.parentIsCall r = true)
    (ho : ¬RunesOff x.syn x.opts x.c)
    (hi : x.suppressed (diag .store_rune_conflict r.ref.span) = false) :
    diag .store_rune_conflict r.ref.span ∈ checkCtx x ∨
      ∃ r' ∈ x.refs, r'.name = r.name ∧
        diag .store_invalid_scoped_subscription r'.ref.span ∈ checkCtx x := by
  by_cases hq : ∀ q, Sub x q → q.name = r.name → ¬Scoped x q
  · refine .inl ((check_conflict_iff x _).mpr ⟨⟨r, ⟨hr, hs⟩, hn, ⟨b, hd⟩, hp, ho,
      ⟨hq, rune_named hn, fun h => ?_⟩, rfl⟩, hi⟩)
    have h2 : topDecl x.st x.c r.name = none := h.2.1
    rw [hd] at h2; cases h2
  · simp only [Classical.not_forall, Classical.not_not] at hq
    obtain ⟨q, h1, h2, h3⟩ := hq
    exact .inr ⟨q, h1.1, h2, scoped_error h1.1 h1.2 h3⟩

/-- Two references say the same to ClassifyDollarReferences: they have one name, are in one place, and
    the name and its store name resolve alike there. -/
def SameView (r r' : RefOcc) : Prop :=
  r'.name = r.name ∧ r'.occ.place = r.occ.place ∧ r'.binding = r.binding ∧
    resolve r'.occ.env (storeName r.name) = resolve r.occ.env (storeName r.name)

instance (r r' : RefOcc) : Decidable (SameView r r') := by unfold SameView; infer_instance

/-- At the position of `r` there is no other reference and no name of a class expression
    (sec-annex-d-core: one token at one position). `refsApart` decides it for every reference. -/
def Alone (x : Ctx) (r : RefOcc) : Prop :=
  ∀ r' ∈ x.refs ++ x.classRefs, r'.ref.span = r.ref.span → SameView r r'

/-- `Alone` for every reference of the component; the subcommand `check-stores` evaluates it. -/
def refsApart (x : Ctx) : Bool :=
  let l := x.refs ++ x.classRefs
  l.all fun r => l.all fun r' => !decide (r'.ref.span = r.ref.span) || decide (SameView r r')

theorem refsApart_alone (h : refsApart x = true) {r : RefOcc} (hr : r ∈ x.refs) :
    Alone x r := by
  intro r' hr' hs
  unfold refsApart at h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  exact (h r (List.mem_append_left _ hr) r' hr').resolve_left (fun h => h hs)

/-- **A store subscription is accepted in the instance script and in the template**
    (store.sub.declared-store, store.sub.global, store.sub.runes-false): when its store name is an
    *IdentifierName* that nothing shadows at its position, and is declared at the top level, or does
    not start with an ASCII lowercase letter, or the runes option is `false`, `check` reports none
    of the errors of sec-classifydollarreferences at the reference. -/
theorem store_reference_accepted {r : RefOcc} (hr : r.isStoreSub x.syn x.st x.opts x.c = true)
    (ha : Alone x r) (hp : r.occ.place ≠ .moduleScript)
    (hsc : ¬Scoped x r) (hN : Named x r.name)
    (hg : ¬LowerGlobal x r.name) :
    diag .store_invalid_scoped_subscription r.ref.span ∉ checkCtx x ∧
      diag .global_reference_invalid r.ref.span ∉ checkCtx x ∧
      diag .store_invalid_subscription r.ref.span ∉ checkCtx x := by
  have hall : ∀ y, Views x y r.ref.span → ∀ r' ∈ y.refs,
      r'.ref.span = r.ref.span → SameView r r' := by
    rintro y (rfl | ⟨k, hk, rfl, hks⟩) r' hr' hs
    · exact ha r' (List.mem_append_left _ hr') hs
    · rcases List.mem_append.mp hr' with h | h
      · exact ha r' (List.mem_append_left _ h) hs
      · rw [List.mem_singleton] at h; subst h
        exact ha r' (List.mem_append_right _ hk) hs
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, r', h1, h2, h3⟩ := (check_scoped_iff x _).mp h
    obtain ⟨e1, _, _, e4⟩ := hall y hy r' h1.1 h3
    refine hsc (h2.imp (fun h => ?_) fun ⟨b, hb, hb'⟩ => ⟨b, ?_, hb'⟩)
    · rw [h3, hy.same.2.1] at h; exact h
    · rw [e1, e4] at hb; exact hb
  · obtain ⟨y, hy, h | ⟨n, _, h, r', hf, h3⟩⟩ := (check_global_iff x _).mp h
    · rw [checkGlobalRefs_iff] at h
      obtain ⟨r', h1, _, h3, h2⟩ := h
      have hs : r'.ref.span = r.ref.span := (congrArg Diagnostic.span h2).symm
      obtain ⟨e1, _⟩ := hall y hy r' h1 hs
      have hd := (isStoreSub_iff.mp hr).1
      unfold RefOcc.isDollar at hd
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hd
      rcases h3 with h | ⟨h, _⟩
      · exact hd.1.1.2 (e1 ▸ h)
      · have h' : r.name.startsWith "$$" = true := e1 ▸ h
        rw [hd.1.2] at h'; cases h'
    · have hn : n = r.name := by rw [← hf.sub.2]; exact (hall y hy r' hf.sub.1.1 h3).1
      subst hn
      obtain ⟨e1, e2, e3, e4⟩ := hy.same
      unfold Named LowerGlobal at h
      rw [e1, e2, e3, e4] at h
      exact h.elim (fun h => h hN) hg
  · obtain ⟨y, hy, r', h1, _, h2, _, h3⟩ := (check_module_iff x _).mp h
    exact hp ((hall y hy r' h1.1 h3).2.1 ▸ h2)

/-- **store.sub.declared-store**: a dollar reference in the instance script or in the template whose
    store name `check` finds declared at the top level (`d`), and that is not a rune reference,
    denotes the subscription to `d` and has none of the errors of a dollar reference, unless another
    declaration shadows the store name at its position (store.sub.scoped). -/
theorem declared_store_accepted {r : RefOcc} {d : Binding} (hd : r.isDollar = true)
    (hb : topDecl x.st x.c r.name = some d) (hn : r.isRune x.syn x.st x.opts x.c = false)
    (ha : Alone x r) (hp : r.occ.place ≠ .moduleScript)
    (hsc : ¬Scoped x r) (hN : Named x r.name) :
    meaning x.syn x.st x.opts x.c r = .store (storeName r.name) (some d) ∧
      diag .store_invalid_scoped_subscription r.ref.span ∉ checkCtx x ∧
      diag .global_reference_invalid r.ref.span ∉ checkCtx x ∧
      diag .store_invalid_subscription r.ref.span ∉ checkCtx x := by
  obtain ⟨h1, h2⟩ := declared_store hd hb hn (notCallee_place hp)
  exact ⟨h2, store_reference_accepted h1 ha hp hsc hN fun h => by
    have h' : topDecl x.st x.c r.name = none := h.2.1
    rw [hb] at h'; cases h'⟩

/-- **store.sub.global and store.sub.runes-false**, for an undeclared store name: a dollar reference
    in the instance script or in the template, that is not a rune reference and whose store name is
    an *IdentifierName*, denotes the subscription to the global reference of the store name and has
    none of the errors, when the store name does not start with an ASCII lowercase letter or the
    runes option is `false`. -/
theorem global_store_accepted {V : Type} (top : Binding → V) (global : String → V) {r : RefOcc}
    (hd : r.isDollar = true) (hb : topDecl x.st x.c r.name = none) (hn : r.isRune x.syn x.st x.opts x.c = false)
    (ha : Alone x r) (hp : r.occ.place ≠ .moduleScript)
    (hsc : ¬Scoped x r) (hN : Named x r.name)
    (hl : RunesOff x.syn x.opts x.c ∨ ∀ ch, (storeName r.name).toList.head? = some ch →
      isAsciiLower ch = false) :
    storeOf top global (meaning x.syn x.st x.opts x.c r) = some (global (storeName r.name)) ∧
      diag .store_invalid_scoped_subscription r.ref.span ∉ checkCtx x ∧
      diag .global_reference_invalid r.ref.span ∉ checkCtx x ∧
      diag .store_invalid_subscription r.ref.span ∉ checkCtx x := by
  obtain ⟨h1, h2⟩ := global_store top global hd hb hn (notCallee_place hp)
  refine ⟨h2, store_reference_accepted h1 ha hp hsc hN fun h => ?_⟩
  obtain ⟨h3, _, ch, h4, h5⟩ := h
  rcases hl with hl | hl
  · exact h3 hl
  · rw [hl ch h4] at h5; cases h5

end

end SvelteStatic.Pkg03Scoping04
