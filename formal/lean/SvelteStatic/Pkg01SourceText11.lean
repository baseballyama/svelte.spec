/-
  Annex D.5 (SvelteStatic), work package 01-source-text-11, part 1: ValidateCompileOptions
  (sec-validatecompileoptions) for a component and for a Svelte module.

  `Acceptable` is the column "Accepted values" of the table of sec-compile-options-list, and `Fault` lists
  the reasons for which sec-compile-options-errors rejects an options object. When an object has more than
  one, which error is thrown is implementation-defined, so the theorems are about the set of faults:

  * `accepts_iff`: the function that the validation runs accepts exactly the values of `Acceptable`
    (options.compile.invalid-value, options.compile.custom-renderer-value);
  * `validate_error`, `validate_ok_iff`: the validation of a component compilation fails exactly when the
    object has a fault, and its error is the code of a fault; `validateModule_error`,
    `validateModule_ok_iff`: the same for a module compilation;
  * `validate_ok`: the warnings of an object without a fault (options.compile.removed-warning,
    options.compile.deprecated-warning).
-/
import SvelteStatic.UnifiedFull
import SvelteStatic.CodesTheorems

namespace SvelteStatic.Pkg01SourceText11

open SvelteCore SvelteStatic SvelteStatic.Options SvelteStatic.Unified

/-! ## The accepted values -/

/-- A String that is a relative path (options.compile.custom-renderer-value): it begins with `./`, `../`,
    `.\` or `..\`, or it is `.` or `..`. -/
def Relative (s : String) : Prop :=
  (∃ t, s = "./" ++ t) ∨ (∃ t, s = "../" ++ t) ∨ (∃ t, s = ".\\" ++ t) ∨ (∃ t, s = "..\\" ++ t) ∨
    s = "." ∨ s = ".."

/-- The accepted values of an option without nested options (sec-compile-options-list,
    options.compile.invalid-value, options.compile.custom-renderer-value). A function option accepts every
    function. Every value of `css` passes the validation (step 3.g of sec-validatecompileoptions), and
    `runes` and `sourcemap` are not validated. -/
inductive Acceptable : Accept → OptValue → Prop
  | bool (b : Bool) : Acceptable .bool (.bool b)
  | string (s : String) : Acceptable .string (.string s)
  | oneOf {l : List String} {s : String} (h : s ∈ l) : Acceptable (.strings l) (.string s)
  | function (r : OptValue) : Acceptable .function (.function r)
  | customElement (b : Bool) : Acceptable .boolOrFunction (.bool b)
  | customElementFunction (r : OptValue) : Acceptable .boolOrFunction (.function r)
  | any (v : OptValue) : Acceptable .any v
  | css (v : OptValue) : Acceptable .css v
  | target {s : String} (h : s ∈ ["client", "server", "dom", "ssr"]) : Acceptable .generate (.string s)
  | noCode : Acceptable .generate (.bool false)
  | rendererTrue : Acceptable .customRenderer (.bool true)
  | rendererModule {s : String} (h : ¬Relative s) : Acceptable .customRenderer (.string s)
  | rendererFunction (r : OptValue) : Acceptable .customRenderer (.function r)
  | componentApi4 : Acceptable .componentApi (.number "4")
  | componentApi5 : Acceptable .componentApi (.number "5")

theorem startsWith_iff (s p : String) : s.startsWith p = true ↔ ∃ t, s = p ++ t := by
  rw [String.startsWith_string_iff]
  constructor
  · rintro ⟨t, h⟩
    exact ⟨String.ofList t, String.ext (by simpa using h.symm)⟩
  · rintro ⟨t, rfl⟩; exact ⟨t.toList, by simp⟩

theorem relative_iff (s : String) : isRelativePath s = true ↔ Relative s := by
  unfold isRelativePath Relative
  simp only [Bool.or_eq_true, startsWith_iff, beq_iff_eq, or_assoc]

/-- **The accepted values** (options.compile.invalid-value, options.compile.custom-renderer-value): the
    check of the validation accepts exactly the values of the table. -/
theorem accepts_iff (a : Accept) (v : OptValue) : accepts a v = true ↔ Acceptable a v := by
  constructor
  · intro h
    unfold accepts at h
    split at h
    all_goals first
      | (cases h; done)
      | exact .bool _
      | exact .string _
      | exact .oneOf (by simpa using h)
      | exact .function _
      | exact .customElement _
      | exact .customElementFunction _
      | exact .any _
      | exact .css _
      | exact .target (List.contains_iff_mem.mp h)
      | exact .noCode
      | exact .rendererTrue
      | exact .rendererFunction _
      | skip
    · refine .rendererModule fun hr => ?_
      rw [(relative_iff _).mpr hr] at h; cases h
    · simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | rfl
      · exact .componentApi4
      · exact .componentApi5
  · intro h
    cases h with
    | oneOf h => simpa [accepts] using h
    | target h => exact List.contains_iff_mem.mpr h
    | rendererModule h =>
      show (!isRelativePath _) = true
      cases hr : isRelativePath _ with
      | false => rfl
      | true => exact absurd ((relative_iff _).mp hr) h
    | _ => rfl

theorem isDefined_iff (v : OptValue) : v.isDefined = true ↔ v ≠ .undefined := by
  cases v <;> simp [OptValue.isDefined]

/-! ## The faults of an options object -/

/-- The options that are nested in an option (sec-compile-options-list). -/
def nestedRows : Accept → Option (List (String × Accept))
  | .experimental => some experimentalRows
  | .compatibility => some compatibilityRows
  | _ => none

/-- The faults of the value of `experimental` or `compatibility`, with the code for which it is rejected
    (sec-validatecompileoptions for the nested rows). -/
inductive NestedFault (rows : List (String × Accept)) (v : OptValue) : XCode → Prop
  | notObject (h : ∀ ps, v ≠ .object ps) : NestedFault rows v .options_invalid_value
  | unrecognised {ps : List OptProp} {p : OptProp} (h : v = .object ps) (hp : p ∈ ps)
      (hn : p.key ∉ rows.map (·.1)) (ho : p.key ∉ prototypeNames) :
      NestedFault rows v .options_unrecognised
  | value {k : String} {a : Accept} (hr : (k, a) ∈ rows) (hd : v.get k ≠ .undefined)
      (hb : ¬Acceptable a (v.get k)) : NestedFault rows v .options_invalid_value

/-- The schema of ValidateCompileOptions (sec-validatecompileoptions): the known names, the validated rows and
    the removed names that are errors. -/
structure Schema where
  names : List String
  rows : List (String × Accept)
  removed : List String

/-- The names of the table and the removed names (sec-compile-options-list). -/
def allNames : List String := topRows.map (·.1) ++ removedErrors ++ removedWarnings.map (·.1)

/-- The schema of a component compilation. -/
def component : Schema := ⟨allNames, topRows, removedErrors⟩

/-- The schema of a module compilation: the same names, but only the rows marked "Module" are
    validated, and a removed name is no error. -/
def module : Schema := ⟨allNames, moduleRows, []⟩

/-- The faults of an options object, with the code for which it is rejected (sec-compile-options-errors): it is not
    an object (or an array), it has an unknown name (options.compile.unrecognised), the value of an option is not
    accepted (options.compile.invalid-value, options.compile.custom-renderer-value), a nested object has a
    fault, or it has a removed option (options.compile.removed). -/
inductive Fault (sch : Schema) (o : OptValue) : XCode → Prop
  | notObject (h : ∀ ps, o ≠ .object ps) : Fault sch o .options_invalid_value
  | unrecognised {ps : List OptProp} {p : OptProp} (h : o = .object ps) (hp : p ∈ ps)
      (hn : p.key ∉ sch.names) (ho : p.key ∉ prototypeNames) : Fault sch o .options_unrecognised
  | value {k : String} {a : Accept} (hr : (k, a) ∈ sch.rows) (hn : nestedRows a = none)
      (hd : o.get k ≠ .undefined) (hb : ¬Acceptable a (o.get k)) : Fault sch o .options_invalid_value
  | nested {k : String} {a : Accept} {rows : List (String × Accept)} {e : XCode} (hr : (k, a) ∈ sch.rows)
      (hn : nestedRows a = some rows) (hd : o.get k ≠ .undefined) (hf : NestedFault rows (o.get k) e) :
      Fault sch o e
  | removed {k : String} (hk : k ∈ sch.removed) (hd : o.get k ≠ .undefined) : Fault sch o .options_removed

/-! ## The validation finds exactly the faults -/

theorem validateFlat_spec (rows : List (String × Accept)) (v : OptValue) :
    match validateFlat rows v with
    | .error e => NestedFault rows v e
    | .ok ws => ws = [] ∧ ∀ e, ¬NestedFault rows v e := by
  by_cases ho : ∃ ps, v = .object ps
  · obtain ⟨ps, rfl⟩ := ho
    unfold validateFlat
    dsimp only
    by_cases h1 : (ps.any fun p => !(rows.any (·.1 == p.key)) && !prototypeNames.contains p.key) = true
    · rw [ite_eq_left h1]
      obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h1
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
      refine .unrecognised rfl hp ?_ (by simpa using h.2)
      intro hm
      obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
      exact h.1 r hr he
    · rw [ite_eq_right h1]
      by_cases h2 : (rows.any fun (k, a) => ((OptValue.object ps).get k).isDefined &&
          !accepts a ((OptValue.object ps).get k)) = true
      · rw [ite_eq_left h2]
        obtain ⟨⟨k, a⟩, hr, h⟩ := List.any_eq_true.mp h2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        refine .value hr ((isDefined_iff _).mp h.1) fun hb => ?_
        rw [(accepts_iff _ _).mpr hb] at h; cases h.2
      · rw [ite_eq_right h2]
        refine ⟨rfl, fun e hf => ?_⟩
        cases hf with
        | notObject h => exact h _ rfl
        | @unrecognised ps' p h hp hn ho =>
          cases h
          refine h1 (List.any_eq_true.mpr ⟨p, hp, ?_⟩)
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
          exact ⟨fun r hr he => hn (List.mem_map.mpr ⟨r, hr, he⟩), by simpa using ho⟩
        | @value k a hr hd hb =>
          refine h2 (List.any_eq_true.mpr ⟨(k, a), hr, ?_⟩)
          simp only [Bool.and_eq_true, Bool.not_eq_true']
          refine ⟨(isDefined_iff _).mpr hd, ?_⟩
          cases ha : accepts a (OptValue.get (.object ps) k) with
          | false => rfl
          | true => exact absurd ((accepts_iff _ _).mp ha) hb
  · have h : ∀ ps, v ≠ .object ps := fun ps h => ho ⟨ps, h⟩
    have hv : validateFlat rows v = .error .options_invalid_value := by
      cases v <;> first | rfl | exact absurd rfl (h _)
    rw [hv]
    exact .notObject h

/-- The faults of one row (steps 3.e to 3.h of sec-validatecompileoptions). -/
def RowFault (o : OptValue) (r : String × Accept) (e : XCode) : Prop :=
  o.get r.1 ≠ .undefined ∧
    ((nestedRows r.2 = none ∧ ¬Acceptable r.2 (o.get r.1) ∧ e = .options_invalid_value) ∨
      ∃ rows, nestedRows r.2 = some rows ∧ NestedFault rows (o.get r.1) e)

theorem checkValue_spec (o : OptValue) (r : String × Accept) :
    match checkValue r.2 (o.get r.1) with
    | .error e => RowFault o r e
    | .ok ws => ws = [] ∧ ∀ e, ¬RowFault o r e := by
  obtain ⟨k, a⟩ := r
  unfold checkValue RowFault
  dsimp only
  by_cases hd : (o.get k).isDefined = true
  · have hd' := (isDefined_iff _).mp hd
    simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have key : nestedRows a = none →
        match (if accepts a (o.get k) then .ok [] else .error .options_invalid_value :
          Except XCode (List AnyCode)) with
        | .error e => o.get k ≠ .undefined ∧ ((nestedRows a = none ∧ ¬Acceptable a (o.get k) ∧
            e = .options_invalid_value) ∨ ∃ rows, nestedRows a = some rows ∧ NestedFault rows (o.get k) e)
        | .ok ws => ws = [] ∧ ∀ e, ¬(o.get k ≠ .undefined ∧ ((nestedRows a = none ∧
            ¬Acceptable a (o.get k) ∧ e = .options_invalid_value) ∨
              ∃ rows, nestedRows a = some rows ∧ NestedFault rows (o.get k) e)) := by
      intro hn
      by_cases ha : accepts a (o.get k) = true
      · rw [ha]
        refine ⟨rfl, ?_⟩
        rintro e ⟨_, ⟨_, h, _⟩ | ⟨rows, h, _⟩⟩
        · exact h ((accepts_iff _ _).mp ha)
        · rw [hn] at h; cases h
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hd', .inl ⟨hn, fun h => ha ((accepts_iff _ _).mpr h), trivial⟩⟩
    have nest : ∀ rows, nestedRows a = some rows →
        match validateFlat rows (o.get k) with
        | .error e => o.get k ≠ .undefined ∧ ((nestedRows a = none ∧ ¬Acceptable a (o.get k) ∧
            e = .options_invalid_value) ∨ ∃ rows, nestedRows a = some rows ∧ NestedFault rows (o.get k) e)
        | .ok ws => ws = [] ∧ ∀ e, ¬(o.get k ≠ .undefined ∧ ((nestedRows a = none ∧
            ¬Acceptable a (o.get k) ∧ e = .options_invalid_value) ∨
              ∃ rows, nestedRows a = some rows ∧ NestedFault rows (o.get k) e)) := by
      intro rows hn
      have h := validateFlat_spec rows (o.get k)
      cases hv : validateFlat rows (o.get k) with
      | error e => rw [hv] at h; exact ⟨hd', .inr ⟨rows, hn, h⟩⟩
      | ok ws =>
        rw [hv] at h
        refine ⟨h.1, ?_⟩
        rintro e ⟨_, ⟨h', _⟩ | ⟨rows', h', hf⟩⟩
        · rw [hn] at h'; cases h'
        · rw [hn] at h'; cases h'; exact h.2 e hf
    cases a
    all_goals first
      | exact nest _ rfl
      | exact key rfl
  · have hu : o.get k = .undefined := by
      cases h : o.get k <;> rw [h] at hd <;> simp_all [OptValue.isDefined]
    simp [hu, OptValue.isDefined]

theorem foldlM_spec {β : Type} (f : β → Except XCode (List AnyCode)) (hf : ∀ r w, f r = .ok w → w = []) :
    ∀ (l : List β) (acc : List AnyCode),
      match l.foldlM (fun acc r => do let w ← f r; pure (acc ++ w)) acc with
      | .error e => ∃ r ∈ l, f r = .error e
      | .ok ws => ws = acc ∧ ∀ r ∈ l, f r = .ok []
  | [], acc => ⟨rfl, fun _ h => by cases h⟩
  | r :: l, acc => by
    simp only [List.foldlM_cons]
    cases hr : f r with
    | error e => exact ⟨r, by simp, hr⟩
    | ok w =>
      cases hf r w hr
      have ih := foldlM_spec f hf l (acc ++ [])
      simp only [List.append_nil] at ih
      show match l.foldlM (fun acc r => do let w ← f r; pure (acc ++ w)) (acc ++ []) with
        | .error e => ∃ r' ∈ r :: l, f r' = .error e
        | .ok ws => ws = acc ∧ ∀ r' ∈ r :: l, f r' = .ok []
      rw [List.append_nil]
      split <;> rename_i heq <;> rw [heq] at ih
      · obtain ⟨r', h', he⟩ := ih; exact ⟨r', by simp [h'], he⟩
      · refine ⟨ih.1, fun r' h' => ?_⟩
        rcases List.mem_cons.mp h' with rfl | h'
        · exact hr
        · exact ih.2 r' h'

/-- The rows of a schema, checked in order. -/
theorem rows_spec (rows : List (String × Accept)) (o : OptValue) :
    match rows.foldlM (m := Except XCode) (fun acc r => do
        let w ← checkValue r.2 (o.get r.1); pure (acc ++ w)) [] with
    | .error e => ∃ r ∈ rows, RowFault o r e
    | .ok ws => ws = [] ∧ ∀ r ∈ rows, ∀ e, ¬RowFault o r e := by
  have hc := checkValue_spec o
  have h := foldlM_spec (fun r : String × Accept => checkValue r.2 (o.get r.1))
    (fun r w hr => by have := hc r; rw [show checkValue r.2 (o.get r.1) = .ok w from hr] at this; exact this.1)
    rows []
  split <;> rename_i heq <;> rw [heq] at h
  · obtain ⟨r, hr, he⟩ := h
    have := hc r
    rw [show checkValue r.2 (o.get r.1) = _ from he] at this
    exact ⟨r, hr, this⟩
  · refine ⟨h.1, fun r hr => ?_⟩
    have := hc r
    rw [show checkValue r.2 (o.get r.1) = _ from h.2 r hr] at this
    exact this.2

/-- The warnings about removed options (options.compile.removed-warning). -/
def removedWs (o : OptValue) : List AnyCode :=
  removedWarnings.filterMap fun r => if (o.get r.1).isDefined then some (AnyCode.ext r.2) else none

theorem unknown_iff (p : OptProp) :
    (!(topRows.any (·.1 == p.key)) && !removedErrors.contains p.key &&
        !(removedWarnings.any (·.1 == p.key)) && !prototypeNames.contains p.key) = true ↔
      p.key ∉ allNames ∧ p.key ∉ prototypeNames := by
  unfold allNames
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq, List.mem_append,
    List.mem_map, not_or, not_exists, not_and, List.contains_eq_mem, decide_eq_false_iff_not]

theorem fault_of_row {sch : Schema} {o : OptValue} {r : String × Accept} {e : XCode}
    (hr : r ∈ sch.rows) (h : RowFault o r e) : Fault sch o e := by
  obtain ⟨hd, ⟨hn, hb, rfl⟩ | ⟨rows, hn, hf⟩⟩ := h
  · exact .value hr hn hd hb
  · exact .nested hr hn hd hf

/-- A fault of an ordinary object is an unknown name, a fault of a row, or a removed option. -/
theorem fault_cases {sch : Schema} {ps : List OptProp} {e : XCode} (h : Fault sch (.object ps) e) :
    (∃ p ∈ ps, p.key ∉ sch.names ∧ p.key ∉ prototypeNames) ∨
      (∃ r ∈ sch.rows, RowFault (.object ps) r e) ∨
      ∃ k ∈ sch.removed, (OptValue.object ps).get k ≠ .undefined := by
  cases h with
  | notObject h => exact absurd rfl (h ps)
  | unrecognised h hp hn ho => cases h; exact .inl ⟨_, hp, hn, ho⟩
  | value hr hn hd hb => exact .inr (.inl ⟨_, hr, hd, .inl ⟨hn, hb, rfl⟩⟩)
  | nested hr hn hd hf => exact .inr (.inl ⟨_, hr, hd, .inr ⟨_, hn, hf⟩⟩)
  | removed hk hd => exact .inr (.inr ⟨_, hk, hd⟩)

theorem validate_spec (o : OptValue) :
    match validate o with
    | .error e => Fault component o e
    | .ok ws => (∀ e, ¬Fault component o e) ∧ ws = removedWs o ++ otherWarnings o := by
  by_cases ho : ∃ ps, o = .object ps
  · obtain ⟨ps, rfl⟩ := ho
    have hrows := rows_spec topRows (.object ps)
    have hval : validate (.object ps) =
        if ps.any (fun p => !(topRows.any (·.1 == p.key)) && !removedErrors.contains p.key &&
            !(removedWarnings.any (·.1 == p.key)) && !prototypeNames.contains p.key) then
          .error .options_unrecognised
        else (do
          let ws ← topRows.foldlM (m := Except XCode) (fun acc r => (do
              let w ← checkValue r.2 ((OptValue.object ps).get r.1)
              pure (acc ++ w))) []
          if removedErrors.any (fun k => ((OptValue.object ps).get k).isDefined) then
            Except.error XCode.options_removed
          pure (ws ++ removedWs (.object ps) ++ otherWarnings (.object ps))) := rfl
    rw [hval]
    split at hrows
    · rename_i e heq
      by_cases hu : ps.any (fun p => !(topRows.any (·.1 == p.key)) && !removedErrors.contains p.key &&
          !(removedWarnings.any (·.1 == p.key)) && !prototypeNames.contains p.key) = true
      · rw [ite_eq_left hu]
        obtain ⟨p, hp, h⟩ := List.any_eq_true.mp hu
        obtain ⟨h1, h2⟩ := (unknown_iff p).mp h
        exact .unrecognised rfl hp h1 h2
      · rw [ite_eq_right hu, heq]
        obtain ⟨r, hr, h⟩ := hrows
        exact fault_of_row (sch := component) hr h
    · rename_i ws heq
      by_cases hu : ps.any (fun p => !(topRows.any (·.1 == p.key)) && !removedErrors.contains p.key &&
          !(removedWarnings.any (·.1 == p.key)) && !prototypeNames.contains p.key) = true
      · rw [ite_eq_left hu]
        obtain ⟨p, hp, h⟩ := List.any_eq_true.mp hu
        obtain ⟨h1, h2⟩ := (unknown_iff p).mp h
        exact .unrecognised rfl hp h1 h2
      · rw [ite_eq_right hu, heq]
        obtain ⟨rfl, hrows⟩ := hrows
        by_cases hr : removedErrors.any (fun k => ((OptValue.object ps).get k).isDefined) = true
        · simp only [hr, ↓reduceIte]
          obtain ⟨k, hk, h⟩ := List.any_eq_true.mp hr
          exact Fault.removed (sch := component) hk ((isDefined_iff _).mp h)
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun e hf => ?_, rfl⟩
          rcases fault_cases hf with ⟨p, hp, h1, h2⟩ | ⟨r, hm, h⟩ | ⟨k, hk, h⟩
          · exact hu (List.any_eq_true.mpr ⟨p, hp, (unknown_iff p).mpr ⟨h1, h2⟩⟩)
          · exact hrows r hm e h
          · exact hr (List.any_eq_true.mpr ⟨k, hk, (isDefined_iff _).mpr h⟩)
  · have h : ∀ ps, o ≠ .object ps := fun ps h => ho ⟨ps, h⟩
    rw [validate_not_object o h]
    exact .notObject h

/-- An error of the validation is the code of a fault of the object (sec-compile-options-errors). -/
theorem validate_error {o : OptValue} {e : XCode} (h : validate o = .error e) : Fault component o e := by
  have := validate_spec o; rw [h] at this; exact this

/-- The validation of an object without a fault succeeds, with the warnings of the options
    (sec-compile-options-warnings). -/
theorem validate_ok {o : OptValue} (h : ∀ e, ¬Fault component o e) :
    validate o = .ok (removedWs o ++ otherWarnings o) := by
  have := validate_spec o
  split at this
  · exact absurd this (h _)
  · rename_i heq; rw [heq, this.2]

/-- An object is accepted exactly when it has no fault (sec-validatecompileoptions). -/
theorem validate_ok_iff (o : OptValue) : (∃ ws, validate o = .ok ws) ↔ ∀ e, ¬Fault component o e := by
  constructor
  · rintro ⟨ws, h⟩
    have := validate_spec o; rw [h] at this; exact this.1
  · exact fun h => ⟨_, validate_ok h⟩

/-- The warning that a module compilation can have about its options (sec-compile-options-warnings). -/
theorem validateModule_spec (o : OptValue) :
    match validateModule o with
    | .error e => Fault module o e
    | .ok ws => (∀ e, ¬Fault module o e) ∧ ∀ c ∈ ws, c = .ext .options_renamed_ssr_dom := by
  by_cases ho : ∃ ps, o = .object ps
  · obtain ⟨ps, rfl⟩ := ho
    have hrows := rows_spec moduleRows (.object ps)
    let rn : List AnyCode := if (OptValue.object ps).get "generate" == .string "dom" ||
      (OptValue.object ps).get "generate" == .string "ssr" then [AnyCode.ext .options_renamed_ssr_dom] else []
    have hval : validateModule (.object ps) =
        if ps.any (fun p => !(topRows.any (·.1 == p.key)) && !removedErrors.contains p.key &&
            !(removedWarnings.any (·.1 == p.key)) && !prototypeNames.contains p.key) then
          .error .options_unrecognised
        else (do
          let ws ← moduleRows.foldlM (m := Except XCode) (fun acc r => (do
              let w ← checkValue r.2 ((OptValue.object ps).get r.1)
              pure (acc ++ w))) []
          pure (ws ++ rn)) := rfl
    have hrn : ∀ c ∈ rn, c = .ext .options_renamed_ssr_dom := by
      intro c hc
      simp only [rn] at hc
      split at hc
      · simpa using hc
      · cases hc
    rw [hval]
    by_cases hu : ps.any (fun p => !(topRows.any (·.1 == p.key)) && !removedErrors.contains p.key &&
        !(removedWarnings.any (·.1 == p.key)) && !prototypeNames.contains p.key) = true
    · rw [ite_eq_left hu]
      obtain ⟨p, hp, h⟩ := List.any_eq_true.mp hu
      obtain ⟨h1, h2⟩ := (unknown_iff p).mp h
      exact .unrecognised rfl hp h1 h2
    · rw [ite_eq_right hu]
      split at hrows
      · rename_i e heq
        rw [heq]
        obtain ⟨r, hr, h⟩ := hrows
        exact fault_of_row (sch := module) hr h
      · rename_i ws heq
        rw [heq]
        obtain ⟨rfl, hrows⟩ := hrows
        refine ⟨fun e hf => ?_, by simpa using hrn⟩
        rcases fault_cases hf with ⟨p, hp, h1, h2⟩ | ⟨r, hm, h⟩ | ⟨k, hk, h⟩
        · exact hu (List.any_eq_true.mpr ⟨p, hp, (unknown_iff p).mpr ⟨h1, h2⟩⟩)
        · exact hrows r hm e h
        · cases hk
  · have h : ∀ ps, o ≠ .object ps := fun ps h => ho ⟨ps, h⟩
    unfold validateModule
    split
    · rename_i heq
      split at heq
      · exact absurd rfl (h _)
      · cases heq; exact .notObject h
    · rename_i heq
      split at heq
      · exact absurd rfl (h _)
      · cases heq

/-- An error of the validation of a module compilation is the code of a fault of the object. -/
theorem validateModule_error {o : OptValue} {e : XCode} (h : validateModule o = .error e) :
    Fault module o e := by
  have := validateModule_spec o; rw [h] at this; exact this

/-- The options of a module compilation are accepted exactly when they have no fault. -/
theorem validateModule_ok_iff (o : OptValue) :
    (∃ ws, validateModule o = .ok ws) ↔ ∀ e, ¬Fault module o e := by
  constructor
  · rintro ⟨ws, h⟩
    have := validateModule_spec o; rw [h] at this; exact this.1
  · intro h
    cases hv : validateModule o with
    | ok ws => exact ⟨ws, rfl⟩
    | error e => exact absurd (validateModule_error hv) (h e)

end SvelteStatic.Pkg01SourceText11
