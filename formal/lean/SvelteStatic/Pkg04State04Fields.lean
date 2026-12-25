/-
  Annex D.5 (SvelteStatic), package 04-state-04: what the definitions of Pkg04State04.lean read in
  the syntax trees: the state field declarations of a class (sec-state-field-declarations), the
  assignments of its constructor outside nested functions (state.field.invalid-assignment,
  state.field.assignment-in-nested-function), the declarations that repeat a name
  (state.field.duplicate), and the classes of a program.
-/
import SvelteStatic.Pkg04State04Scan

namespace SvelteStatic.Pkg04State04

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-! ## State field declarations -/

/-- `t` is a member access `this.n`, `this.#n` or `this[literal]` with the name `n`
    (sec-state-field-declarations item 2). -/
def FieldMember (t : Es) (n : String) : Prop :=
  ∃ tsp ps k msp, t = .member (.leaf "ThisExpression" tsp) ps k msp ∧ k.fieldName = some n

theorem fieldMember_iff {t : Es} {n : String} : thisMemberName t = some n ↔ FieldMember t n := by
  constructor
  · intro h
    unfold thisMemberName at h
    split at h
    · split at h
      · rename_i h1
        unfold isThis at h1
        split at h1
        · exact ⟨_, _, _, _, rfl, h⟩
        · cases h1
      · cases h
    · cases h
  · rintro ⟨_, _, _, _, rfl, h⟩
    simp [thisMemberName, isThis, h]

/-- The class with the elements `ms` has the constructor with the parameters `ps` and the statements
    `body`. -/
def Ctor (ms ps body : List Es) : Prop :=
  ∃ st k ke fk nm eb fsp msp, .method .constructor st k ke (.func fk nm ps body eb fsp) msp ∈ ms

theorem ctorOf_iff {ms ps body : List Es} : (ps, body) ∈ ms.filterMap ctorOf ↔ Ctor ms ps body := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨m, hm, h⟩
    unfold ctorOf at h
    split at h
    · cases h; exact ⟨_, _, _, _, _, _, _, _, hm⟩
    · cases h
  · rintro ⟨_, _, _, _, _, _, _, _, h⟩
    exact ⟨_, h, rfl⟩

/-- The class body declares the state field `n` at `s` (sec-state-field-declarations item 1). -/
def BodyField (p : Prog) (ms : List Es) (n : String) (s : Span) : Prop :=
  ∃ k v, .field false k [] [v] s ∈ ms ∧ k.fieldName = some n ∧ isCreation p v = true

/-- One of the statements `body` of a constructor declares the state field `n` at `s`
    (sec-state-field-declarations item 2). -/
def CtorField (p : Prog) (body : List Es) (n : String) (s : Span) : Prop :=
  ∃ t v esp, .node "ExpressionStatement" [.assign "=" t v s] esp ∈ body ∧ FieldMember t n ∧
    isCreation p v = true

/-- **A state field declaration** of the class with the elements `ms`, with the name `n` and the span
    `s` (sec-state-field-declarations). -/
def Declares (p : Prog) (ms : List Es) (n : String) (s : Span) : Prop :=
  BodyField p ms n s ∨ ∃ ps body, Ctor ms ps body ∧ CtorField p body n s

theorem bodyDecl_iff {p : Prog} {m : Es} {n : String} {s : Span} : bodyDecl p m = some (n, s) ↔
    ∃ k v, m = .field false k [] [v] s ∧ k.fieldName = some n ∧ isCreation p v = true := by
  constructor
  · intro h
    unfold bodyDecl at h
    split at h
    · split at h
      · obtain ⟨_, h1, h2⟩ := Option.map_eq_some_iff.mp h
        cases h2
        exact ⟨_, _, rfl, h1, by assumption⟩
      · cases h
    · cases h
  · rintro ⟨k, v, rfl, h1, h2⟩
    simp [bodyDecl, h1, h2]

theorem mem_bodyDecls {p : Prog} {ms : List Es} {n : String} {s : Span} :
    (n, s) ∈ bodyDecls p ms ↔ BodyField p ms n s := by
  simp only [bodyDecls, List.mem_filterMap, bodyDecl_iff, BodyField]
  constructor
  · rintro ⟨m, hm, k, v, rfl, h⟩; exact ⟨k, v, hm, h⟩
  · rintro ⟨k, v, hm, h⟩; exact ⟨_, hm, k, v, rfl, h⟩

theorem ctorDecl_iff {p : Prog} {m : Es} {n : String} {s : Span} : ctorDecl p m = some (n, s) ↔
    ∃ t v esp, m = .node "ExpressionStatement" [.assign "=" t v s] esp ∧ FieldMember t n ∧
      isCreation p v = true := by
  constructor
  · intro h
    unfold ctorDecl at h
    split at h
    · split at h
      · obtain ⟨_, h1, h2⟩ := Option.map_eq_some_iff.mp h
        cases h2
        exact ⟨_, _, _, rfl, fieldMember_iff.mp h1, by assumption⟩
      · cases h
    · cases h
  · rintro ⟨t, v, esp, rfl, h1, h2⟩
    simp [ctorDecl, fieldMember_iff.mpr h1, h2]

theorem mem_ctorFields {p : Prog} {body : List Es} {n : String} {s : Span} :
    (n, s) ∈ body.filterMap (ctorDecl p) ↔ CtorField p body n s := by
  simp only [List.mem_filterMap, ctorDecl_iff, CtorField]
  constructor
  · rintro ⟨m, hm, t, v, esp, rfl, h⟩; exact ⟨t, v, esp, hm, h⟩
  · rintro ⟨t, v, esp, hm, h⟩; exact ⟨_, hm, t, v, esp, rfl, h⟩

theorem mem_ctorDecls {p : Prog} {ms : List Es} {n : String} {s : Span} :
    (n, s) ∈ ctorDecls p ms ↔ ∃ ps body, Ctor ms ps body ∧ CtorField p body n s := by
  simp only [ctorDecls, List.mem_flatMap, Prod.exists, ctorOf_iff, mem_ctorFields]

/-- The declarations that the check collects are the state field declarations of the class.
    (sec-state-field-declarations) -/
theorem mem_stateDecls {p : Prog} {ms : List Es} {n : String} {s : Span} :
    (n, s) ∈ stateDecls p ms ↔ Declares p ms n s := by
  simp only [stateDecls, List.mem_append, mem_bodyDecls, mem_ctorDecls, Declares]

/-- The callee of a call of a state creation rune, with the span of its root identifier
    (sec-rune-names). -/
def CreationCallee (s : Span) (f : Es) : Prop :=
  Pkg04State02.StateRuneCallee .state s f ∨ Pkg04State02.StateRuneCallee .stateRaw s f ∨
    RuneCallee .derived s f ∨ RuneCallee .derivedBy s f

/-- **The value of a state field** is a call of `$state`, `$state.raw`, `$derived` or `$derived.by`
    whose root identifier is a rune reference (sec-state-field-declarations, sec-getrunename). -/
theorem isCreation_iff {p : Prog} {v : Es} : isCreation p v = true ↔
    ∃ f args o sp s, v = .call f args o sp ∧ CreationCallee s f ∧ p.runeAt s = true := by
  constructor
  · intro h
    unfold isCreation at h
    split at h
    · obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp h
      refine ⟨_, _, _, _, s, rfl, ?_, h2⟩
      unfold creationCallee at h1
      split at h1 <;> cases h1
      · exact .inl rfl
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inr (.inr ⟨_, rfl⟩))
    · cases h
  · rintro ⟨f, args, o, sp, s, rfl, h, hs⟩
    rcases h with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> simp [isCreation, creationCallee, hs]

/-! ## The nodes of a constructor outside nested functions -/

/-- `Outer e x`: the node `x` is in the tree `e` and in the same function as `e`: no function is
    between them, nor the initializer of a class field or a class static block, whose `this` is
    another one. (state.field.invalid-assignment: "that expression is not inside a nested
    function") -/
inductive Outer : Es → Es → Prop
  | refl (e : Es) : Outer e e
  | kid {e y x : Es} : y ∈ outerKids e → Outer y x → Outer e x

theorem outerL_append (a b : List Es) : outerL (a ++ b) = outerL a ++ outerL b := by
  induction a with
  | nil => rfl
  | cons e es ih => simp [outerL, ih, List.append_assoc]

theorem mem_outerL {x : Es} {l : List Es} : x ∈ outerL l ↔ ∃ c ∈ l, x ∈ outer c := by
  induction l with
  | nil => simp [outerL]
  | cons e es ih => simp [outerL, ih]

theorem outer_eq (e : Es) : outer e = e :: outerL (outerKids e) := by
  cases e <;> simp [outer, outerKids, Es.children, outerL, outerL_append, List.append_assoc]

theorem outerKids_sub {e y : Es} (h : y ∈ outerKids e) : y ∈ Es.children e := by
  cases e <;> simp_all [outerKids, Es.children]

theorem mem_outer (x e : Es) : x ∈ outer e ↔ Outer e x := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    have hlt : ∀ c ∈ outerKids e, sizeOf c < sizeOf e := fun c hc =>
      sizeOf_lt_of_mem_children (by rw [children_eq]; exact outerKids_sub hc)
    rw [outer_eq]
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact .refl _
      · obtain ⟨c, hc, hx⟩ := mem_outerL.mp h
        exact .kid hc ((ih c (hlt c hc)).mp hx)
    · intro h
      cases h with
      | refl => exact List.mem_cons_self
      | kid hc hs =>
        exact List.mem_cons_of_mem _ (mem_outerL.mpr ⟨_, hc, (ih _ (hlt _ hc)).mpr hs⟩)

/-- A node of the same function occurs in the tree without a function among its ancestors. -/
theorem Outer.under {e x : Es} (h : Outer e x) (l : List Es) : ∃ anc,
    Under e l x (anc ++ l) ∧ ∀ a ∈ anc, isFunc a = false := by
  induction h generalizing l with
  | refl => exact ⟨[], .refl _ _, by simp⟩
  | @kid e y x hy _ ih =>
    obtain ⟨anc, h1, h2⟩ := ih (e :: l)
    refine ⟨anc ++ [e], .kid (outerKids_sub hy) (by simpa using h1), ?_⟩
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h2 a ha
    · rw [List.mem_singleton.mp ha]
      cases e <;> simp_all [outerKids, isFunc]

/-- The nodes with a class field or a class static block among their ancestors, for which "the same
    function" depends on the place inside the class. -/
def isInit : Es → Bool
  | .func .. | .staticBlock .. | .field .. | .method .. => true
  | _ => false

/-- A node with no function and no class element among its ancestors is in the same function. -/
theorem outer_of_under {e x : Es} {l m : List Es} (h : Under e l x m) : ∀ anc, m = anc ++ l →
    (∀ a ∈ anc, isInit a = false) → Outer e x := by
  have len : ∀ {e x : Es} {l m : List Es}, Under e l x m → l.length ≤ m.length := by
    intro e x l m h
    induction h with
    | refl => exact Nat.le_refl _
    | kid _ _ ih => simp only [List.length_cons] at ih; omega
  have suf : ∀ {e x : Es} {l m : List Es}, Under e l x m → ∃ anc, m = anc ++ l := by
    intro e x l m h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | @kid e y x l m hy _ ih =>
      obtain ⟨a, rfl⟩ := ih
      exact ⟨a ++ [e], by simp⟩
  induction h with
  | refl => exact fun _ _ _ => .refl _
  | @kid e y x l m hy h ih =>
    intro anc hm ha
    obtain ⟨b, hb⟩ := suf h
    have he : anc = b ++ [e] := by
      have : anc ++ l = (b ++ [e]) ++ l := by rw [← hm, hb]; simp
      exact List.append_cancel_right this
    subst he
    refine .kid ?_ (ih b hb fun a h => ha a (List.mem_append_left _ h))
    have := ha e (List.mem_append_right _ (by simp))
    cases e <;> first | exact hy | (exact absurd this (by simp [isInit]))

/-- `x` is an assignment or update expression at `s` whose target is the member `n` of `this`
    (state.field.invalid-assignment). -/
def Assigns (x : Es) (n : String) (s : Span) : Prop :=
  (∃ op t v, x = .assign op t v s ∧ FieldMember t n) ∨ ∃ t, x = .update t s ∧ FieldMember t n

theorem fieldTarget_iff {x : Es} {n : String} {s : Span} :
    fieldTarget x = some (n, s) ↔ Assigns x n s := by
  constructor
  · intro h
    unfold fieldTarget at h
    split at h
    · obtain ⟨_, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2; exact .inl ⟨_, _, _, rfl, fieldMember_iff.mp h1⟩
    · obtain ⟨_, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2; exact .inr ⟨_, rfl, fieldMember_iff.mp h1⟩
    · cases h
  · rintro (⟨_, _, _, rfl, h⟩ | ⟨_, rfl, h⟩) <;> simp [fieldTarget, fieldMember_iff.mpr h]

theorem before_iff {ds : List (String × Span)} {n : String} {s : Span} :
    before ds (n, s) = true ↔ ∃ d, (n, d) ∈ ds ∧ s.start < d.start := by
  simp only [before, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨a, b, h1, rfl, h2⟩; exact ⟨b, h1, h2⟩
  · rintro ⟨d, h1, h2⟩; exact ⟨n, d, h1, rfl, h2⟩

/-- **The early assignments of a constructor** (state.field.invalid-assignment): `s` is the span of
    an assignment or update expression of `this.n` in the parameters or the body of the constructor,
    not inside a nested function, that begins before a declaration of the state field `n` in the same
    constructor. -/
def EarlyAssign (p : Prog) (ms : List Es) (s : Span) : Prop :=
  ∃ ps body, Ctor ms ps body ∧ ∃ r ∈ ps ++ body, ∃ x n, Outer r x ∧ Assigns x n s ∧
    ∃ d, CtorField p body n d ∧ s.start < d.start

theorem mem_earlyAssigns {p : Prog} {ms : List Es} {s : Span} :
    s ∈ earlyAssigns p ms ↔ EarlyAssign p ms s := by
  simp only [earlyAssigns, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_filterMap,
    Prod.exists, EarlyAssign, fieldTarget_iff]
  constructor
  · rintro ⟨ps, body, hc, n, s', ⟨⟨x, hx, ha⟩, hb⟩, rfl⟩
    obtain ⟨r, hr, hx⟩ := mem_outerL.mp hx
    obtain ⟨d, h1, h2⟩ := before_iff.mp hb
    exact ⟨ps, body, ctorOf_iff.mp (List.mem_filterMap.mpr hc), r, hr, x, n, (mem_outer _ _).mp hx,
      ha, d, mem_ctorFields.mp h1, h2⟩
  · rintro ⟨ps, body, hc, r, hr, x, n, hx, ha, d, h1, h2⟩
    exact ⟨ps, body, List.mem_filterMap.mp (ctorOf_iff.mpr hc), n, s,
      ⟨⟨x, mem_outerL.mpr ⟨r, hr, (mem_outer _ _).mpr hx⟩, ha⟩,
        before_iff.mpr ⟨d, mem_ctorFields.mpr h1, h2⟩⟩, rfl⟩

/-- **The early computed fields** (state.field.invalid-assignment-field): `s` is the span of a class
    field that is not static, whose computed key is a literal with the name `n`, that
    has an initializer, and that begins before a declaration of the state field `n` of the class. -/
def EarlyField (p : Prog) (ms : List Es) (s : Span) : Prop :=
  ∃ n ke v, .field false (.literal n) ke v s ∈ ms ∧ ke ≠ [] ∧ v ≠ [] ∧
    ∃ d, Declares p ms (publicName n) d ∧ s.start < d.start

theorem mem_earlyFields {p : Prog} {ms : List Es} {s : Span} :
    s ∈ earlyFields p ms ↔ EarlyField p ms s := by
  simp only [earlyFields, List.mem_map, List.mem_filter, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨n, s', ⟨⟨m, hm, h⟩, hb⟩, rfl⟩
    unfold literalField at h
    split at h
    · cases h
      obtain ⟨d, h1, h2⟩ := before_iff.mp hb
      exact ⟨_, _, _, hm, by simp, by simp, d, mem_stateDecls.mp h1, h2⟩
    · cases h
  · rintro ⟨n, ke, v, hm, h1, h2, d, h3, h4⟩
    obtain ⟨a, ke, rfl⟩ := List.exists_cons_of_ne_nil h1
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil h2
    exact ⟨_, s, ⟨⟨_, hm, rfl⟩, before_iff.mpr ⟨d, mem_stateDecls.mpr h3, h4⟩⟩, rfl⟩

/-! ## Declarations with the same name -/

theorem mem_repeated : ∀ {ds : List (String × Span)} {seen : List String} {s : Span},
    s ∈ repeated seen ds ↔ ∃ n, (n ∈ seen ∧ (n, s) ∈ ds) ∨ ∃ s', [(n, s'), (n, s)].Sublist ds
  | [], seen, s => by simp [repeated]
  | (m, t) :: ds, seen, s => by
    simp only [repeated, List.mem_append, mem_repeated (ds := ds)]
    constructor
    · rintro (h | ⟨n, ⟨h1, h2⟩ | ⟨s', h⟩⟩)
      · split at h
        · rename_i h1
          rw [List.mem_singleton.mp h]
          exact ⟨m, .inl ⟨List.contains_iff_mem.mp h1, List.mem_cons_self⟩⟩
        · cases h
      · rcases List.mem_cons.mp h1 with rfl | h1
        · exact ⟨_, .inr ⟨t, List.Sublist.cons_cons _ (List.singleton_sublist.mpr h2)⟩⟩
        · exact ⟨n, .inl ⟨h1, List.mem_cons_of_mem _ h2⟩⟩
      · exact ⟨n, .inr ⟨s', h.cons _⟩⟩
    · rintro ⟨n, ⟨h1, h2⟩ | ⟨s', h⟩⟩
      · rcases List.mem_cons.mp h2 with h2 | h2
        · cases h2
          exact .inl (by rw [ite_eq_left (List.contains_iff_mem.mpr h1)]; simp)
        · exact .inr ⟨n, .inl ⟨List.mem_cons_of_mem _ h1, h2⟩⟩
      · cases h with
        | cons _ h => exact .inr ⟨n, .inr ⟨s', h⟩⟩
        | cons_cons _ h =>
          exact .inr ⟨_, .inl ⟨List.mem_cons_self, List.singleton_sublist.mp h⟩⟩

/-- **A class declares a state field twice** (state.field.duplicate): two state field declarations,
    in the body, in the constructor, or one in each, have the same name; the second one is at `s`. -/
def Twice (p : Prog) (ms : List Es) (s : Span) : Prop :=
  ∃ n s', [(n, s'), (n, s)].Sublist (stateDecls p ms)

theorem mem_repeatedDecls {p : Prog} {ms : List Es} {s : Span} :
    s ∈ repeated [] (stateDecls p ms) ↔ Twice p ms s := by
  rw [mem_repeated]; simp [Twice]

theorem pair_sublist {α : Type} {a b : α} : ∀ {l : List α}, a ∈ l → b ∈ l → a ≠ b →
    [a, b].Sublist l ∨ [b, a].Sublist l
  | [], h, _, _ => by cases h
  | x :: l, ha, hb, hn => by
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hn
    · exact .inl (List.Sublist.cons_cons _ (List.singleton_sublist.mpr hb'))
    · exact .inr (List.Sublist.cons_cons _ (List.singleton_sublist.mpr ha'))
    · rcases pair_sublist ha' hb' hn with h | h
      · exact .inl (h.cons _)
      · exact .inr (h.cons _)

/-- Two declarations of the same name at different places are enough. -/
theorem twice_of_declares {p : Prog} {ms : List Es} {n : String} {s1 s2 : Span}
    (h1 : Declares p ms n s1) (h2 : Declares p ms n s2) (h : s1 ≠ s2) :
    Twice p ms s1 ∨ Twice p ms s2 := by
  rcases pair_sublist (mem_stateDecls.mpr h1) (mem_stateDecls.mpr h2) (by simpa using h) with h | h
  · exact .inr ⟨n, s1, h⟩
  · exact .inl ⟨n, s2, h⟩

/-! ## The errors of a class -/

theorem dup_class_iff {p : Prog} {ms : List Es} {sp s : Span} :
    ⟨.es .duplicate_class_field, s⟩ ∈ classErrors p ms sp ↔ s = sp ∧ duplicated p ms = true := by
  simp only [classErrors, List.mem_append, List.mem_map, UDiag.mk.injEq, UCode.es.injEq,
    reduceCtorEq, false_and, and_false, exists_false, or_false]
  constructor
  · rintro (h | h)
    · split at h
      · simp at h; exact ⟨h, by assumption⟩
      · cases h
    · split at h <;> simp at h
  · rintro ⟨rfl, h⟩; exact .inl (by simp [h])

theorem state_dup_iff {p : Prog} {ms : List Es} {sp s : Span} :
    ⟨.es .state_field_duplicate, s⟩ ∈ classErrors p ms sp ↔ Twice p ms s := by
  rw [← mem_repeatedDecls]
  simp only [classErrors, List.mem_append, List.mem_map, UDiag.mk.injEq, true_and,
    exists_eq_right]
  constructor
  · rintro ((h | h) | h)
    · split at h <;> simp at h
    · exact h
    · split at h <;> simp at h
  · exact fun h => .inl (.inr h)

theorem invalid_iff {p : Prog} {ms : List Es} {sp s : Span} :
    ⟨.es .state_field_invalid_assignment, s⟩ ∈ classErrors p ms sp ↔
      (∀ d, ¬ Twice p ms d) ∧ (EarlyAssign p ms s ∨ EarlyField p ms s) := by
  have h0 : (repeated [] (stateDecls p ms)).isEmpty = true ↔ ∀ d, ¬ Twice p ms d := by
    rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
    exact forall_congr' fun d => not_congr mem_repeatedDecls
  rw [← h0, ← mem_earlyAssigns, ← mem_earlyFields]
  simp only [classErrors, List.mem_append, List.mem_map, UDiag.mk.injEq, UCode.es.injEq,
    reduceCtorEq, false_and, and_false, exists_false, or_false]
  constructor
  · rintro (h | h)
    · split at h <;> simp at h
    · split at h
      · exact ⟨by assumption, by simpa using h⟩
      · cases h
  · rintro ⟨h1, h2⟩; exact .inr (by simpa [h1] using h2)

/-- The three codes of the package. -/
def ClassCode (c : ECode) : Prop :=
  c = .duplicate_class_field ∨ c = .state_field_duplicate ∨ c = .state_field_invalid_assignment

theorem classErrors_code {p : Prog} {ms : List Es} {sp : Span} {d : UDiag}
    (h : d ∈ classErrors p ms sp) : ∃ c, ClassCode c ∧ d.code = .es c := by
  simp only [classErrors, List.mem_append, List.mem_map] at h
  rcases h with (h | ⟨_, _, rfl⟩) | h
  · split at h
    · rw [List.mem_singleton.mp h]; exact ⟨_, .inl rfl, rfl⟩
    · cases h
  · exact ⟨_, .inr (.inl rfl), rfl⟩
  · split at h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact ⟨_, .inr (.inr rfl), rfl⟩
    · cases h

/-- **A class is accepted by the rules of this package** if and only if no state field is declared
    twice, no member conflicts, and no state field is assigned before its declaration. -/
theorem classErrors_nil {p : Prog} {ms : List Es} {sp : Span} : classErrors p ms sp = [] ↔
    (∀ d, ¬ Twice p ms d) ∧ duplicated p ms = false ∧ ∀ s, ¬ EarlyAssign p ms s ∧ ¬ EarlyField p ms s := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h
    have h1 : ∀ d, ¬ Twice p ms d := fun d hd => h _ (state_dup_iff.mpr hd)
    refine ⟨h1, Bool.eq_false_iff.mpr fun hd => h _ (dup_class_iff.mpr ⟨rfl, hd⟩), fun s => ?_⟩
    exact ⟨fun hs => h _ (invalid_iff.mpr ⟨h1, .inl hs⟩), fun hs => h _ (invalid_iff.mpr ⟨h1, .inr hs⟩)⟩
  · rintro ⟨h1, h2, h3⟩ ⟨c, s⟩ hd
    obtain ⟨c', hc, rfl⟩ := classErrors_code hd
    rcases hc with rfl | rfl | rfl
    · have := (dup_class_iff.mp hd).2; rw [h2] at this; cases this
    · exact h1 s (state_dup_iff.mp hd)
    · rcases (invalid_iff.mp hd).2 with h | h
      · exact (h3 s).1 h
      · exact (h3 s).2 h

/-! ## The classes of a program -/

theorem not_other {p : Prog} {c : ECode} (hc : ClassCode c) {s : Span} :
    (⟨.es c, s⟩ : UDiag) ∉ Pkg04State02.diags p := by
  have hw : c ≠ .state_referenced_locally := by rcases hc with rfl | rfl | rfl <;> simp
  intro h
  simp only [Pkg04State02.diags, Prog.diags, List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
    split at h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    · cases h
  · obtain ⟨⟨_, _⟩, _, h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h <;> cases h
  · obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
    split at h
    · split at h <;> cases h
    · cases h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨_, _⟩, _, h⟩ := List.mem_filterMap.mp h
      dsimp only at h
      split at h <;> cases h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
    split at h
    · cases h; exact hw rfl
    · cases h
  · obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
    split at h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    · cases h
  · exact nomatch (Pkg04State02.mem_exportDiags.mp h).1

/-- **The class errors of a program** (sec-state-fields-early-errors, "a class in runes mode"): one of
    the three codes is reported at `s` if and only if the program is in runes mode and one of its
    classes, a declaration or an expression at any depth, has that error. -/
theorem program_iff {opt : Option Bool} {p : Prog} {ds : List UDiag} (hok : check opt p = .ok ds)
    {c : ECode} (hc : ClassCode c) {s : Span} : ⟨.es c, s⟩ ∈ ds ↔
      runesMode opt p = true ∧ ∃ d nm sup ms sp, .cls d nm sup ms sp ∈ p.nodes ∧
        ⟨.es c, s⟩ ∈ classErrors p ms sp := by
  obtain ⟨ds0, h0, rfl⟩ := ok_of_check hok
  obtain ⟨_, _, rfl⟩ := Pkg04State02.ok_of_check h0
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · exact absurd h (not_other hc)
    · split at h
      · rename_i hr
        obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
        split at h
        · exact ⟨hr, _, _, _, _, _, hx, h⟩
        · cases h
      · cases h
  · rintro ⟨hr, _, _, _, _, _, hx, h⟩
    right
    rw [ite_eq_left hr]
    exact List.mem_flatMap.mpr ⟨_, hx, h⟩

/-- The other diagnostics are those of package 04-state-02. -/
theorem program_other {opt : Option Bool} {p : Prog} {ds : List UDiag} (hok : check opt p = .ok ds)
    {c : UCode} (hc : ∀ e, ClassCode e → c ≠ .es e) {s : Span} :
    ∃ ds0, Pkg04State02.check p = .ok ds0 ∧ (⟨c, s⟩ ∈ ds ↔ ⟨c, s⟩ ∈ ds0) := by
  obtain ⟨ds0, h0, rfl⟩ := ok_of_check hok
  refine ⟨ds0, h0, ?_⟩
  rw [List.mem_append]
  refine ⟨fun h => h.elim id fun h => ?_, .inl⟩
  split at h
  · obtain ⟨x, _, h⟩ := List.mem_flatMap.mp h
    split at h
    · obtain ⟨e, he, h1⟩ := classErrors_code h
      exact absurd h1 (hc e he)
    · cases h
  · cases h

/-- **Runes mode** (sec-mode): a Svelte module; a component whose effective `runes` option is true;
    or one without the option that has a rune reference, or an `await` expression outside every
    function in its instance script or its template. -/
theorem runesMode_iff {opt : Option Bool} {p : Prog} : runesMode opt p = true ↔
    p.storeChain = none ∨ opt = some true ∨ (opt = none ∧
      ((∃ r ∈ p.sites, p.isRune r = true) ∨
        ∃ f ∈ p.frags, f.place ≠ .moduleScript ∧ ∃ i ∈ f.items, topAwait i = true)) := by
  unfold runesMode
  rcases opt with _ | _ | _ <;> simp [Option.isNone_iff_eq_none]

end SvelteStatic.Pkg04State04
