/-
  Annex D.5 (SvelteStatic), package 04-state-04: the requirements of sec-state-fields-early-errors
  and sec-state-fields-duplicate-members as theorems about `check`, for every class of every program:

  - state.field.duplicate: `duplicate`, `duplicate_iff`, `two_fields`;
  - state.field.invalid-assignment, state.field.assignment-in-nested-function: `invalid_assignment`,
    `invalid_assignment_iff`, `nested_accepted`;
  - state.field.invalid-assignment-field, -after, -identifier-key: `invalid_field`,
    `invalid_assignment_iff`, `field_irrelevant` and its corollaries;
  - state.field.duplicate-member, -plain, -order, -static-fields, -accessor-pair: `member_conflict`,
    `duplicate_class_field_iff`, `excludes_iff`, `accessor_then_method`, `accessor_pair`,
    `static_and_instance`, `static_fields_irrelevant`;
  - state.field.static-same-name: `static_fields_irrelevant`;
  - state.field.predeclared: `predeclared`, `predeclared_no_own`, `accepted_reads_state`.

  An acceptance requirement is stated as "the element changes nothing": the class has the same errors
  with it as without it, whatever its other elements are.
-/
import SvelteStatic.Pkg04State04Fields

namespace SvelteStatic.Pkg04State04

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

variable {opt : Option Bool} {p : Prog} {ds : List UDiag} {ms : List Es} {sp : Span}

/-- A class of a program in runes mode, a declaration or an expression at any depth, with the elements
    `ms` and the span `sp` (sec-state-fields: "classes in components in runes mode and in Svelte
    modules"). -/
def RunesClass (opt : Option Bool) (p : Prog) (ms : List Es) (sp : Span) : Prop :=
  runesMode opt p = true ∧ ∃ d nm sup, .cls d nm sup ms sp ∈ p.nodes

/-- Every occurrence of a class in a fragment of a program in runes mode, whatever its ancestors are, is
    a class of the program: in a Svelte module, a script (`Pkg05DerivedEffects01.script_frag`) or the
    template (`Pkg05DerivedEffects01.node_frags`) of a component. -/
theorem runesClass_of_occ {f : Frag} {d : Bool} {nm : List Ident} {sup anc : List Es}
    (hr : runesMode opt p = true) (h : Occ p f (.cls d nm sup ms sp) anc) :
    RunesClass opt p ms sp :=
  ⟨hr, d, nm, sup, mem_nodes_iff.mpr ⟨f, anc, h⟩⟩

theorem report (hok : check opt p = .ok ds) (hc : RunesClass opt p ms sp) {c : ECode}
    (h : ClassCode c) {s : Span} (hs : ⟨.es c, s⟩ ∈ classErrors p ms sp) : ⟨.es c, s⟩ ∈ ds := by
  obtain ⟨hr, d, nm, sup, hm⟩ := hc
  exact (program_iff hok h).mpr ⟨hr, d, nm, sup, ms, sp, hm, hs⟩

/-! ## state_field_duplicate -/

/-- **[state.field.duplicate].** If a class has two state field declarations with the same name, in
    the body, in the constructor, or one in each, whatever their keys are written like, then
    `state_field_duplicate` is reported at one of them, and `state_field_invalid_assignment` is not
    reported for the class. (`duplicate_class_field_iff`: nor is `duplicate_class_field` because of
    two state fields.) -/
theorem duplicate (hok : check opt p = .ok ds) (hc : RunesClass opt p ms sp) {n : String}
    {s1 s2 : Span} (h1 : Declares p ms n s1) (h2 : Declares p ms n s2) (hne : s1 ≠ s2) :
    (⟨.es .state_field_duplicate, s1⟩ ∈ ds ∨ ⟨.es .state_field_duplicate, s2⟩ ∈ ds) ∧
      ∀ s, ⟨.es .state_field_invalid_assignment, s⟩ ∉ classErrors p ms sp := by
  have ht := twice_of_declares h1 h2 hne
  refine ⟨ht.imp (fun h => ?_) (fun h => ?_), fun s hs => ?_⟩
  · exact report hok hc (.inr (.inl rfl)) (state_dup_iff.mpr h)
  · exact report hok hc (.inr (.inl rfl)) (state_dup_iff.mpr h)
  · have := (invalid_iff.mp hs).1
    exact ht.elim (this _) (this _)

/-- **[state.field.duplicate]**, both directions: `state_field_duplicate` is reported at `s` if and
    only if a class in runes mode has two state field declarations with the same name, the second of
    them at `s`. -/
theorem duplicate_iff (hok : check opt p = .ok ds) {s : Span} :
    ⟨.es .state_field_duplicate, s⟩ ∈ ds ↔ ∃ ms sp, RunesClass opt p ms sp ∧ Twice p ms s := by
  rw [program_iff hok (.inr (.inl rfl))]
  constructor
  · rintro ⟨hr, d, nm, sup, ms, sp, hm, h⟩
    exact ⟨ms, sp, ⟨hr, d, nm, sup, hm⟩, state_dup_iff.mp h⟩
  · rintro ⟨ms, sp, ⟨hr, d, nm, sup, hm⟩, h⟩
    exact ⟨hr, d, nm, sup, ms, sp, hm, state_dup_iff.mpr h⟩

/-! ## state_field_invalid_assignment -/

/-- **[state.field.invalid-assignment].** If a constructor assigns or updates `this.n` (or
    `this[literal]` with the same name), at any depth outside nested functions, before its state field
    declaration of `n`, and no state field of the class is declared twice, then
    `state_field_invalid_assignment` is reported at the assignment. -/
theorem invalid_assignment (hok : check opt p = .ok ds) (hc : RunesClass opt p ms sp)
    (hd : ∀ d, ¬ Twice p ms d) {ps body : List Es} (hk : Ctor ms ps body) {r x : Es}
    (hr : r ∈ ps ++ body) (hx : Outer r x) {n : String} {s d : Span} (ha : Assigns x n s)
    (hf : CtorField p body n d) (hs : s.start < d.start) :
    ⟨.es .state_field_invalid_assignment, s⟩ ∈ ds :=
  report hok hc (.inr (.inr rfl)) (invalid_iff.mpr
    ⟨hd, .inl ⟨ps, body, hk, r, hr, x, n, hx, ha, d, hf, hs⟩⟩)

/-- **[state.field.invalid-assignment-field].** If a class has a class field that is not static, whose
    computed key is a string or numeric literal with the name `n`, that has an initializer and that
    precedes the state field declaration of `n`, a class field or in the constructor, and no state
    field of the class is declared twice, then `state_field_invalid_assignment` is reported at the
    computed field. -/
theorem invalid_field (hok : check opt p = .ok ds) (hc : RunesClass opt p ms sp)
    (hd : ∀ d, ¬ Twice p ms d) {n : String} {ke v : Es} {kes vs : List Es} {s d : Span}
    (hm : .field false (.literal n) (ke :: kes) (v :: vs) s ∈ ms) (hf : Declares p ms (publicName n) d)
    (hs : s.start < d.start) : ⟨.es .state_field_invalid_assignment, s⟩ ∈ ds :=
  report hok hc (.inr (.inr rfl)) (invalid_iff.mpr
    ⟨hd, .inr ⟨n, _, _, hm, by simp, by simp, d, hf, hs⟩⟩)

/-- **[state.field.invalid-assignment], [state.field.invalid-assignment-field]**, both directions:
    nothing else causes `state_field_invalid_assignment`. In particular a read of the field, an
    assignment that does not precede the declaration, an assignment to a property of the field, or to
    `this[e]` where `e` is not a literal, do not. -/
theorem invalid_assignment_iff (hok : check opt p = .ok ds) {s : Span} :
    ⟨.es .state_field_invalid_assignment, s⟩ ∈ ds ↔ ∃ ms sp, RunesClass opt p ms sp ∧
      (∀ d, ¬ Twice p ms d) ∧ (EarlyAssign p ms s ∨ EarlyField p ms s) := by
  rw [program_iff hok (.inr (.inr rfl))]
  constructor
  · rintro ⟨hr, d, nm, sup, ms, sp, hm, h⟩
    exact ⟨ms, sp, ⟨hr, d, nm, sup, hm⟩, invalid_iff.mp h⟩
  · rintro ⟨ms, sp, ⟨hr, d, nm, sup, hm⟩, h⟩
    exact ⟨hr, d, nm, sup, ms, sp, hm, invalid_iff.mpr h⟩

/-- **[state.field.assignment-in-nested-function].** If every assignment of the constructor to a state
    field before its declaration is inside a function (a node of kind `func` is among its ancestors in
    the constructor), and no computed field precedes the declaration of its name, then
    `state_field_invalid_assignment` is not reported for the class. -/
theorem nested_accepted
    (h : ∀ ps body, Ctor ms ps body → ∀ r ∈ ps ++ body, ∀ x anc n s d, Under r [] x anc →
      Assigns x n s → CtorField p body n d → s.start < d.start → ∃ a ∈ anc, isFunc a = true)
    (hf : ∀ s, ¬ EarlyField p ms s) (s : Span) :
    ⟨.es .state_field_invalid_assignment, s⟩ ∉ classErrors p ms sp := by
  intro hs
  rcases (invalid_iff.mp hs).2 with ⟨ps, body, hk, r, hr, x, n, hx, ha, d, hd, hlt⟩ | h1
  · obtain ⟨anc, hu, hn⟩ := hx.under []
    rw [List.append_nil] at hu
    obtain ⟨a, ha', h1⟩ := h ps body hk r hr x anc n s d hu ha hd hlt
    rw [hn a ha'] at h1
    cases h1
  · exact hf s h1

/-- The nested function itself changes nothing: the nodes of a function are not nodes of the
    constructor for this rule, whatever its parameters and its body are. -/
theorem nested_function_outer (k : FnKind) (nm : List Ident) (ps body : List Es) (eb : Bool)
    (s : Span) (x : Es) : Outer (.func k nm ps body eb s) x → x = .func k nm ps body eb s := by
  intro h
  cases h with
  | refl => rfl
  | kid hy _ => cases hy

/-! ## Elements that change nothing -/

theorem firstDecls_insert {F : Es} (h1 : entry F = none) (h2 : bodyDecl p F = none)
    (post : List Es) : ∀ (pre : List Es) (seen : List String),
      (firstDecls p seen (pre ++ F :: post)).filterMap entry =
        (firstDecls p seen (pre ++ post)).filterMap entry
  | [], seen => by simp [firstDecls, h2, h1]
  | m :: pre, seen => by
    simp only [List.cons_append, firstDecls]
    split
    · split
      · exact firstDecls_insert h1 h2 post pre seen
      · simp only [List.filterMap_cons]; rw [firstDecls_insert h1 h2 post pre]
    · simp only [List.filterMap_cons]; rw [firstDecls_insert h1 h2 post pre]

theorem bodyDecls_insert {F : Es} (h : bodyDecl p F = none) (pre post : List Es) :
    bodyDecls p (pre ++ F :: post) = bodyDecls p (pre ++ post) := by
  simp [bodyDecls, h]

theorem ctorDecls_insert {F : Es} (h : ctorOf F = none) (pre post : List Es) :
    ctorDecls p (pre ++ F :: post) = ctorDecls p (pre ++ post) := by
  simp [ctorDecls, h]

theorem stateDecls_insert {F : Es} (h1 : bodyDecl p F = none) (h2 : ctorOf F = none)
    (pre post : List Es) : stateDecls p (pre ++ F :: post) = stateDecls p (pre ++ post) := by
  simp only [stateDecls, bodyDecls_insert h1, ctorDecls_insert h2]

theorem earlyAssigns_insert {F : Es} (h : ctorOf F = none) (pre post : List Es) :
    earlyAssigns p (pre ++ F :: post) = earlyAssigns p (pre ++ post) := by
  simp [earlyAssigns, h]

/-- A class element that the algorithm does not record, that is no state field declaration and no
    constructor, and that is no computed field before the declaration of its name, changes nothing: the
    class has the same errors with and without it. -/
theorem irrelevant {F : Es} (h1 : entry F = none) (h2 : bodyDecl p F = none) (h3 : ctorOf F = none)
    (pre post : List Es)
    (h4 : ∀ x, literalField F = some x → before (stateDecls p (pre ++ post)) x = false) :
    classErrors p (pre ++ F :: post) sp = classErrors p (pre ++ post) sp := by
  have e1 : duplicated p (pre ++ F :: post) = duplicated p (pre ++ post) := by
    simp only [duplicated, scan_eq, firstDecls_insert h1 h2, ctorDecls_insert h3, bodyDecls_insert h2]
  have e2 : earlyFields p (pre ++ F :: post) = earlyFields p (pre ++ post) := by
    simp only [earlyFields, stateDecls_insert h2 h3, List.filterMap_append, List.filterMap_cons]
    cases h : literalField F with
    | none => rfl
    | some x => simp [h4 x h]
  simp only [classErrors, e1, e2, stateDecls_insert h2 h3, earlyAssigns_insert h3]

theorem fieldDecl_none {st : Bool} {k : Key} {ke v : List Es} {s : Span}
    (h : st = true ∨ ke ≠ [] ∨ v = []) : bodyDecl p (.field st k ke v s) = none := by
  unfold bodyDecl
  split
  · rename_i h1; cases h1; simp at h
  · rfl

/-- **[state.field.static-same-name], [state.field.duplicate-member-static-fields].** A static class
    field changes nothing, whatever its key and its value are and wherever it is in the class body:
    neither with a state field of the same name, before or after it, in the body or in the
    constructor, nor with another static field of the same name. -/
theorem static_field_irrelevant (k : Key) (ke v : List Es) (s : Span) (pre post : List Es) :
    classErrors p (pre ++ .field true k ke v s :: post) sp = classErrors p (pre ++ post) sp :=
  irrelevant rfl (fieldDecl_none (.inl rfl)) rfl pre post (fun _ h => by simp [literalField] at h)

/-- Whether a class element is a static class field. -/
def isStaticField : Es → Bool
  | .field true _ _ _ _ => true
  | _ => false

/-- **[state.field.duplicate-member-static-fields]**: a class has the errors that it has without its
    static fields, all of them removed at once. -/
theorem static_fields_irrelevant (ms : List Es) :
    classErrors p ms sp = classErrors p (ms.filter (fun m => !isStaticField m)) sp := by
  suffices h : ∀ pre, classErrors p (pre ++ ms) sp =
      classErrors p (pre ++ ms.filter (fun m => !isStaticField m)) sp by simpa using h []
  induction ms with
  | nil => simp
  | cons m ms ih =>
    intro pre
    by_cases hm : isStaticField m = true
    · rw [List.filter_cons, ite_eq_right (by simp [hm])]
      unfold isStaticField at hm
      split at hm
      · rw [static_field_irrelevant]; exact ih pre
      · cases hm
    · rw [List.filter_cons, ite_eq_left (by simpa using hm)]
      simpa using ih (pre ++ [m])

/-- **A computed class field** changes nothing, unless its key is a literal with
    the name of a state field declared after it and it has an initializer. -/
theorem computed_field_irrelevant {k : Key} {e : Es} {ke v : List Es} {s : Span} {pre post : List Es}
    (h : k = .computed ∨ v = [] ∨
      ∀ n d, k = .literal n → Declares p (pre ++ post) (publicName n) d → ¬ s.start < d.start) :
    classErrors p (pre ++ .field false k (e :: ke) v s :: post) sp =
      classErrors p (pre ++ post) sp := by
  refine irrelevant rfl (fieldDecl_none (.inr (.inl (by simp)))) rfl pre post ?_
  intro x hx
  unfold literalField at hx
  split at hx
  · rename_i n _ _ _ _ _ h1
    cases h1; cases hx
    rcases h with h | h | h
    · cases h
    · cases h
    · refine Bool.eq_false_iff.mpr fun hb => ?_
      obtain ⟨d, h1, h2⟩ := before_iff.mp hb
      exact h n d rfl (mem_stateDecls.mp h1) h2
  · cases hx

/-- **[state.field.invalid-assignment-field-after].** A computed class field with a literal key that
    follows every state field declaration of the same name is accepted: the class has the same errors
    without it. -/
theorem field_after_accepted {n : String} {e : Es} {ke v : List Es} {s : Span} {pre post : List Es}
    (h : ∀ d, Declares p (pre ++ post) (publicName n) d → d.start ≤ s.start) :
    classErrors p (pre ++ .field false (.literal n) (e :: ke) v s :: post) sp =
      classErrors p (pre ++ post) sp :=
  computed_field_irrelevant (.inr (.inr fun _ d h1 h2 => by cases h1; exact Nat.not_lt.mpr (h d h2)))

/-- **[state.field.invalid-assignment-field-identifier-key].** A computed class field whose key is not
    a literal is accepted before and after the state field, whatever the key expression is (also when
    it is an identifier with the name of the state field, or a template literal). -/
theorem identifier_key_accepted (e : Es) (ke v : List Es) (s : Span) (pre post : List Es) :
    classErrors p (pre ++ .field false .computed (e :: ke) v s :: post) sp =
      classErrors p (pre ++ post) sp :=
  computed_field_irrelevant (.inl rfl)

/-- **[state.field.invalid-assignment-field]**, the last sentence: a computed field without an
    initializer is accepted. -/
theorem no_initializer_accepted (k : Key) (e : Es) (ke : List Es) (s : Span) (pre post : List Es) :
    classErrors p (pre ++ .field false k (e :: ke) [] s :: post) sp =
      classErrors p (pre ++ post) sp :=
  computed_field_irrelevant (.inr (.inl rfl))

/-! ## duplicate_class_field -/

/-- The key of CheckDuplicateClassMembers for a member with the staticness `st` and the name `n`
    (sec-checkduplicateclassmembers step 2.b.i). -/
def slot (st : Bool) (n : String) : String := if st then "@" ++ n else n

/-- **Two members that exclude each other**, the first one first
    (state.field.duplicate-member-plain): two class fields with the same name; two methods, two
    getters or two setters with the same name and staticness; a class field that is not static and a
    method, getter or setter of the same name, in either order; a getter or setter that follows a
    method of the same name and staticness. -/
inductive Excludes : Es → Es → Prop
  | fields {k1 k2 : Key} {n : String} (v1 v2 : List Es) (s1 s2 : Span) (h1 : k1.fieldName = some n)
      (h2 : k2.fieldName = some n) :
      Excludes (.field false k1 [] v1 s1) (.field false k2 [] v2 s2)
  | sameKind {mk : MethodKind} {st1 st2 : Bool} {k1 k2 : Key} {n1 n2 : String} (f1 f2 : Es)
      (s1 s2 : Span) (hk : mk ≠ .constructor) (h1 : k1.fieldName = some n1)
      (h2 : k2.fieldName = some n2) (h : slot st1 n1 = slot st2 n2) :
      Excludes (.method mk st1 k1 [] f1 s1) (.method mk st2 k2 [] f2 s2)
  | fieldMethod {mk : MethodKind} {st : Bool} {k1 k2 : Key} {n1 n2 : String} (v f : _)
      (s1 s2 : Span) (hk : mk ≠ .constructor) (h1 : k1.fieldName = some n1)
      (h2 : k2.fieldName = some n2) (h : n1 = slot st n2) :
      Excludes (.field false k1 [] v s1) (.method mk st k2 [] f s2)
  | methodField {mk : MethodKind} {st : Bool} {k1 k2 : Key} {n1 n2 : String} (f v : _)
      (s1 s2 : Span) (hk : mk ≠ .constructor) (h1 : k1.fieldName = some n1)
      (h2 : k2.fieldName = some n2) (h : slot st n1 = n2) :
      Excludes (.method mk st k1 [] f s1) (.field false k2 [] v s2)
  | methodAccessor {mk : MethodKind} {st1 st2 : Bool} {k1 k2 : Key} {n1 n2 : String} (f1 f2 : Es)
      (s1 s2 : Span) (hk : mk = .get ∨ mk = .set) (h1 : k1.fieldName = some n1)
      (h2 : k2.fieldName = some n2) (h : slot st1 n1 = slot st2 n2) :
      Excludes (.method .method st1 k1 [] f1 s1) (.method mk st2 k2 [] f2 s2)

/-- What identifies a member of a class: its staticness aside, a public name or a private name. (ECMA-262 ClassElementName;
    state.field.duplicate-member-distinct-names) -/
inductive MemberName where
  | pub (n : String)
  | priv (n : String)

/-- The name of a member by its key; none for a computed key that is not a literal. -/
def memberName : Key → Option MemberName
  | .name n | .literal n => some (.pub n)
  | .privateName n => some (.priv n)
  | .computed => none

private theorem app_inj {a m n : String} (h : a ++ m = a ++ n) : m = n := by
  have h' := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at h'
  exact String.toList_inj.mp (List.append_cancel_left h')

private theorem publicName_cases (n : String) :
    (publicName n = "\\" ++ n) ∨ (publicName n = n ∧ ∀ c l, n.toList = c :: l → c ≠ '#' ∧ c ≠ '@' ∧ c ≠ '\\') := by
  unfold publicName
  split
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · rename_i h1 h2 h3
    refine .inr ⟨rfl, fun c l h => ⟨?_, ?_, ?_⟩⟩ <;> rintro rfl
    · exact h1 _ h
    · exact h2 _ h
    · exact h3 _ h

theorem publicName_head (n : String) (c : Char) (l : List Char) (h : (publicName n).toList = c :: l) : c ≠ '#' ∧ c ≠ '@' := by
  rcases publicName_cases n with h1 | ⟨h1, h2⟩
  · rw [h1, String.toList_append] at h
    have : "\\".toList = ['\\'] := rfl
    rw [this] at h; cases h; decide
  · rw [h1] at h; exact ⟨(h2 _ _ h).1, (h2 _ _ h).2.1⟩

theorem publicName_inj {m n : String} (h : publicName m = publicName n) : m = n := by
  have hb : "\\".toList = ['\\'] := rfl
  rcases publicName_cases m with h1 | ⟨h1, h2⟩ <;> rcases publicName_cases n with h3 | ⟨h3, h4⟩ <;> rw [h1, h3] at h
  · exact app_inj h
  · have := congrArg String.toList h
    rw [String.toList_append, hb] at this
    exact absurd rfl (h4 _ _ this.symm).2.2
  · have := congrArg String.toList h
    rw [String.toList_append, hb] at this
    exact absurd rfl (h2 _ _ this).2.2
  · exact h

private theorem fieldName_head {k : Key} {n : String} (h : k.fieldName = some n) : ∀ l, n.toList ≠ '@' :: l := by
  intro l hl
  cases k with
  | computed => cases h
  | privateName m =>
    cases h
    rw [String.toList_append] at hl
    have : "#".toList = ['#'] := rfl
    rw [this] at hl; cases hl
  | name m => cases h; exact (publicName_head m _ _ hl).2 rfl
  | literal m => cases h; exact (publicName_head m _ _ hl).2 rfl

/-- **Two keys have the same field name if and only if they name the same property**: the same public
    name, whether it is an identifier or a literal, or the same private name. `#x` and `'#x'` differ. -/
theorem fieldName_eq_iff {k1 k2 : Key} {n1 n2 : String} (h1 : k1.fieldName = some n1) (h2 : k2.fieldName = some n2) :
    n1 = n2 ↔ memberName k1 = memberName k2 := by
  have hs : "#".toList = ['#'] := rfl
  have pp : ∀ {m n}, "#" ++ m = publicName n → False := fun {m n} h => by
    refine (publicName_head n '#' m.toList ?_).1 rfl
    rw [← h, String.toList_append, hs]; rfl
  have pi : ∀ {m n}, publicName m = publicName n ↔ m = n := ⟨publicName_inj, congrArg _⟩
  have qi : ∀ {m n : String}, "#" ++ m = "#" ++ n ↔ m = n := ⟨app_inj, congrArg _⟩
  cases k1 <;> cases k2 <;> simp only [Key.fieldName, Option.some.injEq, reduceCtorEq] at h1 h2 <;>
    subst h1 <;> subst h2 <;> simp only [memberName, Option.some.injEq, MemberName.pub.injEq, MemberName.priv.injEq, reduceCtorEq,
      iff_false, pi, qi]
  · exact fun h => pp h.symm
  · exact fun h => pp h
  · exact fun h => pp h
  · exact fun h => pp h.symm

/-- **Two members have the same key of CheckDuplicateClassMembers if and only if they have the same
    staticness and name the same property.** A static method `x` and an instance member `'@x'` differ.
    (sec-checkduplicateclassmembers step 2.b.i, state.field.duplicate-member-distinct-names) -/
theorem slot_eq_iff {a b : Bool} {k1 k2 : Key} {m n : String} (h1 : k1.fieldName = some m)
    (h2 : k2.fieldName = some n) : slot a m = slot b n ↔ a = b ∧ memberName k1 = memberName k2 := by
  have hs : "@".toList = ['@'] := rfl
  rw [← fieldName_eq_iff h1 h2]
  cases a <;> cases b <;> simp only [slot, Bool.false_eq_true, ite_true, ite_false, true_and, false_and, reduceCtorEq, iff_false]
  · intro h
    exact fieldName_head h1 n.toList (by rw [h, String.toList_append, hs]; rfl)
  · intro h
    exact fieldName_head h2 m.toList (by rw [← h, String.toList_append, hs]; rfl)
  · exact ⟨app_inj, congrArg _⟩

/-- **[state.field.duplicate-member-distinct-names]**, for `duplicate_class_field`: two members that exclude each other name
    the same property, and both are static or neither is. -/
theorem excludes_same {m1 m2 : Es} (h : Excludes m1 m2) : ∃ k1 k2 n, memberName k1 = some n ∧ memberName k2 = some n ∧
    ((∃ v s v' s', m1 = .field false k1 [] v s ∧ m2 = .field false k2 [] v' s') ∨
      (∃ mk f s mk' st f' s', m1 = .method mk st k1 [] f s ∧ m2 = .method mk' st k2 [] f' s') ∨
      (∃ v s mk f s', m1 = .field false k1 [] v s ∧ m2 = .method mk false k2 [] f s') ∨
      ∃ v s mk f s', m1 = .method mk false k1 [] f s ∧ m2 = .field false k2 [] v s') := by
  have some_of : ∀ {k : Key} {n}, k.fieldName = some n → ∃ m, memberName k = some m := fun {k n} h => by
    cases k <;> first | exact ⟨_, rfl⟩ | cases h
  cases h with
  | fields v1 v2 s1 s2 h1 h2 =>
    obtain ⟨m, hm⟩ := some_of h1
    exact ⟨_, _, m, hm, ((fieldName_eq_iff h1 h2).mp rfl) ▸ hm, .inl ⟨_, _, _, _, rfl, rfl⟩⟩
  | sameKind f1 f2 s1 s2 hk h1 h2 h =>
    obtain ⟨m, hm⟩ := some_of h1
    obtain ⟨rfl, e⟩ := (slot_eq_iff h1 h2).mp h
    exact ⟨_, _, m, hm, e ▸ hm, .inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl⟩)⟩
  | methodAccessor f1 f2 s1 s2 hk h1 h2 h =>
    obtain ⟨m, hm⟩ := some_of h1
    obtain ⟨rfl, e⟩ := (slot_eq_iff h1 h2).mp h
    exact ⟨_, _, m, hm, e ▸ hm, .inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl⟩)⟩
  | fieldMethod v f s1 s2 hk h1 h2 h =>
    obtain ⟨m, hm⟩ := some_of h1
    obtain ⟨rfl, e⟩ := (slot_eq_iff (a := false) h1 h2).mp h
    exact ⟨_, _, m, hm, e ▸ hm, .inr (.inr (.inl ⟨_, _, _, _, _, rfl, rfl⟩))⟩
  | methodField f v s1 s2 hk h1 h2 h =>
    obtain ⟨m, hm⟩ := some_of h1
    obtain ⟨rfl, e⟩ := (slot_eq_iff (b := false) h1 h2).mp h
    exact ⟨_, _, m, hm, e ▸ hm, .inr (.inr (.inr ⟨_, _, _, _, _, rfl, rfl⟩))⟩

/-- A static and an instance member with the same name have different keys. -/
theorem slot_static_ne (n : String) (a b : Bool) (h : a ≠ b) : slot a n ≠ slot b n := by
  have : ∀ n : String, n ≠ "@" ++ n := by
    intro n h
    have := congrArg String.length h
    simp only [String.length_append] at this
    have h1 : ("@" : String).length = 1 := by decide
    omega
  cases a <;> cases b <;> simp_all [slot]

theorem str_inj {a b : MethodKind} : a.str = b.str ↔ a = b := by cases a <;> cases b <;> decide

theorem method_not_field (mk : MethodKind) : fieldKind mk.str = false := by cases mk <;> rfl

theorem entry_cases {m : Es} {e : String × String} (h : entry m = some e) :
    (∃ k v s, m = .field false k [] v s ∧ k.fieldName = some e.1 ∧
      e.2 = if v.isEmpty then "field" else "assigned") ∨
    (∃ mk st k f s n, m = .method mk st k [] f s ∧ mk ≠ .constructor ∧ k.fieldName = some n ∧
      e = (slot st n, mk.str)) := by
  unfold entry at h
  split at h
  · obtain ⟨n, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl ⟨_, _, _, rfl, h1, rfl⟩
  · split at h
    · cases h
    · rename_i hc
      obtain ⟨n, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inr ⟨_, _, _, _, _, n, rfl, fun h => hc (by rw [h]; decide), h1, rfl⟩
  · cases h

theorem entry_field {k : Key} {v : List Es} {s : Span} {n : String} (h : k.fieldName = some n) :
    entry (.field false k [] v s) = some (n, if v.isEmpty then "field" else "assigned") := by
  simp [entry, h]

theorem entry_method' {mk : MethodKind} {st : Bool} {k : Key} {f : Es} {s : Span} {n : String}
    (hk : mk ≠ .constructor) (h : k.fieldName = some n) :
    entry (.method mk st k [] f s) = some (slot st n, mk.str) :=
  entry_method (by cases mk <;> first | exact absurd rfl hk | decide) h

theorem fieldKind_ite (v : List Es) :
    fieldKind (if v.isEmpty then "field" else "assigned") = true := by
  cases v <;> rfl

theorem clash_of_field {a b : String} (h : fieldKind a = true ∨ fieldKind b = true) :
    clash a b = true := by
  rcases h with h | h <;> simp [clash, h]

/-- **The scan rejects two members exactly when they exclude each other**
    (state.field.duplicate-member-plain, state.field.duplicate-member-order,
    state.field.duplicate-member-accessor-pair, state.field.duplicate-member-static-fields). -/
theorem excludes_iff {a b : Es} : Excludes a b ↔
    ∃ x y, entry a = some x ∧ entry b = some y ∧ ¬ Compat x y := by
  constructor
  · intro h
    cases h with
    | fields v1 v2 s1 s2 h1 h2 =>
      exact ⟨_, _, entry_field h1, entry_field h2, fun h => by
        have := h rfl; rw [clash_of_field (.inl (fieldKind_ite _))] at this; cases this⟩
    | sameKind f1 f2 s1 s2 hk h1 h2 h =>
      exact ⟨_, _, entry_method' hk h1, entry_method' hk h2, fun hc => by
        have := hc h; simp [clash] at this⟩
    | fieldMethod v f s1 s2 hk h1 h2 h =>
      exact ⟨_, _, entry_field h1, entry_method' hk h2, fun hc => by
        have := hc h; rw [clash_of_field (.inl (fieldKind_ite _))] at this; cases this⟩
    | methodField f v s1 s2 hk h1 h2 h =>
      exact ⟨_, _, entry_method' hk h1, entry_field h2, fun hc => by
        have := hc h; rw [clash_of_field (.inr (fieldKind_ite _))] at this; cases this⟩
    | methodAccessor f1 f2 s1 s2 hk h1 h2 h =>
      refine ⟨_, _, entry_method' (by simp) h1, entry_method' (by rcases hk with rfl | rfl <;> simp) h2,
        fun hc => ?_⟩
      have := hc h
      rcases hk with rfl | rfl <;> simp [clash, MethodKind.str] at this
  · rintro ⟨x, y, hx, hy, h⟩
    simp only [Compat, Classical.not_imp, Bool.not_eq_false] at h
    obtain ⟨h1, h2⟩ := h
    rcases entry_cases hx with ⟨k1, v1, s1, rfl, hk1, he1⟩ | ⟨m1, st1, k1, f1, s1, n1, rfl, hc1, hk1, rfl⟩ <;>
      rcases entry_cases hy with ⟨k2, v2, s2, rfl, hk2, he2⟩ | ⟨m2, st2, k2, f2, s2, n2, rfl, hc2, hk2, rfl⟩
    · exact .fields _ _ _ _ hk1 (h1 ▸ hk2)
    · exact .fieldMethod _ _ _ _ hc2 hk1 hk2 h1
    · exact .methodField _ _ _ _ hc1 hk1 hk2 h1
    · by_cases hm : m1 = m2
      · subst hm; exact .sameKind _ _ _ _ hc1 hk1 hk2 h1
      · simp only [clash, method_not_field, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
          Bool.and_eq_true] at h2
        rcases h2 with h2 | ⟨h2, h3⟩
        · exact absurd (str_inj.mp h2) hm
        · have : m1 = .method := str_inj.mp h2
          subst this
          exact .methodAccessor _ _ _ _ (h3.imp (str_inj (b := .get)).mp (str_inj (b := .set)).mp)
            hk1 hk2 h1

/-- An element with the name `n` that a state field of the same name conflicts with: a method, getter
    or setter that is not static, or a class field, neither static nor computed, with an initializer
    (state.field.duplicate-member). -/
inductive Occupies : Es → String → Prop
  | method {mk : MethodKind} {k : Key} {n : String} (f : Es) (s : Span) (hk : mk ≠ .constructor)
      (h : k.fieldName = some n) : Occupies (.method mk false k [] f s) n
  | field {k : Key} {n : String} (v : Es) (vs : List Es) (s : Span) (h : k.fieldName = some n) :
      Occupies (.field false k [] (v :: vs) s) n

theorem occupies_entry {m : Es} {n : String} (h : Occupies m n) :
    ∃ k, entry m = some (n, k) ∧ k ≠ "field" := by
  cases h with
  | @method mk _ _ f s hk h => exact ⟨_, entry_method' hk h, by cases mk <;> decide⟩
  | field v vs s h => exact ⟨_, entry_field h, by simp⟩

/-- An element that is recorded with the key `n` and is not a field without an initializer occupies
    `n`, or is a static method for whose name `m` the key is `n = "@" ++ m`. -/
theorem entry_occupies {m : Es} {n k : String} (h : entry m = some (n, k)) (hk : k ≠ "field") :
    Occupies m n ∨ ∃ mk key f s n', m = .method mk true key [] f s ∧ key.fieldName = some n' ∧
      n = "@" ++ n' := by
  rcases entry_cases h with ⟨key, v, s, rfl, h1, h2⟩ | ⟨mk, st, key, f, s, n', rfl, hc, h1, h2⟩
  · match v, h2 with
    | [], h2 => exact absurd h2 hk
    | x :: v, _ => exact .inl (.field _ _ _ h1)
  · cases h2
    cases st
    · exact .inl (.method _ _ hc h1)
    · exact .inr ⟨mk, key, f, s, n', rfl, h1, rfl⟩

/-- Two elements of a class exclude each other (`Excludes`) and are not both state fields. Two state
    fields cause `state_field_duplicate` instead (state.field.duplicate). -/
def Conflict (p : Prog) (ms : List Es) : Prop :=
  ∃ a b, [a, b].Sublist ms ∧ Excludes a b ∧ ¬ (IsState p a ∧ IsState p b)

/-- A state field that only the constructor declares has the name of an element that is not a field
    without an initializer (state.field.duplicate-member, state.field.predeclared). -/
def CtorConflict (p : Prog) (ms : List Es) : Prop :=
  ∃ n s, (n, s) ∈ ctorDecls p ms ∧ (∀ s', ¬ BodyField p ms n s') ∧
    ∃ m ∈ ms, ∃ k, entry m = some (n, k) ∧ k ≠ "field"

theorem duplicated_iff' : duplicated p ms = true ↔ Conflict p ms ∨ CtorConflict p ms := by
  rw [duplicated_iff]
  refine or_congr ?_ ?_
  · rw [List.pairwise_iff_forall_sublist]
    simp only [Classical.not_forall, Conflict, excludes_iff, Fine, not_or]
    constructor
    · rintro ⟨a, b, h, h1, x, y, hx, hy, h2⟩; exact ⟨a, b, h, ⟨x, y, hx, hy, h2⟩, h1⟩
    · rintro ⟨a, b, h, ⟨x, y, hx, hy, h2⟩, h1⟩; exact ⟨a, b, h, h1, x, y, hx, hy, h2⟩
  · simp only [CtorConflict, mem_bodyDecls]

/-- **[state.field.duplicate-member-plain], [state.field.duplicate-member]**, both directions:
    `duplicate_class_field` is reported at `s` if and only if a class in runes mode with the span `s`
    has two members that exclude each other and are not both state fields, wherever they are in the
    class body, or a state field of its constructor conflicts with a member. -/
theorem duplicate_class_field_iff (hok : check opt p = .ok ds) {s : Span} :
    ⟨.es .duplicate_class_field, s⟩ ∈ ds ↔
      ∃ ms, RunesClass opt p ms s ∧ (Conflict p ms ∨ CtorConflict p ms) := by
  rw [program_iff hok (.inl rfl)]
  constructor
  · rintro ⟨hr, d, nm, sup, ms, sp, hm, h⟩
    have h := dup_class_iff.mp h
    obtain rfl := h.1
    exact ⟨ms, ⟨hr, d, nm, sup, hm⟩, duplicated_iff'.mp h.2⟩
  · rintro ⟨ms, ⟨hr, d, nm, sup, hm⟩, h⟩
    exact ⟨hr, d, nm, sup, ms, s, hm, dup_class_iff.mpr ⟨rfl, duplicated_iff'.mpr h⟩⟩

/-- A state field and an element that occupies its name conflict. -/
theorem conflict_of_occupies {n : String} {s : Span} {m : Es} (hd : Declares p ms n s) (hm : m ∈ ms)
    (ho : Occupies m n) (hs : ¬ IsState p m) : duplicated p ms = true := by
  obtain ⟨κ, he, hk⟩ := occupies_entry ho
  rw [duplicated_iff']
  have body : ∀ s', BodyField p ms n s' → Conflict p ms := by
    rintro s' ⟨k, v, hf, hn, hv⟩
    have hb : IsState p (.field false k [] [v] s') := by
      simp [IsState, bodyDecl_iff.mpr ⟨k, v, rfl, hn, hv⟩]
    have hef : entry (.field false k [] [v] s') = some (n, "assigned") := entry_field hn
    rcases pair_sublist hf hm (fun h => hs (h ▸ hb)) with h | h
    · exact ⟨_, _, h, excludes_iff.mpr ⟨_, _, hef, he, fun h => by
        have := h rfl; simp [clash, fieldKind] at this⟩, fun h => hs h.2⟩
    · exact ⟨_, _, h, excludes_iff.mpr ⟨_, _, he, hef, fun h => by
        have := h rfl; simp [clash, fieldKind] at this⟩, fun h => hs h.1⟩
  rcases hd with hd | hd
  · exact .inl (body s hd)
  · by_cases hb : ∃ s', BodyField p ms n s'
    · exact .inl (body _ hb.choose_spec)
    · exact .inr ⟨n, s, mem_ctorDecls.mpr hd, fun s' h => hb ⟨s', h⟩, m, hm, κ, he, hk⟩

/-- **[state.field.duplicate-member].** If a class has a state field, in its body or in its
    constructor, and a method, getter, setter or class field with an initializer of the same name (and
    not static, as the state field) that is not itself a state field, before or after it, then
    `duplicate_class_field` is reported at the class. -/
theorem member_conflict (hok : check opt p = .ok ds) (hc : RunesClass opt p ms sp) {n : String}
    {s : Span} {m : Es} (hd : Declares p ms n s) (hm : m ∈ ms) (ho : Occupies m n)
    (hs : ¬ IsState p m) : ⟨.es .duplicate_class_field, sp⟩ ∈ ds :=
  report hok hc (.inl rfl) (dup_class_iff.mpr ⟨rfl, conflict_of_occupies hd hm ho hs⟩)

/-- **[state.field.duplicate-member-plain].** If two members of a class exclude each other (the
    combinations of the requirement are the constructors of `Excludes`), whatever elements are before,
    between and after them, and they are not both state fields, then `duplicate_class_field` is
    reported at the class. -/
theorem plain_conflict (hok : check opt p = .ok ds) {pre mid post : List Es} {a b : Es}
    (hc : RunesClass opt p (pre ++ a :: (mid ++ b :: post)) sp) (h : Excludes a b)
    (hs : ¬ (IsState p a ∧ IsState p b)) : ⟨.es .duplicate_class_field, sp⟩ ∈ ds := by
  refine report hok hc (.inl rfl) (dup_class_iff.mpr ⟨rfl, duplicated_iff'.mpr (.inl ⟨a, b, ?_, h, hs⟩)⟩)
  exact List.Sublist.trans (.cons_cons _ (List.singleton_sublist.mpr (by simp)))
    (List.sublist_append_right pre _)

/-- **[state.field.duplicate-member-order].** A method after a getter or a setter does not exclude it,
    whatever their names are. -/
theorem accessor_then_method {mk : MethodKind} (h : mk = .get ∨ mk = .set) {st1 st2 : Bool}
    {k1 k2 : Key} {ke1 ke2 : List Es} {f1 f2 : Es} {s1 s2 : Span} :
    ¬ Excludes (.method mk st1 k1 ke1 f1 s1) (.method .method st2 k2 ke2 f2 s2) := by
  intro hx
  cases hx with
  | sameKind => simp at h
  | methodAccessor _ _ _ _ hk => simp at hk

/-- **[state.field.duplicate-member-accessor-pair]**, a getter and a setter, in either order. -/
theorem accessor_pair {a b : MethodKind} (h : (a = .get ∧ b = .set) ∨ (a = .set ∧ b = .get))
    {st1 st2 : Bool} {k1 k2 : Key} {ke1 ke2 : List Es} {f1 f2 : Es} {s1 s2 : Span} :
    ¬ Excludes (.method a st1 k1 ke1 f1 s1) (.method b st2 k2 ke2 f2 s2) := by
  intro hx
  cases hx with
  | sameKind => rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
  | methodAccessor => simp at h

/-- **[state.field.duplicate-member-accessor-pair]**, a static and an instance method (or accessor)
    with the same name, in either order. -/
theorem static_and_instance {a b : MethodKind} {st1 st2 : Bool} (h : st1 ≠ st2) {k1 k2 : Key}
    {n : String} (h1 : k1.fieldName = some n) (h2 : k2.fieldName = some n) {ke1 ke2 : List Es}
    {f1 f2 : Es} {s1 s2 : Span} :
    ¬ Excludes (.method a st1 k1 ke1 f1 s1) (.method b st2 k2 ke2 f2 s2) := by
  intro hx
  cases hx with
  | sameKind _ _ _ _ _ h3 h4 h5 =>
    rw [h1] at h3; rw [h2] at h4; cases h3; cases h4; exact slot_static_ne n _ _ h h5
  | methodAccessor _ _ _ _ _ h3 h4 h5 =>
    rw [h1] at h3; rw [h2] at h4; cases h3; cases h4; exact slot_static_ne n _ _ h h5

/-- **A class in which no two elements exclude each other** and whose constructor declares no state
    field does not get `duplicate_class_field`, whatever other elements it has: with the three theorems
    above, a class with a getter and a setter, with a getter or setter followed by a method, with a
    static and an instance method of the same name, or with all of them, is accepted
    (state.field.duplicate-member-order, state.field.duplicate-member-accessor-pair). -/
theorem no_conflict (h : ∀ a b, [a, b].Sublist ms → ¬ Excludes a b) (hd : ctorDecls p ms = [])
    (s : Span) : ⟨.es .duplicate_class_field, s⟩ ∉ classErrors p ms sp := by
  rw [dup_class_iff, duplicated_iff']
  rintro ⟨_, ⟨a, b, h1, h2, _⟩ | ⟨n, s, h1, _⟩⟩
  · exact h a b h1 h2
  · rw [hd] at h1; cases h1

/-- The class errors of a class whose elements are only methods, getters and setters are those of the
    pairs that exclude each other. -/
theorem methods_only {a b : Es} (ha : ∃ mk st k ke f s, a = .method mk st k ke f s ∧ mk ≠ .constructor)
    (hb : ∃ mk st k ke f s, b = .method mk st k ke f s ∧ mk ≠ .constructor) (h : ¬ Excludes a b) :
    classErrors p [a, b] sp = [] := by
  obtain ⟨m1, st1, k1, ke1, f1, s1, rfl, h1⟩ := ha
  obtain ⟨m2, st2, k2, ke2, f2, s2, rfl, h2⟩ := hb
  have c : ∀ {mk st k ke f s}, mk ≠ .constructor → ctorOf (.method mk st k ke f s) = none := by
    intro mk st k ke f s h
    unfold ctorOf
    split
    · rename_i h1; cases h1; exact absurd rfl h
    · rfl
  have hd : ctorDecls p [.method m1 st1 k1 ke1 f1 s1, .method m2 st2 k2 ke2 f2 s2] = [] := by
    simp [ctorDecls, c h1, c h2]
  have hs : stateDecls p [.method m1 st1 k1 ke1 f1 s1, .method m2 st2 k2 ke2 f2 s2] = [] := by
    simp [stateDecls, bodyDecls, bodyDecl, hd]
  refine classErrors_nil.mpr ⟨fun d => ?_, Bool.eq_false_iff.mpr fun hx => ?_, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨n, s', h⟩; rw [hs] at h; cases h
  · rcases duplicated_iff'.mp hx with ⟨a, b, h3, h4, _⟩ | ⟨n, s, h3, _⟩
    · have := h3.eq_of_length rfl
      cases this; exact h h4
    · rw [hd] at h3; cases h3
  · rintro ⟨ps, body, _, _, _, _, n, _, _, d, h4, _⟩
    have := mem_ctorDecls.mpr ⟨ps, body, by assumption, h4⟩
    rw [hd] at this; cases this
  · rintro ⟨n, _, _, h3, _⟩; simp at h3

/-- **[state.field.duplicate]**: a class whose elements are two state fields with the same name has
    the error `state_field_duplicate` and no other: not `duplicate_class_field`, which two other
    class fields with the same name have. -/
theorem two_fields {k1 k2 : Key} {v1 v2 : Es} {s1 s2 : Span} {n : String}
    (h1 : k1.fieldName = some n) (h2 : k2.fieldName = some n) (hv1 : isCreation p v1 = true)
    (hv2 : isCreation p v2 = true) :
    classErrors p [.field false k1 [] [v1] s1, .field false k2 [] [v2] s2] sp =
      [⟨.es .state_field_duplicate, s2⟩] := by
  have e1 : bodyDecl p (.field false k1 [] [v1] s1) = some (n, s1) :=
    bodyDecl_iff.mpr ⟨k1, v1, rfl, h1, hv1⟩
  have e2 : bodyDecl p (.field false k2 [] [v2] s2) = some (n, s2) :=
    bodyDecl_iff.mpr ⟨k2, v2, rfl, h2, hv2⟩
  have hd : ctorDecls p [.field false k1 [] [v1] s1, .field false k2 [] [v2] s2] = [] := rfl
  have hs : stateDecls p [.field false k1 [] [v1] s1, .field false k2 [] [v2] s2] =
      [(n, s1), (n, s2)] := by
    simp [stateDecls, bodyDecls, e1, e2, hd]
  have hdup : duplicated p [.field false k1 [] [v1] s1, .field false k2 [] [v2] s2] = false := by
    refine Bool.eq_false_iff.mpr fun hx => ?_
    rcases duplicated_iff'.mp hx with ⟨a, b, h3, _, h4⟩ | ⟨n, s, h3, _⟩
    · have := h3.eq_of_length rfl
      cases this; exact h4 ⟨by simp [IsState, e1], by simp [IsState, e2]⟩
    · rw [hd] at h3; cases h3
  simp [classErrors, hs, hdup, repeated]

/-! ## Predeclared fields -/

/-- **[state.field.predeclared].** A class field without an initializer changes nothing when no other
    element of the class body has its name, whether or not the constructor declares a state field with
    this name: the class has the same errors with and without it. -/
theorem predeclared {k : Key} {n : String} {s : Span} {pre post : List Es}
    (hk : k.fieldName = some n) (h : ∀ m ∈ pre ++ post, ∀ κ, entry m ≠ some (n, κ)) :
    classErrors p (pre ++ .field false k [] [] s :: post) sp = classErrors p (pre ++ post) sp := by
  have h2 : bodyDecl p (.field false k [] [] s) = none := fieldDecl_none (.inr (.inr rfl))
  have he : entry (.field false k [] [] s) = some (n, "field") := entry_field hk
  have e1 : duplicated p (pre ++ .field false k [] [] s :: post) = duplicated p (pre ++ post) := by
    rw [Bool.eq_iff_iff, duplicated_iff, duplicated_iff]
    have l : ∀ a ∈ pre ++ post, Fine p a (.field false k [] [] s) := fun a ha =>
      .inr fun x y hx hy hxy => by
        rw [he] at hy; cases hy
        obtain ⟨x1, x2⟩ := x
        simp only at hxy; subst hxy
        exact absurd hx (h a ha x2)
    have r : ∀ b ∈ pre ++ post, Fine p (.field false k [] [] s) b := fun b hb =>
      .inr fun x y hx hy hxy => by
        rw [he] at hx; cases hx
        obtain ⟨y1, y2⟩ := y
        simp only at hxy; subst hxy
        exact absurd hy (h b hb y2)
    refine or_congr (not_congr ?_) ?_
    · simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons]
      constructor
      · rintro ⟨a, ⟨_, b⟩, c⟩; exact ⟨a, b, fun x hx y hy => c x hx y (.inr hy)⟩
      · rintro ⟨a, b, c⟩
        refine ⟨a, ⟨fun y hy => r y (List.mem_append_right _ hy), b⟩, ?_⟩
        rintro x hx y (rfl | hy)
        · exact l x (List.mem_append_left _ hx)
        · exact c x hx y hy
    · rw [ctorDecls_insert rfl, bodyDecls_insert h2]
      refine exists_congr fun m => exists_congr fun t => and_congr_right fun _ =>
        and_congr_right fun _ => ?_
      constructor
      · rintro ⟨x, hx, κ, h3, h4⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨x, List.mem_append_left _ hx, κ, h3, h4⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · rw [he] at h3; cases h3; exact absurd rfl h4
          · exact ⟨x, List.mem_append_right _ hx, κ, h3, h4⟩
      · rintro ⟨x, hx, κ, h3, h4⟩
        refine ⟨x, ?_, κ, h3, h4⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  have e2 : earlyFields p (pre ++ .field false k [] [] s :: post) = earlyFields p (pre ++ post) := by
    have : literalField (.field false k [] [] s) = none := by cases k <;> rfl
    simp only [earlyFields, stateDecls_insert h2 (F := .field false k [] [] s) rfl, List.filterMap_append, List.filterMap_cons, this]
  have h3 : ctorOf (.field false k [] [] s) = none := rfl
  simp only [classErrors, e1, e2, stateDecls_insert h2 h3, earlyAssigns_insert h3]

/-- **[state.field.predeclared]**, the own properties: a class field without an initializer and with
    the name of a state field declared in the constructor creates no own property: a new instance has
    the same own properties as without the field, whatever the other elements of the class are. -/
theorem predeclared_no_own {k : Key} {n : String} {s d : Span} {pre post : List Es}
    (hk : k.fieldName = some n) (h : (n, d) ∈ ctorDecls p (pre ++ post)) :
    ownKeys p (pre ++ .field false k [] [] s :: post) = ownKeys p (pre ++ post) := by
  have h2 : bodyDecl p (.field false k [] [] s) = none := fieldDecl_none (.inr (.inr rfl))
  have hc : ((ctorDecls p (pre ++ post)).map (·.1)).contains n = true :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, h, rfl⟩)
  have h3 : ownField p ((ctorDecls p (pre ++ post)).map (·.1)) (.field false k [] [] s) = none := by
    cases k <;> simp only [Key.fieldName, Option.some.injEq, reduceCtorEq] at hk <;>
      first
      | rfl
      | (subst hk; simp only [ownField, List.isEmpty_nil, hc, Bool.and_self, Bool.or_true, ite_true])
  have h4 : protoMember (.field false k [] [] s) = none := rfl
  have h5 : ctorOf (.field false k [] [] s) = none := rfl
  simp only [ownKeys, ctorDecls_insert h5, stateDecls_insert h2 (F := .field false k [] [] s) rfl, List.filterMap_append,
    List.filterMap_cons, h3, h4, h5]

/-- **[state.field.predeclared]**, the state field is not hidden: in every accepted class, a state
    field declared in the constructor is what `instance.n` reads, with or without a predeclared field:
    no own property of the instance has its name, unless a computed class field defines one. -/
theorem accepted_reads_state (h : classErrors p ms sp = []) {n : String} {d : Span}
    (hd : (n, d) ∈ ctorDecls p ms)
    (hk : ∀ k ke v s, .field false k ke v s ∈ ms → k.fieldName = some n → ke = []) :
    n ∉ ownKeys p ms ∧ readOf p ms n = .state := by
  have hs : (n, d) ∈ stateDecls p ms := List.mem_append_right _ hd
  have hc : ((stateDecls p ms).map (·.1)).contains n = true :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, hs, rfl⟩)
  have hn : n ∉ ownKeys p ms := by
    simp only [ownKeys, List.mem_eraseDups, List.mem_append, List.mem_filter]
    rintro (h1 | ⟨_, h1⟩)
    · obtain ⟨m, hm, h1⟩ := List.mem_filterMap.mp h1
      have key : ∃ k ke v s, m = .field false k ke v s ∧ k.fieldName = some n ∧
          (bodyDecl p m).isSome = false ∧
          (ke.isEmpty && v.isEmpty && ((ctorDecls p ms).map (·.1)).contains n) = false := by
        unfold ownField at h1
        split at h1
        · split at h1
          · cases h1
          · cases h1
          · split at h1
            · cases h1
            · rename_i h2; cases h1
              simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h2
              exact ⟨_, _, _, _, rfl, rfl, h2⟩
          · split at h1
            · cases h1
            · rename_i h2; cases h1
              simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h2
              exact ⟨_, _, _, _, rfl, rfl, h2⟩
        · cases h1
      obtain ⟨k, ke, v, s, rfl, h2, h3, h4⟩ := key
      obtain rfl := hk k ke v s hm h2
      match v, h4 with
      | [], h4 =>
        rw [List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, hd, rfl⟩)] at h4
        cases h4
      | x :: v, _ =>
        have h5 := conflict_of_occupies (mem_stateDecls.mp hs) hm (.field x v s h2)
          (by simp [IsState, h3])
        rw [(classErrors_nil.mp h).2.1] at h5
        cases h5
    · simp only [List.contains_eq_mem, List.mem_append, Bool.not_eq_true',
        decide_eq_false_iff_not, not_or] at h1
      exact h1.1 (List.mem_map.mpr ⟨_, hs, rfl⟩)
  refine ⟨hn, ?_⟩
  unfold readOf
  rw [ite_eq_right (fun h => hn (List.contains_iff_mem.mp h)), ite_eq_left hc]

/-- A program that is not in runes mode gets none of the three errors
    (sec-state-fields-duplicate-members: "In runes mode"). -/
theorem legacy_none (hok : check opt p = .ok ds) (h : runesMode opt p = false) {c : ECode}
    (hc : ClassCode c) (s : Span) : ⟨.es c, s⟩ ∉ ds := by
  intro hd
  rw [((program_iff hok hc).mp hd).1] at h
  cases h

end SvelteStatic.Pkg04State04
