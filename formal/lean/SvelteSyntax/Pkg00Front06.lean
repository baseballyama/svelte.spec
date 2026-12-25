/-
  Annex D.4 (SvelteSyntax), work package 00-front-06: what `@SnippetParameters` and `@LexicalDeclaration` parse
  (sec-externalsnippetparameters step 4, sec-externallexicaldeclaration step 3), as algorithms on code points.

  In the work packages 10-template-tags-01 and 00-front-05 the results of the ECMAScript parser for a parameter list and
  for a statement are given as a table (`Parser`). Here they are computed: the parameters of an arrow function
  (`params`), with default values, destructuring patterns, a rest parameter and type annotations, and a `let` or `const`
  declaration (`declarators`, `ended`) or an expression statement, with automatic semicolon insertion. What is left to
  ECMA-262 and to TypeScript is `Parts`: names, an *AssignmentExpression* by its tokens, a type annotation, a type parameter
  list, and the early errors. It is a parameter of the model, never an axiom.

  `Params`, `Declarators` and `Ended` are the relational forms of the algorithms, with the theorems that the two agree.
-/
import SvelteSyntax.Pkg00Front05Goal

namespace SvelteSyntax.Pkg00Front06

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
open SvelteSyntax.Pkg10TemplateTags01 (Parser Statement)
open SvelteSyntax.Pkg00Front05 (Automaton Ecma Tok Lex Bind bind Run Outcome Parsed parse parse_iff tok tok_iff tok_le tokIs
  tokIs_iff tokIs_le leaf leaf_lt Dots isLineEnd weight rank bind_sound assign assign_iff lt_of_get)

/-- What the parser finds in a list of tokens that are a *ModuleItemList* (ECMA-262 16.2.1): the names that the
    module declares, the local names that its `export { x }` clauses mention, and whether it has an early error other than
    the one for a name that is exported and not declared (sec-externalprogram step 2). -/
structure Items where
  declared : List (List Nat)
  exported : List (List Nat)
  error : Bool
deriving Repr, DecidableEq

/-- **What the external nonterminals take from ECMA-262 and TypeScript**, for one goal symbol and one [TS]
    (sec-external-nonterminals-ecmascript-parser). `T` is the text that is parsed.

    * `assignment`, `bindingIdentifier`, `propertyName`: as in `Ecma`;
    * `annotation T k`: the end of the `?` or `!` and of the type annotation `: Type` that begin at `k`;
    * `typeParameters T a b`: whether the text from `a` to `b` is a TypeScript type parameter list;
    * `parametersError T a b`, `declarationError T a b`: whether the parameter list or the declaration from `a` to
      `b` has an early error (a name bound twice, for example);
    * `otherStatement T i`: whether a statement that is neither an expression statement nor a `let` or `const`
      declaration is at `i`: a type alias, a `const enum`, or a labelled statement;
    * `failure T i`: where the parser stops in a text that is no statement;
    * `moduleToken T toks k`: the token at `k` after the tokens `toks`, where neither a string, a template, a brace nor
      `#!` begins;
    * `moduleItems T toks`: what the tokens are, if they are a *ModuleItemList*. -/
structure Parts where
  assignment : Automaton
  bindingIdentifier : Array Nat → Nat → Option Nat
  propertyName : Array Nat → Nat → Option Nat
  annotation : Array Nat → Nat → Option Nat
  typeParameters : Array Nat → Nat → Nat → Bool
  parametersError : Array Nat → Nat → Nat → Bool
  declarationError : Array Nat → Nat → Nat → Bool
  otherStatement : Array Nat → Nat → Bool
  failure : Array Nat → Nat → Nat
  moduleToken : Array Nat → List Tok → Nat → Lex
  moduleItems : Array Nat → List Tok → Option Items

/-- The parts that *BindingPattern* uses, as the `Ecma` of the work package 00-front-05. -/
def Parts.base (P : Parts) : Ecma where
  assignment := P.assignment
  bindingIdentifier := P.bindingIdentifier
  propertyName := P.propertyName
  parser _ := ⟨fun _ => .other, fun _ _ => false, fun _ => none⟩
  program _ _ _ := false

variable {P : Parts} {T : Array Nat} {i j k q e f r n s d : Nat} {c : Bool} {m : Pkg00Front05.Node}

/-- `bind` with enough fuel. -/
def bindAt (E : Ecma) (T : Array Nat) (φ : Pkg00Front05.Phase) (k : Nat) : Option Nat := bind E T (8 * (T.size + 2)) φ k

theorem bindAt_iff {E : Ecma} {φ : Pkg00Front05.Phase} (hk : k ≤ T.size) : bindAt E T φ k = some e ↔ Bind E T φ k e := by
  constructor
  · exact bind_sound _ _ _ _
  · intro h
    refine h.complete hk _ ?_
    unfold weight
    have : rank φ ≤ 4 := by cases φ <;> decide
    omega

theorem tok_size (h : tok T k = some q) (hk : k ≤ T.size) : q ≤ T.size := by
  obtain ⟨_, h⟩ := tok_iff.mp h; exact h.size hk

/-- The end of a type annotation after `k`, or `k` when there is none. -/
def annotated (P : Parts) (T : Array Nat) (k : Nat) : Nat :=
  match tok T k with
  | some q => (leaf T P.annotation q).getD k
  | none => k

theorem annotated_bounds (hk : k ≤ T.size) : k ≤ annotated P T k ∧ annotated P T k ≤ T.size := by
  unfold annotated
  cases h : tok T k with
  | none => exact ⟨Nat.le_refl _, hk⟩
  | some q =>
    simp only
    cases h' : leaf T P.annotation q with
    | none => exact ⟨Nat.le_refl _, hk⟩
    | some e =>
      have := leaf_lt h'; have := tok_le h
      simp only [Option.getD_some]; omega

/-! ## The parameters of an arrow function -/

/-- **One parameter** at `k` (ECMA-262 15.1, *BindingElement*): a name or a destructuring pattern, with a type annotation if
    there is one, and its default value if there is one; `e` is where the next token is looked for. -/
inductive Param (P : Parts) (T : Array Nat) (k e : Nat) : Prop
  | mk {a : Nat} : Bind P.base T .target k a → Bind P.base T .initial (annotated P T a) e → Param P T k e

/-- **The parameters of an arrow function** (sec-externalsnippetparameters step 4, ECMA-262 15.1 and 15.3), from `k`,
    after the `(` or a `,`, up to the end of the token `)`. -/
inductive Params (P : Parts) (T : Array Nat) : Nat → Nat → Prop
  /-- the end of the list, also after a `,` -/
  | close {k q : Nat} : tokIs T k 41 = some q → Params P T k (q + 1)
  /-- a rest parameter: a name or a pattern, which nothing follows -/
  | rest {k q a s : Nat} : tok T k = some q → Dots T q → Bind P.base T .target (q + 3) a →
      tokIs T (annotated P T a) 41 = some s → Params P T k (s + 1)
  | param {k q a s e : Nat} : tok T k = some q → T[q]? ≠ some 41 → ¬ Dots T q → Param P T q a → tokIs T a 44 = some s →
      Params P T (s + 1) e → Params P T k e
  | last {k q a s : Nat} : tok T k = some q → T[q]? ≠ some 41 → ¬ Dots T q → Param P T q a → tokIs T a 41 = some s →
      Params P T k (s + 1)

/-- The parser of one parameter. -/
def param (P : Parts) (T : Array Nat) (k : Nat) : Option Nat :=
  (bindAt P.base T .target k).bind fun a => bindAt P.base T .initial (annotated P T a)

/-- **The parser of the parameters of an arrow function** (sec-externalsnippetparameters step 4). -/
def params (P : Parts) (T : Array Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, k =>
    match tok T k with
    | none => none
    | some q =>
      if T[q]? = some 41 then some (q + 1)
      else if Dots T q then
        match bindAt P.base T .target (q + 3) with
        | none => none
        | some a => (tokIs T (annotated P T a) 41).map (· + 1)
      else match param P T q with
        | none => none
        | some a => match tok T a with
          | none => none
          | some s => if T[s]? = some 44 then params P T n (s + 1) else if T[s]? = some 41 then some (s + 1) else none

theorem Param.bounds (h : Param P T k e) (hk : k ≤ T.size) : k < e ∧ e ≤ T.size := by
  obtain ⟨h1, h2⟩ := h
  have h3 := h1.bounds hk
  have h4 := annotated_bounds (P := P) h3.2.1
  have h5 := h2.bounds h4.2
  have := h3.2.2 (by simp)
  omega

theorem param_iff (hk : k ≤ T.size) : param P T k = some e ↔ Param P T k e := by
  unfold param
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a, h1, h2⟩
    have h1 := (bindAt_iff hk).mp h1
    exact ⟨h1, (bindAt_iff (annotated_bounds (h1.bounds hk).2.1).2).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, (bindAt_iff hk).mpr h1, (bindAt_iff (annotated_bounds (h1.bounds hk).2.1).2).mpr h2⟩

theorem dots_lt (h : Dots T q) : q + 3 ≤ T.size := by have := lt_of_get h.2.2; omega

/-- **The parser reads exactly the parameter lists.** -/
theorem params_iff : ∀ (n k : Nat), k ≤ T.size → T.size - k < n → (params P T n k = some e ↔ Params P T k e) := by
  intro n
  induction n with
  | zero => intro k _ h; omega
  | succ n ih =>
    intro k hk hn
    cases ht : tok T k with
    | none =>
      simp only [params, ht, reduceCtorEq, false_iff]
      intro h
      cases h with
      | close h => rw [(tokIs_iff.mp h).1] at ht; cases ht
      | rest h | param h | last h => rw [h] at ht; cases ht
    | some q =>
      have hq := tok_size ht hk
      have hkq := tok_le ht
      have same : ∀ {q'}, tok T k = some q' → q' = q := fun h => by rw [ht] at h; exact (Option.some.inj h).symm
      simp only [params, ht]
      by_cases h41 : T[q]? = some 41
      · rw [ite_eq_left h41]
        simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact .close (tokIs_iff.mpr ⟨ht, h41⟩)
        · intro h
          cases h with
          | close h => rw [same (tokIs_iff.mp h).1]
          | rest h h' => cases same h; have := h'.1; rw [h41] at this; cases this
          | param h h' | last h h' => cases same h; exact absurd h41 h'
      · rw [ite_eq_right h41]
        by_cases hd : Dots T q
        · rw [ite_eq_left hd]
          have h3 := dots_lt hd
          constructor
          · intro h
            cases hb : bindAt P.base T .target (q + 3) with
            | none => rw [hb] at h; cases h
            | some a =>
              rw [hb] at h
              obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
              exact .rest ht hd ((bindAt_iff h3).mp hb) hs
          · intro h
            cases h with
            | close h => obtain ⟨h, h'⟩ := tokIs_iff.mp h; cases same h; exact absurd h' h41
            | rest h _ h1 h2 => cases same h; rw [(bindAt_iff h3).mpr h1]; simp [h2]
            | param h _ h' | last h _ h' => cases same h; exact absurd hd h'
        · rw [ite_eq_right hd]
          constructor
          · intro h
            cases hb : param P T q with
            | none => rw [hb] at h; cases h
            | some a =>
              rw [hb] at h
              have hp := (param_iff hq).mp hb
              have hpb := hp.bounds hq
              cases hs : tok T a with
              | none => simp only [hs] at h; cases h
              | some s =>
                simp only [hs] at h
                have := tok_le hs
                split at h
                · rename_i h44
                  have := lt_of_get h44
                  exact .param ht h41 hd hp (tokIs_iff.mpr ⟨hs, h44⟩) ((ih _ (by omega) (by omega)).mp h)
                · split at h
                  · rename_i h' ; cases h; exact .last ht h41 hd hp (tokIs_iff.mpr ⟨hs, h'⟩)
                  · cases h
          · intro h
            cases h with
            | close h => obtain ⟨h, h'⟩ := tokIs_iff.mp h; cases same h; exact absurd h' h41
            | rest h h' => cases same h; exact absurd h' hd
            | param h _ _ hp hs h' =>
              cases same h
              have hpb := hp.bounds hq
              obtain ⟨hs, h44⟩ := tokIs_iff.mp hs
              have := tok_le hs; have := lt_of_get h44
              rw [(param_iff hq).mpr hp]; simp only [hs]
              rw [ite_eq_left h44]; exact (ih _ (by omega) (by omega)).mpr h'
            | last h _ _ hp hs =>
              cases same h
              obtain ⟨hs, h41'⟩ := tokIs_iff.mp hs
              rw [(param_iff hq).mpr hp]; simp only [hs, h41']; simp

theorem Params.bounds (h : Params P T k e) (hk : k ≤ T.size) : k < e ∧ e ≤ T.size := by
  induction h with
  | close h => have := tokIs_le h; omega
  | rest h1 h2 h3 h4 =>
    have h5 := dots_lt h2
    have := tok_le h1; have h6 := h3.bounds h5
    have := annotated_bounds (P := P) h6.2.1
    have := tokIs_le h4; omega
  | param h1 _ _ h2 h3 _ ih =>
    have := tok_le h1; have := h2.bounds (tok_size h1 hk); have := tokIs_le h3; have := ih (by omega); omega
  | last h1 _ _ h2 h3 =>
    have := tok_le h1; have := h2.bounds (tok_size h1 hk); have := tokIs_le h3; omega

/-! ## The end of a statement -/

/-- A line terminator stands between the end of a token and the next one (ECMA-262 12.10). -/
def LineBreak (T : Array Nat) (e n : Nat) : Prop := ∃ l c, e ≤ l ∧ l < n ∧ T[l]? = some c ∧ isLineEnd c = true

def lineBreak (T : Array Nat) (e n : Nat) : Bool :=
  (List.range n).any fun l => decide (e ≤ l) && match T[l]? with | some c => isLineEnd c | none => false

theorem lineBreak_iff : lineBreak T e n = true ↔ LineBreak T e n := by
  unfold lineBreak LineBreak
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    cases h : T[l]? with
    | none => rw [h] at h3; cases h3
    | some c => rw [h] at h3; exact ⟨l, c, h2, h1, h, h3⟩
  · rintro ⟨l, c, h1, h2, h3, h4⟩
    exact ⟨l, h2, h1, by rw [h3]; exact h4⟩

/-- **The end `d` of a statement** (sec-externallexicaldeclaration step 5) whose last token ends at `e`, when the next
    token is at `n`: after the `;`, or, by automatic semicolon insertion, at `e`: before `}`, at the end of the
    text, and where a line terminator precedes the next token (ECMA-262 12.10.1). -/
inductive Ended (T : Array Nat) (e n : Nat) : Nat → Prop
  | semicolon : T[n]? = some 59 → Ended T e n (n + 1)
  | inserted : T[n]? ≠ some 59 → T[n]? = some 125 ∨ T.size ≤ n ∨ LineBreak T e n → Ended T e n e

def ended (T : Array Nat) (e n : Nat) : Option Nat :=
  if T[n]? = some 59 then some (n + 1)
  else if T[n]? = some 125 ∨ T.size ≤ n ∨ lineBreak T e n = true then some e else none

theorem ended_iff : ended T e n = some d ↔ Ended T e n d := by
  unfold ended
  by_cases h : T[n]? = some 59
  · rw [ite_eq_left h]
    simp only [Option.some.injEq]
    exact ⟨by rintro rfl; exact .semicolon h, fun h' => by cases h' with | semicolon => rfl | inserted h' => exact absurd h h'⟩
  · rw [ite_eq_right h]
    constructor
    · intro h'
      split at h'
      · rename_i h''; cases h'; exact .inserted h (h''.imp_right (.imp_right lineBreak_iff.mp))
      · cases h'
    · intro h'
      cases h' with
      | semicolon h' => exact absurd h' h
      | inserted _ h' => rw [ite_eq_left (h'.imp_right (.imp_right lineBreak_iff.mpr))]

/-! ## Declarations -/

/-- **One declarator** of a `let` or (`c`) `const` declaration (ECMA-262 14.3.1): a name or a destructuring pattern, with a type
    annotation if there is one, and an initializer, which a `const` declaration and a destructuring pattern
    require. `e` is the end of its last token and `n` the next token. -/
inductive Declarator (P : Parts) (T : Array Nat) (c : Bool) (k : Nat) : Nat → Nat → Prop
  | init {a q f n : Nat} {m : Pkg00Front05.Node} : Bind P.base T .target k a → tokIs T (annotated P T a) 61 = some q →
      Run P.assignment T [] (q + 1) m f n → Declarator P T c k m.stop n
  | plain {s a n : Nat} : c = false → tok T k = some s → ¬ (T[s]? = some 123 ∨ T[s]? = some 91) → Bind P.base T .target k a →
      tok T (annotated P T a) = some n → T[n]? ≠ some 61 → Declarator P T c k (annotated P T a) n

/-- The declarators of a declaration, with `,` between them. -/
inductive Declarators (P : Parts) (T : Array Nat) (c : Bool) : Nat → Nat → Nat → Prop
  | last {k e n : Nat} : Declarator P T c k e n → T[n]? ≠ some 44 → Declarators P T c k e n
  | more {k e n e' n' : Nat} : Declarator P T c k e n → T[n]? = some 44 → Declarators P T c (n + 1) e' n' →
      Declarators P T c k e' n'

def declarator (P : Parts) (T : Array Nat) (c : Bool) (k : Nat) : Option (Nat × Nat) :=
  match bindAt P.base T .target k with
  | none => none
  | some a => match tok T (annotated P T a) with
    | none => none
    | some q =>
      if T[q]? = some 61 then
        match assign P.assignment T (q + 1) with
        | .parsed m _ n => some (m.stop, n)
        | .failed _ => none
      else if c = false ∧ (tok T k).any (fun s => T[s]? ≠ some 123 ∧ T[s]? ≠ some 91) then some (annotated P T a, q) else none

def declarators (P : Parts) (T : Array Nat) (c : Bool) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | n + 1, k =>
    match declarator P T c k with
    | none => none
    | some (e, q) => if T[q]? = some 44 then declarators P T c n (q + 1) else some (e, q)

theorem declarator_iff (hk : k ≤ T.size) : declarator P T c k = some (e, n) ↔ Declarator P T c k e n := by
  unfold declarator
  constructor
  · intro h
    cases hb : bindAt P.base T .target k with
    | none => rw [hb] at h; cases h
    | some a =>
      rw [hb] at h
      simp only at h
      have hb := (bindAt_iff hk).mp hb
      cases hq : tok T (annotated P T a) with
      | none => rw [hq] at h; cases h
      | some q =>
        rw [hq] at h
        simp only at h
        split at h
        · rename_i h61
          split at h
          · rename_i m f n' hr; cases h; exact .init hb (tokIs_iff.mpr ⟨hq, h61⟩) (assign_iff.mp hr)
          · cases h
        · rename_i h61
          split at h
          · rename_i hc
            cases h
            obtain ⟨hc, hs⟩ := hc
            cases hs' : tok T k with
            | none => rw [hs'] at hs; cases hs
            | some s =>
              rw [hs'] at hs
              simp only [Option.any_some, decide_eq_true_eq] at hs
              exact .plain hc hs' (by rintro (h | h); exact hs.1 h; exact hs.2 h) hb hq h61
          · cases h
  · intro h
    cases h with
    | init h1 h2 h3 =>
      obtain ⟨h2, h61⟩ := tokIs_iff.mp h2
      rw [(bindAt_iff hk).mpr h1]
      simp only [h2]
      rw [ite_eq_left h61, assign_iff.mpr h3]
    | plain h1 h2 h3 h4 h5 h6 =>
      rw [(bindAt_iff hk).mpr h4]
      simp only [h5]
      rw [ite_eq_right h6, ite_eq_left]
      refine ⟨h1, ?_⟩
      rw [h2]
      simp only [Option.any_some, decide_eq_true_eq]
      exact ⟨fun h => h3 (.inl h), fun h => h3 (.inr h)⟩

theorem Declarator.bounds (h : Declarator P T c k e n) (hk : k ≤ T.size) : k < e ∧ e ≤ n ∧ n ≤ T.size := by
  cases h with
  | init h1 h2 h3 =>
    have h4 := h1.bounds hk
    have h5 := annotated_bounds (P := P) h4.2.1
    have h6 := tokIs_le h2
    have h7 := h3.bounds (by omega)
    obtain ⟨h8, ⟨c', h9, h10⟩, -⟩ := h3.range
    have := h9.le.1
    omega
  | plain h1 h2 h3 h4 h5 h6 =>
    have h7 := h4.bounds hk
    have := h7.2.2 (by simp)
    have h8 := annotated_bounds (P := P) h7.2.1
    have := tok_le h5; have := tok_size h5 h8.2
    omega

theorem declarators_iff : ∀ (f k : Nat), k ≤ T.size → T.size - k < f →
    (declarators P T c f k = some (e, n) ↔ Declarators P T c k e n) := by
  intro f
  induction f with
  | zero => intro k _ h; omega
  | succ f ih =>
    intro k hk hf
    unfold declarators
    constructor
    · intro h
      cases hd : declarator P T c k with
      | none => rw [hd] at h; cases h
      | some p =>
        obtain ⟨e', q⟩ := p
        rw [hd] at h
        simp only at h
        have hd := (declarator_iff hk).mp hd
        have hb := hd.bounds hk
        split at h
        · rename_i h44
          have := lt_of_get h44
          exact .more hd h44 ((ih _ (by omega) (by omega)).mp h)
        · rename_i h44; cases h; exact .last hd h44
    · intro h
      cases h with
      | last h1 h2 => rw [(declarator_iff hk).mpr h1]; simp only; rw [ite_eq_right h2]
      | more h1 h2 h3 =>
        have hb := h1.bounds hk
        have := lt_of_get h2
        rw [(declarator_iff hk).mpr h1]; simp only; rw [ite_eq_left h2]
        exact (ih _ (by omega) (by omega)).mpr h3

theorem Declarators.bounds (h : Declarators P T c k e n) (hk : k ≤ T.size) : k < e ∧ e ≤ n ∧ n ≤ T.size := by
  induction h with
  | last h _ => exact h.bounds hk
  | more h h' _ ih => have := h.bounds hk; have := lt_of_get h'; have := ih (by omega); omega

/-- The keyword of a declaration at `i`, `const` (`true`) or `let`, and the position after it. -/
def keyword (T : Array Nat) (i : Nat) : Option (Bool × Nat) :=
  if hasAt T i "let" then some (false, i + 3) else if hasAt T i "const" then some (true, i + 5) else none

/-- **The parser of a *StatementListItem*** at `i` (sec-externallexicaldeclaration step 3): a statement of another
    kind, a `let` or `const` declaration, or an expression statement. -/
def statement (P : Parts) (T : Array Nat) (i : Nat) : Statement :=
  if P.otherStatement T i then .other
  else match keyword T i with
    | some (c, k) =>
      match (declarators P T c (T.size + 1) k).bind fun p => ended T p.1 p.2 with
      | some d => if P.declarationError T i d then .fails (P.failure T i) else .declaration d
      | none => .fails (P.failure T i)
    | none =>
      match parse P.assignment T i with
      | .failed p => .fails p
      | .parsed m _ n => if (ended T m.stop n).isSome then .expressionStatement else .fails (P.failure T i)

/-- **A `let` or `const` declaration from `i` to `d`** (sec-externallexicaldeclaration steps 3 to 5): the keyword, the
    declarators, and the end of the statement; the statement is of no other kind and has no early error. -/
structure Declaration (P : Parts) (T : Array Nat) (i d : Nat) : Prop where
  read : ∃ c k e n, keyword T i = some (c, k) ∧ Declarators P T c k e n ∧ Ended T e n d
  noOther : P.otherStatement T i = false
  noError : P.declarationError T i d = false

theorem get_of_hasAt {w : String} (h : hasAt T i w = true) (hw : 0 < w.length) : i + w.length ≤ T.size := by
  have h := (Pkg10TemplateTags01.hasAt_iff _ _ _).mp h
  have hl : (Pkg10TemplateTags01.cps w).length = w.length := by simp [Pkg10TemplateTags01.cps, String.length_toList]
  have := lt_of_get (h (w.length - 1) (by omega))
  omega

theorem keyword_bounds {b : Bool} (h : keyword T i = some (b, k)) : i < k ∧ k ≤ T.size := by
  unfold keyword at h
  split at h
  · rename_i h'; cases h; have := get_of_hasAt h' (by decide); exact ⟨by omega, this⟩
  · split at h
    · rename_i h'; cases h; have := get_of_hasAt h' (by decide); exact ⟨by omega, this⟩
    · cases h

/-- **The statements that are declarations.** -/
theorem declaration_iff : statement P T i = .declaration d ↔ Declaration P T i d := by
  unfold statement
  cases ho : P.otherStatement T i with
  | true => simp only [ite_true, reduceCtorEq, false_iff]; intro h; have := h.noOther; rw [ho] at this; cases this
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases hk : keyword T i with
    | none =>
      simp only
      constructor
      · intro h; split at h
        · cases h
        · split at h <;> cases h
      · rintro ⟨⟨_, _, _, _, h, -⟩, -, -⟩; rw [hk] at h; cases h
    | some p =>
      obtain ⟨b, k⟩ := p
      have hb := keyword_bounds hk
      simp only
      constructor
      · intro h
        split at h
        · rename_i d' hd
          split at h
          · cases h
          · rename_i he
            cases h
            obtain ⟨⟨e, n⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp hd
            exact ⟨⟨b, k, e, n, hk, (declarators_iff _ _ hb.2 (by omega)).mp h1, ended_iff.mp h2⟩, ho, by simpa using he⟩
        · cases h
      · rintro ⟨⟨_, _, e, n, h, h1, h2⟩, -, he⟩
        rw [hk] at h; cases h
        have : ((declarators P T b (T.size + 1) k).bind fun p => ended T p.1 p.2) = some d := by
          rw [(declarators_iff _ _ hb.2 (by omega)).mpr h1]; exact ended_iff.mpr h2
        rw [this]
        simp [he]

theorem Declaration.bounds (h : Declaration P T i d) : i < d ∧ d ≤ T.size := by
  obtain ⟨⟨b, k, e, n, h1, h2, h3⟩, -, -⟩ := h
  have := keyword_bounds h1
  have := h2.bounds this.2
  cases h3 with
  | semicolon h => have := lt_of_get h; omega
  | inserted => omega

end SvelteSyntax.Pkg00Front06
