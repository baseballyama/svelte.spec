/-
  Annex D.4 (SvelteSyntax), work package 00-front-05: *BindingPattern* of ECMA-262 (14.3.3), which
  sec-externalpattern step 3 parses, as a recursive descent parser on code points (`bind`) and as a relation
  (`Bind`), which `bindingPattern_iff` shows to be the same.

  The object and array patterns, their properties, elements, default values, elisions and rest elements are
  defined here. Three things inside them are read by the ECMAScript parser and are parameters: a
  *BindingIdentifier*, a *LiteralPropertyName*, and an *AssignmentExpression* (`Run`).
-/
import SvelteSyntax.Pkg00Front05

namespace SvelteSyntax.Pkg00Front05

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg10TemplateTags01 (Parser)

/-- **The ECMAScript parser for one goal symbol and one [TS]** (sec-external-nonterminals-ecmascript-parser): what
    the external nonterminals take from it.

    * `assignment`: *AssignmentExpression*;
    * `bindingIdentifier`, `propertyName`: the ends of a *BindingIdentifier* and of a *LiteralPropertyName* at a
      position;
    * `parser`: statements, type parameter lists and formal parameters;
    * `program t i k`: whether the text of `t` from `i` to `k` is a *Module* or a *Script*
      (sec-externalprogram step 2). -/
structure Ecma where
  assignment : Automaton
  bindingIdentifier : Array Nat → Nat → Option Nat
  propertyName : Array Nat → Nat → Option Nat
  parser : Array Nat → Parser
  program : Array Nat → Nat → Nat → Bool

variable {E : Ecma} {S T : Array Nat} {i j k q e f r n m s p : Nat} {c : Option Nat}

/-- The end of a leaf of a pattern: an answer of the parser that goes forward and stays in the text. -/
def leaf (T : Array Nat) (f : Array Nat → Nat → Option Nat) (q : Nat) : Option Nat :=
  match f T q with
  | some e => if q < e ∧ e ≤ T.size then some e else none
  | none => none

theorem leaf_lt {f : Array Nat → Nat → Option Nat} (h : leaf T f q = some e) : q < e ∧ e ≤ T.size := by
  unfold leaf at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- The next token after `k`, if it is the code point `d`. -/
def tokIs (T : Array Nat) (k d : Nat) : Option Nat :=
  match tok T k with
  | some q => if T[q]? = some d then some q else none
  | none => none

theorem tokIs_iff {d : Nat} : tokIs T k d = some q ↔ tok T k = some q ∧ T[q]? = some d := by
  unfold tokIs
  cases tok T k with
  | none => simp
  | some q' =>
    simp only [Option.some.injEq]
    split
    · rename_i h; simp only [Option.some.injEq]; exact ⟨by rintro rfl; exact ⟨rfl, h⟩, fun h => h.1⟩
    · rename_i h; simp only [reduceCtorEq, false_iff]; rintro ⟨rfl, h'⟩; exact h h'

/-- `...` at `q`. -/
def Dots (T : Array Nat) (q : Nat) : Prop := T[q]? = some 46 ∧ T[q + 1]? = some 46 ∧ T[q + 2]? = some 46

instance : Decidable (Dots T q) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The position after an *AssignmentExpression* at `i`: that of the next token. -/
def afterAssign (A : Automaton) (T : Array Nat) (i : Nat) : Option Nat :=
  match assign A T i with
  | .parsed _ _ r => some r
  | .failed _ => none

theorem afterAssign_iff {A : Automaton} : afterAssign A T i = some r ↔ ∃ m f, Run A T [] i m f r := by
  unfold afterAssign
  cases h : assign A T i with
  | failed p =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨m, f, h'⟩
    rw [assign_iff.mpr h'] at h; cases h
  | parsed m f r' =>
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨m, f, assign_iff.mp h⟩
    · rintro ⟨m', f', h'⟩; rw [assign_iff.mpr h'] at h; cases h; rfl

/-- What is read (ECMA-262 14.3.3): a *BindingPattern*; the target of an element, which is a
    *BindingIdentifier* or a nested pattern; a *BindingElement*; its *Initializer*, if there is one; a *BindingProperty*; the rest of
    an *ObjectBindingPattern* after `{` or `,`; the rest of an *ArrayBindingPattern* after `[` or `,`. -/
inductive Phase where
  | pattern | target | element | initial | property | props | elems
deriving DecidableEq, Repr

/-- **The parser of *BindingPattern*** (sec-externalpattern step 3): the end of what is read at a position. -/
def bind (E : Ecma) (T : Array Nat) : Nat → Phase → Nat → Option Nat
  | 0, _, _ => none
  | n + 1, .pattern, i =>
    if T[i]? = some 123 then bind E T n .props (i + 1)
    else if T[i]? = some 91 then bind E T n .elems (i + 1) else none
  | n + 1, .target, k =>
    match tok T k with
    | none => none
    | some q => if T[q]? = some 123 ∨ T[q]? = some 91 then bind E T n .pattern q else leaf T E.bindingIdentifier q
  | n + 1, .element, k =>
    match bind E T n .target k with
    | some e => bind E T n .initial e
    | none => none
  | _ + 1, .initial, e =>
    match tok T e with
    | none => none
    | some q => if T[q]? = some 61 then afterAssign E.assignment T (q + 1) else some e
  | n + 1, .property, q =>
    if T[q]? = some 91 then
      match afterAssign E.assignment T (q + 1) with
      | none => none
      | some s => if T[s]? = some 93 then
          match tokIs T (s + 1) 58 with
          | some c => bind E T n .element (c + 1)
          | none => none
        else none
    else match (leaf T E.propertyName q).bind (tokIs T · 58) with
      | some c => bind E T n .element (c + 1)
      | none => match leaf T E.bindingIdentifier q with
        | some e => bind E T n .initial e
        | none => none
  | n + 1, .props, k =>
    match tok T k with
    | none => none
    | some q =>
      if T[q]? = some 125 then some (q + 1)
      else if Dots T q then
        match tok T (q + 3) with
        | none => none
        | some r => match leaf T E.bindingIdentifier r with
          | none => none
          | some e => (tokIs T e 125).map (· + 1)
      else match bind E T n .property q with
        | none => none
        | some m => match tok T m with
          | none => none
          | some s => if T[s]? = some 44 then bind E T n .props (s + 1) else if T[s]? = some 125 then some (s + 1) else none
  | n + 1, .elems, k =>
    match tok T k with
    | none => none
    | some q =>
      if T[q]? = some 93 then some (q + 1)
      else if T[q]? = some 44 then bind E T n .elems (q + 1)
      else if Dots T q then
        match bind E T n .target (q + 3) with
        | none => none
        | some e => (tokIs T e 93).map (· + 1)
      else match bind E T n .element q with
        | none => none
        | some m => match tok T m with
          | none => none
          | some s => if T[s]? = some 44 then bind E T n .elems (s + 1) else if T[s]? = some 93 then some (s + 1) else none

/-- **The grammar of *BindingPattern*** (ECMA-262 14.3.3), where `tok` skips the white space and the comments between tokens:
    `Bind E T φ k e` when `φ` is read from `k` to `e`. -/
inductive Bind (E : Ecma) (T : Array Nat) : Phase → Nat → Nat → Prop
  /-- *ObjectBindingPattern* -/
  | object {i e : Nat} : T[i]? = some 123 → Bind E T .props (i + 1) e → Bind E T .pattern i e
  /-- *ArrayBindingPattern* -/
  | array {i e : Nat} : T[i]? = some 91 → Bind E T .elems (i + 1) e → Bind E T .pattern i e
  /-- a nested pattern as a target -/
  | nested {k q e : Nat} : tok T k = some q → T[q]? = some 123 ∨ T[q]? = some 91 → Bind E T .pattern q e → Bind E T .target k e
  /-- a *BindingIdentifier* as a target -/
  | name {k q e : Nat} : tok T k = some q → ¬ (T[q]? = some 123 ∨ T[q]? = some 91) → leaf T E.bindingIdentifier q = some e →
      Bind E T .target k e
  | element {k e e' : Nat} : Bind E T .target k e → Bind E T .initial e e' → Bind E T .element k e'
  /-- no *Initializer* -/
  | noInit {e q : Nat} : tok T e = some q → T[q]? ≠ some 61 → Bind E T .initial e e
  /-- an *Initializer*, `=` and an *AssignmentExpression*: the default value -/
  | init {e q r f : Nat} {m : Node} : tok T e = some q → T[q]? = some 61 → Run E.assignment T [] (q + 1) m f r →
      Bind E T .initial e r
  /-- `[key]: element` -/
  | computed {q s c e f : Nat} {m : Node} : T[q]? = some 91 → Run E.assignment T [] (q + 1) m f s → T[s]? = some 93 →
      tokIs T (s + 1) 58 = some c → Bind E T .element (c + 1) e → Bind E T .property q e
  /-- `key: element` -/
  | named {q a c e : Nat} : T[q]? ≠ some 91 → leaf T E.propertyName q = some a → tokIs T a 58 = some c →
      Bind E T .element (c + 1) e → Bind E T .property q e
  /-- *SingleNameBinding* -/
  | short {q e e' : Nat} : T[q]? ≠ some 91 → (leaf T E.propertyName q).bind (tokIs T · 58) = none →
      leaf T E.bindingIdentifier q = some e → Bind E T .initial e e' → Bind E T .property q e'
  | closeProps {k q : Nat} : tokIs T k 125 = some q → Bind E T .props k (q + 1)
  /-- *BindingRestProperty* -/
  | restProp {k q r e s : Nat} : tok T k = some q → Dots T q → tok T (q + 3) = some r → leaf T E.bindingIdentifier r = some e →
      tokIs T e 125 = some s → Bind E T .props k (s + 1)
  | prop {k q m s e : Nat} : tok T k = some q → T[q]? ≠ some 125 → ¬ Dots T q → Bind E T .property q m → tokIs T m 44 = some s →
      Bind E T .props (s + 1) e → Bind E T .props k e
  | lastProp {k q m s : Nat} : tok T k = some q → T[q]? ≠ some 125 → ¬ Dots T q → Bind E T .property q m → tokIs T m 125 = some s →
      Bind E T .props k (s + 1)
  | closeElems {k q : Nat} : tokIs T k 93 = some q → Bind E T .elems k (q + 1)
  /-- an elision -/
  | hole {k q e : Nat} : tokIs T k 44 = some q → Bind E T .elems (q + 1) e → Bind E T .elems k e
  /-- *BindingRestElement*: a name or a nested pattern -/
  | restElem {k q e s : Nat} : tok T k = some q → Dots T q → Bind E T .target (q + 3) e → tokIs T e 93 = some s →
      Bind E T .elems k (s + 1)
  | elem {k q m s e : Nat} : tok T k = some q → T[q]? ≠ some 93 → T[q]? ≠ some 44 → ¬ Dots T q → Bind E T .element q m →
      tokIs T m 44 = some s → Bind E T .elems (s + 1) e → Bind E T .elems k e
  | lastElem {k q m s : Nat} : tok T k = some q → T[q]? ≠ some 93 → T[q]? ≠ some 44 → ¬ Dots T q → Bind E T .element q m →
      tokIs T m 93 = some s → Bind E T .elems k (s + 1)

theorem bind_sound : ∀ (n : Nat) (φ : Phase) (k e : Nat), bind E T n φ k = some e → Bind E T φ k e := by
  intro n
  induction n with
  | zero => intro φ k e h; unfold bind at h; cases h
  | succ n ih =>
    intro φ k e h
    cases φ with
    | pattern =>
      simp only [bind] at h
      split at h
      · exact .object ‹_› (ih _ _ _ h)
      · split at h
        · exact .array ‹_› (ih _ _ _ h)
        · cases h
    | target =>
      simp only [bind] at h
      split at h
      · cases h
      · split at h
        · exact .nested ‹_› ‹_› (ih _ _ _ h)
        · exact .name ‹_› ‹_› h
    | element =>
      simp only [bind] at h
      split at h
      · exact .element (ih _ _ _ ‹_›) (ih _ _ _ h)
      · cases h
    | initial =>
      simp only [bind] at h
      split at h
      · cases h
      · split at h
        · obtain ⟨m, f, h'⟩ := afterAssign_iff.mp h; exact .init ‹_› ‹_› h'
        · cases h; exact .noInit ‹_› ‹_›
    | property =>
      simp only [bind] at h
      split at h
      · split at h
        · cases h
        · rename_i ha
          obtain ⟨m, f, ha⟩ := afterAssign_iff.mp ha
          split at h
          · split at h
            · exact .computed ‹_› ha ‹_› ‹_› (ih _ _ _ h)
            · cases h
          · cases h
      · split at h
        · rename_i hc
          obtain ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.mp hc
          exact .named ‹_› h1 h2 (ih _ _ _ h)
        · split at h
          · exact .short ‹_› ‹_› ‹_› (ih _ _ _ h)
          · cases h
    | props =>
      simp only [bind] at h
      split at h
      · cases h
      · split at h
        · cases h; exact .closeProps (tokIs_iff.mpr ⟨‹_›, ‹_›⟩)
        · split at h
          · split at h
            · cases h
            · split at h
              · cases h
              · obtain ⟨s, h1, rfl⟩ := Option.map_eq_some_iff.mp h
                exact .restProp ‹_› ‹_› ‹_› ‹_› h1
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · exact .prop ‹_› ‹_› ‹_› (ih _ _ _ ‹_›) (tokIs_iff.mpr ⟨‹_›, ‹_›⟩) (ih _ _ _ h)
                · split at h
                  · cases h; exact .lastProp ‹_› ‹_› ‹_› (ih _ _ _ ‹_›) (tokIs_iff.mpr ⟨‹_›, ‹_›⟩)
                  · cases h
    | elems =>
      simp only [bind] at h
      split at h
      · cases h
      · split at h
        · cases h; exact .closeElems (tokIs_iff.mpr ⟨‹_›, ‹_›⟩)
        · split at h
          · exact .hole (tokIs_iff.mpr ⟨‹_›, ‹_›⟩) (ih _ _ _ h)
          · split at h
            · split at h
              · cases h
              · obtain ⟨s, h1, rfl⟩ := Option.map_eq_some_iff.mp h
                exact .restElem ‹_› ‹_› (ih _ _ _ ‹_›) h1
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · exact .elem ‹_› ‹_› ‹_› ‹_› (ih _ _ _ ‹_›) (tokIs_iff.mpr ⟨‹_›, ‹_›⟩) (ih _ _ _ h)
                  · split at h
                    · cases h; exact .lastElem ‹_› ‹_› ‹_› ‹_› (ih _ _ _ ‹_›) (tokIs_iff.mpr ⟨‹_›, ‹_›⟩)
                    · cases h

theorem tokIs_le {d : Nat} (h : tokIs T k d = some q) : k ≤ q ∧ q < T.size := by
  obtain ⟨h1, h2⟩ := tokIs_iff.mp h
  exact ⟨tok_le h1, lt_of_get h2⟩

/-- Reading goes forward and stays in the text. -/
theorem Bind.bounds {φ : Phase} (h : Bind E T φ k e) (hk : k ≤ T.size) :
    k ≤ e ∧ e ≤ T.size ∧ (φ ≠ .initial → k < e) := by
  induction h with
  | object h _ ih => have := lt_of_get h; have := ih (by omega); exact ⟨by omega, this.2.1, fun _ => by omega⟩
  | array h _ ih => have := lt_of_get h; have := ih (by omega); exact ⟨by omega, this.2.1, fun _ => by omega⟩
  | nested h h' _ ih =>
    have h1 := tok_le h
    have h2 : _ < T.size := h'.elim lt_of_get lt_of_get
    have := ih (by omega); have := this.2.2 (by simp); exact ⟨by omega, by omega, fun _ => by omega⟩
  | name h _ h' => have h1 := tok_le h; have := leaf_lt h'; exact ⟨by omega, by omega, fun _ => by omega⟩
  | element _ _ ih1 ih2 =>
    obtain ⟨a, b, c⟩ := ih1 hk
    have c := c (by simp)
    have := ih2 b; exact ⟨by omega, by omega, fun _ => by omega⟩
  | noInit => exact ⟨Nat.le_refl _, hk, fun h => absurd rfl h⟩
  | init h h' h'' =>
    have h1 := tok_le h; have := lt_of_get h'; have := h''.bounds (by omega)
    exact ⟨by omega, by omega, fun h => absurd rfl h⟩
  | computed h1 h2 h3 h4 _ ih =>
    have := lt_of_get h1; have := h2.bounds (by omega); have := tokIs_le h4; have := ih (by omega)
    exact ⟨by omega, by omega, fun _ => by omega⟩
  | named _ h2 h3 _ ih =>
    have := leaf_lt h2; have := tokIs_le h3; have := ih (by omega)
    exact ⟨by omega, by omega, fun _ => by omega⟩
  | short _ _ h2 _ ih => have := leaf_lt h2; have := ih (by omega); exact ⟨by omega, by omega, fun _ => by omega⟩
  | closeProps h => have := tokIs_le h; exact ⟨by omega, by omega, fun _ => by omega⟩
  | restProp h1 _ h2 h3 h4 =>
    have := tok_le h1; have := tok_le h2; have := leaf_lt h3; have := tokIs_le h4
    exact ⟨by omega, by omega, fun _ => by omega⟩
  | prop h1 _ _ _ h3 _ ih1 ih2 =>
    rename_i q m s e _ _ hp _
    have := tok_le h1; have := tokIs_le h3
    have := ih2 (by omega)
    rcases Nat.lt_or_ge T.size q with h | h
    · cases hp with
      | computed h => have := lt_of_get h; omega
      | named _ h => have := leaf_lt h; omega
      | short _ _ h => have := leaf_lt h; omega
    · have := ih1 h; exact ⟨by omega, by omega, fun _ => by omega⟩
  | lastProp h1 _ _ _ h3 ih1 =>
    rename_i q m s _ _ hp
    have := tok_le h1; have := tokIs_le h3
    rcases Nat.lt_or_ge T.size q with h | h
    · cases hp with
      | computed h => have := lt_of_get h; omega
      | named _ h => have := leaf_lt h; omega
      | short _ _ h => have := leaf_lt h; omega
    · have := ih1 h; exact ⟨by omega, by omega, fun _ => by omega⟩
  | closeElems h => have := tokIs_le h; exact ⟨by omega, by omega, fun _ => by omega⟩
  | hole h _ ih => have := tokIs_le h; have := ih (by omega); exact ⟨by omega, by omega, fun _ => by omega⟩
  | restElem h1 h2 _ h3 ih =>
    have := tok_le h1; have := lt_of_get h2.2.2; have := ih (by omega); have := tokIs_le h3
    exact ⟨by omega, by omega, fun _ => by omega⟩
  | elem h1 _ _ _ _ h3 _ ih1 ih2 =>
    obtain ⟨_, ht⟩ := tok_iff.mp h1
    have := tok_le h1; have := tokIs_le h3; have := ih1 (ht.size hk); have := ih2 (by omega)
    exact ⟨by omega, by omega, fun _ => by omega⟩
  | lastElem h1 _ _ _ _ h3 ih1 =>
    obtain ⟨_, ht⟩ := tok_iff.mp h1
    have := tok_le h1; have := tokIs_le h3; have := ih1 (ht.size hk)
    exact ⟨by omega, by omega, fun _ => by omega⟩

def rank : Phase → Nat
  | .pattern => 0 | .initial => 0 | .target => 1 | .element => 2 | .property => 3 | .props => 4 | .elems => 4

/-- What a call of `bind` needs as fuel. -/
def weight (T : Array Nat) (φ : Phase) (k : Nat) : Nat := 8 * (T.size + 1 - k) + rank φ

theorem Bind.complete {φ : Phase} (h : Bind E T φ k e) (hk : k ≤ T.size) :
    ∀ n, weight T φ k < n → bind E T n φ k = some e := by
  have tsize : ∀ {a b : Nat}, tok T a = some b → a ≤ T.size → b ≤ T.size := by
    intro a b h h'; obtain ⟨_, ht⟩ := tok_iff.mp h; exact ht.size h'
  induction h with
  | object h _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := lt_of_get h
    simp only [bind, h, ite_true]
    exact ih (by omega) n (by simp only [weight, rank] at *; omega)
  | array h _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := lt_of_get h
    simp only [bind, h, ite_true]
    simp only [Option.some.injEq, Nat.reduceEqDiff, ite_false]
    exact ih (by omega) n (by simp only [weight, rank] at *; omega)
  | nested h h' _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := tok_le h
    simp only [bind, h]
    rw [ite_eq_left h']
    exact ih (tsize h hk) n (by simp only [weight, rank] at *; omega)
  | name h h' h'' =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [bind, h]
    rw [ite_eq_right h', h'']
  | element h _ ih1 ih2 =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hb := h.bounds hk
    simp only [bind, ih1 hk n (by simp only [weight, rank] at *; omega)]
    exact ih2 hb.2.1 n (by simp only [weight, rank] at *; omega)
  | noInit h h' =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [bind, h]
    rw [ite_eq_right h']
  | init h h' h'' =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [bind, h]
    rw [ite_eq_left h', afterAssign_iff.mpr ⟨_, _, h''⟩]
  | computed h1 h2 h3 h4 _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := lt_of_get h1; have := h2.bounds (by omega); have := tokIs_le h4
    simp only [bind, h1, ite_true, afterAssign_iff.mpr ⟨_, _, h2⟩, h3, h4]
    exact ih (by omega) n (by simp only [weight, rank] at *; omega)
  | named h1 h2 h3 _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := leaf_lt h2; have := tokIs_le h3
    simp only [bind]
    rw [ite_eq_right h1]
    simp only [h2, Option.bind_some, h3]
    exact ih (by omega) n (by simp only [weight, rank] at *; omega)
  | short h1 h2 h3 _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := leaf_lt h3
    simp only [bind]
    rw [ite_eq_right h1]
    simp only [h2, h3]
    exact ih (by omega) n (by simp only [weight, rank] at *; omega)
  | closeProps h =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨h1, h2⟩ := tokIs_iff.mp h
    simp [bind, h1, h2]
  | restProp h1 h2 h3 h4 h5 =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [bind, h1]
    rw [ite_eq_right (by rw [h2.1]; simp), ite_eq_left h2]
    simp [h3, h4, h5]
  | prop h1 h2 h3 h4 h5 _ ih1 ih2 =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := tok_le h1; have := h4.bounds (tsize h1 hk); have := tokIs_le h5
    obtain ⟨h6, h7⟩ := tokIs_iff.mp h5
    simp only [bind, h1]
    rw [ite_eq_right h2, ite_eq_right h3]
    simp only [ih1 (tsize h1 hk) n (by simp only [weight, rank] at *; omega), h6]
    rw [ite_eq_left h7]
    exact ih2 (by omega) n (by simp only [weight, rank] at *; omega)
  | lastProp h1 h2 h3 _ h5 ih1 =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := tok_le h1
    obtain ⟨h6, h7⟩ := tokIs_iff.mp h5
    simp only [bind, h1]
    rw [ite_eq_right h2, ite_eq_right h3]
    simp only [ih1 (tsize h1 hk) n (by simp only [weight, rank] at *; omega), h6]
    rw [ite_eq_right (by rw [h7]; simp), ite_eq_left h7]
  | closeElems h =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨h1, h2⟩ := tokIs_iff.mp h
    simp [bind, h1, h2]
  | hole h _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := tokIs_le h
    obtain ⟨h1, h2⟩ := tokIs_iff.mp h
    simp only [bind, h1]
    rw [ite_eq_right (by rw [h2]; simp), ite_eq_left h2]
    exact ih (by omega) n (by simp only [weight, rank] at *; omega)
  | restElem h1 h2 _ h3 ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := tok_le h1; have := lt_of_get h2.2.2
    simp only [bind, h1]
    rw [ite_eq_right (by rw [h2.1]; simp), ite_eq_right (by rw [h2.1]; simp), ite_eq_left h2]
    simp [ih (by omega) n (by simp only [weight, rank] at *; omega), h3]
  | elem h1 h2 h3 h4 h5 h6 _ ih1 ih2 =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := tok_le h1; have := h5.bounds (tsize h1 hk); have := tokIs_le h6
    obtain ⟨h7, h8⟩ := tokIs_iff.mp h6
    simp only [bind, h1]
    rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    simp only [ih1 (tsize h1 hk) n (by simp only [weight, rank] at *; omega), h7]
    rw [ite_eq_left h8]
    exact ih2 (by omega) n (by simp only [weight, rank] at *; omega)
  | lastElem h1 h2 h3 h4 _ h6 ih1 =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := tok_le h1
    obtain ⟨h7, h8⟩ := tokIs_iff.mp h6
    simp only [bind, h1]
    rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    simp only [ih1 (tsize h1 hk) n (by simp only [weight, rank] at *; omega), h7]
    rw [ite_eq_right (by rw [h8]; simp), ite_eq_left h8]

/-- **Step 3 of ExternalPattern** (sec-externalpattern): the end of the *BindingPattern* at `i`. -/
def bindingPattern (E : Ecma) (T : Array Nat) (i : Nat) : Option Nat := bind E T (8 * (T.size + 2)) .pattern i

/-- **The parser reads exactly the *BindingPattern*s of ECMA-262.** -/
theorem bindingPattern_iff : bindingPattern E T i = some e ↔ Bind E T .pattern i e := by
  constructor
  · exact bind_sound _ _ _ _
  · intro h
    have hi : i ≤ T.size := by cases h with | object h => exact Nat.le_of_lt (lt_of_get h) | array h => exact Nat.le_of_lt (lt_of_get h)
    exact h.complete hi _ (by simp only [weight, rank]; omega)

theorem Bind.unique {φ : Phase} (h : Bind E T φ k e) (h' : Bind E T φ k f) (hk : k ≤ T.size) : e = f := by
  have h1 := h.complete hk _ (Nat.lt_succ_self _)
  rw [h'.complete hk _ (Nat.lt_succ_self _)] at h1
  exact (Option.some.inj h1).symm

/-! ## Comments -/

/-- **notation.external.pattern.comments**, for every position in a pattern where a property, an element or a target can begin: the
    pattern is read there as after the comment, whatever the comment contains. After a property, an element
    or a name, the next token is `tok`, for which `tok_comment` says the same. -/
theorem bind_comment {φ : Phase} (hφ : φ = .props ∨ φ = .elems ∨ φ = .target ∨ φ = .element) (h : Comment T k j) :
    Bind E T φ k e ↔ Bind E T φ j e := by
  have h1 := tok_comment h
  have h2 : ∀ d, tokIs T k d = tokIs T j d := fun d => by unfold tokIs; rw [h1]
  have ht : ∀ {e}, Bind E T .target k e ↔ Bind E T .target j e := by
    intro e
    constructor <;> intro h <;> cases h with
    | nested a b c => first | exact .nested (h1 ▸ a) b c | exact .nested (h1.symm ▸ a) b c
    | name a b c => first | exact .name (h1 ▸ a) b c | exact .name (h1.symm ▸ a) b c
  rcases hφ with rfl | rfl | rfl | rfl
  · constructor <;> intro h <;> cases h with
    | closeProps a => first | exact .closeProps (h2 _ ▸ a) | exact .closeProps ((h2 _).symm ▸ a)
    | restProp a b c d f => first | exact .restProp (h1 ▸ a) b c d f | exact .restProp (h1.symm ▸ a) b c d f
    | prop a b c d f g => first | exact .prop (h1 ▸ a) b c d f g | exact .prop (h1.symm ▸ a) b c d f g
    | lastProp a b c d f => first | exact .lastProp (h1 ▸ a) b c d f | exact .lastProp (h1.symm ▸ a) b c d f
  · constructor <;> intro h <;> cases h with
    | closeElems a => first | exact .closeElems (h2 _ ▸ a) | exact .closeElems ((h2 _).symm ▸ a)
    | hole a b => first | exact .hole (h2 _ ▸ a) b | exact .hole ((h2 _).symm ▸ a) b
    | restElem a b c d => first | exact .restElem (h1 ▸ a) b c d | exact .restElem (h1.symm ▸ a) b c d
    | elem a b c d f g l => first | exact .elem (h1 ▸ a) b c d f g l | exact .elem (h1.symm ▸ a) b c d f g l
    | lastElem a b c d f g => first | exact .lastElem (h1 ▸ a) b c d f g | exact .lastElem (h1.symm ▸ a) b c d f g
  · exact ht
  · constructor <;> intro h <;> cases h with
    | element a b => first | exact .element (ht.mp a) b | exact .element (ht.mpr a) b

/-! ## The targets -/

/-- **A target of a pattern** (notation.external.pattern.binding): what is read at `k` requires a target at `p`, where no nested
    pattern begins. Everything before `p` has been read: a binding identifier has to be there. -/
inductive Target (E : Ecma) (T : Array Nat) : Phase → Nat → Nat → Prop
  | object {i p : Nat} : T[i]? = some 123 → Target E T .props (i + 1) p → Target E T .pattern i p
  | array {i p : Nat} : T[i]? = some 91 → Target E T .elems (i + 1) p → Target E T .pattern i p
  | here {k p : Nat} : tok T k = some p → ¬ (T[p]? = some 123 ∨ T[p]? = some 91) → Target E T .target k p
  | nested {k q p : Nat} : tok T k = some q → T[q]? = some 123 ∨ T[q]? = some 91 → Target E T .pattern q p → Target E T .target k p
  | element {k p : Nat} : Target E T .target k p → Target E T .element k p
  | computed {q s c p f : Nat} {m : Node} : T[q]? = some 91 → Run E.assignment T [] (q + 1) m f s → T[s]? = some 93 →
      tokIs T (s + 1) 58 = some c → Target E T .element (c + 1) p → Target E T .property q p
  | named {q a c p : Nat} : T[q]? ≠ some 91 → leaf T E.propertyName q = some a → tokIs T a 58 = some c →
      Target E T .element (c + 1) p → Target E T .property q p
  /-- the name of a *SingleNameBinding*, as in `{ a }`, is its target too -/
  | short {q : Nat} : T[q]? ≠ some 91 → (leaf T E.propertyName q).bind (tokIs T · 58) = none → Target E T .property q q
  | restProp {k q p : Nat} : tok T k = some q → Dots T q → tok T (q + 3) = some p → Target E T .props k p
  | prop {k q p : Nat} : tok T k = some q → T[q]? ≠ some 125 → ¬ Dots T q → Target E T .property q p → Target E T .props k p
  | nextProp {k q m s p : Nat} : tok T k = some q → T[q]? ≠ some 125 → ¬ Dots T q → Bind E T .property q m → tokIs T m 44 = some s →
      Target E T .props (s + 1) p → Target E T .props k p
  | hole {k q p : Nat} : tokIs T k 44 = some q → Target E T .elems (q + 1) p → Target E T .elems k p
  | restElem {k q p : Nat} : tok T k = some q → Dots T q → Target E T .target (q + 3) p → Target E T .elems k p
  | elem {k q p : Nat} : tok T k = some q → T[q]? ≠ some 93 → T[q]? ≠ some 44 → ¬ Dots T q → Target E T .element q p → Target E T .elems k p
  | nextElem {k q m s p : Nat} : tok T k = some q → T[q]? ≠ some 93 → T[q]? ≠ some 44 → ¬ Dots T q → Bind E T .element q m →
      tokIs T m 44 = some s → Target E T .elems (s + 1) p → Target E T .elems k p

/-- What follows `e` is none of `=`, `,`, `}` and `]`. -/
def Loose (T : Array Nat) (e : Nat) : Prop :=
  ∀ s, tok T e = some s → T[s]? ≠ some 61 ∧ T[s]? ≠ some 44 ∧ T[s]? ≠ some 125 ∧ T[s]? ≠ some 93

/-- **The text at `p` is not a binding identifier as a target**: no *BindingIdentifier* is there (as in `(b)` and
    `this.x`), or one that does not end the target, as in the member expressions `o.x`, `o[0]` and `o().x`. -/
def NotBinding (E : Ecma) (T : Array Nat) (p : Nat) : Prop := ∀ e, leaf T E.bindingIdentifier p = some e → Loose T e

/-- A member expression whose object begins with an identifier: `.`, `[`, `(`, `?` or a template follows it. -/
theorem NotBinding.member {d : Nat} (h : ∀ e, leaf T E.bindingIdentifier p = some e → tok T e = some q) (hq : T[q]? = some d)
    (hd : d = 46 ∨ d = 91 ∨ d = 40 ∨ d = 63 ∨ d = 96) : NotBinding E T p := by
  intro e he s hs
  rw [h e he] at hs; cases hs
  rw [hq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [ne_eq, Option.some.injEq]; omega)

/-- **notation.external.pattern.binding**, for the parser of patterns: a pattern with a target that is not a binding identifier or a
    nested pattern is not read. -/
theorem Target.none (h : Target E T .pattern i p) (hb : NotBinding E T p) : ¬ Bind E T .pattern i e := by
  suffices key : ∀ {φ k p}, Target E T φ k p → NotBinding E T p → ∀ e, Bind E T φ k e →
      match φ with | .pattern | .props | .elems => False | _ => Loose T e from fun h' => key h hb _ h'
  clear h hb
  intro φ k p h hb
  have tk : ∀ {a b c}, tok T a = some b → tok T a = some c → b = c := fun h h' => by rw [h] at h'; exact Option.some.inj h'
  have ti : ∀ {a b c d}, tokIs T a d = some b → tok T a = some c → T[c]? = some d ∧ b = c := fun h h' => by
    obtain ⟨h1, h2⟩ := tokIs_iff.mp h; cases tk h1 h'; exact ⟨h2, rfl⟩
  have tt : ∀ {a b c d d'}, tokIs T a d = some b → tokIs T a d' = some c → d = d' ∧ b = c := fun h h' => by
    obtain ⟨h1, h2⟩ := tokIs_iff.mp h; obtain ⟨h3, h4⟩ := tokIs_iff.mp h'; cases tk h1 h3
    rw [h2] at h4; cases h4; exact ⟨rfl, rfl⟩
  have ini : ∀ {e e'}, Loose T e → Bind E T .initial e e' → Loose T e' := by
    intro e e' h h'
    cases h' with
    | noInit => exact h
    | init h1 h2 => exact absurd h2 (h _ h1).1
  have psz : ∀ {q m}, Bind E T .property q m → q ≤ T.size := by
    intro q m h
    cases h with
    | computed h => exact Nat.le_of_lt (lt_of_get h)
    | named _ h => have := leaf_lt h; omega
    | short _ _ h => have := leaf_lt h; omega
  have esz : ∀ {q m}, tok T q = some q → Bind E T .element q m → q ≤ T.size := by
    intro q m hq h
    cases h with
    | element h => cases h with
      | nested h1 h2 => cases tk hq h1; exact Nat.le_of_lt (h2.elim lt_of_get lt_of_get)
      | name h1 _ h2 => cases tk hq h1; have := leaf_lt h2; omega
  have trefl : ∀ {a b}, tok T a = some b → tok T b = some b := fun h => by
    obtain ⟨_, h⟩ := tok_iff.mp h; exact tok_iff.mpr ⟨_, h.refl⟩
  have no46 : ∀ {q d}, Dots T q → T[q]? = some d → d = 46 := fun h h' => by rw [h.1] at h'; cases h'; rfl
  induction h with
  | object h _ ih =>
    intro e h'
    cases h' with
    | object _ h' => exact ih hb _ h'
    | array h' => rw [h] at h'; cases h'
  | array h _ ih =>
    intro e h'
    cases h' with
    | array _ h' => exact ih hb _ h'
    | object h' => rw [h] at h'; cases h'
  | here h1 h2 =>
    intro e h'
    cases h' with
    | nested h3 h4 => cases tk h1 h3; exact absurd h4 h2
    | name h3 _ h4 => cases tk h1 h3; exact hb _ h4
  | nested h1 h2 _ ih =>
    intro e h'
    cases h' with
    | nested h3 _ h4 => cases tk h1 h3; exact (ih hb _ h4).elim
    | name h3 h4 => cases tk h1 h3; exact absurd h2 h4
  | element _ ih =>
    intro e h'
    cases h' with | element h1 h2 => exact ini (ih hb _ h1) h2
  | computed h1 h2 h3 h4 _ ih =>
    intro e h'
    cases h' with
    | computed _ g2 g3 g4 g5 =>
      have e1 := assign_iff.mpr h2
      rw [assign_iff.mpr g2] at e1; cases e1
      rw [h4] at g4; cases g4
      exact ih hb _ g5
    | named h => exact absurd h1 h
    | short h => exact absurd h1 h
  | named h1 h2 h3 _ ih =>
    intro e h'
    cases h' with
    | computed h => exact absurd h h1
    | named _ g2 g3 g4 => rw [h2] at g2; cases g2; rw [h3] at g3; cases g3; exact ih hb _ g4
    | short _ g => simp [h2, h3] at g
  | short h1 h2 =>
    intro e h'
    cases h' with
    | computed h => exact absurd h h1
    | named _ g2 g3 => simp [g2, g3] at h2
    | short _ _ g3 g4 => exact ini (hb _ g3) g4
  | restProp h1 h2 h3 =>
    intro e h'
    cases h' with
    | closeProps g => obtain ⟨g, -⟩ := ti g h1; exact absurd (no46 h2 g) (by decide)
    | restProp g1 _ g2 g3 g4 =>
      cases tk h1 g1; cases tk h3 g2
      obtain ⟨g5, g6⟩ := tokIs_iff.mp g4
      exact (hb _ g3 _ g5).2.2.1 g6
    | prop g1 _ g2 => cases tk h1 g1; exact g2 h2
    | lastProp g1 _ g2 => cases tk h1 g1; exact g2 h2
  | prop h1 h2 h3 _ ih =>
    intro e h'
    cases h' with
    | closeProps g => obtain ⟨g, -⟩ := ti g h1; exact h2 g
    | restProp g1 g2 => cases tk h1 g1; exact h3 g2
    | prop g1 _ _ g2 g3 => cases tk h1 g1; obtain ⟨g5, g6⟩ := tokIs_iff.mp g3; exact (ih hb _ g2 _ g5).2.1 g6
    | lastProp g1 _ _ g2 g3 => cases tk h1 g1; obtain ⟨g5, g6⟩ := tokIs_iff.mp g3; exact (ih hb _ g2 _ g5).2.2.1 g6
  | nextProp h1 h2 h3 h4 h5 _ ih =>
    intro e h'
    cases h' with
    | closeProps g => obtain ⟨g, -⟩ := ti g h1; exact h2 g
    | restProp g1 g2 => cases tk h1 g1; exact h3 g2
    | prop g1 _ _ g2 g3 g4 => cases tk h1 g1; cases h4.unique g2 (psz h4); cases (tt h5 g3).2; exact ih hb _ g4
    | lastProp g1 _ _ g2 g3 => cases tk h1 g1; cases h4.unique g2 (psz h4); exact absurd (tt h5 g3).1 (by decide)
  | hole h _ ih =>
    intro e h'
    obtain ⟨h1, h2⟩ := tokIs_iff.mp h
    cases h' with
    | closeElems g => exact absurd (tt h g).1 (by decide)
    | hole g g' => cases (tt h g).2; exact ih hb _ g'
    | restElem g g' => cases tk h1 g; exact absurd (no46 g' h2) (by decide)
    | elem g _ g' => cases tk h1 g; exact g' h2
    | lastElem g _ g' => cases tk h1 g; exact g' h2
  | restElem h1 h2 _ ih =>
    intro e h'
    cases h' with
    | closeElems g => obtain ⟨g, -⟩ := ti g h1; exact absurd (no46 h2 g) (by decide)
    | hole g => obtain ⟨g, -⟩ := ti g h1; exact absurd (no46 h2 g) (by decide)
    | restElem g _ g' g3 => cases tk h1 g; obtain ⟨g5, g6⟩ := tokIs_iff.mp g3; exact (ih hb _ g' _ g5).2.2.2 g6
    | elem g _ _ g' => cases tk h1 g; exact g' h2
    | lastElem g _ _ g' => cases tk h1 g; exact g' h2
  | elem h1 h2 h3 h4 _ ih =>
    intro e h'
    cases h' with
    | closeElems g => obtain ⟨g, -⟩ := ti g h1; exact h2 g
    | hole g => obtain ⟨g, -⟩ := ti g h1; exact h3 g
    | restElem g g' => cases tk h1 g; exact h4 g'
    | elem g _ _ _ g2 g3 => cases tk h1 g; obtain ⟨g5, g6⟩ := tokIs_iff.mp g3; exact (ih hb _ g2 _ g5).2.1 g6
    | lastElem g _ _ _ g2 g3 => cases tk h1 g; obtain ⟨g5, g6⟩ := tokIs_iff.mp g3; exact (ih hb _ g2 _ g5).2.2.2 g6
  | nextElem h1 h2 h3 h4 h5 h6 _ ih =>
    intro e h'
    cases h' with
    | closeElems g => obtain ⟨g, -⟩ := ti g h1; exact h2 g
    | hole g => obtain ⟨g, -⟩ := ti g h1; exact h3 g
    | restElem g g' => cases tk h1 g; exact h4 g'
    | elem g _ _ _ g2 g3 g4 => cases tk h1 g; cases h5.unique g2 (esz (trefl h1) h5); cases (tt h6 g3).2; exact ih hb _ g4
    | lastElem g _ _ _ g2 g3 => cases tk h1 g; cases h5.unique g2 (esz (trefl h1) h5); exact absurd (tt h6 g3).1 (by decide)

end SvelteSyntax.Pkg00Front05
