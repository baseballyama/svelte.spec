/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-07: NormalizeMediaQuery (sec-normalizemediaquery), on
  lists of UTF-16 code units, and `normalize_spec`, which says when it adds the parentheses in terms of what
  the query contains (lib.reactivity.mediaquery.normalize).
-/

namespace SvelteStdlib
namespace Pkg20StdlibReactivity07

/-- The code units of an ASCII string. -/
def units (s : String) : List Nat := s.toList.map Char.toNat

/-- LineTerminator (ECMA-262): what `.` of a regular expression does not match. -/
def isLine (c : Nat) : Bool := c = 0x0A || c = 0x0D || c = 0x2028 || c = 0x2029

/-- White space, including line terminators (`\s` of ECMA-262 regular expressions). -/
def isWhite (c : Nat) : Bool :=
  (0x09 ≤ c && c ≤ 0x0D) || c = 0x20 || c = 0xA0 || c = 0x1680 || (0x2000 ≤ c && c ≤ 0x200A) || isLine c ||
    c = 0x202F || c = 0x205F || c = 0x3000 || c = 0xFEFF

/-- What separates the words of step 2 of sec-normalizemediaquery. -/
def isSep (c : Nat) : Bool := isWhite c || c = 0x2C

/-- After "(": code units that are not line terminators, at least one of them (`some`), and then ")". -/
def closes (some : Bool) : List Nat → Bool
  | [] => false
  | c :: l => (some && c = 0x29) || (!isLine c && closes true l)

/-- The condition of step 1 of sec-normalizemediaquery. -/
def hasParens : List Nat → Bool
  | [] => false
  | c :: l => (c = 0x28 && closes false l) || hasParens l

/-- Step 2 of sec-normalizemediaquery: the text is split at every maximal run of separators. `cur` is the word so far; `run`
    says whether the last code unit was a separator. -/
def split (cur : List Nat) (run : Bool) : List Nat → List (List Nat)
  | [] => [cur]
  | c :: l => if isSep c then (if run then split [] true l else cur :: split [] true l) else split (cur ++ [c]) false l

/-- The words of step 3 of sec-normalizemediaquery. -/
def keywords : List (List Nat) := ["all", "print", "screen", "and", "or", "not", "only"].map units

/-- NormalizeMediaQuery (sec-normalizemediaquery). -/
def normalize (q : List Nat) : List Nat :=
  if hasParens q then q
  else if (split [] false q).any keywords.contains then q
  else 0x28 :: q ++ [0x29]

/-! ### What the query contains -/

/-- The query contains a parenthesized part: "(", one or more code units without a line terminator, ")". -/
def Parenthesized (q : List Nat) : Prop :=
  ∃ a m b, q = a ++ 0x28 :: m ++ 0x29 :: b ∧ m ≠ [] ∧ ∀ c ∈ m, isLine c = false

/-- What follows a word: nothing, or a separator. -/
def Ends (b : List Nat) : Prop := ∀ c ∈ b.head?, isSep c = true

/-- `w` occurs in `q` as a whole word: between separators, the beginning and the end. -/
def WholeWord (w q : List Nat) : Prop := ∃ a b, q = a ++ w ++ b ∧ (∀ c ∈ a.getLast?, isSep c = true) ∧ Ends b

theorem closes_iff : ∀ (l : List Nat) (s : Bool), closes s l = true ↔
    ∃ m b, l = m ++ 0x29 :: b ∧ (s = true ∨ m ≠ []) ∧ ∀ c ∈ m, isLine c = false
  | [], s => by simp [closes]
  | c :: l, s => by
    unfold closes
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', closes_iff l true]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hc, m, b, rfl, _, hm⟩)
      · exact ⟨[], l, rfl, .inl rfl, by simp⟩
      · exact ⟨c :: m, b, rfl, .inr (by simp), by simpa using ⟨hc, hm⟩⟩
    · rintro ⟨m, b, h, h1, h2⟩
      cases m with
      | nil => cases h; exact .inl ⟨by simpa using h1, rfl⟩
      | cons d m =>
        cases h
        simp only [List.mem_cons, forall_eq_or_imp] at h2
        exact .inr ⟨h2.1, m, b, rfl, .inl trivial, h2.2⟩

theorem hasParens_iff : ∀ q : List Nat, hasParens q = true ↔ Parenthesized q
  | [] => by simp [hasParens, Parenthesized]
  | c :: l => by
    unfold hasParens
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, closes_iff, hasParens_iff l]
    constructor
    · rintro (⟨rfl, m, b, rfl, h1, h2⟩ | ⟨a, m, b, rfl, h1, h2⟩)
      · exact ⟨[], m, b, rfl, by simpa using h1, h2⟩
      · exact ⟨c :: a, m, b, rfl, h1, h2⟩
    · rintro ⟨a, m, b, h, h1, h2⟩
      cases a with
      | nil => cases h; exact .inl ⟨rfl, m, b, rfl, .inr h1, h2⟩
      | cons d a => cases h; exact .inr ⟨a, m, b, rfl, h1, h2⟩

/-- A word that `split` yields: the word in progress with what follows it, or a word after a separator. -/
theorem split_mem {w : List Nat} (hw : w ≠ []) (hs : ∀ c ∈ w, isSep c = false) : ∀ (l cur : List Nat) (run : Bool),
    (run = true → cur = []) → (w ∈ split cur run l ↔
      (∃ b, cur ++ l = w ++ b ∧ cur.length ≤ w.length ∧ Ends b) ∨ ∃ a c b, l = a ++ c :: w ++ b ∧ isSep c = true ∧ Ends b)
  | [], cur, run, _ => by
    simp only [split, List.mem_singleton]
    constructor
    · rintro rfl; exact .inl ⟨[], by simp, Nat.le_refl _, by simp [Ends]⟩
    · rintro (⟨b, h, h1, h2⟩ | ⟨a, c, b, h, _⟩)
      · simp only [List.append_nil] at h
        subst h
        have : b = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_append] at h1; omega)
        simp [this]
      · simp at h
  | c :: l, cur, run, hr => by
    unfold split
    by_cases hc : isSep c = true
    · -- a separator ends the word in progress
      have key : w ∈ split [] true l ↔ ∃ a d b, c :: l = a ++ d :: w ++ b ∧ isSep d = true ∧ Ends b := by
        rw [split_mem hw hs l [] true (fun _ => rfl)]
        constructor
        · rintro (⟨b, h, _, h2⟩ | ⟨a, d, b, rfl, h1, h2⟩)
          · exact ⟨[], c, b, by simpa using h, hc, h2⟩
          · exact ⟨c :: a, d, b, rfl, h1, h2⟩
        · rintro ⟨a, d, b, h, h1, h2⟩
          cases a with
          | nil => cases h; exact .inl ⟨b, rfl, Nat.zero_le _, h2⟩
          | cons e a => cases h; exact .inr ⟨a, d, b, rfl, h1, h2⟩
      have cur_iff : (∃ b, cur ++ c :: l = w ++ b ∧ cur.length ≤ w.length ∧ Ends b) ↔ w = cur := by
        constructor
        · rintro ⟨b, h, h1, _⟩
          obtain ⟨t, rfl⟩ : ∃ t, w = cur ++ t := by
            have := (List.prefix_of_prefix_length_le ⟨c :: l, h⟩ (List.prefix_append w b) h1)
            obtain ⟨t, ht⟩ := this; exact ⟨t, ht.symm⟩
          cases t with
          | nil => simp
          | cons d t =>
            rw [List.append_assoc] at h
            have := List.append_cancel_left h
            cases this
            have := hs c (by simp)
            rw [hc] at this; cases this
        · rintro rfl
          exact ⟨c :: l, rfl, Nat.le_refl _, by simpa [Ends] using hc⟩
      rw [cur_iff, ← key]
      simp only [hc, ite_true]
      split
      · next h => simp [hr h, hw]
      · simp
    · rw [ite_eq_right hc, split_mem hw hs l (cur ++ [c]) false (fun h => by cases h)]
      simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]
      have h2 : (∃ a d b, c :: l = a ++ d :: (w ++ b) ∧ isSep d = true ∧ Ends b) ↔ ∃ a d b, l = a ++ d :: (w ++ b) ∧ isSep d = true ∧ Ends b := by
        constructor
        · rintro ⟨a, d, b, h, h1, h2⟩
          cases a with
          | nil => cases h; exact absurd h1 hc
          | cons e a => cases h; exact ⟨a, d, b, rfl, h1, h2⟩
        · rintro ⟨a, d, b, rfl, h1, h2⟩; exact ⟨c :: a, d, b, rfl, h1, h2⟩
      have h1 : (∃ b, cur ++ c :: l = w ++ b ∧ cur.length + 1 ≤ w.length ∧ Ends b) ↔ ∃ b, cur ++ c :: l = w ++ b ∧ cur.length ≤ w.length ∧ Ends b := by
        constructor
        · rintro ⟨b, h, h1, h2⟩; exact ⟨b, h, by omega, h2⟩
        · rintro ⟨b, h, h1, h2⟩
          refine ⟨b, h, ?_, h2⟩
          rcases Nat.lt_or_eq_of_le h1 with h3 | h3
          · exact h3
          · obtain ⟨rfl, rfl⟩ := List.append_inj h h3
            exact absurd (h2 c (by simp)) hc
      simp only [List.cons_append] at h2 ⊢
      rw [h1, h2]

theorem keyword_mem {q w : List Nat} (hw : w ∈ keywords) : w ∈ split [] false q ↔ WholeWord w q := by
  have h1 : w ≠ [] ∧ ∀ c ∈ w, isSep c = false := by revert w; decide
  rw [split_mem h1.1 h1.2 q [] false (fun _ => rfl)]
  constructor
  · rintro (⟨b, h, _, h2⟩ | ⟨a, c, b, rfl, h3, h2⟩)
    · exact ⟨[], b, by simpa using h, by simp, h2⟩
    · exact ⟨a ++ [c], b, by simp, by simpa using h3, h2⟩
  · rintro ⟨a, b, rfl, h3, h2⟩
    rcases List.eq_nil_or_concat a with rfl | ⟨a, c, rfl⟩
    · exact .inl ⟨b, by simp, Nat.zero_le _, h2⟩
    · exact .inr ⟨a, c, b, by simp, h3 c (by simp), h2⟩

/-- The two exceptions of lib.reactivity.mediaquery.normalize. -/
def Plain (q : List Nat) : Prop := Parenthesized q ∨ ∃ w ∈ keywords, WholeWord w q

/-- lib.reactivity.mediaquery.normalize, for every query: it stays unchanged if it contains a parenthesized part or one of the
    seven words as a whole word, and otherwise it is wrapped in parentheses. -/
theorem normalize_spec (q : List Nat) :
    (Plain q → normalize q = q) ∧ (¬ Plain q → normalize q = units "(" ++ q ++ units ")") := by
  have hw : (split [] false q).any keywords.contains = true ↔ ∃ w ∈ keywords, WholeWord w q := by
    simp only [List.any_eq_true, List.contains_iff_mem]
    exact ⟨fun ⟨w, h, hk⟩ => ⟨w, hk, (keyword_mem hk).mp h⟩, fun ⟨w, hk, h⟩ => ⟨w, (keyword_mem hk).mpr h, hk⟩⟩
  unfold Plain normalize
  rw [← hasParens_iff, ← hw]
  cases hasParens q <;> cases (split [] false q).any keywords.contains <;> simp [units]

/-- The two cases exclude each other: the query is passed unchanged exactly in the cases of `Plain`. -/
theorem normalize_unchanged (q : List Nat) : normalize q = q ↔ Plain q := by
  refine ⟨fun h => ?_, (normalize_spec q).1⟩
  apply Classical.byContradiction
  intro hp
  rw [(normalize_spec q).2 hp] at h
  have := congrArg List.length h
  simp [units] at this
  omega

/-- Both cases occur, and case matters. -/
example : Plain (units "random,screen") ∧ Plain (units "(a)") ∧ ¬ Plain (units "Screen") ∧ ¬ Plain (units "()") ∧ ¬ Plain (units "band") := by
  simp only [← normalize_unchanged]; decide

end Pkg20StdlibReactivity07
end SvelteStdlib
