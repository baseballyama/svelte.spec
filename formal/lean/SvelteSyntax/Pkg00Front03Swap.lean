/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: a source text in which runs of white space
  are replaced (`Swap`), and the results of Match on the two texts.

  `sim` is the main lemma: at corresponding positions, every expression of the grammar fails in
  both texts or matches corresponding ranges, for all answers of the external nonterminals that
  correspond (`ExtRel`). The conditions of `Swap` are those under which this is so: the runs are
  not empty and are longest runs; the run that ends a line comment `// ...` in a start tag begins
  with a line feed in both texts (sec-attributes-syntax: `StartTagComment`); and after `<style`
  the runs consist of code points before U+00A0, because the others are identifier code points in
  style sheets, and do not follow an escape, which consumes white space
  (sec-style-sheet-syntax-identifiers).
-/
import SvelteSyntax.Pkg00Front03Behave

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01

/-- A piece of two source texts that differ in white space: a code point that is the same in both,
    or a run of white space that is `a` in the first text and `b` in the second
    (notation.tests.whitespace-insignificant: "in the amount or kind of white space"). -/
inductive Seg where
  | c (n : Nat)
  | w (a b : List Nat)
deriving Repr, DecidableEq

/-- The code points of a piece in the first text (notation.tests.whitespace-insignificant). -/
def Seg.l : Seg → List Nat
  | .c n => [n]
  | .w a _ => a
/-- The code points of a piece in the second text (notation.tests.whitespace-insignificant). -/
def Seg.r : Seg → List Nat
  | .c n => [n]
  | .w _ b => b

/-- The first source text (notation.tests.whitespace-insignificant). -/
def left (s : List Seg) : List Nat := s.flatMap Seg.l
/-- The second source text (notation.tests.whitespace-insignificant). -/
def right (s : List Seg) : List Nat := s.flatMap Seg.r

/-- The code points of `<style`, with which `StyleElement` begins (sec-style-element). -/
def styleOpen : List Nat := [60, 115, 116, 121, 108, 101]

/-- `<style` occurs in the text (sec-style-element). -/
def StyleBefore (pre : List Seg) : Prop := ∃ p q, pre = p ++ styleOpen.map .c ++ q

/-- A hexadecimal digit (sec-style-sheet-syntax-identifiers, `CssIdentifierEscape`). -/
def IsHex (c : Nat) : Prop := (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 70) ∨ (97 ≤ c ∧ c ≤ 102)

/-- The text ends with an escape that may consume what follows (sec-style-sheet-syntax-identifiers,
    `CssIdentifierEscape`, `CssValueEscape`): a `\` and up to six hexadecimal digits, perhaps with
    a carriage return, which the escape consumes together with a line feed. -/
def EscBefore (pre : List Seg) : Prop :=
  ∃ p hs, (∀ h ∈ hs, IsHex h) ∧ hs.length ≤ 6 ∧
    (pre = p ++ (92 :: hs).map .c ∨ pre = p ++ (92 :: hs).map .c ++ [.c 13])

/-- **The replacement of runs of white space** (notation.ws.in-tags, notation.ws.optional): the
    pieces `segs` describe two source texts that differ in the runs `.w a b`, under the conditions
    in which the runs have no other role:

    * `run`: `a` and `b` are not empty and consist of white space code points (sec-white-space);
    * `maximal`: the run ends there (`_` and `__` match the longest run);
    * `comment`: on a line that contains `//` before the run, no line feed is added or removed at
      the start of the run: neither text has a line feed in it, or both begin with one (a line
      comment of a start tag ends at the line feed, sec-attributes-syntax);
    * `style`: after `<style`, the code points are before U+00A0, and the run does not follow an
      escape (sec-style-sheet-syntax-identifiers). -/
structure Swap (segs : List Seg) : Prop where
  run : ∀ pre a b post, segs = pre ++ .w a b :: post →
    a ≠ [] ∧ b ≠ [] ∧ (∀ c ∈ a, WhiteSpace c) ∧ (∀ c ∈ b, WhiteSpace c)
  maximal : ∀ pre a b post, segs = pre ++ .w a b :: post →
    post = [] ∨ ∃ n rest, post = .c n :: rest ∧ ¬ WhiteSpace n
  comment : ∀ pre a b post p m, segs = pre ++ .w a b :: post → pre = p ++ .c 47 :: .c 47 :: m →
    10 ∉ left m → (10 ∉ a ∧ 10 ∉ b) ∨ (a.head? = some 10 ∧ b.head? = some 10)
  style : ∀ pre a b post, segs = pre ++ .w a b :: post → StyleBefore pre →
    (∀ c ∈ a, c < 0xA0) ∧ (∀ c ∈ b, c < 0xA0) ∧ ¬ EscBefore pre

/-- **The external nonterminals see the same text** (sec-external-nonterminals): at corresponding
    positions of the two source texts, each of them fails in both or matches corresponding ranges.
    The answers are parameters of the model; an answer at a position where no production uses the
    nonterminal may be taken as a failure, as `ast` does for a position its table does not list. -/
def ExtRel (segs : List Seg) (X₁ X₂ : Ext) : Prop :=
  ∀ x pre post, segs = pre ++ post →
    (X₁ x (left pre).length = none ∧ X₂ x (right pre).length = none) ∨
    ∃ mid post', post = mid ++ post' ∧ X₁ x (left pre).length = some (left (pre ++ mid)).length ∧
      X₂ x (right pre).length = some (right (pre ++ mid)).length

/-- The first text of two sequences of pieces
    (notation.tests.whitespace-insignificant). -/
theorem left_append (a b : List Seg) : left (a ++ b) = left a ++ left b := by simp [left]
/-- The second text of two sequences of pieces
    (notation.tests.whitespace-insignificant). -/
theorem right_append (a b : List Seg) : right (a ++ b) = right a ++ right b := by simp [right]
/-- The first text of a piece and more pieces
    (notation.tests.whitespace-insignificant). -/
theorem left_cons (s : Seg) (b : List Seg) : left (s :: b) = s.l ++ left b := by simp [left]
/-- The second text of a piece and more pieces
    (notation.tests.whitespace-insignificant). -/
theorem right_cons (s : Seg) (b : List Seg) : right (s :: b) = s.r ++ right b := by simp [right]
/-- The first text of no piece
    (notation.tests.whitespace-insignificant). -/
theorem left_nil : left [] = [] := rfl
/-- The second text of no piece
    (notation.tests.whitespace-insignificant). -/
theorem right_nil : right [] = [] := rfl
/-- The first text of code points
    (notation.tests.whitespace-insignificant). -/
theorem left_chars (l : List Nat) : left (l.map .c) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, left_cons, ih]; rfl
/-- The second text of code points
    (notation.tests.whitespace-insignificant). -/
theorem right_chars (l : List Nat) : right (l.map .c) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, right_cons, ih]; rfl

/-- The first text (sec-grammar-notation-semantics), as the input of Match. -/
def srcL (segs : List Seg) : Array Nat := (left segs).toArray
/-- The second text (sec-grammar-notation-semantics), as the input of Match. -/
def srcR (segs : List Seg) : Array Nat := (right segs).toArray

section
variable {segs : List Seg}

/-- A code point of the first text after some pieces
    (notation.tests.whitespace-insignificant). -/
theorem getL {pre post : List Seg} (h : segs = pre ++ post) (k : Nat) :
    (srcL segs)[(left pre).length + k]? = (left post)[k]? := by
  subst h
  simp [srcL, left_append, List.getElem?_append_right]

/-- A code point of the second text after some pieces
    (notation.tests.whitespace-insignificant). -/
theorem getR {pre post : List Seg} (h : segs = pre ++ post) (k : Nat) :
    (srcR segs)[(right pre).length + k]? = (right post)[k]? := by
  subst h
  simp [srcR, right_append, List.getElem?_append_right]

/-- The first code point of the first text after some pieces
    (notation.tests.whitespace-insignificant). -/
theorem getL0 {pre post : List Seg} (h : segs = pre ++ post) :
    (srcL segs)[(left pre).length]? = (left post)[0]? := by simpa using getL h 0
/-- The first code point of the second text after some pieces
    (notation.tests.whitespace-insignificant). -/
theorem getR0 {pre post : List Seg} (h : segs = pre ++ post) :
    (srcR segs)[(right pre).length]? = (right post)[0]? := by simpa using getR h 0

/-- A replaced run stands at the position `i` of the first text (notation.ws.in-tags). -/
def VarAt (segs : List Seg) (i : Nat) : Prop :=
  ∃ pre a b post, segs = pre ++ .w a b :: post ∧ i = (left pre).length

/-- Every piece has a code point in the first text (sec-white-space). -/
theorem Swap.l_ne (hs : Swap segs) {s : Seg} (h : s ∈ segs) : s.l ≠ [] := by
  cases s with
  | c n => simp [Seg.l]
  | w a b =>
    obtain ⟨p, q, hpq⟩ := List.append_of_mem h
    exact (hs.run _ _ _ _ hpq).1
/-- Every piece has a code point in the second text (sec-white-space). -/
theorem Swap.r_ne (hs : Swap segs) {s : Seg} (h : s ∈ segs) : s.r ≠ [] := by
  cases s with
  | c n => simp [Seg.r]
  | w a b =>
    obtain ⟨p, q, hpq⟩ := List.append_of_mem h
    exact (hs.run _ _ _ _ hpq).2.1

/-- A position of the first text between two pieces determines them (sec-white-space). -/
theorem Swap.split_unique (hs : Swap segs) {pre post pre' post' : List Seg}
    (h : segs = pre ++ post) (h' : segs = pre' ++ post')
    (hl : (left pre).length = (left pre').length) : pre = pre' ∧ post = post' := by
  have key : ∀ (l pre pre' post post' : List Seg), (∀ s ∈ l, s.l ≠ []) → l = pre ++ post →
      l = pre' ++ post' → (left pre).length = (left pre').length → pre = pre' ∧ post = post' := by
    intro l
    induction l with
    | nil =>
      intro pre pre' post post' _ h h' _
      simp at h h'
      simp [h, h']
    | cons s l ih =>
      intro pre pre' post post' hne h h' hl
      have hs := hne s (List.mem_cons_self ..)
      have hs' : 0 < s.l.length := List.length_pos_iff.mpr hs
      cases pre with
      | nil =>
        cases pre' with
        | nil => simp at h h'; exact ⟨rfl, by rw [← h, ← h']⟩
        | cons t q =>
          simp only [List.cons_append, List.cons.injEq] at h'
          rw [← h'.1, left_cons, List.length_append] at hl
          simp only [left_nil, List.length_nil] at hl
          exfalso; omega
      | cons t q =>
        cases pre' with
        | nil =>
          simp only [List.cons_append, List.cons.injEq] at h
          rw [← h.1, left_cons, List.length_append] at hl
          simp only [left_nil, List.length_nil] at hl
          exfalso; omega
        | cons t' q' =>
          simp only [List.cons_append, List.cons.injEq] at h h'
          rw [← h.1, ← h'.1, left_cons, left_cons, List.length_append, List.length_append] at hl
          obtain ⟨h1, h2⟩ := ih q q' post post' (fun s hs => hne s (List.mem_cons_of_mem _ hs))
            h.2 h'.2 (by omega)
          exact ⟨by rw [← h.1, ← h'.1, h1], h2⟩
  exact key segs pre pre' post post' (fun s h => hs.l_ne h) h h' hl

/-- The code points of a replaced run in the first text (sec-white-space). -/
theorem Swap.getA (_hs : Swap segs) {pre post : List Seg} {a b : List Nat}
    (h : segs = pre ++ .w a b :: post) {k : Nat} (hk : k < a.length) :
    (srcL segs)[(left pre).length + k]? = some a[k] := by
  rw [getL h, left_cons]
  simp [Seg.l, List.getElem?_append_left, hk]
/-- The code points of a replaced run in the second text (sec-white-space). -/
theorem Swap.getB (_hs : Swap segs) {pre post : List Seg} {a b : List Nat}
    (h : segs = pre ++ .w a b :: post) {k : Nat} (hk : k < b.length) :
    (srcR segs)[(right pre).length + k]? = some b[k] := by
  rw [getR h, right_cons]
  simp [Seg.r, List.getElem?_append_left, hk]

/-- White space stands where a replaced run stands (sec-white-space). -/
theorem Swap.varAt_ws (hs : Swap segs) {i : Nat} (h : VarAt segs i) : WsAt (srcL segs) i := by
  obtain ⟨pre, a, b, post, h, rfl⟩ := h
  obtain ⟨ha, -, hw, -⟩ := hs.run _ _ _ _ h
  have : 0 < a.length := List.length_pos_iff.mpr ha
  exact ⟨a[0], by simpa using hs.getA h this, hw _ (List.getElem_mem _)⟩

/-- After a replaced run, no replaced run stands (sec-white-space). -/
theorem Swap.after_run (hs : Swap segs) {pre post : List Seg} {a b : List Nat}
    (h : segs = pre ++ .w a b :: post) : ¬ VarAt segs (left (pre ++ [.w a b])).length := by
  rintro ⟨pre', a', b', post', h', hl⟩
  obtain ⟨-, h2⟩ := hs.split_unique (pre := pre ++ [.w a b]) (post := post) (by simp [h]) h' hl
  rcases hs.maximal _ _ _ _ h with rfl | ⟨n, rest, rfl, _⟩
  · cases h2
  · cases h2

/-- A replaced run and the piece at its position (sec-white-space). -/
theorem Swap.varAt_iff (hs : Swap segs) {pre post : List Seg} (h : segs = pre ++ post) :
    VarAt segs (left pre).length ↔ ∃ a b rest, post = .w a b :: rest := by
  constructor
  · rintro ⟨pre', a, b, post', h', hl⟩
    obtain ⟨-, rfl⟩ := hs.split_unique h h' hl
    exact ⟨a, b, post', rfl⟩
  · rintro ⟨a, b, rest, rfl⟩
    exact ⟨pre, a, b, rest, h, rfl⟩

/-! ## The runs that `_` and `__` match -/

/-- A run of white space is empty where no white space stands (sec-white-space-syntax). -/
theorem WsRun.refl {S : Array Nat} {i : Nat} (h : ¬ WsAt S i) : WsRun S i i :=
  ⟨Nat.le_refl _, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1), h⟩

/-- A run of white space goes through a white space code point (sec-white-space-syntax). -/
theorem WsRun.cons {S : Array Nat} {i j : Nat} (h : WsAt S i) (hr : WsRun S (i + 1) j) :
    WsRun S i j := by
  refine ⟨by have := hr.1; omega, fun k h1 h2 => ?_, hr.2.2⟩
  rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
  · exact hr.2.1 k h1 h2
  · exact h

/-- A run of white space goes through a list of white space code points (sec-white-space). -/
theorem WsRun.through {S : Array Nat} {j : Nat} : ∀ {n i : Nat}, (∀ k, k < n → WsAt S (i + k)) →
    WsRun S (i + n) j → WsRun S i j
  | 0, _, _, hr => by simpa using hr
  | n + 1, i, h, hr => by
    refine WsRun.cons (by simpa using h 0 (by omega)) (WsRun.through (n := n) (fun k hk => ?_) ?_)
    · have := h (k + 1) (by omega)
      rwa [show i + (k + 1) = i + 1 + k by omega] at this
    · rwa [show i + 1 + n = i + (n + 1) by omega]

/-- Corresponding positions begin corresponding runs of white space (sec-white-space-syntax). -/
theorem Swap.run_sim (hs : Swap segs) : ∀ (post pre : List Seg), segs = pre ++ post →
    ∃ mid post', post = mid ++ post' ∧
      WsRun (srcL segs) (left pre).length (left (pre ++ mid)).length ∧
      WsRun (srcR segs) (right pre).length (right (pre ++ mid)).length ∧
      (mid ≠ [] → (left pre).length < (left (pre ++ mid)).length ∧
        (right pre).length < (right (pre ++ mid)).length) := by
  intro post
  induction post with
  | nil =>
    intro pre h
    have h1 : ¬ WsAt (srcL segs) (left pre).length := by
      rintro ⟨c, hc, -⟩; rw [getL0 h] at hc; simp [left_nil] at hc
    have h2 : ¬ WsAt (srcR segs) (right pre).length := by
      rintro ⟨c, hc, -⟩; rw [getR0 h] at hc; simp [right_nil] at hc
    refine ⟨[], [], rfl, ?_, ?_, by simp⟩
    · rw [List.append_nil]; exact WsRun.refl h1
    · rw [List.append_nil]; exact WsRun.refl h2
  | cons s post ih =>
    intro pre h
    obtain ⟨mid, post', hp, r1, r2, -⟩ := ih (pre ++ [s]) (by simp [h])
    have hmem : s ∈ segs := by simp [h]
    have hl : 0 < s.l.length := List.length_pos_iff.mpr (hs.l_ne hmem)
    have hr : 0 < s.r.length := List.length_pos_iff.mpr (hs.r_ne hmem)
    have go : (∀ k, k < s.l.length → WsAt (srcL segs) ((left pre).length + k)) →
        (∀ k, k < s.r.length → WsAt (srcR segs) ((right pre).length + k)) →
        ∃ mid post', s :: post = mid ++ post' ∧
          WsRun (srcL segs) (left pre).length (left (pre ++ mid)).length ∧
          WsRun (srcR segs) (right pre).length (right (pre ++ mid)).length ∧
          (mid ≠ [] → (left pre).length < (left (pre ++ mid)).length ∧
            (right pre).length < (right (pre ++ mid)).length) := by
      intro h1 h2
      have e1 : (left (pre ++ [s])).length = (left pre).length + s.l.length := by
        simp [left_append, left_cons, left_nil]
      have e2 : (right (pre ++ [s])).length = (right pre).length + s.r.length := by
        simp [right_append, right_cons, right_nil]
      refine ⟨s :: mid, post', by simp [hp], ?_, ?_, fun _ => ⟨?_, ?_⟩⟩
      · have : pre ++ s :: mid = pre ++ [s] ++ mid := by simp
        rw [this]; exact WsRun.through h1 (e1 ▸ r1)
      · have : pre ++ s :: mid = pre ++ [s] ++ mid := by simp
        rw [this]; exact WsRun.through h2 (e2 ▸ r2)
      · simp only [left_append, left_cons, List.length_append]; omega
      · simp only [right_append, right_cons, List.length_append]; omega
    cases s with
    | c n =>
      by_cases hn : WhiteSpace n
      · refine go (fun k hk => ⟨n, ?_, hn⟩) (fun k hk => ⟨n, ?_, hn⟩)
        · have : k = 0 := by simpa [Seg.l] using hk
          subst this
          rw [Nat.add_zero, getL0 h, left_cons]; rfl
        · have : k = 0 := by simpa [Seg.r] using hk
          subst this
          rw [Nat.add_zero, getR0 h, right_cons]; rfl
      · have h1 : ¬ WsAt (srcL segs) (left pre).length := by
          rintro ⟨c, hc, hw⟩
          rw [getL0 h, left_cons] at hc
          simp [Seg.l] at hc
          exact hn (hc ▸ hw)
        have h2 : ¬ WsAt (srcR segs) (right pre).length := by
          rintro ⟨c, hc, hw⟩
          rw [getR0 h, right_cons] at hc
          simp [Seg.r] at hc
          exact hn (hc ▸ hw)
        refine ⟨[], .c n :: post, rfl, ?_, ?_, by simp⟩
        · rw [List.append_nil]; exact WsRun.refl h1
        · rw [List.append_nil]; exact WsRun.refl h2
    | w a b =>
      obtain ⟨-, -, ha, hb⟩ := hs.run _ _ _ _ h
      refine go (fun k hk => ⟨a[k]'hk, hs.getA h hk, ha _ (List.getElem_mem _)⟩)
        (fun k hk => ⟨b[k]'hk, hs.getB h hk, hb _ (List.getElem_mem _)⟩)

end

end SvelteSyntax.Pkg00Front03
