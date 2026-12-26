/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-08: the search of IsTypeScriptSource (sec-istypescriptsource) over a
  whole text.

  `Decides` is the search as a relation: comments are skipped, and the first start tag that R matches decides with
  its value. `isTs_iff` says that `isTs` is it. `Passes` are the texts before that start tag, whatever they are in the
  component, and `LangTag` the start tags in which R captures a given value. The requirements source.ts.* are then
  statements about texts, at the end.
-/
import SvelteSyntax.Pkg01SourceText08Shape

namespace SvelteSyntax.Pkg01SourceText08

open SvelteSyntax SvelteSyntax.Pkg00Front03
open SvelteSyntax.Pkg00Front01 (WhiteSpace)

/-- `<!--` -/
def commentOpen : List Nat := [60, 33, 45, 45]
/-- `-->` -/
def commentEnd : List Nat := [45, 45, 62]
/-- The value that gives [TS] (sec-istypescriptsource step 2.d.i). -/
def tsText : List Nat := [116, 115]

/-- **A comment with the content `c` ends where it is written to end**: no `-->` begins in `c` (sec-istypescriptsource, `[^]*?-->`). -/
def NoEnd (c : List Nat) : Prop := ∀ x y, c ++ commentEnd = x ++ commentEnd ++ y → c.length ≤ x.length

theorem comment_iff {s r : List Nat} : comment s = some r ↔ ∃ c, NoEnd c ∧ s = commentOpen ++ c ++ commentEnd ++ r := by
  have key : ∀ (s r : List Nat), afterComment s = some r ↔ ∃ c, NoEnd c ∧ s = c ++ commentEnd ++ r := by
    intro s
    induction s with
    | nil => intro r; constructor
             · intro h; cases h
             · rintro ⟨c, -, h⟩; cases c <;> simp [commentEnd] at h
    | cons d s ih =>
      intro r
      unfold afterComment
      split
      · rename_i h
        obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp h
        have ht : d :: s = commentEnd ++ t := ht.symm
        have hd : s.drop 2 = t := by
          simp only [commentEnd, List.cons_append, List.nil_append, List.cons.injEq] at ht; rw [ht.2]; rfl
        rw [hd]
        constructor
        · rintro ⟨⟩
          exact ⟨[], fun x y _ => Nat.zero_le _, ht⟩
        · rintro ⟨c, hc, h1⟩
          have h2 : c = [] := by
            apply Classical.byContradiction
            intro hn
            have h3 : ∃ y, c ++ commentEnd = commentEnd ++ y := by
              have h4 : c ++ commentEnd ++ r = commentEnd ++ t := by rw [← h1, ht]
              rcases List.append_eq_append_iff.mp h4 with ⟨k, h5, h6⟩ | ⟨k, h5, h6⟩
              · have : k = [] := by
                  have := congrArg List.length h5
                  simp only [List.length_append] at this
                  cases c with
                  | nil => exact absurd rfl hn
                  | cons _ _ => simp only [List.length_cons] at this; omega
                exact ⟨[], by rw [this] at h5; simpa using h5.symm⟩
              · exact ⟨k, h5⟩
            obtain ⟨y, h3⟩ := h3
            have := hc [] y (by simpa using h3)
            exact hn (List.length_eq_zero_iff.mp (by simpa using this))
          subst h2
          rw [ht] at h1
          simp only [List.nil_append] at h1
          rw [List.append_cancel_left h1]
      · rename_i h
        rw [ih]
        have hno : ∀ y, d :: s ≠ commentEnd ++ y := fun y e =>
          h (List.isPrefixOf_iff_prefix.mpr ⟨y, e.symm⟩)
        constructor
        · rintro ⟨c, hc, rfl⟩
          refine ⟨d :: c, ?_, rfl⟩
          intro x y h1
          cases x with
          | nil =>
            exfalso
            refine hno (y ++ r) ?_
            rw [← List.cons_append, ← List.cons_append, h1]; simp
          | cons e x =>
            simp only [List.cons_append, List.cons.injEq] at h1
            have := hc x y h1.2
            simpa using this
        · rintro ⟨c, hc, h1⟩
          cases c with
          | nil => exact absurd (by simpa using h1) (hno r)
          | cons e c =>
            simp only [List.cons_append, List.cons.injEq] at h1
            refine ⟨c, fun x y h2 => ?_, h1.2⟩
            have := hc (e :: x) y (by simp only [List.cons_append, List.cons.injEq, true_and]; exact h2)
            simpa using this
  unfold comment
  rw [← isPrefixOf_eat]
  constructor
  · intro h
    split at h
    · rename_i h1
      obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp h1
      obtain ⟨c, hc, h2⟩ := (key _ _).mp (by simpa using h)
      exact ⟨c, hc, by rw [h2]; simp [commentOpen]⟩
    · cases h
  · rintro ⟨c, hc, rfl⟩
    have h1 : [60, 33, 45, 45].isPrefixOf (commentOpen ++ c ++ commentEnd ++ r) = true :=
      List.isPrefixOf_iff_prefix.mpr ⟨c ++ commentEnd ++ r, by simp [commentOpen]⟩
    rw [ite_eq_left h1]
    have h2 : (commentOpen ++ c ++ commentEnd ++ r).drop [60, 33, 45, 45].length = c ++ commentEnd ++ r := by simp [commentOpen]
    rw [h2]
    exact (key _ _).mpr ⟨c, hc, rfl⟩

theorem comment_of {c r : List Nat} (hc : NoEnd c) : comment (commentOpen ++ c ++ commentEnd ++ r) = some r :=
  comment_iff.mpr ⟨c, hc, rfl⟩

/-! ## The search -/

/-- **The search of IsTypeScriptSource** (sec-istypescriptsource step 2), from the start of a text to its end: the outcome is the value that the
    first match outside comments captures, or `none` when there is no such match.

    * `done`: the end of the text;
    * `comment`: a match of the first alternative, after which the search goes on;
    * `tag`: a match of the second alternative, which decides;
    * `skip`: R does not match here, and the search goes on at the next code point. -/
inductive Decides : List Nat → Option (List Nat) → Prop
  | done : Decides [] none
  | comment {c r : List Nat} {o : Option (List Nat)} : NoEnd c → Decides r o → Decides (commentOpen ++ c ++ commentEnd ++ r) o
  | tag {s v : List Nat} : captured s = some v → Decides s (some v)
  | skip {d : Nat} {s : List Nat} {o : Option (List Nat)} : (∀ c r, NoEnd c → d :: s ≠ commentOpen ++ c ++ commentEnd ++ r) →
      captured (d :: s) = none → Decides s o → Decides (d :: s) o

theorem comment_none {s : List Nat} : comment s = none ↔ ∀ c r, NoEnd c → s ≠ commentOpen ++ c ++ commentEnd ++ r := by
  constructor
  · intro h c r hc e
    rw [comment_iff.mpr ⟨c, hc, e⟩] at h; cases h
  · intro h
    cases h1 : comment s with
    | none => rfl
    | some r => obtain ⟨c, hc, e⟩ := comment_iff.mp h1; exact absurd e (h c r hc)

/-- A start tag of a script is no comment. -/
theorem captured_comment {s v : List Nat} (h : captured s = some v) : comment s = none := by
  obtain ⟨r, rfl⟩ := captured_start h
  rw [comment_none]
  intro c r' _ e
  simp [scriptOpen, commentOpen] at e

/-- The search is a function of the text. -/
theorem Decides.unique {s : List Nat} {o o' : Option (List Nat)} (h : Decides s o) (h' : Decides s o') : o = o' := by
  induction h generalizing o' with
  | done =>
    generalize hs : ([] : List Nat) = s at h'
    cases h' with
    | done => rfl
    | comment => simp [commentOpen] at hs
    | tag h => subst hs; obtain ⟨r, e⟩ := captured_start h; simp [scriptOpen] at e
    | skip => cases hs
  | @comment c r o hc h ih =>
    generalize hs : commentOpen ++ c ++ commentEnd ++ r = s at h'
    cases h' with
    | done => simp [commentOpen] at hs
    | @comment c' r' _ hc' h' =>
      have h1 := comment_of hc (r := r)
      rw [hs, comment_of hc' (r := r')] at h1
      cases h1; exact ih h'
    | tag h => rw [← hs] at h; have := captured_comment h; rw [comment_of hc (r := r)] at this; cases this
    | skip h => exact absurd hs.symm (h c r hc)
  | @tag s v h =>
    cases h' with
    | done => obtain ⟨r, e⟩ := captured_start h; simp [scriptOpen] at e
    | @comment c r _ hc _ => have := captured_comment h; rw [comment_of hc (r := r)] at this; cases this
    | tag h' => rw [← h, h']
    | skip _ h' _ => rw [h] at h'; cases h'
  | @skip d s o hn hc h ih =>
    generalize hs : d :: s = s' at h'
    cases h' with
    | done => cases hs
    | @comment c r _ hc _ => exact absurd hs (hn c r hc)
    | tag h' => rw [← hs, hc] at h'; cases h'
    | skip _ _ h' => cases hs; exact ih h'

/-- **`isTs` is the search** (sec-istypescriptsource step 2): it is true exactly when the first match of R outside comments captures
    `ts`; and the search always has an outcome. -/
theorem decides_isTs : ∀ (n : Nat) (s : List Nat), s.length ≤ n → ∃ o, Decides s o ∧ (isTs s = true ↔ o = some tsText) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hs)
    exact ⟨none, .done, by simp [isTs, isTsFrom]⟩
  | succ n ih =>
    intro s hs
    cases s with
    | nil => exact ⟨none, .done, by simp [isTs, isTsFrom]⟩
    | cons d s =>
      rw [isTs_step]
      cases h : comment (d :: s) with
      | some r =>
        have hl := (comment_length h).1
        obtain ⟨o, h1, h2⟩ := ih r (by simp only [List.length_cons] at hs hl; omega)
        obtain ⟨c, hc, e⟩ := comment_iff.mp h
        exact ⟨o, by rw [e]; exact .comment hc h1, h2⟩
      | none =>
        cases hc : captured (d :: s) with
        | some v => exact ⟨some v, .tag hc, by simp [tsText]⟩
        | none =>
          obtain ⟨o, h1, h2⟩ := ih s (by simpa using hs)
          exact ⟨o, .skip (comment_none.mp h) hc h1, h2⟩

/-- **`isTs` is the search** (sec-istypescriptsource): the first match of R that is not a comment captures `ts`. -/
theorem isTs_iff {s : List Nat} : isTs s = true ↔ Decides s (some tsText) := by
  obtain ⟨o, h1, h2⟩ := decides_isTs s.length s (Nat.le_refl _)
  rw [h2]
  exact ⟨fun h => h ▸ h1, fun h => h1.unique h⟩

/-! ## What comes before the deciding start tag -/

theorem isTs_skip {d : Nat} {s : List Nat} (h1 : comment (d :: s) = none) (h2 : captured (d :: s) = none) : isTs (d :: s) = isTs s := by
  rw [isTs_step, h1, h2]

theorem isTs_other {d : Nat} {s : List Nat} (h : d ≠ 60) : isTs (d :: s) = isTs s := by
  refine isTs_skip (comment_none.mpr fun c r _ e => ?_) ?_
  · simp only [commentOpen, List.cons_append, List.cons.injEq] at e; exact h e.1
  · cases h1 : captured (d :: s) with
    | none => rfl
    | some v =>
      obtain ⟨r, e⟩ := captured_start h1
      simp only [scriptOpen, List.cons_append, List.cons.injEq] at e; exact absurd e.1 h

theorem isTs_others {a s : List Nat} (h : 60 ∉ a) : isTs (a ++ s) = isTs s := by
  induction a with
  | nil => rfl
  | cons d a ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, isTs_other (Ne.symm h.1), ih h.2]

/-- R does not match at a `<script` that it does not capture, whatever is in the tag; the search goes on in it. -/
theorem isTs_script {s : List Nat} (h : captured (scriptOpen ++ s) = none) : isTs (scriptOpen ++ s) = isTs s := by
  have e : scriptOpen ++ s = 60 :: ([115, 99, 114, 105, 112, 116] ++ s) := rfl
  rw [e] at h ⊢
  rw [isTs_skip (comment_none.mpr fun c r _ e => by simp [commentOpen] at e) h, isTs_others (by simp)]

/-- **A text in which nothing decides** (sec-istypescriptsource): any code points at which neither `<!--` nor `<script` with
    white space begins, comments with any content, and start tags of scripts without `lang=`, such as
    `<script context="module">`. It says
    nothing about what the text is in the component: markup, a script, a string literal, an attribute value. -/
inductive Passes : List Nat → Prop
  | nil : Passes []
  | char {c : Nat} {p : List Nat} : (∀ r, c :: p ≠ commentOpen ++ r) → (∀ d r, WhiteSpace d → c :: p ≠ scriptOpen ++ d :: r) → Passes p → Passes (c :: p)
  | comment {c p : List Nat} : NoEnd c → Passes p → Passes (commentOpen ++ c ++ commentEnd ++ p)
  | script {b p : List Nat} : Closed b → NoLang b → Passes (b ++ 62 :: p) → Passes (scriptOpen ++ b ++ 62 :: p)

/-- What follows a passed text begins with `<`, or is empty; so no match begins in the passed text and ends after it. -/
def Fresh (t : List Nat) : Prop := t = [] ∨ t.head? = some 60

theorem fresh_split {w p t r : List Nat} (hw : 60 ∉ w) (ht : Fresh t) (h : p ++ t = w ++ r) : ∃ r', p = w ++ r' := by
  rcases List.append_eq_append_iff.mp h with ⟨k, h1, h2⟩ | ⟨k, h1, -⟩
  · cases k with
    | nil => exact ⟨[], by simpa using h1.symm⟩
    | cons c k =>
      rcases ht with rfl | ht
      · cases h2
      · rw [h2] at ht
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at ht
        exact absurd (by rw [h1, ht]; simp) hw
  · exact ⟨k, h1⟩

/-- **The search goes on after a passed text as if it were not there** (sec-istypescriptsource). -/
theorem Passes.isTs {p t : List Nat} (h : Passes p) (ht : Fresh t) : Pkg00Front03.isTs (p ++ t) = Pkg00Front03.isTs t := by
  induction h with
  | nil => rfl
  | @char c p h1 h2 _ ih =>
    rw [List.cons_append, isTs_skip ?_ ?_, ih]
    · rw [comment_none]
      intro c' r _ e
      simp only [commentOpen, List.cons_append, List.nil_append, List.cons.injEq, List.append_assoc] at e
      obtain ⟨r', h3⟩ := fresh_split (w := [33, 45, 45]) (by simp) ht e.2
      exact h1 r' (by rw [h3, e.1]; rfl)
    · cases h3 : captured (c :: (p ++ t)) with
      | none => rfl
      | some v =>
        obtain ⟨d, x, t', hd, e, -⟩ := captured_spec h3
        have e : c :: (p ++ t) = 60 :: ([115, 99, 114, 105, 112, 116, d] ++ (x ++ langOpen ++ t')) := by rw [e]; simp [scriptOpen]
        simp only [List.cons.injEq] at e
        have h60 : d ≠ 60 := by rintro rfl; exact absurd (isWs_iff.mpr hd) (by decide)
        obtain ⟨r', h4⟩ := fresh_split (w := [115, 99, 114, 105, 112, 116, d]) (by simp [Ne.symm h60]) ht e.2
        exact absurd (by rw [h4, e.1]; rfl) (h2 d r' hd)
  | @comment c p hc _ ih =>
    have e : commentOpen ++ c ++ commentEnd ++ p ++ t = commentOpen ++ c ++ commentEnd ++ (p ++ t) := by simp
    have h1 := comment_of hc (r := p ++ t)
    rw [e, ← ih]
    rw [show commentOpen ++ c ++ commentEnd ++ (p ++ t) = 60 :: ([33, 45, 45] ++ c ++ commentEnd ++ (p ++ t)) from rfl] at h1 ⊢
    rw [isTs_step, h1]
  | @script b p hb hl _ ih =>
    have h1 := captured_none (rest := p ++ t) hb fun x t' e => absurd e (hl x t')
    have e : scriptOpen ++ b ++ 62 :: p ++ t = scriptOpen ++ (b ++ 62 :: (p ++ t)) := by simp
    rw [List.append_assoc] at h1
    rw [e, isTs_script h1, ← ih]; simp

/-- A text without `<` passes. -/
theorem Passes.plain {a p : List Nat} (h : 60 ∉ a) (hp : Passes p) : Passes (a ++ p) := by
  induction a with
  | nil => exact hp
  | cons d a ih =>
    simp only [List.mem_cons, not_or] at h
    refine .char (fun r e => ?_) (fun _ r _ e => ?_) (ih h.2)
    · simp only [commentOpen, List.cons_append, List.cons.injEq] at e; exact h.1 e.1.symm
    · simp only [scriptOpen, List.cons_append, List.cons.injEq] at e; exact h.1 e.1.symm

/-! ## The start tags that decide -/

/-- `lang=` is written with the value `v`: `"v"`, `'v'`, or `v` followed by U+0020 or `>` (source.ts.lang-attribute). `b` is what
    follows in the start tag. -/
inductive Written (v : List Nat) : List Nat → List Nat → Prop
  | quoted {q : Nat} {b : List Nat} : q = 34 ∨ q = 39 → Written v (q :: v ++ [q]) b
  | unquoted {b : List Nat} : b = [] ∨ b.head? = some 32 → Written v v b

/-- **A start tag of a script in which R captures the value `v`** (sec-istypescriptsource), from `<script` to the first `>` after `lang=`.

    * `first`: no `>` stands before `lang=`; `x` is any other text, so `lang=` can end the name of another attribute;
    * `behind`: a `>` stands in the value of an attribute before `lang=`, and all attributes before `lang` have a value.

    No other `lang=` follows. -/
inductive LangTag (v : List Nat) : List Nat → Prop
  | first {w x l b : List Nat} : w ≠ [] → (∀ c ∈ w, WhiteSpace c) → 62 ∉ x → Written v l b → 62 ∉ b → NoLang (l ++ b) →
      LangTag v (scriptOpen ++ w ++ x ++ langOpen ++ l ++ b ++ [62])
  | behind {w p p₁ p₂ l b : List Nat} : w ≠ [] → (∀ c ∈ w, WhiteSpace c) → Valued p → (∀ c, p.head? = some c → ¬ WhiteSpace c) →
      p = p₁ ++ 62 :: p₂ → NoLang p₁ → (∀ c ∈ v, ¬ WhiteSpace c) → Written v l b → Closed b → NoLang (l ++ b) →
      LangTag v (scriptOpen ++ w ++ p ++ langOpen ++ l ++ b ++ [62])

theorem Written.value {v l b rest : List Nat} (h : Written v l b) (h0 : v ≠ []) (hv : ∀ c ∈ v, valueChar c = true) :
    LangValue (l ++ b ++ 62 :: rest) v := by
  cases h with
  | @quoted q _ hq => exact .quoted (z := b ++ 62 :: rest) hq h0 hv (by simp) (by simp)
  | unquoted hb =>
    refine .unquoted (z := b ++ 62 :: rest) h0 hv ?_ (by simp) (by simp)
    intro c hc
    cases b with
    | nil => cases hc; rfl
    | cons d b => cases hc; rcases hb with hb | hb <;> cases hb; rfl

theorem isWs_gt : ¬ WhiteSpace 62 := fun h => absurd (isWs_iff.mpr h) (by decide)

theorem quoted_gt {q : Nat} {v : List Nat} (hq : q = 34 ∨ q = 39) (hv : 62 ∉ v) : 62 ∉ q :: v ++ [q] := by
  intro h
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · omega
  · exact hv h
  · omega

/-- What remains after `lang=`, a value and white space is in the rest of the start tag. -/
theorem tsAttr_written {v l b rest r : List Nat} (h : Written v l b) (hv : ∀ c ∈ v, valueChar c = true) (hws : ∀ c ∈ v, ¬ WhiteSpace c)
    (hr : r ∈ tsAttr (langOpen ++ (l ++ b ++ 62 :: rest))) :
    ∃ u m, b = u ++ m ∧ r = m ++ 62 :: rest := by
  have hv62 : 62 ∉ v := fun h => by have := hv 62 h; simp [valueChar] at this
  have hl62 : 62 ∉ l := by
    cases h with
    | quoted hq => exact quoted_gt hq hv62
    | unquoted _ => exact hv62
  obtain ⟨s1, h1, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨s2, h2, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨s3, h3, h4⟩ := List.mem_flatMap.mp hr
  rw [eat_mem] at h2
  subst h2
  obtain ⟨d, u, h1, hd, hu⟩ := many1_mem.mp h1
  have hu : 61 ∉ d :: u := by
    intro hc
    rcases List.mem_cons.mp hc with hc | hc
    · rw [← hc] at hd; simp at hd
    · have := hu 61 hc; simp at this
  have h5 := (split_at (a := [108, 97, 110, 103]) (b := d :: u) (c := 61) (x := l ++ b ++ 62 :: rest) (y := s2) (by simp) hu
    (by simpa [langOpen] using h1)).2
  subst h5
  obtain ⟨d2, u2, rfl, h6, h7⟩ := many1_mem.mp h4
  have hws2 : ∀ c ∈ d2 :: u2, WhiteSpace c := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact isWs_iff.mp h6
    · exact isWs_iff.mp (h7 c hc)
  have h62 : 62 ∉ d2 :: u2 := fun h => isWs_gt (hws2 _ h)
  have quoted : ∀ p, p = 34 ∨ p = 39 → d2 :: u2 ++ r ∈ quotedValue p (l ++ b ++ 62 :: rest) → ∃ u m, b = u ++ m ∧ r = m ++ 62 :: rest := by
    intro p hp h8
    obtain ⟨x, h9, h8⟩ := List.mem_flatMap.mp h8
    obtain ⟨y, h10, h11⟩ := List.mem_flatMap.mp h8
    obtain ⟨z, h12, h13⟩ := many_mem.mp h10
    rw [eat_mem] at h9 h11
    subst h11 h12
    have hz : p ∉ z := fun h => by have := h13 p h; simp at this
    cases h with
    | @quoted q _ hq =>
      simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h9
      obtain ⟨rfl, h9⟩ := h9
      have hqv : q ∉ v := fun h => by have := hv q h; rcases hq with rfl | rfl <;> simp [valueChar] at this
      have h14 := (split_at hqv hz h9).2
      obtain ⟨m, h15, h16⟩ := cut_gt (k := d2 :: u2) (r := r) (by simpa using h14) h62
      exact ⟨_, m, h15, h16⟩
    | unquoted hb =>
      exfalso
      cases v with
      | nil =>
        cases b with
        | nil => simp at h9; omega
        | cons c b =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h9
          rcases hb with hb | hb <;> cases hb; omega
      | cons c v =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h9
        have := hv c (by simp)
        rw [h9.1] at this; rcases hp with rfl | rfl <;> simp [valueChar] at this
  simp only [List.mem_append] at h3
  rcases h3 with (h3 | h3) | h3
  · exact quoted _ (.inl rfl) h3
  · exact quoted _ (.inr rfl) h3
  · obtain ⟨d3, u3, h8, h9, h10⟩ := many1_mem.mp h3
    have h11 : ∀ c ∈ d3 :: u3, c ≠ 62 := by
      intro c hc
      have : (c != 62 && !Pkg00Front03.isWs c) = true := by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact h9
        · exact h10 c hc
      simp at this; exact this.1
    have h12 : l ++ (b ++ 62 :: rest) = (d3 :: u3 ++ d2 :: u2) ++ r := by simpa using h8
    rcases List.append_eq_append_iff.mp h12 with ⟨k, h13, h14⟩ | ⟨k, h13, h14⟩
    · have hk : 62 ∉ k := by
        intro h
        have : 62 ∈ d3 :: u3 ++ d2 :: u2 := by rw [h13]; simp [h]
        rcases List.mem_append.mp this with h | h
        · exact h11 _ h rfl
        · exact h62 h
      obtain ⟨m, h15, h16⟩ := cut_gt h14 hk
      exact ⟨k, m, h15, h16⟩
    · exfalso
      have h15 : d2 ∈ l := by rw [h13]; simp
      have h16 := hws2 d2 (by simp)
      cases h with
      | @quoted q _ hq =>
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h15
        have hqw : ¬ WhiteSpace q := fun h => absurd (isWs_iff.mpr h) (by rcases hq with rfl | rfl <;> decide)
        rcases h15 with rfl | h15 | rfl
        · exact hqw h16
        · exact hws _ h15 h16
        · exact hqw h16
      | unquoted _ => exact hws _ h15 h16

theorem NoLang.none {b rest : List Nat} (h : NoLang b) : langs (b ++ 62 :: rest) = [] := by
  rw [langs_nil]
  intro t v e
  exfalso
  rcases List.append_eq_append_iff.mp e with ⟨k, h1, h2⟩ | ⟨k, h1, -⟩
  · cases k with
    | nil => exact h [] [] (by simpa using h1.symm)
    | cons c k =>
      simp only [List.cons_append, List.cons.injEq] at h2
      have : (62 : Nat) ∈ langOpen := by rw [h1]; simp [← h2.1]
      simp [langOpen] at this
  · exact h [] k (by simpa using h1)

/-- **R captures the value of such a start tag, whatever follows it** (sec-istypescriptsource). -/
theorem LangTag.captured {v tag rest : List Nat} (h : LangTag v tag) (h0 : v ≠ []) (hv : ∀ c ∈ v, valueChar c = true) :
    captured (tag ++ rest) = some v := by
  have hv62 : 62 ∉ v := fun h => by have := hv 62 h; simp [valueChar] at this
  cases h with
  | @first w x l b hw hws hx hl hb hn =>
    have hl62 : 62 ∉ l := by
      cases hl with
      | quoted hq => exact quoted_gt hq hv62
      | unquoted _ => exact hv62
    have := captured_last (rest := rest) (t := l ++ b) hw (fun c h => isWs_iff.mpr (hws c h)) hx (by simp [hl62, hb])
      (hl.value h0 hv) (by
        intro x' t' e hlt v' _
        have e' : x ++ (langOpen ++ (l ++ b)) = x' ++ (langOpen ++ t') := by simpa using e
        rcases List.append_eq_append_iff.mp e' with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
        · cases k with
          | nil => rw [h1] at hlt; simp at hlt
          | cons c k =>
            -- a second `lang=` begins after the `l` of the first
            simp only [langOpen, List.cons_append, List.nil_append, List.cons.injEq] at h2
            have h3 : NoLang (97 :: 110 :: 103 :: 61 :: (l ++ b)) :=
              ((((hn.cons (by decide)).cons (by decide)).cons (by decide)).cons (by decide))
            exact h3 k t' (by rw [h2.2]; simp [langOpen])
        · rw [h1] at hlt; simp only [List.length_append] at hlt; omega)
    simpa using this
  | @behind w p p₁ p₂ l b hw hws hp hh hpp hp₁ hvw hl hb hn =>
    have := captured_chain (t := l ++ b ++ 62 :: rest) hw hws hp hh (hl.value h0 hv) (by
        intro x t' e hx v' _
        rw [hpp] at e
        have e : p₁ ++ (62 :: (p₂ ++ langOpen ++ (l ++ b ++ 62 :: rest))) = (x ++ langOpen) ++ t' := by simpa using e
        rcases List.append_eq_append_iff.mp e with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
        · cases k with
          | nil => exact hp₁ x [] (by simpa using h1.symm)
          | cons c k =>
            simp only [List.cons_append, List.cons.injEq] at h2
            have : 62 ∈ x ++ langOpen := by rw [h1]; simp [← h2.1]
            simp only [List.mem_append] at this
            rcases this with h | h
            · exact hx h
            · simp [langOpen] at h
        · exact hp₁ x k h1) (by
        intro n r hr
        obtain ⟨u, m, rfl, rfl⟩ := tsAttr_written hl hv hvw hr
        rw [List.flatMap_eq_nil_iff]
        intro r hr
        obtain ⟨u', m', rfl, rfl⟩ := tsAttrs_closed n hb.right hr
        have h1 : NoLang m' := by
          have : l ++ (u ++ (u' ++ m')) = (l ++ u ++ u') ++ m' := by simp
          rw [this] at hn; exact hn.right
        exact h1.none)
    simpa using this

end SvelteSyntax.Pkg01SourceText08
