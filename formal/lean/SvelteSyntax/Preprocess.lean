/-
  Annex D.4 (SvelteSyntax): the source text as code points (sec-source-text-encoding) and
  PreprocessComponentSource (sec-preprocesscomponentsource): the removal of a leading U+FEFF and
  of trailing white space before the grammar is matched (sec-grammar-notation-goal).
  See spec/93-annex-d-formal/04-syntax.md (sec-annex-d-syntax-preprocessing).
-/
import SvelteSyntax.Text

namespace SvelteSyntax

/-- Whether a UTF-16 code unit is a leading (high) or trailing (low) surrogate (ECMA-262 6.1.4) (sec-source-text-encoding). -/
def isLeadSurrogate (u : Nat) : Bool := 0xD800 ≤ u && u ≤ 0xDBFF
/-- Whether a UTF-16 code unit is a trailing (low) surrogate (ECMA-262 6.1.4) (sec-source-text-encoding). -/
def isTrailSurrogate (u : Nat) : Bool := 0xDC00 ≤ u && u ≤ 0xDFFF

/-- The code points of an ECMAScript String value given as UTF-16 code units, as ECMA-262 6.1.4
    interprets them (CodePointAt): a leading surrogate followed by a trailing surrogate is one code
    point; every other code unit, including a lone surrogate, is the code point of the same value
    (sec-source-text-encoding). -/
def utf16ToCps : List Nat → List Nat
  | [] => []
  | [u] => [u]
  | u :: v :: rest =>
    if isLeadSurrogate u && isTrailSurrogate v then
      ((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000) :: utf16ToCps rest
    else u :: utf16ToCps (v :: rest)

/-- **Code units that are not surrogates are code points** (sec-source-text-encoding). -/
theorem utf16ToCps_noSurrogates (us : List Nat) (h : ∀ u ∈ us, isLeadSurrogate u = false) :
    utf16ToCps us = us := by
  induction us using utf16ToCps.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 u v rest hc ih =>
    simp [h u (by simp)] at hc
  | case4 u v rest hc ih =>
    rw [utf16ToCps]
    simp only [hc, Bool.false_eq_true, ite_false]
    rw [ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]

/-- **A surrogate pair is one code point** (ECMA-262 6.1.4) (sec-source-text-encoding). -/
theorem utf16ToCps_pair (u v : Nat) (rest : List Nat) (hu : isLeadSurrogate u = true)
    (hv : isTrailSurrogate v = true) :
    utf16ToCps (u :: v :: rest) =
      ((u - 0xD800) * 0x400 + (v - 0xDC00) + 0x10000) :: utf16ToCps rest := by
  rw [utf16ToCps]; simp [hu, hv]

/-- **A lone surrogate is a code point** of the source text (sec-source-text-encoding): a trailing
    surrogate that does not follow a leading one is kept as it is. -/
theorem utf16ToCps_loneTrail (v : Nat) (rest : List Nat) (hv : isLeadSurrogate v = false) :
    (utf16ToCps (v :: rest)).head? = some v := by
  cases rest with
  | nil => rfl
  | cons w rest => rw [utf16ToCps]; simp [hv]

/-- **A lone leading surrogate is a code point** of the source text (sec-source-text-encoding): a
    leading surrogate that is not followed by a trailing surrogate (or that is the last code
    unit) is kept as it is. With `utf16ToCps_loneTrail`, every code unit that does not begin a
    surrogate pair is a code point. -/
theorem utf16ToCps_loneLead (u : Nat) (rest : List Nat)
    (hv : ∀ v, rest.head? = some v → isTrailSurrogate v = false) :
    (utf16ToCps (u :: rest)).head? = some u := by
  cases rest with
  | nil => rfl
  | cons w rest =>
    have hw := hv w rfl
    rw [utf16ToCps]; simp [hw]

/-- The result of PreprocessComponentSource (sec-preprocesscomponentsource): [[Text]] (the text
    after step 1) and [[Source]] (after step 3), as code points. -/
structure Preprocessed where
  text : List Nat
  source : List Nat
deriving Repr

/-- `String.prototype.trimEnd` on code points (sec-preprocesscomponentsource step 3): remove the
    trailing WhiteSpace and LineTerminator code points. -/
def trimEndWs (l : List Nat) : List Nat :=
  (l.reverse.dropWhile isWs).reverse

/-- PreprocessComponentSource(text) (sec-preprocesscomponentsource). -/
def preprocess (input : List Nat) : Preprocessed :=
  let text := match input with
    | 0xFEFF :: rest => rest
    | l => l
  { text, source := trimEndWs text }

/-- **A single leading U+FEFF is removed, and nothing else by step 1** (source.bom.leading,
    source.bom.not-elsewhere). -/
theorem preprocess_text (input : List Nat) :
    (preprocess input).text = if input.head? = some 0xFEFF then input.tail else input := by
  unfold preprocess
  split
  · simp
  · rename_i h
    cases input with
    | nil => simp
    | cons c rest =>
      by_cases hc : c = 0xFEFF
      · subst hc; exact absurd rfl (h rest)
      · simp [hc]

/-- **Only the first U+FEFF is removed**: `FEFF FEFF` keeps the second (source.bom.not-elsewhere). -/
theorem preprocess_bom_once (rest : List Nat) :
    (preprocess (0xFEFF :: 0xFEFF :: rest)).text = 0xFEFF :: rest := rfl

/-- **Preprocessing removes no code point but the first** (source.bom.not-elsewhere): every code
    point of the input after the first, in particular every U+FEFF that is not the first code
    point, is in [[Text]] at the same position, less one when a leading U+FEFF was removed. -/
theorem preprocess_not_elsewhere (input : List Nat) (i : Nat) (hi : 1 ≤ i) :
    (preprocess input).text[i - (if input.head? = some 0xFEFF then 1 else 0)]? = input[i]? := by
  rw [preprocess_text]
  cases input with
  | nil => simp
  | cons c rest =>
    by_cases hc : c = 0xFEFF
    · subst hc; simp only [List.head?_cons, ite_true, List.tail_cons]
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      simp
    · simp [hc]

/-- **[[Source]] is [[Text]] without trailing white space** (sec-preprocesscomponentsource step
    3, source.trailing-whitespace): [[Text]] is [[Source]] followed by white space only, so that
    every position of [[Source]] is the same position of [[Text]] (sec-source-text-encoding). -/
theorem preprocess_suffix (input : List Nat) :
    ∃ suffix, (preprocess input).text = (preprocess input).source ++ suffix ∧
      ∀ c ∈ suffix, isWs c = true := by
  refine ⟨((preprocess input).text.reverse.takeWhile isWs).reverse, ?_, ?_⟩
  · simp only [preprocess, trimEndWs]
    generalize (match input with | 0xFEFF :: rest => rest | l => l) = t
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · intro c hc
    rw [List.mem_reverse] at hc
    have := (List.all_eq_true.mp (List.all_takeWhile (p := isWs) (l := (preprocess input).text.reverse))) c hc
    exact this

/-- **[[Source]] does not end in white space** (sec-preprocesscomponentsource step 3). -/
theorem preprocess_last (input : List Nat) :
    ∀ c, (preprocess input).source.getLast? = some c → isWs c = false := by
  intro c h
  simp only [preprocess, trimEndWs, List.getLast?_reverse] at h
  have := List.head?_dropWhile_not isWs ((match input with | 0xFEFF :: rest => rest | l => l).reverse)
  rw [h] at this
  simpa using this

end SvelteSyntax
