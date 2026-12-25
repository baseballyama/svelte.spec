/-
  Annex D.4 (SvelteSyntax): source text as code points, white space, and the decoding of
  character references (sec-source-text-encoding, sec-character-references), used by the
  preprocessing of the source text (`SvelteSyntax/Preprocess.lean`) and by the construction of
  the abstract syntax (`SvelteSyntax/Build.lean`).

  The named character reference table of the HTML standard (sec-decodecharacterreferences) is a
  parameter (`NamedRefs`): the model does not contain it; the executable receives it as data.
  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteCore

namespace SvelteSyntax

/-- Whether the code point is ECMAScript WhiteSpace or LineTerminator (ECMA-262 12.2, 12.3; the
    white space of `_` and `__`, sec-white-space, and of step 3 of PreprocessComponentSource,
    sec-preprocesscomponentsource): TAB, LF, VT, FF, CR, SPACE, NO-BREAK SPACE, the other
    `Space_Separator` code points (U+1680, U+2000 to U+200A, U+202F, U+205F, U+3000), LINE
    SEPARATOR, PARAGRAPH SEPARATOR and ZERO WIDTH NO-BREAK SPACE. -/
def isWs (c : Nat) : Bool :=
  (9 ≤ c && c ≤ 13) || c == 32 || c == 160 || c == 5760 || (8192 ≤ c && c ≤ 8202) ||
    c == 8232 || c == 8233 || c == 8239 || c == 8287 || c == 12288 || c == 65279

/-- A Lean string from code points (sec-source-text-encoding). A code point that is not a Unicode
    scalar value, that is a lone surrogate (U+D800 to U+DFFF), cannot be a Lean `Char`; it becomes
    U+FFFD in the strings of the abstract syntax (sec-annex-d-syntax-simplifications). Positions
    are not affected: they are offsets into the code point sequence. -/
def cpsToString (cps : List Nat) : String :=
  String.ofList (cps.map fun c => if h : c.isValidChar then Char.ofNatAux c h else '�')

/-- The code points of a Lean string (sec-source-text-encoding). -/
def stringToCps (s : String) : List Nat := s.toList.map Char.toNat

/-- A code point is a valid `Char` exactly when it is not a surrogate and at most 10FFFF
    (sec-source-text-encoding). -/
theorem cpsToString_ofValid {cps : List Nat} (h : ∀ c ∈ cps, c.isValidChar) :
    stringToCps (cpsToString cps) = cps := by
  simp only [stringToCps, cpsToString, String.toList_ofList, List.map_map]
  conv => rhs; rw [← List.map_id cps]
  apply List.map_congr_left
  intro c hc
  simp [h c hc, Char.ofNatAux]

/-- The named character reference table (sec-decodecharacterreferences): each name, as code
    points, with its trailing `;` or, for the legacy names, without it, and its replacement, one or
    two code points. A parameter of the model: the table of the HTML standard. -/
abbrev NamedRefs := List (List Nat × List Nat)

/-- The windows-1252 code point of a byte from 0x80 to 0x9F, and the byte itself for the five bytes
    that windows-1252 leaves undefined (ValidateCharacterReference step 3,
    sec-validatecharacterreference). -/
def windows1252 (b : Nat) : Nat :=
  match b with
  | 0x80 => 0x20AC | 0x82 => 0x201A | 0x83 => 0x0192 | 0x84 => 0x201E | 0x85 => 0x2026
  | 0x86 => 0x2020 | 0x87 => 0x2021 | 0x88 => 0x02C6 | 0x89 => 0x2030 | 0x8A => 0x0160
  | 0x8B => 0x2039 | 0x8C => 0x0152 | 0x8E => 0x017D | 0x91 => 0x2018 | 0x92 => 0x2019
  | 0x93 => 0x201C | 0x94 => 0x201D | 0x95 => 0x2022 | 0x96 => 0x2013 | 0x97 => 0x2014
  | 0x98 => 0x02DC | 0x99 => 0x2122 | 0x9A => 0x0161 | 0x9B => 0x203A | 0x9C => 0x0153
  | 0x9E => 0x017E | 0x9F => 0x0178
  | b => b

/-- ValidateCharacterReference(code, inAttribute) (sec-validatecharacterreference). -/
def validateCharRef (code : Nat) (inAttribute : Bool) : Nat :=
  if code == 10 && !inAttribute then 32
  else if code < 128 then code
  else if code ≤ 159 then windows1252 code
  else if code < 0xD800 then code
  else if code ≤ 0xDFFF then 0
  else if code ≤ 0x10FFFF then code
  else 0

/-- ASCII digits and hex digits (sec-decodecharacterreferences step 2.b). -/
def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
/-- ASCII hex digits (sec-decodecharacterreferences step 2.b) (sec-decodecharacterreferences). -/
def isHexDigit (c : Nat) : Bool := isDigit c || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)
/-- ASCII alphanumerics (the attribute condition of sec-decodecharacterreferences step 2.c) (sec-decodecharacterreferences). -/
def isAsciiAlnum (c : Nat) : Bool := isDigit c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)

/-- The value of a digit in base 16 (or 10) (sec-decodecharacterreferences). -/
def digitValue (c : Nat) : Nat :=
  if isDigit c then c - 48 else if 65 ≤ c && c ≤ 70 then c - 55 else c - 87

/-- The value of a list of digits in a base (sec-decodecharacterreferences). -/
def digitsValue (base : Nat) (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * base + digitValue d) 0

/-- The numeric reference after `&#` in `rest` (sec-decodecharacterreferences step 2.b): the code
    and the length counted from the `#`, if there is one. -/
def numericRef (rest : List Nat) : Option (Nat × Nat) :=
  match rest with
  | x :: tl =>
    if (x == 120 || x == 88) && (tl.head?.map isHexDigit).getD false then
      let ds := tl.takeWhile isHexDigit
      let semi := if (tl.drop ds.length).head? == some 59 then 1 else 0
      some (digitsValue 16 ds, 2 + ds.length + semi)
    else if isDigit x then
      let ds := rest.takeWhile isDigit
      let semi := if (rest.drop ds.length).head? == some 59 then 1 else 0
      some (digitsValue 10 ds, 1 + ds.length + semi)
    else none
  | [] => none

/-- The longest name of the table that follows the `&` (sec-decodecharacterreferences step 2.c.i),
    with the attribute condition, and the pair of its replacement and its length. -/
def namedRef (refs : NamedRefs) (inAttribute : Bool) (rest : List Nat) :
    Option (List Nat × Nat) :=
  let ok (e : List Nat × List Nat) : Bool :=
    e.1.length > 0 && e.1.isPrefixOf rest &&
      (!inAttribute || e.1.getLast? == some 59 ||
        match rest.drop e.1.length with
        | c :: _ => !(c == 61 || isAsciiAlnum c || c == 95)
        | [] => true)
  let best := refs.foldl (fun (b : Option (List Nat × List Nat)) e =>
    if ok e then
      match b with
      | some b' => if e.1.length > b'.1.length then some e else some b'
      | none => some e
    else b) none
  best.map fun e => (e.2, e.1.length)

/-- DecodeCharacterReferences(raw, inAttribute) (sec-decodecharacterreferences), on code points,
    with the named character reference table `refs`. A reference is a replacement and a length: a
    replacement of one code point is subject to steps d and e, one of two code points is appended
    as it is (step c.iii). -/
def decodeCharRefs (refs : NamedRefs) (inAttribute : Bool) : List Nat → List Nat
  | [] => []
  | c :: rest =>
    if c != 38 then c :: decodeCharRefs refs inAttribute rest
    else
      let r : Option (List Nat × Nat) :=
        match rest with
        | 35 :: tl => (numericRef tl).map fun (code, len) => ([code], len)
        | _ => namedRef refs inAttribute rest
      match r with
      | none => 38 :: decodeCharRefs refs inAttribute rest
      | some (repl, len) =>
        if repl == [0] then 38 :: decodeCharRefs refs inAttribute rest
        else
          have : (rest.drop len).length < (c :: rest).length := by
            simp only [List.length_drop, List.length_cons]; omega
          let chars := match repl with
            | [code] => [validateCharRef code inAttribute]
            | _ => repl
          chars ++ decodeCharRefs refs inAttribute (rest.drop len)
termination_by l => l.length

/-- **A text without `&` is its own value** (sec-decodecharacterreferences step 2.a). -/
theorem decodeCharRefs_noAmp (refs : NamedRefs) (b : Bool) (cs : List Nat) (h : 38 ∉ cs) :
    decodeCharRefs refs b cs = cs := by
  induction cs with
  | nil => simp [decodeCharRefs]
  | cons c cs ih =>
    have hc : c ≠ 38 := fun e => h (e ▸ List.mem_cons_self ..)
    have ht : 38 ∉ cs := fun m => h (List.mem_cons_of_mem _ m)
    have hb : (c != 38) = true := by simp [hc]
    rw [decodeCharRefs.eq_def]
    simp only [hb, ite_true, ih ht]

/-- **A named character reference whose replacement has two code points gives both**
    (sec-decodecharacterreferences step 2.c.iii, text.charref.named), whatever the table: when the
    longest name after the `&` maps to `a` and `b`, the result begins with `a` and `b` and
    decoding continues after the name. -/
theorem decodeCharRefs_named_two (refs : NamedRefs) (inAttribute : Bool) (rest : List Nat)
    (a b len : Nat) (hnum : rest.head? ≠ some 35)
    (h : namedRef refs inAttribute rest = some ([a, b], len)) :
    decodeCharRefs refs inAttribute (38 :: rest) =
      a :: b :: decodeCharRefs refs inAttribute (rest.drop len) := by
  rw [decodeCharRefs.eq_def]
  match rest, hnum with
  | [], _ => simp [h]
  | x :: tl, hnum =>
    have hx : x ≠ 35 := fun e => hnum (by simp [e])
    split
    · contradiction
    · rename_i c rest' heq
      cases heq
      split
      · rename_i hc; simp at hc
      · split
        · rename_i hr
          cases hr
          exact absurd rfl hx
        · simp [h]

/-- **A numeric character reference above the surrogates keeps its code point in every plane, up
    to 10FFFF, and is 0 above** (ValidateCharacterReference steps 6 and 7, text.charref.hex,
    text.charref.decimal). -/
theorem validateCharRef_planes (code : Nat) (inAttribute : Bool) (h : 0xE000 ≤ code) :
    validateCharRef code inAttribute = if code ≤ 0x10FFFF then code else 0 := by
  have h1 : (code == 10) = false := by simp; omega
  simp only [validateCharRef, h1, Bool.false_and, Bool.false_eq_true, ite_false]
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · rfl

/-! ## Bracket matching -/

/-- What bracket matching (sec-bracket-matching) is inside of: the pair `<>` of the type
    parameters of a snippet, an opening bracket `{`, `(` or `[` of the default pairs, a string
    literal with its delimiter, or a template literal. -/
inductive BracketFrame where
  | angle
  | bracket (opening : Nat)
  | quote (delimiter : Nat)
  | template
deriving Repr, BEq

/-- The closing bracket of an opening bracket of the default pairs (sec-bracket-matching). -/
def closingOf (c : Nat) : Nat := if c == 123 then 125 else if c == 40 then 41 else 93

/-- The result of bracket matching (sec-bracket-matching): the position of the closing bracket,
    or the syntax error code of the failure. -/
inductive BracketResult where
  | close (pos : Nat)
  | fail (code : String)
deriving Repr, DecidableEq

/-- Bracket matching (sec-bracket-matching) from position `k`, inside the frames `stk` (innermost
    first): the position of the bracket that closes the outermost frame, or the syntax error code
    of the failure. A string literal is skipped, with `\` escaping the next code point (step 1);
    inside a template literal, `${` begins a nested bracket match with the default pairs; the end
    of the text inside a literal is `unterminated_string_constant` (step 1); a closing bracket that
    is not the partner of the open one is `expected_token` (step 3); the end of the text elsewhere
    is `unexpected_eof` (step 4). In the frame `angle` (the single pair `<>`), the other brackets
    are not brackets, and a `>` immediately preceded by `=` is not one either. `fuel` bounds the
    scan; `S.size + 1` suffices, since every step moves forward. -/
def bracketScan (S : Array Nat) : (fuel k : Nat) → List BracketFrame → BracketResult
  | 0, _, _ => .fail "unexpected_eof"
  | _, k, [] => .close k
  | fuel + 1, k, top :: rest =>
    match S[k]? with
    | none =>
      match top with
      | .quote _ | .template => .fail "unterminated_string_constant"
      | _ => .fail "unexpected_eof"
    | some c =>
      let stk := top :: rest
      let close : BracketResult :=
        if rest.isEmpty then .close k else bracketScan S fuel (k + 1) rest
      match top with
      | .quote q =>
        if c == 92 then bracketScan S fuel (k + 2) stk
        else if c == q then bracketScan S fuel (k + 1) rest
        else bracketScan S fuel (k + 1) stk
      | .template =>
        if c == 92 then bracketScan S fuel (k + 2) stk
        else if c == 96 then bracketScan S fuel (k + 1) rest
        else if c == 36 && S[k + 1]? == some 123 then
          bracketScan S fuel (k + 2) (.bracket 123 :: stk)
        else bracketScan S fuel (k + 1) stk
      | .bracket o =>
        if c == 34 || c == 39 then bracketScan S fuel (k + 1) (.quote c :: stk)
        else if c == 96 then bracketScan S fuel (k + 1) (.template :: stk)
        else if c == 123 || c == 40 || c == 91 then bracketScan S fuel (k + 1) (.bracket c :: stk)
        else if c == 125 || c == 41 || c == 93 then
          if c == closingOf o then close else .fail "expected_token"
        else bracketScan S fuel (k + 1) stk
      | .angle =>
        if c == 34 || c == 39 then bracketScan S fuel (k + 1) (.quote c :: stk)
        else if c == 96 then bracketScan S fuel (k + 1) (.template :: stk)
        else if c == 60 then bracketScan S fuel (k + 1) (.angle :: stk)
        else if c == 62 && !(k > 0 && S[k - 1]? == some 61) then close
        else bracketScan S fuel (k + 1) stk

/-- The position of the `>` that closes the type parameters of a snippet that begin with the `<`
    at `a` (sec-externalsnippetparameters step 2: bracket matching with the single pair `<>`), or
    the end of the text if there is none. -/
def angleClose (S : Array Nat) (a : Nat) : Nat :=
  match bracketScan S (S.size + 1) (a + 1) [.angle] with
  | .close k => k
  | .fail _ => S.size

/-- **A `>` inside a string literal does not close the type parameters** (sec-bracket-matching
    step 1): in `<T extends ">">`, the `>` at 12 is skipped and the type parameters end at 14. -/
theorem angleClose_string :
    angleClose #[60, 84, 32, 101, 120, 116, 101, 110, 100, 115, 32, 34, 62, 34, 62] 0 = 14 := by
  decide

/-- **Bracket matching reports a mismatched bracket, an unterminated string and the end of the
    text** (sec-bracket-matching steps 1, 3 and 4): `{a]` is `expected_token`, `{a = "x}` is
    `unterminated_string_constant` and `[a` is `unexpected_eof`. -/
theorem bracketScan_codes :
    bracketScan #[123, 97, 93] 4 1 [.bracket 123] = .fail "expected_token" ∧
    bracketScan #[123, 97, 32, 61, 32, 34, 120, 125] 9 1 [.bracket 123] =
      .fail "unterminated_string_constant" ∧
    bracketScan #[91, 97] 3 1 [.bracket 91] = .fail "unexpected_eof" := by
  decide

/-- **A numeric reference denoting a line feed decodes to a space in text and to a line feed in
    an attribute value** (ValidateCharacterReference step 1, text.charref.attribute-line-feed). -/
theorem validateCharRef_lf : validateCharRef 10 false = 32 ∧ validateCharRef 10 true = 10 := by
  decide

/-- **Numeric references from 128 to 159 are windows-1252** (text.charref.windows-1252):
    `&#128;` is U+20AC. -/
theorem validateCharRef_euro : validateCharRef 128 false = 0x20AC := by decide

end SvelteSyntax
