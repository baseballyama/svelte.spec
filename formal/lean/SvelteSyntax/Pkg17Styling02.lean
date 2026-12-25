/-
  Annex D.4 (SvelteSyntax), work package 17-styling-02: the codes of the syntax errors of a style
  sheet (sec-style-sheet-syntax-errors), as a reader that follows the productions of
  sec-style-sheet-syntax from left to right and stops at the first place where the content cannot
  be continued.

  The reader is a machine. A `Place` is a construct that is read at a position; `next` gives the
  first part of the construct that cannot be read there (`Step.go`), the reason why the content
  stops at the place itself (`Step.stop`), or neither (`Step.ok`). `stopFrom` follows `next` from a
  place to the reason, and `cssStop` starts at the beginning of the content of the `style` element.
  What a part of the style sheet matches is given by the interpreter of Match on the generated grammar
  (`runB`, proved equal to `run` of `Pkg17Styling01`), so the reader has no second definition of the
  syntax. `cssCode` gives the code of the reason.

  `Pkg17Styling02Places.lean` states the places as a relation (`At`) and proves that the reader finds a
  reason exactly when the grammar does not match; `Pkg17Styling02Codes.lean` states the
  requirements. See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg17Styling01Items

namespace SvelteSyntax.Pkg17Styling02

open SvelteSyntax SvelteCore Generated Pkg00Front01 Pkg17Styling01

/-! ## Match of a nonterminal, computed -/

/-- The end of the match of the nonterminal `n` at `i`, computed by the interpreter of Match
    (sec-match). After the end of the text a nonterminal matches what it matches at the end. -/
def runB (S : Array Nat) (n i : Nat) : Option Nat :=
  match interp grammar S noExt (fuel S.size) (.ref n) (min i S.size) [] with
  | some (some (j, _, _)) => some (if i ≤ S.size then j else i)
  | _ => none

/-- **`runB` is Match** (sec-match): for every text, every nonterminal of the style sheet productions and
    every position. -/
theorem runB_eq (S : Array Nat) {n : Nat} (hn : cssNT n = true) (i : Nat) :
    runB S n i = run S (.ref n) i := by
  have ho : okE (.ref n) = true := okE_ref hn
  have hlt : n < grammar.rules.size := by
    simp only [okE, refsOkB, Bool.and_eq_true, decide_eq_true_eq] at ho; exact ho.1.2
  have hf := interp_fuel S noExt (noExt_sound S) hlt (Nat.min_le_right i S.size) [] (Nat.le_refl _)
  unfold runB
  have hc : closed (.ref n) = true := by
    simp only [okE, Bool.and_eq_true] at ho; exact ho.1.1
  cases hI : interp grammar S noExt (fuel S.size) (.ref n) (min i S.size) [] with
  | none => exact absurd hI hf
  | some r =>
    have hm := interp_sound_match hI
    rcases Nat.le_total i S.size with hi | hi
    · rw [Nat.min_eq_left hi] at hm
      have := (match_iff ho i [] _).mp hm
      cases r with
      | none => cases hr : run S (.ref n) i <;> simp_all [strip]
      | some p => cases hr : run S (.ref n) i <;> simp_all [strip]
    · rw [Nat.min_eq_right hi] at hm
      have := (match_iff ho i [] _).mp (beyond hm hc rfl hi).2
      have h1 := (beyond hm hc rfl hi).1
      cases r with
      | none => cases hr : run S (.ref n) i <;> simp_all [strip]
      | some p =>
        have h2 : p.1 = S.size := h1 _ rfl
        have hself : run S (.ref n) i = some i := by
          cases hr : run S (.ref n) i <;> simp_all [strip]
        obtain ⟨j, Γ, ts⟩ := p
        simp only at h2
        rw [hself]
        simp only [h2, Option.some.injEq]
        split <;> omega

/-! ## The places and the reasons -/

/-- A construct of the style sheet that is read at a position (sec-style-sheet-syntax). `args` says
    whether the selector list is that of the arguments of a pseudo-class or pseudo-element selector,
    which ends at `)` and may contain An+B expressions, or that of a rule, which ends at `{`.
    - `sheet`: the content of the `style` element (`Css`);
    - `item`: an item at the top level (`CssTopLevelItem`);
    - `atRule`, `rule`, `block`, `declaration`, `attribute`, `arguments`, `identifier`: the
      productions of the same names;
    - `rest`: the rest of a block, where an item or its `}` is expected;
    - `blockItem`: an item of a block (`CssBlockItem`);
    - `value`: the rest of a value (`CssValue`);
    - `complex`: a complex selector of a selector list; `lead`: the same after a combinator with which the
      selector begins; `simple`: a place where a simple selector is required; `after`: what follows a simple
      selector;
    - `flags`: the flags and the `]` of an attribute selector. -/
inductive Place where
  | sheet | item | atRule | rule | block | rest | blockItem | declaration | value
  | complex (args : Bool) | lead (args : Bool) | simple (args : Bool) | after (args : Bool)
  | attribute | flags | arguments | identifier
deriving Repr, DecidableEq, Inhabited

/-- Why the content cannot be continued at a position (sec-style-sheet-syntax-errors).
    - `identifier`: an identifier is required and there is none;
    - `trailing`: a combinator is followed by `,` or the end of the selector list;
    - `emptyDeclaration`: the value of a declaration contains only white space and comments;
    - `comment`: a comment is not closed; `brace`: the content ends where the `}` of a block is
      expected; `bracketEnd`: it ends where the `]` of an attribute selector is expected;
    - `ended`: the content ends inside another construct;
    - `semicolon`: the `;` or block of an at-rule, or the `;` of a declaration, is missing;
    - `bracket`: the `]` of an attribute selector is missing before the end. -/
inductive Reason where
  | identifier | trailing | emptyDeclaration | comment | brace | bracketEnd | ended | semicolon | bracket
deriving Repr, DecidableEq, Inhabited

/-- The code of a reason (css.syntax.expected-identifier, css.syntax.trailing-combinator,
    css.syntax.empty-declaration, css.syntax.expected-token-eof, css.syntax.unexpected-eof,
    css.syntax.expected-token). -/
def Reason.code : Reason → String
  | .identifier => "css_expected_identifier"
  | .trailing => "css_selector_invalid"
  | .emptyDeclaration => "css_empty_declaration"
  | .ended => "unexpected_eof"
  | .comment | .brace | .bracketEnd | .semicolon | .bracket => "expected_token"

/-- One step of the reader (sec-style-sheet-syntax-errors): the construct can be read (`ok`), its
    first part that cannot be read (`go`), or the reason why the content stops here (`stop`). -/
inductive Step where
  | ok
  | go (P : Place) (p : Nat)
  | stop (r : Reason) (p : Nat)
deriving Repr, DecidableEq, Inhabited

/-- The code point that ends a selector list (sec-style-sheet-syntax-selectors): `)` in arguments,
    `{` in a rule. -/
def term (args : Bool) : Nat := if args then 41 else 123

/-- The nonterminal of the combinator between two compound selectors
    (sec-style-sheet-syntax-selectors). -/
def comb (args : Bool) : Nat := if args then 174 else 156

section
variable (S : Array Nat) (R : Nat → Nat → Option Nat)

/-- The end of a nonterminal that always matches: white space, separators, a property
    (sec-white-space-syntax, sec-style-sheet-syntax-top). -/
def skip (n i : Nat) : Nat := (R n i).getD i

/-- A comment that begins at `i` and is not closed (sec-style-sheet-syntax-top). -/
def openComment (i : Nat) : Bool := litAt S false [47, 42] i && (R 134 i).isNone

/-- The end of the simple selector at `i`; in arguments, also of an An+B expression
    (`CssCompoundSelector`, `CssPseudoCompoundSelector`, sec-style-sheet-syntax-selectors). -/
def simpleAt (args : Bool) (i : Nat) : Option Nat :=
  (if args then R 176 i else none).or (R 159 i)

/-- The end of a combinator with which a complex selector begins, with the white space after it
    (`CssComplexSelector`, `CssPseudoComplexSelector`, sec-style-sheet-syntax-selectors). -/
def leadAt (args : Bool) (i : Nat) : Option Nat :=
  if (if args then R 176 i else none).isSome then none else (R 157 i).map (skip R 0)

/-- The end of the name of the pseudo-class or pseudo-element selector at `i`
    (sec-style-sheet-syntax-selectors). -/
def pseudoName (i : Nat) : Option Nat :=
  if S[i]? = some 58 then (if S[i + 1]? = some 58 then R 178 (i + 2) else R 178 (i + 1)) else none

/-- What follows the value read at `v`, in a declaration (`CssDeclarationEnd`,
    sec-style-sheet-syntax-rules). -/
def afterValue (v : Nat) : Step :=
  match R 142 v with
  | none => .go .value v
  | some k => if S[k]? = some 123 then .stop .semicolon k else .ok

/-- **One step of the reader** (sec-style-sheet-syntax-errors): `R n i` is the end of the match of the
    nonterminal `n` at `i`. -/
def next : Place → Nat → Step
  | .sheet, p =>
    match R 130 p with
    | some e => if S.size ≤ e ∨ litAt S false [60, 47, 115, 116, 121, 108, 101] e = true then .ok
      else .go .item e
    | none => .ok
  | .item, p => if S[p]? = some 64 then .go .atRule p else .go .rule p
  | .atRule, p =>
    match R 178 (p + 1) with
    | none => .go .identifier (p + 1)
    | some j =>
      match R 142 j with
      | none => .go .value j
      | some k => if S[k]? = some 123 then .go .block k else if S[k]? = some 59 then .ok
        else .stop .semicolon k
  | .rule, p =>
    match R 154 p with
    | none => .go (.complex false) p
    | some j => .go .block j
  | .block, p => .go .rest (skip R 133 (p + 1))
  | .rest, p =>
    if S[p]? = some 125 then .ok
    else if openComment S R p then .stop .comment p
    else if S.size ≤ p then .stop .brace p
    else match R 138 p with
      | none => .go .blockItem p
      | some q => .go .rest (skip R 133 q)
  | .blockItem, p =>
    if S[p]? = some 64 then .go .atRule p
    else match R 142 p with
      | none => .go .value p
      | some k => if S[k]? = some 123 then .go .rule p else .go .declaration p
  | .declaration, p =>
    let b := skip R 0 (skip R 140 p)
    let d := if S[b]? = some 58 then b + 1 else b
    if litAt S false [45, 45] p then afterValue S R d
    else
      let m := skip R 133 d
      if S[m]? = some 59 ∨ S[m]? = some 123 ∨ S[m]? = some 125 then .stop .emptyDeclaration m
      else afterValue S R m
  | .value, p =>
    match R 143 p with
    | some q => .go .value q
    | none =>
      if S[p]? = some 59 ∨ S[p]? = some 123 ∨ S[p]? = some 125 then .ok
      else if openComment S R p then .stop .comment p
      else .stop .ended p
  | .complex a, p =>
    if openComment S R p then .stop .comment p
    else match leadAt R a p with
      | some s => .go (.lead a) s
      | none => if S.size ≤ p then .stop .ended p else .go (.simple a) p
  | .lead a, p =>
    match leadAt R a p with
    | some s => .go (.lead a) s
    | none =>
      if S[p]? = some 44 ∨ S[p]? = some (term a) then .stop .trailing p
      else if S.size ≤ p then .stop .ended p
      else .go (.simple a) p
  | .simple a, p =>
    match simpleAt R a p with
    | some r =>
      if pseudoName S R p = some r ∧ S[r]? = some 40 then .go .arguments r else .go (.after a) r
    | none =>
      if S[p]? = some 42 then .go .identifier (p + 2)
      else if S[p]? = some 35 ∨ S[p]? = some 46 then .go .identifier (p + 1)
      else if S[p]? = some 58 then .go .identifier (if S[p + 1]? = some 58 then p + 2 else p + 1)
      else if S[p]? = some 91 then .go .attribute p
      else match R 178 p with
        | none => .go .identifier p
        | some k => .go .identifier (k + 1)
  | .after a, p =>
    let q := skip R (comb a) p
    if (simpleAt R a p).isSome then .go (.simple a) p
    else if (simpleAt R a q).isSome then .go (.simple a) q
    else
      let m := skip R 133 p
      if S[m]? = some 44 then .go (.complex a) (skip R 133 (m + 1))
      else if S[m]? = some (term a) then .ok
      else if openComment S R m then .stop .comment m
      else if S[q]? = some 44 ∨ S[q]? = some (term a) then .stop .trailing q
      else if S.size ≤ q then .stop .ended q
      else .go (.simple a) q
  | .attribute, p =>
    let a := skip R 0 (p + 1)
    match R 178 a with
    | none => .go .identifier a
    | some j =>
      if S[j]? = some 92 then .stop .ended j
      else match R 170 (skip R 0 j) with
        | none => .go .flags (skip R 0 j)
        | some m =>
          let v := skip R 0 m
          match R 171 v with
          | none => .stop .ended v
          | some w =>
            if (S[v]? ≠ some 34 ∧ S[v]? ≠ some 39) ∧ (S.size ≤ w ∨ S[w]? = some 92) then
              .stop .ended w
            else .go .flags (skip R 0 w)
  | .flags, p =>
    if (clsStep S false [(65, 90), (97, 122)] p).isSome then .go .flags (p + 1)
    else
      let e := skip R 0 p
      if S[e]? = some 93 then .ok
      else if S.size ≤ e then .stop .bracketEnd e
      else .stop .bracket e
  | .arguments, p => .go (.complex true) (skip R 133 (p + 1))
  | .identifier, p =>
    if (R 178 p).isSome then .ok
    else if S[p]? = some 92 then .stop .ended p
    else .stop .identifier p

/-- The reader from a place, with a bound on the number of steps (sec-style-sheet-syntax-errors). -/
def follow : Nat → Place → Nat → Option (Reason × Nat)
  | 0, _, _ => none
  | n + 1, P, p =>
    match next S R P p with
    | .ok => none
    | .stop r q => some (r, q)
    | .go P' p' => follow n P' p'

end

/-- A bound for the rank of a place among those at one position (sec-style-sheet-syntax-errors). -/
def Place.rank : Place → Nat
  | .block => 14 | .rest => 13 | .blockItem => 12 | .sheet => 12 | .item => 11
  | .rule => 10 | .declaration => 10 | .atRule => 10 | .arguments => 10
  | .after _ => 9 | .complex _ => 9 | .lead _ => 8 | .simple _ => 7
  | .attribute => 6 | .flags => 5 | .value => 5 | .identifier => 4

/-- A bound for the number of steps of the reader from a place (sec-style-sheet-syntax-errors). -/
def bound (S : Array Nat) (P : Place) (p : Nat) : Nat := (S.size - p) * 16 + P.rank + 1

/-- **Where and why the content of a `style` element that begins at `c` cannot be continued**
    (sec-style-sheet-syntax-errors), or `none` if it can be read up to `</style` or up to the end of
    the text. This is what `svelte-model css-code` runs. -/
def cssStop (S : Array Nat) (c : Nat) : Option (Reason × Nat) :=
  follow S (runB S) (bound S .sheet c) .sheet c

/-- **The code of the syntax error of a style sheet** (sec-style-sheet-syntax-errors). -/
def cssCode (S : Array Nat) (c : Nat) : Option String := (cssStop S c).map (·.1.code)

end SvelteSyntax.Pkg17Styling02
