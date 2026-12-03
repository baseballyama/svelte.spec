/-
  Annex D.6 (SvelteRender), render integration: the inline style as a CSS declaration list.

  StyleDeclarations (sec-styledeclarations) parses the value of the `style` attribute as a CSS
  declaration list, with comments removed, and the inline style of the element is the result of
  parsing the declarations as a CSS declaration block. CSS Syntax Level 3 is an external standard:
  its tokenizer is a parameter (`tok : String → List CTok`, comments are not tokens, as in CSS
  Syntax §4), never an axiom. On its tokens the model implements the parsing of a list of
  declarations (CSS Syntax §5.4.5): the tokens are split at the semicolons that are not inside a
  block (`(`, `[`, `{` and functions, closed by their mirror or at the end), a declaration is a name,
  a colon and a value, and a trailing `!important` is its priority. The property name is
  ASCII-lowercased unless it starts with `--` (step 3.a, style.name.case, style.custom-property).

  `splitTop_semicolon` states that a semicolon splits the list exactly when it is outside every
  block; strings and URLs are single tokens, so the semicolons they contain never split. `CssTok.tok`
  is an executable tokenizer for the subset that the generated tests use (strings with escapes,
  comments, URLs, blocks, functions, identifiers, numbers), used by the executable and the tests,
  not by the theorems. `render` (and the SSR model) still compute the inline style with
  `styleState`, which splits the text at every `;` (`parseDecls`, `SvelteRender/Attrs.lean`):
  `styleDecls` is not connected to `render`; the `#guard`s at the end show where the two differ.
  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-integration).
-/
import SvelteRender.Attrs

namespace SvelteRender.Integ

/-- A token of CSS Syntax Level 3 as the declaration list needs it: an ident-token, a
    colon-token, a semicolon-token, whitespace, a delim-token, a token that opens a block (`(`,
    `[`, `{`, or a function-token, with the character that closes it), a closing token, and any
    other token with its source text (string, url, number, dimension, hash, ...). (sec-styledeclarations) -/
inductive CTok where
  | ident (s : String)
  | colon
  | semicolon
  | ws
  | delim (c : Char)
  | opn (text : String) (close : Char)
  | cls (c : Char)
  | other (text : String)
deriving DecidableEq, Repr

/-- The text of a token, which serializes it (CSS Syntax §9 for the tokens of the subset; the
    whitespace of a value is serialized as one space). (sec-styledeclarations) -/
def CTok.text : CTok → String
  | .ident s => s
  | .colon => ":"
  | .semicolon => ";"
  | .ws => " "
  | .delim c => c.toString
  | .opn t _ => t
  | .cls c => c.toString
  | .other t => t

/-- The segments of a token list between the semicolons that are not inside a block (CSS Syntax
    §5.4.5, consume a list of declarations; §5.4.8, consume a simple block: a block ends at its
    mirror token or at the end of the input). `st` is the stack of the closing characters of the
    open blocks, `cur` the tokens of the current segment. (sec-styledeclarations) -/
def splitTop : List Char → List CTok → List CTok → List (List CTok)
  | _, cur, [] => [cur]
  | st, cur, t :: ts =>
    match t, st with
    | .semicolon, [] => cur :: splitTop [] [] ts
    | .opn _ c, _ => splitTop (c :: st) (cur ++ [t]) ts
    | .cls c, c' :: st' => if c = c' then splitTop st' (cur ++ [t]) ts else splitTop st (cur ++ [t]) ts
    | _, _ => splitTop st (cur ++ [t]) ts

/-- Running a token list from the block stack `st`: the stack at its end, or none when it meets a
    semicolon outside every block. (sec-styledeclarations) -/
def runSt : List Char → List CTok → Option (List Char)
  | st, [] => some st
  | st, t :: ts =>
    match t, st with
    | .semicolon, [] => none
    | .opn _ c, _ => runSt (c :: st) ts
    | .cls c, c' :: st' => if c = c' then runSt st' ts else runSt st ts
    | _, _ => runSt st ts

/-- **A semicolon splits exactly outside the blocks** (CSS Syntax §5.4.5): when the tokens `A`
    contain no semicolon outside a block and close every block they open, the declaration list
    `A ; B` is the segment `A` followed by the segments of `B`. A semicolon inside a block, a string
    or a URL (single tokens) is part of the value. -/
theorem splitTop_semicolon : ∀ (A : List CTok) (st : List Char) (cur B : List CTok),
    runSt st A = some [] → splitTop st cur (A ++ .semicolon :: B) = (cur ++ A) :: splitTop [] [] B
  | [], st, cur, B, h => by
    simp only [runSt, Option.some.injEq] at h
    subst h
    simp [splitTop]
  | t :: A, st, cur, B, h => by
    cases t with
    | semicolon =>
      cases st with
      | nil => simp [runSt] at h
      | cons c st => simp only [runSt] at h; simp only [List.cons_append, splitTop]; rw [splitTop_semicolon A _ _ B h]; simp
    | opn tx c =>
      simp only [runSt] at h
      simp only [List.cons_append, splitTop]
      rw [splitTop_semicolon A _ _ B h]; simp
    | cls c =>
      cases st with
      | nil =>
        simp only [runSt] at h
        simp only [List.cons_append, splitTop]
        rw [splitTop_semicolon A _ _ B h]; simp
      | cons c' st' =>
        simp only [runSt] at h
        simp only [List.cons_append, splitTop]
        split at h
        · rename_i hc; simp only [hc, ite_true]; rw [splitTop_semicolon A _ _ B h]; simp
        · rename_i hc; simp only [hc, ite_false]; rw [splitTop_semicolon A _ _ B h]; simp
    | ident s =>
      simp only [runSt] at h; simp only [List.cons_append, splitTop]
      rw [splitTop_semicolon A _ _ B h]; simp
    | colon =>
      simp only [runSt] at h; simp only [List.cons_append, splitTop]
      rw [splitTop_semicolon A _ _ B h]; simp
    | ws =>
      simp only [runSt] at h; simp only [List.cons_append, splitTop]
      rw [splitTop_semicolon A _ _ B h]; simp
    | delim c =>
      simp only [runSt] at h; simp only [List.cons_append, splitTop]
      rw [splitTop_semicolon A _ _ B h]; simp
    | other s =>
      simp only [runSt] at h; simp only [List.cons_append, splitTop]
      rw [splitTop_semicolon A _ _ B h]; simp

/-- Whitespace tokens removed from both ends. (sec-styledeclarations) -/
def trimWs (ts : List CTok) : List CTok :=
  ((ts.dropWhile (· == .ws)).reverse.dropWhile (· == .ws)).reverse

/-- Whether an identifier is `important`, ASCII case-insensitively (CSS Syntax §5.4.6 step 5). (sec-styledeclarations) -/
def isImportant (s : String) : Bool := s.toLower == "important"

/-- The value and priority of a declaration (CSS Syntax §5.4.6 steps 5-6): when the last two
    non-whitespace tokens are a `!` delim-token and the ident-token `important`, they are removed
    and the declaration is important; the value is trimmed of whitespace. (sec-styledeclarations) -/
def valuePrio (vs : List CTok) : List CTok × Bool :=
  match (trimWs vs).reverse with
  | .ident i :: rest =>
    match rest.dropWhile (· == .ws) with
    | .delim '!' :: rest' => if isImportant i then (trimWs rest'.reverse, true) else (trimWs vs, false)
    | _ => (trimWs vs, false)
  | _ => (trimWs vs, false)

/-- A declaration of a segment (CSS Syntax §5.4.6, consume a declaration): an ident-token, optional
    whitespace, a colon-token and the value; anything else is not a declaration (a parse error, the
    segment is dropped). The name follows step 3.a of StyleDeclarations (`cssName`). (sec-styledeclarations) -/
def declOf (seg : List CTok) : Option (String × String × Bool) :=
  match seg.dropWhile (· == .ws) with
  | .ident n :: rest =>
    match rest.dropWhile (· == .ws) with
    | .colon :: vs =>
      let (v, imp) := valuePrio vs
      some (cssName n, String.join (v.map CTok.text), imp)
    | _ => none
  | _ => none

/-- The declarations of a CSS declaration list given by its tokens (CSS Syntax §5.4.5). (sec-styledeclarations) -/
def declsOf (ts : List CTok) : List (String × String × Bool) :=
  (splitTop [] [] ts).filterMap declOf

/-- StyleDeclarations (sec-styledeclarations) with the declarations of the base parsed by the
    tokenizer `tok`: the declarations of the base whose property no directive names (steps 1-3,
    style.precedence), then the directives without and with `important` whose value is not absent
    (steps 4-5, style.set, style.absent, style.important). The empty base and no base contribute
    nothing (ToBoolean, step 3). -/
def styleDecls (tok : String → List CTok) (base : Option String)
    (dirs : List (String × Option String × Bool)) : List (String × String × Bool) :=
  let reserved := dirs.map (fun d => cssName d.1)
  let fromBase := match base with
    | some s => if s = "" then [] else (declsOf (tok s)).filter (fun d => !reserved.contains d.1)
    | none => []
  let dir (imp : Bool) := dirs.filterMap fun (n, v, i) =>
    if i == imp then v.map (fun v => (cssName n, v, imp)) else none
  fromBase ++ dir false ++ dir true

/-- **The directives win** (style.precedence, style.set): no declaration of the base whose property
    a directive names is kept, and every directive whose value is not absent gives a declaration. -/
theorem styleDecls_reserved (tok : String → List CTok) (base : Option String)
    (dirs : List (String × Option String × Bool)) (d : String × String × Bool)
    (hd : d ∈ styleDecls tok base dirs) (hn : d.1 ∈ dirs.map (fun d => cssName d.1)) :
    ∃ n v i, (n, some v, i) ∈ dirs ∧ d = (cssName n, v, i) := by
  simp only [styleDecls, List.mem_append, List.mem_filterMap] at hd
  rcases hd with (hb | ⟨⟨n, v, i⟩, hm, he⟩) | ⟨⟨n, v, i⟩, hm, he⟩
  · cases base with
    | none => simp at hb
    | some s =>
      simp only at hb
      split at hb
      · simp at hb
      · simp only [List.mem_filter] at hb
        have := hb.2
        simp only [Bool.not_eq_true'] at this
        simp_all
  · cases v with
    | none => simp at he
    | some v =>
      simp only at he
      split at he
      · simp only [Option.map_some, Option.some.injEq] at he
        rename_i hi
        exact ⟨n, v, i, hm, by rw [← he]; simp [beq_iff_eq.mp hi]⟩
      · simp at he
  · cases v with
    | none => simp at he
    | some v =>
      simp only at he
      split at he
      · simp only [Option.map_some, Option.some.injEq] at he
        rename_i hi
        exact ⟨n, v, i, hm, by rw [← he]; simp [beq_iff_eq.mp hi]⟩
      · simp at he

/-! ## An executable tokenizer for the generated tests -/

namespace CssTok

/-- Characters of a name (CSS Syntax §4.2, ident code point), without escapes. (sec-styledeclarations) -/
def nameChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c.toNat ≥ 0x80

/-- A string token (CSS Syntax §4.3.5): the characters up to the matching quote, a backslash
    escaping the next character; returns the text and the rest. (sec-styledeclarations) -/
def str (q : Char) : List Char → List Char → List Char × List Char
  | acc, [] => (acc.reverse, [])
  | acc, '\\' :: c :: cs => str q (c :: '\\' :: acc) cs
  | acc, c :: cs => if c = q then ((q :: acc).reverse, cs) else str q (c :: acc) cs

/-- A comment (CSS Syntax §4.3.2): skipped up to `*/` or the end. (sec-styledeclarations) -/
def skipComment : List Char → List Char
  | [] => []
  | '*' :: '/' :: cs => cs
  | _ :: cs => skipComment cs

/-- The characters of a name and the rest. (sec-styledeclarations) -/
def name : List Char → List Char → List Char × List Char
  | acc, c :: cs => if nameChar c then name (c :: acc) cs else (acc.reverse, c :: cs)
  | acc, [] => (acc.reverse, [])

/-- An unquoted URL (CSS Syntax §4.3.6): up to `)`. (sec-styledeclarations) -/
def url : List Char → List Char → List Char × List Char
  | acc, [] => (acc.reverse, [])
  | acc, ')' :: cs => ((')' :: acc).reverse, cs)
  | acc, c :: cs => url (c :: acc) cs

/-- The tokens of a list of characters (CSS Syntax §4.3.1, consume a token), with `fuel` at least
    the number of characters. (sec-styledeclarations) -/
def toks : Nat → List Char → List CTok
  | 0, _ => []
  | _, [] => []
  | n + 1, c :: cs =>
    if c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '\x0c' then
      .ws :: toks n (cs.dropWhile (fun c => c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '\x0c'))
    else if c = '/' && cs.head? = some '*' then toks n (skipComment cs.tail)
    else if c = '"' || c = '\'' then
      let r := str c [c] cs
      .other (String.ofList r.1) :: toks n r.2
    else if c = ':' then .colon :: toks n cs
    else if c = ';' then .semicolon :: toks n cs
    else if c = '(' then .opn "(" ')' :: toks n cs
    else if c = '[' then .opn "[" ']' :: toks n cs
    else if c = '{' then .opn "{" '}' :: toks n cs
    else if c = ')' || c = ']' || c = '}' then .cls c :: toks n cs
    else if nameChar c && !(c.isDigit) then
      let r := name [c] cs
      match r.2 with
      | '(' :: rest =>
        if (String.ofList r.1).toLower == "url" &&
            !((rest.dropWhile (· = ' ')).head? = some '"' || (rest.dropWhile (· = ' ')).head? = some '\'') then
          let u := url ['(', 'l', 'r', 'u'].reverse rest
          .other (String.ofList (r.1 ++ '(' :: u.1.drop 4)) :: toks n u.2
        else .opn (String.ofList r.1 ++ "(") ')' :: toks n rest
      | rest => .ident (String.ofList r.1) :: toks n rest
    else if c.isDigit || c = '.' then
      let r := name [c] cs
      .other (String.ofList r.1) :: toks n r.2
    else .delim c :: toks n cs

/-- The tokenizer of the executable, for the subset of CSS Syntax §4 that the generated tests use
    (sec-styledeclarations step 3). -/
def tok (s : String) : List CTok := toks (s.length + 1) s.toList

end CssTok

/- **The earlier split differs from the CSS declaration list** (sec-styledeclarations step 3): for
   the base `--x: [a;b]; color: blue` with the directive `style:color={'green'}`, the CSS
   declaration list has the custom property `--x` with the value `[a;b]` (the semicolon is inside a
   block), which the declarations keep, and the directive's `color`; the split at every `;` of
   `parseDecls` gives `--x` the value `[a`. Checked by evaluation (`#guard`), not a theorem. -/
#guard styleDecls CssTok.tok (some "--x: [a;b]; color: blue") [("color", some "green", false)] ==
  [("--x", "[a;b]", false), ("color", "green", false)]
#guard styleState (some (some "--x: [a;b]; color: blue")) [("color", some "green", false)] ==
  some [("--x", "[a", false), ("color", "green", false)]
#guard styleDecls CssTok.tok (some "--x: \"a\\\";b\"; COLOR: blue /* ; */ ; top: 1px ! IMPORTANT") [] ==
  [("--x", "\"a\\\";b\"", false), ("color", "blue", false), ("top", "1px", true)]
#guard styleDecls CssTok.tok (some "background: url(a;b.png) red; --y: {a;b}") [] ==
  [("background", "url(a;b.png) red", false), ("--y", "{a;b}", false)]

end SvelteRender.Integ
