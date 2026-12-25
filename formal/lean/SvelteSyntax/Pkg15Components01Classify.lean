/-
  Annex D.4 (SvelteSyntax), work package 15-components-01: the codes of the syntax errors of
  component elements (sec-component-elements-syntax: component.syntax, component.syntax.end-tag,
  component.syntax.no-implicit-close, component.syntax.unclosed), read from the frames of a
  failure.

  `Int.classifyInt` finds these codes from the text around the farthest failure, and misses some:
  in `<Foo></Fooo>` the name of the start tag is a prefix of that of the end tag, so the farthest
  failure is after it and not at the name; in `<Foo /` the `/` is the last code point of the source
  text; in `<Foo x{ /y />` the `{` is a part of an attribute name and not a tag; and `</ Foo>` has no
  `>` after its name. The rules of this file (`verdict`) use the nonterminal invocations of the
  failure instead:

  - a failure of `EndTag` after its `</`, or of the name of an element at the `/` of `</`: nothing
    closes the end tag there (`endText`);
  - a failure of `ComponentElement` itself, that is of the `/>` or `>` after its start tag: the `/`
    is not followed by `>`, or the source text ends there;
  - a failure of `EndTag` at the end of the source text, where the innermost open construct is a
    component or special element: `block_unclosed`;
  - a failure of `Text` where it begins, at the end of the source text, where the innermost open
    construct is a block: `block_unclosed` (a block in the content of a component).

  Where no rule applies, the classifier is `Int.classifyInt` (`classifyCmp_eq_int`). The theorems
  about source texts are in `Pkg15Components01Theorems.lean`.
-/
import SvelteSyntax.Pkg09ControlFlow01Level

namespace SvelteSyntax.Pkg15Components01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Int SvelteSyntax.Pkg09ControlFlow01

/-- Whether a code point ends the name of an element (sec-elements-syntax `ElementNameEnd`): white
    space, `/` or `>`. -/
def isNameEnd (c : Nat) : Bool := isWs c || c == 47 || c == 62

/-- The name of an element from `i` on (sec-elements-syntax `ElementName`), with at most `n` code
    points. -/
def nameFrom (S : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, i =>
    match S[i]? with
    | some c => if isNameEnd c then [] else c :: nameFrom S n (i + 1)
    | none => []

/-- The name of the end tag whose `</` is at `t` (component.syntax.end-tag). -/
def endName (S : Array Nat) (t : Nat) : List Nat := nameFrom S S.size (t + 2)

/-- The names of the void elements (sec-elements-syntax, markup.void.end-tag). -/
def isVoidWord (w : List Nat) : Bool :=
  voidWords.contains w || w.map lowerAscii == [33, 100, 111, 99, 116, 121, 112, 101]

/-- The names of the elements that a start tag may close (sec-closed-by-start-tag). -/
def autoWords : List (List Nat) :=
  [[108, 105], [100, 116], [100, 100], [112], [114, 116], [114, 112], [111, 112, 116, 103, 114, 111, 117, 112],
    [111, 112, 116, 105, 111, 110], [116, 104, 101, 97, 100], [116, 98, 111, 100, 121],
    [116, 102, 111, 111, 116], [116, 114], [116, 100], [116, 104]]

/-- The code of the end tag at `t` that closes no open element (component.syntax.end-tag,
    component.syntax.no-implicit-close, html.autoclose.end-tag-error), where `last` is
    lastAutoClosed (sec-closed-by-end-tag): `unexpected_eof` when the source text ends after `</`,
    `expected_token` when no `>` follows its name and optional white space
    (markup.error.expected-token), `void_element_invalid_content` for the name of a void element
    (markup.void.end-tag), `element_invalid_closing_tag_autoclosed` for the name of the element
    that a start tag closed last (html.autoclose.end-tag-error-autoclosed), and otherwise
    `element_invalid_closing_tag`. -/
def endText (S : Array Nat) (t : Nat) (last : Option AutoClosed) : String :=
  let w := endName S t
  if S.size ≤ t + 2 then "unexpected_eof"
  else if cpAt S (skipWsFrom S S.size (t + 2 + w.length)) != 62 then "expected_token"
  else if isVoidWord w then "void_element_invalid_content"
  else if autoWords.contains w && last.any (fun a => a.tag == cpsToString w) then
    "element_invalid_closing_tag_autoclosed"
  else "element_invalid_closing_tag"

/-- What a failure says about a component element (sec-component-elements-syntax): a code, or the end
    tag at `t` that closes no open element. -/
inductive Verdict where
  | code (c : String)
  | endTag (t : Nat)
deriving DecidableEq, Repr

/-- The code of a verdict (sec-component-elements-syntax). -/
def Verdict.text (S : Array Nat) (last : Option AutoClosed) : Verdict → String
  | .code c => c
  | .endTag t => endText S t last

/-- The stack without the frame of optional white space at its head
    (sec-grammar-notation-syntax-errors). -/
def dropWs : List (Nat × Nat) → List (Nat × Nat)
  | f :: s => if f.1 == NT.OptionalWhiteSpace then s else f :: s
  | [] => []

/-- What a failure at `p` whose innermost invocation is `f`, inside `s`, says about a component
    element (see the head of this file). -/
def headVerdict (S : Array Nat) (p : Nat) (ex : Expected) (f : Nat × Nat) (s : List (Nat × Nat)) :
    Option Verdict :=
  if f.1 == NT.EndTag then
    if f.2 + 2 ≤ p then some (.endTag f.2)
    else if f.2 == p && decide (S.size ≤ p) && kindOf s == .element then some (.code "block_unclosed")
    else none
  else if f.1 == NT.ElementName then
    if f.2 == p && decide (1 ≤ p) && S[p - 1]? == some 60 && S[p]? == some 47 then some (.endTag (p - 1)) else none
  else if f.1 == NT.ComponentElement && decide (f.2 < p) then
    if ex == .lit [47, 62] 1 then some (.code "expected_token")
    else if (ex == .lit [47, 62] 0 || ex == .lit [62] 0) && decide (S.size ≤ p) then some (.code "unexpected_eof")
    else none
  else if f.1 == NT.Text && f.2 == p && decide (S.size ≤ p) && (kindOf s).isBlock then some (.code "block_unclosed")
  else none

/-- What one failure at `p` says about a component element (sec-component-elements-syntax). -/
def verdict (S : Array Nat) (p : Nat) (x : Failure) : Option Verdict :=
  match dropWs x.stack with
  | f :: s => headVerdict S p x.expected f s
  | [] => none

/-- The code of a syntax error from the farthest failure (sec-grammar-notation-syntax-errors): the
    code of a failure of `@LexicalDeclaration` (`Int.declCodeInt`); then the rules of
    sec-component-elements-syntax on the failures (`verdict`); otherwise `Int.classifyInt`. -/
def classifyCmp (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL) : String :=
  match declCodeInt S X D fl.decls with
  | some c => c
  | none =>
    match fl.fails.findSome? (fun x => (verdict S fl.pos x.fail).map (·.text S x.last)) with
    | some c => c
    | none => classifyInt S X ts D fl

/-- The syntax error of a source text with the fuel `n` (sec-grammar-notation-syntax-errors), as
    `Int.syntaxErrorIntWith` with `classifyCmp`. -/
def syntaxErrorCmpWith (n : Nat) (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) :
    Option SyntaxError :=
  let (r, fl) := runL S X n
  if acceptedL S.size r then none
  else
    let code := tsRetry S X XTs n (classifyCmp S X XTs.isNone D fl)
    some { code, pos := fl.pos, expected := fl.fails.map (·.fail.expected.describe),
           stack := (fl.fails.head?.map (·.fail.stack.map (ntName ·.1))).getD [] }

/-- The syntax error of a source text with the fuel `Generated.fuel |S|`
    (sec-grammar-notation-syntax-errors). The command `ast-component` runs it. -/
def syntaxErrorCmp (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) :
    Option SyntaxError :=
  syntaxErrorCmpWith (fuel S.size) S X XTs D

/-- Where no rule of this file applies to a failure, the classifier is `Int.classifyInt`
    (sec-grammar-notation-syntax-errors). -/
theorem classifyCmp_eq_int (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL)
    (h : ∀ x ∈ fl.fails, verdict S fl.pos x.fail = none) :
    classifyCmp S X ts D fl = classifyInt S X ts D fl := by
  have h1 : fl.fails.findSome? (fun x => (verdict S fl.pos x.fail).map (·.text S x.last)) = none :=
    List.findSome?_eq_none_iff.mpr fun x hx => by rw [h x hx]; rfl
  unfold classifyCmp
  cases hd : declCodeInt S X D fl.decls with
  | some c => unfold classifyInt; rw [hd]
  | none => simp only [h1]

/-- **A code exactly for the rejected source texts** (component.syntax, notation.grammar.whole-input):
    the classifier gives no error if and only if the grammar matches the source text to its end. -/
theorem syntaxErrorCmp_none_iff (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle)
    (hX : ExtSound External.mayBeEmpty S X) :
    syntaxErrorCmp S X XTs D = none ↔ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ)) := by
  rw [← syntaxErrorInt_none_iff S X XTs D hX]
  unfold syntaxErrorCmp syntaxErrorCmpWith syntaxErrorInt syntaxErrorIntWith
  rcases runL S X (fuel S.size) with ⟨r, fl⟩
  simp only
  split <;> simp

end SvelteSyntax.Pkg15Components01
