/-
  Annex D.4 (SvelteSyntax): the grammar notation of sec-grammar-notation as data, and the
  function Match of sec-match as an inductive big-step relation.

  A parsing expression is an `Expr`; a grammar is an array of productions, indexed by
  nonterminal. The input is the source text as an array of code points (sec-grammar-notation-semantics).
  External nonterminals are a parameter `X : Ext` (an oracle recognizer, sec-external-nonterminals),
  never an axiom. See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteCore

namespace SvelteSyntax

open SvelteCore

/-- A parsing expression of the notation (sec-grammar-notation-expressions):

* `lit cps ci`: a literal `"t"` (`ci = false`) or `i"t"` (`ci = true`), as its code points;
* `cls negated ranges`: a character class `[...]` or `[^...]`, as inclusive code point ranges;
* `any`: `.`;
* `ref n`: the nonterminal with index `n` in the grammar;
* `ext x`: the external nonterminal `@x` (sec-external-nonterminals);
* `backref x` and `capture x e`: `$=x` and `$x:e`, with capture names as indices
  (sec-grammar-notation-captures);
* `seq`, `choice`: binary sequence and ordered choice (a longer sequence or choice is
  right-nested, sec-match);
* `opt`, `star`, `plus`, `and`, `not`: `e?`, `e*`, `e+`, `&e`, `!e`.

Grouping `( e )` is not a node: it is `e` (sec-match step 14). -/
inductive Expr where
  | lit (cps : List Nat) (ci : Bool)
  | cls (negated : Bool) (ranges : List (Nat × Nat))
  | any
  | ref (n : Nat)
  | ext (x : External)
  | backref (x : Nat)
  | capture (x : Nat) (e : Expr)
  | seq (e₁ e₂ : Expr)
  | choice (e₁ e₂ : Expr)
  | opt (e : Expr)
  | star (e : Expr)
  | plus (e : Expr)
  | and (e : Expr)
  | not (e : Expr)
deriving Repr, BEq, DecidableEq, Inhabited

/-- The grammar (sec-grammar-notation-productions): the names of the nonterminals, the
    definition of each (`rules[n]` defines the nonterminal `names[n]`, so each index has exactly
    one definition; that no name occurs twice is checked for the grammar of the specification,
    `Generated.names_nodup`), and the names of the captures (`captures[x]` is the name of the
    capture index `x`, sec-grammar-notation-captures). -/
structure Grammar where
  names : Array String
  rules : Array Expr
  captures : Array String
deriving Repr, Inhabited

/-- Whether the nonterminal `n` is hidden from parse trees: its name starts with `_`
    (sec-grammar-notation-productions). -/
def Grammar.hidden (g : Grammar) (n : Nat) : Bool :=
  (g.names[n]?.getD "").startsWith "_"

/-- The index of the nonterminal named `name`, if it is defined (sec-grammar-notation-productions). -/
def Grammar.find? (g : Grammar) (name : String) : Option Nat :=
  g.names.findIdx? (· == name)

/-- The external nonterminals as an oracle over a fixed source text and fixed parse parameters
    (sec-external-nonterminals-conventions, sec-match step 4): `X x i` is the end of the match of
    `@x` at position `i`, or `none` if it fails. A model obtains it from the syntax oracle
    `SvelteCore.JsSyntax.external` (`ofJsSyntax`). -/
abbrev Ext := External → Nat → Option Nat

/-- The external recognizer that a syntax oracle defines for a source text `src` (as a string)
    and the parse parameter [TS] (sec-external-nonterminals-conventions, sec-external-nonterminals-ts). -/
def ofJsSyntax (js : JsSyntax) (ts : Bool) (src : String) : Ext :=
  fun x i => js.external x ts src i

/-- A capture environment Γ (sec-grammar-notation-semantics): a finite mapping from capture names
    to code point sequences, as a list whose first binding of a name is the current one, so that
    Γ[x ↦ t] is `(x, t) :: Γ`. -/
abbrev Env := List (Nat × List Nat)

/-- ASCII lower case of a code point (U+0041 to U+005A map to the code point 32 greater;
    sec-grammar-notation-expressions, "ASCII case-insensitive comparison"). -/
def lowerAscii (c : Nat) : Nat :=
  if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

/-- Whether the code points `cs` occur in `S` at offset `i` (sec-match step 1.a and 1.b), compared
    case-sensitively or, if `ci`, ASCII case-insensitively. -/
def litAt (S : Array Nat) (ci : Bool) : List Nat → Nat → Bool
  | [], _ => true
  | c :: cs, i =>
    match S[i]? with
    | some d => (if ci then lowerAscii d == lowerAscii c else d == c) && litAt S ci cs (i + 1)
    | none => false

/-- Whether the code point `c` is in one of the inclusive ranges (sec-grammar-notation-expressions,
    character classes). -/
def inRanges (c : Nat) (rs : List (Nat × Nat)) : Bool :=
  rs.any fun r => r.1 ≤ c && c ≤ r.2

/-- `S[i, j)` (sec-grammar-notation-semantics). -/
def slice (S : Array Nat) (i j : Nat) : List Nat :=
  (S.extract i j).toList

/-- Step 1 of Match (sec-match): a literal of code points `cps` at `i`. -/
def litStep (S : Array Nat) (cps : List Nat) (ci : Bool) (i : Nat) : Option Nat :=
  if litAt S ci cps i then some (i + cps.length) else none

/-- Step 2 of Match (sec-match): a character class or negated class at `i`. -/
def clsStep (S : Array Nat) (negated : Bool) (rs : List (Nat × Nat)) (i : Nat) : Option Nat :=
  match S[i]? with
  | some c => if inRanges c rs != negated then some (i + 1) else none
  | none => none

/-- Step 2 of Match for `.` (sec-match). -/
def anyStep (S : Array Nat) (i : Nat) : Option Nat :=
  if i < S.size then some (i + 1) else none

/-- Step 5 of Match (sec-match): the back-reference `$=x` at `i` in Γ. -/
def backrefStep (S : Array Nat) (Γ : Env) (x : Nat) (i : Nat) : Option Nat :=
  match Γ.lookup x with
  | none => none
  | some t => litStep S t false i

section
variable (g : Grammar) (S : Array Nat) (X : Ext)

/-- The function Match(e, i, Γ) of sec-match as a big-step relation: `Match g S X e i Γ r` holds
    when Match(e, i, Γ) returns `r`, where `none` is **failure** and `some (j, Γ')` is the pair of
    the end offset and the environment. Each constructor is the step of sec-match with the same
    name. The relation has no derivation where Match does not terminate (for example a repetition
    of an expression that matches the empty sequence, which sec-grammar-notation-well-formedness
    excludes). -/
inductive Match : Expr → Nat → Env → Option (Nat × Env) → Prop
  /-- step 1 -/
  | lit {cps ci i Γ} : Match (.lit cps ci) i Γ ((litStep S cps ci i).map (·, Γ))
  /-- step 2 -/
  | cls {neg rs i Γ} : Match (.cls neg rs) i Γ ((clsStep S neg rs i).map (·, Γ))
  /-- step 2 (`.`) -/
  | any {i Γ} : Match .any i Γ ((anyStep S i).map (·, Γ))
  /-- step 4 -/
  | ext {x i Γ} : Match (.ext x) i Γ ((X x i).map (·, Γ))
  /-- step 5 -/
  | backref {x i Γ} : Match (.backref x) i Γ ((backrefStep S Γ x i).map (·, Γ))
  /-- step 3: the definition is matched with the caller's Γ; its bindings are dropped. -/
  | ref {n b i Γ r} : g.rules[n]? = some b → Match b i Γ r →
      Match (.ref n) i Γ (r.map fun p => (p.1, Γ))
  /-- step 6 -/
  | capture {x e i Γ r} : Match e i Γ r →
      Match (.capture x e) i Γ (r.map fun p => (p.1, (x, slice S i p.1) :: p.2))
  /-- step 7.a, failure -/
  | seqFail {e₁ e₂ i Γ} : Match e₁ i Γ none → Match (.seq e₁ e₂) i Γ none
  /-- step 7.b -/
  | seqOk {e₁ e₂ i Γ j Γ₁ r} : Match e₁ i Γ (some (j, Γ₁)) → Match e₂ j Γ₁ r →
      Match (.seq e₁ e₂) i Γ r
  /-- step 8.a -/
  | choiceOk {e₁ e₂ i Γ p} : Match e₁ i Γ (some p) → Match (.choice e₁ e₂) i Γ (some p)
  /-- step 8.b -/
  | choiceNext {e₁ e₂ i Γ r} : Match e₁ i Γ none → Match e₂ i Γ r → Match (.choice e₁ e₂) i Γ r
  /-- step 9.a -/
  | optOk {e i Γ p} : Match e i Γ (some p) → Match (.opt e) i Γ (some p)
  /-- step 9.b -/
  | optNone {e i Γ} : Match e i Γ none → Match (.opt e) i Γ (some (i, Γ))
  /-- step 10, the repetition ends -/
  | starDone {e i Γ} : Match e i Γ none → Match (.star e) i Γ (some (i, Γ))
  /-- step 10, one more repetition -/
  | starStep {e i Γ j Γ₁ r} : Match e i Γ (some (j, Γ₁)) → Match (.star e) j Γ₁ r →
      Match (.star e) i Γ r
  /-- step 11 -/
  | plus {e i Γ r} : Match (.seq e (.star e)) i Γ r → Match (.plus e) i Γ r
  /-- step 12 -/
  | and {e i Γ r} : Match e i Γ r → Match (.and e) i Γ (r.map fun _ => (i, Γ))
  /-- step 13 -/
  | not {e i Γ r} : Match e i Γ r →
      Match (.not e) i Γ (if r.isSome then none else some (i, Γ))

/-- A node of a parse tree (sec-grammar-notation-goal: "for each successful invocation of a
    nonterminal, the nonterminal and the range S[i, j) it matched"): the nonterminal, the range,
    and the nodes of the invocations made while matching its definition. -/
inductive PNode where
  | node (rule start stop : Nat) (children : List PNode)
  /-- A successful match of the external nonterminal `@x` on `S[start, stop)`
      (sec-match step 4). It is not a node of the parse tree of sec-grammar-notation-goal, which
      records nonterminals only: `nodeView` and the JSON output of `parse` leave it out. The
      construction of the abstract syntax (`SvelteSyntax/Build.lean`) reads the expressions,
      patterns and programs of the abstract syntax from these leaves
      (sec-grammar-notation-abstract-syntax: "the expression is the `@Expression` match"). -/
  | ext (x : External) (start stop : Nat)
deriving Repr, Inhabited

/-- A sequence of parse tree nodes, in source order (sec-grammar-notation-goal). -/
abbrev Forest := List PNode

/-- The parse tree contribution of a successful invocation of the nonterminal `n` on `S[i, j)`
    with the forest `ts` of its definition: one node, or, for a hidden nonterminal, the forest
    `ts` in its place (sec-grammar-notation-productions: the hidden nonterminal does not appear
    in the parse tree; the invocations made while matching it still do,
    sec-grammar-notation-goal). -/
def Grammar.node (n i j : Nat) (ts : Forest) : Forest :=
  if g.hidden n then ts else [.node n i j ts]

/-- Match extended with the parse tree (sec-grammar-notation-goal): `MatchT g S X e i Γ r` holds
    when Match(e, i, Γ) returns `r` with, on success, the forest of the nonterminal invocations
    of the match, together with a leaf (`PNode.ext`) for each successful external nonterminal
    of the match. The nodes made inside a lookahead or inside a failed expression are dropped:
    the tree records the invocations that take part in the result (an interpretation of
    sec-grammar-notation-goal, listed in sec-annex-d-syntax-simplifications).
    `MatchT.toMatch` and `Match.toMatchT` show that it is Match with a forest. -/
inductive MatchT : Expr → Nat → Env → Option (Nat × Env × Forest) → Prop
  | lit {cps ci i Γ} : MatchT (.lit cps ci) i Γ ((litStep S cps ci i).map (·, Γ, []))
  | cls {neg rs i Γ} : MatchT (.cls neg rs) i Γ ((clsStep S neg rs i).map (·, Γ, []))
  | any {i Γ} : MatchT .any i Γ ((anyStep S i).map (·, Γ, []))
  | ext {x i Γ} : MatchT (.ext x) i Γ ((X x i).map fun j => (j, Γ, [.ext x i j]))
  | backref {x i Γ} : MatchT (.backref x) i Γ ((backrefStep S Γ x i).map (·, Γ, []))
  | ref {n b i Γ r} : g.rules[n]? = some b → MatchT b i Γ r →
      MatchT (.ref n) i Γ (r.map fun p => (p.1, Γ, g.node n i p.1 p.2.2))
  | capture {x e i Γ r} : MatchT e i Γ r →
      MatchT (.capture x e) i Γ (r.map fun p => (p.1, (x, slice S i p.1) :: p.2.1, p.2.2))
  | seqFail {e₁ e₂ i Γ} : MatchT e₁ i Γ none → MatchT (.seq e₁ e₂) i Γ none
  | seqOk {e₁ e₂ i Γ j Γ₁ ts r} : MatchT e₁ i Γ (some (j, Γ₁, ts)) → MatchT e₂ j Γ₁ r →
      MatchT (.seq e₁ e₂) i Γ (r.map fun p => (p.1, p.2.1, ts ++ p.2.2))
  | choiceOk {e₁ e₂ i Γ p} : MatchT e₁ i Γ (some p) → MatchT (.choice e₁ e₂) i Γ (some p)
  | choiceNext {e₁ e₂ i Γ r} : MatchT e₁ i Γ none → MatchT e₂ i Γ r →
      MatchT (.choice e₁ e₂) i Γ r
  | optOk {e i Γ p} : MatchT e i Γ (some p) → MatchT (.opt e) i Γ (some p)
  | optNone {e i Γ} : MatchT e i Γ none → MatchT (.opt e) i Γ (some (i, Γ, []))
  | starDone {e i Γ} : MatchT e i Γ none → MatchT (.star e) i Γ (some (i, Γ, []))
  | starStep {e i Γ j Γ₁ ts r} : MatchT e i Γ (some (j, Γ₁, ts)) → MatchT (.star e) j Γ₁ r →
      MatchT (.star e) i Γ (r.map fun p => (p.1, p.2.1, ts ++ p.2.2))
  | plus {e i Γ r} : MatchT (.seq e (.star e)) i Γ r → MatchT (.plus e) i Γ r
  | and {e i Γ r} : MatchT e i Γ r → MatchT (.and e) i Γ (r.map fun _ => (i, Γ, []))
  | not {e i Γ r} : MatchT e i Γ r →
      MatchT (.not e) i Γ (if r.isSome then none else some (i, Γ, []))

end

/-- The result of Match (sec-match) without the forest. -/
def strip (r : Option (Nat × Env × Forest)) : Option (Nat × Env) :=
  r.map fun p => (p.1, p.2.1)

end SvelteSyntax
