/-
  Annex D.4 (SvelteSyntax): build-time checks of the interpreter on the generated grammar
  (sec-grammar-notation-goal) and of the `parse` command, on small components.
-/
import SvelteSyntax.Parse

namespace SvelteSyntax.Examples

open SvelteSyntax SvelteCore Lean

/-- Parse `src` from `Component` with the given answers of the external nonterminals
    (`(external, start, end)`), and return whether it matched and the full parse tree as JSON
    (sec-grammar-notation-goal), or the error of the command. -/
def runFull (src : String) (exts : List (External × Nat × Nat)) : Except String (Bool × Json) :=
  let inp : ParseInput :=
    { source := src, externals := some (exts.map fun (x, a, b) => ⟨x, a, some b⟩),
      start := none, «prefix» := none, full := some true }
  match runParse inp with
  | .ok j => .ok ((j.getObjValAs? Bool "ok").toOption.getD false, j.getObjValD "tree")
  | .error e => .error e

/-- Whether `src` is matched by the grammar with the given answers (sec-grammar-notation-goal). -/
def run (src : String) (exts : List (External × Nat × Nat)) : Option Bool :=
  match runFull src exts with
  | .ok (ok, _) => some ok
  | .error _ => none

/-- The name, start and end of the root of a parse tree (sec-grammar-notation-goal). -/
def root (t : Json) : Option (String × Nat × Nat) := do
  let n ← (t.getArrVal? 0).toOption
  return (← (n.getObjValAs? String "name").toOption, ← (n.getObjValAs? Nat "start").toOption,
    ← (n.getObjValAs? Nat "end").toOption)

-- Text and an element with a matching end tag (sec-grammar-notation-captures): the whole input is
-- matched, and the root of the tree is the invocation of the goal symbol `Component` on S[0, 8).
#guard (match runFull "<p>a</p>" [] with
  | .ok (ok, t) => ok && root t == some ("Component", 0, 8)
  | .error _ => false)

-- An expression tag: `@Expression` answered by the table (sec-external-nonterminals).
#guard run "{x}" [(.expression, 1, 2)] == some true

-- Without an answer, the external fails, and so does the component.
#guard run "{x}" [] == some false

-- The end tag must repeat the name of the start tag (`$=tag`): `</b>` does not close `<a>`.
#guard run "<a></b>" [] == some false
#guard run "<a><b></b></a>" [] == some true

-- An omitted end tag: a `p` is closed by a following `div` start tag (sec-elements).
#guard run "<div><p>a<div></div></div>" [] == some true

-- An if block (sec-if-block).
#guard run "{#if x}a{:else}b{/if}" [(.expression, 5, 6)] == some true

-- An answer that the specification does not allow is rejected, not run
-- (sec-external-nonterminals-conventions, sec-external-unicode): an empty match of
-- `@UnicodeIDContinue`, an end before the start, an end beyond the input.
#guard run "<Ab/>" [(.unicodeIDContinue, 2, 2)] == none
#guard run "{x}" [(.expression, 2, 1)] == none
#guard run "{x}" [(.expression, 1, 9)] == none
-- An empty `@StyleSheet` or `@Program` is allowed (sec-externalstylesheet, sec-externalprogram).
#guard (run "<style></style>" [(.styleSheet, 7, 7)]).isSome

/-- A grammar for the hidden nonterminals: `A ::= _H`, `_H ::= B`, `B ::= "b"`
    (sec-grammar-notation-productions). -/
def hiddenGrammar : Grammar :=
  { names := #["A", "_H", "B"], rules := #[.ref 1, .ref 2, .lit [98] false], captures := #[] }

-- A hidden nonterminal does not appear in the parse tree; the invocations made while matching it
-- do (sec-grammar-notation-productions, sec-grammar-notation-goal).
#guard (match interp hiddenGrammar #[98] (fun _ _ => none) 10 (.ref 0) 0 [] with
  | some (some (1, _, [.node 0 0 1 [.node 2 0 1 []]])) => true
  | _ => false)

end SvelteSyntax.Examples
