/-
  Annex D.4 (SvelteSyntax): the `parse` command of `svelte-model`: run the interpreter of Match
  on the generated grammar (sec-grammar-notation-goal) and output the parse tree, in full and in
  the node shape of grammar/node-map.js. The external nonterminals are answered from a table
  (`SvelteCore.ExternalEntry`), computed outside the model (sec-annex-d-core-javascript).
-/
import SvelteSyntax.GrammarFacts
import SvelteSyntax.Preprocess
import Std.Data.HashMap

namespace SvelteSyntax

open SvelteCore Lean

/-- The forest restricted to the nonterminals that `keep` selects; the others are transparent
    (their children take their place), as in grammar/node-map.js
    (sec-grammar-notation-abstract-syntax). The leaves of the external nonterminals are left out. -/
def nodeView (keep : Nat → Bool) : Forest → Forest
  | [] => []
  | .node r i j cs :: rest =>
    (if keep r then [.node r i j (nodeView keep cs)] else nodeView keep cs) ++ nodeView keep rest
  | .ext _ _ _ :: rest => nodeView keep rest

/-- The JSON form of a forest: `{name, start, end, children}` per node, positions in code points
    (sec-grammar-notation-semantics), the shape of the parse trees of grammar/peg.js. The leaves of
    the external nonterminals are not nodes of the parse tree (sec-grammar-notation-goal) and are
    left out. -/
def forestToJson (g : Grammar) : Forest → List Json
  | [] => []
  | .node r i j cs :: rest =>
    Json.mkObj [("name", Json.str (g.names[r]?.getD s!"#{r}")), ("start", toJson i),
      ("end", toJson j), ("children", Json.arr (forestToJson g cs).toArray)] :: forestToJson g rest
  | .ext _ _ _ :: rest => forestToJson g rest

/-- A number for each external nonterminal (sec-external-nonterminals), to key the table. -/
def External.index : External → Nat
  | .expression => 0
  | .eachBlockExpression => 1
  | .pattern => 2
  | .snippetParameters => 3
  | .lexicalDeclaration => 4
  | .program => 5
  | .styleSheet => 6
  | .unicodeIDStart => 7
  | .unicodeIDContinue => 8
  | .unicodeUppercaseLetter => 9

/-- The external recognizer of a table of answers (sec-external-nonterminals-conventions), as
    `SvelteCore.SyntaxTable.toJsSyntax` defines it: the first entry for an external and a
    position gives the answer, and an external without an entry fails. -/
def extOfTable (es : List ExternalEntry) : Ext :=
  let m : Std.HashMap Nat (Option Nat) :=
    es.foldl (fun m e => m.insertIfNew (e.start * 16 + External.index e.external) e.stop) {}
  fun x i => (m[i * 16 + External.index x]?).join

/-- Whether an answer `S[i, j)` of the external nonterminal `x` is one the specification allows:
    `i ≤ j` (sec-external-nonterminals-conventions), `j ≤ |S|` (sec-grammar-notation-semantics),
    and `j > i` unless `x` may match the empty sequence (`External.mayBeEmpty`, from the clause of
    each external nonterminal). -/
def answerOk (S : Array Nat) (x : External) (i j : Nat) : Bool :=
  decide (i ≤ j) && decide (j ≤ S.size) && (j != i || External.mayBeEmpty x)

/-- The recognizer `X` restricted to the answers that `answerOk` allows; the others fail
    (sec-external-nonterminals-conventions). `parse` rejects a table with such an answer
    (`entryError`), so on the tables it runs this changes nothing; it makes `ExtSound` hold for
    every table (`guardExt_sound`). -/
def guardExt (S : Array Nat) (X : Ext) : Ext := fun x i =>
  match X x i with
  | some j => if answerOk S x i j then some j else none
  | none => none

/-- **The recognizer of `parse` respects the conventions of the external nonterminals**: a match ends at or after its start and within the input, and only `@Program` and `@StyleSheet` can match the empty sequence (sec-external-nonterminals-conventions). -/
theorem guardExt_sound (S : Array Nat) (X : Ext) :
    ExtSound External.mayBeEmpty S (guardExt S X) := by
  intro x i j h
  simp only [guardExt] at h
  split at h
  · split at h
    · rename_i hok
      cases h
      simp only [answerOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        bne_iff_ne, ne_eq] at hok
      obtain ⟨⟨h1, h2⟩, h3⟩ := hok
      exact ⟨h1, h2, fun e => h3.resolve_left (· e)⟩
    · cases h
  · cases h

/-- The recognizer that `parse` uses for a table (sec-external-nonterminals-conventions). -/
def tableExt (S : Array Nat) (es : List ExternalEntry) : Ext := guardExt S (extOfTable es)

/-- The reason an entry of the table is not an answer that the specification allows
    (`answerOk`: sec-external-nonterminals-conventions, sec-grammar-notation-semantics and the
    clause of each external nonterminal), if it is not. -/
def entryError (S : Array Nat) (e : ExternalEntry) : Option String :=
  match e.stop with
  | none => none
  | some j =>
    if answerOk S e.external e.start j then none
    else some s!"invalid answer for an external nonterminal: start {e.start}, stop {j}, \
      source length {S.size} (an external matches S[start, stop) with start ≤ stop ≤ length, \
      and only @Program and @StyleSheet may match the empty sequence)"

/-- The input of `parse`: the source text after preprocessing (sec-preprocesscomponentsource),
    the answers of the external nonterminals, the start nonterminal (default `Component`), whether
    a match of a prefix is accepted (default: the whole input must match,
    sec-grammar-notation-goal), and whether to output the full parse tree. -/
structure ParseInput where
  source : Option String
  units : Option (List Nat)
  externals : Option (List ExternalEntry)
  start : Option String
  «prefix» : Option Bool
  full : Option Bool
deriving FromJson

/-- Run Match of the start nonterminal at position 0 with the empty environment
    (sec-grammar-notation-goal), with the fuel `Generated.fuel` (which suffices, `parse_fuel`),
    after rejecting a table with an answer that the specification does not allow (`entryError`),
    and describe the result as JSON: `ok` (matched, and the whole
    input unless `prefix`), `end` (the end of the match, or null on failure), `nodes` (the node
    tree of grammar/node-map.js) and, if `full`, `tree` (every non-hidden nonterminal). -/
def runParse (inp : ParseInput) : Except String Json := do
  let g := Generated.grammar
  let S : Array Nat ← match inp.units, inp.source with
    | some us, _ => pure (utf16ToCps us).toArray
    | none, some s => pure (s.toList.map Char.toNat).toArray
    | none, none => throw "an input needs `source` or `units`"
  let startName := inp.start.getD "Component"
  let some start := g.find? startName | throw s!"unknown nonterminal {startName}"
  let es := inp.externals.getD []
  if let some msg := es.findSome? (entryError S) then throw msg
  match interp g S (tableExt S es) (Generated.fuel S.size) (.ref start) 0 [] with
  | none => throw "out of fuel"
  | some none => return Json.mkObj [("ok", false), ("end", Json.null), ("nodes", Json.arr #[])]
  | some (some (j, _, ts)) =>
    let ok := inp.prefix.getD false || j == S.size
    let nodes := nodeView (fun r => Generated.nodeKinds.contains r) ts
    let base := [("ok", toJson ok), ("end", toJson j),
      ("nodes", Json.arr (forestToJson g nodes).toArray)]
    return Json.mkObj (if inp.full.getD false then
      base ++ [("tree", Json.arr (forestToJson g ts).toArray)] else base)

/-- **`parse` never runs out of fuel** (sec-grammar-notation-goal, sec-match): for every source
    text, every table of answers and every nonterminal, the interpreter call of `runParse` has a
    result, which by `interp_sound_match` is the result of Match with the recognizer `tableExt`. -/
theorem parse_fuel (S : Array Nat) (es : List ExternalEntry) {n : Nat}
    (hn : n < Generated.grammar.rules.size) :
    interp Generated.grammar S (tableExt S es) (Generated.fuel S.size) (.ref n) 0 [] ≠ none :=
  Generated.interp_fuel S _ (guardExt_sound S _) hn (Nat.zero_le _) [] (Nat.le_refl _)

/-- `svelte-model parse` (sec-annex-d-core-executable): one input object, or an array of them
    (answered by an array of outputs). -/
def parseCommand : SvelteCore.Command where
  name := "parse"
  summary := "match the grammar of the specification (Annex D.4); input {source, externals, start?, prefix?, full?} or an array of them"
  run j := do
    match j with
    | .arr xs => return Json.arr (← xs.mapM fun x => do runParse (← fromJson? x))
    | x => runParse (← fromJson? x)

end SvelteSyntax
