/-
  Annex D.4 (SvelteSyntax), work package 00-front-06: the command `svelte-model parts-note`. It decides whether a source
  text is accepted, and gives the code of its syntax error (`Pkg00Front04.note`), with the recognizer `partsExt`: the
  answers of `@SnippetParameters`, `@LexicalDeclaration` and `@Program` are computed as well, from the names, the type
  annotations and the tokens that an ECMAScript parser reads, and `@StyleSheet` by `styleSheet`.

  `parts_note` carries the theorems of this package over to what the command writes. The generator
  tools/lean-packages/00-front-06.js runs the command.
-/
import SvelteSyntax.Pkg00Front06Req
import SvelteSyntax.Pkg00Front06Sheet
import SvelteSyntax.Pkg00Front05Command

namespace SvelteSyntax.Pkg00Front06

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full Lean
open SvelteSyntax.Pkg00Front04 (noteCode TsNodes TypedEntry nodesOf Reads PatternBegins EndsWell)
open SvelteSyntax.Pkg10TemplateTags02 (sourceOf)
open SvelteSyntax.Pkg00Front05 (TextTable Query automatonOf ecmaNote ecma_note nodeJson parse Tok Lex)

/-- The content of a script whose text ends at `stop`: the ends of the tokens that the parser reads at the positions of it
    (`moduleToken`), and, if it is a *ModuleItemList*, its tokens (`moduleItems`) with the names it declares and exports. -/
structure ScriptTable where
  stop : Nat
  ends : List (Nat × Nat)
  tokens : Option (List (Nat × Nat))
  declared : List String
  exported : List String
  error : Bool
deriving FromJson

/-- The tables of one parser (`Parts`). The names, annotations, statements and scripts are those of the source text. -/
structure PartsTable where
  texts : List TextTable
  bindingIdentifiers : List (Nat × Nat)
  propertyNames : List (Nat × Nat)
  annotations : List (Nat × Nat)
  typeParameters : List (Nat × Nat)
  parametersErrors : List (Nat × Nat)
  declarationErrors : List (Nat × Nat)
  otherStatements : List Nat
  failures : List (Nat × Nat)
  scripts : List ScriptTable
deriving FromJson

/-- The parts that the tables define. A position without an entry begins nothing. -/
def PartsTable.parts (E : PartsTable) : Parts where
  assignment := automatonOf (E.texts.map fun t => ((t.text.toList.map Char.toNat).toArray, t.runs))
  bindingIdentifier _ q := E.bindingIdentifiers.lookup q
  propertyName _ q := E.propertyNames.lookup q
  annotation _ q := E.annotations.lookup q
  typeParameters _ a b := E.typeParameters.contains (a, b)
  parametersError _ a b := E.parametersErrors.contains (a, b)
  declarationError _ a b := E.declarationErrors.contains (a, b)
  otherStatement _ i := E.otherStatements.contains i
  failure _ i := (E.failures.lookup i).getD i
  moduleToken T _ q := match E.scripts.find? (·.stop == T.size) with
    | none => .invalid q
    | some s => match s.ends.lookup q with
      | some e => .token e
      | none => .invalid q
  moduleItems T toks := match E.scripts.find? (·.stop == T.size) with
    | none => none
    | some s => if s.tokens = some toks then
        some ⟨s.declared.map stringToCps, s.exported.map stringToCps, s.error⟩ else none

/-- One input of `parts-note`: the source text, [TS], the answers of the Unicode external nonterminals, the parser for [TS] and
    for [TS] true, and the TypeScript syntax of the matches with [TS] true. -/
structure PartsItem where
  source : String
  ts : Bool
  externals : List ExternalEntry
  module : PartsTable
  moduleTs : PartsTable
  typed : List TypedEntry
  queries : List Query
deriving FromJson

/-- The parsers of an item; the recognizer does not use the one for *Script*. -/
def PartsItem.family (it : PartsItem) : Family := fun _ ts => if ts = it.ts then it.module.parts else it.moduleTs.parts

/-- **What `parts-note` computes**: `Pkg00Front04.note` with the recognizer `partsExt`. -/
def partsNote (F : Family) (S : Array Nat) (ts : Bool) (X XT : Ext) (T : TsNodes) : Except String (Option String) :=
  ecmaNote (ecmas F) S ts X XT T

/-- The output for a position: the end of the match, the expression that is read, and whether a script is a *Module* of ECMA-262. -/
def runPart (F : Family) (S : Array Nat) (ts : Bool) (X : Ext) (q : Query) : Json :=
  let stop := match q.ext with
    | .styleSheet => styleSheet S q.start
    | x => partsExt F S ts X x q.start
  Json.mkObj ([("stop", toJson stop)] ++ match q.ext, stop with
    | .expression, _ => match parse (F .module ts).assignment S q.start with
      | .parsed m _ _ => [("node", nodeJson m)]
      | .failed _ => []
    | .program, some k => [("isModule", toJson (isModule (F .module ts) (upTo S k) q.start))]
    | _, _ => [])

/-- The output of `parts-note` for one item. -/
def runParts (it : PartsItem) : Except String Json := do
  let S := sourceOf it.source
  if let some msg := it.externals.findSome? (entryError S) then throw msg
  let X := tableExt S it.externals
  let answers := toJson (it.queries.map (runPart it.family S it.ts X))
  match ← partsNote it.family S it.ts X X (nodesOf it.typed) with
  | none => return Json.mkObj [("ok", true), ("answers", answers)]
  | some c => return Json.mkObj [("ok", false), ("code", toJson c), ("answers", answers)]

/-- The input of `parts-note`. -/
structure PartsInput where
  items : List PartsItem
deriving FromJson

/-- `svelte-model parts-note` (sec-annex-d-core-executable). -/
def partsNoteCommand : SvelteCore.Command where
  name := "parts-note"
  summary := "acceptance and the code of the syntax error of a source text, with the external nonterminals for snippet parameters, declarations, scripts and style sheets computed from names, annotations and tokens (sec-external-nonterminals, Annex D.4); input {items: [{source, ts, externals, module, moduleTs, typed, queries: [{ext, start}]}]}; output [{ok, code?, answers: [{stop, node?, isModule?}]}]"
  run j := do
    let inp : PartsInput ← fromJson? j
    return Json.arr (← inp.items.toArray.mapM runParts)

variable {F : Family} {ts : Bool} {X XT : Ext} {T : TsNodes} {o : Option String}

/-- **The output of the command** is acceptance, or the code of `noteCode`, for the recognizer `partsExt` of the theorems, with the
    declaration oracle of the parser `structured`, for every source text and all tables. -/
theorem parts_note (source : String) (h : partsNote F (sourceOf source) ts X XT T = .ok o) :
    let S := sourceOf source
    let Y := partsExt F S ts X
    let XTs := if ts then none else some (partsExt F S true XT)
    o = noteCode S Y XTs T ((structured (F .module ts)).parser S).declOracle ∧ XTs.isNone = ts ∧
      (o = none ↔ ∃ Γ, Match grammar S Y (.ref goal) 0 [] (some (S.size, Γ))) ∧
      (∀ (i c : Nat), S[i]? = some c → c < 0x110000) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := ecma_note source h
  exact ⟨h1, h2, h3, h4⟩

end SvelteSyntax.Pkg00Front06
