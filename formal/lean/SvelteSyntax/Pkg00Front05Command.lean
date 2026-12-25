/-
  Annex D.4 (SvelteSyntax), work package 00-front-05: the command `svelte-model ecma-note`. It decides whether a source
  text is accepted, and gives the code of its syntax error (`Pkg00Front04.note`), with the recognizer `ecmaExt`: the
  answers of `@Expression`, `@EachBlockExpression`, `@Pattern` and `@Program` are computed, and not read from the input.

  The input gives what the model takes from ECMA-262 (`Ecma`) as tables: the tokens and the tree of the
  *AssignmentExpression*s that the parser reads at the positions of each text, the ends of binding identifiers and of property names, and
  the results for statements and parameter lists. `ecma_note` carries the theorems of this package over to what
  the command writes. The generator tools/lean-packages/00-front-05.js runs the command.
-/
import SvelteSyntax.Pkg00Front05Goal

namespace SvelteSyntax.Pkg00Front05

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01 Lean
open SvelteSyntax.Pkg00Front04 (firstCode noteCode TsNodes TypedEntry nodesOf note note_setting Reads PatternBegins EndsWell)
open SvelteSyntax.Pkg10TemplateTags01 (Parser ParserTable tagExt ParametersBy DeclarationsBy tagExt_spec)
open SvelteSyntax.Pkg10TemplateTags02 (sourceOf)

/-- A node of the input: `kind` is `paren`, `sequence`, `as`, `assignment` or another name, and `at` the start of the type of an
    `as` expression and of the right operand of an assignment (`Shape`). -/
inductive NodeJson where
  | mk (kind : String) («at» start stop : Nat) (parts : List NodeJson)

/-- The node of a JSON value, up to a depth. -/
def nodeOfJson : Nat → Json → Except String NodeJson
  | 0, _ => throw "the expression is too deep"
  | n + 1, j => do
    let kind ← j.getObjValAs? String "kind"
    let start ← j.getObjValAs? Nat "start"
    let stop ← j.getObjValAs? Nat "stop"
    let a := (j.getObjValAs? Nat "at").toOption.getD 0
    let parts ← match j.getObjVal? "parts" with
      | .ok (.arr l) => l.toList.mapM (nodeOfJson n)
      | _ => pure []
    return .mk kind a start stop parts

instance : FromJson NodeJson := ⟨nodeOfJson 1000⟩

mutual
/-- The node of the model (sec-external-nonterminals-parse-expression). -/
def NodeJson.node : NodeJson → Node
  | .mk k a s e l => .mk (if k = "paren" then .paren else if k = "sequence" then .sequence else if k = "as" then .asType a
      else if k = "assignment" then .assignment a else .other) s e (nodesJson l)
def nodesJson : List NodeJson → List Node
  | [] => []
  | n :: l => n.node :: nodesJson l
end

/-- What the ECMAScript parser reads for an *AssignmentExpression* whose first token is at `start`: its tokens; after them
    the next token, up to `next`, or the text at `invalid`, which is no token; the tree of the tokens, or the
    position `error` of the failure. -/
structure RunEntry where
  start : Nat
  tokens : List (Nat × Nat)
  next : Option (Nat × Nat)
  invalid : Option Nat
  node : Option NodeJson
  error : Option Nat
deriving FromJson

/-- The runs in one text. -/
structure TextTable where
  text : String
  runs : List RunEntry
deriving FromJson

/-- The tables of one parser (`Ecma`). -/
structure EcmaTable where
  texts : List TextTable
  bindingIdentifiers : List (Nat × Nat)
  propertyNames : List (Nat × Nat)
  programs : List (Nat × Nat)
  parser : ParserTable
deriving FromJson

/-- The run for the tokens read so far, or for the first token. -/
def findRun (l : List (Array Nat × List RunEntry)) (T : Array Nat) (toks : List Tok) (q : Nat) : Option RunEntry :=
  match l.find? (·.1 == T) with
  | some (_, rs) => rs.find? (·.start == (toks.head?.map (·.1)).getD q)
  | none => none

/-- *AssignmentExpression* from the runs. A position without a run begins no token. -/
def automatonOf (l : List (Array Nat × List RunEntry)) : Automaton where
  lex T toks q := match findRun l T toks q with
    | none => .invalid q
    | some r => match r.tokens[toks.length]? with
      | some t => if t.1 = q then .token t.2 else .invalid q
      | none => match r.invalid with
        | some p => .invalid p
        | none => .token ((r.next.map (·.2)).getD q)
  continues T toks t := match findRun l T toks t.1 with
    | none => false
    | some r => r.tokens[toks.length]? == some t
  finish T toks := match findRun l T toks 0 with
    | none => .error 0
    | some r => match r.node with
      | some n => .ok n.node
      | none => .error (r.error.getD 0)

/-- The parser that the tables define (sec-external-nonterminals-ecmascript-parser). The names, the statements and the
    parameter lists are those of the source text. -/
def EcmaTable.ecma (E : EcmaTable) : Ecma where
  assignment := automatonOf (E.texts.map fun t => ((t.text.toList.map Char.toNat).toArray, t.runs))
  bindingIdentifier _ q := E.bindingIdentifiers.lookup q
  propertyName _ q := E.propertyNames.lookup q
  parser _ := E.parser.parser
  program _ i k := E.programs.contains (i, k)

/-- A position at which the output gives the answer of an external nonterminal. -/
structure Query where
  ext : External
  start : Nat
deriving FromJson

/-- One input of `ecma-note`: the source text, [TS], the answers of the other external nonterminals, the parser for the
    *Module* goal symbol for [TS] and for [TS] true, the parser for the *Script* goal symbol for [TS], and the TypeScript
    syntax of the matches with [TS] true. -/
structure EcmaItem where
  source : String
  ts : Bool
  externals : List ExternalEntry
  module : EcmaTable
  moduleTs : EcmaTable
  script : Option EcmaTable
  typed : List TypedEntry
  queries : List Query
deriving FromJson

/-- The parsers of an item. Without a parser for *Script*, that for *Module* stands in for it: the recognizer does not use it
    (`module_goal`). -/
def EcmaItem.ecmas (it : EcmaItem) : Ecmas := fun g ts => match g with
  | .module => if ts = it.ts then it.module.ecma else it.moduleTs.ecma
  | .script => (it.script.getD it.module).ecma

/-- **What `ecma-note` computes**: `Pkg00Front04.note` with the recognizer `ecmaExt`. -/
def ecmaNote (Es : Ecmas) (S : Array Nat) (ts : Bool) (X XT : Ext) (T : TsNodes) : Except String (Option String) :=
  note S ts ((Es .module ts).parser S) ((Es .module true).parser S) (inner (Es .module ts) S ts X) (inner (Es .module true) S true XT) T

/-- Whether the text at `i` is an error only in strict mode code (`StrictError`); for the parameters of a snippet, `i` is the
    position after the `(`. -/
def strictError (Es : Ecmas) (S : Array Nat) (ts : Bool) (x : External) (i : Nat) : Bool :=
  match x with
  | .expression => (externalExpression (Es .script ts).assignment S i).isSome && (externalExpression (Es .module ts).assignment S i).isNone
  | .pattern => (bindingPattern (Es .script ts) S i).isSome && (bindingPattern (Es .module ts) S i).isNone
  | .program => (externalProgram (Es .script ts) S i).isSome && (externalProgram (Es .module ts) S i).isNone
  | .eachBlockExpression =>
    (eachExpression (Es .script ts).assignment S i).isSome && (eachExpression (Es .module ts).assignment S i).isNone
  | .snippetParameters => (((Es .script ts).parser S).parameters i).isSome && (((Es .module ts).parser S).parameters i).isNone
  | .lexicalDeclaration => match ((Es .script ts).parser S).statement i, ((Es .module ts).parser S).statement i with
    | .declaration _, .fails p => decide (p < S.size)
    | _, _ => false
  | _ => false

theorem strictError_sound {Es : Ecmas} {S : Array Nat} {ts : Bool} {x : External} {i : Nat} (hi : i ≤ S.size)
    (h : strictError Es S ts x i = true) : StrictError Es ts S x i := by
  unfold strictError at h
  split at h
  · simp only [Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨f, h1⟩, h2⟩ := h
    obtain ⟨m, r, h3⟩ := (externalExpression_iff hi).mp h1
    exact .expression h3 fun m f r h => by rw [(externalExpression_iff hi).mpr ⟨m, r, h⟩] at h2; cases h2
  · simp only [Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨f, h1⟩, h2⟩ := h
    exact .pattern (bindingPattern_iff.mp h1) fun e h => by rw [bindingPattern_iff.mpr h] at h2; cases h2
  · simp only [Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨f, h1⟩, h2⟩ := h
    exact .program h1 h2
  · simp only [Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨m, e⟩, h1⟩, h2⟩ := h
    exact .collection ((eachExpression_iff hi).mp h1) fun m e h => by rw [(eachExpression_iff hi).mpr h] at h2; cases h2
  · simp only [Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨e, h1⟩, h2⟩ := h
    exact .parameters h1 h2
  · split at h
    · exact .declaration ‹_› ‹_› (by simpa using h)
    · cases h
  · cases h

/-- The name of a shape in the output. -/
def Shape.name : Shape → String
  | .paren => "paren" | .sequence => "sequence" | .asType _ => "as" | .assignment _ => "assignment" | .other => "other"

/-- The range of a node, its shape, and the ranges of its parts. -/
def nodeJson (m : Node) : Json := Json.mkObj [("kind", toJson m.shape.name), ("start", toJson m.start), ("stop", toJson m.stop),
  ("parts", toJson (m.parts.map fun p => (p.start, p.stop)))]

/-- The output for a position: the end of the match, and the expression that is read. -/
def runQuery (it : EcmaItem) (S : Array Nat) (Y : Ext) (q : Query) : Json :=
  let A := (it.ecmas .module it.ts).assignment
  let n : Option Node := match q.ext with
    | .expression => match parse A S q.start with
      | .parsed m _ _ => some m
      | .failed _ => none
    | .eachBlockExpression => (eachExpression A S q.start).map (·.1)
    | _ => none
  Json.mkObj ([("stop", toJson (Y q.ext q.start))] ++ (n.map fun m => ("node", nodeJson m)).toList ++
    (if it.script.isSome then [("strictError", toJson (strictError it.ecmas S it.ts q.ext q.start))] else []))

/-- The output of `ecma-note` for one item. -/
def runEcma (it : EcmaItem) : Except String Json := do
  let S := sourceOf it.source
  if let some msg := it.externals.findSome? (entryError S) then throw msg
  let X := tableExt S it.externals
  let answers := toJson (it.queries.map (runQuery it S (ecmaExt it.ecmas S it.ts X)))
  match ← ecmaNote it.ecmas S it.ts X X (nodesOf it.typed) with
  | none => return Json.mkObj [("ok", true), ("answers", answers)]
  | some c => return Json.mkObj [("ok", false), ("code", toJson c), ("answers", answers)]

/-- The input of `ecma-note`. -/
structure EcmaInput where
  items : List EcmaItem
deriving FromJson

/-- `svelte-model ecma-note` (sec-annex-d-core-executable). -/
def ecmaNoteCommand : SvelteCore.Command where
  name := "ecma-note"
  summary := "acceptance and the code of the syntax error of a source text, with the external nonterminals for expressions, collections, patterns and scripts computed from the tokens of an ECMAScript parser (sec-external-nonterminals, Annex D.4); input {items: [{source, ts, externals, module, moduleTs, script?, typed, queries: [{ext, start}]}]}; output [{ok, code?, answers: [{stop, node?, strictError?}]}]"
  run j := do
    let inp : EcmaInput ← fromJson? j
    return Json.arr (← inp.items.toArray.mapM runEcma)

variable {Es : Ecmas} {ts : Bool} {X XT : Ext} {T : TsNodes} {o : Option String}

/-- **The output of the command** is acceptance, or the code of `noteCode`, for the recognizer `ecmaExt`; the hypotheses of the
    theorems on the external nonterminals and on the parser hold for it, for every source text and all tables. With
    [TS] false, the second match is that of `ecmaExt` with [TS] true. -/
theorem ecma_note (source : String) (h : ecmaNote Es (sourceOf source) ts X XT T = .ok o) :
    let S := sourceOf source
    let Y := ecmaExt Es S ts X
    o = noteCode S Y (if ts then none else some (ecmaExt Es S true XT)) T ((Es .module ts).parser S).declOracle ∧
      (if ts then none else some (ecmaExt Es S true XT)).isNone = ts ∧
      (o = none ↔ ∃ Γ, Match grammar S Y (.ref goal) 0 [] (some (S.size, Γ))) ∧
      (∀ (i c : Nat), S[i]? = some c → c < 0x110000) ∧ Reads S Y ((Es .module ts).parser S) ∧ PatternBegins S Y ∧ EndsWell S Y := by
  have h1 := note_setting source h
  have h2 := (Pkg00Front04.command_code h).1
  refine ⟨?_, by cases ts <;> rfl, h2, Pkg10TemplateTags02.source_valid source, h1.2.2.2.2⟩
  unfold ecmaNote note at h
  split at h
  · cases h
  · split at h
    · exact (Except.ok.inj h).symm
    · cases h

end SvelteSyntax.Pkg00Front05
