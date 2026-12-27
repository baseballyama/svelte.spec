/-
  Annex D.12 (SvelteElements), package 00-front-12: the subcommand `compile-verdict` of `svelte-model`
  (sec-annex-d-core-executable): what the compiler does with a source text.

  Input: `{namedReferences, namedReferencesTwo, items}`. An item for a component has `note`, the source
  text with the answers of the parsers and of the external nonterminals (the input of
  `syntax-note`), `selfClosing`, the positions of markup.error.expression-runs-on, and `facts`, or null where the parser of the generator does not accept the source text: the
  fields of the input of `check-unified` (the abstract syntax that they contain is not used: the command
  constructs it), `trees` and `keys`. An item for a Svelte module has `module`: null, or the fields of
  the input of `check-module-unified` and `trees`.
  Output: for each item `{accepted, code?, codes}`, or `{error}`: `codes` are the codes of all errors,
  and `code` is that of the outcome.
-/
import SvelteElements.Pkg00Front12Compile
import SvelteStatic.UnifiedCommand
import SvelteStatic.Pkg05DerivedEffects01Command
import SvelteStatic.Pkg06Props01Decl
import SvelteSyntax.Pkg00Front04Command
import SvelteSyntax.Pkg01SourceText07Req

namespace SvelteElements.Pkg00Front12

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Es
open SvelteSyntax (Ext NamedRefs)
open SvelteSyntax.Pkg00Front04 (TsNodes NoteItem nodesOf)
open SvelteSyntax.Pkg10TemplateTags01 (Parser tagExt tagExt_spec)
open SvelteSyntax.Pkg01SourceText07 (bounded bounded_sound)

/-- The source of an item: the recognizer of the external nonterminals is `tagExt`, for the results `P`
    and `PT` of the parsers for [TS] and for [TS] true, and `@Program` ends at the first end tag
    (`bounded`, source.script.end-tag). -/
def sourceFor (input : List Nat) (ts : Bool) (refs : NamedRefs) (P PT : Parser) (X XT : Ext) (T : TsNodes)
    (F : Nat → Bool) (facts : CompInput) : Source where
  input
  ts
  refs
  X := bounded (sourceOf input) (tagExt (sourceOf input) ts P X)
  XT := bounded (sourceOf input) (tagExt (sourceOf input) true PT XT)
  T
  D := P.declOracle
  F
  facts

/-- **What the command computes for a component**: `compile`, or an error message when the syntax trees are
    not those of a parser. -/
def verdict (s : Source) : Except String Outcome :=
  match s.component with
  | none => .ok s.compile
  | some c => if s.facts.okB c then .ok s.compile else .error "the syntax trees are not those of a parser"

/-- What the command computes for a Svelte module. -/
def moduleOutcome (m : Option ModInput) : Except String Outcome :=
  match m with
  | none => .ok (compileModule none)
  | some i => if i.prog.ok then .ok (compileModule (some i)) else .error "the syntax trees are not those of a parser"

/-- **The theorems of the package hold for the command**: whatever the input, an outcome that it
    writes is that of `compile` for a source whose external parts satisfy `Source.Ok`. The command reads the source
    text as a string. -/
theorem verdict_ok {text : String} {ts refs P PT X XT T F facts} {o : Outcome}
    (h : verdict (sourceFor (SvelteSyntax.stringToCps text) ts refs P PT X XT T F facts) = .ok o) :
    (sourceFor (SvelteSyntax.stringToCps text) ts refs P PT X XT T F facts).Ok ∧
      (sourceFor (SvelteSyntax.stringToCps text) ts refs P PT X XT T F facts).compile = o := by
  have hv := SvelteStatic.Pkg00Front12.valid_string text
  generalize SvelteSyntax.stringToCps text = input at h hv ⊢
  have e1 := bounded_sound (tagExt_spec (sourceOf input) ts P X).1
  have e2 := bounded_sound (tagExt_spec (sourceOf input) true PT XT).1
  generalize hs : sourceFor input ts refs P PT X XT T F facts = s at h
  have h0 : ∀ c ∈ s.input, c.isValidChar := by subst hs; exact hv
  have h1 : SvelteSyntax.ExtSound SvelteSyntax.External.mayBeEmpty s.S s.X ∧
      SvelteSyntax.ExtSound SvelteSyntax.External.mayBeEmpty s.S s.XT := by subst hs; exact ⟨e1, e2⟩
  unfold verdict at h
  split at h
  · rename_i hc
    exact ⟨⟨h0, h1.1, h1.2, fun c h => by rw [hc] at h; cases h⟩, Except.ok.inj h⟩
  · rename_i c hc
    split at h
    · rename_i hk
      refine ⟨⟨h0, h1.1, h1.2, fun c' h' => ?_⟩, Except.ok.inj h⟩
      rw [hc] at h'; cases h'
      exact (CompInput.okB_iff _ _).mp hk
    · cases h

theorem moduleOutcome_ok {m : Option ModInput} {o : Outcome} (h : moduleOutcome m = .ok o) :
    (∀ i, m = some i → i.Ok) ∧ compileModule m = o := by
  unfold moduleOutcome at h
  split at h
  · exact ⟨fun _ h => (by cases h), Except.ok.inj h⟩
  · split at h
    · rename_i hk
      exact ⟨fun _ h => (by cases h; exact hk), Except.ok.inj h⟩
    · cases h

/-- The `facts` of an item for a component. -/
def readFacts (j : Lean.Json) : Except String CompInput := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← fieldD j "codes" {}
  let compileOptions : OptValue ← fieldD j "compileOptions" i.options.toCompile
  let groups : List PlacedGroup ← fieldD j "es" []
  let renderer : A11y.RendererOption ← fieldD j "renderer" .unset
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let trees : List Es ← fieldD j "trees" []
  let keys ← fieldD j "keys" []
  return { u := Pkg06Props01.eraseInput { groups, «syntax» := i.«syntax», «static» := i.«static», codes := codes.toJsCodes, compileOptions, renderer, side }
           tree := Pkg05DerivedEffects01.treesIn trees
           keys }

/-- The input of the early errors where there are no facts. -/
def noFacts : CompInput where
  u := { «syntax» := { externals := [], fragments := [] }, «static» := { bound := [], sites := [] },
         codes := ({} : CodesTable).toJsCodes, compileOptions := .object [] }
  tree := fun _ => []
  keys := []

/-- The `module` of an item for a Svelte module. -/
def readModule (j : Lean.Json) : Except String ModInput := do
  let m : ModuleInput ← Lean.fromJson? j
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let options : OptValue ← fieldD j "compileOptions" (.object [])
  let trees : List Es ← fieldD j "trees" []
  -- the module entry point does not read TypeScript syntax (source.module.no-typescript)
  return { module := { m with roots := Pkg06Props01.eraseAnnL m.roots }, trees, side, options, constructs := [] }

/-- The output of an item. -/
def outputOf (codes : List String) : Outcome → Lean.Json
  | .accepted => Lean.Json.mkObj [("accepted", true), ("codes", Lean.toJson codes)]
  | .rejected k => Lean.Json.mkObj [("accepted", false), ("code", Lean.toJson k), ("codes", Lean.toJson codes)]

/-- The output of `compile-verdict` for one item. -/
def runVerdict (refs : NamedRefs) (j : Lean.Json) : Except String Lean.Json := do
  match j.getObjVal? "module" with
  | .ok v =>
    let m ← match v with
      | .null => pure none
      | v => some <$> readModule v
    return outputOf (moduleCodes m) (← moduleOutcome m)
  | .error _ =>
    let n : NoteItem ← Lean.fromJson? (← j.getObjVal? "note")
    let facts : Option CompInput ← match j.getObjVal? "facts" with
      | .ok .null | .error _ => pure none
      | .ok v => some <$> readFacts v
    let slash : List Nat ← fieldD j "selfClosing" []
    let input := SvelteSyntax.stringToCps n.item.source
    let S := sourceOf input
    if let some msg := n.item.externals.findSome? (SvelteSyntax.entryError S) then throw msg
    let s := sourceFor input n.item.ts refs n.item.parser.parser n.item.parserTs.parser
      (SvelteSyntax.tableExt S n.item.externals) (SvelteSyntax.tableExt S (n.item.externalsTs.getD n.item.externals))
      (nodesOf n.typed) slash.contains (facts.getD noFacts)
    if facts.isNone && s.component.isSome then throw "the grammar matches the source text, and there are no facts"
    return outputOf s.codes (← verdict s)

/-- The subcommand `compile-verdict` (sec-annex-d-core-executable). -/
def verdictCommand : Command where
  name := "compile-verdict"
  summary := "whether the compiler accepts a source text, and the code with which it rejects it " ++
    "(sec-compiler-conformance; input {namedReferences, namedReferencesTwo, items: [{note, selfClosing, facts} or {module}]}; " ++
    "output [{accepted, code?, codes}])"
  run j := do
    let one : Option (List (String × Nat)) ← fieldD j "namedReferences" none
    let two : Option (List (String × Nat × Nat)) ← fieldD j "namedReferencesTwo" none
    let refs := SvelteSyntax.refsOf one two
    let items : Array Lean.Json ← Lean.fromJson? (← j.getObjVal? "items")
    return Lean.Json.arr (items.map fun i => match runVerdict refs i with
      | .ok o => o
      | .error e => Lean.Json.mkObj [("error", Lean.toJson e)])

/-- The commands of the package. -/
def commands : List Command := [verdictCommand]

end SvelteElements.Pkg00Front12
