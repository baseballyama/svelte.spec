/-
  Annex D.3 (SvelteCore): build-time checks of the JSON form of the abstract syntax, which is the
  input and output format of `svelte-model` (sec-annex-d-core-executable): a component encodes
  to JSON and decodes back to itself.
-/
import SvelteCore.OracleTable

namespace SvelteCore.Examples

open SvelteCore

/-- `<p class="a {b}">{c}</p>` with an instance script `let b = $state(1);`, as abstract syntax
    (spans in code points, sec-external-nonterminals-conventions). -/
def sample : Component :=
  let js (k : JsKind) (a b : Nat) (t : String) : Js := { kind := k, span := ⟨a, b⟩, text := t }
  let decl : Declarator :=
    { pattern := js .pattern 12 13 "b", names := [⟨"b", ⟨12, 13⟩⟩],
      init := some (js .expression 16 25 "$state(1)") }
  let script : Script :=
    { span := ⟨0, 35⟩, attributes := [], content := js .program 8 26 "let b = $state(1);",
      body := [.variableDecl .let_ [decl] false (js .statement 8 26 "let b = $state(1);")] }
  let cls : Attribute :=
    { name := "class", nameSpan := ⟨38, 43⟩, span := ⟨38, 52⟩,
      value := .chunks .double
        [.text "a " "a " ⟨45, 47⟩, .expression (js .expression 48 49 "b") ⟨47, 50⟩] }
  let p : Element :=
    { form := .regular, name := "p", nameSpan := ⟨36, 37⟩, attributes := [.attribute cls],
      children := [.expressionTag { expr := js .expression 54 55 "c", span := ⟨53, 56⟩ }],
      ending := .endTag, span := ⟨35, 60⟩ }
  { source := "<script>let b = $state(1);</script><p class=\"a {b}\">{c}</p>",
    ts := false, scripts := [script], styles := [], options := [], fragment := [.element p] }

/-- Whether a value survives a round trip through its JSON form. -/
def roundTrips {α : Type} [Lean.ToJson α] [Lean.FromJson α] [BEq α] (a : α) : Bool :=
  match (Lean.fromJson? (Lean.toJson a) : Except String α) with
  | .ok b => b == a
  | .error _ => false

#guard roundTrips sample

/-- The table oracle answers what it lists, and fails or answers "nothing known" otherwise. -/
def table : SyntaxTable :=
  { externals := [{ external := .expression, start := 54, stop := some 55 }]
    fragments := [{ kind := .expression, span := ⟨54, 55⟩, shape := .identifier "c"
                    declarations := [], topLevelAwait := false, topLevel := []
                    references := [{ name := "c", span := ⟨54, 55⟩, role := .read, depth := 0
                                     inNonArrowFunction := false }] }] }

#guard table.toJsSyntax.external .expression false sample.source 54 == some 55
#guard table.toJsSyntax.external .expression false sample.source 53 == none
#guard table.toJsSyntax.shape { kind := .expression, span := ⟨54, 55⟩, text := "c" } == .identifier "c"
#guard roundTrips table

end SvelteCore.Examples
