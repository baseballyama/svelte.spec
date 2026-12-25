/-
  Annex D.6 (SvelteRender), work package 02-markup-02: the command `svelte-model charref`, which
  writes the texts, attribute values, comments and JavaScript of the elements of a component, as the
  definitions of the theorems of `SvelteSyntax/Pkg02Markup02*.lean` and `Pkg02Markup02.lean` give
  them: the abstract syntax of `Build.construct`, with the text-only values evaluated by `attrValue`.
  The generator tools/lean-packages/02-markup-02.js takes the expected values from it.
-/
import SvelteSyntax.SyntaxFullCommand
import SvelteRender.Pkg02Markup02

namespace SvelteRender.Pkg02Markup02

open SvelteCore SvelteSyntax SvelteSyntax.Full SvelteSyntax.Pkg02Markup02 Lean

/-- Values for the evaluation of text-only attribute values, which reads no JavaScript
    (`text_value`): a value is a String. -/
def stringCtx : RCtx String where
  eval _ _ := .error (.model "an expression")
  text s := pure s
  truthy s := s != ""
  nullish _ := false
  string? s := some s
  list _ := .error (.model "a list")
  bind _ _ _ := pure []
  bindParams _ _ _ := pure []
  sameValueZero a b := a == b
  strictEq a b := a == b
  isUndefined _ := false
  classOf _ s := pure (some s)
  awaitState s := pure (.value s)
  index i := toString i
  ofString s := s
  true_ := "true"
  undefined := "undefined"
  duplicateKey := "each_key_duplicate"
  reset := "reset"

/-- A chunk as JSON (sec-attribute-values): the value of a text, or the source text of an expression. -/
def chunkJson : Chunk → Json
  | .text _ data _ => Json.mkObj [("text", toJson data)]
  | .expression e _ => Json.mkObj [("js", toJson e.text)]

/-- An attribute value as JSON (sec-evaluateattributevalue): the String that `attrValue` gives for a
    text-only value, and otherwise the chunks. -/
def valueJson (v : AttrValue) : Json :=
  if v.chunkList.any (fun | .expression .. => true | _ => false) then
    Json.arr (v.chunkList.map chunkJson).toArray
  else match attrValue stringCtx [] (Lower.avalOf v) with
    | .ok s => Json.arr #[Json.mkObj [("text", toJson s)]]
    | .error _ => Json.null

/-- The elements among the nodes of a fragment and inside them (sec-fragments-syntax), in document
    order, up to the depth `d`: the name of each, the values of its attributes, and its texts,
    comments and expression tags. -/
def elementsJson : Nat → List Node → List Json
  | 0, _ => []
  | d + 1, ns => ns.flatMap fun n =>
    let own := match n with
      | .element e => [Json.mkObj [("name", toJson e.name),
          ("attributes", Json.mkObj (e.attributes.filterMap fun
            | .attribute a => some (a.name, valueJson a.value)
            | _ => none)),
          ("children", Json.arr (e.children.filterMap fun
            | .text t => some (Json.mkObj [("text", toJson t.data)])
            | .expressionTag t => some (Json.mkObj [("js", toJson t.expr.text)])
            | _ => none).toArray),
          ("comments", toJson (e.children.filterMap fun
            | .comment c => some c.data
            | _ => none))]]
      | _ => []
    own ++ (fragmentsOf n).flatMap (elementsJson d)

/-- The output of `charref` for one item: the elements of the component (`elementsJson`), or null when
    the grammar does not match the source text (sec-grammar-notation-goal). -/
def runCharref (refs : NamedRefs) (it : AstFullItem) : Except String Json := do
  let some s := it.source | throw "an item needs `source`"
  let S : Array Nat := (preprocess (stringToCps s)).source.toArray
  let es := it.externals.getD []
  if let some msg := es.findSome? (entryError S) then throw msg
  let C : Build.Ctx := { S, ts := it.ts.getD false, refs, topLevel := fun _ => [] }
  match Build.construct C (tableExt S es) with
  | some c => return Json.arr (elementsJson (S.size + 1) c.fragment).toArray
  | none => return Json.null

/-- `svelte-model charref` (sec-annex-d-core-executable): input as `ast-full`; output whether the
    table satisfies `tableOk`, the code points of 128 to 159 (`validateCharRef`), and the elements of
    each component. -/
def charrefCommand : SvelteCore.Command where
  name := "charref"
  summary := "the decoded texts and attribute values of the elements of each component (sec-character-references, Annex D.4); input as ast-full; output {tableOk, windows1252, items}"
  run j := do
    let inp : AstFullInput ← fromJson? j
    let refs := refsOf inp.namedReferences inp.namedReferencesTwo
    let items ← inp.items.toArray.mapM (runCharref refs)
    return Json.mkObj [("tableOk", toJson (tableOk refs)),
      ("windows1252", toJson ((List.range 32).map fun k => validateCharRef (128 + k) true)),
      ("items", Json.arr items)]

end SvelteRender.Pkg02Markup02
