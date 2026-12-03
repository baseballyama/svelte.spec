/-
  Annex D.12 (SvelteElements): build-time checks of the model on small examples
  (sec-annex-d-elements-executable).
-/
import SvelteElements.Independence
import SvelteElements.Crossing
import SvelteElements.Command

namespace SvelteElements.Examples

open SvelteElements SvelteElements.CE SvelteElements.Concrete

/-- A program that builds `<a k={5}>x</a>` in a fragment, then moves the text before nothing and
    changes it (renderer.tree.elements, renderer.tree.text-update, renderer.attr.value-as-is). -/
def prog1 : Prog Val :=
  .create .fragment <| .create (.element "a") <| .create (.text "x") <|
    .insert 0 1 none <| .insert 1 2 none <| .setAttribute 1 "k" (.int 5) <|
    .getParent 2 fun p => match p with
      | some 1 => .setText 2 "y" .done
      | _ => .done

/-- The serialization of variable 0 after running `prog1` on the reference store. -/
def view1 : String :=
  match execRef prog1 Store.empty 0 with
  | some (B, _) => serL false (B.view 10 0).toList
  | none => "invalid"

#guard view1 == "<a k=\"[number 5]\">y</a>"

/-- The same program run with the model's DOM renderer gives the same tree
    (`same_tree_as_domRenderer`); the serialization writes attribute values as Strings, as the
    tests read the DOM, but `domRenderer` holds the value as passed. -/
def view1dom : String :=
  match exec domRenderer prog1 (Store.empty, 0) [] with
  | some (s, env) => match env[0]? with
    | some n => serL true (s.1.view 10 n).toList
    | none => "unbound"
  | none => "invalid"

#guard view1dom == "<a k=\"5\">y</a>"

-- An invalid call (inserting a node into a text node) makes `execRef` fail.
#guard (execRef (V := Val) (.create (.text "t") <| .create (.element "e") <| .insert 0 1 none .done)
  Store.empty 0).isNone

-- `setText` is valid on a text node only, not on a comment (sec-renderer-objects).
#guard (execRef (V := Val) (.create (.comment "c") <| .setText 0 "d" .done) Store.empty 0).isNone
#guard (execRef (V := Val) (.create (.text "t") <| .setText 0 "d" .done) Store.empty 0).isSome

-- `remove` is valid on any node, a fragment included (sec-renderer-objects).
#guard (execRef (V := Val) (.create .fragment <| .remove 0 .done) Store.empty 0).isSome

-- An anchor equal to the node is not a valid `insert` of the model
-- (sec-annex-d-elements-simplifications).
#guard (execRef (V := Val) (.create (.element "p") <| .create (.text "t") <| .insert 0 1 none <|
  .insert 0 1 (some 1) .done) Store.empty 0).isNone

-- Placement (renderer.cross.when, renderer.cross.embed, renderer.cross.error).
#guard place .dom .dom == .inPlace
#guard place .dom (.custom 1 true false) == .embed
#guard place (.custom 1 false true) .dom == .host
#guard place (.custom 1 false false) (.custom 2 false false) == .cannotCross

/-- A component with a reflected Number prop `n` (fallback 0) and a Boolean prop `b` inferred
    from its fallback `false` (ce.compile.boolean-inference). -/
def comp1 : Comp Val :=
  let defs := propsDefinition
    [{ name := "n", attr := none, reflect := true, type := some .number },
     { name := "b", attr := some "flag", reflect := true, type := none }]
    ["n", "b", "s"] (fun x => x == "b")
  { defs, declared := ["n", "b", "s"],
    fallback := fun x => if x == "n" then some (.int 0) else if x == "b" then some (.bool false) else none }

#guard observed comp1.defs == ["n", "flag", "s"]
#guard (comp1.defs.map (·.type)) == [some .number, some .boolean, none]

/-- Run steps on a new host and read an attribute. -/
def attrAfter (steps : List (Host Val → Except Val (Host Val))) (a : String) :
    Option String :=
  match steps.foldlM (fun h f => f h) Host.new with
  | .ok h => getAttr a h.attrs
  | .error _ => some "error"

-- ce.reflect.initial: the fallback 0 is reflected when the instance is created.
#guard attrAfter [fun h => pure (connect h), settle comp1 oracle] "n" == some "0"
-- ce.reflect.update: "007" is written back as "7" at the flush, not before.
#guard attrAfter [fun h => pure (connect h), settle comp1 oracle,
  fun h => setAttribute comp1 oracle h "n" "007"] "n" == some "007"
#guard attrAfter [fun h => pure (connect h), settle comp1 oracle,
  fun h => setAttribute comp1 oracle h "n" "007", flush comp1 oracle] "n" == some "7"
-- ce.reflect.boolean, ce.attr.type-boolean: "false" sets true, written back as "".
#guard attrAfter [fun h => pure (connect h), settle comp1 oracle,
  fun h => setAttribute comp1 oracle h "flag" "false", flush comp1 oracle] "flag" == some ""
-- ce.reflect.remove: false removes the attribute.
#guard attrAfter [fun h => pure (connect h), settle comp1 oracle,
  fun h => setProp comp1 oracle h "b" (.bool false)] "flag" == none

/-- Run steps on a new host and read a property. -/
def propAfter (steps : List (Host Val → Except Val (Host Val))) (n : String) : String :=
  match steps.foldlM (fun h f => f h) Host.new with
  | .ok h => (getProp comp1 oracle h n).show
  | .error _ => "error"

-- props.reassign.parent-wins: `n` is set to 5 through the accessor; an attribute that does not
-- change the props record (still 1) leaves it 5, one that changes it wins.
#guard propAfter [fun h => setAttribute comp1 oracle h "n" "1", fun h => pure (connect h),
  settle comp1 oracle, fun h => setProp comp1 oracle h "n" (.int 5),
  fun h => setAttribute comp1 oracle h "n" "1"] "n" == "number:5"
#guard propAfter [fun h => setAttribute comp1 oracle h "n" "1", fun h => pure (connect h),
  settle comp1 oracle, fun h => setProp comp1 oracle h "n" (.int 5),
  fun h => setAttribute comp1 oracle h "n" "2"] "n" == "number:2"
-- sec-createreflecteffect step 1: a change of `b` that a read observed (false, then true again
-- through the accessor) runs the reflect effect, which writes the attribute back.
#guard attrAfter [fun h => setAttribute comp1 oracle h "flag" "", fun h => pure (connect h),
  settle comp1 oracle, fun h => removeAttribute comp1 oracle h "flag",
  fun h => pure (readProp comp1 oracle h "b"), fun h => setProp comp1 oracle h "b" (.bool true)]
  "flag" == some ""
-- sec-reactivity-equality: an assignment equal to the value the prop reads changes nothing, and the
-- reflect effect does not run.
#guard attrAfter [fun h => setAttribute comp1 oracle h "flag" "", fun h => pure (connect h),
  settle comp1 oracle, fun h => setAttribute comp1 oracle h "flag" "x",
  fun h => setProp comp1 oracle h "b" (.bool true)] "flag" == some "x"
-- batch.microtask: `flushSync` takes the pending flush, so a later write queues a new one after
-- the destruction: the reflect effect does not write `NaN` after the element is disconnected.
#guard attrAfter [fun h => pure (connect h), settle comp1 oracle,
  fun h => setAttribute comp1 oracle h "n" "1", flushSync comp1 oracle,
  fun h => pure (disconnect h), fun h => setAttribute comp1 oracle h "n" "x", settle comp1 oracle]
  "n" == some "x"

/-- The `tree` denotation of a template with an `#if` and a keyed `#each` block. -/
def tpl1 : List Tpl :=
  [.el "list" [("n", .var "n")]
    [.ifb "show" [.text [.lit (.str "on")]] [],
     .each "xs" [.el "i" [("k", .var "item")] [.text [.var "item"]]]]]

#guard serL false (denoteL [("n", .int 1), ("show", .bool true), ("xs", .arr [.int 2, .int 3])] tpl1) ==
  "<list n=\"[number 1]\">on<i k=\"[number 2]\">2</i><i k=\"[number 3]\">3</i></list>"
#guard serL true (denoteL [("n", .null), ("show", .bool false), ("xs", .arr [])] tpl1) == "<list></list>"

end SvelteElements.Examples
