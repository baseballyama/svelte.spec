/-
  Annex D.7 (SvelteSSR), work package 02-markup-11: the command `class-style-attributes` of `svelte-model`, from
  which `tools/lean-packages/02-markup-11.js` makes tests.

  It creates the regular elements of a fragment with `create`, runs `update` for each further step, hydrates the
  attributes of the server output with `hydrate`, and prints the `class` and `style` attributes of every element, in
  tree order. Input:

    { "fragment": <Fragment>, "steps": [[["v", "'a'"]], [["v", "null"]]] }

  The value of a name is an expression of the tiny language. With an optional `"from"`, a step like the others, the
  server renders that step, and the elements are hydrated from its output with the first step of `steps`. Output:

    { "server": [S], "hydrated": [E], "steps": [[E]] }

  where E is `{"class": text or null, "style": [[name, value, priority]] or null}` (null: no attribute; the
  declarations are sorted by name), and S, for the scope of `from` or the first step, is `{"class": text or null, "style":
  text or null, "free": bool}`: `free` when it is implementation-defined that an empty style is omitted, and the
  style is then given as `style=""`. The input is rejected if a start tag has an item other than the attributes
  `class` and `style` and spread attributes.
-/
import SvelteSSR.Pkg02Markup11
import SvelteRender.Pkg02Markup11Tiny
import SvelteRender.Command

namespace SvelteSSR.Pkg02Markup11.Cmd

open Lean SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Pkg02Markup11
open SvelteRender.Pkg14ElementDirectives04 (tinyCss StyleEl)

/-- The compiler of the command knows the literals, and writes `style=""` where it may. -/
def compiler : Compiler TV where
  known e := match parseExpr e.text with
    | some (.lit v) => some v
    | _ => none
  keep := true

/-- What the compiler of the command knows is right. -/
theorem compiler_sound : compiler.Sound tiny := by
  intro e v h sc
  unfold compiler at h
  dsimp only at h
  split at h
  · rename_i w hp
    cases h
    show runO env (evaluate (host sc) e) = _
    unfold evaluate
    rw [hp]
    dsimp only
    rw [show fuelOf e.text = (8 * e.text.length + 63) + 1 from rfl, evalT]
    rfl
  · cases h

/-- An element of the fragment. -/
structure Elem where
  ns : Ns
  name : String
  items : List AttrItem

/-- Whether a start tag is of the model. -/
def itemOK : AttrItem → Bool
  | .attribute a => a.name == "class" || a.name == "style"
  | .spread _ _ => true
  | _ => false

mutual
/-- The regular elements of a node, in tree order. -/
partial def elsOf (ns : Ns) : Node → Except String (List Elem)
  | .text _ | .expressionTag _ | .comment _ => pure []
  | .element e => do
    if e.form != .regular then throw "a regular element is expected"
    if !e.attributes.all itemOK then throw "an item other than class, style and spread attributes"
    let ns := Lower.elementNs ns e.name
    pure (⟨ns, e.name, e.attributes⟩ :: (← elsOfL (Lower.childNs ns e.name) e.children))
  | _ => throw "a block, a component or a tag is outside the model"
/-- The regular elements of a fragment. -/
partial def elsOfL (ns : Ns) (l : List Node) : Except String (List Elem) := do
  pure (← l.mapM (elsOf ns)).flatten
end

/-- A result. -/
def lift {α : Type} : R TV α → Except String α
  | .ok a => pure a
  | .error (.js v) => throw s!"throws {Tiny.toStr v}"
  | .error (.model m) => throw m

/-- A String or null. -/
def strJson : Option String → Json
  | some s => .str s
  | none => .null

/-- The inline style: the declaration of each property (`StyleEl.get`). -/
def styleJson (st : StyleEl) : Json := match st.attr with
  | none => .null
  | some b => toJson ((SvelteRender.Cmd.sortBy (fun a b => decide (a < b)) (b.map (·.1))).filterMap fun n =>
      (st.get n).map fun (v, i) => [n, v, if i then "important" else ""])

/-- The attributes of an element. -/
def elJson (el : El) : Json := Json.mkObj [("class", strJson el.cls.attr), ("style", styleJson el.sty)]

/-- The attributes of the output: those that the tokenizer reads from the text of the start tag. -/
def readTag (out : Str) : Except String (Option String × Option String) := match steps .data out with
  | (_, [.startTag _ attrs _]) => pure ((attrs.lookup "class".toList).map String.ofList, (attrs.lookup "style".toList).map String.ofList)
  | _ => throw "the server output is no start tag"

/-- The input of `class-style-attributes`. -/
structure In where
  fragment : Fragment
  steps : List (List (String × String))
  /-- The values of the server, if they are not those of the first step. -/
  «from» : Option (List (String × String)) := none
deriving FromJson

/-- `class-style-attributes` on one input. -/
def run1 (j : Json) : Except String Json := do
  let inp ← (fromJson? j : Except String In)
  let els ← elsOfL .html inp.fragment
  let scopes ← inp.steps.mapM SvelteRender.Cmd.stepScope
  let sc0 ← match scopes with
    | sc :: _ => pure sc
    | [] => throw "a step is expected"
  let scS ← match inp.from with
    | some s => SvelteRender.Cmd.stepScope s
    | none => pure sc0
  let tags ← els.mapM fun e => do readTag (← lift (serverTag tiny compiler scS e.name e.items))
  let server := (els.zip tags).map fun (e, (c, s)) =>
    Json.mkObj [("class", strJson c), ("style", strJson s), ("free", toJson (emptyStyleFree tiny compiler e.items))]
  let hydrated ← (els.zip tags).mapM fun (e, (c, s)) => lift (hydrate tiny tinyCss e.ns sc0 e.items c s)
  let mut sts ← els.mapM fun e => lift (create tiny tinyCss e.ns sc0 e.items)
  let mut out : Array Json := #[Json.arr (sts.map elJson).toArray]
  for sc in scopes.drop 1 do
    sts ← (els.zip sts).mapM fun (e, st) => lift (update tiny tinyCss sc e.items st)
    out := out.push (Json.arr (sts.map elJson).toArray)
  pure (Json.mkObj [("server", Json.arr server.toArray), ("hydrated", Json.arr (hydrated.map elJson).toArray),
    ("steps", Json.arr out)])

/-- The command (sec-annex-d-core-executable). An array of inputs is answered by an array. -/
def attributes : SvelteCore.Command where
  name := "class-style-attributes"
  summary := "the class and style attributes of regular elements without directives, per step, hydrated, and in the server output (Annex D.7)"
  run
    | .arr items => pure (Json.arr (items.map fun i => match run1 i with
        | .ok o => o
        | .error e => Json.mkObj [("error", .str e)]))
    | j => run1 j

end SvelteSSR.Pkg02Markup11.Cmd
