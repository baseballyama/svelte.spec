/-
  Annex D.6 (SvelteRender): build-time checks of the tiny oracle and of the command `render`
  (sec-annex-d-core-executable). See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Command

namespace SvelteRender.Examples

open SvelteCore SvelteRender.Tiny

/-- An expression fragment (sec-annex-d-render-tiny). -/
def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }

/-- The tiny oracle evaluates its expressions as ECMA-262 does (ToString, `+`, `?:`, `.length`) (sec-annex-d-render-tiny). -/
def evalStr (t : String) : Option String :=
  match ctx.eval [("a", .val (.num 2)), ("s", .val (.str "x"))] (js t) with
  | .ok v => some (Tiny.toStr v)
  | .error _ => none

#guard evalStr "a + 1" == some "3"
#guard evalStr "s + a" == some "x2"
#guard evalStr "a > 1 ? [1, null, 'b'] : 0" == some "1,,b"
#guard evalStr "[s, a].length * 10 % 7" == some "6"
#guard evalStr "null.x" == none

/- ToClassAttribute(ToClassValue(v)) with Clsx (sec-toclassvalue, attr.class.object,
   attr.class.array). -/
#guard (match ctx.eval [] (js "['a', false && 'b', { c: true, d: 0 }, [['e']]]") with
  | .ok v => ctx.classOf true v
  | .error e => .error e).toOption == some (some "a c e")

/- A render tag's callee and arguments (sec-render-tag-syntax). -/
#guard (renderCall (js "row(x, [1, 2], { a: 1, b: 2 })")).map
    (fun (f, args, o) => (f, args.map (·.text), o)) ==
  some ("row", ["x", "[1, 2]", "{ a: 1, b: 2 }"], false)
#guard (renderCall (js "children?.()")).map (fun (f, args, o) => (f, args.length, o)) ==
  some ("children", 0, true)

/-- `<ul>{#each xs as x (x)}<li class:odd={x % 2 === 1}>{x}</li>{:else}none{/each}</ul>` with
    `xs` = `[1, 2]`, then `[2, 3, 1]`, then `[]`: the items with keys 2 and 1 keep their element
    (each.keyed.reuse), the item with key 3 is created by the update of generation 1
    (each.keyed.insert), the order follows the list (each.keyed.order), the else fragment shows for
    the empty list (each.fallback), and the operational and denotational DOMs agree. -/
def keyedInput : String := r#"{"main":"Main","components":[{"name":"Main","props":[],"fragment":[{"element":{"e":{"form":"regular","name":"ul","nameSpan":{"start":0,"stop":0},"attributes":[],"children":[{"eachBlock":{"b":{"expression":{"kind":"expression","span":{"start":0,"stop":0},"text":"xs"},"context":{"kind":"pattern","span":{"start":0,"stop":0},"text":"x"},"index":null,"key":{"kind":"expression","span":{"start":0,"stop":0},"text":"x"},"body":[{"element":{"e":{"form":"regular","name":"li","nameSpan":{"start":0,"stop":0},"attributes":[{"directive":{"d":{"kind":"class_","name":"odd","modifiers":[],"value":{"expression":{"expr":{"kind":"expression","span":{"start":0,"stop":0},"text":"x % 2 === 1"},"shorthand":false,"span":{"start":0,"stop":0}}},"nameSpan":{"start":0,"stop":0},"span":{"start":0,"stop":0}}}}],"children":[{"expressionTag":{"t":{"expr":{"kind":"expression","span":{"start":0,"stop":0},"text":"x"},"span":{"start":0,"stop":0}}}}],"ending":"endTag","span":{"start":0,"stop":0}}}}],"fallback":[{"text":{"t":{"raw":"none","data":"none","span":{"start":0,"stop":0}}}}],"span":{"start":0,"stop":0}}}}],"ending":"endTag","span":{"start":0,"stop":0}}}}]}],"steps":[[["xs","[1, 2]"]],[["xs","[2, 3, 1]"]],[["xs","[]"]]]}"#

/-- The expected output of `render` on `keyedInput` (sec-annex-d-render-executable): the text
    node of each kept `li` keeps its identity too (markup.expression-tag.update). -/
def keyedOutput : String := r#"{"steps":[{"elements":["0:0","0:0.0.1.0.0","0:0.0.1.1.0"],"html":"<ul><li class=\"odd\">1</li><li>2</li></ul>","rendered":"<ul><li class=\"odd\">1</li><li>2</li></ul>","texts":[null,"0:0.0.1.0.0.0","0:0.0.1.1.0.0"]},{"elements":["0:0","0:0.0.1.1.0","1:0.0.1.1.0","0:0.0.1.0.0"],"html":"<ul><li>2</li><li class=\"odd\">3</li><li class=\"odd\">1</li></ul>","rendered":"<ul><li>2</li><li class=\"odd\">3</li><li class=\"odd\">1</li></ul>","texts":[null,"0:0.0.1.1.0.0","1:0.0.1.1.0.0","0:0.0.1.0.0.0"]},{"elements":["0:0"],"html":"<ul>none</ul>","rendered":"<ul>none</ul>","texts":[null]}]}"#

#guard (do
  let j ← Lean.Json.parse keyedInput
  let o ← Cmd.runRender j
  pure o.compress).toOption == some keyedOutput

/- A prop passed with the value undefined takes its fallback value (props.fallback.undefined);
   null is used as it is. -/
#guard (match propScope ctx [] { props := [("y", some (js "'dflt'")), ("z", some (js "1"))], body := [] }
    [("y", .undef), ("z", .null)] [] with
  | .ok [(_, .val a), (_, .val b)] => some (Tiny.toStr a, Tiny.toStr b)
  | _ => none) == some ("dflt", "null")

/- ElementCreationNamespace (sec-elementcreationnamespace, svelte-element.ns.svg-tag). -/
#guard creationNs .html "svg" == .svg && creationNs .svg "g" == .svg &&
  creationNs .mathml "mi" == .mathml && creationNs .html "div" == .html

/- `svelte:element` with the tag `svg` creates an SVG element, and applies its attributes as with a
   spread attribute: a quoted `class` value with a single expression (`class="{x}"`, which is
   `clsx = false`) is converted with ToClassValue, which a regular element does not do
   (attr.class.quoted-expression); in the HTML namespace the tag is lowercased
   (sec-createdynamicelement steps 1-3). -/
#guard (match render ({ snippets := [], comps := [] } : Prog) ctx 4 [("t", .val (.str "svg"))]
    [.dynamic .html (js "t") [.classAttr (.expr (js "['a', 'b']")) false] []] with
  | .ok [.elem ns tag d []] => ns == .svg && tag == "svg" && d.classes == some ["a", "b"]
  | _ => false)
#guard (match render ({ snippets := [], comps := [] } : Prog) ctx 4 [("t", .val (.str "DIV"))]
    [.dynamic .html (js "t") [.classAttr (.expr (js "['a', 'b']")) false] []] with
  | .ok [.elem ns tag d []] => ns == .html && tag == "div" && d.classes == some ["a", "b"]
  | _ => false)
#guard (match render ({ snippets := [], comps := [] } : Prog) ctx 4 []
    [.element .html "div" [.classAttr (.expr (js "['a', 'b']")) false] []] with
  | .ok [.elem _ _ d []] => d.classes == some ["a,b"]
  | _ => false)

/- An HTML tag keeps its nodes while the value is strictly equal, and replaces them otherwise
   (html-tag.update). -/
#guard (match update ({ snippets := [], comps := [] } : Prog) ctx 1 4 [] [("s", .val (.str "x"))]
    [.html (js "s")] [.raw (0, [0]) (.str "x") "x"] with
  | .ok [.raw id _ _] => id == (0, [0])
  | _ => false)
#guard (match update ({ snippets := [], comps := [] } : Prog) ctx 1 4 [] [("s", .val (.str "y"))]
    [.html (js "s")] [.raw (0, [0]) (.str "x") "x"] with
  | .ok [.raw id _ _] => id == (1, [0])
  | _ => false)

/- The text of an HTML tag in the canonical DOM (sec-annex-d-render-executable). -/
#guard Cmd.rawText? "a &amp; b & c" == some "a & b & c" && Cmd.rawText? "<b>x</b>" == none &&
  Cmd.rawText? "a &b" == none

end SvelteRender.Examples
