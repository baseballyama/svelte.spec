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
def keyedOutput : String := r#"{"steps":[{"clicks":[[],[],[]],"elements":["0:0","0:0.0.1.0.0","0:0.0.1.1.0"],"head":"","html":"<ul><li class=\"odd\">1</li><li>2</li></ul>","rendered":"<ul><li class=\"odd\">1</li><li>2</li></ul>","texts":[null,"0:0.0.1.0.0.0","0:0.0.1.1.0.0"],"title":null},{"clicks":[[],[],[],[]],"elements":["0:0","0:0.0.1.1.0","1:0.0.1.1.0","0:0.0.1.0.0"],"head":"","html":"<ul><li>2</li><li class=\"odd\">3</li><li class=\"odd\">1</li></ul>","rendered":"<ul><li>2</li><li class=\"odd\">3</li><li class=\"odd\">1</li></ul>","texts":[null,"0:0.0.1.1.0.0","1:0.0.1.1.0.0","0:0.0.1.0.0.0"],"title":null},{"clicks":[[]],"elements":["0:0"],"head":"","html":"<ul>none</ul>","rendered":"<ul>none</ul>","texts":[null],"title":null}]}"#

#guard (do
  let j ← Lean.Json.parse keyedInput
  let o ← Cmd.runRender j
  pure o.compress).toOption == some keyedOutput

/-- `<svelte:window onclick={H('w', false)} /><svelte:head><title>T {a}</title></svelte:head>
    <div onclick={H('d', a > 1)}><span onclick={H('s', false)}>{a}</span></div>` with `a` = 1, then
    2 (sec-annex-d-render-events): a click on the span runs its handler, then the div's, then the
    window's (event.delegate.path-order, event.special.after-delegated); once `a > 1`, the handler
    of the div stops propagation and the window's handler does not run (event.delegate.stop); the
    title follows `a` (svelte-head.title.client), and the special elements are not in the DOM of the
    fragment. -/
def eventsInput : String := r#"{"main":"Main","components":[{"name":"Main","props":[],"fragment":[{"element":{"e":{"form":{"special":{"kind":"window"}},"name":"svelte:window","nameSpan":{"start":0,"stop":0},"attributes":[{"attribute":{"a":{"name":"onclick","nameSpan":{"start":0,"stop":0},"value":{"expression":{"expr":{"kind":"expression","span":{"start":0,"stop":0},"text":"H('w', false)"},"shorthand":false,"span":{"start":0,"stop":0}}},"span":{"start":0,"stop":0}}}}],"children":[],"ending":"endTag","span":{"start":0,"stop":0}}}},{"element":{"e":{"form":{"special":{"kind":"head"}},"name":"svelte:head","nameSpan":{"start":0,"stop":0},"attributes":[],"children":[{"element":{"e":{"form":"regular","name":"title","nameSpan":{"start":0,"stop":0},"attributes":[],"children":[{"text":{"t":{"raw":"T ","data":"T ","span":{"start":0,"stop":0}}}},{"expressionTag":{"t":{"expr":{"kind":"expression","span":{"start":0,"stop":0},"text":"a"},"span":{"start":0,"stop":0}}}}],"ending":"endTag","span":{"start":0,"stop":0}}}}],"ending":"endTag","span":{"start":0,"stop":0}}}},{"element":{"e":{"form":"regular","name":"div","nameSpan":{"start":0,"stop":0},"attributes":[{"attribute":{"a":{"name":"onclick","nameSpan":{"start":0,"stop":0},"value":{"expression":{"expr":{"kind":"expression","span":{"start":0,"stop":0},"text":"H('d', a > 1)"},"shorthand":false,"span":{"start":0,"stop":0}}},"span":{"start":0,"stop":0}}}}],"children":[{"element":{"e":{"form":"regular","name":"span","nameSpan":{"start":0,"stop":0},"attributes":[{"attribute":{"a":{"name":"onclick","nameSpan":{"start":0,"stop":0},"value":{"expression":{"expr":{"kind":"expression","span":{"start":0,"stop":0},"text":"H('s', false)"},"shorthand":false,"span":{"start":0,"stop":0}}},"span":{"start":0,"stop":0}}}}],"children":[{"expressionTag":{"t":{"expr":{"kind":"expression","span":{"start":0,"stop":0},"text":"a"},"span":{"start":0,"stop":0}}}}],"ending":"endTag","span":{"start":0,"stop":0}}}}],"ending":"endTag","span":{"start":0,"stop":0}}}}]}],"steps":[[["a","1"]],[["a","2"]]]}"#

/-- The expected output of `render` on `eventsInput` (sec-annex-d-render-executable). -/
def eventsOutput : String := r#"{"steps":[{"clicks":[["d","w"],["s","d","w"]],"elements":["0:2","0:2.0"],"head":"","html":"<div><span>1</span></div>","rendered":"<div><span>1</span></div>","texts":[null,"0:2.0.0"],"title":"T 1"},{"clicks":[["d"],["s","d"]],"elements":["0:2","0:2.0"],"head":"","html":"<div><span>2</span></div>","rendered":"<div><span>2</span></div>","texts":[null,"0:2.0.0"],"title":"T 2"}]}"#

#guard (do
  let j ← Lean.Json.parse eventsInput
  let o ← Cmd.runRender j
  pure o.compress).toOption == some eventsOutput

/- Dispatch (sec-dispatchdelegated): the handlers of the target, then those of its ancestors;
   the handlers of the node whose handler stops propagation all run, and nothing further out
   (event.delegate.path-order, event.delegate.stop). Handlers are Booleans: whether they stop. -/
#guard dispatch (fun (b : Bool) => b) "click"
  [{ attrs := [], classes := none, style := none, listeners := [("click", false), ("input", true)] },
   { attrs := [], classes := none, style := none, listeners := [("click", true), ("click", false)] },
   { attrs := [], classes := none, style := none, listeners := [("click", false)] }] ==
  [false, true, false]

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

/-- Two components whose `svelte:window` handler logs `a` and `b`, and a main component that
    renders `{#if f}<A />{/if}<B />` after a `p` element (event.special.parent-first): the program
    of the checks below. -/
def specialsProg : Prog := { snippets := [], comps := [
  ("A", { props := [], body := [.element .html "svelte:window" [.event "click" (js "H('a', false)")] []] }),
  ("B", { props := [], body := [.element .html "svelte:window" [.event "click" (js "H('b', false)")] []] })] }

/-- The template of the main component of `specialsProg` (event.special.parent-first). -/
def specialsBody : List RNode :=
  [.element .html "p" [] [], .ifb (js "f") [.comp "A" [] []] [], .comp "B" [] []]

/-- The labels of the handlers that a click on the `p` element runs after a mount with `f0` and an
    update with `f1` (event.special.parent-first, sec-annex-d-render-events). -/
def specialsClicks (f0 f1 : Bool) : Option (List (List String)) :=
  match mount specialsProg ctx 0 8 [] [("f", .val (.bool f0))] specialsBody with
  | .ok is => match update specialsProg ctx 1 8 [] [("f", .val (.bool f1))] specialsBody is with
    | .ok is' => some (Cmd.clicks is')
    | .error _ => none
  | .error _ => none

/- The listeners of `svelte:window` run in the order in which they were added
   (event.special.parent-first): when `A` is created by the update after `B` exists, its listener
   runs after `B`'s, although `A` comes first in document order; when both are created by the
   mount, they are in document order. -/
#guard specialsClicks false true == some [["b", "a"]]
#guard specialsClicks true true == some [["a", "b"]]

/- A nullish handler adds no listener (event.handler.nullish). -/
#guard (match render ({ snippets := [], comps := [] } : Prog) ctx 4 []
    [.element .html "p" [.event "click" (js "null"), .event "click" (js "H('p', false)")] []] with
  | .ok [.elem _ _ d []] => d.listeners.length == 1
  | _ => false)

/- The bound properties (bind.value.initial, bind.checked.initial): the empty String for a nullish
   value, and ToBoolean of the value. -/
#guard (match render ({ snippets := [], comps := [] } : Prog) ctx 4 []
    [.element .html "input" [.attr "bind:value" (.expr (js "null"))] [],
     .element .html "input" [.attr "bind:checked" (.expr (js "1"))] []] with
  | .ok [.elem _ _ d1 [], .elem _ _ d2 []] =>
    d1.attrs == [("bind:value", "")] && d2.attrs == [("bind:checked", "true")]
  | _ => false)

/-- A binding directive without a value (sec-bind-directive-syntax). -/
def bindDir (name : String) : AttrItem :=
  .directive (Directive.mk .bind name [] none ⟨0, 0⟩ ⟨0, 0⟩)

/-- The attribute `type="checkbox"` (sec-attributes-syntax). -/
def checkboxType : AttrItem :=
  .attribute (Attribute.mk "type" ⟨0, 0⟩ (.chunks .double [.text "checkbox" "checkbox" ⟨0, 0⟩]) ⟨0, 0⟩)

/- Lowering rejects bindings on invalid targets (bind.target.valid-elements,
   bind.target.checked-type). -/
#guard (Lower.checkBindings "div" [bindDir "value"]).toOption.isNone
#guard (Lower.checkBindings "input" [bindDir "checked"]).toOption.isNone
#guard (Lower.checkBindings "input" [checkboxType, bindDir "checked"]).toOption.isSome
#guard (Lower.checkBindings "textarea" [bindDir "value"]).toOption.isSome

/- `document.title` with several title elements (svelte-head.title.client-several): after the
   mount, the title instantiated last; after an update, the last title whose text changed; the
   title stays when no title text changes. -/
#guard Cmd.nextTitle [] [((0, [1]), "A"), ((0, [2]), "B")] none == some "B"
#guard Cmd.nextTitle [((0, [1]), "A"), ((0, [2]), "B")] [((0, [1]), "A2"), ((0, [2]), "B")]
  (some "B") == some "A2"
#guard Cmd.nextTitle [((0, [1]), "A2"), ((0, [2]), "B")] [((0, [1]), "A2"), ((0, [2]), "B")]
  (some "A2") == some "A2"

end SvelteRender.Examples
