/-
  Annex D.7 (SvelteSSR): build-time checks of the server rendering and hydration model
  (sec-annex-d-ssr-executable). Each `#guard` evaluates the model on a small template with the
  table oracle.
-/
import SvelteSSR.Exe

namespace SvelteSSR.Examples

open SvelteCore SvelteSSR

/-- An expression fragment with the given text (spans do not matter to the model) (sec-annex-d-ssr-executable). -/
def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }

/-- The expression table of the examples (sec-annex-d-ssr-executable). -/
def exprs : List (String × Term) :=
  [("v", .var "v"), ("items", .var "items"), ("it", .var "it"), ("it.n", .member (.var "it") "n"),
   ("h", .lit (.fn 1)), ("ok", .var "ok"), ("t", .var "t"), ("n", .var "n")]

/-- The scope of the examples (sec-annex-d-ssr-executable). -/
def scope : List (String × JVal) :=
  [("v", .str "a<b&c\"d\r"), ("items", .arr [.obj [("n", .num 1)], .obj [("n", .str "")]]),
   ("ok", .bool false), ("t", .str "x"), ("n", .null)]

/-- `<div title={v} data-k="1&2">{v}<span>{t}</span>{#if ok}yes{:else}<b>no</b>{/if}<ul>{#each
    items as it, i}<li>{it.n}</li>{/each}</ul><input disabled={ok} required={t}>
    <button onclick={h}>go</button></div>`, with `ul`/`li` replaced by admitted names (sec-annex-d-ssr-executable). -/
def tmpl : List T :=
  [.element "div" [.attr "title" (.expr (js "v")), .attr "data-k" (.text "1&2")]
    [.run [.expr (js "v")],
     .element "span" [] [.run [.expr (js "t")]],
     .ifB (js "ok") [.run [.text "yes"]] [.element "b" [] [.run [.text "no"]]],
     .element "section" []
       [.each (js "items") (some (js "it")) (some "i")
         [.element "em" [] [.run [.expr (js "it.n")]], .run [.text "!"]] []],
     .element "input" [.attr "disabled" (.expr (js "ok")), .attr "required" (.expr (js "t"))] [],
     .element "span" [.event "onclick" (js "h")] [.run [.text "go"]]]]

/-- The table oracle of the examples (sec-annex-d-ssr-executable). -/
def O : SsrOracle JVal (List (String × JVal)) := tableOracle exprs

/-- The HTML text of a model result (sec-annex-d-ssr-executable). -/
def bodyOf : Except JVal Str → String
  | .ok s => String.ofList s
  | .error v => s!"exception {v.toJson.compress}"

#guard tadmList tmpl

#guard bodyOf (ssrBody O scope tmpl) ==
  "<!--[--><div title=\"a&lt;b&amp;c&quot;d&#13;\" data-k=\"1&amp;2\">a&lt;b&amp;c\"d&#13;" ++
  "<span>x</span><!--[1--><b>no</b><!--|--><!--]--><section><!--[--><em>1</em>!<!--|-->" ++
  "<em></em>!<!--|--><!--]--></section><input required=\"\"><span>go</span></div><!--]-->"

/-- The JSON of the mounted DOM (sec-annex-d-ssr-executable). -/
def mountJson : String :=
  match mount O scope tmpl with
  | .ok d => (Lean.Json.arr (nodesJson d).toArray).compress
  | .error _ => "error"

/-- The JSON of the hydrated DOM without markers (sec-annex-d-ssr-executable). -/
def hydrateJson : String :=
  match ssrBody O scope tmpl with
  | .ok b =>
    match hydrate O scope tmpl (parseHtml b) true with
    | .hydrated d _ => (Lean.Json.arr (nodesJson (stripList d)).toArray).compress
    | _ => "not hydrated"
  | .error _ => "error"

-- Hydrating the server output gives the mounted DOM, listener included (`hydrate_ssr`).
#guard hydrateJson == mountJson
#guard (mountJson.splitOn "\"handler\":{\"$fn\":1}").length == 2

-- Parsing the server output and removing comments and empty texts gives the mounted DOM
-- without listeners (`ssr_parse`).
#guard
  match ssrBody O scope tmpl, mount O scope tmpl with
  | .ok b, .ok d =>
    (Lean.Json.arr (nodesJson (normList (parseHtml (L := Listener JVal) b))).toArray).compress ==
      (Lean.Json.arr (nodesJson (normList d)).toArray).compress
  | _, _ => false

-- A text whose value differs on the server is repaired, without failure (hydrate.text.repair).
#guard
  match hydrate O scope [.run [.expr (js "t")]] (parseHtml "<!--[-->y<!--]-->".toList) true with
  | .hydrated d log =>
    (Lean.Json.arr (nodesJson (stripList d)).toArray).compress == "[[\"#text\",\"x\"]]" &&
      log.contains .setText
  | _ => false

-- An if block whose server branch differs is rendered again (if.hydrate.mismatch).
#guard
  match hydrate O scope [.ifB (js "ok") [.run [.text "yes"]] [.run [.text "no"]]]
      (parseHtml "<!--[--><!--[0-->yes<!--|--><!--]--><!--]-->".toList) true with
  | .hydrated d log =>
    (Lean.Json.arr (nodesJson (stripList d)).toArray).compress == "[[\"#text\",\"no\"]]" &&
      log.contains (.remove 2) && log.contains .createBlock
  | _ => false

-- Trailing nodes inside the root are a hydration mismatch (hydrate.mismatch.trailing).
#guard
  match hydrate O scope [.run [.expr (js "t")]] (parseHtml "<!--[-->x<p></p><!--]-->".toList) true with
  | .recovered _ ws => ws == ["hydration_mismatch"]
  | _ => false

-- Without a start marker, hydrate mounts (api.hydrate.no-output) or fails without recover.
#guard
  match hydrate O scope [.run [.expr (js "t")]] (parseHtml "x".toList) false with
  | .failed .hydrationFailed [] => true
  | _ => false

/-- The JSON of the hydrated DOM without markers, and whether the log contains `a`, when
    hydrating the HTML `html` with the template `ts`; `"recovered"` or `"failed"` otherwise (sec-annex-d-ssr-executable). -/
def hydrateOther (ts : List T) (html : String) (a : HAction) : String × Bool :=
  match hydrate O scope ts (parseHtml html.toList) true with
  | .hydrated d log => ((Lean.Json.arr (nodesJson (stripList d)).toArray).compress, log.contains a)
  | .recovered _ ws => ("recovered " ++ toString ws, false)
  | .failed _ _ => ("failed", false)

-- A dynamic attribute whose client value is null is removed from the claimed element
-- (hydrate.attribute.repair, attr.runtime.nullish-removed).
#guard hydrateOther [.element "div" [.attr "title" (.expr (js "n"))] []]
    "<!--[--><div title=\"x\"></div><!--]-->" .removeAttr ==
  ("[[\"div\",{},[],[]]]", true)

-- A boolean attribute whose client value is falsy is removed (attr.runtime.boolean).
#guard hydrateOther [.element "input" [.attr "disabled" (.expr (js "ok"))] []]
    "<!--[--><input disabled=\"\"><!--]-->" .removeAttr ==
  ("[[\"input\",{},[],[]]]", true)

-- `src` keeps its server state, also when the client value is null
-- (attr.runtime.hydration-src).
#guard hydrateOther [.element "img" [.attr "src" (.expr (js "n"))] []]
    "<!--[--><img src=\"a.png\"><!--]-->" .removeAttr ==
  ("[[\"img\",{\"src\":\"a.png\"},[],[]]]", false)

-- An attribute that the client does not render at all is kept (sec-hydration-repairs, Annex E).
#guard hydrateOther [.element "div" [] []] "<!--[--><div title=\"x\"></div><!--]-->" .claim ==
  ("[[\"div\",{\"title\":\"x\"},[],[]]]", true)

-- A missing text node is created with the client value (hydrate.text.repair).
#guard hydrateOther [.element "div" [] [.run [.expr (js "t")], .element "b" [] []]]
    "<!--[--><div><b></b></div><!--]-->" (.createText "x".toList) ==
  ("[[\"div\",{},[],[[\"#text\",\"x\"],[\"b\",{},[],[]]]]]", true)

-- A comment that is not an opening marker where a block starts is a hydration mismatch.
#guard (hydrateOther [.ifB (js "ok") [.run [.text "yes"]] [.run [.text "no"]]]
    "<!--[--><!--|-->no<!--|--><!--]--><!--]-->" .claim).1 == "recovered [hydration_mismatch]"

-- Admissibility follows the attribute semantics of the subset (attrSem).
#guard !tadmList [.element "div" [.attr "hidden" (.expr (js "v"))] []]
#guard !tadmList [.element "div" [.attr "translate" (.expr (js "v"))] []]
#guard !tadmList [.element "x-y" [.attr "disabled" (.expr (js "v"))] []]
#guard !tadmList [.element "x-y" [.attr "title" (.expr (js "v"))] []]
#guard tadmList [.element "x-y" [.attr "title" (.text "a")] []]
#guard !tadmList [.element "div" [.attr "title" .bool] []]
#guard tadmList [.element "input" [.attr "disabled" .bool] []]
#guard !tadmList [.element "input" [.attr "disabled" (.text "false")] []]
#guard tadmList [.element "input" [.attr "disabled" (.text "")] []]
#guard !tadmList [.element "BR" [] []]

-- The parser does not treat `command` as void ([HTML, in body]).
#guard (Lean.Json.arr (nodesJson (parseHtml (L := Listener JVal) "<command>a</command>".toList)).toArray).compress ==
  "[[\"command\",{},[],[[\"#text\",\"a\"]]]]"

-- The items of an array-like object and of other values (each.collection.array-like,
-- each.collection.other).
#guard match O.iterate (.obj [("length", .num 2), ("0", .str "a")]) with
  | .ok [.str "a", .undef] => true
  | _ => false
#guard match O.iterate (.num 3), O.iterate (.bool true), O.iterate (.obj []) with
  | .ok [], .ok [], .ok [] => true
  | _, _, _ => false

end SvelteSSR.Examples
