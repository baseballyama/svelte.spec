/-
  Annex D.7 (SvelteSSR), work package 02-markup-15: the hypotheses of the theorems are satisfiable, and the case
  distinctions have both sides.

  `laws` and `client_laws`: the context of the subcommand has the facts that the theorems assume. The `#guard`s are
  evaluated at build time with this context; `Tried` computes both the output that a theorem speaks about and its
  hypotheses.
-/
import SvelteSSR.Pkg02Markup15Command
import SvelteRender.Pkg02Markup09Examples

namespace SvelteSSR.Pkg02Markup15.Ex

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR
open SvelteSSR.Pkg11Bindings04.Cmd (js)
open SvelteStatic.Pkg02Markup05 (Ignoring)
open SvelteRender.Pkg02Markup09 (isEvent)

set_option autoImplicit false

/-! ## The contexts -/

theorem string_cases (v : TV) (s : String) (urls : List (String × Option String)) (h : (Cmd.ctx urls).string? v = some s) :
    v = .str s := by
  have h : SvelteSSR.Cmd.tinyS.string? v = some s := h
  simp only [SvelteSSR.Cmd.tinyS, Tiny.ctx, ctxOf, oracle] at h
  cases v with
  | str t =>
    have ss : (JsType.string == JsType.string) = true := by decide
    simp only [Tiny.typeOf, ss, ite_true, runO, Tiny.toStr] at h
    cases h; rfl
  | _ => simp only [Tiny.typeOf] at h; exact absurd h (by simp +decide)

/-- `Laws` holds for the context of the subcommand. -/
theorem laws (urls : List (String × Option String)) : Laws (Cmd.ctx urls) where
  text_string v s h := by
    have := SvelteSSR.Cmd.tinyS_lawful.text_string v s h
    rw [string_cases v s urls h] at this ⊢; exact this
  string_ofString s := SvelteSSR.Cmd.tinyS_lawful.string_ofString s
  nullish_ofString s := SvelteSSR.Cmd.tinyS_lawful.nullish_ofString s
  nullish_undefined := rfl
  nullish_true := rfl
  nullish_falsy v h := by
    cases v <;> first | rfl | exact nomatch (show false = true from h)
  string_truthy v s h := by
    rw [string_cases v s urls h]
    show Tiny.toBoolean (.str s) = _
    simp only [Tiny.toBoolean]
    by_cases e : s = "" <;> simp [e]
  string_nullish v s h := by rw [string_cases v s urls h]; rfl
  san_idem t s := by
    show (if _ then _ else _) = _
    split
    · rename_i h
      simp only [Cmd.ctx, h, ↓reduceIte, String.toList_ofList, List.filter_filter, Bool.and_self]
    · rename_i h; simp only [Cmd.ctx, h, Bool.false_eq_true, ↓reduceIte]

/-- A client whose JavaScript is that of the server, for `boolean_client`. -/
def client (S : MCtx TV) : Pkg02Markup09.ACtx TV :=
  { S.srv with
    toStr := fun v => if S.nullish v then .ok "undefined" else S.text v
    toDouble := S.text
    sameValue := fun a b => Pkg02Markup09.Examples.C.sameValue a b }

example (S : MCtx TV) : (client S).toRCtx = S.srv := rfl

/-- The facts that `boolean_client` assumes of the client hold together with those of the server. -/
theorem client_laws (urls : List (String × Option String)) : Pkg02Markup09.Laws (client (Cmd.ctx urls)) where
  same_eq := Pkg02Markup09.Examples.laws.same_eq
  text_nullish v h := by
    cases v <;> first | rfl | exact nomatch (show false = true from h)
  text_str v h := by
    show _ = if (Cmd.ctx urls).nullish v then _ else _
    rw [show (Cmd.ctx urls).nullish v = false from h]; rfl
  str_string v s h := by
    show (if (Cmd.ctx urls).nullish v then _ else _) = _
    rw [(laws urls).string_nullish v s h]; exact (laws urls).text_string v s h
  string_ofString := (laws urls).string_ofString
  nullish_ofString := (laws urls).nullish_ofString
  truthy_true := rfl
  truthy_ofString s := by
    rw [show (client (Cmd.ctx urls)).truthy = (Cmd.ctx urls).truthy from rfl]
    show (Cmd.ctx urls).truthy ((Cmd.ctx urls).ofString s) = _
    rw [(laws urls).string_truthy _ _ ((laws urls).string_ofString s)]
    by_cases e : s = "" <;> simp [e]

/-! ## The server -/

/-- The text of the attributes of a start tag. -/
def tag (ns : Ns) (t : String) (items : List It) (vals : List (String × TV)) : Option String :=
  match tagAttrs (Cmd.ctx []) ns t items (vals.map fun p => (p.1, .val p.2)) with
  | .ok as => some (String.ofList (txt as))
  | .error _ => none

/-- `{v}` -/
def v : AVal := .expr (js "v")

-- `serialize`, `piece`: two spellings of one name; `boolean_iff`, both sides, `boolean_static`
#guard tag .html "p" [.attr "data-a" (.text "1"), .attr "DATA-A" v, .attr "data-a" (.text "2")] [("v", .num 3)] = some " data-a=\"1\" data-a=\"3\" data-a=\"2\""
#guard isEvent "DATA-A" v = false && (dflt "DATA-A").isNone && !isContent .html "p" "data-a"
#guard tag .html "input" [.attr "READONLY" v, .attr "title" v] [("v", .str "x\"<&>")] = some " readonly=\"\" title=\"x&quot;&lt;&amp;>\""
#guard tag .html "input" [.attr "READONLY" v] [("v", .str "")] = some ""
#guard tag .html "input" [.attr "readonly" .bool] [] = some " readonly=\"\""
#guard tag .html "input" [.attr "readonly" (.text "x"), .attr "required" (.text ""), .attr "HIDDEN" (.text "a\"")] [] =
  some " readonly=\"x\" required=\"\" hidden=\"a&quot;\""
#guard tag .html "input" [.attr "readonly" (.text "x"), .spread (js "o")] [("o", .obj [])] = some " readonly=\"\""
#guard isBooleanAttr (srvName .html "READONLY") && !custom .html "input" [.attr "READONLY" v] && isDyn v
-- `boolean_custom`: on a custom element the empty String makes the attribute present
#guard custom .html "x-a" [.attr "readonly" v]
#guard tag .html "x-a" [.attr "readonly" v] [("v", .num 0)] = some ""
#guard tag .html "x-a" [.attr "readonly" v] [("v", .str "")] = some " readonly=\"\""
-- `spread_text`, `spread_keys`, `boolean_spread`
#guard tag .html "p" [.attr "b" (.text "1"), .spread (js "o"), .attr "a" (.text "2")]
  [("o", .obj [("a", .num 0), ("b", .num 3), ("$$x", .num 1), ("onx", .num 1), ("c d", .num 1), ("Q", .host 1), ("Hidden", .str ""), ("", .num 1)])] =
  some " b=\"3\" a=\"2\" hidden=\"\""
#guard badKey "a\u00a0b" && badKey "ONX" && !badKey "a\u007f" && badKey "a\ufdd0" && !badKey "on" && !badKey "$a" && !badKey "a<"
-- `default_value`: `Given` false and true; `default_other`; `default_value_spread`
#guard tag .html "input" [.attr "defaultValue" (.text "d"), .attr "value" v] [("v", .null)] = some " value=\"d\""
#guard tag .html "input" [.attr "defaultValue" (.text "d"), .attr "value" v] [("v", .num 0)] = some " value=\"0\""
-- the empty String is neither undefined nor null, so the default is omitted, and `checked` is falsy
#guard tag .html "input" [.attr "checked" v, .attr "defaultChecked" .bool] [("v", .str "")] = some ""
#guard tag .html "input" [.attr "checked" v, .attr "defaultChecked" .bool] [("v", .null)] = some " checked=\"\""
#guard tag .html "select" [.attr "defaultValue" v, .attr "value" v, .attr "id" v] [("v", .num 0)] = some " id=\"0\""
#guard tag .html "textarea" [.attr "defaultValue" v, .attr "defaultChecked" v, .attr "id" v] [("v", .num 0)] = some " id=\"0\""
#guard tag .html "p" [.attr "defaultValue" (.text "d"), .attr "id" v] [("v", .num 0)] = some " id=\"0\""
#guard tag .html "input" [.spread (js "o")] [("o", .obj [("defaultChecked", .bool true), ("defaultValue", .str "d"), ("value", .str "v")])] = some " checked=\"\" value=\"v\""
#guard tag .html "p" [.spread (js "o")] [("o", .obj [("defaultChecked", .bool true), ("defaultValue", .str "d")])] = some ""

/-- The server output of nodes, without markers. -/
def body (ns : List Nd) (vals : List (String × TV)) : Option String :=
  match sL (Cmd.ctx []) SvelteSSR.Cmd.modelMarkers (vals.map fun p => (p.1, .val p.2)) ns with
  | .ok ds => some (String.ofList (out (Cmd.bare ds)))
  | .error _ => none

-- `text_server`, `element_server`, `noscript_server`, `raw_server`, `ns_case`
#guard body [.text [.text "a<", .expr (js "v")], .el 1 .html "bR" [] [], .text [.expr (js "v")]] [("v", .str "&")] = some "a&lt;&amp;<br>&amp;"
#guard body [.el 1 .html "nOSCRIPT" [.attr "ID" v] [.el 2 .html "p" [] [.text [.expr (js "v")]]]] [("v", .num 1)] = some "<noscript id=\"1\"><p>1</p></noscript>"
#guard isTag "noscript" .html "nOSCRIPT"
#guard body [.el 1 .html "script" [] [.text [.text "a < b && '</'"]]] [] = some "<script>a < b && '</'</script>"
#guard body [.el 1 .svg "style" [] [.text [.text "a > b && '&lt;'"]], .el 2 .svg "link" [] [], .el 3 .svg "a" [] []] [] =
  some "<style>a > b &amp;&amp; '&amp;lt;'</style><link><a></a>"
-- `ns_case`, `caseNs`: attribute names follow the classification, tag names the namespace
#guard body [.el 1 .svg "Foo" [.attr "viewBox" v] [], .el 2 .html "rect" [.attr "viewBox" v] [], .el 3 .svg "a" [.attr "viewBox" v] [], .el 4 .mathml "FOO" [.spread (js "o")] []]
  [("v", .num 1), ("o", .obj [("aB", .num 2)])] = some "<Foo viewbox=\"1\"></Foo><rect viewBox=\"1\"></rect><a viewBox=\"1\"></a><FOO ab=\"2\"></FOO>"
#guard body [.el 1 .html "bR" [] [.text [.text "x"]]] [] = none
#guard body [.el 1 .html "select" [.attr "value" v] [.el 2 .html "option" [] []]] [("v", .num 1)] = none
#guard body [.el 1 .html "textarea" [.attr "defaultValue" v] []] [("v", .num 1)] = none
#guard body [.el 1 .html "textarea" [.attr "defaultValue" (.text "d"), .attr "value" v] []] [("v", .num 1)] = some "<textarea>1</textarea>"
#guard body [.el 1 .html "select" [.attr "id" v] []] [("v", .num 1)] = some "<select id=\"1\"></select>"
#guard body [.el 1 .svg "linearGradient" [.attr "gradientUnits" v] []] [("v", .num 1)] = some "<linearGradient gradientUnits=\"1\"></linearGradient>"
#guard body [.el 1 .html "textarea" [.attr "value" v] [.text [.text "x"]]] [("v", .str "<")] = some "<textarea>&lt;</textarea>"
#guard body [.el 1 .html "textarea" [.attr "value" v] [.text [.text "x"]]] [("v", .null)] = some "<textarea>x</textarea>"

/-! ## Hydration -/

/-- Renders nodes with some values, and hydrates the output with others. -/
def hyd (ns : List Nd) (a b : List (String × TV)) : Option (List DT × List DT × List Warn) :=
  let S := Cmd.ctx [("a.png", some "h/a.png"), ("/a.png", some "h/a.png"), ("b.png", some "h/b.png")]
  let M := SvelteSSR.Cmd.modelMarkers
  match sL S M (a.map fun p => (p.1, .val p.2)) ns with
  | .error _ => none
  | .ok ds =>
    let D := (loadL 0 ds).1
    match hydrate S M true (b.map fun p => (p.1, .val p.2)) ns D with
    | .ok (D', recs) => some (D, D', warnings S true recs)
    | .error _ => none

/-- The attributes, the value and the checkedness of the elements. -/
def forms (D : List DT) : List (List (String × String) × String × Bool) :=
  (Cmd.els D).map fun x => (x.2.2.attrs, x.2.2.val (Cmd.ctx []).host, x.2.2.checkedness)

/-- `<noscript title={v}>{#if v}<b>a</b>{/if}</noscript><p title={v}></p>` -/
def nos : List Nd := [.el 1 .html "noscript" [.attr "title" v] [.ifb (js "v") [.el 2 .html "b" [] []] []], .el 3 .html "p" [.attr "title" v] []]

-- `noscript_hydrate`: `AgreeL` holds although the branch in `noscript` differs; the element after it is hydrated
#guard apartL false nos
#guard (hyd nos [("v", .str "s")] [("v", .str "")]).map (fun x => (forms x.1, forms x.2.1)) ==
  some ([([("title", "s")], "", false), ([], "", false), ([("title", "s")], "", false)],
    [([("title", "s")], "", false), ([], "", false), ([("title", "")], "", false)])
example (S : MCtx TV) (sc sc' : Scope TV) : AgreeL S sc sc' nos := ⟨.inl (by decide +kernel), .inr trivial, trivial⟩
-- the directives of a `noscript` element are not applied (`noscript_step`), those of other elements are (`Records`)
#guard ((match sL (Cmd.ctx []) SvelteSSR.Cmd.modelMarkers [] [.el 1 .html "noscript" [.dir "use:f"] [], .el 2 .html "p" [.dir "use:g"] []] with
  | .ok ds => (hydrate (Cmd.ctx []) SvelteSSR.Cmd.modelMarkers true [] [.el 1 .html "noscript" [.dir "use:f"] [], .el 2 .html "p" [.dir "use:g"] []]
      (loadL 0 ds).1).toOption
  | .error _ => none).map fun (x : List DT × List Adopted) => x.2.map fun (a : Adopted) => match a with
    | .el p _ _ _ _ ds => (p, ds)
    | .html p _ _ _ => (p, [])) = some [(2, ["use:g"])]
-- without `noscript` around it, the other branch is a mismatch
#guard (hyd [.ifb (js "v") [.el 2 .html "b" [] []] []] [("v", .str "s")] [("v", .str "")]).isNone

-- `input_defaults`, `input_keeps`, `textarea_text`
#guard (hyd [.el 1 .html "input" [.attr "value" v] [], .el 2 .html "input" [.attr "value" v, .attr "type" (.text "hidden")] [],
    .el 3 .html "input" [.attr "value" (.text "s"), .attr "checked" .bool] [], .el 4 .html "input" [.attr "defaultValue" v] [],
    .el 5 .html "textarea" [.attr "value" v] []] [("v", .str "a")] [("v", .str "b")]).map (fun x => forms x.2.1) =
  some [([], "b", false), ([("type", "hidden"), ("value", "b")], "b", false), ([("value", "s"), ("checked", "")], "s", true),
    ([("value", "b")], "b", false), ([], "b", false)]
#guard (.attr "value" v : It) |> controls .html true
example (ns : Ns) (name : Str) (as : List (Str × Str)) (cs : List (DNode Unit)) : Pkg11Bindings05.Sane (Cmd.ctx []).host (born ns name as cs) :=
  born_sane ns name as cs

/-- An image and an HTML tag, with comments before them. -/
def warned (cs : List Nd) (a b : String) : Option (List Warn) :=
  (hyd (cs ++ [.el 1 .html "img" [.attr "src" v] []] ++ cs ++ [.html 2 (js "v")]) [("v", .str a)] [("v", .str b)]).map (·.2.2)

-- `src_warning`, `html_warning`, `hydration_ignored`
#guard warned [] "a.png" "b.png" = some [⟨attributeChanged, 1⟩, ⟨htmlChanged, 2⟩]
-- `src_warning_each`: one for `src`, one for `srcset`, none for `alt` or an equal value
#guard (hyd [.el 1 .html "img" [.attr "src" v, .attr "srcset" v, .attr "alt" v] [], .el 2 .html "a" [.attr "href" v] []]
  [("v", .str "a.png")] [("v", .str "b.png")]).map (·.2.2) = some [⟨attributeChanged, 1⟩, ⟨attributeChanged, 1⟩]
#guard warned [] "a.png" "/a.png" = some [⟨htmlChanged, 2⟩]
#guard warned [] "a.png" "a.png" = some []
#guard warned [.comment " svelte-ignore hydration_attribute_changed "] "a.png" "b.png" = some [⟨htmlChanged, 2⟩]
#guard warned [.comment "svelte-ignore hydration_html_changed, hydration_attribute_changed", .text [.text "t"]] "a.png" "b.png" = some []
#guard warned [.comment "svelte-ignore hydration_html_changed, hydration_attribute_changed", .text [.expr (js "v")]] "a.png" "b.png" = some [⟨attributeChanged, 1⟩, ⟨htmlChanged, 2⟩]
#guard candidates " a.png  1x, b.png" = [("a.png", ["1x"]), ("b.png", [])]

/-- `flag_true` and the theorems after it: a comment that lists the code, for every runtime code. -/
example : ∀ c ∈ runtimeCodes, flag true ["other", " svelte-ignore " ++ c ++ " "] c = true ∧ flag true ["other"] c = false := by
  decide +kernel
example : ∃ d ∈ [" svelte-ignore await_waterfall "], Ignoring true d "await_waterfall" :=
  (flag_iff (by decide)).mp (by decide +kernel)

/-! ## Placement -/

/-- A `div` in a component `C`. -/
def prog : Prog := { snippets := [], comps := [("C", { props := [], body := [.element .html "div" [] []] })] }

/-- The messages for `<p><C /></p>`, and for `<main><C /></main>`. -/
def said (dev : Bool) (t : String) : Option (List String × Bool) :=
  match Dev.render prog (Pkg16SpecialElements10.Cmd.tinyD false) SvelteSSR.Cmd.modelMarkers dev Cmd.wording 4 []
      [.element .html t [] [.comp "C" [] []]] with
  | .ok (_, h, log) => some (log, h.isEmpty)
  | .error _ => none

-- `placement_dev`: a violation across a component, and none; `placement_prod`
#guard said true "p" = some (["node_invalid_placement_ssr: `<div>` cannot be a child of `<p>`"], false)
#guard said true "main" = some ([], true)
#guard said false "p" = some ([], true)
#guard String.ofList (Dev.script "a\"</script>\\\n") = "<script>console.error(\"a\\\"\\x3c/script>\\\\\\n\")</script>"

end SvelteSSR.Pkg02Markup15.Ex
