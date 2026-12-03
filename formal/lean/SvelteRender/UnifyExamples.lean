/-
  Annex D.6 (SvelteRender), render unification: `#guard` checks of the lowering that `render`
  uses (`SvelteRender/UnifyLower.lean`): white space with comments between text nodes, where the
  approximation `Lower.cleanWs` differs from CleanFragmentNodes; a leading line feed in `pre`;
  the `a` and `title` rules of IsSvgElement; `<svelte:options namespace>` and
  `preserveWhitespace`; render tags with a conditional callee. These are checks of definitions,
  not theorems (sec-annex-d-render-unify).
-/
import SvelteRender.UnifyLower
import SvelteRender.Tiny

namespace SvelteRender.Unify.Examples

open SvelteCore

/-- An empty source span, for the test programs (sec-annex-d-render-unify). -/
def sp : Span := ⟨0, 0⟩
/-- A text node (sec-text) whose source text is its value. -/
def txt (s : String) : Node := .text { raw := s, data := s, span := sp }
/-- A comment (sec-comments). -/
def cmt : Node := .comment { data := "c", span := sp }
/-- An expression tag (sec-expression-tag). -/
def ex (e : String) : Node := .expressionTag { expr := { kind := .expression, span := sp, text := e }, span := sp }
/-- An element of a given form (sec-elements). -/
def mk (form : ElementForm) (name : String) (attrs : List AttrItem) (kids : List Node) : Node :=
  .element { form := form, name := name, nameSpan := sp, attributes := attrs, children := kids,
             ending := .endTag, span := sp }
/-- A regular element without attributes (sec-elements). -/
def el (name : String) (kids : List Node) : Node := mk .regular name [] kids
/-- An attribute with a text value (sec-attributes). -/
def textAttr (name v : String) : AttrItem :=
  .attribute { name := name, nameSpan := sp, value := .chunks .double [.text v v sp], span := sp }
/-- A render tag (sec-render-tag). -/
def render (call : String) : Node := .renderTag { expr := { kind := .expression, span := sp, text := call }, span := sp }

/-- An expression (sec-expression-tag). -/
def js (t : String) : Js := { kind := .expression, span := sp, text := t }
/-- An `#if` block with one branch (sec-if-block). -/
def ifb (t : String) (body : List Node) : Node :=
  .ifBlock { branches := [{ test := js t, body := body, span := sp }], alternate := none, span := sp }
/-- The data of the text nodes of a list (sec-cleanfragmentnodes). -/
def texts (ns : List Node) : List String := ns.filterMap fun n => match n with
  | .text t => some t.data
  | _ => none

/- `<p>a <!--x--> <!--y--> b</p>`: CleanFragmentNodes gives `a `, ` b` (`a  b`), with the previous
    node of step 5 as step 5 left it; `Lower.cleanWs`, which removed the comments first and read
    the unprocessed previous node, gave `a `, `b` (`a b`). -/
/-- The context of the content of a `p` element (sec-cleanfragmentnodes). -/
def wP : BindEventsExt.Markup.WCtx :=
  { preserved := false, preserveComments := false, removable := false, parentPre := false }
/-- The context of the content of a `pre` element (sec-cleanfragmentnodes, sec-whitespace). -/
def wPre : BindEventsExt.Markup.WCtx :=
  { preserved := true, preserveComments := false, removable := false, parentPre := true }
#guard texts (cleanN wP [txt "a ", cmt, txt " ", cmt, txt " b"]) == ["a ", " b"]
#guard texts (Lower.cleanWs false [txt "a ", txt " ", txt " b"]) == ["a ", "b"]

/- Step 7 as markup.whitespace.pre-newline requires it: a line feed (or CR LF) at the start of
    the first text node of `pre` is removed, and the node when nothing is left; a second line feed
    is content; an expression tag first is kept (markup.whitespace.pre-newline-value). -/
#guard texts (cleanN wPre [txt "\n", ex "x"]) == []
#guard texts (cleanN wPre [txt "\nx", ex "x"]) == ["x"]
#guard texts (cleanN wPre [txt "\r\nx"]) == ["x"]
#guard texts (cleanN wPre [txt "\n\nx"]) == ["\nx"]
#guard (cleanN wPre [ex "x", txt "\nx"]).length == 2
#guard texts (cleanN { wPre with parentPre := false } [txt "\nx"]) == ["\nx"]

/-- The namespaces and tags of the elements of a lowered tree, in document order
    (sec-namespaces). -/
def elems : RNode → List (Ns × String)
  | .element ns t _ cs => (ns, t) :: cs.flatMap elems
  | .ifb _ c a => c.flatMap elems ++ a.flatMap elems
  | .dynamic ns _ _ cs => (ns, "svelte:element") :: cs.flatMap elems
  | _ => []

/-- The elements of the lowering of the template of a component (sec-annex-d-render-unify-ns). -/
def lowered (frag : List Node) : List (Ns × String) :=
  match (lowerComponent [] Tiny.renderCall frag).run {} with
  | .ok (r, _) => r.flatMap elems
  | .error _ => []

/- ns.svg-a-title: `a` and `title` inside SVG content are SVG elements, also through a block. -/
#guard lowered [el "svg" [el "a" [el "circle" []], el "title" [ex "x"]]] ==
  [(.svg, "svg"), (.svg, "a"), (.svg, "circle"), (.svg, "title")]
#guard lowered [el "svg" [ifb "c" [el "a" [ex "x"]]]] == [(.svg, "svg"), (.svg, "a")]

/- ns.svg-a-children: an `a` at the root of a component with an SVG child is an SVG element (and
    so is the root fragment); without one it is HTML. -/
#guard lowered [mk .regular "a" [textAttr "href" "#"] [el "circle" []]] == [(.svg, "a"), (.svg, "circle")]
#guard lowered [mk .regular "a" [textAttr "href" "#"] [el "span" []]] == [(.html, "a"), (.html, "span")]

/- ns.option, sec-svelteelementnamespace step 3: with `<svelte:options namespace="svg">`, the
    static namespace of a `svelte:element` that no element encloses is SVG; without it, HTML. -/

/-- The `this` attribute of a `svelte:element` (sec-svelte-element). -/
def thisAttr (e : String) : AttrItem :=
  .attribute { name := "this", nameSpan := sp, value := .expression (js e) false sp, span := sp }
/-- A root fragment whose namespace no element decides, with a `svelte:element`
    (sec-svelteelementnamespace). -/
def undecided : List Node := [txt "n ", ifb "c" [mk (.special .element) "svelte:element" [thisAttr "'rect'"] []]]
#guard lowered (mk .options "svelte:options" [textAttr "namespace" "svg"] [] :: undecided) ==
  [(.svg, "svelte:element")]
#guard lowered undecided == [(.html, "svelte:element")]

/- sec-svelteelementnamespace: step 2 does not stop at `svelte:head`, so a `svelte:element` in
    it takes the `namespace` option (step 3). -/
#guard lowered [mk .options "svelte:options" [textAttr "namespace" "svg"] [],
    mk (.special .head) "svelte:head" [] [mk (.special .element) "svelte:element" [thisAttr "'rect'"] []]] ==
  [(.html, "svelte:head"), (.svg, "svelte:element")]

/- render.callee-change: `{@render (c ? a : b)(x)}` is an if block on `c` whose branches render
    `a` and `b`; `{@render (c ? a : null)?.(x)}` renders nothing in the second branch. -/

/-- The shape of a lowered `#if` block or render tag (sec-annex-d-render-unify-rcall). -/
def shape : RNode → String
  | .ifb t c a => s!"if {t.text} [{c.map shape}] [{a.map shape}]"
  | .render f args opt => s!"render {f} {args.map (·.text)} {opt}"
  | _ => "other"

/-- The shapes of the lowering of the template of a component (sec-annex-d-render-unify-rcall). -/
def loweredShape (frag : List Node) : List String :=
  match (lowerComponent [] Tiny.renderCall frag).run {} with
  | .ok (r, _) => r.map shape
  | .error e => [e]

#guard loweredShape [render "(c ? a : b)(x)"] == ["if c [[render a [x] false]] [[render b [x] false]]"]
#guard loweredShape [render "(c ? a : null)?.(x, 'y')"] == ["if c [[render a [x, 'y'] true]] [[]]"]
#guard loweredShape [render "(c ? a : a)(x)"] == ["render a [x] false"]
#guard loweredShape [render "(c ? a : null)(x)"] ==
  ["unsupported: a non-optional render tag with a nullish callee"]

end SvelteRender.Unify.Examples
