/-
  Annex D.4 (SvelteSyntax): the construction of the abstract syntax of a component
  (`SvelteCore.Component`, sec-annex-d-core-syntax) from its parse tree
  (sec-grammar-notation-goal), as the prose after each grammar block describes it
  (sec-grammar-notation-abstract-syntax, sec-tree-construction).

  The construction reads, at each node, the children that the prose names (the `@Expression`,
  the `Fragment`, the `Identifier`, ...) and, for the parts that the parse tree does not record
  (which alternative of a production matched, the quotes of an attribute value), the source text.
  A child that the production always produces is **required** (`reqs`): the construction takes it
  with a proof that it is there, so that the construction is a total function on complete parse
  trees (`SvelteSyntax.complete`, `SvelteSyntax/Shape.lean`). That every parse tree of the grammar
  of the specification is complete is proved in `SvelteSyntax/BuildFacts.lean`
  (`construct_total`).

  JavaScript is not parsed: the JavaScript parts of the abstract syntax are `Js` fragments, the
  matches of the external nonterminals (the leaves `PNode.ext`), and the top-level statements of a
  script are given by the syntax oracle (`topLevel`, `SvelteCore.JsSyntax.topLevel`). The named
  character reference table is a parameter (`NamedRefs`). See spec/93-annex-d-formal/04-syntax.md
  (sec-annex-d-syntax-abstract-syntax).
-/
import SvelteSyntax.Shape
import SvelteSyntax.Text
import SvelteSyntax.GrammarFacts

namespace SvelteSyntax.Build

open SvelteCore SvelteSyntax SvelteSyntax.Generated

/-! ## Requirements -/

/-- The alternatives of `Node` (sec-fragments-syntax). -/
def nodeAlts : List Label :=
  [.nt NT.Text, .nt NT.Comment, .nt NT.Element, .nt NT.Block, .nt NT.SpecialTag, .nt NT.ExpressionTag]

/-- The alternatives of `Element` (sec-elements-syntax), and `RegularElementOmittedEnd`, the
    element whose end tag is omitted inside the content of a closable element
    (sec-implicitly-closed-elements). -/
def elementAlts : List Label :=
  [.nt NT.SvelteOptionsElement, .nt NT.SpecialElement, .nt NT.ComponentElement, .nt NT.RegularElement,
   .nt NT.RegularElementOmittedEnd]

/-- The alternatives of `Block` (sec-blocks-syntax). -/
def blockAlts : List Label :=
  [.nt NT.IfBlock, .nt NT.EachBlock, .nt NT.AwaitBlock, .nt NT.KeyBlock, .nt NT.SnippetBlock]

/-- The alternatives of `SpecialTag` (sec-special-tags-syntax). -/
def specialTagAlts : List Label :=
  [.nt NT.HtmlTag, .nt NT.RenderTag, .nt NT.ConstTag, .nt NT.DebugTag, .nt NT.DeclarationTag]

/-- The alternatives of `SpecialElement` (sec-special-elements-syntax-grammar). -/
def specialAlts : List Label :=
  [.nt NT.SvelteHead, .nt NT.SvelteWindow, .nt NT.SvelteDocument, .nt NT.SvelteBody,
   .nt NT.SvelteElement, .nt NT.SvelteBoundary, .nt NT.SvelteComponent, .nt NT.SvelteSelf,
   .nt NT.SvelteFragment, .nt NT.SpecialElementUnknown]

/-- The alternatives of `StartTagItem` (sec-attributes-syntax). -/
def itemAlts : List Label :=
  [.nt NT.StartTagComment, .nt NT.AttachTag, .nt NT.SpreadAttribute, .nt NT.Directive, .nt NT.Attribute]

/-- The alternatives of `Directive` (sec-directives). -/
def directiveAlts : List Label :=
  [.nt NT.BindDirective, .nt NT.OnDirective, .nt NT.ClassDirective, .nt NT.StyleDirective,
   .nt NT.UseDirective, .nt NT.TransitionDirective, .nt NT.AnimateDirective, .nt NT.LetDirective]

/-- The nonterminals whose match is the content of a closable regular element
    (sec-implicitly-closed-elements) or a `Fragment` (sec-fragments-syntax). -/
def contentAlts : List Label :=
  [.nt NT.Fragment, .nt NT.RegularElementLiContent, .nt NT.RegularElementDtContent,
   .nt NT.RegularElementPContent, .nt NT.RegularElementRtContent,
   .nt NT.RegularElementOptgroupContent, .nt NT.RegularElementOptionContent,
   .nt NT.RegularElementTbodyContent, .nt NT.RegularElementTfootContent,
   .nt NT.RegularElementTrContent, .nt NT.RegularElementTdContent]

/-- The required children of each nonterminal: for each list, one child labelled in the list.
    Each is a part that the clause of the construct names and that its production always
    produces; `BuildFacts.reqs_sound` checks, in the kernel, that the production does (sec-grammar-notation-abstract-syntax). -/
def reqs (n : Nat) : List (List Label) :=
  if n = NT.ScriptElement then [[.ext .program]]                         -- sec-script-element
  else if n = NT.StyleElement then [[.nt NT.Css]]                        -- sec-style-element
  else if n = NT.ComponentStaticAttribute then [[.nt NT.ComponentStaticAttributeName]]
  else if n = NT.SvelteOptionsElement then [[.nt NT.StartTag]]           -- sec-svelte-options-syntax
  else if n = NT.Node then [nodeAlts]                                    -- sec-fragments-syntax
  else if n = NT.Element then [elementAlts.take 4]                       -- sec-elements-syntax
  else if n = NT.Block then [blockAlts]
  else if n = NT.SpecialTag then [specialTagAlts]
  else if n = NT.ExpressionTag then [[.ext .expression]]                 -- sec-expression-tag-syntax
  else if n = NT.RegularElement then [[.nt NT.ElementName], [.nt NT.StartTag]]
  else if n = NT.RegularElementOmittedEnd then
    [[.nt NT.ElementName], [.nt NT.StartTag], contentAlts.drop 1]        -- sec-implicitly-closed-elements
  else if n = NT.ComponentElement then [[.nt NT.ElementName], [.nt NT.StartTag]]
  else if n = NT.SpecialElement then [specialAlts]                       -- sec-special-elements-syntax-grammar
  else if n = NT.SvelteHead || n = NT.SvelteWindow || n = NT.SvelteDocument || n = NT.SvelteBody ||
      n = NT.SvelteElement || n = NT.SvelteBoundary || n = NT.SvelteComponent || n = NT.SvelteSelf ||
      n = NT.SvelteFragment || n = NT.SpecialElementUnknown then [[.nt NT.SpecialElementTag]]
  else if n = NT.SpecialElementTag then [[.nt NT.ElementName], [.nt NT.StartTag]]
  else if n = NT.StartTagItem then [itemAlts]                            -- sec-attributes-syntax
  else if n = NT.Attribute then [[.nt NT.AttributeShorthand, .nt NT.AttributeName]]
  else if n = NT.AttributeShorthand then [[.nt NT.Identifier]]
  else if n = NT.SpreadAttribute then [[.ext .expression]]
  else if n = NT.AttachTag then [[.ext .expression]]                     -- sec-attach-tag-syntax
  else if n = NT.AttributeValueExpression then [[.ext .expression]]      -- sec-attribute-values
  else if n = NT.Directive then [directiveAlts]
  else if n = NT.TransitionDirective then                                -- sec-transition-directive-syntax
    [[.nt NT.TransitionDirectiveKind], [.nt NT.TransitionDirectiveName], [.nt NT.TransitionDirectiveValue]]
  else if n = NT.AnimateDirective then                                   -- sec-animate-directive-syntax
    [[.nt NT.AnimateDirectiveName], [.nt NT.AnimateDirectiveValue]]
  else if n = NT.UseDirective then [[.nt NT.UseDirectiveNamePart], [.nt NT.UseDirectiveValue]]
  else if n = NT.ClassDirective then [[.nt NT.ClassDirectiveNamePart], [.nt NT.ClassDirectiveValue]]
  else if n = NT.StyleDirective then [[.nt NT.StyleDirectiveNamePart], [.nt NT.StyleDirectiveValue]]
  else if n = NT.IfBlock then [[.ext .expression], [.nt NT.Fragment]]    -- sec-if-block-syntax
  else if n = NT.IfBlockAlternate then [[.nt NT.IfBlockElseIf, .nt NT.IfBlockElse]]
  else if n = NT.IfBlockElseIf then [[.ext .expression], [.nt NT.Fragment]]
  else if n = NT.IfBlockElse then [[.nt NT.Fragment]]
  else if n = NT.EachBlock then [[.ext .eachBlockExpression], [.nt NT.Fragment]]  -- sec-each-block-syntax
  else if n = NT.EachBlockContext then [[.ext .pattern]]
  else if n = NT.EachBlockIndex then [[.nt NT.Identifier]]
  else if n = NT.EachBlockKey then [[.ext .expression]]
  else if n = NT.EachBlockElse then [[.nt NT.Fragment]]
  else if n = NT.KeyBlock then [[.ext .expression], [.nt NT.Fragment]]   -- sec-key-block-syntax
  else if n = NT.AwaitBlock then [[.ext .expression], [.nt NT.AwaitBlockRest]]  -- sec-await-block-syntax
  else if n = NT.AwaitBlockRest then [[.nt NT.Fragment]]
  else if n = NT.AwaitBlockThen then [[.nt NT.AwaitBlockClauseValue], [.nt NT.Fragment]]
  else if n = NT.AwaitBlockCatch then [[.nt NT.AwaitBlockClauseValue], [.nt NT.Fragment]]
  else if n = NT.SnippetBlock then                                       -- sec-snippet-block-syntax
    [[.nt NT.Identifier], [.ext .snippetParameters], [.nt NT.Fragment]]
  else if n = NT.RenderTag then [[.ext .expression]]                     -- sec-render-tag-syntax
  else if n = NT.HtmlTag then [[.ext .expression]]                       -- sec-html-tag-syntax
  else if n = NT.ConstTag then [[.ext .pattern], [.ext .expression]]     -- sec-const-tag-syntax
  else if n = NT.DeclarationTag then [[.ext .lexicalDeclaration]]        -- sec-declaration-tag-syntax
  else []

/-! ## Taking children -/

/-- A complete tree: every node has its required children (`SvelteSyntax.complete`) (sec-grammar-notation-goal). -/
abbrev Ok (t : PNode) : Prop := complete reqs t = true

/-- The first child labelled in `ls`, given that there is one (sec-grammar-notation-abstract-syntax). -/
def pick (ls : List Label) : (cs : Forest) → hasLabel ls cs = true →
    {c : PNode // c ∈ cs ∧ ls.contains c.label = true}
  | [], h => absurd h (by simp [hasLabel])
  | c :: cs, h =>
    if hc : ls.contains c.label = true then ⟨c, List.mem_cons_self .., hc⟩
    else
      have h' : hasLabel ls cs = true := by
        simp only [hasLabel, List.any_cons, Bool.or_eq_true] at h; exact h.resolve_left hc
      let r := pick ls cs h'
      ⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩

/-- The first child labelled in `ls`, if any (sec-grammar-notation-abstract-syntax). -/
def pick? (ls : List Label) : (cs : Forest) → Option {c : PNode // c ∈ cs ∧ ls.contains c.label = true}
  | [] => none
  | c :: cs =>
    if hc : ls.contains c.label = true then some ⟨c, List.mem_cons_self .., hc⟩
    else (pick? ls cs).map fun r => ⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩

/-- All the children labelled in `ls`, in source order (sec-grammar-notation-abstract-syntax). -/
def picks (ls : List Label) : (cs : Forest) → List {c : PNode // c ∈ cs ∧ ls.contains c.label = true}
  | [] => []
  | c :: cs =>
    let rest := (picks ls cs).map fun r => ⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩
    if hc : ls.contains c.label = true then ⟨c, List.mem_cons_self .., hc⟩ :: rest else rest

/-- A complete node has a child for each of its requirements (sec-grammar-notation-abstract-syntax). -/
theorem req_has {n i j : Nat} {cs : Forest} {ls : List Label} (h : Ok (.node n i j cs))
    (hr : ls ∈ reqs n) : hasLabel ls cs = true := by
  simp only [Ok, complete, reqsOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 ls hr

/-- The children of a complete node are complete (sec-grammar-notation-goal). -/
theorem child_ok {n i j : Nat} {cs : Forest} {c : PNode} (h : Ok (.node n i j cs)) (hm : c ∈ cs) :
    Ok c := by
  simp only [Ok, complete, Bool.and_eq_true] at h
  exact completeL_mem h.2 c hm

/-- The required child labelled in `ls` of a complete node (sec-grammar-notation-abstract-syntax). -/
def need {n i j : Nat} {cs : Forest} (h : Ok (.node n i j cs)) (ls : List Label) (hr : ls ∈ reqs n) :
    {c : PNode // c ∈ cs ∧ ls.contains c.label = true} :=
  pick ls cs (req_has h hr)

/-- A child is smaller than its node: the construction terminates (sec-grammar-notation-goal). -/
theorem size_child {n i j : Nat} {cs : Forest} {c : PNode} (hm : c ∈ cs) :
    sizeOf c < sizeOf (PNode.node n i j cs) := by
  have := List.sizeOf_lt_of_mem hm
  simp only [PNode.node.sizeOf_spec]
  omega

/-! ## The source text -/

/-- The inputs of the construction besides the parse tree: the code points of [[Source]]
    (sec-preprocesscomponentsource), the parse parameter [TS] (sec-istypescriptsource), the named
    character reference table (sec-decodecharacterreferences), and the top-level statements of a
    program fragment, from the syntax oracle (`SvelteCore.JsSyntax.topLevel`, sec-script-content). -/
structure Ctx where
  S : Array Nat
  ts : Bool
  refs : NamedRefs
  topLevel : Js → List TopLevelItem

/-- The span of a node (sec-grammar-notation-goal: the range that the node matched). -/
def spanOf (t : PNode) : Span := ⟨t.start, t.stop⟩

/-- The span of the name of a directive that starts at `i` (sec-directives): the match of the name, and
    without a name, the keyword and its `:`. -/
def nameSpanOf (i : Nat) (t : PNode) : Span := if t.start < t.stop then spanOf t else ⟨i, t.start⟩

namespace Ctx
variable (C : Ctx)

/-- The code points `S[a, b)` (sec-grammar-notation-semantics). -/
def cps (a b : Nat) : List Nat := (C.S.extract a b).toList

/-- The text `S[a, b)` as a string (`cpsToString`) (sec-grammar-notation-semantics). -/
def str (a b : Nat) : String := cpsToString (C.cps a b)

/-- The code point at `a`, if any (sec-grammar-notation-semantics). -/
def at? (a : Nat) : Option Nat := C.S[a]?

/-- Whether the text at `a` starts with `s` (case-sensitively) (sec-grammar-notation-semantics). -/
def startsWith (a : Nat) (s : String) : Bool := litAt C.S false (stringToCps s) a

/-- The position after the white space (sec-white-space) at `a`. -/
def skipWs (a : Nat) : Nat :=
  let rest := C.cps a C.S.size
  a + (rest.takeWhile isWs).length

/-- The end of `S[a, b)` without its trailing white space (sec-white-space). -/
def trimWsEnd (a b : Nat) : Nat :=
  b - ((C.cps a b).reverse.takeWhile isWs).length

/-- The JavaScript fragment `S[a, b)` of kind `k` (`SvelteCore.Js`) (sec-grammar-notation-abstract-syntax). -/
def js (k : JsKind) (a b : Nat) : Js := { kind := k, span := ⟨a, b⟩, text := C.str a b }

/-- The fragment of a leaf of an external nonterminal (sec-grammar-notation-abstract-syntax): for
    an expression, a pattern, parameters or a declaration, the match without the white space
    (sec-white-space) at its ends, which the ECMAScript parser skips before and after the tokens
    of the expression (ECMA-262 12.2): the match of `@Expression` in `{@debug a}`
    (sec-debug-tag-syntax) begins with white space, and the match of `@EachBlockExpression`
    ends with it (sec-externaleachblockexpression step 3). For a program, the whole match: the
    content of a `script` element (sec-script-element). -/
def jsOf (k : JsKind) (t : PNode) : Js :=
  match k with
  | .program => C.js k t.start t.stop
  | _ =>
    let a := min (C.skipWs t.start) t.stop
    C.js k a (C.trimWsEnd a t.stop)


/-- **A fragment lies within its leaf**: the span of `jsOf k t` is a sub-range of the range
    `[t.start, t.stop)` that the external nonterminal matched (sec-grammar-notation-abstract-syntax). -/
theorem jsOf_within (k : JsKind) (t : PNode) (h : t.start ≤ t.stop) :
    t.start ≤ (C.jsOf k t).span.start ∧ (C.jsOf k t).span.start ≤ (C.jsOf k t).span.stop ∧
      (C.jsOf k t).span.stop ≤ t.stop := by
  have hlen : ∀ a b, ((C.cps a b).reverse.takeWhile isWs).length ≤ b - a := by
    intro a b
    have h1 := (List.takeWhile_prefix isWs (l := (C.cps a b).reverse)).length_le
    have h2 : (C.cps a b).length ≤ b - a := by
      simp only [cps, Array.length_toList, Array.size_extract]; omega
    simp only [List.length_reverse] at h1; omega
  cases k <;> simp only [jsOf, js, trimWsEnd] <;>
    first
    | omega
    | (have := hlen (min (C.skipWs t.start) t.stop) t.stop
       have : t.start ≤ C.skipWs t.start := by simp only [skipWs]; omega
       refine ⟨by omega, by omega, by omega⟩)

/-- The text of a node (sec-grammar-notation-semantics). -/
def textOf (t : PNode) : String := C.str t.start t.stop

/-- An `Identifier` node as an `Ident` (sec-identifier-syntax). -/
def identOf (t : PNode) : Ident := { name := C.textOf t, span := spanOf t }

/-- DecodeCharacterReferences(S[a, b), inAttribute) as a string (sec-decodecharacterreferences). -/
def decoded (inAttribute : Bool) (a b : Nat) : String :=
  cpsToString (decodeCharRefs C.refs inAttribute (C.cps a b))

end Ctx

/-! ## Attributes and directives -/

section
variable (C : Ctx)

/-- The text chunks between the expression chunks of `[a, b)` (sec-attribute-values): a maximal
    run of text is a text chunk decoded with DecodeCharacterReferences(raw, `inAttribute`), an
    `AttributeValueExpression` an expression chunk, in source order. -/
def chunksIn (inAttribute : Bool) (a b : Nat)
    (exprs : List (Js × Span)) : List Chunk :=
  let text (x y : Nat) : List Chunk :=
    if x < y then [.text (C.str x y) (C.decoded inAttribute x y) ⟨x, y⟩] else []
  let rec go (pos : Nat) : List (Js × Span) → List Chunk
    | [] => text pos b
    | (e, sp) :: rest => text pos sp.start ++ [.expression e sp] ++ go sp.stop rest
  go a exprs

/-- The expression of an `AttributeValueExpression` node (sec-attribute-values). -/
def aveExpr (t : PNode) (h : Ok t) : Js × Span :=
  match t, h with
  | .node n i j cs, h =>
    if hn : n = NT.AttributeValueExpression then
      let e := need h [.ext .expression] (by subst hn; decide)
      (C.jsOf .expression e.1, ⟨i, j⟩)
    else (C.js .expression i i, ⟨i, j⟩)
  | .ext _ i j, _ => (C.js .expression i j, ⟨i, j⟩)

/-- The value of an `AttributeValue` node (sec-attributes-syntax, sec-attribute-values): an
    expression value for a single unquoted `AttributeValueExpression`, and otherwise its chunks
    with its quotes; a quoted value with nothing between the quotes is a single empty text
    chunk. -/
def attrValue (t : PNode) (h : Ok t) : AttrValue :=
  match t, h with
  | .node _ i j cs, h =>
    let exprs := (picks [.nt NT.AttributeValueExpression] cs).map fun c =>
      aveExpr C c.1 (child_ok h c.2.1)
    match C.at? i with
    | some 34 | some 39 =>
      let q : Quote := if C.at? i == some 34 then .double else .single
      if i + 1 + 1 ≥ j + 1 && exprs.isEmpty then .chunks q [.text "" "" ⟨i + 1, i + 1⟩]
      else
        let cs' := chunksIn C true (i + 1) (j - 1) exprs
        .chunks q (if cs'.isEmpty then [.text "" "" ⟨i + 1, i + 1⟩] else cs')
    | _ =>
      match exprs with
      | [(e, sp)] => if sp.start == i && sp.stop == j then .expression e false sp
                     else .chunks .unquoted (chunksIn C true i j exprs)
      | _ => .chunks .unquoted (chunksIn C true i j exprs)
  | .ext _ _ _, _ => .boolean

/-- The value of a directive whose value is the optional `AttributeValue` child of `t`
    (sec-bind-directive-syntax, sec-use-directive-syntax, ...): absent when there is none. -/
def optValue (cs : Forest) (h : ∀ c ∈ cs, Ok c) : Option AttrValue :=
  (pick? [.nt NT.AttributeValue] cs).map fun c => attrValue C c.1 (h c.1 c.2.1)

/-- The parts of a text split at each `|` (sec-bind-directive-syntax). -/
def splitBar (s : String) : List String := s.splitOn "|"

/-- A directive (sec-directives) of the kind `kind` from the node `t` of its production. -/
def directive (t : PNode) (h : Ok t) : Option Directive :=
  match t, h with
  | .node n i j cs, h =>
    let hc : ∀ c ∈ cs, Ok c := fun c hm => child_ok h hm
    let simple (kind : DirectiveKind) (prefixLen : Nat) : Directive :=
      -- `bind:`, `on:`, `let:` (sec-bind-directive-syntax, Annex B): the directive text, the
      -- `AttributeName` match, split at each `|`
      let nameNode := pick? [.nt NT.AttributeName] cs
      let (txt, a) := match nameNode with
        | some c => (C.textOf c.1, c.1.start)
        | none => ("", i + prefixLen)
      let parts := splitBar txt
      let name := parts.headD ""
      -- the white space that `_` matches after a name without a value is not part of the span
      let stop := match pick? [.nt NT.AttributeValue] cs, nameNode with
        | some v, _ => v.1.stop
        | none, some c => c.1.stop
        | none, none => i + prefixLen
      { kind, name, modifiers := parts.drop 1, value := optValue C cs hc,
        -- without a name, the span of the keyword and its `:`
        nameSpan := if nameNode.isSome then ⟨a, a + name.length⟩ else ⟨i, i + prefixLen⟩, span := ⟨i, stop⟩ }
    let parts (part value : Nat) (kind : DirectiveKind) : Directive :=
      -- `use:`, `class:`, `style:` (sec-use-directive-syntax, sec-class-directive-syntax,
      -- sec-style-directive-syntax): the first name part and the following ones
      let ps := picks [.nt part] cs
      let first := ps.head?.map (·.1)
      let valueNode := pick? [.nt value] cs
      { kind, name := (first.map C.textOf).getD "", modifiers := (ps.drop 1).map (C.textOf ·.1),
        value := valueNode.bind fun v => optValue C v.1.children (fun c hm => by
          have hv := hc v.1 v.2.1
          match hv' : v.1, hv with
          | .node _ _ _ vcs, hv => exact child_ok hv (by simpa [hv', PNode.children] using hm)
          | .ext _ _ _, _ => simp [hv', PNode.children] at hm),
        nameSpan := (first.map (nameSpanOf i)).getD ⟨i, i⟩, span := ⟨i, j⟩ }
    let named (nameNt modNt valueNt : Nat) (kind : DirectiveKind) : Directive :=
      -- `transition:`, `in:`, `out:`, `animate:` (sec-transition-directive-syntax,
      -- sec-animate-directive-syntax)
      let nameNode := pick? [.nt nameNt] cs
      let mods := (picks [.nt modNt] cs).map fun c => C.str (c.1.start + 1) c.1.stop
      let valueNode := pick? [.nt valueNt] cs
      { kind, name := (nameNode.map (C.textOf ·.1)).getD "", modifiers := mods,
        value := valueNode.bind fun v => optValue C v.1.children (fun c hm => by
          have hv := hc v.1 v.2.1
          match hv' : v.1, hv with
          | .node _ _ _ vcs, hv => exact child_ok hv (by simpa [hv', PNode.children] using hm)
          | .ext _ _ _, _ => simp [hv', PNode.children] at hm),
        nameSpan := (nameNode.map (nameSpanOf i ·.1)).getD ⟨i, i⟩, span := ⟨i, j⟩ }
    if n = NT.BindDirective then some (simple .bind 5)
    else if n = NT.OnDirective then some (simple .on 3)
    else if n = NT.LetDirective then some (simple .let_ 4)
    else if n = NT.UseDirective then some (parts NT.UseDirectiveNamePart NT.UseDirectiveValue .use)
    else if n = NT.ClassDirective then some (parts NT.ClassDirectiveNamePart NT.ClassDirectiveValue .class_)
    else if n = NT.StyleDirective then some (parts NT.StyleDirectiveNamePart NT.StyleDirectiveValue .style)
    else if n = NT.TransitionDirective then
      let kind : DirectiveKind :=
        if C.startsWith i "transition" then .transition else if C.startsWith i "in" then .in_ else .out
      some (named NT.TransitionDirectiveName NT.TransitionDirectiveModifier NT.TransitionDirectiveValue kind)
    else if n = NT.AnimateDirective then
      some (named NT.AnimateDirectiveName NT.AnimateDirectiveModifier NT.AnimateDirectiveValue .animate)
    else none
  | .ext _ _ _, _ => none

/-- An item of a start tag (sec-attributes-syntax); a comment is not an item of the abstract
    syntax. -/
def attrItem (t : PNode) (h : Ok t) : Option AttrItem :=
  match t, h with
  | .node n i j cs, h =>
    if hn : n = NT.StartTagItem then
      let it := need h itemAlts (by subst hn; decide)
      match it.1, child_ok h it.2.1 with
      | .node m a b ics, hi =>
        if hm : m = NT.AttachTag then
          let e := need hi [.ext .expression] (by subst hm; decide)
          some (.attach (C.jsOf .expression e.1) ⟨a, b⟩)
        else if hm : m = NT.SpreadAttribute then
          let e := need hi [.ext .expression] (by subst hm; decide)
          some (.spread (C.jsOf .expression e.1) ⟨a, b⟩)
        else if hm : m = NT.Directive then
          let d := need hi directiveAlts (by subst hm; decide)
          (directive C d.1 (child_ok hi d.2.1)).map .directive
        else if hm : m = NT.Attribute then
          let x := need hi [.nt NT.AttributeShorthand, .nt NT.AttributeName] (by subst hm; decide)
          match x.1, child_ok hi x.2.1 with
          | .node k xa xb xcs, hx =>
            if hk : k = NT.AttributeShorthand then
              -- `{name}` is `name={name}` (attr.syntax.shorthand)
              let id := need hx [.nt NT.Identifier] (by subst hk; decide)
              let idn := C.identOf id.1
              let attr : Attribute :=
                { name := idn.name, nameSpan := idn.span,
                  value := .expression (C.jsOf .expression id.1) true ⟨xa, xb⟩, span := ⟨a, b⟩ }
              some (.attribute attr)
            else
              let value := match pick? [.nt NT.AttributeValue] ics with
                | some v => attrValue C v.1 (child_ok hi v.2.1)
                | none => .boolean
              -- the white space that `_` matches after a name without a value is not part of the span
              let stop := match pick? [.nt NT.AttributeValue] ics with
                | some v => v.1.stop
                | none => xb
              some (.attribute { name := C.str xa xb, nameSpan := ⟨xa, xb⟩, value, span := ⟨a, stop⟩ })
          | .ext _ _ _, _ => none
        else none
      | .ext _ _ _, _ => none
    else none
  | .ext _ _ _, _ => none

/-- The items of a `StartTag` node, comments excluded (sec-attributes-syntax). -/
def startTag (t : PNode) (h : Ok t) : List AttrItem :=
  match t, h with
  | .node _ _ _ cs, h => (picks [.nt NT.StartTagItem] cs).filterMap fun c => attrItem C c.1 (child_ok h c.2.1)
  | .ext _ _ _, _ => []

/-- The static attributes of a top-level `script` or `style` element (sec-script-element): the
    name, and the value with the first quote and, if any code point remains, the last code point
    removed when the value starts with a quote, decoded as in an attribute value. -/
def staticAttr (t : PNode) (h : Ok t) : Option StaticAttribute :=
  match t, h with
  | .node n i j cs, h =>
    if hn : n = NT.ComponentStaticAttribute then
      let nm := need h [.nt NT.ComponentStaticAttributeName] (by subst hn; decide)
      let value := (pick? [.nt NT.ComponentStaticAttributeValue] cs).map fun v =>
        let a := v.1.start
        let b := v.1.stop
        if C.at? a == some 34 || C.at? a == some 39 then
          if b ≥ a + 2 then C.decoded true (a + 1) (b - 1) else ""
        else C.decoded true a b
      some { name := C.textOf nm.1, value, span := ⟨i, j⟩ }
    else none
  | .ext _ _ _, _ => none

/-- The content of a `textarea` element (sec-raw-text-elements): its text chunks and expression
    tags, the text decoded with DecodeCharacterReferences(raw, true) when there is an expression
    tag (markup.textarea.decoding) and with DecodeCharacterReferences(raw, false) otherwise. -/
def textareaContent (t : PNode) (h : Ok t) : List Node :=
  match t, h with
  | .node _ i j cs, h =>
    let exprs := (picks [.nt NT.AttributeValueExpression] cs).map fun c => aveExpr C c.1 (child_ok h c.2.1)
    (chunksIn C (!exprs.isEmpty) i j exprs).map fun
      | .text raw data sp => .text { raw, data, span := sp }
      | .expression e sp => .expressionTag { expr := e, span := sp }
  | .ext _ _ _, _ => []

end

/-! ## Elements, blocks and fragments -/

/-- The void element names (sec-void-elements). -/
def voidNames : List String :=
  ["area", "base", "br", "col", "command", "embed", "hr", "img", "input", "keygen", "link", "meta",
   "param", "source", "track", "wbr"]

/-- Whether a tag name is a void element name (sec-void-elements): one of `voidNames`,
    case-sensitively, or an ASCII case-insensitive match for `!doctype`. -/
def isVoidName (s : String) : Bool :=
  voidNames.contains s || (stringToCps s).map lowerAscii == stringToCps "!doctype"

/-- The kind of a special element from its nonterminal (sec-special-elements-syntax-grammar). -/
def specialKind (n : Nat) : SpecialKind :=
  if n = NT.SvelteHead then .head else if n = NT.SvelteWindow then .window
  else if n = NT.SvelteDocument then .document else if n = NT.SvelteBody then .body
  else if n = NT.SvelteElement then .element else if n = NT.SvelteBoundary then .boundary
  else if n = NT.SvelteComponent then .component else if n = NT.SvelteSelf then .self
  else if n = NT.SvelteFragment then .fragment else .unknown

/-- A placeholder node for a tree that is not a node of the expected nonterminal; the
    construction never produces it from a complete parse tree of the expected nonterminal (sec-annex-d-syntax-simplifications). -/
def emptyText (i j : Nat) : Node := .text { raw := "", data := "", span := ⟨i, j⟩ }

/-- A placeholder element (see `emptyText`) (sec-annex-d-syntax-simplifications). -/
def emptyElement (form : ElementForm) (i j : Nat) : Element :=
  { form, name := "", nameSpan := ⟨i, i⟩, attributes := [], children := [], ending := .selfClosing,
    span := ⟨i, j⟩ }

section
variable (C : Ctx)

/-- A special tag (sec-special-tags-syntax). -/
def specialTag (t : PNode) (h : Ok t) : Node :=
  match t, h with
  | .node n i j cs, h =>
    if hn : n = NT.HtmlTag then
      let e := need h [.ext .expression] (by subst hn; decide)
      .htmlTag { expr := C.jsOf .expression e.1, span := ⟨i, j⟩ }
    else if hn : n = NT.RenderTag then
      let e := need h [.ext .expression] (by subst hn; decide)
      .renderTag { expr := C.jsOf .expression e.1, span := ⟨i, j⟩ }
    else if hn : n = NT.ConstTag then
      let p := need h [.ext .pattern] (by subst hn; decide)
      let e := need h [.ext .expression] (by subst hn; decide)
      .constTag { pattern := C.jsOf .pattern p.1, init := C.jsOf .expression e.1, span := ⟨i, j⟩ }
    else if hn : n = NT.DeclarationTag then
      let d := need h [.ext .lexicalDeclaration] (by subst hn; decide)
      .declarationTag { declaration := C.jsOf .declaration d.1, span := ⟨i, j⟩ }
    else
      -- `DebugTag` (sec-debug-tag-syntax): no expression for `{@debug}`
      .debugTag { expr := (pick? [.ext .expression] cs).map (C.jsOf .expression ·.1), span := ⟨i, j⟩ }
  | .ext _ i j, _ => emptyText i j

mutual

/-- The nodes of a `Fragment` or of the content of a closable element (sec-fragments-syntax,
    sec-tree-construction, sec-implicitly-closed-elements): its `Node` children and its elements
    with an omitted end tag, in source order. -/
def nodes (t : PNode) (h : Ok t) : List Node :=
  match t, h with
  | .node n i j cs, h =>
    (picks [.nt NT.Node, .nt NT.RegularElementOmittedEnd] cs).attach.map fun ⟨⟨c, hm, _⟩, _⟩ =>
      have := size_child (n := n) (i := i) (j := j) hm
      node c (child_ok h hm)
  | .ext _ _ _, _ => []
termination_by 8 * sizeOf t + 1
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- A `Node` (sec-fragments-syntax), or an element with an omitted end tag. -/
def node (t : PNode) (h : Ok t) : Node :=
  match t, h with
  | .node n i j cs, h =>
    if hn : n = NT.Node then
      let ⟨c, hm, _⟩ := need h nodeAlts (by subst hn; decide)
      have := size_child (n := n) (i := i) (j := j) hm
      inner c (child_ok h hm)
    else .element (element (.node n i j cs) h)
  | .ext _ i j, _ => emptyText i j
termination_by 8 * sizeOf t + 7
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- The alternatives of `Node` (sec-fragments-syntax): text, comments, elements, blocks, special
    tags and expression tags. -/
def inner (t : PNode) (h : Ok t) : Node :=
  match t, h with
  | .node n i j cs, h =>
    if n = NT.Text then
      -- sec-text-syntax: the raw value and the value DecodeCharacterReferences(raw, false)
      .text { raw := C.str i j, data := C.decoded false i j, span := ⟨i, j⟩ }
    else if n = NT.Comment then
      -- sec-comments-syntax: the text between `<!--` and `-->`
      .comment { data := C.str (i + 4) (j - 3), span := ⟨i, j⟩ }
    else if hn : n = NT.ExpressionTag then
      -- sec-expression-tag-syntax
      let e := need h [.ext .expression] (by subst hn; decide)
      .expressionTag { expr := C.jsOf .expression e.1, span := ⟨i, j⟩ }
    else if hn : n = NT.Element then
      let ⟨c, hm, _⟩ := need h (elementAlts.take 4) (by subst hn; decide)
      have := size_child (n := n) (i := i) (j := j) hm
      .element (element c (child_ok h hm))
    else if hn : n = NT.SpecialTag then
      let ⟨c, hm, _⟩ := need h specialTagAlts (by subst hn; decide)
      specialTag C c (child_ok h hm)
    else if hn : n = NT.Block then
      let ⟨c, hm, _⟩ := need h blockAlts (by subst hn; decide)
      have := size_child (n := n) (i := i) (j := j) hm
      block c (child_ok h hm)
    else emptyText i j
  | .ext _ i j, _ => emptyText i j
termination_by 8 * sizeOf t + 6
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- An element (sec-elements-syntax, sec-component-elements-syntax,
    sec-special-elements-syntax-grammar, sec-svelte-options-syntax). -/
def element (t : PNode) (h : Ok t) : Element :=
  match t, h with
  | .node n i j cs, h =>
    let hc : ∀ c ∈ cs, Ok c := fun c hm => child_ok h hm
    if hn : n = NT.SvelteOptionsElement then
      let st := need h [.nt NT.StartTag] (by subst hn; decide)
      let selfClosing := C.startsWith st.1.stop "/>"
      { form := .options, name := "svelte:options", nameSpan := ⟨i + 1, i + 15⟩,
        attributes := startTag C st.1 (hc st.1 st.2.1),
        children := content (.node n i j cs) h,
        ending := if selfClosing then .selfClosing else .endTag, span := ⟨i, j⟩ }
    else if hn : n = NT.SpecialElement then
      let ⟨k, hkm, _⟩ := need h specialAlts (by subst hn; decide)
      have := size_child (n := n) (i := i) (j := j) hkm
      match k, hc k hkm with
      | .node kn ki kj kcs, hk =>
        if hkn : kn ∈ [NT.SvelteHead, NT.SvelteWindow, NT.SvelteDocument, NT.SvelteBody,
            NT.SvelteElement, NT.SvelteBoundary, NT.SvelteComponent, NT.SvelteSelf,
            NT.SvelteFragment, NT.SpecialElementUnknown] then
          let ⟨tag, htm, _⟩ := need hk [.nt NT.SpecialElementTag] (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkn
            rcases hkn with h | h | h | h | h | h | h | h | h | h <;> (subst h; decide))
          have := size_child (n := kn) (i := ki) (j := kj) htm
          tagged tag (child_ok hk htm) (.special (specialKind kn))
        else emptyElement (.special .unknown) i j
      | .ext _ _ _, _ => emptyElement (.special .unknown) i j
    else if n = NT.ComponentElement then
      tagged (.node n i j cs) h .component
    else if hn : n = NT.RegularElementOmittedEnd then
      let nm := need h [.nt NT.ElementName] (by subst hn; decide)
      let st := need h [.nt NT.StartTag] (by subst hn; decide)
      { form := .regular, name := C.textOf nm.1, nameSpan := spanOf nm.1,
        attributes := startTag C st.1 (hc st.1 st.2.1),
        children := content (.node n i j cs) h, ending := .implicit, span := ⟨i, j⟩ }
    else
      -- `RegularElement` (sec-elements-syntax, sec-void-elements, sec-self-closing-tags,
      -- sec-raw-text-elements, sec-implicitly-closed-elements)
      tagged (.node n i j cs) h .regular
  | .ext _ i j, _ => emptyElement .regular i j
termination_by 8 * sizeOf t + 5
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- An element written `<` name start-tag (`/>` / `>` content end-tag), from the node whose
    children are its `ElementName`, its `StartTag` and its content: a regular element, a
    component or the tag of a special element (sec-elements-syntax, sec-component-elements-syntax, sec-special-elements-syntax-grammar). -/
def tagged (t : PNode) (h : Ok t) (form : ElementForm) : Element :=
  match t, h with
  | .node n i j cs, h =>
    let hc : ∀ c ∈ cs, Ok c := fun c hm => child_ok h hm
    match pick? [.nt NT.ElementName] cs, pick? [.nt NT.StartTag] cs with
    | some nm, some st =>
      let name := C.textOf nm.1
      let attributes := startTag C st.1 (hc st.1 st.2.1)
      let afterTag := st.1.stop
      if C.startsWith afterTag "/>" then
        { form, name, nameSpan := spanOf nm.1, attributes, children := [], ending := .selfClosing,
          span := ⟨i, j⟩ }
      else if form == .regular && isVoidName name then
        { form, name, nameSpan := spanOf nm.1, attributes, children := [], ending := .void,
          span := ⟨i, j⟩ }
      else if form == .regular && (name == "script" || name == "style") then
        -- markup.raw-text.content: a single text node with the raw text, not decoded
        let a := afterTag + 1
        let b := j - (name.length + 3)
        let raw := C.str a b
        { form, name, nameSpan := spanOf nm.1, attributes,
          children := [.text { raw, data := raw, span := ⟨a, b⟩ }],
          ending := .endTag, span := ⟨i, j⟩ }
      else
        let ending : ElementEnd :=
          if (pick? [.nt NT.EndTag, .nt NT.RegularElementTextareaEnd] cs).isSome then .endTag
          else if form == .regular then .implicit else .endTag
        { form, name, nameSpan := spanOf nm.1, attributes, children := content (.node n i j cs) h,
          ending, span := ⟨i, j⟩ }
    | _, _ => emptyElement form i j
  | .ext _ i j, _ => emptyElement form i j
termination_by 8 * sizeOf t + 4
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- The content of an element from the children of its node (sec-elements-syntax): the nodes of
    its `Fragment` or closable content, or the content of a `textarea`. -/
def content (t : PNode) (h : Ok t) : List Node :=
  match t, h with
  | .node n i j cs, h =>
    match pick? contentAlts cs with
    | some ⟨c, hm, _⟩ =>
      have := size_child (n := n) (i := i) (j := j) hm
      nodes c (child_ok h hm)
    | none =>
      match pick? [.nt NT.RegularElementTextareaContent] cs with
      | some ⟨c, hm, _⟩ => textareaContent C c (child_ok h hm)
      | none => []
  | .ext _ _ _, _ => []
termination_by 8 * sizeOf t + 3
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- A block (sec-blocks-syntax). -/
def block (t : PNode) (h : Ok t) : Node :=
  match t, h with
  | .node n i j cs, h =>
    let hc : ∀ c ∈ cs, Ok c := fun c hm => child_ok h hm
    if hn : n = NT.IfBlock then
      -- sec-if-block-syntax: the branches (test, fragment), then the else fragment
      let e := need h [.ext .expression] (by subst hn; decide)
      let ⟨f, hfm, _⟩ := need h [.nt NT.Fragment] (by subst hn; decide)
      have := size_child (n := n) (i := i) (j := j) hfm
      let first : IfBranch := { test := C.jsOf .expression e.1, body := nodes f (hc f hfm),
                                span := ⟨i, f.stop⟩ }
      match pick? [.nt NT.IfBlockAlternate] cs with
      | some ⟨a, hm, _⟩ =>
        have := size_child (n := n) (i := i) (j := j) hm
        let r := ifAlternate a (hc a hm)
        .ifBlock { branches := first :: r.1, alternate := r.2, span := ⟨i, j⟩ }
      | none => .ifBlock { branches := [first], alternate := none, span := ⟨i, j⟩ }
    else if hn : n = NT.EachBlock then
      -- sec-each-block-syntax
      let e := need h [.ext .eachBlockExpression] (by subst hn; decide)
      let ⟨f, hfm, _⟩ := need h [.nt NT.Fragment] (by subst hn; decide)
      have := size_child (n := n) (i := i) (j := j) hfm
      let context := (pick? [.nt NT.EachBlockContext] cs).bind fun c =>
        (pick? [.ext .pattern] c.1.children).map (C.jsOf .pattern ·.1)
      let index := (pick? [.nt NT.EachBlockIndex] cs).bind fun c =>
        (pick? [.nt NT.Identifier] c.1.children).map (C.identOf ·.1)
      let key := (pick? [.nt NT.EachBlockKey] cs).bind fun c =>
        (pick? [.ext .expression] c.1.children).map (C.jsOf .expression ·.1)
      let fallback := match pick? [.nt NT.EachBlockElse] cs with
        | some ⟨c, hm, _⟩ =>
          have := size_child (n := n) (i := i) (j := j) hm
          some (elseFragment c (hc c hm))
        | none => none
      -- the match of `@EachBlockExpression` ends where `as` begins, after white space
      -- (sec-externaleachblockexpression step 3); the collection expression does not (`jsOf`)
      .eachBlock { expression := C.jsOf .expression e.1, context, index, key,
                   body := nodes f (hc f hfm), fallback, span := ⟨i, j⟩ }
    else if hn : n = NT.KeyBlock then
      -- sec-key-block-syntax
      let e := need h [.ext .expression] (by subst hn; decide)
      let ⟨f, hfm, _⟩ := need h [.nt NT.Fragment] (by subst hn; decide)
      have := size_child (n := n) (i := i) (j := j) hfm
      .keyBlock { expression := C.jsOf .expression e.1, body := nodes f (hc f hfm), span := ⟨i, j⟩ }
    else if hn : n = NT.SnippetBlock then
      -- sec-snippet-block-syntax: the name, the type parameters (the text between `<` and the
      -- matching `>`), the parameter list without them, the body
      let nm := need h [.nt NT.Identifier] (by subst hn; decide)
      let p := need h [.ext .snippetParameters] (by subst hn; decide)
      let ⟨f, hfm, _⟩ := need h [.nt NT.Fragment] (by subst hn; decide)
      have := size_child (n := n) (i := i) (j := j) hfm
      let a := p.1.start
      let b := p.1.stop
      let tp : Option String × Nat :=
        if C.at? a == some 60 then
          let close := angleClose C.S a
          (some (C.str (a + 1) close), C.skipWs (close + 1))
        else (none, a)
      .snippetBlock { name := C.identOf nm.1, typeParameters := tp.1, parameters := C.js .parameters tp.2 b,
                      body := nodes f (hc f hfm), span := ⟨i, j⟩ }
    else if hn : n = NT.AwaitBlock then
      -- sec-await-block-syntax
      let e := need h [.ext .expression] (by subst hn; decide)
      let ⟨r, hrm, _⟩ := need h [.nt NT.AwaitBlockRest] (by subst hn; decide)
      have := size_child (n := n) (i := i) (j := j) hrm
      awaitRest (C.jsOf .expression e.1) i j r (hc r hrm)
    else emptyText i j
  | .ext _ i j, _ => emptyText i j
termination_by 8 * sizeOf t + 2
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- The fragment of an `{:else}` clause (`IfBlockElse`, `EachBlockElse`) (sec-if-block-syntax, sec-each-block-syntax). -/
def elseFragment (t : PNode) (h : Ok t) : List Node :=
  match t, h with
  | .node n i j cs, h =>
    match pick? [.nt NT.Fragment] cs with
    | some ⟨f, hm, _⟩ =>
      have := size_child (n := n) (i := i) (j := j) hm
      nodes f (child_ok h hm)
    | none => []
  | .ext _ _ _, _ => []
termination_by 8 * sizeOf t + 2
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- The branches and the else fragment of an `IfBlockAlternate` (sec-if-block-syntax). -/
def ifAlternate (t : PNode) (h : Ok t) : List IfBranch × Option (List Node) :=
  match t, h with
  | .node n i j cs, h =>
    if hn : n = NT.IfBlockAlternate then
      let ⟨c, hcm, _⟩ := need h [.nt NT.IfBlockElseIf, .nt NT.IfBlockElse] (by subst hn; decide)
      have := size_child (n := n) (i := i) (j := j) hcm
      match c, child_ok h hcm with
      | .node m a b ccs, hc =>
        if hm : m = NT.IfBlockElseIf then
          let e := need hc [.ext .expression] (by subst hm; decide)
          let ⟨f, hfm, _⟩ := need hc [.nt NT.Fragment] (by subst hm; decide)
          have := Nat.lt_trans (size_child (n := m) (i := a) (j := b) hfm)
            (size_child (n := n) (i := i) (j := j) hcm)
          let br : IfBranch := { test := C.jsOf .expression e.1,
                                 body := nodes f (child_ok hc hfm), span := ⟨a, f.stop⟩ }
          match pick? [.nt NT.IfBlockAlternate] ccs with
          | some ⟨x, hx, _⟩ =>
            have := Nat.lt_trans (size_child (n := m) (i := a) (j := b) hx)
              (size_child (n := n) (i := i) (j := j) hcm)
            let r := ifAlternate x (child_ok hc hx)
            (br :: r.1, r.2)
          | none => ([br], none)
        else ([], some (elseFragment (.node m a b ccs) hc))
      | .ext _ _ _, _ => ([], none)
    else ([], none)
  | .ext _ _ _, _ => ([], none)
termination_by 8 * sizeOf t + 3
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- The rest of an await block (`AwaitBlockRest`, sec-await-block-syntax): which alternative
    matched is read from the source text (`then`, `catch` or `}`). -/
def awaitRest (expr : Js) (i j : Nat) (t : PNode) (h : Ok t) : Node :=
  match t, h with
  | .node n a b cs, h =>
    if hn : n = NT.AwaitBlockRest then
      let hc : ∀ c ∈ cs, Ok c := fun c hm => child_ok h hm
      let ⟨f, hfm, _⟩ := need h [.nt NT.Fragment] (by subst hn; decide)
      have := size_child (n := n) (i := a) (j := b) hfm
      let body := nodes f (hc f hfm)
      let inlinePattern := (pick? [.nt NT.AwaitBlockInlineValue] cs).bind fun v =>
        (pick? [.ext .pattern] v.1.children).map (C.jsOf .pattern ·.1)
      let thenC := match pick? [.nt NT.AwaitBlockThen] cs with
        | some ⟨c, hm, _⟩ =>
          have := size_child (n := n) (i := a) (j := b) hm
          some (awaitClause c (hc c hm))
        | none => none
      let catchC := match pick? [.nt NT.AwaitBlockCatch] cs with
        | some ⟨c, hm, _⟩ =>
          have := size_child (n := n) (i := a) (j := b) hm
          some (awaitClause c (hc c hm))
        | none => none
      let opening : AwaitClause := { pattern := inlinePattern, body, inOpeningTag := true,
                                     span := ⟨a, f.stop⟩ }
      if C.startsWith a "then" then
        .awaitBlock { expression := expr, pending := none, thenClause := some opening,
                      catchClause := catchC, span := ⟨i, j⟩ }
      else if C.startsWith a "catch" then
        .awaitBlock { expression := expr, pending := none, thenClause := thenC,
                      catchClause := some opening, span := ⟨i, j⟩ }
      else
        .awaitBlock { expression := expr, pending := some body, thenClause := thenC,
                      catchClause := catchC, span := ⟨i, j⟩ }
    else emptyText i j
  | .ext _ _ _, _ => emptyText i j
termination_by 8 * sizeOf t + 2
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

/-- A `{:then}` or `{:catch}` clause (sec-await-block-syntax). -/
def awaitClause (t : PNode) (h : Ok t) : AwaitClause :=
  match t, h with
  | .node n a b cs, h =>
    let pattern := (pick? [.nt NT.AwaitBlockClauseValue] cs).bind fun v =>
      (pick? [.ext .pattern] v.1.children).map (C.jsOf .pattern ·.1)
    match pick? [.nt NT.Fragment] cs with
    | some ⟨f, hm, _⟩ =>
      have := size_child (n := n) (i := a) (j := b) hm
      { pattern, body := nodes f (child_ok h hm), inOpeningTag := false, span := ⟨a, b⟩ }
    | none => { pattern, body := [], inOpeningTag := false, span := ⟨a, b⟩ }
  | .ext _ a b, _ => { pattern := none, body := [], inOpeningTag := false, span := ⟨a, b⟩ }
termination_by 8 * sizeOf t + 2
decreasing_by all_goals (simp_wf; (try simp only [PNode.node.sizeOf_spec, sizeOf_nat] at *); (try omega))

end

/-- A top-level `script` element (sec-script-element): its static attributes, its content (the
    `@Program` match) and the top-level statements of the content, from the syntax oracle. -/
def script (t : PNode) (h : Ok t) : Script :=
  match t, h with
  | .node n i j cs, h =>
    let attributes := (picks [.nt NT.ComponentStaticAttribute] cs).filterMap fun c =>
      staticAttr C c.1 (child_ok h c.2.1)
    if hn : n = NT.ScriptElement then
      let p := need h [.ext .program] (by subst hn; decide)
      let content := C.jsOf .program p.1
      { span := ⟨i, j⟩, attributes, content, body := C.topLevel content }
    else { span := ⟨i, j⟩, attributes, content := C.js .program i i, body := [] }
  | .ext _ i j, _ => { span := ⟨i, j⟩, attributes := [], content := C.js .program i i, body := [] }

/-- A top-level `style` element (sec-style-element): its static attributes and the span of its
    content (the `Css` match). The structure of the style sheet (sec-style-sheet-abstract-syntax)
    is not constructed (sec-annex-d-syntax-simplifications): `sheet` has no children. -/
def style (t : PNode) (h : Ok t) : Style :=
  match t, h with
  | .node n i j cs, h =>
    let attributes := (picks [.nt NT.ComponentStaticAttribute] cs).filterMap fun c =>
      staticAttr C c.1 (child_ok h c.2.1)
    if hn : n = NT.StyleElement then
      let css := need h [.nt NT.Css] (by subst hn; decide)
      { span := ⟨i, j⟩, attributes, content := spanOf css.1,
        sheet := { children := [], span := spanOf css.1 } }
    else { span := ⟨i, j⟩, attributes, content := ⟨i, i⟩, sheet := { children := [], span := ⟨i, i⟩ } }
  | .ext _ i j, _ =>
    { span := ⟨i, j⟩, attributes := [], content := ⟨i, i⟩, sheet := { children := [], span := ⟨i, i⟩ } }

/-- Whether a node is a `<svelte:options>` element (sec-svelte-options-syntax). -/
def isOptions : Node → Bool
  | .element e => e.form == .options
  | _ => false

/-- The abstract syntax of a component (sec-component-syntax, sec-component-structure) from the
    node of the goal symbol `Component`: its top-level `script` and `style` elements and
    `<svelte:options>` elements in source order, and its template, the other `Node` matches in
    source order (sec-scriptelementcontext). -/
def component (t : PNode) (h : Ok t) : Component :=
  match t, h with
  | .node _ _ _ cs, h =>
    let items := picks [.nt NT.ScriptElement, .nt NT.StyleElement, .nt NT.Node] cs
    let scripts := items.filterMap fun c =>
      if c.1.label = .nt NT.ScriptElement then some (script C c.1 (child_ok h c.2.1)) else none
    let styles := items.filterMap fun c =>
      if c.1.label = .nt NT.StyleElement then some (style C c.1 (child_ok h c.2.1)) else none
    let ns := items.filterMap fun c =>
      if c.1.label = .nt NT.Node then some (node C c.1 (child_ok h c.2.1)) else none
    { source := C.str 0 C.S.size, ts := C.ts, scripts, styles,
      options := ns.filterMap fun | .element e => if e.form == .options then some e else none
                                  | _ => none,
      fragment := ns.filter (!isOptions ·) }
  | .ext _ _ _, _ =>
    { source := C.str 0 C.S.size, ts := C.ts, scripts := [], styles := [], options := [], fragment := [] }

end

/-! ## The construction -/

/-- The construction of the abstract syntax from the forest of a match of `Component`
    (sec-grammar-notation-goal, sec-grammar-notation-abstract-syntax): `none` when the forest is
    not a single complete tree, which never happens for a match of the grammar
    (`BuildFacts.construct_total`). -/
def build (C : Ctx) (ts : Forest) : Option Component :=
  match ts with
  | [t] => if h : complete reqs t = true then some (component C t h) else none
  | _ => none

/-- The forest of a result of the interpreter that matched `len` code points (sec-grammar-notation-goal). -/
def forestOf (len : Nat) : Option ResT → Option Forest
  | some (some (j, _, ts)) => if j = len then some ts else none
  | _ => none

/-- The parse forest of the whole source text, if the grammar matches it
    (sec-grammar-notation-goal): Match(`Component`, 0, ∅) with the interpreter and the fuel
    `Generated.fuel`. -/
def parseForest (S : Array Nat) (X : Ext) : Option Forest :=
  forestOf S.size (interp grammar S X (fuel S.size) (.ref goal) 0 [])

/-- **The abstract syntax of a component** (sec-grammar-notation-goal,
    sec-grammar-notation-abstract-syntax): the parse tree of the whole source text [[Source]] with
    the answers `X` of the external nonterminals, and the construction. `none` exactly when the
    source text is not matched by the grammar (`BuildFacts.construct_iff`). -/
def construct (C : Ctx) (X : Ext) : Option Component :=
  (parseForest C.S X).bind (build C)

end SvelteSyntax.Build
