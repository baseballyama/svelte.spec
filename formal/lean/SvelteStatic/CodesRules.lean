/-
  Annex D.5 (SvelteStatic): the rules of the compile codes that `check` does not decide (`XCode`):
  the compile options (sec-compile-options), the `customElement` and `customRenderer` attributes
  of `<svelte:options>`, the structure of the component, the HTML structure rules
  (sec-html-structure), the attribute and element warnings of chapter 02, binding names and
  targets (sec-bind-targets), the template tags of chapter 10, custom renderer components
  (sec-custom-renderer-static-semantics), `rune_invalid_usage`, TypeScript
  (sec-typescript-early-errors), bidirectional control characters and the words of
  `svelte-ignore` comments. The style sheet rules are in SvelteStatic/CodesCss.lean. Each rule
  cites its requirements; its condition transcribes theirs. See spec/93-annex-d-formal/05-static.md
  (sec-annex-d-static-codes).
-/
import SvelteStatic.CodesCss

namespace SvelteStatic

open SvelteCore

/-! ## The compile options (sec-validatecompileoptions) -/

namespace Options

/-- The accepted values of an option of the table of sec-compile-options-list. -/
inductive Accept where
  | bool
  | string
  | strings (l : List String)
  | function
  | boolOrFunction
  | any
  | css
  | generate
  | customRenderer
  | componentApi
  | experimental
  | compatibility
deriving Repr, BEq, DecidableEq, Inhabited

/-- The rows of the table of sec-compile-options-list for a component compilation, in the order
    of the table. -/
def topRows : List (String × Accept) :=
  [("filename", .string), ("rootDir", .string), ("dev", .bool), ("generate", .generate),
   ("warningFilter", .function), ("experimental", .experimental), ("runes", .any),
   ("namespace", .strings ["html", "svg", "mathml"]), ("css", .css),
   ("customElement", .boolOrFunction), ("preserveComments", .bool), ("preserveWhitespace", .bool),
   ("fragments", .strings ["html", "tree"]), ("discloseVersion", .bool),
   ("compatibility", .compatibility), ("accessors", .bool), ("immutable", .bool), ("hmr", .bool),
   ("name", .string), ("cssHash", .function), ("cssOutputFilename", .string),
   ("outputFilename", .string), ("modernAst", .bool), ("sourcemap", .any)]

/-- The nested rows of `experimental` (sec-compile-options-list). -/
def experimentalRows : List (String × Accept) := [("async", .bool), ("customRenderer", .customRenderer)]

/-- The nested rows of `compatibility` (sec-compile-options-list). -/
def compatibilityRows : List (String × Accept) := [("componentApi", .componentApi)]

/-- The removed option names that are errors (options.compile.removed). -/
def removedErrors : List String := ["legacy", "format", "tag", "sveltePath", "errorMode", "varsReport"]

/-- The removed option names that are ignored with a warning (options.compile.removed-warning). -/
def removedWarnings : List (String × XCode) :=
  [("loopGuardTimeout", .options_removed_loop_guard_timeout),
   ("enableSourcemap", .options_removed_enable_sourcemap),
   ("hydratable", .options_removed_hydratable)]

/-- The names of the properties of %Object.prototype%: whether step 2.a of
    ValidateCompileOptions rejects them is implementation-defined (Annex E); the model accepts
    them, as the reference implementation does. -/
def prototypeNames : List String :=
  ["constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable", "toLocaleString",
   "toString", "valueOf", "__proto__", "__defineGetter__", "__defineSetter__", "__lookupGetter__",
   "__lookupSetter__"]

/-- Whether a String is a relative path (options.compile.custom-renderer-value). -/
def isRelativePath (s : String) : Bool :=
  s.startsWith "./" || s.startsWith "../" || s.startsWith ".\\" || s.startsWith "..\\" ||
  s == "." || s == ".."

/-- Whether `v` is an accepted value of an option without nested options (step 3.h of
    ValidateCompileOptions, options.compile.invalid-value, options.compile.custom-renderer-value);
    a function option accepts every function (its result is validated when it is called). -/
def accepts : Accept → OptValue → Bool
  | .bool, .bool _ => true
  | .string, .string _ => true
  | .strings l, .string s => l.contains s
  | .function, .function _ => true
  | .boolOrFunction, .bool _ | .boolOrFunction, .function _ => true
  | .any, _ => true
  | .css, _ => true
  | .generate, .string s => ["client", "server", "dom", "ssr"].contains s
  | .generate, .bool false => true
  | .customRenderer, .bool true => true
  | .customRenderer, .string s => !isRelativePath s
  | .customRenderer, .function _ => true
  | .componentApi, .number t => t == "4" || t == "5"
  | _, _ => false

/-- ValidateCompileOptions(options, rows) for a level without nested options (sec-validatecompileoptions):
    the first error, or the warnings of step 3.d. -/
def validateFlat (rows : List (String × Accept)) (o : OptValue) : Except XCode (List AnyCode) :=
  match o with
  | .object ps =>
    if ps.any (fun p => !(rows.any (·.1 == p.key)) && !prototypeNames.contains p.key) then
      .error .options_unrecognised
    else if rows.any (fun (k, a) => (o.get k).isDefined && !accepts a (o.get k)) then
      .error .options_invalid_value
    else .ok []
  | _ => .error .options_invalid_value

/-- The check of one option of the top level (steps 3.e-3.h): nested options are validated by
    `validateFlat` with their rows. -/
def checkValue (a : Accept) (v : OptValue) : Except XCode (List AnyCode) :=
  if !v.isDefined then .ok []
  else match a with
    | .experimental => validateFlat experimentalRows v
    | .compatibility => validateFlat compatibilityRows v
    | _ => if accepts a v then .ok [] else .error .options_invalid_value

/-- The warnings of the compile options that are not steps of ValidateCompileOptions:
    options.compile.deprecated-warning (`accessors`, `immutable` present) and
    `options_renamed_ssr_dom` (`generate` is `"dom"` or `"ssr"`, sec-compile-options-warnings). -/
def otherWarnings (o : OptValue) : List AnyCode :=
  (if (o.get "accessors").isDefined then [AnyCode.base .options_deprecated_accessors] else []) ++
  (if (o.get "immutable").isDefined then [AnyCode.base .options_deprecated_immutable] else []) ++
  (if o.get "generate" == .string "dom" || o.get "generate" == .string "ssr" then
    [AnyCode.ext .options_renamed_ssr_dom] else [])

/-- ValidateCompileOptions(options, the component schema) (sec-validatecompileoptions): step 1,
    step 2 (`options_unrecognised` for a name that is neither an option of the table, nor a
    removed option name, nor a name of %Object.prototype%), and step 3 over the rows of the table
    in order and then over the removed option names (`options_removed`, and the warnings of
    options.compile.removed-warning); the result is the first error, or the warnings. -/
def validate (o : OptValue) : Except XCode (List AnyCode) :=
  match o with
  | .object ps =>
    if ps.any (fun p => !(topRows.any (·.1 == p.key)) && !removedErrors.contains p.key &&
        !(removedWarnings.any (·.1 == p.key)) && !prototypeNames.contains p.key) then
      .error .options_unrecognised
    else do
      let ws ← topRows.foldlM (fun acc (k, a) => do
        let w ← checkValue a (o.get k)
        pure (acc ++ w)) []
      if removedErrors.any (fun k => (o.get k).isDefined) then .error .options_removed
      let rw := removedWarnings.filterMap (fun (k, c) =>
        if (o.get k).isDefined then some (AnyCode.ext c) else none)
      pure (ws ++ rw ++ otherWarnings o)
  | _ => .error .options_invalid_value

/-- EvaluateFunctionOption(v, accepted, filename) (sec-evaluatefunctionoption): the value, or the
    result of the function (the oracle's answer), if it is accepted. -/
def evaluateFunction (v : OptValue) (accepted : List OptValue) : Option OptValue :=
  let r := match v with
    | .function res => res
    | _ => v
  if accepted.contains r then some r else none

end Options

/-! ## The extended context -/

/-- Everything the rules of `checkCodes` read: the context of `check` (`Ctx`), the third syntax
    oracle and the compile options object (with the options that the harness sets, `filename`,
    `generate` and `dev`). -/
structure XCtx where
  x : Ctx
  jc : JsCodes
  co : OptValue

namespace XCtx

variable (y : XCtx)

/-- A warning, unless its code is ignored (markup.ignore.suppress). -/
def warn (ign : List String) (code : XCode) (sp : Span) : List XDiagnostic :=
  if ign.contains code.name then [] else [xdiag code sp]

/-- The plain attributes of a start tag (sec-attributes-syntax). -/
def plainAttrs (e : Element) : List Attribute :=
  e.attributes.filterMap (fun | .attribute a => some a | _ => none)

/-- The attribute of `<svelte:options>` named `n`, if any. -/
def optionsAttr (n : String) : Option Attribute :=
  y.x.c.options.head?.bind (fun e => (plainAttrs e).find? (·.name == n))

/-- Whether a value is static text: a value without expression chunks (sec-bind-targets-early-errors;
    a boolean attribute is not static text, its value is true). -/
def isStaticText : AttrValue → Bool
  | .chunks _ cs => cs.all (fun | .text .. => true | _ => false)
  | _ => false

/-! ### Compile options and `<svelte:options>` -/

/-- options.compile.unrecognised, options.compile.invalid-value, options.compile.removed,
    options.compile.removed-warning, options.compile.deprecated-warning (ValidateCompileOptions,
    sec-validatecompileoptions), and the errors of ResolveComponentOptions
    (sec-resolvecomponentoptions): options.compile.css-value and options.compile.css-function
    (only without a `css` attribute, options.compile.css-unused),
    options.compile.custom-element-function, and options.compile.custom-renderer-function (only
    without a `customRenderer` attribute). -/
def checkCompileOptions : List XDiagnostic :=
  match Options.validate y.co with
  | .error c => [xdiag c noSpan]
  | .ok ws =>
    let css := if (y.optionsAttr "css").isSome then [] else
      let v := match y.co.get "css" with | .undefined => .string "external" | v => v
      if (Options.evaluateFunction v [.string "external", .string "injected"]).isSome then []
      else [xdiag .options_invalid_value noSpan]
    let ce :=
      let v := match y.co.get "customElement" with | .undefined => .bool false | v => v
      if (Options.evaluateFunction v [.bool true, .bool false]).isSome then []
      else [xdiag .options_invalid_value noSpan]
    let cr := if (y.optionsAttr "customRenderer").isSome then [] else
      match (y.co.get "experimental").get "customRenderer" with
      | .function r => match r with
        | .string _ | .null => []
        | _ => [xdiag .options_invalid_value noSpan]
      | _ => []
    ws.map (fun c => ⟨c, noSpan⟩) ++ css ++ ce ++ cr

/-- The result of the `customElement` compile option, ceOption of step 6 of
    ResolveComponentOptions (sec-resolvecomponentoptions), when it is a Boolean. -/
def ceOption : Option Bool :=
  let v := match y.co.get "customElement" with | .undefined => .bool false | v => v
  match Options.evaluateFunction v [.bool true, .bool false] with
  | some (.bool b) => some b
  | _ => none

/-- The reserved custom element names (step 4 of sec-validatecustomelementtagname). -/
def reservedTagNames : List String :=
  ["annotation-xml", "color-profile", "font-face", "font-face-src", "font-face-uri",
   "font-face-format", "font-face-name", "missing-glyph"]

/-- The code points of the class `C` of TagNameRegExp (sec-validatecustomelementtagname). -/
def isTagNameChar (c : Char) : Bool :=
  let n := c.toNat
  ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '_' || c == '.' || c == '-' ||
  n == 0xB7 || (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x37D) ||
  (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) || (0x203F ≤ n && n ≤ 0x2040) ||
  (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
  (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- Whether a String is matched in full by TagNameRegExp `^[a-z]C*-C*$`
    (sec-validatecustomelementtagname). -/
def matchesTagName (s : String) : Bool :=
  match s.toList with
  | c :: cs => ('a' ≤ c && c ≤ 'z') && cs.all isTagNameChar && cs.contains '-'
  | [] => false

/-- ValidateCustomElementTagName(tag) (sec-validatecustomelementtagname); `none` for a tag that is
    not a String. -/
def validateTagName : Option String → Option XCode
  | none => some .svelte_options_invalid_tagname
  | some s =>
    if s.isEmpty then none
    else if !matchesTagName s then some .svelte_options_invalid_tagname
    else if reservedTagNames.contains s then some .svelte_options_reserved_tagname
    else none

/-- The value of a property of an object literal for ReadCustomElementOption
    (sec-readcustomelementoption): its value for `name: value`, and the shorthand identifier or
    the function for the other forms. -/
def propValueShape (p : JsProperty) : ExprShape := y.x.syn.shape p.value

/-- Whether a property definition has a non-computed identifier key and is of the form
    `name: value`, a method (with getters and setters) or a shorthand (step 7 of
    sec-readcustomelementoption). -/
def plainProp (p : JsProperty) : Bool :=
  p.form != .spread && (match p.key with | .name _ => true | _ => false)

/-- The property of an object literal with the identifier key `k` (the properties named
    `tag`, `shadow`, `props` and `extend` of sec-readcustomelementoption). -/
def propNamed (ps : List JsProperty) (k : String) : Option JsProperty :=
  ps.find? (fun p => p.form != .spread && p.key == .name k)

/-- Step 10.b of ReadCustomElementOption: whether one property of a `props` entry is valid. -/
def validPropOption (q : JsProperty) : Bool :=
  match q.key, y.propValueShape q with
  | .name "type", .literal (.string s) => ["String", "Number", "Boolean", "Array", "Object"].contains s
  | .name "reflect", .literal (.boolean _) => true
  | .name "attribute", .literal (.string _) => true
  | _, _ => false

/-- ReadCustomElementOption(attribute) (sec-readcustomelementoption): the first error, or the
    configuration (the properties of the object literal; `none` for a text value and for `null`).
    options.ce.boolean, options.ce.non-object, options.ce.object-shape, options.ce.null,
    options.ce.tagname, options.ce.tagname-text-with-expression, options.ce.reserved,
    options.ce.props, options.ce.shadow, options.ce.empty-tag, options.ce.valid-object. -/
def readCustomElement (a : Attribute) : Except XCode (Option (List JsProperty)) :=
  match a.value with
  | .boolean => .error .svelte_options_invalid_customelement
  | v =>
    match v.chunkList.head? with
    | none => .ok none
    | some (.text ..) =>
      let tag := match y.x.staticOptionValue v with
        | .str s => some s
        | _ => none
      match validateTagName tag with
      | some c => .error c
      | none => .ok none
    | some (.expression e _) =>
      match y.x.syn.bareShape e with
      | .literal .null => .ok none
      | .object ps =>
        if !ps.all plainProp then .error .svelte_options_invalid_customelement else
        let tagErr := match propNamed ps "tag" with
          | some p => match y.propValueShape p with
            | .literal (.string s) => validateTagName (some s)
            | _ => some .svelte_options_invalid_tagname
          | none => none
        match tagErr with
        | some c => .error c
        | none =>
        let propsOk := match propNamed ps "props" with
          | some p => match y.propValueShape p with
            | .object entries => entries.all (fun q =>
                plainProp q && match y.propValueShape q with
                  | .object qs => qs.all (fun r => plainProp r && y.validPropOption r)
                  | _ => false)
            | _ => false
          | none => true
        if !propsOk then .error .svelte_options_invalid_customelement_props else
        let shadowOk := match propNamed ps "shadow" with
          | some p => match y.propValueShape p with
            | .literal (.string "open") | .literal (.string "none") | .object _ => true
            | _ => false
          | none => true
        if !shadowOk then .error .svelte_options_invalid_customelement_shadow else
        .ok (some ps)
      | _ => .error .svelte_options_invalid_customelement

/-- The customElement options of the component: the configuration of its `customElement`
    attribute (step 5 of sec-resolvecomponentoptions), if it is present and valid. -/
def ceConfig : Option (List JsProperty) :=
  match y.optionsAttr "customElement" with
  | some a => match y.readCustomElement a with
    | .ok cfg => cfg
    | .error _ => none
  | none => none

/-- isCustomElement of step 7 of ResolveComponentOptions (sec-resolvecomponentoptions): the
    customElement options are present (a valid `customElement` attribute whose value is not `null`,
    a tag name or an object, ce.compile.null) or ceOption is true. -/
def isCustomElement : Bool :=
  (match y.optionsAttr "customElement" with
    | some a => match a.value.chunkList.head? with
      | some (.expression e _) => y.x.syn.bareShape e != .literal .null
      | _ => true
    | none => false) || y.ceOption == some true

/-- Whether the component is a custom renderer component: ComponentRendererModule
    (sec-componentrenderermodule) returns a String. -/
def isCustomRenderer : Bool :=
  let option := (y.co.get "experimental").get "customRenderer"
  if !option.isDefined then false else
  match y.optionsAttr "customRenderer" with
  | some a => match y.x.staticOptionValue a.value with
    | .str _ => true
    | _ => false
  | none => match option with
    | .string _ => true
    | .function (.string _) => true
    | _ => false

/-- The errors and warnings of the `customElement` and `customRenderer` attributes of
    `<svelte:options>`: ReadCustomElementOption (sec-svelte-options-custom-element),
    options.element.missing-custom-element and options.element.custom-renderer-disabled. -/
def checkOptionsAttributes : List XDiagnostic :=
  (match y.optionsAttr "customElement" with
   | some a => match y.readCustomElement a with
     | .error c => [xdiag c a.span]
     | .ok _ => if y.ceOption == some false then [xdiag .options_missing_custom_element a.span] else []
   | none => []) ++
  (match y.optionsAttr "customRenderer" with
   | some a => if ((y.co.get "experimental").get "customRenderer").truthy then []
     else [xdiag .svelte_options_customrenderer_disabled a.span]
   | none => [])

/-- props.warn.custom-element: when the component is a custom element whose customElement options
    have no `props` property, the warning `custom_element_props_identifier` for a props
    declaration in the identifier form or in the pattern form with a rest property. -/
def checkCustomElementProps : List XDiagnostic :=
  if !(y.isCustomElement && (y.ceConfig.elim true (fun ps => (propNamed ps "props").isNone))) then []
  else
  y.x.instItems.flatMap (fun
    | .variableDecl _ ds _ _ => ds.flatMap (fun d =>
      if !(d.init.any (fun i => getRuneName y.x.syn (instanceScopeEnv y.x.st y.x.c) i == some .props))
      then [] else
      match y.x.syn.shape d.pattern with
      | .identifier _ => [xdiag .custom_element_props_identifier d.pattern.span]
      | .object ps => if ps.any (·.form == .spread) then
          [xdiag .custom_element_props_identifier d.pattern.span] else []
      | _ => [])
    | _ => [])

/-! ### The structure of the component (sec-component-structure-early-errors) -/

/-- source.script.duplicate, source.script.module-value, source.script.context-value,
    source.script.reserved-attribute and source.style.duplicate. -/
def checkStructure : List XDiagnostic :=
  let inst := y.x.c.scripts.filter (!scriptIsModule ·)
  let mods := y.x.c.scripts.filter scriptIsModule
  (inst.drop 1 ++ mods.drop 1).map (fun s => xdiag .script_duplicate s.span) ++
  y.x.c.scripts.flatMap (fun s => s.attributes.flatMap (fun a =>
    (if a.name == "module" && a.value.isSome then [xdiag .script_invalid_attribute_value a.span] else []) ++
    (if a.name == "context" && a.value != some "module" then [xdiag .script_invalid_context a.span] else []) ++
    (if ["server", "client", "worker", "test", "default"].contains a.name then
      [xdiag .script_reserved_attribute a.span] else []))) ++
  (y.x.c.styles.drop 1).map (fun s => xdiag .style_duplicate s.span)

/-! ### HTML structure (sec-html-structure) -/

/-- Whether an enclosing construct ends the walk to the nearest enclosing regular element:
    a component, `svelte:component`, `svelte:self`, `svelte:element`, `svelte:fragment` or a
    snippet block (sec-content-restrictions, html.placement.boundary). -/
def endsWalk : Anc → Bool
  | .element .component _ _ | .element (.special .component) _ _ | .element (.special .self) _ _
  | .element (.special .element) _ _ | .element (.special .fragment) _ _ | .block .snippet => true
  | _ => false

/-- The enclosing regular elements of a fragment, from the nearest outwards, up to the first
    construct that ends the walk, each with whether an `if`, `each`, `await` or `key` block lies
    between the fragment and it (sec-content-restrictions). -/
def enclosingRegulars : List Anc → Bool → List (String × Bool)
  | [], _ => []
  | a :: rest, b =>
    if endsWalk a then [] else
    match a with
    | .element .regular n _ =>
      -- a slot element (ClassifyElement step 4, sec-classifyelement) is not a regular element
      if n == "slot" && !(Ctx.enclosing rest).1
      then enclosingRegulars rest b
      else (n, b) :: enclosingRegulars rest b
    | .block _ => enclosingRegulars rest true
    | _ => enclosingRegulars rest b

/-- The placement diagnostic of an element whose offending element is behind a block or not:
    the warning `node_invalid_placement_ssr` or the error `node_invalid_placement`
    (html.placement.block-warning). -/
def placementDiag (ign : List String) (blocked : Bool) (sp : Span) : List XDiagnostic :=
  if blocked then warn ign .node_invalid_placement_ssr sp else [xdiag .node_invalid_placement sp]

/-- html.placement.parent and html.placement.ancestor (with html.placement.block-warning,
    html.placement.custom-elements, html.placement.template, html.placement.top-level and
    html.placement.boundary) for a regular element named `c` in a fragment with the enclosing
    constructs `anc`. -/
def elementPlacement (ign : List String) (anc : List Anc) (c : String) (sp : Span) :
    List XDiagnostic :=
  match enclosingRegulars anc false with
  | [] => []
  | (p, bp) :: rest =>
    (if isValidChild c p then [] else placementDiag ign bp sp) ++
    (rest.zipIdx.flatMap (fun ((_, ba), i) =>
      if isValidDescendant c (p :: (rest.take (i + 1)).map (·.1)) then []
      else placementDiag ign ba sp))

/-- Whether a text value contains a code point other than U+0020, U+0009, U+000D, U+000A
    (html.text-placement). -/
def significantText (s : String) : Bool :=
  s.toList.any (fun ch => !(ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n'))

/-- The names of html.text-placement. -/
def textParents : List String :=
  ["table", "tbody", "thead", "tfoot", "tr", "colgroup", "head", "html", "frameset"]

/-- html.text-placement: a text node with a significant code point, or an expression tag, in a
    fragment whose nearest enclosing regular element is one of `textParents`. -/
def textPlacement (anc : List Anc) (sp : Span) : List XDiagnostic :=
  match enclosingRegulars anc false with
  | (p, _) :: _ => if textParents.contains p then [xdiag .node_invalid_placement sp] else []
  | [] => []

/-- The diagnostics of html.placement.parent, html.placement.ancestor and html.text-placement for
    the nodes of every fragment of the template. -/
def checkPlacement : List XDiagnostic :=
  y.x.visits.flatMap (fun v => v.nodes.zipIdx.flatMap (fun (n, i) =>
    match n with
    | .element e =>
      if e.form == .regular && !Ctx.isSlotElement v.ancestors e then
        elementPlacement (y.x.nodeIgnores v i) v.ancestors e.name e.span
      else []
    | .text t => if significantText t.data then textPlacement v.ancestors t.span else []
    | .expressionTag t => textPlacement v.ancestors t.span
    | _ => []))

/-- The name of the end tag that starts at the code point offset `i` of the source text (the end
    tag `</n>` that closes an element implicitly ends its content, sec-closed-by-end-tag). -/
def endTagName (src : String) (i : Nat) : String :=
  let cs := src.toList.drop i
  if cs.take 2 == ['<', '/'] then
    String.ofList ((cs.drop 2).takeWhile (fun ch => !(isJsWhitespace ch || ch == '>')))
  else ""

/-- The fragments of a node, in source order (sec-fragments-syntax). -/
def childFragments : Node → List (List Node)
  | .element e => [e.children]
  | .ifBlock b => b.branches.map (·.body) ++ b.alternate.toList
  | .eachBlock b => [b.body] ++ b.fallback.toList
  | .awaitBlock b => b.pending.toList ++ (b.thenClause.toList.map (·.body)) ++
      (b.catchClause.toList.map (·.body))
  | .keyBlock b => [b.body]
  | .snippetBlock b => [b.body]
  | _ => []

/-- A fragment of a node is smaller than the node. -/
theorem childFragments_size {n : Node} {f : List Node} (h : f ∈ childFragments n) :
    sizeOf f < sizeOf n := by
  have opt : ∀ {o : Option (List Node)}, f ∈ o.toList → sizeOf f < sizeOf o := by
    intro o ho
    cases o with
    | none => cases ho
    | some g => cases List.mem_singleton.mp ho; simp
  have clause : ∀ {o : Option AwaitClause}, f ∈ o.toList.map (·.body) → sizeOf f < sizeOf o := by
    intro o ho
    cases o with
    | none => cases ho
    | some g => cases List.mem_singleton.mp ho; cases g; simp; omega
  cases n with
  | element e => cases List.mem_singleton.mp h; cases e; simp; omega
  | ifBlock b =>
    obtain ⟨brs, alt, sp⟩ := b
    rcases List.mem_append.mp h with h | h
    · obtain ⟨br, hb, rfl⟩ := List.mem_map.mp h
      have := List.sizeOf_lt_of_mem hb
      cases br; simp at this ⊢; omega
    · have := opt h
      simp at this ⊢; omega
  | eachBlock b =>
    obtain ⟨e, c, i, k, body, fb, sp⟩ := b
    rcases List.mem_append.mp h with h | h
    · cases List.mem_singleton.mp h; simp; omega
    · have := opt h
      simp at this ⊢; omega
  | awaitBlock b =>
    obtain ⟨e, p, t, c, sp⟩ := b
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · have := opt h
        simp at this ⊢; omega
      · have := clause h
        simp at this ⊢; omega
    · have := clause h
      simp at this ⊢; omega
  | keyBlock b => cases List.mem_singleton.mp h; cases b; simp; omega
  | snippetBlock b => cases List.mem_singleton.mp h; cases b; simp; omega
  | _ => cases h

/-- Whether an element is a nested raw text element or a `textarea` (sec-raw-text-elements): its
    content and its end tag, which is no `EndTag`, are read together with its start tag, so it is
    never an open node of HandleStartTag and HandleEndTag (sec-closed-by-end-tag). -/
def readWhole (e : Element) : Bool :=
  e.form == .regular && ["script", "style", "textarea"].contains e.name

/-- HandleStartTag and HandleEndTag (sec-closed-by-end-tag) over the abstract syntax, in source
    order: the warnings `element_implicitly_closed` (html.autoclose.warning-start,
    html.autoclose.warning-end) and the state *lastAutoClosed* (`last`). `depth` is the number of
    entries of the stack of open nodes that enclose the nodes of the fragment (the root counts as
    one). An element is closed by a start tag when its content is closed implicitly and the next
    node of its fragment is an element whose name closes it (ClosesByStartTag); otherwise its
    content is closed by the end tag that follows its span. -/
def autoClosed (src : String) (depth : Nat) (last : Option (String × Nat)) :
    List Node → List Span × Option (String × Nat)
  | [] => ([], last)
  | n :: ns =>
    let (inner, last1) := (childFragments n).attach.foldl (fun (acc, l) frag =>
      let (ds, l') := autoClosed src (depth + 1) l frag.1
      (acc ++ ds, l')) ([], last)
    let next := match ns.head? with
      | some (.element f) => some f.name
      | _ => none
    let (own, last2) := match n with
      | .element e =>
        match e.ending with
        | .endTag =>
          ([], if !readWhole e && last1.any (fun l => depth < l.2) then none else last1)
        | .implicit =>
          if e.form == .regular && next.any (closesByStartTag e.name) then
            ([e.span], some (e.name, depth))
          else
            let name := endTagName src e.span.stop
            (if e.form == .regular && !last1.any (·.1 == name) then [e.span] else [], last1)
        | _ => ([], last1)
      | _ => ([], last1)
    let (rest, last3) := autoClosed src depth last2 ns
    (inner ++ own ++ rest, last3)
termination_by ns => sizeOf ns
decreasing_by
  · have := childFragments_size frag.2
    simp; omega
  · simp; omega

/-- html.autoclose.warning-start and html.autoclose.warning-end for the template. The warning is
    emitted while parsing, so `svelte-ignore` comments do not suppress it
    (markup.ignore.parse-warnings). -/
def checkAutoClosed : List XDiagnostic :=
  (autoClosed y.x.c.source 1 none y.x.c.fragment).1.map
    (xdiag .element_implicitly_closed)

/-! ### Elements and attributes (chapter 02) -/

/-- The name of an element with every prefix matching `[a-zA-Z-]*:` removed
    (markup.warning.self-closing). -/
def stripPrefixes (n : String) : String :=
  let rec go : Nat → List Char → List Char
    | 0, cs => cs
    | k + 1, cs =>
      let pre := cs.takeWhile (fun ch => ch.isAlpha || ch == '-')
      if (cs.drop pre.length).head? == some ':' then go k (cs.drop (pre.length + 1)) else cs
  String.ofList (go (n.length + 1) n.toList)

/-- The characters of attr.name.invalid. -/
def invalidNameChars : List Char :=
  ['^', '$', '@', '%', '&', '#', '?', '!', '|', '(', ')', '[', ']', '{', '}', '*', '+', '~', ';']

/-- attr.name.invalid: whether an attribute name is invalid. -/
def invalidAttrName (n : String) : Bool :=
  (n.toList.head?.any (fun ch => ch.isDigit || ch == '-' || ch == '.')) ||
  n.toList.any invalidNameChars.contains

/-- Whether an element is a custom element: a regular element whose name contains `-` or that has
    an `is` attribute (attr.warning.quoted). -/
def isCustomElementTag (e : Element) : Bool :=
  e.form == .regular && (e.name.contains '-' || (plainAttrs e).any (·.name == "is"))

/-- The errors and warnings of one element of chapter 02: attr.name.invalid,
    attr.warning.illegal-colon, attr.warning.property-name, attr.warning.quoted,
    markup.warning.self-closing, markup.warning.component-name-lowercase and
    markup.classify.special. -/
def elementDiags (v : FragVisit) (ign : List String) (e : Element) : List XDiagnostic :=
  let attrs := plainAttrs e
  let regularLike := Ctx.isRegularLike e
  (if regularLike then attrs.filterMap (fun a =>
      if invalidAttrName a.name then some (xdiag .attribute_invalid_name a.span) else none) else []) ++
  (if regularLike || Ctx.isComponentLike e then attrs.flatMap (fun a =>
      if a.name.contains ':' && !(a.name.startsWith "xmlns:" || a.name.startsWith "xlink:" ||
          a.name.startsWith "xml:") then warn ign .attribute_illegal_colon a.span else []) else []) ++
  (if regularLike then attrs.flatMap (fun a =>
      if a.name == "className" || a.name == "htmlFor" then
        warn ign .attribute_invalid_property_name a.span else []) else []) ++
  (if y.x.runes && (Ctx.isComponentLike e || isCustomElementTag e) then attrs.flatMap (fun a =>
      match a.value with
      | .chunks q [.expression ..] => if q != .unquoted then warn ign .attribute_quoted a.span else []
      | _ => []) else []) ++
  (if e.form == .regular && !Ctx.isSlotElement v.ancestors e && e.ending == .selfClosing then
      let n := stripPrefixes e.name
      if isVoidName n || svgElementNames.contains n || mathmlElementNames.contains n then []
      else warn ign .element_invalid_self_closing_tag e.span
    else []) ++
  (if e.form == .regular then
      match resolve v.env e.name with
      | some b =>
        if b.form == .import_ && (b.scope == .instance || b.scope == .module) &&
            !y.x.refs.any (fun r => r.binding.any (sameBinding b)) then
          warn ign .component_name_lowercase e.span else []
      | none => []
    else []) ++
  (if e.form == .special .unknown then [xdiag .svelte_meta_invalid_tag e.span] else [])

/-- The diagnostics of `elementDiags` for every element of the template. -/
def checkElements : List XDiagnostic :=
  y.x.visits.flatMap (fun v => v.nodes.zipIdx.flatMap (fun (n, i) =>
    match n with
    | .element e => y.elementDiags v (y.x.nodeIgnores v i) e
    | _ => []))

/-! ### Bindings (sec-bind-targets) -/

/-- The element name of a bound element (sec-bind-targets-table): the tag name of a regular
    element, and `svelte:element`, `svelte:window`, `svelte:document` or `svelte:body`; `none`
    for a component and the other elements, to which the rules do not apply
    (bind.target.component). -/
def boundElementName (e : Element) : Option String :=
  match e.form with
  | .regular => some e.name
  | .special .element => some "svelte:element"
  | .special .window => some "svelte:window"
  | .special .document => some "svelte:document"
  | .special .body => some "svelte:body"
  | _ => none

/-- ValidateBindTarget(directive, element) (sec-validatebindtarget), with the element name `en`:
    the first error, if any. bind.target.unknown-name, bind.target.valid-elements,
    bind.target.invalid-elements, bind.target.general, bind.target.input-type,
    bind.target.checked-type, bind.target.files-type, bind.target.select-multiple,
    bind.target.svg-offset-width, bind.target.contenteditable and bind.target.attribute-names. -/
def validateBindTarget (d : Directive) (e : Element) (en : String) : Option XCode :=
  let name := d.name
  let attr (n : String) := (plainAttrs e).find? (·.name == n)
  let staticOrTrue (a : Attribute) := a.value == AttrValue.boolean || isStaticText a.value
  match bindTable name with
  | none => some .bind_invalid_name
  | some valid =>
    let step34 : Option XCode := match valid with
      | .on l => if l.contains en then none else some .bind_invalid_target
      | .anyBut l => if l.contains en then some .bind_invalid_name else none
    match step34 with
    | some c => some c
    | none =>
    let step5 : Option XCode :=
      if en == "input" && name != "this" then
        match attr "type" with
        | some a =>
          if !isStaticText a.value then
            if name != "value" || a.value == AttrValue.boolean then some .attribute_invalid_type else none
          else
            let t := (Ctx.valueText? a.value).getD ""
            if (name == "checked" && t != "checkbox") || (name == "files" && t != "file") then
              some .bind_invalid_target else none
        | none => if name == "checked" || name == "files" then some .bind_invalid_target else none
      else none
    match step5 with
    | some c => some c
    | none =>
    if en == "select" && name != "this" && (attr "multiple").any (!staticOrTrue ·) then
      some .attribute_invalid_multiple
    else if name == "offsetWidth" && svgElementNames.contains en then some .bind_invalid_target
    else if ["innerHTML", "innerText", "textContent"].contains name then
      match attr "contenteditable" with
      | none => some .attribute_contenteditable_missing
      | some a => if staticOrTrue a then none else some .attribute_contenteditable_dynamic
    else none

/-- The identifiers that a context pattern of an each block of the template binds inside a rest
    element (each.bind-rest). -/
def restIdentSpans : List Span :=
  y.x.visits.flatMap (fun v => v.nodes.flatMap (fun
    | .eachBlock b => b.context.toList.flatMap (fun p => (y.jc.restIdents p).map (·.span))
    | _ => []))

/-- ValidateBindTarget for every `bind:` directive of a regular element, `svelte:element`,
    `svelte:window`, `svelte:document` or `svelte:body` (sec-bind-targets-early-errors), and
    each.bind-rest (`bind_invalid_each_rest`, for the identifier form in legacy mode only). -/
def checkBindings : List XDiagnostic :=
  let rests := y.restIdentSpans
  y.x.visits.flatMap (fun v => v.nodes.zipIdx.flatMap (fun (n, i) =>
    match n with
    | .element e => e.attributes.flatMap (fun
      | .directive d =>
        if d.kind != .bind then [] else
        (match boundElementName e with
         | some en => (validateBindTarget d e en).toList.map (fun c => xdiag c d.span)
         | none => []) ++
        (let restRoot (nm : String) : Bool := (resolve v.env nm).any (fun b =>
            b.form == .eachItem && rests.contains b.span)
         match y.x.bindTarget d with
         | .ident nm _ =>
           if !y.x.runes && restRoot nm then warn (y.x.nodeIgnores v i) .bind_invalid_each_rest d.span
           else []
         | .member (some (nm, _)) =>
           if restRoot nm then warn (y.x.nodeIgnores v i) .bind_invalid_each_rest d.span else []
         | _ => [])
      | _ => [])
    | _ => []))

/-! ### Template tags (chapter 10) -/

/-- An expression without its redundant parentheses (render.invalid-expression,
    debug.invalid-arguments); recursion on the length of the source text, as for `eraseTs`. -/
def stripParens (e : Js) : Js :=
  match y.x.syn.shape e with
  | .paren i => if i.text.length < e.text.length then stripParens i else e
  | _ => e
termination_by e.text.length

/-- Whether a callee is a member expression whose property is an identifier named `call`, `apply`
    or `bind`, computed or not (render.call-apply-bind). Parentheses and TypeScript-only wrappers
    around the callee and a computed property are removed (sec-typescript-erasure). -/
def isCallApplyBind (callee : Js) : Bool :=
  let names := ["call", "apply", "bind"]
  match y.x.syn.shape (Ctx.bareExpr y.x.syn callee) with
  | .member _ (.name n) _ => names.contains n
  | .member _ (.computed k) _ => match y.x.syn.shape (Ctx.bareExpr y.x.syn k) with
    | .identifier n => names.contains n
    | _ => false
  | _ => false

/-- render.invalid-expression, render.call-apply-bind and render.spread-argument for one render
    tag. -/
def renderDiags (t : RenderTag) : List XDiagnostic :=
  let e := y.stripParens t.expr
  let call := match y.x.syn.shape e with
    | .call callee args _ => some (callee, args)
    | .optionalChain inner => match y.x.syn.shape inner with
      | .call callee args _ => some (callee, args)
      | _ => none
    | _ => none
  match call with
  | none => [xdiag .render_tag_invalid_expression t.span]
  | some (callee, args) =>
    (if y.isCallApplyBind callee then [xdiag .render_tag_invalid_call_expression t.span] else []) ++
    (if args.any (fun a => match y.x.syn.shape a with | .spread _ => true | _ => false) then
      [xdiag .render_tag_invalid_spread_argument t.span] else [])

/-- debug.invalid-arguments: the arguments of a debug tag (sec-debug-tag-syntax: the operands of
    X if X is a sequence expression, else X) must be identifiers, after redundant parentheses are
    removed. X is read with its redundant parentheses removed too, so `{@debug (a, b)}` has the
    arguments `a` and `b` (sec-debug-tag-syntax). -/
def debugDiags (t : DebugTag) : List XDiagnostic :=
  match t.expr with
  | none => []
  | some e =>
    let args := match y.x.syn.shape (y.stripParens e) with
      | .sequence ops => ops
      | _ => [e]
    if args.all (fun a => match y.x.syn.shape (y.stripParens a) with
        | .identifier _ => true | _ => false) then []
    else [xdiag .debug_tag_invalid_arguments t.span]

/-- The edges of the dependencies of the const tags of one fragment (const.cycle): from each name
    that a const tag declares to each name that its initializer references and that a const tag
    of the same fragment declares. -/
def constEdges (nodes : List Node) : Graph.Edges :=
  let tags := nodes.filterMap (fun | .constTag t => some t | _ => none)
  let declared := tags.flatMap (fun t => (y.x.st.boundNames t.pattern).map (·.name))
  tags.flatMap (fun t =>
    let deps := ((y.x.syn.references t.init).map (·.name)).filter declared.contains
    (y.x.st.boundNames t.pattern).flatMap (fun a => deps.map (fun b => (a.name, b))))

/-- The errors of the template tags (chapter 10) and of custom renderer components:
    render.invalid-expression, render.call-apply-bind, render.spread-argument,
    debug.invalid-arguments, const.sequence, const.cycle (in legacy mode; reported for the first
    const tag of the fragment), snippet.rest-parameter, and the HTML tag of
    html-tag.custom-renderer. -/
def checkTags : List XDiagnostic :=
  y.x.visits.flatMap (fun v =>
    v.nodes.flatMap (fun
      | .renderTag t => y.renderDiags t
      | .debugTag t => y.debugDiags t
      | .constTag t => match y.x.syn.shape t.init with
        | .sequence _ => [xdiag .const_tag_invalid_expression t.span]
        | _ => []
      | .snippetBlock b =>
        if (y.jc.paramRests b.parameters).getLast? == some true then
          [xdiag .snippet_invalid_rest_parameter b.span] else []
      | .htmlTag t => if y.isCustomRenderer then [xdiag .incompatible_with_custom_renderer t.span] else []
      | _ => []) ++
    (if !y.x.runes && Graph.hasCycle (y.constEdges v.nodes) then
      (v.nodes.findSome? (fun | .constTag t => some t.span | _ => none)).toList.map
        (xdiag .const_tag_cycle)
     else []))

/-- The constructs that sec-custom-renderer-early-errors rejects in a custom renderer component,
    other than the HTML tag (`checkTags`): renderer.restrict.bind-element,
    renderer.restrict.transition, renderer.restrict.animate, renderer.restrict.on-directive,
    renderer.restrict.special-elements and renderer.restrict.css-injected. -/
def checkCustomRenderer : List XDiagnostic :=
  if !y.isCustomRenderer then [] else
  (match y.optionsAttr "css" with
   | some a => [xdiag .incompatible_with_custom_renderer a.span]
   | none => []) ++
  y.x.visits.flatMap (fun v => v.nodes.flatMap (fun
    | .element e =>
      (match e.form with
       | .special .head | .special .window | .special .document | .special .body =>
         [xdiag .incompatible_with_custom_renderer e.span]
       | _ => []) ++
      e.attributes.filterMap (fun
        | .directive d =>
          let bad := match d.kind with
            | .bind => Ctx.isRegularLike e
            | .transition | .in_ | .out | .animate | .on => true
            | _ => false
          if bad then some (xdiag .incompatible_with_custom_renderer d.span) else none
        | _ => none)
    | _ => []))

/-! ### Scripts: runes in legacy mode, TypeScript, bidirectional control characters -/

/-- state.rune.invalid-usage: in legacy mode, a `VariableDeclarator` of a script whose
    initializer is a call whose callee is the identifier `$state`, `$derived` or `$props`, when
    that identifier is not a store subscription (in the module script, where there are none, or in
    the instance script when IsStoreSubscription is false). -/
def checkRuneUsage : List XDiagnostic :=
  if y.x.runes then [] else
  y.x.refs.filterMap (fun r =>
    if !(["$state", "$derived", "$props"].contains r.name && r.binding.isNone) then none else
    let site := y.x.st.site r.ref.span
    let isInit := match site.steps, site.parent with
      | [.callee ..], .declaratorInit .. => true
      | _, _ => false
    let storeSub := r.occ.place == .instanceScript &&
      isStoreSubscription y.x.syn y.x.st y.x.opts y.x.c r.name
    if isInit && r.occ.place != .template && !storeSub then
      some (xdiag .rune_invalid_usage r.ref.span) else none)

/-- Whether the statements of a namespace body contain type declarations only
    (ts.invalid.namespace: "interfaces, type aliases, `declare` declarations, and nested
    namespaces that satisfy this rule"); `all` are the constructs of the fragment, where a nested
    namespace is found by its span. A nested `declare namespace` is a `declare` declaration. The
    recursion is bounded by `fuel` (a nesting deeper than the number of constructs of the
    fragment cannot occur; with no fuel left the body is not types-only). -/
def nsTypesOnly (all : List TsConstruct) : Nat → List TsMember → Bool
  | 0, _ => false
  | n + 1, ms => ms.all (fun
    | .typeDecl | .declared => true
    | .namespace sp => match all.find? (·.span == sp) with
      | some ⟨.namespace true _, _, _⟩ => true
      | some ⟨.namespace false ms', _, _⟩ => nsTypesOnly all n ms'
      | _ => false
    | .other => false)

/-- Whether a TypeScript construct is an early error (sec-typescript-early-errors): ts.invalid.enum,
    ts.invalid.parameter-property, ts.invalid.decorator, ts.invalid.accessor, and
    ts.invalid.namespace (a namespace without `declare` whose body does not contain type
    declarations only, `nsTypesOnly`); constructs inside the body of a `declare namespace`,
    `declare module` or `declare global` declaration, or in a `declare` variable, function or class
    declaration, are ambient and erased. -/
def tsInvalid (all : List TsConstruct) (t : TsConstruct) : Bool :=
  !t.ambient && match t.kind with
    | .namespace declare ms => !declare && !nsTypesOnly all (all.length + 1) ms
    | _ => true

/-- sec-typescript-early-errors, for every fragment of the component (either script, or a
    template expression). -/
def checkTypeScript : List XDiagnostic :=
  y.x.frags.flatMap (fun f =>
    let all := y.jc.tsConstructs f.js
    (all.filter (tsInvalid all)).map (fun t => xdiag .typescript_invalid_feature t.span))

/-- Whether a code point is a bidirectional control character (text.warning.bidi). -/
def isBidi (ch : Char) : Bool :=
  (0x202A ≤ ch.toNat && ch.toNat ≤ 0x202E) || (0x2066 ≤ ch.toNat && ch.toNat ≤ 0x2069)

/-- The number of maximal runs of bidirectional control characters in a String
    (text.warning.bidi). -/
def bidiRuns (s : String) : Nat :=
  (s.toList.foldl (fun (n, prev) ch => if isBidi ch && !prev then (n + 1, true) else (n, isBidi ch))
    (0, false)).1

/-- The data of the `svelte-ignore` comments among the first `i` nodes of a fragment
    (text.warning.bidi-ignore). -/
def commentsBefore (v : FragVisit) (i : Nat) : List String :=
  (v.nodes.take i).filterMap (fun | .comment cm => if isIgnoreComment cm.data then some cm.data else none
                                   | _ => none)

/-- The spans of the string literals and template literal elements of a fragment whose value
    contains a bidirectional control character (text.warning.bidi-js: once for each literal). -/
def bidiLiteralSpans (f : Js) : List Span :=
  (y.jc.stringLiterals f).filterMap (fun (sp, v) => if v.toList.any isBidi then some sp else none)

/-- text.warning.bidi (one warning per maximal run, in text nodes and in the text chunks of
    attribute values), with text.warning.bidi-ignore for text nodes, and text.warning.bidi-js
    (`bidiLiteralSpans`) for the scripts, with the `svelte-ignore` comments of JavaScript and the
    comment before the `script` element (`Ctx.scriptIgnoreCodes`), and for the expressions of the
    template, with the ignored codes of the node whose tag holds the expression
    (markup.ignore.suppress, `Ctx.nodeIgnores`) and the `svelte-ignore` comments of JavaScript
    (removed by `checkAll`). -/
def checkBidi : List XDiagnostic :=
  let bidiCode := XCode.bidirectional_control_characters
  y.x.visits.flatMap (fun v => v.nodes.zipIdx.flatMap (fun (n, i) =>
    match n with
    | .text t =>
      let ign := (v.ignores ++ commentsBefore v i).flatMap (Ctx.ignoreCodes y.x.runes)
      (List.replicate (bidiRuns t.data) ()).flatMap (fun _ => warn ign bidiCode t.span)
    | .element e =>
      let ign := y.x.nodeIgnores v i
      (plainAttrs e).flatMap (fun a => a.value.chunkList.flatMap (fun
        | .text _ d sp => (List.replicate (bidiRuns d) ()).flatMap (fun _ => warn ign bidiCode sp)
        | _ => []))
    | _ => [])) ++
  (y.x.frags.filter (·.place != .template)).flatMap (fun f => (y.bidiLiteralSpans f.js).flatMap
    (fun sp => warn (y.x.scriptIgnoreCodes sp) bidiCode sp)) ++
  y.x.visits.flatMap (fun v => v.nodes.zipIdx.flatMap (fun (n, i) =>
    (nodeFrags y.x.st v.env v.ancestors n).flatMap (fun f => (y.bidiLiteralSpans f.js).flatMap
      (fun sp => warn (y.x.nodeIgnores v i) bidiCode sp))))

/-! ### The words of `svelte-ignore` comments (sec-svelte-ignore-evaluation) -/

/-- The warnings `unknown_code` and `legacy_code` of one evaluation of SvelteIgnoreCodes for a
    comment with the data `data` at `sp` (markup.ignore.unknown-code, markup.ignore.legacy-code;
    runes mode only). -/
def wordDiags (data : String) (sp : Span) : List XDiagnostic :=
  if !y.x.runes then [] else
  (ignoreWords data).filterMap (fun w => (ignoreWordCode w).map (xdiag · sp))

/-- The comment before the style element (css.unused.ignore): the data of the comment among the
    top-level nodes of the template that precede the start tag of the `style` element, that is the
    last of them before only white-space text, when the last node ends immediately before the start
    tag (as `scriptIgnoreComment`, sec-scriptignorecomment, for a script). -/
def styleIgnoreComment (c : Component) (s : Style) : Option String :=
  let nodes := ((c.fragment ++ c.options.map Node.element).filter
    (fun n => (nodeSpan n).stop ≤ s.span.start)).mergeSort
    (fun a b => (nodeSpan a).start ≤ (nodeSpan b).start)
  match nodes.getLast? with
  | none => none
  | some last =>
    if (nodeSpan last).stop != s.span.start then none
    else
      let rec back : List Node → Option String
        | [] => none
        | .comment cm :: _ => some cm.data
        | .text t :: rest => if t.data.toList.all isJsWhitespace then back rest else none
        | _ :: _ => none
      back nodes.reverse

/-- The `svelte-ignore` comments of a list of nodes, with their data and spans
    (markup.ignore.syntax). -/
def ignoreCommentsOf (l : List Node) : List (String × Span) :=
  l.filterMap (fun
    | .comment cm => if isIgnoreComment cm.data then some (cm.data, cm.span) else none
    | _ => none)

/-- The evaluations of SvelteIgnoreCodes for the HTML comments of one fragment
    (sec-svelte-ignore-evaluation): for each node that is neither a comment nor a text node, once
    for each comment that applies to it (sec-svelte-ignore-scope: the comments before it with
    only comments and text in between); for each text node with bidirectional control
    characters, once for each comment before it in the fragment (text.warning.bidi-ignore). -/
def htmlIgnoreDiags (v : FragVisit) : List XDiagnostic :=
  v.nodes.zipIdx.flatMap (fun (n, i) =>
    match n with
    | .comment _ => []
    | .text t =>
      if bidiRuns t.data > 0 then (ignoreCommentsOf (v.nodes.take i)).flatMap
        (fun (d, sp) => y.wordDiags d sp)
      else []
    | _ =>
      let before := (v.nodes.take i).reverse.takeWhile (fun | .comment _ | .text _ => true | _ => false)
      (ignoreCommentsOf before.reverse).flatMap (fun (d, sp) => y.wordDiags d sp))

/-- The evaluations of SvelteIgnoreCodes of sec-svelte-ignore-evaluation: for an HTML comment,
    once for the node it applies to (a node other than a text node or a comment that follows it
    with only comments and text in between), once when it is the comment before a top-level
    `script` element (markup.ignore.script-element), and once for each later text node of the
    fragment that contains bidirectional control characters; for a JavaScript comment
    (`JsCodes.ignoreComments`), once. markup.ignore.no-node: no other evaluation. In addition,
    once when the comment is the comment before the style element of css.unused.ignore, which
    sec-svelte-ignore-evaluation does not list: this follows the test
    `17-styling/unused-ignore-dashed-runes` and the reference implementation, and is a
    deviation listed in sec-annex-d-static-codes-simplifications. -/
def checkIgnoreWords : List XDiagnostic :=
  let html := y.x.visits.flatMap y.htmlIgnoreDiags
  let scripts := y.x.c.scripts.flatMap (fun s =>
    ((scriptIgnoreComment y.x.c s).filter isIgnoreComment).toList.flatMap (fun d => y.wordDiags d s.span))
  let styles := y.x.c.styles.take 1 |>.flatMap (fun s =>
    ((styleIgnoreComment y.x.c s).filter isIgnoreComment).toList.flatMap (fun d => y.wordDiags d s.span))
  let js := y.x.frags.flatMap (fun f => (y.jc.ignoreComments f.js).flatMap (fun (d, sp) =>
    y.wordDiags d sp))
  html ++ scripts ++ styles ++ js

/-! ### All rules -/

/-- The diagnostics of the rules of `checkCodes`, in the order of the groups above, with the style
    sheet rules of SvelteStatic/CodesCss.lean; the warnings of the scripts that `svelte-ignore`
    comments of JavaScript suppress are left out by `checkAll`. -/
def rules : List XDiagnostic :=
  y.checkCompileOptions ++ y.checkOptionsAttributes ++ y.checkCustomElementProps ++
  y.checkStructure ++ y.checkPlacement ++ y.checkAutoClosed ++ y.checkElements ++
  y.checkBindings ++ y.checkTags ++ y.checkCustomRenderer ++ y.checkRuneUsage ++
  y.checkTypeScript ++ y.checkBidi ++ y.checkIgnoreWords ++
  y.x.c.styles.flatMap (fun s => Css.sheetDiags s.sheet)

/-- The codes that renderer.static.no-placement, renderer.static.no-self-closing-warning,
    renderer.static.no-attribute-name-warnings and renderer.static.textarea exempt a custom
    renderer component from. -/
def rendererExempt (c : AnyCode) : Bool :=
  [AnyCode.ext .node_invalid_placement, .ext .node_invalid_placement_ssr,
   .ext .element_invalid_self_closing_tag, .ext .attribute_invalid_property_name,
   .base .attribute_avoid_is, .base .textarea_invalid_content].contains c

end XCtx

/-- The options of `check` that a compile options object gives (sec-resolvecomponentoptions): the
    `runes` option (the result of a function), `customElement` (ceOption, step 6) and
    `experimental.async`. -/
def CheckOptions.ofCompile (co : OptValue) : CheckOptions :=
  { runes := match co.get "runes" with
      | .bool b | .function (.bool b) => some b
      | _ => none,
    customElement := match co.get "customElement" with
      | .bool true | .function (.bool true) => true
      | _ => false,
    experimentalAsync := match (co.get "experimental").get "async" with
      | .bool b => b
      | _ => false }

/-- The diagnostics of the extended model (sec-annex-d-static-codes): those of `check` and of the
    rules of `checkCodes`, without the codes that a custom renderer component is exempt from,
    without the warnings that `svelte-ignore` comments of JavaScript suppress, and without the
    warnings whose codes the `warningFilter` compile option filters out (`filtered`, the oracle's
    answers of the function, options.compile.warning-filter). -/
def checkAll (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (filtered : List String)
    (c : Component) : List XDiagnostic :=
  let o := CheckOptions.ofCompile co
  let x := mkCtx syn st o c
  let y : XCtx := ⟨x, jc, co⟩
  let ds := (check syn st o c).map XDiagnostic.ofBase ++
    y.rules.filter (fun d => !(d.severity == .warning &&
      (x.scriptIgnoreCodes d.span).contains d.code.name))
  let ds := if y.isCustomRenderer then ds.filter (fun d => !XCtx.rendererExempt d.code) else ds
  ds.filter (fun d => !(d.severity == .warning && filtered.contains d.code.name))

end SvelteStatic
