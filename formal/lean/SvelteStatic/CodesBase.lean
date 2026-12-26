/-
  Annex D.5 (SvelteStatic), the compile codes added to `check`: the codes, the inputs that they
  need besides those of `check` (the compile options object and a third syntax oracle,
  `JsCodes`), and the tables of the specification that the rules read (sec-closed-by-start-tag,
  sec-content-model-table, sec-bind-targets-table, sec-namespaces, sec-void-elements,
  sec-svelteignorecodes). See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-codes).
-/
import SvelteStatic.Checks

namespace SvelteStatic

open SvelteCore

/-! ## Codes -/

/-- The compile error and warning codes of Annex C (sec-diagnostics-catalogue-compile-errors,
    sec-diagnostics-catalogue-compile-warnings) that `checkCodes` decides, in addition to the
    codes of `Code`. The clause that defines each code is cited where its rule is defined
    (SvelteStatic/CodesRules.lean, SvelteStatic/CodesCss.lean). -/
inductive XCode where
  -- compile options (sec-compile-options-errors, sec-compile-options-warnings)
  | options_invalid_value | options_removed | options_unrecognised
  | options_removed_enable_sourcemap | options_removed_hydratable
  | options_removed_loop_guard_timeout | options_renamed_ssr_dom
  -- `<svelte:options>` (sec-svelte-options-custom-element, sec-custom-renderer-attribute)
  | svelte_options_invalid_customelement | svelte_options_invalid_customelement_props
  | svelte_options_invalid_customelement_shadow | svelte_options_invalid_tagname
  | svelte_options_reserved_tagname | svelte_options_customrenderer_disabled
  | options_missing_custom_element | custom_element_props_identifier
  -- component structure (sec-component-structure-early-errors)
  | script_duplicate | script_invalid_attribute_value | script_invalid_context
  | script_reserved_attribute | style_duplicate
  -- HTML structure (sec-html-structure)
  | node_invalid_placement | node_invalid_placement_ssr | element_implicitly_closed
  -- markup (chapter 02)
  | attribute_invalid_name | attribute_illegal_colon | attribute_invalid_property_name
  | attribute_quoted | element_invalid_self_closing_tag | component_name_lowercase
  | svelte_meta_invalid_tag | bidirectional_control_characters | unknown_code | legacy_code
  -- bindings (sec-bind-targets, each.bind-rest)
  | bind_invalid_name | bind_invalid_target | attribute_invalid_type | attribute_invalid_multiple
  | attribute_contenteditable_missing | attribute_contenteditable_dynamic | bind_invalid_each_rest
  -- template tags (chapter 10) and custom renderers (sec-custom-renderer-early-errors)
  | render_tag_invalid_call_expression | render_tag_invalid_expression
  | render_tag_invalid_spread_argument | debug_tag_invalid_arguments
  | const_tag_invalid_expression | const_tag_cycle | snippet_invalid_rest_parameter
  | incompatible_with_custom_renderer
  -- runes in legacy mode (state.rune.invalid-usage), TypeScript (sec-typescript-early-errors)
  | rune_invalid_usage | typescript_invalid_feature
  -- style sheets (sec-style-early-errors-list)
  | css_global_block_invalid_combinator | css_global_block_invalid_declaration
  | css_global_block_invalid_list | css_global_block_invalid_modifier
  | css_global_block_invalid_modifier_start | css_global_block_invalid_placement
  | css_global_invalid_placement | css_global_invalid_selector
  | css_global_invalid_selector_list | css_nesting_selector_invalid_placement
  | css_selector_invalid | css_type_selector_invalid_placement
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

namespace XCode

/-- The severity of a code: Annex C groups each code as a compile error
    (sec-diagnostics-catalogue-compile-errors) or a compile warning
    (sec-diagnostics-catalogue-compile-warnings). -/
def severity : XCode → Severity
  | options_removed_enable_sourcemap | options_removed_hydratable
  | options_removed_loop_guard_timeout | options_renamed_ssr_dom
  | options_missing_custom_element | custom_element_props_identifier
  | node_invalid_placement_ssr | element_implicitly_closed
  | attribute_illegal_colon | attribute_invalid_property_name | attribute_quoted
  | element_invalid_self_closing_tag | component_name_lowercase
  | bidirectional_control_characters | unknown_code | legacy_code | bind_invalid_each_rest =>
    .warning
  | _ => .error

/-- The code as Annex C writes it (the constructor name; sec-diagnostic-codes,
    sec-diagnostics-catalogue). -/
def name (c : XCode) : String :=
  match Lean.toJson c with
  | .str s => s
  | _ => ""

end XCode

/-- A code of `check` (`Code`) or of `checkCodes` (`XCode`) (sec-diagnostic-codes). -/
inductive AnyCode where
  | base (c : Code)
  | ext (c : XCode)
deriving Repr, DecidableEq, Inhabited

namespace AnyCode

/-- The severity of the code (Annex C, sec-diagnostics-catalogue-compile-errors and
    sec-diagnostics-catalogue-compile-warnings). -/
def severity : AnyCode → Severity
  | base c => c.severity
  | ext c => c.severity

/-- The code as Annex C writes it (sec-diagnostic-codes, sec-diagnostics-catalogue). -/
def name : AnyCode → String
  | base c => c.name
  | ext c => c.name

end AnyCode

/-- A diagnostic of the extended model: a code and the span of the node it is reported for; a
    diagnostic about the compile options has the empty span at 0 (sec-diagnostic-codes; positions
    are implementation-defined). -/
structure XDiagnostic where
  code : AnyCode
  span : Span
deriving Repr, DecidableEq, Inhabited

namespace XDiagnostic

/-- The severity of the diagnostic's code (sec-diagnostic-codes: a compile error or a compile
    warning). -/
def severity (d : XDiagnostic) : Severity := d.code.severity

/-- A diagnostic of `check` as a diagnostic of the extended model (sec-diagnostic-codes; the same
    code and span). -/
def ofBase (d : Diagnostic) : XDiagnostic := ⟨.base d.code, d.span⟩

/-- The JSON form `{"code", "severity", "span"}` (sec-annex-d-static-executable). -/
def toJson (d : XDiagnostic) : Lean.Json :=
  Lean.Json.mkObj [("code", Lean.Json.str d.code.name), ("severity", Lean.toJson d.severity),
    ("span", Lean.toJson d.span)]

end XDiagnostic

/-- A diagnostic with the code `c` of `checkCodes` (sec-diagnostic-codes). -/
def xdiag (c : XCode) (sp : Span) : XDiagnostic := ⟨.ext c, sp⟩

/-- The span of diagnostics that no node carries, the diagnostics of the compile options
    (sec-validatecompileoptions; positions are implementation-defined, sec-diagnostic-codes). -/
def noSpan : Span := ⟨0, 0⟩

/-! ## The compile options object (sec-compile-options) -/

mutual

/-- A JavaScript value of the compile options object, as far as ValidateCompileOptions
    (sec-validatecompileoptions) and ResolveComponentOptions (sec-resolvecomponentoptions)
    distinguish values: undefined, null, a Boolean, a Number (by its ToString), a String, an
    Array, a function with the value it returns when called with `{ filename }` (the evaluation
    oracle's answer, EvaluateFunctionOption step 1, sec-evaluatefunctionoption), an ordinary
    object with its own enumerable properties in `for-in` order (EnumerateObjectProperties), or
    another value (a Symbol or a BigInt). -/
inductive OptValue where
  | undefined
  | null
  | bool (b : Bool)
  | number (text : String)
  | string (s : String)
  | array
  | function (result : OptValue)
  | object (props : List OptProp)
  | other

/-- A property of an options object: its key and value. -/
structure OptProp where
  key : String
  value : OptValue

end

deriving instance Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson for OptValue, OptProp

namespace OptValue

/-- Get(o, k) for an ordinary object `o` (undefined for a key it does not have, and for any key of
    a value that is not an object), as ValidateCompileOptions (sec-validatecompileoptions) and
    ResolveComponentOptions (sec-resolvecomponentoptions) read options. -/
def get (o : OptValue) (k : String) : OptValue :=
  match o with
  | .object ps => (ps.find? (·.key == k)).elim .undefined (·.value)
  | _ => .undefined

/-- Whether a value is not undefined (the options of sec-validatecompileoptions are present when
    their value is not undefined). -/
def isDefined : OptValue → Bool
  | .undefined => false
  | _ => true

/-- ToBoolean (ECMA-262 7.1.2) of a value, for options.element.custom-renderer-disabled. -/
def truthy : OptValue → Bool
  | .undefined | .null => false
  | .bool b => b
  | .number t => !(t == "0" || t == "-0" || t == "NaN")
  | .string s => !s.isEmpty
  | _ => true

/-- Whether a value is a function (IsCallable), for the function options of
    sec-validatecompileoptions and EvaluateFunctionOption (sec-evaluatefunctionoption). -/
def isFunction : OptValue → Bool
  | .function _ => true
  | _ => false

end OptValue

/-! ## The third syntax oracle -/

/-- The syntactic class of a statement of the body of a namespace or module declaration, as far
    as ts.invalid.namespace distinguishes statements (sec-typescript-early-errors): an interface
    or type alias declaration (`typeDecl`), a declaration with the `declare` modifier
    (`declared`, including a nested `declare namespace`), a nested namespace or module declaration
    without `declare`, by its span (the nested construct of the same fragment, `TsConstruct`),
    or any other statement. `export` before a declaration does not change its class. Which
    statements these are is TypeScript syntax, an oracle answer; whether the body satisfies
    ts.invalid.namespace is decided by `XCtx.nsTypesOnly`. -/
inductive TsMember where
  | typeDecl
  | declared
  | namespace (span : Span)
  | other
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A TypeScript construct that is not erasable when it is not ambient
    (sec-typescript-early-errors): an enum declaration, a parameter property, a decorator, an
    `accessor` field, or a namespace or module declaration with whether it has the `declare`
    modifier and the classes of the statements of its body (`TsMember`; a dotted name `A.B` is a
    namespace whose body is the namespace `B`). -/
inductive TsKind where
  | enum_
  | parameterProperty
  | decorator
  | accessor
  | namespace (declare : Bool) (members : List TsMember)
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A TypeScript construct of a fragment: its kind, its span, and whether it is inside the body of
    a `declare namespace`, `declare module` or `declare global` declaration, or in a declaration of a
    variable, a function or a class with `declare` or one of its decorators (ambient, erased
    whatever it contains, sec-typescript-early-errors). -/
structure TsConstruct where
  kind : TsKind
  span : Span
  ambient : Bool
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The facts of `JsCodes`, a third syntax oracle with the ECMAScript and TypeScript facts that
    the rules of `checkCodes` need and that `JsSyntax` and `JsStatic` do not give:
* `restIdents p`: the identifiers that the pattern `p` binds inside a rest element (the rest
  identifier `...r` and the identifiers of a pattern nested in it, each.bind-rest). Where an
  identifier occurs in a pattern is ECMAScript syntax; the rule (`XCtx.checkBindings`) decides
  which bindings refer to these identifiers.
* `paramRests p`: for each parameter of the parameter list `p`, in order, whether it is a rest
  element `...name` (a rest element inside a destructuring pattern of a parameter is not one);
  `XCtx.checkTags` decides snippet.rest-parameter from the last entry.
* `tsConstructs f`: the TypeScript constructs of `f` that sec-typescript-early-errors names
  (`TsConstruct`), with the classes of the statements of namespace bodies; empty when [TS] is
  false, since a source text without TypeScript has none. `XCtx.tsInvalid` decides which are
  early errors.
* `stringLiterals f`: the string literals of `f` with their values, and the template literal
  elements of `f` with their cooked values (regular expression literals are not string
  literals; a lone surrogate may be replaced by U+FFFD, which is not a bidirectional control
  character). `XCtx.checkBidi` decides text.warning.bidi-js from the values.
* `ignoreComments f`: the JavaScript `svelte-ignore` comments of `f` that immediately precede a
  node of `f` (only white space and other comments between the comment and the start of the
  node) and that are not trailing comments of another node (markup.ignore.script-trailing), each
  once, with the data of the comment and the span of the comment (markup.ignore.script,
  sec-svelte-ignore-evaluation).
These are parameters of the model, never axioms. -/
structure JsCodes where
  restIdents : Js → List Ident := fun _ => []
  paramRests : Js → List Bool := fun _ => []
  tsConstructs : Js → List TsConstruct := fun _ => []
  stringLiterals : Js → List (Span × String) := fun _ => []
  ignoreComments : Js → List (String × Span) := fun _ => []

/-- The non-erasable TypeScript constructs of one fragment (sec-annex-d-static-executable). -/
structure TsEntry where
  kind : JsKind
  span : Span
  constructs : List TsConstruct
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A string literal or template literal element with its (cooked) value
    (sec-annex-d-static-executable). -/
structure StringLit where
  span : Span
  value : String
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The string literals of one fragment (sec-annex-d-static-executable). -/
structure StringsEntry where
  kind : JsKind
  span : Span
  literals : List StringLit
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- For each parameter of one parameter list, whether it is a rest element
    (sec-annex-d-static-executable). -/
structure ParamsEntry where
  kind : JsKind
  span : Span
  rests : List Bool
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A `svelte-ignore` comment of JavaScript (sec-annex-d-static-executable). -/
structure CommentEntry where
  data : String
  span : Span
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The `svelte-ignore` comments of one fragment (sec-annex-d-static-executable). -/
structure CommentsEntry where
  kind : JsKind
  span : Span
  comments : List CommentEntry
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- `JsCodes` as data (sec-annex-d-static-executable). -/
structure CodesTable where
  rests : List BoundEntry := []
  params : List ParamsEntry := []
  ts : List TsEntry := []
  strings : List StringsEntry := []
  comments : List CommentsEntry := []
deriving Repr, BEq, Inhabited, Lean.ToJson

/-- Reads a table; a field that the input leaves out is empty (sec-annex-d-static-executable). -/
instance : Lean.FromJson CodesTable where
  fromJson? j := do
    let get {α : Type} [Lean.FromJson α] (f : String) : Except String (List α) :=
      match j.getObjVal? f with
      | .ok Lean.Json.null | .error _ => pure []
      | .ok v => Lean.fromJson? v
    return { rests := ← get "rests", params := ← get "params", ts := ← get "ts",
             strings := ← get "strings", comments := ← get "comments" }

/-- The oracle that a table defines (sec-annex-d-static-executable): a fragment that the table does
    not list has no answers (no rest identifiers, no parameters, no TypeScript constructs, no
    string literals, no comments). -/
def CodesTable.toJsCodes (t : CodesTable) : JsCodes where
  restIdents f := (t.rests.find? (fun e => e.kind == f.kind && e.span == f.span)).elim [] (·.names)
  paramRests f := (t.params.find? (fun e => e.kind == f.kind && e.span == f.span)).elim [] (·.rests)
  tsConstructs f := (t.ts.find? (fun e => e.kind == f.kind && e.span == f.span)).elim [] (·.constructs)
  stringLiterals f := (t.strings.find? (fun e => e.kind == f.kind && e.span == f.span)).elim []
    (·.literals.map (fun l => (l.span, l.value)))
  ignoreComments f := (t.comments.find? (fun e => e.kind == f.kind && e.span == f.span)).elim []
    (·.comments.map (fun c => (c.data, c.span)))

/-! ## Tables of the specification -/

/-- The table of sec-closed-by-start-tag: each closable element name with the start tag names that
    close it. -/
def closersTable : List (String × List String) :=
  let pClosers := ["address", "article", "aside", "blockquote", "div", "dl", "fieldset", "footer",
    "form", "h1", "h2", "h3", "h4", "h5", "h6", "header", "hgroup", "hr", "main", "menu", "nav",
    "ol", "p", "pre", "section", "table", "ul"]
  [("li", ["li"]), ("dt", ["dt", "dd"]), ("dd", ["dt", "dd"]), ("p", pClosers),
   ("rt", ["rt", "rp"]), ("rp", ["rt", "rp"]), ("optgroup", ["optgroup"]),
   ("option", ["option", "optgroup"]), ("thead", ["tbody", "tfoot"]), ("tbody", ["tbody", "tfoot"]),
   ("tfoot", ["tbody"]), ("tr", ["tr", "tbody"]), ("td", ["td", "th", "tr"]),
   ("th", ["td", "th", "tr"])]

/-- The start tag names that close an element (sec-closed-by-start-tag); none for a name that is
    not closable. -/
def closers (p : String) : List String := (closersTable.lookup p).getD []

/-- ClosesByStartTag(parentName, childName) (sec-closesbystarttag). -/
def closesByStartTag (p c : String) : Bool := (closers p).contains c

/-- An entry of the content model table (sec-content-model-table): the `direct`, `descendant`,
    `only` and `reset` lists (`only` is absent when the entry has none). -/
structure ContentRule where
  direct : List String := []
  descendant : List String := []
  only : Option (List String) := none
  reset : List String := []

/-- The content model table (sec-content-model-table), one entry per element name. -/
def contentTable : List (String × ContentRule) :=
  let heading : ContentRule := { descendant := ["h1", "h2", "h3", "h4", "h5", "h6"] }
  [("li", { direct := ["li"] }),
   ("dt", { descendant := ["dt", "dd"], reset := ["dl"] }),
   ("dd", { descendant := ["dt", "dd"], reset := ["dl"] }),
   ("p", { descendant := closers "p" }),
   ("rt", { descendant := ["rt", "rp"] }), ("rp", { descendant := ["rt", "rp"] }),
   ("optgroup", { descendant := ["optgroup"] }),
   ("option", { descendant := ["option", "optgroup"] }),
   ("thead", { direct := ["tbody", "tfoot"], only := some ["tr", "style", "script", "template"] }),
   ("tbody", { direct := ["tbody", "tfoot"], only := some ["tr", "style", "script", "template"] }),
   ("tfoot", { direct := ["tbody"], only := some ["tr", "style", "script", "template"] }),
   ("tr", { direct := ["tr", "tbody"], only := some ["th", "td", "style", "script", "template"] }),
   ("td", { direct := ["td", "th", "tr"] }), ("th", { direct := ["td", "th", "tr"] }),
   ("form", { descendant := ["form"] }), ("a", { descendant := ["a"] }),
   ("button", { descendant := ["button"] }),
   ("h1", heading), ("h2", heading), ("h3", heading), ("h4", heading), ("h5", heading),
   ("h6", heading),
   ("colgroup", { only := some ["col", "template"] }),
   ("table", { only := some ["caption", "colgroup", "tbody", "thead", "tfoot", "style", "script",
                             "template"] }),
   ("head", { only := some ["base", "basefont", "bgsound", "link", "meta", "title", "noscript",
                            "noframes", "style", "script", "template"] }),
   ("html", { only := some ["head", "body", "frameset"] }),
   ("frameset", { only := some ["frame"] })]

/-- The entry of an element name in the content model table (sec-content-model-table). -/
def contentRule (p : String) : Option ContentRule := contentTable.lookup p

/-- The names of step 5 of IsValidChild (sec-isvalidchild). -/
def tableOnlyNames : List String :=
  ["body", "caption", "col", "colgroup", "frameset", "frame", "head", "html", "thead", "tbody",
   "tfoot", "td", "th", "tr"]

/-- IsValidChild(child, parent) (sec-isvalidchild). -/
def isValidChild (child parent : String) : Bool :=
  if child.contains '-' || parent.contains '-' then true
  else if parent == "template" then true
  else match contentRule parent with
    | some r =>
      if r.direct.contains child || r.descendant.contains child then false
      else match r.only with
        | some l => l.contains child
        | none => !tableOnlyNames.contains child
    | none => !tableOnlyNames.contains child

/-- IsValidDescendant(child, ancestors) (sec-isvaliddescendant): `ancestors` are the names of the
    enclosing regular elements from the parent up to and including the ancestor being checked. -/
def isValidDescendant (child : String) (ancestors : List String) : Bool :=
  if child.contains '-' then true
  else match ancestors.getLast? with
    | none => true
    | some a => match contentRule a with
      | none => true
      | some r =>
        if !r.reset.isEmpty && ancestors.dropLast.any (fun m => m.contains '-' || r.reset.contains m)
        then true
        else !r.descendant.contains child

/-- The SVG element names (sec-namespaces). -/
def svgElementNames : List String :=
  ["altGlyph", "altGlyphDef", "altGlyphItem", "animate", "animateColor", "animateMotion",
   "animateTransform", "circle", "clipPath", "color-profile", "cursor", "defs", "desc", "discard",
   "ellipse", "feBlend", "feColorMatrix", "feComponentTransfer", "feComposite", "feConvolveMatrix",
   "feDiffuseLighting", "feDisplacementMap", "feDistantLight", "feDropShadow", "feFlood", "feFuncA",
   "feFuncB", "feFuncG", "feFuncR", "feGaussianBlur", "feImage", "feMerge", "feMergeNode",
   "feMorphology", "feOffset", "fePointLight", "feSpecularLighting", "feSpotLight", "feTile",
   "feTurbulence", "filter", "font", "font-face", "font-face-format", "font-face-name",
   "font-face-src", "font-face-uri", "foreignObject", "g", "glyph", "glyphRef", "hatch",
   "hatchpath", "hkern", "image", "line", "linearGradient", "marker", "mask", "mesh",
   "meshgradient", "meshpatch", "meshrow", "metadata", "missing-glyph", "mpath", "path",
   "pattern", "polygon", "polyline", "radialGradient", "rect", "set", "solidcolor", "stop", "svg",
   "switch", "symbol", "text", "textPath", "tref", "tspan", "unknown", "use", "view", "vkern"]

/-- The MathML element names (sec-namespaces). -/
def mathmlElementNames : List String :=
  ["annotation", "annotation-xml", "maction", "math", "merror", "mfrac", "mi", "mmultiscripts",
   "mn", "mo", "mover", "mpadded", "mphantom", "mprescripts", "mroot", "mrow", "ms", "mspace",
   "msqrt", "mstyle", "msub", "msubsup", "msup", "mtable", "mtd", "mtext", "mtr", "munder",
   "munderover", "semantics"]

/-- Whether a name is a void element name (sec-void-elements): one of the listed names
    (case-sensitively), or an ASCII case-insensitive match for `!doctype`. -/
def isVoidName (n : String) : Bool :=
  ["area", "base", "br", "col", "command", "embed", "hr", "img", "input", "keygen", "link", "meta",
   "param", "source", "track", "wbr"].contains n ||
  String.ofList (n.toList.map Char.toLower) == "!doctype"

/-- Where a binding name of the table of sec-bind-targets-table is valid: on the listed element
    names only, or on every bound element other than a component except the listed ones. -/
inductive BindValid where
  | on (names : List String)
  | anyBut (names : List String)

/-- The binding table (sec-bind-targets-table): the element names on which each binding name is
    valid; `none` for a name that is not a binding name of the table. -/
def bindTable : String → Option BindValid
  | "value" => some (.on ["input", "textarea", "select"])
  | "checked" | "indeterminate" | "group" | "files" => some (.on ["input"])
  | "innerHTML" | "innerText" | "textContent" => some (.anyBut ["svelte:window", "svelte:document"])
  | "open" => some (.on ["details"])
  | "focused" | "this" => some (.anyBut [])
  | "clientWidth" | "clientHeight" | "offsetWidth" | "offsetHeight"
  | "contentRect" | "contentBoxSize" | "borderBoxSize" | "devicePixelContentBoxSize" =>
    some (.anyBut ["svelte:window", "svelte:document"])
  | "currentTime" | "paused" | "volume" | "muted" | "playbackRate"
  | "duration" | "buffered" | "seekable" | "played" | "seeking" | "ended" | "readyState" =>
    some (.on ["audio", "video"])
  | "videoWidth" | "videoHeight" => some (.on ["video"])
  | "naturalWidth" | "naturalHeight" => some (.on ["img"])
  | "innerWidth" | "innerHeight" | "outerWidth" | "outerHeight" | "scrollX" | "scrollY"
  | "online" | "devicePixelRatio" => some (.on ["svelte:window"])
  | "activeElement" | "fullscreenElement" | "pointerLockElement" | "visibilityState" =>
    some (.on ["svelte:document"])
  | _ => none

/-- *warningCodes* of SvelteIgnoreCodes (sec-svelteignorecodes): the compile warning codes of
    Annex C (sec-diagnostics-catalogue-compile-warnings, with the accessibility codes of
    sec-a11y) and the listed runtime warning codes. -/
def warningCodes : List String :=
  ["a11y_accesskey", "a11y_aria_activedescendant_has_tabindex", "a11y_aria_attributes",
   "a11y_autocomplete_valid", "a11y_autofocus", "a11y_click_events_have_key_events",
   "a11y_consider_explicit_label", "a11y_distracting_elements", "a11y_figcaption_index",
   "a11y_figcaption_parent", "a11y_hidden", "a11y_img_redundant_alt",
   "a11y_incorrect_aria_attribute_type", "a11y_incorrect_aria_attribute_type_boolean",
   "a11y_incorrect_aria_attribute_type_id", "a11y_incorrect_aria_attribute_type_idlist",
   "a11y_incorrect_aria_attribute_type_integer", "a11y_incorrect_aria_attribute_type_token",
   "a11y_incorrect_aria_attribute_type_tokenlist", "a11y_incorrect_aria_attribute_type_tristate",
   "a11y_interactive_supports_focus", "a11y_invalid_attribute", "a11y_label_has_associated_control",
   "a11y_media_has_caption", "a11y_misplaced_role", "a11y_misplaced_scope", "a11y_missing_attribute",
   "a11y_missing_content", "a11y_mouse_events_have_key_events", "a11y_no_abstract_role",
   "a11y_no_interactive_element_to_noninteractive_role",
   "a11y_no_noninteractive_element_interactions",
   "a11y_no_noninteractive_element_to_interactive_role", "a11y_no_noninteractive_tabindex",
   "a11y_no_redundant_roles", "a11y_no_static_element_interactions", "a11y_positive_tabindex",
   "a11y_role_has_required_aria_props", "a11y_role_supports_aria_props",
   "a11y_role_supports_aria_props_implicit", "a11y_unknown_aria_attribute", "a11y_unknown_role",
   "attribute_avoid_is", "attribute_global_event_reference", "attribute_illegal_colon",
   "attribute_invalid_property_name", "attribute_quoted", "bidirectional_control_characters",
   "bind_invalid_each_rest", "block_empty", "component_name_lowercase", "css_unused_selector",
   "custom_element_props_identifier", "element_implicitly_closed",
   "element_invalid_self_closing_tag", "event_directive_deprecated", "export_let_unused",
   "legacy_code", "legacy_component_creation", "node_invalid_placement_ssr", "non_reactive_update",
   "options_deprecated_accessors", "options_deprecated_immutable", "options_missing_custom_element",
   "options_removed_enable_sourcemap", "options_removed_hydratable",
   "options_removed_loop_guard_timeout", "options_renamed_ssr_dom", "perf_avoid_inline_class",
   "perf_avoid_nested_class", "reactive_declaration_invalid_placement",
   "reactive_declaration_module_script_dependency", "script_context_deprecated",
   "script_unknown_attribute", "slot_element_deprecated", "state_referenced_locally",
   "store_rune_conflict", "svelte_component_deprecated", "svelte_element_invalid_this",
   "svelte_self_deprecated", "unknown_code",
   "await_waterfall", "await_reactivity_loss", "state_snapshot_uncloneable",
   "binding_property_non_reactive", "hydration_attribute_changed", "hydration_html_changed",
   "ownership_invalid_binding", "ownership_invalid_mutation"]

/-- The replacement of a word of a `svelte-ignore` comment (sec-svelteignorecodes): its entry in
    *legacyCodes*, or the word with every `-` replaced by `_`. -/
def ignoreReplacement (w : String) : String :=
  match Ctx.legacyCodes.lookup w with
  | some c => c
  | none => String.ofList (w.toList.map (fun c => if c == '-' then '_' else c))

/-- The words of the code list of a `svelte-ignore` comment in runes mode (step 2 of
    SvelteIgnoreCodes, sec-svelteignorecodes): the successive matches of `[\w$-]+`, up to the
    first one that no `,` immediately follows. These are the words that `Ctx.ignoreCodes` reads
    in runes mode. -/
def ignoreWords (data : String) : List String := Ctx.ignoreCodes true data

/-- The warning that SvelteIgnoreCodes emits for a word in runes mode (step 2.a.iii and 2.a.iv of
    sec-svelteignorecodes; markup.ignore.unknown-code, markup.ignore.legacy-code): none for a
    warning code, `legacy_code` when the replacement is a warning code, and `unknown_code`
    otherwise. -/
def ignoreWordCode (w : String) : Option XCode :=
  if warningCodes.contains w then none
  else if warningCodes.contains (ignoreReplacement w) then some .legacy_code
  else some .unknown_code

end SvelteStatic
