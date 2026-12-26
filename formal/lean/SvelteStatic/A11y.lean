/-
  Annex D.3 (SvelteStatic): the accessibility diagnostics (sec-a11y-diagnostics,
  spec/92-annex-c-diagnostics/01-a11y.md). Every rule of the clause is a decidable condition (a
  `Bool` function) over the abstract syntax of `SvelteCore`: the attribute model
  (sec-a11y-attribute-model), the abstract operations (sec-a11y-operations), the per-attribute
  checks (sec-a11y-per-attribute) and the element checks (sec-a11y-element-checks), over the
  checked elements of a component (sec-a11y-applicability), with the `svelte-ignore` comments
  that apply to each (a11y.ignore). A warning is a rule (`Rule`, one constructor per requirement)
  at a site (an attribute, a token of the `role` attribute, or the element); `elementWarnings`
  lists the warnings of one element and `a11yCheck` those of a component.

  JavaScript is not modelled: `String.prototype.toLowerCase`, ToNumber, `String.prototype.trim`,
  `String.prototype.split` with `/\s+/` and the tests of the regular expressions
  `/^\W*javascript:/i` and `/\b(image|picture|photo)\b/i` are the oracle `JsText` (parameters,
  never axioms). Only RoleTokens, whose separators and lowercasing the clause lists code point by
  code point (sec-a11y-roletokens), is computed here.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-a11y).
-/
import SvelteStatic.Checks
import SvelteStatic.A11yTables

namespace SvelteStatic.A11y

open SvelteCore

/-! ## The codes (sec-diagnostics-catalogue-compile-warnings, sec-a11y-diagnostics) -/

/-- The warning codes of sec-a11y-diagnostics (the codes of Annex C that start with `a11y_`).
    All of them are compile warnings (a11y.warning-only). -/
inductive A11yCode where
  | a11y_accesskey | a11y_aria_activedescendant_has_tabindex | a11y_aria_attributes
  | a11y_autocomplete_valid | a11y_autofocus | a11y_click_events_have_key_events
  | a11y_consider_explicit_label | a11y_distracting_elements | a11y_figcaption_index
  | a11y_figcaption_parent | a11y_hidden | a11y_img_redundant_alt
  | a11y_incorrect_aria_attribute_type | a11y_incorrect_aria_attribute_type_boolean
  | a11y_incorrect_aria_attribute_type_id | a11y_incorrect_aria_attribute_type_idlist
  | a11y_incorrect_aria_attribute_type_integer | a11y_incorrect_aria_attribute_type_token
  | a11y_incorrect_aria_attribute_type_tokenlist | a11y_incorrect_aria_attribute_type_tristate
  | a11y_interactive_supports_focus | a11y_invalid_attribute | a11y_label_has_associated_control
  | a11y_media_has_caption | a11y_misplaced_role | a11y_misplaced_scope | a11y_missing_attribute
  | a11y_missing_content | a11y_mouse_events_have_key_events | a11y_no_abstract_role
  | a11y_no_interactive_element_to_noninteractive_role
  | a11y_no_noninteractive_element_interactions
  | a11y_no_noninteractive_element_to_interactive_role | a11y_no_noninteractive_tabindex
  | a11y_no_redundant_roles | a11y_no_static_element_interactions | a11y_positive_tabindex
  | a11y_role_has_required_aria_props | a11y_role_supports_aria_props
  | a11y_role_supports_aria_props_implicit | a11y_unknown_aria_attribute | a11y_unknown_role
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The code as Annex C writes it (the constructor name). -/
def A11yCode.name (c : A11yCode) : String :=
  match Lean.toJson c with
  | .str s => s
  | _ => ""

/-- The severity of every code of the clause: a compile warning (a11y.warning-only). -/
def A11yCode.severity (_ : A11yCode) : Severity := .warning

/-! ## The oracle (ECMAScript string operations) -/

/-- The sign of a Number (ToNumber, ECMA-262): negative (including -∞), zero (+0 or -0) or
    positive (including +∞). -/
inductive Sign where
  | neg | zero | pos
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- What the rules read of ToNumber(v) for a String v (ECMA-262 StringToNumber): NaN, or a
    Number with whether it is an integral Number (finite with no fractional part) and its sign
    (a11y.aria-type.number, a11y.aria-type.integer, a11y.positive-tabindex,
    a11y.noninteractive-tabindex). -/
inductive NumClass where
  | nan
  | number (integral : Bool) (sign : Sign)
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The ECMAScript operations on strings that the rules use, as an oracle (ECMA-262 is an
    external standard: these are parameters of the model, never axioms):
    - `toLowerCase` is `String.prototype.toLowerCase` (a11y.attr.lowercase-name,
      a11y.aria-type.token, a11y.aria-type.tokenlist, sec-a11y-isvalidautocomplete);
    - `toNumber` is ToNumber of a String (a11y.aria-type.number, a11y.aria-type.integer,
      a11y.positive-tabindex, a11y.noninteractive-tabindex), up to its class `NumClass`;
    - `trim` is `String.prototype.trim` (sec-a11y-hascontent step 1.a,
      sec-a11y-isvalidautocomplete step 3);
    - `splitWs` is `String.prototype.split` with the regular expression `/\s+/`
      (a11y.aria-type.tokenlist, sec-a11y-isvalidautocomplete step 3);
    - `javascriptUrl` is whether a String matches `/^\W*javascript:/i` (a11y.invalid-attribute);
    - `redundantAltWord` is whether a String matches `/\b(image|picture|photo)\b/i`
      (a11y.img-redundant-alt). -/
structure JsText where
  toLowerCase : String → String
  toNumber : String → NumClass
  trim : String → String
  splitWs : String → List String
  javascriptUrl : String → Bool
  redundantAltWord : String → Bool

/-- `JsText` as data (sec-annex-d-static-executable): the answers for the strings of one
    component, computed by a JavaScript engine (tools/lean-check/a11y.js). For a string that the
    table does not list: it is lowercased in ASCII only, converts to NaN, is its own trim, splits
    into itself, and matches neither regular expression. The front end lists every string for
    which the answer differs from this default, among the attribute names, the texts of attribute
    values, the texts of text nodes, and the trimmed and lowercased forms of these. -/
structure TextTable where
  lower : List (String × String) := []
  numbers : List (String × NumClass) := []
  trims : List (String × String) := []
  splits : List (String × List String) := []
  javascriptUrls : List String := []
  redundantAlts : List String := []
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- ASCII lowercase of one code point (sec-a11y-roletokens step 1). -/
def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- The oracle that a table defines (sec-annex-d-static-executable). -/
def TextTable.toJsText (t : TextTable) : JsText where
  toLowerCase s := (t.lower.lookup s).getD (String.ofList (s.toList.map asciiLowerChar))
  toNumber s := (t.numbers.lookup s).getD .nan
  trim s := (t.trims.lookup s).getD s
  splitWs s := (t.splits.lookup s).getD [s]
  javascriptUrl s := t.javascriptUrls.contains s
  redundantAltWord s := t.redundantAlts.contains s

/-! ## RoleTokens (sec-a11y-roletokens) -/

/-- The list of substrings of `cs` obtained by splitting it at every maximal run of the code
    points for which `p` holds; a leading or trailing run produces an empty String at the start
    or end, and the empty list gives one empty String (sec-a11y-roletokens step 2; characterized
    by `SplitAt` in SvelteStatic/A11yTheorems.lean, `splitRuns_iff`). `cur` is the current token,
    reversed; `sep` whether the previous code point is in a run. -/
def splitRunsGo (p : Char → Bool) : List Char → List Char → Bool → List String
  | [], cur, _ => [String.ofList cur.reverse]
  | c :: cs, cur, sep =>
    if p c then
      if sep then splitRunsGo p cs cur true
      else String.ofList cur.reverse :: splitRunsGo p cs [] true
    else splitRunsGo p cs (c :: cur) false

/-- Splitting at maximal runs (`splitRunsGo`). -/
def splitRuns (p : Char → Bool) (s : String) : List String := splitRunsGo p s.toList [] false

/-- The code points that separate role tokens: U+0020, U+0009, U+000A, U+000D and U+000C
    (sec-a11y-roletokens step 2). -/
def isRoleSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 0x0C

/-- RoleTokens(value) (sec-a11y-roletokens, a11y.role.tokens). -/
def roleTokens (v : String) : List String :=
  splitRuns isRoleSpace (String.ofList (v.toList.map asciiLowerChar))

/-! ## The attribute model (sec-a11y-attribute-model) -/

/-- StaticValue of an attribute (sec-a11y-staticvalue): null, true or a String. -/
inductive SValue where
  | null
  | true_
  | str (s : String)
deriving Repr, DecidableEq, Inhabited

/-- StaticValue(attribute) (sec-a11y-staticvalue): null for an absent attribute; true for an
    attribute without value; the decoded text of a value that is exactly one text chunk; null for
    a value with an expression (a dynamic value, a11y.attr.dynamic). -/
def staticValue : Option Attribute → SValue
  | none => .null
  | some a => match a.value with
    | .boolean => .true_
    | .chunks _ [.text _ d _] => .str d
    | _ => .null

/-- StaticTextValue(attribute) (sec-a11y-staticvalue): StaticValue with null for true. -/
def staticTextValue (a : Option Attribute) : SValue :=
  match staticValue a with
  | .true_ => .null
  | v => v

/-- A checked element (sec-a11y-applicability) with its ancestors, innermost first (the
    constructs that enclose it, `Anc`, for ClosestElementAncestorIn). -/
structure Elem where
  e : Element
  anc : List Anc

namespace Elem

variable (E : Elem)

/-- Whether the element is a dynamic element, a `svelte:element` (a11y.scope.svelte-element). -/
def dynamic : Bool := E.e.form == .special .element

/-- The tag name (sec-a11y-attribute-model): the name as written, and `svelte:element` for a
    `svelte:element` (a11y.scope.svelte-element). -/
def tag : String := if E.dynamic then "svelte:element" else E.e.name

/-- The plain attributes, in source order (sec-a11y-attribute-model): the attributes for which
    IsEventAttribute (sec-iseventattribute) is false. -/
def plain : List Attribute :=
  E.e.attributes.filterMap (fun | .attribute a => if Ctx.isEventAttribute a then none else some a
                                | _ => none)

/-- The attribute named `n` (exact name, a11y.attr.exact-name), if any. -/
def attr (n : String) : Option Attribute := E.plain.find? (·.name == n)

/-- Whether the element has an attribute named `n` (sec-a11y-attribute-model,
    a11y.attr.exact-name). -/
def has (n : String) : Bool := E.plain.any (·.name == n)

/-- Whether the element has a spread (sec-a11y-attribute-model). -/
def hasSpread : Bool := E.e.attributes.any (fun | .spread .. => true | _ => false)

/-- The handler names (sec-a11y-attribute-model, a11y.attr.handlers): the names of the event
    attributes without their first two code points, and the event names of the `on:` directives. -/
def handlers : List String :=
  E.e.attributes.filterMap (fun
    | .attribute a => if Ctx.isEventAttribute a then some (dropChars a.name 2) else none
    | .directive d => if d.kind == .on then some d.name else none
    | _ => none)

/-- Whether some handler name is in `hs` (sec-a11y-handler-classes). -/
def handles (hs : List String) : Bool := E.handlers.any hs.contains

/-- Whether the element has a content-editable binding (sec-a11y-attribute-model). -/
def contentEditableBinding : Bool :=
  E.e.attributes.any (fun
    | .directive d => d.kind == .bind && ["textContent", "innerHTML", "innerText"].contains d.name
    | _ => false)

/-- StaticValue of the attribute named `n` (sec-a11y-staticvalue). -/
def sv (n : String) : SValue := staticValue (E.attr n)
/-- StaticTextValue of the attribute named `n` (sec-a11y-staticvalue). -/
def stv (n : String) : SValue := staticTextValue (E.attr n)

end Elem

/-! ## Implicit roles, interactivity, semantic role elements -/

/-- ImplicitRole(E) (sec-a11y-implicit-roles). -/
def implicitRole (E : Elem) : Option String :=
  if E.tag == "input" then
    match E.stv "type" with
    | .str t =>
      if t == "" then none
      else if E.has "list" && comboboxInputTypes.contains t then some "combobox"
      else inputTypeRoles.lookup t
    | _ => none
  else if E.tag == "menuitem" then
    match E.stv "type" with
    | .str "command" => some "menuitem"
    | .str "checkbox" => some "menuitemcheckbox"
    | .str "radio" => some "menuitemradio"
    | _ => none
  else elementRoles.lookup E.tag

/-- The interactivity of an element (sec-a11y-interactivity). -/
inductive Interactivity where
  | interactive | nonInteractive | static
deriving Repr, DecidableEq, Inhabited

/-- ElementInteractivity(E) (sec-a11y-interactivity): by tag name and attribute names only. -/
def interactivity (E : Elem) : Interactivity :=
  if ((E.tag == "a" || E.tag == "area") && E.has "href") || interactiveElements.contains E.tag then
    .interactive
  else if (E.tag == "section" && (E.has "aria-label" || E.has "aria-labelledby")) ||
      nonInteractiveElements.contains E.tag then .nonInteractive
  else .static

/-- IsSemanticRoleElement(role, E) (sec-a11y-semantic-role-elements). -/
def isSemanticRoleElement (role : String) (E : Elem) : Bool :=
  !E.dynamic && semanticRoleRows.any (fun (t, cond, roles) =>
    t == E.tag && roles.contains role &&
    match cond with
    | none => true
    | some (n, v) => E.sv n == .str v)

/-! ## Abstract operations (sec-a11y-operations) -/

/-- EffectiveRole(element) (sec-a11y-effectiverole, a11y.role.effective): none for null. -/
def effectiveRole (E : Elem) : Option String :=
  match E.stv "role" with
  | .str v =>
    match (roleTokens v).find? (fun t => isAriaRole t && !isAbstractRole t) with
    | some t => some t
    | none => some v
  | _ => none

/-- IsHiddenFromScreenReader(element) (sec-a11y-ishidden). -/
def isHidden (E : Elem) : Bool :=
  if !E.has "aria-hidden" then false
  else match E.sv "aria-hidden" with
    | .str v => v == "true"
    | _ => true

/-- HasDisabledAttribute(element) (sec-a11y-hasdisabled). -/
def hasDisabled (E : Elem) : Bool :=
  (match E.sv "disabled" with
   | .true_ => true
   | .str s => !s.isEmpty
   | .null => false) ||
  E.sv "aria-disabled" == .str "true"

/-- Whether an enclosing construct is skipped by ClosestElementAncestorIn: everything but a
    regular element and `svelte:element`; a legacy `slot` element (sec-classifyelement step 4,
    legacy.slot.shadowroot) and the `title` element of `svelte:head` (sec-classifyelement step 3)
    are not regular elements. `rest` are the constructs that enclose it. -/
def closestGo (names : List String) : List Anc → Bool
  | [] => false
  | .element (.special .element) _ _ :: _ => true
  | .element .regular n _ :: rest =>
    if Ctx.isSlotElement rest ⟨.regular, n, default, [], [], .endTag, default⟩ ||
       Ctx.isTitleElement rest ⟨.regular, n, default, [], [], .endTag, default⟩ then
      closestGo names rest
    else names.contains n
  | _ :: rest => closestGo names rest

/-- ClosestElementAncestorIn(element, names) (sec-a11y-closestancestor). -/
def closestAncestorIn (E : Elem) (names : List String) : Bool := closestGo names E.anc

/-- The ancestors of the children of an element (`Anc`). -/
def childAnc (e : Element) (anc : List Anc) : List Anc := Anc.element e.form e.name (attrNames e.attributes) :: anc

/-- Whether an element is a regular element in the sense of sec-element-classification given its
    ancestors: a regular element of the syntax that is neither a legacy `slot` element nor the
    `title` element of `svelte:head`. -/
def isRegular (anc : List Anc) (e : Element) : Bool :=
  e.form == .regular && !Ctx.isSlotElement anc e && !Ctx.isTitleElement anc e

/-- Whether an item of a start tag is an attribute named `n` (with any value). -/
def itemsHave (items : List AttrItem) (n : String) : Bool :=
  items.any (fun | .attribute a => a.name == n | _ => false)

mutual

/-- HasAccessibleContent over a list of child nodes whose ancestors are `anc`
    (sec-a11y-hascontent): whether some child counts as content. -/
def contentNodes (orc : JsText) (anc : List Anc) : List Node → Bool
  | [] => false
  | n :: ns => contentNode orc anc n || contentNodes orc anc ns

/-- Whether one child node counts as content (sec-a11y-hascontent step 1): text that is not
    white space only (`String.prototype.trim`, the oracle), a regular element or `svelte:element`
    by steps b.i to b.iv, and any other node. -/
def contentNode (orc : JsText) (anc : List Anc) : Node → Bool
  | .text t => !(orc.trim t.data).isEmpty
  | .comment _ => true
  | .element e => contentElement orc anc e
  | _ => true

/-- Steps 1.b.i to 1.b.iv of HasAccessibleContent for an element child (sec-a11y-hascontent). -/
def contentElement (orc : JsText) (anc : List Anc) : Element → Bool
  | ⟨form, name, nsp, attrs, children, ending, sp⟩ =>
    let e : Element := ⟨form, name, nsp, attrs, children, ending, sp⟩
    if isRegular anc e || form == .special .element then
      let tag := if form == .special .element then "svelte:element" else name
      if itemsHave attrs "popover" then false
      else if tag == "img" && itemsHave attrs "alt" then true
      else if tag == "selectedcontent" then true
      else contentNodes orc (Anc.element form name (attrNames attrs) :: anc) children
    else true

end

/-- HasAccessibleContent(element) (sec-a11y-hascontent). -/
def hasContent (orc : JsText) (E : Elem) : Bool := contentNodes orc (childAnc E.e E.anc) E.e.children

mutual

/-- Whether some node of a list, or a descendant of one at any depth (inside elements, blocks,
    snippets and the children of components), satisfies `p`. -/
def anyDesc (p : Node → Bool) : List Node → Bool
  | [] => false
  | n :: ns => p n || anyIn p n || anyDesc p ns

/-- Whether a descendant of a node satisfies `p`. -/
def anyIn (p : Node → Bool) : Node → Bool
  | .element e => anyInElement p e
  | .ifBlock b => anyInIf p b
  | .eachBlock b => anyInEach p b
  | .awaitBlock b => anyInAwait p b
  | .keyBlock b => anyInKey p b
  | .snippetBlock b => anyInSnippet p b
  | _ => false

/-- The descendants of an element. -/
def anyInElement (p : Node → Bool) : Element → Bool
  | ⟨_, _, _, _, children, _, _⟩ => anyDesc p children

/-- The descendants of an if block. -/
def anyInIf (p : Node → Bool) : IfBlock → Bool
  | ⟨branches, alternate, _⟩ => anyInBranches p branches || anyInOpt p alternate

/-- The descendants of the branches of an if block. -/
def anyInBranches (p : Node → Bool) : List IfBranch → Bool
  | [] => false
  | b :: bs => anyInBranch p b || anyInBranches p bs

/-- The descendants of a branch. -/
def anyInBranch (p : Node → Bool) : IfBranch → Bool
  | ⟨_, body, _⟩ => anyDesc p body

/-- The descendants of an optional fragment. -/
def anyInOpt (p : Node → Bool) : Option (List Node) → Bool
  | none => false
  | some ns => anyDesc p ns

/-- The descendants of an each block. -/
def anyInEach (p : Node → Bool) : EachBlock → Bool
  | ⟨_, _, _, _, body, fallback, _⟩ => anyDesc p body || anyInOpt p fallback

/-- The descendants of an await block. -/
def anyInAwait (p : Node → Bool) : AwaitBlock → Bool
  | ⟨_, pending, th, ca, _⟩ => anyInOpt p pending || anyInClause p th || anyInClause p ca

/-- The descendants of a clause of an await block. -/
def anyInClause (p : Node → Bool) : Option AwaitClause → Bool
  | none => false
  | some ⟨_, body, _, _⟩ => anyDesc p body

/-- The descendants of a key block. -/
def anyInKey (p : Node → Bool) : KeyBlock → Bool
  | ⟨_, body, _⟩ => anyDesc p body

/-- The descendants of a snippet block. -/
def anyInSnippet (p : Node → Bool) : SnippetBlock → Bool
  | ⟨_, _, _, body, _⟩ => anyDesc p body

end

/-- Whether a node is a labelable descendant (sec-a11y-haslabelable): a `svelte:element`, a
    component, a render tag, an element of the syntax named `slot` (a legacy `slot` element or a
    regular one), or a regular element whose tag name is a labelable element. -/
def labelableNode : Node → Bool
  | .element e =>
    e.form == .special .element || e.form == .component ||
    (e.form == .regular && (e.name == "slot" || labelableElements.contains e.name))
  | .renderTag _ => true
  | _ => false

/-- HasLabelableDescendant(element) (sec-a11y-haslabelable). -/
def hasLabelableDescendant (E : Elem) : Bool := anyDesc labelableNode E.e.children

/-- IsValidAutocomplete(value) (sec-a11y-isvalidautocomplete). -/
def isValidAutocomplete (orc : JsText) : SValue → Bool
  | .true_ => false
  | .null => true
  | .str v =>
    if v.isEmpty then true else
    let ts := orc.splitWs (orc.toLowerCase (orc.trim v))
    let drop (p : String → Bool) (ts : List String) : List String :=
      match ts with
      | t :: r => if p t then r else ts
      | [] => []
    let first (p : String → Bool) (ts : List String) : Bool := ts.head?.any p
    let ts := drop (·.startsWith "section-") ts
    let ts := drop addressTypeTokens.contains ts
    let rest : Option (List String) :=
      if first autofillFieldNameTokens.contains ts then some ts.tail
      else
        let ts := drop contactTypeTokens.contains ts
        if first contactFieldNameTokens.contains ts then some ts.tail else none
    match rest with
    | none => false
    | some ts => (drop (· == "webauthn") ts).isEmpty

/-! ## The rules -/

/-- The rules of the clause, one per requirement (sec-a11y-per-attribute,
    sec-a11y-element-checks). `Rule.req` is the requirement id and `Rule.code` the code it emits. -/
inductive Rule where
  -- per attribute: ARIA attributes (sec-a11y-aria-checks)
  | ariaAttributes | unknownAriaAttribute | hidden | ariaActivedescendant
  -- per attribute: ARIA attribute values (sec-a11y-aria-value)
  | typeString | typeNumber | typeBoolean | typeIdlist | typeInteger | typeToken | typeTokenlist
  | typeTristate
  -- per attribute: role (sec-a11y-role-checks)
  | misplacedRole
  -- per token of role (sec-a11y-role-checks)
  | noAbstractRole | unknownRole | redundantRole | redundantRoleNested | requiredProps
  | interactiveSupportsFocus | interactiveToNoninteractive | noninteractiveToInteractive
  -- per attribute: other attributes (sec-a11y-other-attribute-checks)
  | accesskey | autofocus | misplacedScope | positiveTabindex
  -- per attribute: role and property rules (sec-a11y-role-property-checks)
  | supportsPropsExplicit | supportsPropsImplicit
  -- per element: interaction rules (sec-a11y-interaction-checks)
  | clickEvents | noninteractiveTabindex | noninteractiveInteractions | staticInteractions
  | mouseover | mouseout
  -- per element: element-specific rules (sec-a11y-element-specific-checks)
  | considerExplicitLabel | invalidAttribute | missingHref | missingInputImage | autocomplete
  | imgRedundantAlt | labelControl | mediaCaption | figcaptionParent | figcaptionIndex
  | missingRequired | distracting | missingContent
deriving Repr, DecidableEq, Inhabited

namespace Rule

/-- The requirement that a rule models (sec-a11y-diagnostics). -/
def req : Rule → String
  | ariaAttributes => "a11y.aria-attributes"
  | unknownAriaAttribute => "a11y.unknown-aria-attribute"
  | hidden => "a11y.hidden"
  | ariaActivedescendant => "a11y.aria-activedescendant"
  | typeString => "a11y.aria-type.string"
  | typeNumber => "a11y.aria-type.number"
  | typeBoolean => "a11y.aria-type.boolean"
  | typeIdlist => "a11y.aria-type.idlist"
  | typeInteger => "a11y.aria-type.integer"
  | typeToken => "a11y.aria-type.token"
  | typeTokenlist => "a11y.aria-type.tokenlist"
  | typeTristate => "a11y.aria-type.tristate"
  | misplacedRole => "a11y.misplaced-role"
  | noAbstractRole => "a11y.no-abstract-role"
  | unknownRole => "a11y.unknown-role"
  | redundantRole => "a11y.redundant-role"
  | redundantRoleNested => "a11y.redundant-role.nested"
  | requiredProps => "a11y.required-props"
  | interactiveSupportsFocus => "a11y.interactive-supports-focus"
  | interactiveToNoninteractive => "a11y.interactive-to-noninteractive"
  | noninteractiveToInteractive => "a11y.noninteractive-to-interactive"
  | accesskey => "a11y.accesskey"
  | autofocus => "a11y.autofocus"
  | misplacedScope => "a11y.misplaced-scope"
  | positiveTabindex => "a11y.positive-tabindex"
  | supportsPropsExplicit => "a11y.supports-props.explicit"
  | supportsPropsImplicit => "a11y.supports-props.implicit"
  | clickEvents => "a11y.click-events"
  | noninteractiveTabindex => "a11y.noninteractive-tabindex"
  | noninteractiveInteractions => "a11y.noninteractive-interactions"
  | staticInteractions => "a11y.static-interactions"
  | mouseover => "a11y.mouse-events.mouseover"
  | mouseout => "a11y.mouse-events.mouseout"
  | considerExplicitLabel => "a11y.consider-explicit-label"
  | invalidAttribute => "a11y.invalid-attribute"
  | missingHref => "a11y.missing-attribute.href"
  | missingInputImage => "a11y.missing-attribute.input-image"
  | autocomplete => "a11y.autocomplete"
  | imgRedundantAlt => "a11y.img-redundant-alt"
  | labelControl => "a11y.label-control"
  | mediaCaption => "a11y.media-caption"
  | figcaptionParent => "a11y.figcaption-parent"
  | figcaptionIndex => "a11y.figcaption-index"
  | missingRequired => "a11y.missing-attribute.required"
  | distracting => "a11y.distracting"
  | missingContent => "a11y.missing-content"

/-- The code that a rule emits (sec-a11y-diagnostics). -/
def code : Rule → A11yCode
  | ariaAttributes => .a11y_aria_attributes
  | unknownAriaAttribute => .a11y_unknown_aria_attribute
  | hidden => .a11y_hidden
  | ariaActivedescendant => .a11y_aria_activedescendant_has_tabindex
  | typeString => .a11y_incorrect_aria_attribute_type
  | typeNumber => .a11y_incorrect_aria_attribute_type
  | typeBoolean => .a11y_incorrect_aria_attribute_type_boolean
  | typeIdlist => .a11y_incorrect_aria_attribute_type_idlist
  | typeInteger => .a11y_incorrect_aria_attribute_type_integer
  | typeToken => .a11y_incorrect_aria_attribute_type_token
  | typeTokenlist => .a11y_incorrect_aria_attribute_type_tokenlist
  | typeTristate => .a11y_incorrect_aria_attribute_type_tristate
  | misplacedRole => .a11y_misplaced_role
  | noAbstractRole => .a11y_no_abstract_role
  | unknownRole => .a11y_unknown_role
  | redundantRole => .a11y_no_redundant_roles
  | redundantRoleNested => .a11y_no_redundant_roles
  | requiredProps => .a11y_role_has_required_aria_props
  | interactiveSupportsFocus => .a11y_interactive_supports_focus
  | interactiveToNoninteractive => .a11y_no_interactive_element_to_noninteractive_role
  | noninteractiveToInteractive => .a11y_no_noninteractive_element_to_interactive_role
  | accesskey => .a11y_accesskey
  | autofocus => .a11y_autofocus
  | misplacedScope => .a11y_misplaced_scope
  | positiveTabindex => .a11y_positive_tabindex
  | supportsPropsExplicit => .a11y_role_supports_aria_props
  | supportsPropsImplicit => .a11y_role_supports_aria_props_implicit
  | clickEvents => .a11y_click_events_have_key_events
  | noninteractiveTabindex => .a11y_no_noninteractive_tabindex
  | noninteractiveInteractions => .a11y_no_noninteractive_element_interactions
  | staticInteractions => .a11y_no_static_element_interactions
  | mouseover => .a11y_mouse_events_have_key_events
  | mouseout => .a11y_mouse_events_have_key_events
  | considerExplicitLabel => .a11y_consider_explicit_label
  | invalidAttribute => .a11y_invalid_attribute
  | missingHref => .a11y_missing_attribute
  | missingInputImage => .a11y_missing_attribute
  | autocomplete => .a11y_autocomplete_valid
  | imgRedundantAlt => .a11y_img_redundant_alt
  | labelControl => .a11y_label_has_associated_control
  | mediaCaption => .a11y_media_has_caption
  | figcaptionParent => .a11y_figcaption_parent
  | figcaptionIndex => .a11y_figcaption_index
  | missingRequired => .a11y_missing_attribute
  | distracting => .a11y_distracting_elements
  | missingContent => .a11y_missing_content

end Rule

/-- The rules made once per plain attribute (sec-a11y-per-attribute; the loop over the attributes
    of sec-a11y-role-property-checks). -/
def attrRules : List Rule :=
  [.ariaAttributes, .unknownAriaAttribute, .hidden, .ariaActivedescendant, .typeString,
   .typeNumber, .typeBoolean, .typeIdlist, .typeInteger, .typeToken, .typeTokenlist,
   .typeTristate, .misplacedRole, .accesskey, .autofocus, .misplacedScope, .positiveTabindex,
   .supportsPropsExplicit, .supportsPropsImplicit]

/-- The rules made once per token of a `role` attribute (sec-a11y-role-checks). -/
def tokenRules : List Rule :=
  [.noAbstractRole, .unknownRole, .redundantRole, .redundantRoleNested, .requiredProps,
   .interactiveSupportsFocus, .interactiveToNoninteractive, .noninteractiveToInteractive]

/-- The rules made once per element (sec-a11y-element-checks). -/
def elementRules : List Rule :=
  [.clickEvents, .noninteractiveTabindex, .noninteractiveInteractions, .staticInteractions,
   .mouseover, .mouseout, .considerExplicitLabel, .invalidAttribute, .missingHref,
   .missingInputImage, .autocomplete, .imgRedundantAlt, .labelControl, .mediaCaption,
   .figcaptionParent, .figcaptionIndex, .missingRequired, .distracting, .missingContent]

/-- The value of an ARIA attribute for sec-a11y-aria-value: none for a dynamic value, the empty
    String for an attribute without value. -/
def ariaValue (a : Attribute) : Option String :=
  match staticValue (some a) with
  | .null => none
  | .true_ => some ""
  | .str s => some s

/-- The value-type check of an ARIA attribute (sec-a11y-aria-value): whether the value `v` of the
    ARIA attribute with lowercased name `n` violates its type `ty`, and the rule that reports it. -/
def typeRule : AriaType → Rule
  | .id | .string => .typeString
  | .number => .typeNumber
  | .boolean => .typeBoolean
  | .idlist => .typeIdlist
  | .integer => .typeInteger
  | .token => .typeToken
  | .tokenlist => .typeTokenlist
  | .tristate => .typeTristate

/-- Whether the value `v` is invalid for the type `ty` with allowed tokens `toks`
    (a11y.aria-type.string, a11y.aria-type.number, a11y.aria-type.boolean,
    a11y.aria-type.idlist, a11y.aria-type.integer, a11y.aria-type.token,
    a11y.aria-type.tokenlist, a11y.aria-type.tristate). -/
def invalidValue (orc : JsText) (ty : AriaType) (toks : List String) (v : String) : Bool :=
  match ty with
  | .id | .string | .idlist => v.isEmpty
  | .number => v.isEmpty || orc.toNumber v == .nan
  | .integer => v.isEmpty || !(match orc.toNumber v with | .number true _ => true | _ => false)
  | .boolean => !(v == "true" || v == "false")
  | .tristate => !(v == "true" || v == "false" || v == "mixed")
  | .token => !toks.contains (orc.toLowerCase v)
  | .tokenlist => (orc.splitWs (orc.toLowerCase v)).any (!toks.contains ·)

/-- *roleName* of sec-a11y-role-property-checks: the effective role if the element has an
    attribute named `role`, and the implicit role otherwise. -/
def roleName (E : Elem) : Option String := if E.has "role" then effectiveRole E else implicitRole E

/-- The condition of a per-attribute rule for the plain attribute `a` of `E`
    (sec-a11y-per-attribute, sec-a11y-role-property-checks); false for the other rules. -/
def attrHolds (orc : JsText) (E : Elem) (r : Rule) (a : Attribute) : Bool :=
  let n := orc.toLowerCase a.name
  let aria := n.startsWith "aria-"
  let typed (rule : Rule) : Bool := aria && match ariaAttribute? n, ariaValue a with
    | some (ty, toks), some v => typeRule ty == rule && invalidValue orc ty toks v
    | _, _ => false
  match r with
  -- a11y.aria-attributes
  | .ariaAttributes => aria && invisibleElements.contains E.tag
  -- a11y.unknown-aria-attribute
  | .unknownAriaAttribute => aria && !isAriaAttribute n
  -- a11y.hidden
  | .hidden => aria && n == "aria-hidden" && headingElements.contains E.tag
  -- a11y.aria-activedescendant
  | .ariaActivedescendant =>
    aria && n == "aria-activedescendant" && !E.dynamic && interactivity E != .interactive &&
      !E.has "tabindex" && !E.hasSpread
  -- sec-a11y-aria-value
  | .typeString | .typeNumber | .typeBoolean | .typeIdlist | .typeInteger | .typeToken
  | .typeTokenlist | .typeTristate => typed r
  -- a11y.misplaced-role
  | .misplacedRole => n == "role" && invisibleElements.contains E.tag
  -- a11y.accesskey
  | .accesskey => n == "accesskey"
  -- a11y.autofocus
  | .autofocus => n == "autofocus" && E.tag != "dialog" && !closestAncestorIn E ["dialog"]
  -- a11y.misplaced-scope
  | .misplacedScope => n == "scope" && !E.dynamic && E.tag != "th"
  -- a11y.positive-tabindex
  | .positiveTabindex => n == "tabindex" && (match staticValue (some a) with
    | .null => false
    | .true_ => true
    | .str s => orc.toNumber s matches .number _ .pos)
  -- a11y.supports-props.explicit, a11y.supports-props.implicit
  | .supportsPropsExplicit | .supportsPropsImplicit =>
    (r == .supportsPropsExplicit) == E.has "role" &&
    (match roleName E with
     | some role => isAriaRole role && isAriaAttribute a.name &&
         !(supportedPropertiesOf role).contains a.name
     | none => false)
  | _ => false

/-- The tokens of the plain attribute `a` that the per-token checks examine
    (sec-a11y-role-checks): RoleTokens of its static value when its lowercased name is `role` and
    that value is a String, and none otherwise. -/
def tokensOf (orc : JsText) (a : Attribute) : List String :=
  if orc.toLowerCase a.name == "role" then
    match staticValue (some a) with
    | .str v => roleTokens v
    | _ => []
  else []

/-- The condition of a per-token rule for the token `t` of the `role` attribute of `E`
    (sec-a11y-role-checks); false for the other rules. -/
def tokenHolds (E : Elem) (r : Rule) (t : String) : Bool :=
  match r with
  -- a11y.no-abstract-role
  | .noAbstractRole => !t.isEmpty && isAbstractRole t
  -- a11y.unknown-role
  | .unknownRole => !t.isEmpty && !isAbstractRole t && !isAriaRole t
  -- a11y.redundant-role
  | .redundantRole =>
    implicitRole E == some t && !["ul", "ol", "li", "menu"].contains E.tag &&
      !((E.tag == "a" || E.tag == "area") && !E.has "href")
  -- a11y.redundant-role.nested
  | .redundantRoleNested =>
    nestedImplicitRoles.lookup E.tag == some t && !closestAncestorIn E ["section", "article"]
  -- a11y.required-props
  | .requiredProps =>
    !E.dynamic && !isSemanticRoleElement t E && !(requiredPropertiesOf t).isEmpty &&
      !E.hasSpread && (requiredPropertiesOf t).any (fun p => !E.has p)
  -- a11y.interactive-supports-focus
  | .interactiveSupportsFocus =>
    !E.hasSpread && !hasDisabled E && !isHidden E && isInteractiveRole t &&
      interactivity E == .static && !E.has "tabindex" && E.handles interactiveHandlers
  -- a11y.interactive-to-noninteractive
  | .interactiveToNoninteractive =>
    !E.hasSpread && interactivity E == .interactive && isNonInteractiveRole t
  -- a11y.noninteractive-to-interactive
  | .noninteractiveToInteractive =>
    !E.hasSpread && interactivity E == .nonInteractive && isInteractiveRole t &&
      !((interactiveRoleExceptions.lookup E.tag).getD []).contains t
  | _ => false

/-- *labelled* of sec-a11y-element-specific-checks. -/
def labelled (E : Elem) : Bool := E.has "aria-label" || E.has "aria-labelledby" || E.has "title"

/-- Whether `s` is a value that a11y.invalid-attribute reports: the empty String, `#`, or a
    match of `/^\W*javascript:/i` (the oracle). -/
def invalidHref (orc : JsText) (s : String) : Bool := s.isEmpty || s == "#" || orc.javascriptUrl s

/-- The first child node of an element that is a regular element named `track`
    (a11y.media-caption). -/
def firstTrack (e : Element) : Option Element :=
  e.children.findSome? (fun | .element c => if c.form == .regular && c.name == "track" then some c else none
                            | _ => none)

/-- *children* of a11y.figcaption-index: the child nodes without comments and without text nodes
    that contain only U+0020, U+0009, U+000D and U+000A. -/
def figureChildren (e : Element) : List Node :=
  e.children.filter (fun
    | .comment _ => false
    | .text t => !t.data.toList.all (fun c => c == ' ' || c == '\t' || c == '\r' || c == '\n')
    | _ => true)

/-- Whether a node is a regular element named `figcaption` (a11y.figcaption-index). -/
def isFigcaption : Node → Bool
  | .element c => c.form == .regular && c.name == "figcaption"
  | _ => false

/-- The condition of a per-element rule (sec-a11y-element-checks); false for the other rules. -/
def elementHolds (orc : JsText) (E : Elem) (r : Rule) : Bool :=
  let eff := effectiveRole E
  let effIs (p : String → Bool) : Bool := eff.any p
  match r with
  -- a11y.click-events
  | .clickEvents =>
    E.handlers.contains "click" && !E.handles keyHandlers && !E.dynamic && !isHidden E &&
      (!E.has "role" || effIs (fun r => !isPresentationRole r)) &&
      interactivity E != .interactive && !E.hasSpread
  -- a11y.noninteractive-tabindex
  | .noninteractiveTabindex =>
    !E.dynamic && interactivity E != .interactive && !effIs isInteractiveRole && E.has "tabindex" &&
      (match E.stv "tabindex" with
       | .str s => (orc.toNumber s matches .number _ .zero | .number _ .pos)
       | _ => true)
  -- a11y.noninteractive-interactions
  | .noninteractiveInteractions =>
    !E.hasSpread && !E.has "contenteditable" && !isHidden E && !effIs isPresentationRole &&
      ((interactivity E != .interactive && effIs isNonInteractiveRole) ||
       (interactivity E == .nonInteractive && !E.has "role")) &&
      E.handles recommendedHandlers
  -- a11y.static-interactions
  | .staticInteractions =>
    !E.hasSpread && (!E.has "role" || eff.isSome) && !isHidden E && interactivity E == .static &&
      !effIs (fun r => isInteractiveRole r || isNonInteractiveRole r || isAbstractRole r) &&
      E.handles interactiveHandlers
  -- a11y.mouse-events.mouseover
  | .mouseover =>
    !E.hasSpread && E.handlers.contains "mouseover" && !E.handlers.contains "focus" &&
      !E.handlers.contains "focusin"
  -- a11y.mouse-events.mouseout
  | .mouseout =>
    !E.hasSpread && E.handlers.contains "mouseout" && !E.handlers.contains "blur" &&
      !E.handlers.contains "focusout"
  -- a11y.consider-explicit-label
  | .considerExplicitLabel =>
    (E.tag == "a" || E.tag == "button") && !E.hasSpread && !labelled E && !hasContent orc E &&
      E.sv "aria-hidden" != .str "true" && E.sv "inert" == .null
  -- a11y.invalid-attribute
  | .invalidAttribute =>
    E.tag == "a" &&
    (match (if E.has "href" then E.attr "href" else E.attr "xlink:href") with
     | some h => (match staticTextValue (some h) with
       | .str s => invalidHref orc s
       | _ => false)
     | none => false)
  -- a11y.missing-attribute.href
  | .missingHref =>
    E.tag == "a" && !E.has "href" && !E.has "xlink:href" && !E.hasSpread &&
      (E.sv "id" == .null || E.sv "id" == .str "") &&
      (E.sv "name" == .null || E.sv "name" == .str "") && E.sv "aria-disabled" != .str "true"
  -- a11y.missing-attribute.input-image
  | .missingInputImage =>
    E.tag == "input" && E.stv "type" == .str "image" && !E.hasSpread &&
      !E.has "alt" && !E.has "aria-label" && !E.has "aria-labelledby"
  -- a11y.autocomplete
  | .autocomplete =>
    E.tag == "input" && E.has "type" && E.has "autocomplete" &&
      !isValidAutocomplete orc (E.sv "autocomplete")
  -- a11y.img-redundant-alt
  | .imgRedundantAlt =>
    E.tag == "img" && E.sv "aria-hidden" != .true_ && E.sv "aria-hidden" != .str "true" &&
      !E.hasSpread &&
      (match E.stv "alt" with
       | .str s => !s.isEmpty && orc.redundantAltWord s
       | _ => false)
  -- a11y.label-control
  | .labelControl => E.tag == "label" && !E.hasSpread && !E.has "for" && !hasLabelableDescendant E
  -- a11y.media-caption
  | .mediaCaption =>
    E.tag == "video" && !E.hasSpread && !E.has "muted" && E.sv "aria-hidden" != .str "true" &&
      E.has "src" &&
      !(match firstTrack E.e with
        | some tr => let T : Elem := ⟨tr, childAnc E.e E.anc⟩
          T.hasSpread || T.sv "kind" == .str "captions"
        | none => false)
  -- a11y.figcaption-parent
  | .figcaptionParent => E.tag == "figcaption" && !closestAncestorIn E ["figure"]
  -- a11y.figcaption-index
  | .figcaptionIndex =>
    E.tag == "figure" &&
    (let ch := figureChildren E.e
     match ch.findIdx? isFigcaption with
     | some i => i != 0 && i + 1 != ch.length
     | none => false)
  -- a11y.missing-attribute.required
  | .missingRequired =>
    !E.hasSpread && E.tag != "a" &&
    (match requiredAttributes.lookup E.tag with
     | some rs => rs.all (fun n => !E.has n)
     | none => false)
  -- a11y.distracting
  | .distracting => distractingElements.contains E.tag
  -- a11y.missing-content
  | .missingContent =>
    headingElements.contains E.tag && !E.hasSpread && !labelled E && !E.contentEditableBinding &&
      !hasContent orc E
  | _ => false

/-! ## The warnings of one element -/

/-- Where a rule applies: the `i`-th plain attribute, the `j`-th token of the `i`-th plain
    attribute, or the element. -/
inductive Site where
  | attr (i : Nat)
  | token (i j : Nat)
  | element
deriving Repr, DecidableEq, Inhabited

/-- The warnings of a checked element (sec-a11y-per-attribute, sec-a11y-element-checks): each a
    rule and its site. -/
def elementWarnings (orc : JsText) (E : Elem) : List (Rule × Site) :=
  (E.plain.zipIdx.flatMap fun (a, i) =>
    attrRules.filterMap (fun r => if attrHolds orc E r a then some (r, .attr i) else none) ++
    (tokensOf orc a).zipIdx.flatMap fun (t, j) =>
      tokenRules.filterMap (fun r => if tokenHolds E r t then some (r, .token i j) else none)) ++
  elementRules.filterMap (fun r => if elementHolds orc E r then some (r, .element) else none)

/-! ## The checked elements of a component (sec-a11y-applicability) -/

/-- A checked element with the data of the `svelte-ignore` comments that apply to it
    (sec-svelte-ignore-scope; their codes depend on the mode, a11y.mode-independent). -/
structure Occ where
  elem : Elem
  ignores : List String

/-- Whether an element of the syntax with ancestors `anc` is a checked element
    (a11y.scope.elements, a11y.scope.svelte-element, a11y.scope.not-components): a regular element
    (not a legacy `slot` element, not the `title` element of `svelte:head`) or a
    `svelte:element`. -/
def isChecked (anc : List Anc) (e : Element) : Bool := isRegular anc e || e.form == .special .element

mutual

/-- The checked elements of a list of nodes with ancestors `anc`, inherited ignore data `ign`, and
    the data `pend` of the `svelte-ignore` comments since the last node that is neither a comment
    nor a text node (sec-svelte-ignore-scope; as `visitNodes` of SvelteStatic/Analysis.lean). -/
def occNodes (anc : List Anc) (ign pend : List String) : List Node → List Occ
  | [] => []
  | n :: ns =>
    match n with
    | .comment cm => occNodes anc ign (if isIgnoreComment cm.data then pend ++ [cm.data] else pend) ns
    | .text _ => occNodes anc ign pend ns
    | _ => occNode anc (ign ++ pend) n ++ occNodes anc ign [] ns

/-- The checked elements of a node and its descendants. -/
def occNode (anc : List Anc) (ign : List String) : Node → List Occ
  | .element e => occElement anc ign e
  | .ifBlock b => occIf (Anc.block .if_ :: anc) ign b
  | .eachBlock b => occEach (Anc.block .each :: anc) ign b
  | .awaitBlock b => occAwait (Anc.block .await :: anc) ign b
  | .keyBlock b => occKey (Anc.block .key :: anc) ign b
  | .snippetBlock b => occSnippet (Anc.block .snippet :: anc) ign b
  | _ => []

/-- An element: itself if it is checked, and its content. -/
def occElement (anc : List Anc) (ign : List String) : Element → List Occ
  | ⟨form, name, nsp, attrs, children, ending, sp⟩ =>
    let e : Element := ⟨form, name, nsp, attrs, children, ending, sp⟩
    (if isChecked anc e then [⟨⟨e, anc⟩, ign⟩] else []) ++
      occNodes (Anc.element form name (attrNames attrs) :: anc) ign [] children

/-- An if block. -/
def occIf (anc : List Anc) (ign : List String) : IfBlock → List Occ
  | ⟨branches, alternate, _⟩ => occBranches anc ign branches ++ occOpt anc ign alternate

/-- The branches of an if block. -/
def occBranches (anc : List Anc) (ign : List String) : List IfBranch → List Occ
  | [] => []
  | b :: bs => occBranch anc ign b ++ occBranches anc ign bs

/-- A branch of an if block. -/
def occBranch (anc : List Anc) (ign : List String) : IfBranch → List Occ
  | ⟨_, body, _⟩ => occNodes anc ign [] body

/-- An optional fragment. -/
def occOpt (anc : List Anc) (ign : List String) : Option (List Node) → List Occ
  | none => []
  | some ns => occNodes anc ign [] ns

/-- An each block. -/
def occEach (anc : List Anc) (ign : List String) : EachBlock → List Occ
  | ⟨_, _, _, _, body, fallback, _⟩ => occNodes anc ign [] body ++ occOpt anc ign fallback

/-- An await block. -/
def occAwait (anc : List Anc) (ign : List String) : AwaitBlock → List Occ
  | ⟨_, pending, th, ca, _⟩ => occOpt anc ign pending ++ occClause anc ign th ++ occClause anc ign ca

/-- A clause of an await block. -/
def occClause (anc : List Anc) (ign : List String) : Option AwaitClause → List Occ
  | none => []
  | some ⟨_, body, _, _⟩ => occNodes anc ign [] body

/-- A key block. -/
def occKey (anc : List Anc) (ign : List String) : KeyBlock → List Occ
  | ⟨_, body, _⟩ => occNodes anc ign [] body

/-- A snippet block. -/
def occSnippet (anc : List Anc) (ign : List String) : SnippetBlock → List Occ
  | ⟨_, _, _, body, _⟩ => occNodes anc ign [] body

end

/-- The checked elements of a component, in document order (sec-a11y-applicability). -/
def checkedElements (c : Component) : List Occ := occNodes [] [] [] c.fragment

/-! ## The warnings of a component -/

/-- A warning of the clause: its code and the span of the checked element whose checks produce it
    (a11y.ignore; positions are implementation-defined, sec-annex-e-annex-c-diagnostics). -/
structure A11yDiag where
  code : A11yCode
  span : Span
deriving Repr, DecidableEq, Inhabited

/-- A warning before `svelte-ignore` comments are applied: the rule, its site, the checked
    element, and the data of the comments that apply to it. -/
structure RawWarning where
  rule : Rule
  site : Site
  span : Span
  ignores : List String

/-- The warnings of the checks of every checked element, before `svelte-ignore` comments are
    applied (sec-a11y-diagnostics). It does not depend on the compile options or the mode
    (a11y.mode-independent). -/
def a11yRaw (orc : JsText) (c : Component) : List RawWarning :=
  (checkedElements c).flatMap (fun o =>
    (elementWarnings orc o.elem).map (fun (r, s) => ⟨r, s, o.elem.e.span, o.ignores⟩))

/-- Whether the `svelte-ignore` comments with data `ign` suppress `code` in the mode `runes`
    (SvelteIgnoreCodes, sec-svelteignorecodes; a11y.ignore). -/
def ignored (runes : Bool) (ign : List String) (code : A11yCode) : Bool :=
  (ign.flatMap (Ctx.ignoreCodes runes)).contains code.name

/-- The result of ComponentRendererModule (sec-componentrenderermodule): unset, null, or a
    renderer module (a String). -/
inductive RendererModule where
  | unset | null | module (s : String)
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The value of the `experimental.customRenderer` compile option (sec-componentrenderermodule
    steps 1-6): absent, `true`, a String, or a function with the result of its call (a String or
    null). -/
inductive RendererOption where
  | unset | true_ | module (s : String) | function (result : Option String)
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- ComponentRendererModule(component, options) (sec-componentrenderermodule): step 3 reads the
    `customRenderer` attribute of `<svelte:options>` (a String, or null for any other value, which
    options.element.custom-renderer-value rejects). -/
def rendererModule (syn : JsSyntax) (opt : RendererOption) (c : Component) : RendererModule :=
  match opt with
  | .unset => .unset
  | _ =>
    let attr := c.options.findSome? (fun e => e.attributes.findSome? (fun
      | .attribute a => if a.name == "customRenderer" then some a else none
      | _ => none))
    match attr with
    | some a =>
      match a.value.chunkList with
      | [.text _ d _] => .module d
      | [.expression e _] =>
        match syn.bareShape e with
        | .literal (.string s) => .module s
        | _ => .null
      | _ => .null
    | none =>
      match opt with
      | .module s => .module s
      | .function (some s) => .module s
      | _ => .null

/-- The accessibility warnings of a component in the mode `runes` for the renderer `ren`
    (sec-a11y-diagnostics): none for a custom renderer module (a11y.scope.custom-renderer), and
    otherwise the warnings of `a11yRaw` that the `svelte-ignore` comments of their element do not
    suppress (a11y.ignore). -/
def a11yWarnings (runes : Bool) (orc : JsText) (ren : RendererModule) (c : Component) :
    List A11yDiag :=
  match ren with
  | .module _ => []
  | _ => (a11yRaw orc c).filterMap (fun w =>
      if ignored runes w.ignores w.rule.code then none else some ⟨w.rule.code, w.span⟩)

/-- The warnings that are reported when the `warningFilter` compile option
    (sec-compile-options) returns `keep d` for the warning `d` (a11y.warning-filter): the others
    are not reported. The filter is a JavaScript function, so `keep` is a parameter. -/
def a11yReported (keep : A11yDiag → Bool) (ds : List A11yDiag) : List A11yDiag := ds.filter keep

/-- The accessibility warnings of a component (sec-a11y-diagnostics), in the mode that
    DetermineComponentMode gives (sec-determinecomponentmode; it selects how `svelte-ignore`
    comments are read, a11y.mode-independent). -/
def a11yCheck (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (orc : JsText)
    (opt : RendererOption) (c : Component) : List A11yDiag :=
  a11yWarnings (determineMode syn st o c == .runes) orc (rendererModule syn opt c) c

end SvelteStatic.A11y
