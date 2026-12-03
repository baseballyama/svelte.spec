/-
  Annex D.3 (SvelteStatic): the tables of the accessibility diagnostics (sec-a11y-tables,
  spec/92-annex-c-diagnostics/01-a11y.md) as data: the ARIA attributes with their value types and
  allowed tokens (sec-a11y-aria-attributes), the ARIA roles and their classes
  (sec-a11y-aria-roles), required and supported properties (sec-a11y-required-properties,
  sec-a11y-supported-properties), implicit roles (sec-a11y-implicit-roles), element interactivity
  (sec-a11y-interactivity), semantic role elements (sec-a11y-semantic-role-elements), event
  handler classes (sec-a11y-handler-classes), the other element sets (sec-a11y-element-sets) and
  the autofill tokens (sec-a11y-autofill-tokens). Each table is transcribed from the clause, in
  its order; `SvelteStatic/A11yTheorems.lean` proves the facts that the clause states about them
  (sizes, partitions, every role in exactly one row). The tables are normative and complete
  (sec-a11y-diagnostics); a name that a table does not list has no entry
  (a11y.prototype-names), which a lookup in a list gives.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-a11y).
-/

namespace SvelteStatic.A11y

/-! ## ARIA attributes (sec-a11y-aria-attributes) -/

/-- The value types of ARIA attributes (sec-a11y-aria-attributes, sec-a11y-aria-value). -/
inductive AriaType where
  | id | boolean | token | string | tristate | integer | idlist | tokenlist | number
deriving Repr, DecidableEq, Inhabited

/-- The ARIA attributes, with their value type and allowed tokens (sec-a11y-aria-attributes:
    "the 51 names in the following table"). -/
def ariaAttributes : List (String × AriaType × List String) :=
  [("aria-activedescendant", .id, []),
   ("aria-atomic", .boolean, []),
   ("aria-autocomplete", .token, ["inline", "list", "both", "none"]),
   ("aria-braillelabel", .string, []),
   ("aria-brailleroledescription", .string, []),
   ("aria-busy", .boolean, []),
   ("aria-checked", .tristate, []),
   ("aria-colcount", .integer, []),
   ("aria-colindex", .integer, []),
   ("aria-colspan", .integer, []),
   ("aria-controls", .idlist, []),
   ("aria-current", .token, ["page", "step", "location", "date", "time", "true", "false"]),
   ("aria-describedby", .idlist, []),
   ("aria-description", .string, []),
   ("aria-details", .id, []),
   ("aria-disabled", .boolean, []),
   ("aria-dropeffect", .tokenlist, ["copy", "execute", "link", "move", "none", "popup"]),
   ("aria-errormessage", .id, []),
   ("aria-expanded", .boolean, []),
   ("aria-flowto", .idlist, []),
   ("aria-grabbed", .boolean, []),
   ("aria-haspopup", .token, ["false", "true", "menu", "listbox", "tree", "grid", "dialog"]),
   ("aria-hidden", .boolean, []),
   ("aria-invalid", .token, ["grammar", "false", "spelling", "true"]),
   ("aria-keyshortcuts", .string, []),
   ("aria-label", .string, []),
   ("aria-labelledby", .idlist, []),
   ("aria-level", .integer, []),
   ("aria-live", .token, ["assertive", "off", "polite"]),
   ("aria-modal", .boolean, []),
   ("aria-multiline", .boolean, []),
   ("aria-multiselectable", .boolean, []),
   ("aria-orientation", .token, ["vertical", "undefined", "horizontal"]),
   ("aria-owns", .idlist, []),
   ("aria-placeholder", .string, []),
   ("aria-posinset", .integer, []),
   ("aria-pressed", .tristate, []),
   ("aria-readonly", .boolean, []),
   ("aria-relevant", .tokenlist, ["additions", "all", "removals", "text"]),
   ("aria-required", .boolean, []),
   ("aria-roledescription", .string, []),
   ("aria-rowcount", .integer, []),
   ("aria-rowindex", .integer, []),
   ("aria-rowspan", .integer, []),
   ("aria-selected", .boolean, []),
   ("aria-setsize", .integer, []),
   ("aria-sort", .token, ["ascending", "descending", "none", "other"]),
   ("aria-valuemax", .number, []),
   ("aria-valuemin", .number, []),
   ("aria-valuenow", .number, []),
   ("aria-valuetext", .string, [])]

/-- The names of the ARIA attributes (sec-a11y-aria-attributes). -/
def ariaAttributeNames : List String := ariaAttributes.map (·.1)

/-- Whether `n` is an ARIA attribute (sec-a11y-aria-attributes). -/
def isAriaAttribute (n : String) : Bool := ariaAttributeNames.contains n

/-- The value type and allowed tokens of the ARIA attribute `n`, if it is one
    (sec-a11y-aria-attributes). -/
def ariaAttribute? (n : String) : Option (AriaType × List String) :=
  (ariaAttributes.find? (·.1 == n)).map (·.2)

/-- The global ARIA properties (sec-a11y-aria-attributes). -/
def globalAriaProperties : List String :=
  ["aria-atomic", "aria-busy", "aria-controls", "aria-current", "aria-describedby", "aria-details",
   "aria-dropeffect", "aria-flowto", "aria-grabbed", "aria-hidden", "aria-keyshortcuts",
   "aria-label", "aria-labelledby", "aria-live", "aria-owns", "aria-relevant",
   "aria-roledescription"]

/-! ## ARIA roles (sec-a11y-aria-roles) -/

/-- The abstract roles (sec-a11y-aria-roles, 12 names). -/
def abstractRoles : List String :=
  ["command", "composite", "input", "landmark", "range", "roletype", "section", "sectionhead",
   "select", "structure", "widget", "window"]

/-- The interactive roles (sec-a11y-aria-roles, 38 names). -/
def interactiveRoles : List String :=
  ["alertdialog", "button", "cell", "checkbox", "columnheader", "combobox", "dialog",
   "doc-backlink", "doc-biblioref", "doc-glossref", "doc-noteref", "grid", "gridcell", "link",
   "listbox", "menu", "menubar", "menuitem", "menuitemcheckbox", "menuitemradio", "option",
   "radio", "radiogroup", "row", "rowheader", "scrollbar", "searchbox", "slider", "spinbutton",
   "switch", "tab", "tablist", "tabpanel", "textbox", "toolbar", "tree", "treegrid", "treeitem"]

/-- The non-interactive roles (sec-a11y-aria-roles, 88 names). -/
def nonInteractiveRoles : List String :=
  ["alert", "application", "article", "banner", "blockquote", "caption", "code", "complementary",
   "contentinfo", "definition", "deletion", "directory", "doc-abstract", "doc-acknowledgments",
   "doc-afterword", "doc-appendix", "doc-biblioentry", "doc-bibliography", "doc-chapter",
   "doc-colophon", "doc-conclusion", "doc-cover", "doc-credit", "doc-credits", "doc-dedication",
   "doc-endnote", "doc-endnotes", "doc-epigraph", "doc-epilogue", "doc-errata", "doc-example",
   "doc-footnote", "doc-foreword", "doc-glossary", "doc-index", "doc-introduction", "doc-notice",
   "doc-pagebreak", "doc-pagefooter", "doc-pageheader", "doc-pagelist", "doc-part", "doc-preface",
   "doc-prologue", "doc-pullquote", "doc-qna", "doc-subtitle", "doc-tip", "doc-toc", "document",
   "emphasis", "feed", "figure", "form", "graphics-document", "graphics-object",
   "graphics-symbol", "group", "heading", "img", "insertion", "list", "listitem", "log", "main",
   "mark", "marquee", "math", "meter", "navigation", "none", "note", "paragraph", "presentation",
   "progressbar", "region", "rowgroup", "search", "separator", "status", "strong", "subscript",
   "superscript", "table", "term", "time", "timer", "tooltip"]

/-- The ARIA roles (sec-a11y-aria-roles, 139 names): the three classes and `generic`. -/
def ariaRoles : List String := abstractRoles ++ interactiveRoles ++ nonInteractiveRoles ++ ["generic"]

/-- The presentation roles (sec-a11y-aria-roles). -/
def presentationRoles : List String := ["presentation", "none"]

/-- Whether `r` is an ARIA role (sec-a11y-aria-roles). -/
def isAriaRole (r : String) : Bool := ariaRoles.contains r
/-- Whether `r` is an abstract role (sec-a11y-aria-roles). -/
def isAbstractRole (r : String) : Bool := abstractRoles.contains r
/-- Whether `r` is an interactive role (sec-a11y-aria-roles). -/
def isInteractiveRole (r : String) : Bool := interactiveRoles.contains r
/-- Whether `r` is a non-interactive role (sec-a11y-aria-roles). -/
def isNonInteractiveRole (r : String) : Bool := nonInteractiveRoles.contains r
/-- Whether `r` is a presentation role (sec-a11y-aria-roles). -/
def isPresentationRole (r : String) : Bool := presentationRoles.contains r

/-! ### Required and supported properties (sec-a11y-required-properties, sec-a11y-supported-properties) -/

/-- The required properties of the roles that have any (sec-a11y-required-properties). -/
def requiredProperties : List (String × List String) :=
  [("checkbox", ["aria-checked"]),
   ("combobox", ["aria-controls", "aria-expanded"]),
   ("heading", ["aria-level"]),
   ("menuitemcheckbox", ["aria-checked"]),
   ("menuitemradio", ["aria-checked"]),
   ("meter", ["aria-valuenow"]),
   ("option", ["aria-selected"]),
   ("radio", ["aria-checked"]),
   ("scrollbar", ["aria-controls", "aria-valuenow"]),
   ("slider", ["aria-valuenow"]),
   ("switch", ["aria-checked"]),
   ("treeitem", ["aria-selected"])]

/-- The required properties of a role; a role not listed has none (sec-a11y-required-properties). -/
def requiredPropertiesOf (r : String) : List String := (requiredProperties.lookup r).getD []

/-- The rows of the table of supported properties (sec-a11y-supported-properties): the roles of a
    row and the properties they support in addition to the global ARIA properties. The last row,
    `none` and `doc-pullquote`, supports no property at all (`supportsNothing`). -/
def supportedRows : List (List String × List String) :=
  [(["alert", "banner", "blockquote", "caption", "code", "command", "complementary", "contentinfo",
     "definition", "deletion", "directory", "document", "emphasis", "feed", "figure", "form",
     "generic", "img", "insertion", "landmark", "list", "log", "main", "marquee", "math",
     "navigation", "note", "paragraph", "presentation", "region", "roletype", "rowgroup", "search",
     "section", "sectionhead", "status", "strong", "structure", "subscript", "superscript",
     "tabpanel", "term", "time", "timer", "tooltip", "widget"], []),
   (["composite", "group"], ["aria-activedescendant", "aria-disabled"]),
   (["input"], ["aria-disabled"]),
   (["range"], ["aria-valuemax", "aria-valuemin", "aria-valuenow"]),
   (["select", "menu", "menubar", "toolbar"],
     ["aria-activedescendant", "aria-disabled", "aria-orientation"]),
   (["window", "alertdialog", "dialog"], ["aria-modal"]),
   (["application", "graphics-object"],
     ["aria-activedescendant", "aria-disabled", "aria-errormessage", "aria-expanded",
      "aria-haspopup", "aria-invalid"]),
   (["article"], ["aria-posinset", "aria-setsize"]),
   (["button"], ["aria-disabled", "aria-expanded", "aria-haspopup", "aria-pressed"]),
   (["cell"], ["aria-colindex", "aria-colspan", "aria-rowindex", "aria-rowspan"]),
   (["checkbox", "switch"],
     ["aria-checked", "aria-disabled", "aria-errormessage", "aria-expanded", "aria-invalid",
      "aria-readonly", "aria-required"]),
   (["columnheader", "rowheader"],
     ["aria-colindex", "aria-colspan", "aria-disabled", "aria-errormessage", "aria-expanded",
      "aria-haspopup", "aria-invalid", "aria-readonly", "aria-required", "aria-rowindex",
      "aria-rowspan", "aria-selected", "aria-sort"]),
   (["combobox"],
     ["aria-activedescendant", "aria-autocomplete", "aria-disabled", "aria-errormessage",
      "aria-expanded", "aria-haspopup", "aria-invalid", "aria-readonly", "aria-required"]),
   (["grid"],
     ["aria-activedescendant", "aria-colcount", "aria-disabled", "aria-multiselectable",
      "aria-readonly", "aria-rowcount"]),
   (["gridcell"],
     ["aria-colindex", "aria-colspan", "aria-disabled", "aria-errormessage", "aria-expanded",
      "aria-haspopup", "aria-invalid", "aria-readonly", "aria-required", "aria-rowindex",
      "aria-rowspan", "aria-selected"]),
   (["heading"], ["aria-level"]),
   (["link"], ["aria-disabled", "aria-expanded", "aria-haspopup"]),
   (["listbox"],
     ["aria-activedescendant", "aria-disabled", "aria-errormessage", "aria-expanded",
      "aria-invalid", "aria-multiselectable", "aria-orientation", "aria-readonly",
      "aria-required"]),
   (["listitem"], ["aria-level", "aria-posinset", "aria-setsize"]),
   (["mark"], ["aria-braillelabel", "aria-brailleroledescription", "aria-description"]),
   (["menuitem"],
     ["aria-disabled", "aria-expanded", "aria-haspopup", "aria-posinset", "aria-setsize"]),
   (["menuitemcheckbox", "menuitemradio"],
     ["aria-checked", "aria-disabled", "aria-errormessage", "aria-expanded", "aria-haspopup",
      "aria-invalid", "aria-posinset", "aria-readonly", "aria-required", "aria-setsize"]),
   (["meter", "progressbar"],
     ["aria-valuemax", "aria-valuemin", "aria-valuenow", "aria-valuetext"]),
   (["option"],
     ["aria-checked", "aria-disabled", "aria-posinset", "aria-selected", "aria-setsize"]),
   (["radio"], ["aria-checked", "aria-disabled", "aria-posinset", "aria-setsize"]),
   (["radiogroup"],
     ["aria-activedescendant", "aria-disabled", "aria-errormessage", "aria-invalid",
      "aria-orientation", "aria-readonly", "aria-required"]),
   (["row"],
     ["aria-activedescendant", "aria-colindex", "aria-disabled", "aria-expanded", "aria-level",
      "aria-posinset", "aria-rowindex", "aria-selected", "aria-setsize"]),
   (["scrollbar", "separator"],
     ["aria-disabled", "aria-orientation", "aria-valuemax", "aria-valuemin", "aria-valuenow",
      "aria-valuetext"]),
   (["searchbox", "textbox"],
     ["aria-activedescendant", "aria-autocomplete", "aria-disabled", "aria-errormessage",
      "aria-haspopup", "aria-invalid", "aria-multiline", "aria-placeholder", "aria-readonly",
      "aria-required"]),
   (["slider"],
     ["aria-disabled", "aria-errormessage", "aria-haspopup", "aria-invalid", "aria-orientation",
      "aria-readonly", "aria-valuemax", "aria-valuemin", "aria-valuenow", "aria-valuetext"]),
   (["spinbutton"],
     ["aria-activedescendant", "aria-disabled", "aria-errormessage", "aria-invalid",
      "aria-readonly", "aria-required", "aria-valuemax", "aria-valuemin", "aria-valuenow",
      "aria-valuetext"]),
   (["tab"],
     ["aria-disabled", "aria-expanded", "aria-haspopup", "aria-posinset", "aria-selected",
      "aria-setsize"]),
   (["table"], ["aria-colcount", "aria-rowcount"]),
   (["tablist"],
     ["aria-activedescendant", "aria-disabled", "aria-level", "aria-multiselectable",
      "aria-orientation"]),
   (["tree"],
     ["aria-activedescendant", "aria-disabled", "aria-errormessage", "aria-invalid",
      "aria-multiselectable", "aria-orientation", "aria-required"]),
   (["treegrid"],
     ["aria-activedescendant", "aria-colcount", "aria-disabled", "aria-errormessage",
      "aria-invalid", "aria-multiselectable", "aria-orientation", "aria-readonly",
      "aria-required", "aria-rowcount"]),
   (["treeitem"],
     ["aria-checked", "aria-disabled", "aria-expanded", "aria-haspopup", "aria-level",
      "aria-posinset", "aria-selected", "aria-setsize"]),
   (["doc-abstract", "doc-acknowledgments", "doc-afterword", "doc-appendix", "doc-backlink",
     "doc-bibliography", "doc-biblioref", "doc-chapter", "doc-colophon", "doc-conclusion",
     "doc-cover", "doc-credit", "doc-credits", "doc-dedication", "doc-endnotes", "doc-epigraph",
     "doc-epilogue", "doc-errata", "doc-example", "doc-footnote", "doc-foreword", "doc-glossary",
     "doc-glossref", "doc-index", "doc-introduction", "doc-noteref", "doc-notice", "doc-pagelist",
     "doc-part", "doc-preface", "doc-prologue", "doc-qna", "doc-subtitle", "doc-tip", "doc-toc",
     "graphics-document", "graphics-symbol"],
     ["aria-disabled", "aria-errormessage", "aria-expanded", "aria-haspopup", "aria-invalid"]),
   (["doc-biblioentry", "doc-endnote"],
     ["aria-disabled", "aria-errormessage", "aria-expanded", "aria-haspopup", "aria-invalid",
      "aria-level", "aria-posinset", "aria-setsize"]),
   (["doc-pagebreak"],
     ["aria-disabled", "aria-errormessage", "aria-expanded", "aria-haspopup", "aria-invalid",
      "aria-orientation", "aria-valuemax", "aria-valuemin", "aria-valuenow", "aria-valuetext"]),
   (["doc-pagefooter", "doc-pageheader"],
     ["aria-braillelabel", "aria-brailleroledescription", "aria-description", "aria-disabled",
      "aria-errormessage", "aria-haspopup", "aria-invalid"]),
   (["none", "doc-pullquote"], [])]

/-- The roles that support no ARIA property at all, not even the global ones
    (sec-a11y-supported-properties). -/
def supportsNothing : List String := ["none", "doc-pullquote"]

/-- The supported properties of an ARIA role (sec-a11y-supported-properties): none for `none`
    and `doc-pullquote`, and otherwise the global ARIA properties and those of its row. -/
def supportedPropertiesOf (r : String) : List String :=
  if supportsNothing.contains r then []
  else globalAriaProperties ++ ((supportedRows.find? (·.1.contains r)).map (·.2)).getD []

/-! ## Implicit roles (sec-a11y-implicit-roles) -/

/-- The implicit role of an `input` element by the static value of its `type` attribute
    (sec-a11y-implicit-roles, the first table). -/
def inputTypeRoles : List (String × String) :=
  [("button", "button"), ("image", "button"), ("reset", "button"), ("submit", "button"),
   ("checkbox", "checkbox"), ("radio", "radio"), ("range", "slider"), ("number", "spinbutton"),
   ("email", "textbox"), ("tel", "textbox"), ("text", "textbox"), ("url", "textbox"),
   ("search", "searchbox")]

/-- The `input` types for which an attribute named `list` gives the implicit role `combobox`
    (sec-a11y-implicit-roles). -/
def comboboxInputTypes : List String := ["email", "search", "tel", "text", "url"]

/-- The implicit role of the other elements by tag name (sec-a11y-implicit-roles, the second
    table). -/
def elementRoles : List (String × String) :=
  [("a", "link"), ("area", "link"), ("link", "link"), ("article", "article"),
   ("aside", "complementary"), ("body", "document"), ("button", "button"), ("summary", "button"),
   ("datalist", "listbox"), ("dd", "definition"), ("dfn", "term"), ("dt", "term"),
   ("dialog", "dialog"), ("details", "group"), ("fieldset", "group"), ("optgroup", "group"),
   ("figure", "figure"), ("form", "form"), ("h1", "heading"), ("h2", "heading"),
   ("h3", "heading"), ("h4", "heading"), ("h5", "heading"), ("h6", "heading"),
   ("hr", "separator"), ("img", "img"), ("li", "listitem"), ("main", "main"), ("menu", "list"),
   ("ol", "list"), ("ul", "list"), ("meter", "progressbar"), ("progress", "progressbar"),
   ("nav", "navigation"), ("option", "option"), ("output", "status"), ("section", "region"),
   ("table", "table"), ("tbody", "rowgroup"), ("tfoot", "rowgroup"), ("thead", "rowgroup"),
   ("textarea", "textbox"), ("tr", "row")]

/-- The nested implicit roles (sec-a11y-implicit-roles): `banner` for `header`, `contentinfo`
    for `footer`. -/
def nestedImplicitRoles : List (String × String) := [("header", "banner"), ("footer", "contentinfo")]

/-! ## Element interactivity (sec-a11y-interactivity) -/

/-- The tag names that are interactive whatever their attributes (sec-a11y-interactivity step 1). -/
def interactiveElements : List String :=
  ["audio", "button", "canvas", "datalist", "dialog", "embed", "input", "menuitem", "option",
   "select", "summary", "td", "textarea", "th", "tr", "video"]

/-- The tag names that are non-interactive (sec-a11y-interactivity step 2). -/
def nonInteractiveElements : List String :=
  ["abbr", "address", "article", "aside", "blockquote", "br", "caption", "code", "dd", "del",
   "details", "dfn", "dir", "dl", "dt", "em", "fieldset", "figcaption", "figure", "footer", "form",
   "h1", "h2", "h3", "h4", "h5", "h6", "hr", "html", "img", "ins", "label", "legend", "li", "main",
   "mark", "marquee", "math", "menu", "meter", "nav", "ol", "optgroup", "output", "p", "pre",
   "progress", "ruby", "strong", "sub", "sup", "table", "tbody", "tfoot", "thead", "time", "ul"]

/-! ## Semantic role elements (sec-a11y-semantic-role-elements) -/

/-- The rows of the table of semantic role elements (sec-a11y-semantic-role-elements): a tag
    name, an optional condition (an attribute name and the exact StaticValue it must have), and
    the roles of the row. -/
def semanticRoleRows : List (String × Option (String × String) × List String) :=
  [("article", none, ["article"]),
   ("button", none, ["button"]),
   ("td", none, ["cell", "gridcell"]),
   ("th", none, ["columnheader"]),
   ("th", some ("scope", "row"), ["rowheader"]),
   ("select", none, ["combobox", "listbox"]),
   ("dialog", none, ["dialog"]),
   ("dir", none, ["directory"]),
   ("figure", none, ["figure"]),
   ("form", none, ["form"]),
   ("h1", none, ["heading"]), ("h2", none, ["heading"]), ("h3", none, ["heading"]),
   ("h4", none, ["heading"]), ("h5", none, ["heading"]), ("h6", none, ["heading"]),
   ("img", none, ["img"]),
   ("input", none, ["textbox"]),
   ("input", some ("type", "checkbox"), ["checkbox", "switch"]),
   ("input", some ("type", "radio"), ["radio"]),
   ("input", some ("type", "search"), ["searchbox"]),
   ("input", some ("type", "range"), ["slider"]),
   ("input", some ("type", "number"), ["spinbutton"]),
   ("input", some ("type", "text"), ["textbox"]),
   ("option", none, ["option"]),
   ("datalist", none, ["listbox"]),
   ("li", none, ["listitem"]),
   ("ol", none, ["list"]), ("ul", none, ["list"]),
   ("main", none, ["main"]),
   ("marquee", none, ["marquee"]),
   ("menuitem", none, ["menuitem"]),
   ("menu", none, ["menu"]),
   ("nav", none, ["navigation"]),
   ("progress", none, ["progressbar"]),
   ("tr", none, ["row"]),
   ("table", none, ["table"]),
   ("textarea", none, ["textbox"])]

/-! ## Event handler classes (sec-a11y-handler-classes) -/

/-- The interactive handlers (sec-a11y-handler-classes). -/
def interactiveHandlers : List String :=
  ["keypress", "keydown", "keyup", "click", "contextmenu", "dblclick", "drag", "dragend",
   "dragenter", "dragexit", "dragleave", "dragover", "dragstart", "drop", "mousedown",
   "mouseenter", "mouseleave", "mousemove", "mouseout", "mouseover", "mouseup", "pointerdown",
   "pointerup", "pointermove", "pointerenter", "pointerleave", "pointerover", "pointerout",
   "pointercancel", "touchstart", "touchend", "touchmove", "touchcancel"]

/-- The recommended interactive handlers (sec-a11y-handler-classes). -/
def recommendedHandlers : List String := ["click", "mousedown", "mouseup", "keypress", "keydown", "keyup"]

/-- The key handlers (sec-a11y-handler-classes). -/
def keyHandlers : List String := ["keydown", "keyup", "keypress"]

/-! ## Other element sets (sec-a11y-element-sets) -/

/-- The invisible elements (sec-a11y-element-sets). -/
def invisibleElements : List String := ["meta", "html", "script", "style"]
/-- The heading elements (sec-a11y-element-sets). -/
def headingElements : List String := ["h1", "h2", "h3", "h4", "h5", "h6"]
/-- The distracting elements (sec-a11y-element-sets). -/
def distractingElements : List String := ["blink", "marquee"]
/-- The labelable elements (sec-a11y-element-sets). -/
def labelableElements : List String :=
  ["button", "input", "keygen", "meter", "output", "progress", "select", "textarea"]

/-- The required attributes of a tag name, any one of which must be present
    (sec-a11y-element-sets). -/
def requiredAttributes : List (String × List String) :=
  [("area", ["alt", "aria-label", "aria-labelledby"]),
   ("html", ["lang"]),
   ("iframe", ["title"]),
   ("img", ["alt"]),
   ("object", ["title", "aria-label", "aria-labelledby"])]

/-- The exceptions of a11y.noninteractive-to-interactive (sec-a11y-element-sets): the interactive
    roles allowed for a tag name. -/
def interactiveRoleExceptions : List (String × List String) :=
  [("ul", ["listbox", "menu", "menubar", "radiogroup", "tablist", "tree", "treegrid"]),
   ("ol", ["listbox", "menu", "menubar", "radiogroup", "tablist", "tree", "treegrid"]),
   ("menu", ["listbox", "menu", "menubar", "radiogroup", "tablist", "tree", "treegrid"]),
   ("li", ["menuitem", "option", "row", "tab", "treeitem"]),
   ("table", ["grid"]),
   ("td", ["gridcell"]),
   ("fieldset", ["radiogroup", "presentation"])]

/-! ## Autofill tokens (sec-a11y-autofill-tokens) -/

/-- The address type tokens (sec-a11y-autofill-tokens). -/
def addressTypeTokens : List String := ["shipping", "billing"]

/-- The autofill field name tokens (sec-a11y-autofill-tokens), including the empty String. -/
def autofillFieldNameTokens : List String :=
  ["", "on", "off", "name", "honorific-prefix", "given-name", "additional-name", "family-name",
   "honorific-suffix", "nickname", "username", "new-password", "current-password",
   "one-time-code", "organization-title", "organization", "street-address", "address-line1",
   "address-line2", "address-line3", "address-level4", "address-level3", "address-level2",
   "address-level1", "country", "country-name", "postal-code", "cc-name", "cc-given-name",
   "cc-additional-name", "cc-family-name", "cc-number", "cc-exp", "cc-exp-month", "cc-exp-year",
   "cc-csc", "cc-type", "transaction-currency", "transaction-amount", "language", "bday",
   "bday-day", "bday-month", "bday-year", "sex", "url", "photo"]

/-- The contact type tokens (sec-a11y-autofill-tokens). -/
def contactTypeTokens : List String := ["home", "work", "mobile", "fax", "pager"]

/-- The contact field name tokens (sec-a11y-autofill-tokens). -/
def contactFieldNameTokens : List String :=
  ["tel", "tel-country-code", "tel-national", "tel-area-code", "tel-local", "tel-local-prefix",
   "tel-local-suffix", "tel-extension", "email", "impp"]

end SvelteStatic.A11y
