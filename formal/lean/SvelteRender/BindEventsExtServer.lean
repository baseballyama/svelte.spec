/-
  Annex D.6 (SvelteRender), bindings and events, extended: the server output of every binding
  (sec-bind-server-rendering) and its agreement with the client.

  `serverBinding` gives, for a binding name, the server value and the facts of the bound element
  that server rendering reads, the attributes, the content and the selected options that the
  binding contributes (bind.server.*). Theorems: the bindings marked "no" contribute nothing
  (`server_omitted`, which restates the definition); a rendered binding wins over a spread property
  of the same name in either order (`server_spread_precedence`); for `bind:group`, `bind:open`,
  `bind:checked`, `bind:value` with a `defaultValue` attribute, `bind:value` of a `textarea`,
  `bind:textContent`, `bind:innerText`, `bind:innerHTML` and single `select`s, what the HTML parser
  makes of the server output is what the client's binding effect (`memberEffectX`, `radioGroup`,
  `checked`, `textValue`, `content`, `selectSingle`) and setup assignment (`setupA`) give
  (`server_group_agrees`, `server_group_radio_agrees`, `server_open_agrees`,
  `server_checked_agrees`, `server_value_default_agrees`, `server_textarea_agrees`,
  `server_content_agrees`, `server_inner_html_agrees`, `server_select_agrees`), so that hydration
  changes nothing; and where the rules of the server and of the client differ
  (`server_group_falsy_differs`, `server_textarea_empty_differs`). See
  spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events-ext.
-/
import SvelteRender.BindEventsExtBindings

namespace SvelteRender.BindEventsExt

open SvelteRender.BindEvents

variable {V : Type}

/-- What server rendering reads of a bound element (sec-bind-server-rendering): its tag name, its
    static `type` attribute, the values of its `defaultValue`, `defaultChecked` and `value`
    attributes, whether it has a static `multiple` attribute, and the option values of its options
    (sec-bind-select). -/
structure SEl (V : Type) where
  tag : String
  staticType : Option String
  defaultValue : Option V
  defaultChecked : Option V
  valueAttr : Option V
  multiple : Bool
  options : List V

/-- What a binding contributes to the server output: attributes (a boolean attribute has the empty
    String as value), the content that replaces the children (none: the children are rendered),
    with whether it is escaped, and the indices of the options rendered with `selected`. -/
structure SOut where
  attrs : List (String × String)
  content : Option (String × Bool)
  selected : List Nat
  deriving DecidableEq, Repr

/-- The empty contribution. -/
def SOut.none : SOut := ⟨[], .none, []⟩

/-- The bindings whose row of sec-bind-targets-table says "no" in the column "Server", and `this`
    (bind.server.omitted). -/
def serverNo : List String :=
  ["indeterminate", "files", "focused", "clientWidth", "clientHeight", "offsetWidth", "offsetHeight",
   "contentRect", "contentBoxSize", "borderBoxSize", "devicePixelContentBoxSize", "currentTime",
   "paused", "volume", "muted", "playbackRate", "duration", "buffered", "seekable", "played",
   "seeking", "ended", "readyState", "videoWidth", "videoHeight", "naturalWidth", "naturalHeight",
   "innerWidth", "innerHeight", "outerWidth", "outerHeight", "scrollX", "scrollY", "online",
   "devicePixelRatio", "activeElement", "fullscreenElement", "pointerLockElement", "visibilityState",
   "this"]

/-- The indices of the options that a single `select` renders with `selected` (bind.server.select,
    html.select.server-compare): IsStrictlyEqual; for `multiple` with an Array, the SameValueZero
    search of the Array. -/
def selectedOpts (O : BOracle V) (multiple : Bool) (v : V) (opts : List V) : List Nat :=
  ((List.range opts.length).zip opts).filterMap fun p =>
    if (if multiple then O.includes v p.2 else O.strictEq p.2 v) then some p.1 else none

/-- The contribution of a binding to the server output (sec-bind-server-rendering), for the server
    value `sv` (the value of the binding expression, or what the getter returns,
    bind.server.function). `isUndef` tells whether a value is undefined, which `select` needs
    (bind.server.select: only undefined, not null, takes the `defaultValue`). -/
def serverBinding (O : BOracle V) (isUndef : V → Bool) (name : String) (sv : V) (el : SEl V) : SOut :=
  if name ∈ serverNo then SOut.none else
  match name with
  | "value" =>
    if el.tag == "input" then
      if el.staticType == some "file" then SOut.none else
      let v := if O.nullish sv then el.defaultValue else some sv
      match v with
      | some v => if O.nullish v then SOut.none else ⟨[("value", O.domString v)], .none, []⟩
      | none => SOut.none
    else if el.tag == "textarea" then
      if O.nullish sv || O.strictEq sv (O.str "") then SOut.none
      else ⟨[], some (O.domString sv, true), []⟩
    else if el.tag == "select" then
      let v := if isUndef sv then el.defaultValue.getD sv else sv
      ⟨[], .none, selectedOpts O el.multiple v el.options⟩
    else SOut.none
  | "checked" =>
    let on := if O.nullish sv then (el.defaultChecked.map O.toBool).getD false else O.toBool sv
    if on then ⟨[("checked", "")], .none, []⟩ else SOut.none
  | "group" =>
    match el.valueAttr with
    | some g =>
      let on := if el.staticType == some "checkbox" then !O.nullish sv && O.includes sv g else O.strictEq sv g
      if on then ⟨[("checked", "")], .none, []⟩ else SOut.none
    | none => SOut.none
  | "open" => if O.toBool sv then ⟨[("open", "")], .none, []⟩ else SOut.none
  | "textContent" | "innerText" =>
    if O.nullish sv || O.strictEq sv (O.str "") then SOut.none else ⟨[], some (O.domString sv, true), []⟩
  | "innerHTML" => if O.toBool sv then ⟨[], some (O.domString sv, false), []⟩ else SOut.none
  | _ => SOut.none

/-- **Bindings that are not rendered** (bind.server.omitted): a binding marked "no" in the column
    "Server" of sec-bind-targets-table, and `bind:this`, contribute nothing, whatever the value and
    the element. -/
theorem server_omitted (O : BOracle V) (U : V → Bool) (name : String) (h : name ∈ serverNo) (sv : V) (el : SEl V) :
    serverBinding O U name sv el = SOut.none := by
  simp [serverBinding, h]

/-- The attributes of an element with spread properties and a rendered binding, in source order:
    the spread properties (`pre`, before the binding, and `post`, after it) and the binding's. -/
def mergeAttrs (pre bind post : List (String × String)) : List (String × String) :=
  let spread := (pre ++ post).filter (fun p => !(bind.any (·.1 == p.1)))
  spread ++ bind

/-- **A binding takes precedence over a spread property** (bind.server.spread): the value of an
    attribute that the binding renders does not depend on whether the spread property of the same
    name comes before or after the directive. -/
theorem server_spread_precedence (pre post bind : List (String × String)) (n : String)
    (hb : bind.any (·.1 == n) = true) :
    ((mergeAttrs pre bind post).filter (·.1 == n)) = bind.filter (·.1 == n) ∧
      mergeAttrs pre bind post = mergeAttrs [] bind (pre ++ post) := by
  refine ⟨?_, by simp [mergeAttrs]⟩
  simp only [mergeAttrs]
  have : ((pre ++ post).filter (fun p => !(bind.any (·.1 == p.1)))).filter (·.1 == n) = [] := by
    rw [List.filter_filter]
    apply List.filter_eq_nil_iff.mpr
    intro p _
    by_cases hp : p.1 = n
    · subst hp; simp [hb]
    · simp [hp]
  rw [List.filter_append, this, List.nil_append]

/-- The checked property that the HTML parser gives an input from the server output: the
    `checked` attribute sets its defaultChecked, which is its checked property before any change by
    the user. -/
def parsedChecked (o : SOut) : Bool := o.attrs.any (·.1 == "checked")

/-- **bind:group of checkboxes: server and client agree** (bind.server.group,
    bind.server.group-nullish, sec-bindgroup step 5.b): for a checkbox group member with a `value`
    attribute, and a bound value that is nullish or truthy (ECMA-262: undefined and null are falsy)
    and whose `includes` is the search of an Array or a String (`hI`), the binding effect of the
    member on the client (`memberEffectX`) succeeds with the checked property that the HTML parser
    makes of the server output. So hydration without user input changes no member. -/
theorem server_group_agrees (O : BOracle V) (U : V → Bool) (IO : IOracle V) (sv g : V) (el : SEl V)
    (c : Bool) (hv : el.valueAttr = some g) (hc : el.staticType = some "checkbox")
    (hnf : O.nullish sv = true → O.toBool sv = false) (hfn : O.toBool sv = false → O.nullish sv = true)
    (hI : O.toBool sv = true → IO.invoke sv g = .ok (O.includes sv g)) :
    memberEffectX O IO sv g c = .ok (parsedChecked (serverBinding O U "group" sv el)) := by
  have hn : "group" ∉ serverNo := by simp [serverNo]
  simp only [serverBinding, hn, ↓reduceIte, hv, hc, beq_self_eq_true]
  cases ht : O.toBool sv
  · have := hfn ht
    simp [memberEffectX, ht, this, parsedChecked, SOut.none]
  · have hnn : O.nullish sv = false := by
      cases h : O.nullish sv
      · rfl
      · rw [hnf h] at ht; cases ht
    simp only [memberEffectX, ht, Bool.not_true, Bool.false_eq_true, ite_false, hI ht, hnn,
      Bool.not_false, Bool.true_and]
    split <;> simp_all [parsedChecked, SOut.none]

/-- **bind:group of checkboxes: a falsy bound value that is not nullish** (bind.server.group,
    bind.server.group-nullish, sec-bindgroup step 5.b.i): on the client such a value (`''`, `0`,
    `false`, NaN) counts as an empty Array and the member is unchecked, while bind.server.group
    renders `checked` when the value includes the group value (for example `''` and a member with
    `value=""`). The rules of the server and of the client differ there. -/
theorem server_group_falsy_differs (O : BOracle V) (U : V → Bool) (IO : IOracle V) (sv g : V)
    (el : SEl V) (c : Bool) (hv : el.valueAttr = some g) (hc : el.staticType = some "checkbox")
    (hf : O.toBool sv = false) (hnn : O.nullish sv = false) (hinc : O.includes sv g = true) :
    memberEffectX O IO sv g c = .ok false ∧ parsedChecked (serverBinding O U "group" sv el) = true := by
  have hn : "group" ∉ serverNo := by simp [serverNo]
  refine ⟨by simp [memberEffectX, hf], ?_⟩
  simp [serverBinding, hn, hv, hc, hnn, hinc, parsedChecked]

/-- **bind:group on radio buttons** (bind.server.group, bind.group.radio): the server renders
    `checked` by IsStrictlyEqual; the binding effect of the client (`radioGroup`) checks a member
    whose group value is "the same" (SameValue) as the bound value. They agree exactly when the two
    comparisons agree (`hsame`), which ECMA-262 makes false for NaN and for 0 and -0. -/
theorem server_group_radio_agrees (O : BOracle V) (U : V → Bool) (sv g : V) (el : SEl V)
    (e : Nat × List Bool) (hv : el.valueAttr = some g) (hc : el.staticType ≠ some "checkbox")
    (hsame : O.strictEq sv g = O.same g sv) :
    [parsedChecked (serverBinding O U "group" sv el)] = ((radioGroup O [g]).effect sv e).2 := by
  have hn : "group" ∉ serverNo := by simp [serverNo]
  have hc' : (el.staticType == some "checkbox") = false := by simpa using hc
  simp only [serverBinding, hn, ↓reduceIte, hv, hc', Bool.false_eq_true, radioGroup, List.map_cons,
    List.map_nil, ← hsame]
  split <;> simp_all [parsedChecked, SOut.none]

/-- **bind:open: server and client agree** (bind.server.open, bind.open): the open property that the
    HTML parser makes of the server output is ToBoolean of the bound value, which the binding effect
    sets on the client. -/
theorem server_open_agrees (O : BOracle V) (U : V → Bool) (sv : V) (el : SEl V) (e : Bool) :
    (serverBinding O U "open" sv el).attrs.any (·.1 == "open") = (checked O).effect sv e := by
  have hn : "open" ∉ serverNo := by simp [serverNo]
  simp only [serverBinding, hn, ↓reduceIte, checked]
  split <;> simp_all [SOut.none]

/-- **bind:checked: server and client agree** (bind.server.checked, bind.server.default-checked,
    bind.checked.nullish): the `checked` attribute that the server renders is the checked property
    that the client shows after the setup (`setupA` with `checkedRule`): the client creates the
    input with its defaultChecked (none: false), assigns the property to an undefined or null bound
    value and then sets ToBoolean of the bound value. -/
theorem server_checked_agrees (O : BOracle V) (L : BLaws O) (U : V → Bool) (sv : V) (el : SEl V)
    {S : Type} (A : Accessors S V) (s : S) (hs : A.get s = sv) (hPG : ∀ v s, A.get (A.set v s) = v) :
    parsedChecked (serverBinding O U "checked" sv el) =
      (setupA (checked O) A (checkedRule O) s ((el.defaultChecked.map O.toBool).getD false)).2 := by
  have hno : "checked" ∉ serverNo := by simp [serverNo]
  simp only [serverBinding, hno, ↓reduceIte, setupA, checkedRule, hs]
  cases hn : O.nullish sv
  · simp only [Bool.false_eq_true, ite_false, hs, checked]
    split <;> simp_all [parsedChecked, SOut.none]
  · simp only [ite_true, hPG, checked, L.toBool_bool]
    split <;> simp_all [parsedChecked, SOut.none]

/-- The `value` attribute that server rendering gives an `input` without a binding from its `value` and
    `defaultValue` attributes (attr.server.default-value): the first of the two that is present and
    neither undefined nor null; a nullish value is not serialized. -/
def serverInputValue (O : BOracle V) (value dflt : Option V) : Option V :=
  let d := match dflt with
    | some d => if O.nullish d then none else some d
    | none => none
  match value with
  | some v => if O.nullish v then d else some v
  | none => d

/-- **`defaultValue` on the server** (attr.server.default-value): the `defaultValue` of an `input` is
    serialized as `value` when the element has no `value` attribute, and also when its `value` is
    undefined or null; a `value` that is neither suppresses it, also the empty String and 0. The same
    holds for `defaultChecked` and `checked`. -/
theorem server_input_default (O : BOracle V) (value : Option V) (d : V) (hd : O.nullish d = false) :
    ((∀ v ∈ value, O.nullish v = true) → serverInputValue O value (some d) = some d) ∧
      (∀ v, value = some v → O.nullish v = false → serverInputValue O value (some d) = some v) := by
  constructor
  · intro h
    cases value with
    | none => simp [serverInputValue, hd]
    | some v => simp [serverInputValue, h v rfl, hd]
  · rintro v rfl hv
    simp [serverInputValue, hv]

/-- **bind:value with defaultValue: server and client agree** (bind.server.default-value,
    bind.value.default-value): for an undefined or null bound value and a `defaultValue` attribute
    that is a String, the server renders that `value` attribute, whose value is the value property
    that the client shows after the setup (`setupA` with `valueRule`, the input created with that
    defaultValue). -/
theorem server_value_default_agrees (O : BOracle V) (L : BLaws O) (U : V → Bool) (sv : V) (d : String)
    (el : SEl V) (ht : el.tag = "input") (hf : el.staticType ≠ some "file")
    (hd : el.defaultValue = some (O.str d)) (hn : O.nullish sv = true)
    {S : Type} (A : Accessors S V) (s : S) (hs : A.get s = sv) (hPG : ∀ v s, A.get (A.set v s) = v) :
    (serverBinding O U "value" sv el).attrs = [("value", (setupA (textValue O) A (valueRule O) s d).2)] := by
  have hno : "value" ∉ serverNo := by simp [serverNo]
  have hf' : (el.staticType == some "file") = false := by simpa using hf
  have hclient : (setupA (textValue O) A (valueRule O) s d).2 = d := by
    simp only [setupA, valueRule, hs, hn, Bool.true_and]
    by_cases hd0 : d = ""
    · subst hd0
      simp [hs, textValue, L.nullish_not_str sv "" hn, hn]
    · have : (d != "") = true := by simpa using hd0
      simp [this, hPG, textValue, L.strictEq_str]
  rw [hclient]
  simp [serverBinding, hno, ht, hf', hn, hd, L.nullish_str, L.domString_str]

/-- The value that the HTML parser gives a `textarea` or the text that it gives an element from the
    server output: the rendered content, or the children of the template (`children`). -/
def parsedText (o : SOut) (children : String) : String :=
  match o.content with
  | some (t, _) => t
  | none => children

theorem textarea_out (O : BOracle V) (U : V → Bool) (sv : V) (el : SEl V) (ht : el.tag = "textarea") :
    serverBinding O U "value" sv el =
      if O.nullish sv || O.strictEq sv (O.str "") then SOut.none else ⟨[], some (O.domString sv, true), []⟩ := by
  have hno : "value" ∉ serverNo := by simp [serverNo]
  simp [serverBinding, hno, ht]

/-- **bind:value on a textarea: server and client agree** (bind.server.textarea,
    bind.value.textarea, bind.value.default-value): the value that the HTML parser gives the
    `textarea` of the server output is the value that the client shows after the setup (`setupA`
    with `valueRule`, the `textarea` created with its children `c` as value), except when the
    bound value is the empty String and the children are not empty
    (`server_textarea_empty_differs`). -/
theorem server_textarea_agrees (O : BOracle V) (L : BLaws O) (U : V → Bool) (sv : V) (c : String)
    (el : SEl V) (ht : el.tag = "textarea") (hne : O.strictEq sv (O.str "") = true → c = "")
    {S : Type} (A : Accessors S V) (s : S) (hs : A.get s = sv) (hPG : ∀ v s, A.get (A.set v s) = v) :
    parsedText (serverBinding O U "value" sv el) c = (setupA (textValue O) A (valueRule O) s c).2 := by
  rw [textarea_out O U sv el ht]
  simp only [setupA, valueRule, hs]
  cases hn : O.nullish sv
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false, hs, textValue, hn, Bool.false_or]
    cases he : O.strictEq sv (O.str "")
    · simp only [Bool.false_eq_true, ite_false, parsedText]
      split
      · rename_i h; rw [L.domString_of_strictEq sv c h]
      · rfl
    · have := hne he; subst this
      simp [parsedText, he, SOut.none]
  · simp only [Bool.true_or, ite_true, parsedText, Bool.true_and, SOut.none]
    by_cases hc : c = ""
    · subst hc; simp [hs, textValue, hn, L.nullish_not_str sv "" hn]
    · have : (c != "") = true := by simpa using hc
      simp [this, hPG, textValue, L.strictEq_str]

/-- **bind:value on a textarea with the empty String** (bind.server.textarea, bind.value.textarea):
    the server renders the children of a `textarea` bound to the empty String, while the client's
    binding effect sets its value to the empty String; with non-empty children they differ, and
    hydration replaces the children's text. -/
theorem server_textarea_empty_differs (O : BOracle V) (L : BLaws O) (U : V → Bool) (sv : V)
    (c : String) (el : SEl V) (ht : el.tag = "textarea") (he : O.strictEq sv (O.str "") = true)
    (hc : c ≠ "") {S : Type} (A : Accessors S V) (s : S) (hs : A.get s = sv) :
    parsedText (serverBinding O U "value" sv el) c = c ∧ (setupA (textValue O) A (valueRule O) s c).2 = "" := by
  have hnn : O.nullish sv = false := by
    cases h : O.nullish sv
    · rfl
    · rw [L.nullish_not_str sv "" h] at he; cases he
  have hsc : O.strictEq sv (O.str c) = false := by
    cases h : O.strictEq sv (O.str c)
    · rfl
    · have := L.domString_of_strictEq sv c h
      rw [L.domString_of_strictEq sv "" he] at this
      exact absurd this.symm hc
  rw [textarea_out O U sv el ht]
  refine ⟨by simp [he, parsedText, SOut.none], ?_⟩
  simp [setupA, valueRule, hs, hnn, textValue, hsc, L.domString_of_strictEq sv "" he]

/-- **bind:textContent and bind:innerText: server and client agree** (bind.server.content,
    bind.content.set, bind.content.nullish): the text that the HTML parser gives the element of the
    server output is the property that the client's binding effect (`content`) leaves, the element
    created with its children (`c`) and an undefined or null bound value assigned the property,
    except when the bound value is the empty String and the children are not empty. -/
theorem server_content_agrees (O : BOracle V) (L : BLaws O) (U : V → Bool) (name : String)
    (hname : name = "textContent" ∨ name = "innerText") (sv : V) (c : String) (el : SEl V)
    (hne : O.strictEq sv (O.str "") = true → c = "") :
    parsedText (serverBinding O U name sv el) c = (content O).effect sv c := by
  have hno : name ∉ serverNo := by rcases hname with rfl | rfl <;> simp [serverNo]
  have key : (serverBinding O U name sv el) =
      if O.nullish sv || O.strictEq sv (O.str "") then SOut.none else ⟨[], some (O.domString sv, true), []⟩ := by
    rcases hname with rfl | rfl <;> simp [serverBinding, hno]
  rw [key]
  simp only [content]
  cases hn : O.nullish sv
  · cases he : O.strictEq sv (O.str "")
    · simp only [Bool.or_false, Bool.false_eq_true, ite_false, parsedText]
      split
      · rename_i h
        rw [L.strictEq_symm] at h
        rw [L.domString_of_strictEq sv c h]
      · rfl
    · have := hne he; subst this
      rw [L.strictEq_symm] at he
      simp [parsedText, SOut.none, he]
  · simp only [Bool.true_or, ite_true, parsedText, SOut.none]
    split <;> rfl

/-- **bind:innerHTML: server and client agree for a truthy value** (bind.server.content,
    bind.content.set): for a truthy bound value, the server renders ToString of it without escaping,
    which is the property value that the client's binding effect gives (the serialization by the
    HTML parser is not modelled); a falsy value renders the children. -/
theorem server_inner_html_agrees (O : BOracle V) (L : BLaws O) (U : V → Bool) (sv : V) (c : String)
    (el : SEl V) (ht : O.toBool sv = true) (hnf : O.nullish sv = true → O.toBool sv = false) :
    (serverBinding O U "innerHTML" sv el).content = some ((content O).effect sv c, false) := by
  have hno : "innerHTML" ∉ serverNo := by simp [serverNo]
  have hnn : O.nullish sv = false := by
    cases h : O.nullish sv
    · rfl
    · rw [hnf h] at ht; cases ht
  simp only [serverBinding, hno, ↓reduceIte, ht, content, hnn]
  split
  · rename_i h; rw [L.strictEq_symm] at h; rw [L.domString_of_strictEq sv c h]
  · rfl

/-- The option that the HTML parser selects in a single `select` from the options rendered with
    `selected`: the last one ([HTML, selectedness setting](https://html.spec.whatwg.org/multipage/form-elements.html#selectedness-setting-algorithm)). -/
def parsedSelected (sel : List Nat) : Option Nat := sel.getLast?

/-- **Single selects: server and client agree** (bind.server.select, bind.select.single): for a
    bound value that is not undefined (null included: only undefined takes the `defaultValue`), when
    no two option values are strictly equal and strict equality agrees with "the same" for the bound
    value (not NaN, not 0 or -0), the option that the HTML parser selects from the server output is
    the one the binding effect of the client (`selectSingle`) selects. -/
theorem server_select_agrees (O : BOracle V) (U : V → Bool) (sv : V) (el : SEl V) (ht : el.tag = "select")
    (hm : el.multiple = false) (hu : U sv = false)
    (hse : ∀ o ∈ el.options, O.strictEq o sv = O.same o sv)
    (hd : ∀ i j (hi : i < el.options.length) (hj : j < el.options.length),
      O.strictEq el.options[i] sv = true → O.strictEq el.options[j] sv = true → i = j) :
    parsedSelected (serverBinding O U "value" sv el).selected = (selectSingle O el.options).effect sv none := by
  show _ = firstSame O el.options sv
  have hno : "value" ∉ serverNo := by simp [serverNo]
  simp only [serverBinding, hno, ↓reduceIte, ht, beq_self_eq_true, hu, Bool.false_eq_true]
  simp only [show ("select" == "input") = false from rfl, show ("select" == "textarea") = false from rfl,
    Bool.false_eq_true, ite_false]
  simp only [selectedOpts, hm, Bool.false_eq_true, ite_false, firstSame, parsedSelected]
  -- both sides are the unique index whose option is strictly equal to the bound value
  have key : ∀ (os : List V) (k : Nat), (∀ o ∈ os, O.strictEq o sv = O.same o sv) →
      (∀ i j (hi : i < os.length) (hj : j < os.length),
        O.strictEq os[i] sv = true → O.strictEq os[j] sv = true → i = j) →
      (((List.range' k os.length).zip os).filterMap fun p =>
          if O.strictEq p.2 sv then some p.1 else none).getLast? =
        (os.findIdx? (fun o => O.same o sv)).map (· + k) := by
    intro os
    induction os with
    | nil => intro k _ _; rfl
    | cons o os ih =>
      intro k hs hd
      have hs' : ∀ o ∈ os, O.strictEq o sv = O.same o sv := fun o h => hs o (List.mem_cons_of_mem _ h)
      have hd' : ∀ i j (hi : i < os.length) (hj : j < os.length),
          O.strictEq os[i] sv = true → O.strictEq os[j] sv = true → i = j := by
        intro i j hi hj a b
        have := hd (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by simpa using a) (by simpa using b)
        omega
      simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.filterMap_cons,
        List.findIdx?_cons]
      rw [← hs o (List.mem_cons_self ..)]
      cases ho : O.strictEq o sv
      · simp only [Bool.false_eq_true, ite_false]
        rw [ih (k + 1) hs' hd']
        cases (List.findIdx? (fun o => O.same o sv) os) <;> simp; omega
      · simp only [ite_true]
        -- no other option is strictly equal
        have hnone : ((List.range' (k + 1) os.length).zip os).filterMap
            (fun p => if O.strictEq p.2 sv then some p.1 else none) = [] := by
          apply List.filterMap_eq_nil_iff.mpr
          intro p hp
          obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
          simp only [List.length_zip, List.length_range', Nat.min_self] at hi
          rw [List.getElem_zip] at hpi
          subst hpi
          cases hq : O.strictEq os[i] sv
          · simp
          · have := hd 0 (i + 1) (by simp) (by simp; omega) ho (by simpa using hq)
            omega
        rw [hnone]
        simp
  have := key el.options 0 hse hd
  simp only [List.range_eq_range'] at this ⊢
  rw [this]
  simp

end SvelteRender.BindEventsExt
