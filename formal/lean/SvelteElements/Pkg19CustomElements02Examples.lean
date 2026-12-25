/-
  Annex D.12 (SvelteElements), package "19-custom-elements-02": the hypotheses of the theorems are
  satisfiable, and small components for each requirement.
-/
import SvelteElements.Pkg19CustomElements02Command

namespace SvelteElements.Pkg19CustomElements02.Examples

open SvelteCore SvelteStatic SvelteStatic.Es SvelteElements.CE SvelteElements.Concrete
  SvelteElements.Pkg19CustomElements01 SvelteElements.Pkg19CustomElements01.Js
open SvelteElements.Pkg19CustomElements03 (PComp PHost TVal oracleT AttrOf)

/-! ## A component -/

/-- A fragment, known by its text. -/
def js (text : String) (n : Nat) : Js := ⟨.expression, ⟨n, n + 1⟩, text⟩

/-- A property `k: v`. -/
def prop (k v : String) (n : Nat) : JsProperty := ⟨.init, .name k, js v n⟩

/-- The syntax of the fragments of the examples. -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape e :=
    if e.text = "null" then .literal .null
    else if e.text = "config" then .object [prop "tag" "'c-e'" 11, prop "props" "props" 12]
    else if e.text = "'c-e'" then .literal (.string "c-e")
    else if e.text = "props" then .object [prop "flag" "{}" 13]
    else if e.text = "{}" then .object []
    else if e.text = "a()" then .call (js "a" 32) [] false
    else .other
  declarations _ := []
  references _ := []
  topLevelAwait _ := false
  topLevel _ := []

/-- The static oracle of the examples. -/
def st : JsStatic := { boundNames := fun _ => [], site := fun _ => default }

/-- `customElement={text}`. -/
def ce (text : String) : Attribute := ⟨"customElement", ⟨5, 6⟩, .expression (js text 8) false ⟨7, 9⟩, ⟨5, 9⟩⟩

/-- `customElement="c-e"`. -/
def ceText : Attribute := ⟨"customElement", ⟨5, 6⟩, .chunks .double [.text "c-e" "c-e" ⟨7, 9⟩], ⟨5, 9⟩⟩

/-- An element. -/
def el (form : ElementForm) (name : String) (attrs : List AttrItem) (n : Nat) : Element :=
  ⟨form, name, ⟨n + 1, n + 2⟩, attrs, [], .selfClosing, ⟨n, n + 9⟩⟩

/-- `<svelte:options {a} />` and a template. -/
def comp (as : List Attribute) (fragment : Fragment) : Component :=
  { source := "", ts := false, scripts := [], styles := [],
    options := [el .options "svelte:options" (as.map .attribute) 1], fragment }

/-- The compile options with `customElement: b` and `runes: true`. -/
def co (b : Bool) : OptValue := .object [⟨"runes", .bool true⟩, ⟨"customElement", .bool b⟩]

/-- `<slot />{@render a()}`. -/
def template : Fragment :=
  [.element (el .regular "slot" [] 20), .renderTag ⟨js "a()" 32, ⟨30, 40⟩⟩]

/-! ## ce.compile.option-alone and ce.compile.null: the hypotheses -/

theorem attr_ok (a : Attribute) (h : a.name = "customElement") (f : Fragment) :
    Attr (comp [a] f) a :=
  ⟨_, rfl, by
    show [a].filter (·.name == "customElement") = [a]
    simp [h]⟩

theorem noAttr_ok (f : Fragment) : NoAttr (comp [] f) := by
  intro e he a ha
  cases List.mem_singleton.mp he
  cases ha

theorem hasTag_text (o : OptValue) :
    HasTag (xctx syn st {} o (comp [ceText] template)) ceText "c-e" :=
  ⟨by decide, by decide +kernel, .inl ⟨_, _, _, rfl⟩⟩

theorem hasTag_object (o : OptValue) :
    HasTag (xctx syn st {} o (comp [ce "config"] template)) (ce "config") "c-e" :=
  ⟨by decide, by decide +kernel, .inr ⟨_, _, _, prop "tag" "'c-e'" 11, rfl, rfl, by rfl, by rfl, rfl⟩⟩

theorem isNull_ok : IsNull syn (ce "null") := ⟨_, _, rfl, rfl⟩

/-- `ceOption` has each value for some options (the equality of option values is evaluated only). -/
def ceOptionOf (b : Bool) : Option Bool := (xctx syn st {} (co b) (comp [ceText] template)).ceOption
#guard ceOptionOf false == some false
#guard ceOptionOf true == some true

/-- The codes of `checkAll`. -/
def codesOf (b : Bool) (as : List Attribute) : List String :=
  (checkAll syn st {} (co b) [] (comp as template)).map fun d => match d.code with | .base c => c.name | .ext c => c.name

/-! The outcomes of the three rules, for the tag, `null` and no attribute, with the option false and
    true. -/
#guard codesOf false [ceText] == ["options_missing_custom_element"]
#guard codesOf true [ceText] == []
#guard codesOf false [ce "config"] == ["options_missing_custom_element"]
#guard codesOf false [ce "null"] ==
  ["slot_element_deprecated", "slot_snippet_conflict", "options_missing_custom_element"]
#guard codesOf true [ce "null"] == []
#guard codesOf false [] == ["slot_element_deprecated", "slot_snippet_conflict"]
#guard codesOf true [] == []

/-- The hypotheses about ignored codes hold for a component without comments. -/
theorem ignores_ok (b : Bool) : "options_missing_custom_element" ∉
    (mkCtx syn st (CheckOptions.ofCompile (co b)) (comp [ceText] template)).scriptIgnoreCodes
      ceText.span := by
  revert b; decide +kernel

/-- `hspan` holds, and the component has a slot element, a render tag and no `$$slots`. -/
theorem slots_ok (o : CheckOptions) (as : List Attribute) :
    (∀ r ∈ classRefOccs syn st (comp as template),
      r.ref.span ∉ renderTags (mkCtx syn st o (comp as template))) ∧
    HasSlot (mkCtx syn st o (comp as template)) ∧
    renderTags (mkCtx syn st o (comp as template)) ≠ [] ∧
    ¬UsesSlots (mkCtx syn st o (comp as template)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have : classRefOccs syn st (comp as template) = [] := rfl
    rw [this] at hr; cases hr
  · refine ⟨_, List.mem_cons_self, el .regular "slot" [] 20, List.mem_cons_self, by rfl⟩
  · have : renderTags (mkCtx syn st o (comp as template)) = [⟨30, 40⟩] := rfl
    rw [this]; simp
  · rintro ⟨r, hr, _⟩
    have : (mkCtx syn st o (comp as template)).refs = [] := rfl
    rw [this] at hr; cases hr

/-! ## The module of the component -/

/-- The module of the component with the tag, with the option `b`. -/
def tagged (b : Bool) : Mod Val Js :=
  modOf (xctx syn st {} (co b) (comp [ceText] template)) [] "m" false fun _ => none

/-- The world of a program at its start. -/
def w0 : World CV Val St := { st := {} }

theorem threw_ok : ∀ b, ((run quiet w0 [tagged b]).2[0]?).bind (·.threw) = none := by decide +kernel

/-- `option_alone_define` applies to a program with the module alone. -/
theorem define_ok (b : Bool) :
    ∃ w w1 o w', At quiet w0 [tagged b] (tagged b) w w1 o w' ∧ o.threw = none := by
  obtain ⟨w, w1, o, w', a, hw, ho⟩ := at_of_mem quiet w0 [tagged b] 0 (tagged b) rfl
  refine ⟨w, w1, o, w', a, ?_⟩
  have h : ((run quiet w0 [tagged b]).2[0]?).bind (·.threw) = none := threw_ok b
  rw [ho] at h; exact h

/-- `null_ordinary` applies to a program with the module of `customElement={null}` alone. -/
theorem null_ok (b : Bool) : ∃ w w1 o w', At quiet w0
    [modOf (xctx syn st {} (co b) (comp [ce "null"] template)) [] "m" false fun _ => none]
    (modOf (xctx syn st {} (co b) (comp [ce "null"] template)) [] "m" false fun _ => none)
    w w1 o w' := by
  obtain ⟨w, w1, o, w', a, _, _⟩ := at_of_mem quiet w0
    [modOf (xctx syn st {} (co b) (comp [ce "null"] template)) [] "m" false fun _ => none] 0 _ rfl
  exact ⟨w, w1, o, w', a⟩

/-! ## ce.compile.boolean-inference -/

/-- `let { flag = false, c: on = $bindable(true) } = $props(); let s = $state(false); let v = true;` -/
def inst : List Es :=
  [.varDecl .let_ [.declarator (.objectPat
      [.property [] (.defaultVal (.ident "flag" ⟨6, 10⟩) (.lit (.boolean false) ⟨13, 18⟩) ⟨6, 18⟩) ⟨6, 18⟩,
       .property [] (.defaultVal (.ident "on" ⟨23, 25⟩) (.call (.ident "$bindable" ⟨28, 37⟩)
         [.lit (.boolean true) ⟨38, 42⟩] false ⟨28, 43⟩) ⟨23, 43⟩) ⟨20, 43⟩] ⟨4, 45⟩)
      [.call (.ident "$props" ⟨48, 54⟩) [] false ⟨48, 56⟩] ⟨4, 56⟩] ⟨0, 57⟩,
   .varDecl .let_ [.declarator (.ident "s" ⟨62, 63⟩) [.call (.ident "$state" ⟨66, 72⟩)
      [.lit (.boolean false) ⟨73, 78⟩] false ⟨66, 79⟩] ⟨62, 79⟩] ⟨58, 80⟩,
   .varDecl .let_ [.declarator (.ident "v" ⟨85, 86⟩) [.lit (.boolean true) ⟨89, 93⟩] ⟨85, 93⟩] ⟨81, 94⟩]

/-- `const m = true;` in the module script. -/
def mods : List Es :=
  [.varDecl .const_ [.declarator (.ident "m" ⟨6, 7⟩) [.lit (.boolean true) ⟨10, 14⟩] ⟨6, 14⟩] ⟨0, 15⟩]

/-- The hypotheses of `fallback_inferred`. -/
theorem fallback_ok : ∃ i v, Declares inst "flag" i (some v) ∧ isPropsInit i = true ∧
    Once inst "flag" :=
  ⟨_, _, ⟨_, _, _, _, _, List.mem_cons_self, List.mem_cons_self, .default List.mem_cons_self⟩,
    by decide +kernel, _, by rfl, by decide +kernel⟩

/-- The hypotheses of `variable_inferred`. -/
theorem variable_ok : ∃ e v, Declares inst "v" [e] v ∧ isPropsInit [e] = false ∧ Once inst "v" :=
  ⟨_, _, ⟨_, _, _, _, _, .tail _ (.tail _ List.mem_cons_self), List.mem_cons_self, .ident _ _⟩,
    by decide +kernel, _, by rfl, by decide +kernel⟩

/-- The hypotheses of `module_inferred`. -/
theorem module_ok : ∃ e v, Declares mods "m" [e] v ∧ Once mods "m" ∧ NoDecl inst "m" :=
  ⟨_, _, ⟨_, _, _, _, _, List.mem_cons_self, List.mem_cons_self, .ident _ _⟩,
    ⟨_, by rfl, by decide +kernel⟩, lastOf_noDecl.mp (by rfl)⟩

#guard (["flag", "on", "c", "s", "v", "m"].filter (boolBinding true inst mods [])) == ["flag", "on", "v", "m"]
#guard (["flag", "on", "c", "s", "v", "m"].filter (boolBinding true inst mods ["m"])) == ["flag", "on", "v"]
#guard (["flag", "on", "c", "s", "v", "m"].filter (boolBinding false inst mods [])) == ["v", "m"]

/-! A key that `props` lists twice keeps its place and has the last value (`configProps_find`). -/
#guard ((([⟨"a", none, false, some .string⟩, ⟨"b", none, false, none⟩, ⟨"a", none, false, none⟩] : List ConfigProp).foldl
  setConfig []).map fun p => (p.name, p.type.isSome)) == [("a", false), ("b", false)]

/-- The trees of the two scripts. -/
def groups : List PlacedGroup :=
  [⟨mods, ⟨0, 20⟩, .moduleScript⟩, ⟨inst, ⟨30, 130⟩, .instanceScript⟩]

/-- `customElement={{ tag: 'c-e', props: { flag: {} } }}`. -/
def y (b : Bool) : XCtx := xctx syn st {} (co b) (comp [ce "config"] template)

/-- The configuration of the attribute. -/
def cfg (b : Bool) : Config Js := config (y b) [prop "tag" "'c-e'" 11, prop "props" "props" 12]

/-- The host component of the module. -/
def host (b : Bool) : PComp TVal :=
  hostComp (modOf (y b) groups "m" false fun _ => none) (cfg b) true [] []

/-- The hypotheses of `inferred_change` and `inferred_connect` about the component: the configuration is
    that of the module, lists `flag` without a type, and the attribute `flag` belongs to it. -/
theorem inferred_ok (b : Bool) :
    (modOf (y b) groups "m" false fun _ => (none : Option TVal)).config = some (cfg b) ∧
    (∃ p, (cfg b).props.find? (·.name == "flag") = some p ∧ p.type = none) ∧
    BoolInitial true (scriptRoots groups .instanceScript) (scriptRoots groups .moduleScript)
      (snippetNames (y b).x.c) "flag" ∧
    (host b).toComp = (modOf (y b) groups "m" false fun _ => none).comp (cfg b) ∧
    ∃ d, AttrOf (host b).low (host b).defs "flag" d ∧ d.name = "flag" := by
  refine ⟨by rfl, ⟨_, by rfl, by rfl⟩, (boolBinding_iff _ _ _ _ _).mp (by cases b <;> decide +kernel), rfl,
    { name := "flag", attr := none, reflect := false, type := some .boolean }, ?_, rfl⟩
  constructor <;> cases b <;> decide +kernel

/-- The value of `flag` in the instance after the steps, or its absence. -/
def after (ss : List (Pkg19CustomElements03.PStep TVal)) : String :=
  match Pkg19CustomElements03.runP (host true) (oracleT Pkg19CustomElements03.oracleA) PHost.new ss with
  | .ok x => ((x.h.inst.bind fun i => getAttr "flag" i.props).map (·.val.show)).getD "none"
  | .error _ => "error"

#guard after [.attr "flag" (some "false"), .connect, .settle] == "boolean:true"
#guard after [.attr "flag" (some ""), .connect, .settle, .attr "flag" none] == "boolean:false"

end SvelteElements.Pkg19CustomElements02.Examples
