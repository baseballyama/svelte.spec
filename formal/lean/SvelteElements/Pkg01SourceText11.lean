/-
  Annex D.12 (SvelteElements), work package 01-source-text-11, part 2: a compilation with its whole options
  object (sec-compile-options): the validation, the calls of the function options, the record of
  ResolveComponentOptions, the diagnostics, and `warningFilter`. The subcommand `pkg-01-source-text-11` runs
  `compile` and `compileModule`.

  * `PVal` is a value of the options object of a project. A function option is a Lean function from the
    argument of the call to the result, and the only way in which `resolve` gets the result is `call`, which
    records the argument. So the list of calls in the outcome is what the compiler did.
  * `resolve` is ResolveComponentOptions (sec-resolvecomponentoptions) and the call of
    ComponentRendererModule (sec-componentrenderermodule); its result is the record `Effective`.
  * All other checks (`Pkg01SourceText09.diagnostics`) read the options only through `Effective.toCompile`.
  * The filter is applied last, to every warning.
-/
import SvelteStatic.Pkg01SourceText11
import SvelteElements.Pkg01SourceText09
import SvelteElements.Pkg22CustomRenderers01Select

namespace SvelteElements.Pkg01SourceText11

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText11
open SvelteElements.Pkg22CustomRenderers01 (callArg optAttr a11yOption)

/-! ## The options object -/

mutual

/-- A value of the options object of a project (sec-compile-options): a value as ValidateCompileOptions
    distinguishes them, a function, by its result for each argument, or an object with such values. -/
inductive PVal where
  | value (v : OptValue)
  | fn (f : OptValue → OptValue)
  | object (props : List PProp)

/-- A property of an options object: its key and value. -/
structure PProp where
  key : String
  value : PVal

end

mutual

/-- The value as the checks take it (`SvelteStatic.OptValue`), in which a function is given by what it returns
    for the argument `a`. Only `Options.accepts` and the normalized options read it; neither
    looks at the result of a function of the project. -/
def PVal.at (a : OptValue) : PVal → OptValue
  | .value v => v
  | .fn f => .function (f a)
  | .object ps => .object (atProps a ps)

/-- `PVal.at` for each property. -/
def atProps (a : OptValue) : List PProp → List OptProp
  | [] => []
  | ⟨k, v⟩ :: ps => ⟨k, v.at a⟩ :: atProps a ps

end

/-- Get(o, k) (sec-validatecompileoptions step 3.a). -/
def PVal.get : PVal → String → PVal
  | .value v, k => .value (v.get k)
  | .fn _, _ => .value .undefined
  | .object ps, k => (ps.find? (·.key == k)).elim (.value .undefined) (·.value)

/-- The function that a value is, if IsCallable(v) (sec-evaluatefunctionoption step 1). -/
def PVal.asFn : PVal → Option (OptValue → OptValue)
  | .fn f => some f
  | .value (.function r) => some fun _ => r
  | _ => none

/-! ## Calls -/

/-- A call of a function option: the option and the argument (sec-evaluatefunctionoption step 1). -/
structure Call where
  option : String
  arg : OptValue

/-- A computation that calls functions of the options object and can throw a compile error: the calls, in
    order, and the error or the result. -/
structure Run (α : Type) where
  calls : List Call
  result : Except XCode α

namespace Run

/-- A result without a call. -/
def ret {α : Type} (a : α) : Run α := ⟨[], .ok a⟩

/-- A compile error (sec-evaluatefunctionoption step 3). -/
def throw {α : Type} (e : XCode) : Run α := ⟨[], .error e⟩

/-- One computation after another; an error ends both. -/
def bind {α β : Type} (m : Run α) (f : α → Run β) : Run β :=
  match m.result with
  | .error e => ⟨m.calls, .error e⟩
  | .ok a => ⟨m.calls ++ (f a).calls, (f a).result⟩

/-- Call(f, undefined, « arg »), recorded. -/
def call (option : String) (f : OptValue → OptValue) (arg : OptValue) : Run OptValue :=
  ⟨[⟨option, arg⟩], .ok (f arg)⟩

end Run

/-! ## ResolveComponentOptions -/

/-- The values of `css` (sec-compile-options-list). -/
inductive CssMode where
  | external
  | injected
deriving DecidableEq, Repr, Inhabited, Lean.ToJson

/-- The accepted results for `css` (options.compile.css-value, options.compile.css-function). -/
def cssMode : OptValue → Option CssMode
  | .string "external" => some .external
  | .string "injected" => some .injected
  | _ => none

/-- The accepted results for `customElement` (options.compile.custom-element-function). -/
def asBool : OptValue → Option Bool
  | .bool b => some b
  | _ => none

/-- `v`, or the default of the option when it is undefined (sec-validatecompileoptions step 3.e). -/
def orElse (v d : OptValue) : OptValue := if v.isDefined then v else d

/-- EvaluateFunctionOption(v, accepted, filename) (sec-evaluatefunctionoption) for the option `n`, whose
    default is `d`; `read` gives the accepted values. -/
def evaluate {α : Type} (n : String) (v : PVal) (d : OptValue) (arg : OptValue)
    (read : OptValue → Option α) : Run α :=
  Run.bind (match v.asFn with
    | some f => .call n f arg
    | none => .ret (orElse (v.at arg) d)) fun r =>
  match read r with
  | some x => .ret x
  | none => .throw .options_invalid_value

/-- StaticOptionValue (sec-staticoptionvalue) when it is a literal value. -/
def staticLit (syn : JsSyntax) (v : AttrValue) : Option JsLiteral :=
  match v.chunkList with
  | [] => some (.boolean true)
  | [.text _ d _] => some (.string d)
  | [.expression e _] => match syn.bareShape e with
    | .literal l => some l
    | _ => none
  | _ => none

/-- The Boolean value of an attribute (options.element.boolean). -/
def attrBool (syn : JsSyntax) (a : Attribute) : Option Bool :=
  match staticLit syn a.value with
  | some (.boolean b) => some b
  | _ => none

/-- The namespaces (sec-compile-options-list). -/
inductive NsMode where
  | html
  | svg
  | mathml
deriving DecidableEq, Repr, Inhabited, Lean.ToJson

/-- The namespace that a String selects in `<svelte:options>` (options.element.namespace-value,
    options.element.namespace-uri). -/
def nsOf : String → Option NsMode
  | "html" => some .html
  | "svg" | "http://www.w3.org/2000/svg" => some .svg
  | "mathml" | "http://www.w3.org/1998/Math/MathML" => some .mathml
  | _ => none

/-- The namespace of a `namespace` attribute. -/
def attrNs (syn : JsSyntax) (a : Attribute) : Option NsMode :=
  match staticLit syn a.value with
  | some (.string s) => nsOf s
  | _ => none

/-- The namespace of the compile option (its values are validated, options.compile.invalid-value). -/
def optionNs : OptValue → NsMode
  | .string s => (nsOf s).getD .html
  | _ => .html

/-- *effective* of ResolveComponentOptions (sec-resolvecomponentoptions), with the options that the checks
    of a component read. `customRenderer` is the option of ComponentRendererModule, with the result of its
    call. -/
structure Effective where
  css : CssMode
  runes : Option Bool
  «namespace» : NsMode
  immutable : Bool
  accessors : Bool
  preserveWhitespace : Bool
  customElement : Bool
  async : Bool
  customRenderer : OptValue
deriving Inhabited

/-- A Boolean option after its validation: the default is `false`. -/
def optionBool (v : OptValue) : Bool := (asBool v).getD false

/-- Step 2 of ResolveComponentOptions for a Boolean option: the attribute if it is present, else the compile
    option. (A value of the attribute that is no Boolean is an error, options.element.boolean.) -/
def pickBool (syn : JsSyntax) (c : Component) (n : String) (v : OptValue) : Bool :=
  match optAttr c n with
  | some a => (attrBool syn a).getD false
  | none => optionBool v

/-- Step 2 of ResolveComponentOptions for `namespace`. -/
def pickNs (syn : JsSyntax) (c : Component) (v : OptValue) : NsMode :=
  match optAttr c "namespace" with
  | some a => (attrNs syn a).getD .html
  | none => optionNs v

/-- Step 3 of ResolveComponentOptions: with a `css` attribute the compile option is not read. -/
def resolveCss (o : PVal) (arg : OptValue) (c : Component) : Run CssMode :=
  match optAttr c "css" with
  | some _ => .ret .injected
  | none => evaluate "css" (o.get "css") (.string "external") arg cssMode

/-- Step 4 of ResolveComponentOptions. The result of a function is not validated
    (sec-compile-options-errors). -/
def resolveRunes (syn : JsSyntax) (o : PVal) (arg : OptValue) (c : Component) : Run (Option Bool) :=
  match optAttr c "runes" with
  | some a => .ret (attrBool syn a)
  | none => match (o.get "runes").asFn with
    | some f => Run.bind (.call "runes" f arg) fun r => .ret (asBool r)
    | none => .ret (asBool ((o.get "runes").at arg))

/-- Step 6 of ResolveComponentOptions: ceOption, whatever the attributes of the component. -/
def resolveCe (o : PVal) (arg : OptValue) : Run Bool :=
  evaluate "customElement" (o.get "customElement") (.bool false) arg asBool

/-- The steps of ComponentRendererModule (sec-componentrenderermodule) that read
    `experimental.customRenderer`: a function is called only without a `customRenderer` attribute, and its
    result is a String or null. The result is the option for the rest of the checks, with a function given by
    its result; for a function that is not called, null stands for a result that nothing reads. -/
def resolveRenderer (o : PVal) (arg : OptValue) (c : Component) : Run OptValue :=
  let v := (o.get "experimental").get "customRenderer"
  match v.asFn with
  | none => .ret (v.at arg)
  | some f => match optAttr c "customRenderer" with
    | some _ => .ret (.function .null)
    | none => Run.bind (.call "experimental.customRenderer" f arg) fun
      | .string s => .ret (.function (.string s))
      | .null => .ret (.function .null)
      | _ => .throw .options_invalid_value

/-- ResolveComponentOptions(compileOptions, record, filename) (sec-resolvecomponentoptions), and the call
    of ComponentRendererModule. -/
def resolve (syn : JsSyntax) (o : PVal) (filename : String) (c : Component) : Run Effective :=
  let arg := callArg filename
  Run.bind (resolveCss o arg c) fun css =>
  Run.bind (resolveRunes syn o arg c) fun runes =>
  Run.bind (resolveCe o arg) fun ce =>
  Run.bind (resolveRenderer o arg c) fun renderer =>
  .ret { css, runes, «namespace» := pickNs syn c ((o.get "namespace").at arg),
         immutable := pickBool syn c "immutable" ((o.get "immutable").at arg),
         accessors := pickBool syn c "accessors" ((o.get "accessors").at arg),
         preserveWhitespace := pickBool syn c "preserveWhitespace" ((o.get "preserveWhitespace").at arg),
         customElement := ce, async := optionBool (((o.get "experimental").get "async").at arg),
         customRenderer := renderer }

/-- The options object that the other checks get: only the options of the record. -/
def Effective.toCompile (e : Effective) : OptValue :=
  .object [⟨"runes", (e.runes.map OptValue.bool).getD .undefined⟩, ⟨"customElement", .bool e.customElement⟩,
    ⟨"experimental", .object [⟨"async", .bool e.async⟩, ⟨"customRenderer", e.customRenderer⟩]⟩]

/-! ## Diagnostics and the filter -/

/-- A diagnostic of the compile options (it has no position, `noSpan`). -/
def optionDiag (k : AnyCode) : UDiag := ⟨match k with | .base c => .base c | .ext c => .ext c, noSpan⟩

/-- The object that `warningFilter` gets for a warning (options.compile.warning-filter): it has the property
    `code`; the other properties `extra` are implementation-defined. -/
def warningObject (extra : UDiag → List OptProp) (d : UDiag) : OptValue :=
  .object (⟨"code", .string d.code.name⟩ :: extra d)

/-- Whether a diagnostic is reported (options.compile.warning-filter): an error, a warning without a
    filter, or a warning for which the filter does not return a falsy value. -/
def passes (o : PVal) (extra : UDiag → List OptProp) (d : UDiag) : Bool :=
  d.severity == .error || match (o.get "warningFilter").asFn with
    | some f => (f (warningObject extra d)).truthy
    | none => true

/-- The codes that only the compile options have. -/
def optionCode : UCode → Bool
  | .ext .options_unrecognised | .ext .options_removed | .ext .options_invalid_value
  | .ext .options_removed_loop_guard_timeout | .ext .options_removed_enable_sourcemap
  | .ext .options_removed_hydratable | .ext .options_renamed_ssr_dom => true
  | _ => false

/-- A diagnostic of the compile options: one of `optionCode`, or a warning about `accessors` or `immutable`
    without a position (the attributes with these names have the same codes at their position,
    options.element.accessors-runes). -/
def isOptionDiag (d : UDiag) : Bool :=
  optionCode d.code || (decide (d.code = .base .options_deprecated_accessors ∨
    d.code = .base .options_deprecated_immutable) && decide (d.span = noSpan))

/-! ## A component compilation -/

/-- The input of a component compilation: the answers of the oracles for the component (the compile options,
    the filter and the renderer option in `u` are not read), the options object, the `filename`, and the
    implementation-defined properties of warning objects. -/
structure Input where
  u : UInput
  options : PVal
  filename : String
  extra : UDiag → List OptProp := fun _ => []

/-- What a compilation does: the calls of function options (without those of `warningFilter`), the
    diagnostics it reports, and the resolved options, if there is no error in them. -/
structure Outcome where
  calls : List Call
  diagnostics : List UDiag
  effective : Option Effective

/-- The options object as the validation reads it. -/
def Input.object (i : Input) : OptValue := i.options.at (callArg i.filename)

/-- The syntax oracle of the input. -/
def Input.syn (i : Input) : JsSyntax := uSyn i.u.groups i.u.syntax

/-- The input of the other checks: the resolved options, and no filter. -/
def restInput (i : Input) (e : Effective) : UInput :=
  { i.u with compileOptions := e.toCompile, filtered := [], renderer := a11yOption e.customRenderer }

/-- The diagnostics of all checks other than those of the compile options, before the filter.
    `Pkg01SourceText09.diagnostics` checks the options that it gets again; these are valid, and what it says
    about them is left out. (Its check compares values with the derived equality of `OptValue`, a `partial`
    function about which nothing can be proved. The subcommand compares the two.) -/
def rest (i : Input) (e : Effective) (c : Component) : List UDiag :=
  (Pkg01SourceText09.diagnostics (restInput i e) c).filter fun d => !isOptionDiag d

/-- The compilation of a component (sec-compile-options, sec-resolvecomponentoptions): an error of the options
    is the only diagnostic, "whatever the source text" (sec-compile-options-errors). -/
def compile (i : Input) (c : Component) : Outcome :=
  match Options.validate i.object with
  | .error k => ⟨[], [optionDiag (.ext k)], none⟩
  | .ok ws =>
    let r := resolve i.syn i.options i.filename c
    match r.result with
    | .error k => ⟨r.calls, (ws.map optionDiag ++ [optionDiag (.ext k)]).filter (passes i.options i.extra), none⟩
    | .ok e => ⟨r.calls, (ws.map optionDiag ++ rest i e c).filter (passes i.options i.extra), some e⟩

/-! ## A module compilation -/

/-- The input of a module compilation (sec-svelte-modules). -/
structure ModInput where
  m : ModuleInput
  side : SideTable
  options : PVal
  filename : String
  extra : UDiag → List OptProp := fun _ => []

/-- The options object as the validation reads it. -/
def ModInput.object (i : ModInput) : OptValue := i.options.at (callArg i.filename)

/-- The diagnostics of a module other than those of the compile options, before the filter. Of the options, a
    module reads only `experimental.async`. -/
def moduleRest (i : ModInput) : List UDiag :=
  (Pkg08Async01.checkAsyncModule i.m i.side (.object [⟨"experimental", .object [⟨"async",
    .bool (optionBool ((i.object.get "experimental").get "async"))⟩]⟩]) []).filter fun d => !isOptionDiag d

/-- The compilation of a Svelte module (sec-svelte-modules, sec-validatecompileoptions). -/
def compileModule (i : ModInput) : List UDiag :=
  match validateModule i.object with
  | .error k => [optionDiag (.ext k)]
  | .ok ws => (ws.map optionDiag ++ moduleRest i).filter (passes i.options i.extra)

end SvelteElements.Pkg01SourceText11
