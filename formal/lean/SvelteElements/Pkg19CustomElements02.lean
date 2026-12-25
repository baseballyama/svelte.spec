/-
  Annex D.12 (SvelteElements), package "19-custom-elements-02": from the source of a component to its
  client module, for custom element components (sec-custom-element-compilation-static).

  `Pkg19CustomElements01.lean` runs client modules whose `customElement` attribute, declared props and
  Boolean literal bindings are given as data. Here they are computed from the abstract syntax of the
  component, by the static semantics of SvelteStatic:

  * `ceAttr`: the custom element configuration of the `svelte:options` element, read by
    `XCtx.readCustomElement` (sec-readcustomelementoption), with the `props` configuration as the
    records that PropsDefinition takes (sec-props-definition);
  * `topBinding`, `boolBinding`: step 2.c of PropsDefinition, "the top-level scope of the instance
    script has a binding named name whose initial value is a Boolean literal", decided over the
    ECMAScript syntax trees (`Es`) of the two scripts with the scope analysis `Es.analyze`;
  * `declaredProps`, `exportNames`: the other lists of sec-custom-element-compilation-static;
  * `modOf`: the client module of the component for `Pkg19CustomElements01.evalMod`.

  The checks are those of `SvelteStatic.checkAll`; `xctx` is the context that it builds. JavaScript
  enters as the oracles of SvelteCore, SvelteStatic and `ModOracle`, which stay parameters.
  See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteStatic
import SvelteElements.Pkg19CustomElements01

namespace SvelteElements.Pkg19CustomElements02

open SvelteCore SvelteStatic SvelteStatic.Es SvelteElements.CE SvelteElements.Pkg19CustomElements01

/-! ## The `customElement` attribute and the compile option -/

/-- The context of the rules of `checkAll` for a component (sec-resolvecomponentoptions). -/
def xctx (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (c : Component) : XCtx :=
  ⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩

/-- `Attr c a`: the component has one `svelte:options` element, and `a` is its only attribute named
    `customElement` (options.element.duplicate and attr.duplicate reject every other component that
    has the attribute). -/
def Attr (c : Component) (a : Attribute) : Prop :=
  ∃ e, c.options = [e] ∧ (XCtx.plainAttrs e).filter (·.name == "customElement") = [a]

/-- `NoAttr c`: no `svelte:options` element has an attribute named `customElement`. -/
def NoAttr (c : Component) : Prop :=
  ∀ e ∈ c.options, ∀ a, AttrItem.attribute a ∈ e.attributes → a.name ≠ "customElement"

/-- The value of an attribute starts with the expression `null`: `customElement={null}`
    (ce.compile.null, options.ce.null). -/
def IsNull (syn : JsSyntax) (a : Attribute) : Prop :=
  ∃ e sp, a.value.chunkList.head? = some (.expression e sp) ∧ syn.bareShape e = .literal .null

/-- The attribute has the tag name `t` (ce.compile.option-alone): its value is the static text `t`,
    or an object literal that ReadCustomElementOption accepts and whose `tag` property is the String
    `t`; and ValidateCustomElementTagName accepts `t`, which is not empty (the empty String is
    implementation-defined, Annex E). -/
def HasTag (y : XCtx) (a : Attribute) (t : String) : Prop :=
  t ≠ "" ∧ XCtx.validateTagName (some t) = none ∧
  ((∃ q raw sp, a.value = .chunks q [.text raw t sp]) ∨
   (∃ e sp ps p, a.value.chunkList.head? = some (.expression e sp) ∧ y.x.syn.bareShape e = .object ps ∧
      y.readCustomElement a = .ok (some ps) ∧ XCtx.propNamed ps "tag" = some p ∧
      y.x.syn.shape p.value = .literal (.string t)))

/-! ## The custom element configuration (sec-readcustomelementoption) -/

/-- The last property of an object literal with the identifier key `k`: the one whose value the
    object has (ECMA-262 PropertyDefinitionEvaluation). -/
def lastNamed (ps : List JsProperty) (k : String) : Option JsProperty := XCtx.propNamed ps.reverse k

/-- The `type` of a property of the `props` configuration (sec-props-definition). -/
def typeOf : String → Option PType
  | "String" => some .string
  | "Number" => some .number
  | "Boolean" => some .boolean
  | "Array" => some .array
  | "Object" => some .object
  | _ => none

/-- One property `name: { attribute, reflect, type }` of the `props` configuration
    (sec-props-definition, PropsDefinition steps 2.a and 2.b). -/
def configProp (y : XCtx) (q : JsProperty) : Option ConfigProp :=
  match q.key with
  | .name n =>
    let qs := match y.propValueShape q with | .object qs => qs | _ => []
    let str (k : String) : Option String := (lastNamed qs k).bind fun r =>
      match y.propValueShape r with | .literal (.string s) => some s | _ => none
    some { name := n, attr := (str "attribute").filter (· ≠ ""),
           reflect := (lastNamed qs "reflect").any fun r =>
             y.propValueShape r == .literal (.boolean true),
           type := (str "type").bind typeOf }
  | _ => none

/-- Add a property to a `props` configuration: a property with the same key as an earlier one replaces
    it at its place, as in every object literal (ECMA-262 PropertyDefinitionEvaluation). -/
def setConfig (l : List ConfigProp) (p : ConfigProp) : List ConfigProp :=
  if l.any (·.name == p.name) then l.map (fun q => if q.name == p.name then p else q) else l ++ [p]

/-- The `props` configuration (sec-props-definition): one entry for each key, the last one written
    (`configProps_find`). -/
def configProps (y : XCtx) (ps : List JsProperty) : List ConfigProp :=
  match (XCtx.propNamed ps "props").map y.propValueShape with
  | some (.object qs) => (qs.filterMap (configProp y)).foldl setConfig []
  | _ => []

/-- The configuration of an accepted object literal: [[Tag]] (absent when it is the empty String),
    [[Props]], [[Shadow]] and [[Extend]] (sec-readcustomelementoption steps 8 to 13). The expressions
    stay JavaScript fragments. -/
def config (y : XCtx) (ps : List JsProperty) : Config Js :=
  { tag := (XCtx.propNamed ps "tag").bind fun p => match y.propValueShape p with
      | .literal (.string s) => if s = "" then none else some s
      | _ => none,
    props := configProps y ps,
    shadow := match XCtx.propNamed ps "shadow" with
      | none => .absent
      | some p => match y.propValueShape p with
        | .literal (.string "open") => .openStr
        | .literal (.string "none") => .none
        | _ => .obj p.value,
    extend := (XCtx.propNamed ps "extend").map (·.value) }

/-- The `customElement` attribute as the client module sees it: what ReadCustomElementOption returns
    for the `svelte:options` element (sec-readcustomelementoption). An attribute with an error gives
    no module. -/
def ceAttr (y : XCtx) : CeAttr Js :=
  match y.optionsAttr "customElement" with
  | none => .absent
  | some a =>
    match y.readCustomElement a with
    | .error _ => .absent
    | .ok (some ps) => .obj (config y ps)
    | .ok none =>
      match a.value.chunkList.head? with
      | some (.expression _ _) => .null
      | _ => match y.x.staticOptionValue a.value with
        | .str t => if t = "" then .obj {} else .tag t
        | _ => .obj {}

/-! ## Boolean literal bindings (PropsDefinition step 2.c) -/

/-- The statements of a script of the component, as syntax trees (sec-annex-d-static-es). -/
def scriptRoots (gs : List PlacedGroup) (p : Es.Place) : List Es :=
  (gs.filter fun g => decide (g.place = p)).flatMap (·.roots)

/-- The declarations of a script in its top-level scope, in source order: the lexical declarations of
    the top level, and every `var` declaration outside a function (sec-scope-tree items 1 and 2,
    ECMA-262 VarScopedDeclarations). -/
def topDecls (roots : List Es) : List Es.Decl :=
  Es.frameOf (Es.decls (Es.analyze roots)) Es.outerScope

/-- Whether a declaration of the instance script is a binding of the instance scope: an import
    declares in the module scope, a type-only import nothing (scope.import-hoisting). -/
def ownDecl (d : Es.Decl) : Bool := decide (d.form ≠ .import_ ∧ d.form ≠ .typeImport)

/-- The last element that satisfies `p`. -/
def lastOf {α : Type} (p : α → Bool) (l : List α) : Option α := (l.filter p).getLast?

/-- The fallback of a prop without its `$bindable` call: `$bindable(e)` is the fallback `e`, and
    `$bindable()` none (sec-bindable-rune). -/
def unbindable : Es → Option Es
  | .call (.ident "$bindable" _) args _ _ => args.head?
  | v => some v

/-- A property of the pattern of a `$props()` declaration: its local name and its fallback value
    (sec-props-rune). -/
def propFallback : Es → Option (String × Option Es)
  | .property _ (.ident n _) _ => some (n, none)
  | .property _ (.defaultVal (.ident n _) v _) _ => some (n, unbindable v)
  | .rest (.ident n _) _ => some (n, none)
  | _ => none

/-- The local names and fallback values of a declarator `{ ... } = $props()` (sec-props-rune). -/
def declFallbacks : Es → List (String × Option Es)
  | .declarator (.objectPat ps _) i _ => if Es.isPropsInit i then ps.filterMap propFallback else []
  | _ => []

/-- The local names and fallback values of the `$props()` declarations at the top level of the
    instance script (props.early.placement: there is no other place, and props.early.duplicate: at
    most one). -/
def fallbacks (roots : List Es) : List (String × Option Es) :=
  roots.flatMap fun
    | .varDecl _ ds _ => ds.flatMap declFallbacks
    | _ => []

/-- The initial value of a declaration of the instance script (PropsDefinition step 2.c): the
    fallback value of a declared prop (in runes mode, where `$props` is the rune), and the
    initializer of any other variable; none for a declaration without initializer. -/
def initialOf (runes : Bool) (roots : List Es) (d : Es.Decl) : Option Es :=
  if runes && Es.isPropsInit d.init then
    (lastOf (·.1 == d.name) (fallbacks roots)).bind (·.2)
  else d.init.head?

/-- The binding of the name `n` in the top-level scope of the instance script, "including the
    bindings of the module script that it sees" (PropsDefinition step 2.c), with its initial value:
    the declaration of the instance script; else a snippet block at the top level of the template
    (scope.top-level-snippet), which has none; else the declaration of the module script. Of several
    `var` declarations of a name the last one counts. -/
def topBinding (runes : Bool) (inst mods : List Es) (snippets : List String) (n : String) :
    Option (Option Es) :=
  match lastOf (fun d => d.name == n && ownDecl d) (topDecls inst) with
  | some d => some (initialOf runes inst d)
  | none =>
    if snippets.contains n then some none else
    (lastOf (fun d => d.name == n && ownDecl d) (topDecls mods)).map (·.init.head?)

/-- A Boolean literal, `true` or `false`. -/
def isBoolLit : Es → Bool
  | .lit (.boolean _) _ => true
  | _ => false

/-- PropsDefinition step 2.c for a name (ce.compile.boolean-inference). -/
def boolBinding (runes : Bool) (inst mods : List Es) (snippets : List String) (n : String) : Bool :=
  (topBinding runes inst mods snippets n).any (·.any isBoolLit)

/-! ## Declared props and export names -/

/-- The names of the declared props, in declaration order (sec-custom-element-compilation-static):
    in runes mode the keys of the `$props()` pattern, in legacy mode the exported names of the
    exported `let` and `var` variables (sec-legacy-props-declarations); none starts with `$$`. -/
def declaredProps (x : SvelteStatic.Ctx) : List String :=
  (if x.runes then
    x.instItems.flatMap fun
      | .variableDecl _ ds _ _ => ds.flatMap fun d =>
        if d.init.any (fun i => getRuneName x.syn (instanceScopeEnv x.st x.c) i == some .props) then
          match x.syn.shape d.pattern with
          | .object ps => ps.filterMap fun p => if p.form == .spread then none else
            match p.key with
            | .name k | .literal (.string k) | .literal (.number k) => some k
            | _ => none
          | _ => []
        else []
      | _ => []
  else
    ((declaredInstanceBindings x.c).filter fun b => b.form == .let_ || b.form == .var_).filterMap
      fun b => if b.exported then some b.name else
        (specs x).findSome? fun s => if s.localName == b.name then some s.exported else none).filter
    fun n => !n.startsWith "$$"
where
  /-- The specifiers of the `export { ... }` statements of the instance script. -/
  specs (x : SvelteStatic.Ctx) : List ExportSpecifier := x.instItems.flatMap fun
    | .exportNamed ss none _ => ss
    | _ => []

/-- The export names (sec-custom-element-compilation-static): the exported name of each function,
    class or constant that the instance script exports. -/
def exportNames (x : SvelteStatic.Ctx) : List String :=
  let bs := (declaredInstanceBindings x.c).filter fun b =>
    x.runes || !(b.form == .let_ || b.form == .var_)
  bs.filterMap fun b => if b.exported then some b.name else
    (declaredProps.specs x).findSome? fun s => if s.localName == b.name then some s.exported else none

/-! ## The client module -/

/-- The local names of an import declaration with the names that they import. -/
def specPair : ImportSpecifier → Option (String × String)
  | .defaultImport i => some ("default", i.name)
  | .namespaceImport i => some ("*", i.name)
  | .named n i t => if t then none else some (n, i.name)

/-- A top-level statement of a script as an item of `Pkg19CustomElements01` (sec-script-content); a
    statement that evaluates nothing is none. -/
def itemOf : TopLevelItem → Option (Item Js)
  | .importDecl src specs false _ => some (.imports src (specs.filterMap specPair))
  | .variableDecl _ ds _ code => some (.decl (ds.flatMap fun d => d.names.map (·.name)) code)
  | .functionDecl n _ _ _ code | .classDecl n _ code => some (.decl [n.name] code)
  | .exportNamed _ (some src) _ | .exportAll src _ _ => some (.imports src [])
  | .exportDefault _ code | .labeled _ _ code | .statement code => some (.stmt code)
  | .importDecl _ _ true _ | .exportNamed _ none _ | .typeOnly _ => none

/-- The names of the snippet blocks at the top level of the template (scope.top-level-snippet). -/
def snippetNames (c : Component) : List String := (topSnippetFrame c).bindings.map (·.name)

/-- The client module of a component (sec-custom-element-compilation-client), for the evaluation of
    `Pkg19CustomElements01.lean`: its `customElement` attribute and compile option, its scripts, and
    the lists of sec-custom-element-compilation-static. `gs`: the syntax trees of its scripts;
    `fallback`: the values of the fallbacks. -/
def modOf {W : Type} (y : XCtx) (gs : List PlacedGroup) (id : String) (hmr : Bool)
    (fallback : String → Option W) : Mod W Js :=
  { id, hmr, option := y.x.opts.customElement, attr := ceAttr y,
    script := (itemsOf (moduleScript y.x.c)).filterMap itemOf,
    inst := y.x.instItems.filterMap itemOf,
    declared := declaredProps y.x, fallback,
    boolBinding := boolBinding y.x.runes (scriptRoots gs .instanceScript)
      (scriptRoots gs .moduleScript) (snippetNames y.x.c),
    exports := exportNames y.x }

end SvelteElements.Pkg19CustomElements02
