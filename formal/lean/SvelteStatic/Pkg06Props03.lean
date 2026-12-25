/-
  Annex D.5 (SvelteStatic), package 06-props-03: the early errors of the target of a props
  declaration and of the members of the props object (sec-props-rune-early-errors), the constant
  binding of `$props.id()` (sec-props-id-early-errors), and the warnings of props declarations
  (sec-props-rune-warnings), with the exemption of the arguments of `$inspect`
  (sec-inspect-rune), for a component.

  The program (`Prog`), its scopes, references and declarations, and the shape test `Prog.ok` are
  those of the package 05-derived-effects-01; the options of the component (`XCtx`, `isCE`) are
  those of CodesRules.lean and of the package 06-props-01. The tree of a binding property has no
  key when the key is not computed, so the keys are an input (`KeyEntry`), as the other syntax
  facts of `SideTable`; PropNameOf is computed here.

  `check` tests the input (`okInput`: the shape of parsed trees, a key for every property of a
  props declaration, and spans that identify the identifiers) and reports an input error
  otherwise. The theorems are about every input that `check` accepts.
-/
import SvelteStatic.Pkg05DerivedEffects01Component
import SvelteStatic.Pkg06Props01Call

namespace SvelteStatic.Pkg06Props03

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-! ## Prop names -/

/-- The key of a property of a binding pattern that is not computed (ECMA-262 LiteralPropertyName):
    an IdentifierName with its StringValue, a StringLiteral with its SV, or a NumericLiteral with
    ToString of its NumericValue (an answer of the parser, ECMA-262 Number::toString). -/
inductive PropKey where
  | name (n : String)
  | string (value : String)
  | number (text : String)
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

/-- The key of the property at the span `sp` (sec-propnameof). -/
structure KeyEntry where
  sp : Span
  key : PropKey
deriving Repr, Lean.ToJson, Lean.FromJson

/-- PropNameOf(key) (sec-propnameof). -/
def propNameOf : PropKey → String
  | .name n => n
  | .string v => v
  | .number t => t

/-- The key of the property at the span `sp`. (sec-propnameof) -/
def keyAt (keys : List KeyEntry) (sp : Span) : Option PropKey :=
  (keys.find? (fun k => decide (k.sp = sp))).map (·.key)

/-- Whether a name starts with `$$` (props.early.illegal-name). -/
def reserved (s : String) : Bool :=
  match s.toList with
  | '$' :: '$' :: _ => true
  | _ => false

/-- Whether a text can be ToString of the value of a NumericLiteral: it starts with a digit, or it
    is `Infinity` (ECMA-262 Number::toString of a value that is not negative and not NaN). -/
def numberText (s : String) : Bool :=
  s == "Infinity" || s.toList.head?.any (fun c => '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat)

/-! ## Declarators of the instance script -/

/-- The target and the initializer of every declarator in the instance script, at any depth
    (sec-props-rune-syntax; `$props()` elsewhere is an error of props.early.placement). -/
def scriptDeclarators (p : Prog) : List (Es × List Es) :=
  (p.frags.filter (fun f => decide (f.place = .instanceScript))).flatMap fun f =>
    (nodes f.root).flatMap fun
      | .varDecl _ ds _ => ds.filterMap fun
        | .declarator t i _ => some (t, i)
        | _ => none
      | _ => []

/-- Whether an initializer is a rune call `n(...)` of the rune with the base name `n`
    (sec-getrunename). -/
def runeInit (p : Prog) (n : String) : List Es → Bool
  | [.call (.ident m s) _ _ _] => m == n && p.runeAt s
  | _ => false

/-- Whether an initializer is a rune call `$props.id()` (sec-props-id-syntax). -/
def propsIdInit (p : Prog) : List Es → Bool
  | [.call (.member (.ident m s) [] (.name k) _) _ _ _] => m == "$props" && k == "id" && p.runeAt s
  | _ => false

/-- The targets of the props declarations of the component (sec-props-rune-syntax). -/
def propsTargets (p : Prog) : List Es :=
  (scriptDeclarators p).filterMap fun (t, i) => if runeInit p "$props" i then some t else none

/-! ## Early errors of the target -/

/-- The element of a property without its initializer (props.early.nested). -/
def propElement : Es → Es
  | .defaultVal t _ _ => t
  | v => v

/-- Whether a tree is an identifier. (sec-props-rune-syntax) -/
def isIdent : Es → Bool
  | .ident .. => true
  | _ => false

/-- The early errors of one property of the pattern form: `props_invalid_pattern` for a computed
    key (props.early.computed) and for an element that is not an identifier (props.early.nested),
    and `props_illegal_name` for a prop name that starts with `$$` (props.early.illegal-name). -/
def propertyDiags (keys : List KeyEntry) : Es → List UDiag
  | .property ke v sp =>
    (if ke.isEmpty && isIdent (propElement v) then [] else [⟨.base .props_invalid_pattern, sp⟩]) ++
    (if ke.isEmpty && (keyAt keys sp).any (fun k => reserved (propNameOf k)) then
      [⟨.base .props_illegal_name, sp⟩] else [])
  | _ => []

/-- The early errors of the target of a props declaration: `props_invalid_identifier` for a target
    that is neither an identifier nor an object pattern (props.early.identifier), and the errors of
    the properties. -/
def targetDiags (keys : List KeyEntry) : Es → List UDiag
  | .ident .. => []
  | .objectPat ps _ => ps.flatMap (propertyDiags keys)
  | t => [⟨.base .props_invalid_identifier, t.span⟩]

/-! ## The bindings of a props declaration -/

/-- What a binding of a props declaration is (sec-props-rune-syntax, sec-bindable-rune): a prop that
    is not bindable, a bindable prop, the rest binding, or the binding of the identifier form. -/
inductive BindKind where
  | prop
  | bindable
  | rest
  | whole
deriving Repr, DecidableEq

/-- The binding of a property of the pattern form (sec-props-rune-syntax). -/
def propertyBind (p : Prog) : Es → Option (Span × BindKind)
  | .property _ (.ident _ b) _ => some (b, .prop)
  | .property _ (.defaultVal (.ident _ b) d _) _ =>
    some (b, if runeInit p "$bindable" [d] then .bindable else .prop)
  | .rest (.ident _ b) _ => some (b, .rest)
  | _ => none

/-- The bindings of the target of a props declaration. (sec-props-rune-syntax) -/
def targetBinds (p : Prog) : Es → List (Span × BindKind)
  | .ident _ b => [(b, .whole)]
  | .objectPat ps _ => ps.filterMap (propertyBind p)
  | _ => []

/-- The bindings of the props declarations of the component. (sec-props-rune-syntax) -/
def propsBinds (p : Prog) : List (Span × BindKind) := (propsTargets p).flatMap (targetBinds p)

/-- Whether the declaration at `b` is the rest binding or the binding of the identifier form
    (props.early.illegal-member). -/
def isObjectBind (p : Prog) (b : Span) : Bool :=
  (propsBinds p).any (fun x => decide (x.1 = b) && (x.2 == .rest || x.2 == .whole))

/-- `props_illegal_name` for a member access that is not computed, on the rest binding or on the
    binding of the identifier form, with a name that starts with `$$` (props.early.illegal-member). -/
def memberDiags (p : Prog) : List UDiag :=
  p.nodes.filterMap fun
    | .member (.ident _ s) [] (.name k) sp =>
      if reserved k && (p.lookup s).any (fun d => isObjectBind p d.sp) then
        some ⟨.base .props_illegal_name, sp⟩ else none
    | _ => none

/-! ## The binding of `$props.id()` -/

/-- The names that the assignment and update expressions and the heads of the `for`-`in` and
    `for`-`of` statements of the program assign: AssignedNames of their targets, with the names in
    rest elements and destructuring defaults (sec-assignednames; the target is a tree without
    TypeScript syntax). -/
def assignedNames (p : Prog) : List Span :=
  p.nodes.flatMap fun
    | .assign _ t _ _ | .update t _ | .forInOf _ t _ _ _ => (boundIds t).map (·.2)
    | _ => []

/-- `constant_assignment` for an assignment to the binding that `$props.id()` initializes
    (props.id.early.constant): declared with `let` or `var`, for every name of AssignedNames
    (scope.assign.props-id); declared with `const`, for the names to which the check of a constant
    applies (scope.assign.patterns). A `bind:` directive with that binding gives the same code, or
    `constant_binding` when it is declared with `const`. -/
def idDiags (p : Prog) : List UDiag :=
  (assignedNames p).filterMap (fun s =>
    if (p.lookup s).any (fun d => propsIdInit p d.init && !isConst d) then
      some ⟨.base .constant_assignment, s⟩ else none) ++
  p.assigned.filterMap (fun (_, s) =>
    if (p.lookup s).any (fun d => propsIdInit p d.init && isConst d) then
      some ⟨.base .constant_assignment, s⟩ else none) ++
  p.frags.filterMap (fun f =>
    match f.role, f.root with
    | .bind, .ident _ s => ((p.lookup s).filter (fun d => propsIdInit p d.init)).map (fun d =>
        ⟨.base (if isConst d then .constant_binding else .constant_assignment), s⟩)
    | _, _ => none)

/-! ## Warnings -/

/-- Whether the customElement options of the component include a `props` property: its
    `customElement` attribute is an object literal with that property (props.warn.custom-element,
    sec-svelte-options-custom-element). -/
def hasPropsOption (y : XCtx) : Bool :=
  (y.optionsAttr "customElement").any fun a =>
    match a.value.chunkList.head? with
    | some (.expression e _) => match y.x.syn.bareShape e with
      | .object ps => (XCtx.propNamed ps "props").isSome
      | _ => false
    | _ => false

/-- Whether an element of a pattern is a rest element (props.warn.custom-element). -/
def isRest : Es → Bool
  | .rest .. => true
  | _ => false

/-- Whether a target is that of the identifier form or of a pattern form with a rest property
    (props.warn.custom-element). -/
def readsObject : Es → Bool
  | .ident .. => true
  | .objectPat ps _ => ps.any isRest
  | _ => false

/-- `custom_element_props_identifier` (props.warn.custom-element), at the target. -/
def customElementDiags (y : XCtx) (p : Prog) : List UDiag :=
  if Pkg06Props01.isCE y && !hasPropsOption y then
    ((propsTargets p).filter readsObject).map
      (fun t => ⟨.ext .custom_element_props_identifier, t.span⟩)
  else []

/-- The state variables of the instance script (sec-state-syntax): the bindings of the declarators
    whose initializer is a rune call `$state(...)`. -/
def stateBinds (p : Prog) : List Span :=
  (scriptDeclarators p).flatMap fun (t, i) =>
    if runeInit p "$state" i then (boundIds t).map (·.2) else []

/-- The names that the program assigns (AssignedNames, sec-assignednames), and those that `bind:`
    directives bind. -/
def writtenIds (p : Prog) : List Span :=
  assignedNames p ++
  p.frags.filterMap (fun f => match f.role, f.root with
    | .bind, .ident _ s => some s
    | _, _ => none)

/-- Whether the state variable declared at `b` is reassigned (sec-state-variables): an assignment
    or a binding denotes it. -/
def isReassigned (p : Prog) (b : Span) : Bool :=
  (writtenIds p).any (fun s => (p.lookup s).any (fun d => decide (d.sp = b)))

/-- Whether the declaration at `b` is one whose reads `state_referenced_locally` is about, in this
    package: a binding of a props declaration that is not a bindable prop
    (props.warn.referenced-locally), or a reassigned state variable (inspect.no-referenced-locally,
    state.warn.referenced-locally; the other state variables of that rule are decided by
    `Es.refWarns`). -/
def isLocal (p : Prog) (b : Span) : Bool :=
  (propsBinds p).any (fun x => decide (x.1 = b) && x.2 != .bindable) ||
    (spanIn b (stateBinds p) && isReassigned p b)

/-- Whether a reference causes `state_referenced_locally` (props.warn.referenced-locally,
    props.warn.referenced-locally-inspect, inspect.no-referenced-locally): it denotes such a
    variable, it is a read, it is not inside an argument of `$derived(...)` or `$inspect(...)` nor
    inside a fallback of a props declaration, and the innermost function around it, or the top level
    it belongs to, is that of the declaration. -/
def warns (p : Prog) (r : SiteRef) : Bool :=
  match p.resolve r with
  | none => false
  | some d =>
    isLocal p d.sp && !p.written r.sp && !p.inTrackedArg r.sp && !p.inPropsFallback r.sp &&
      decide ((r.ctx.encl.map (·.sp)).head? = (d.ctx.encl.map (·.sp)).head?)

/-- `state_referenced_locally`, at the reference (props.warn.referenced-locally). -/
def localDiags (p : Prog) : List UDiag :=
  (p.sites.filter (warns p)).map (fun r => ⟨.es .state_referenced_locally, r.sp⟩)

/-! ## The check -/

/-- The spans of the identifiers of a tree. (sec-source-positions) -/
def idents (e : Es) : List Span := (nodes e).filterMap fun | .ident _ s => some s | _ => none

/-- Whether every property of a props declaration without a computed key has a key, and the numeric
    keys are texts of numbers (sec-propnameof). -/
def okKeys (keys : List KeyEntry) (p : Prog) : Bool :=
  keys.all (fun k => match k.key with | .number t => numberText t | _ => true) &&
  (propsTargets p).all fun
    | .objectPat ps _ => ps.all fun
      | .property [] _ sp => (keyAt keys sp).isSome
      | _ => true
    | _ => true

/-- The test of the input (sec-source-positions, sec-annex-d-static-es): `Prog.ok`; the spans
    identify the identifiers of the program and the bindings of the declarations; and the properties
    have keys. -/
def okInput (keys : List KeyEntry) (p : Prog) : Bool :=
  p.ok && decide (p.frags.flatMap (fun f => idents f.root)).Nodup &&
  decide ((propsBinds p).map (·.1) ++ stateBinds p).Nodup && okKeys keys p

/-- The diagnostics of the package (sec-props-rune-early-errors, sec-props-id-early-errors,
    sec-props-rune-warnings). -/
def diags (y : XCtx) (keys : List KeyEntry) (p : Prog) : List UDiag :=
  (propsTargets p).flatMap (targetDiags keys) ++ memberDiags p ++ idDiags p ++
    customElementDiags y p ++ localDiags p

/-- **The check of the package** for a program (sec-props-rune-early-errors,
    sec-props-id-early-errors, sec-props-rune-warnings). -/
def check (y : XCtx) (keys : List KeyEntry) (p : Prog) : Except String (List UDiag) :=
  if okInput keys p then .ok (diags y keys p)
  else .error "the trees do not have the shape of parsed trees, or a property has no key"

/-- **The check of a component**, what the executable runs: the program of the component (its scripts
    and its template) without TypeScript syntax (ts.erase.static). -/
def checkComponent (y : XCtx) (tree : Js → List Es) (keys : List KeyEntry) :
    Except String (List UDiag) :=
  check y keys (componentProg tree (CheckOptions.ofCompile y.co).runes y.x.c).erase

end SvelteStatic.Pkg06Props03
