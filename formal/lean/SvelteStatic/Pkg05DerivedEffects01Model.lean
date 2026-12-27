/-
  Annex D.5 (SvelteStatic), package 05-derived-effects-01: the static rules of `$derived` and
  `$effect` (sec-derived-early-errors, sec-effects-early-errors, sec-effect-root,
  sec-derived-warnings) for Svelte modules and for components, on the ECMAScript syntax trees of
  their JavaScript fragments.

  A program (`Prog`) is a list of fragments: root syntax trees, each with what it is, where it is,
  and the scope chain in which it occurs. A Svelte module is a program (`moduleProg`), and so is a
  component (`componentProg` in Pkg05DerivedEffects01Component.lean, which gives every template
  scope a scope of the chain). The analyses are those of the library: `walk` (EsScope.lean) for the
  declarations, `sw` (ModRunes.lean) for the references with the member accesses and calls around
  them, `resolveIn` for ResolveBinding, `modKeypathCodes` for the early errors of a rune call.

  `check` first tests that the trees have the shape of trees that a parser gives (`Prog.ok`), and
  reports an input error otherwise; the theorems are about every program that `check` accepts as
  input, so this test is not an assumption about the parser.
-/
import SvelteStatic.ModRunesParent
import SvelteStatic.UnifiedTree
import SvelteStatic.UnifiedCodes

namespace SvelteStatic.Pkg05DerivedEffects01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-- Whether a span is in a list (sec-source-positions). -/
def spanIn (s : Span) (l : List Span) : Bool := l.any (fun x => decide (x = s))

theorem spanIn_iff {s : Span} {l : List Span} : spanIn s l = true ↔ s ∈ l := by
  simp [spanIn]

/-! ## Patterns -/

mutual

/-- ECMA-262 BoundNames of a binding pattern, with the span of each identifier
    (sec-derived-variables: "every identifier bound by the pattern"). -/
def boundIds : Es → List (String × Span)
  | .ident n s => [(n, s)]
  | .objectPat ps _ => boundIdsL ps
  | .arrayPat es _ => boundIdsL es
  | .property _ v _ => boundIds v
  | .defaultVal t _ _ => boundIds t
  | .rest a _ => boundIds a
  | _ => []

/-- `boundIds` of the elements of a pattern. (sec-derived-variables) -/
def boundIdsL : List Es → List (String × Span)
  | [] => []
  | e :: es => boundIds e ++ boundIdsL es

end

mutual

/-- The names of the target of an assignment to which the check of a constant applies
    (scope.assign.patterns): the identifier itself, every element of an array pattern and the
    value of every property of an object pattern, recursively, but not an identifier that occurs
    only inside a rest element or a destructuring default (implementation-defined). -/
def assignedIds : Es → List (String × Span)
  | .ident n s => [(n, s)]
  | .objectPat ps _ => assignedIdsL ps
  | .arrayPat es _ => assignedIdsL es
  | .property _ v _ => assignedIds v
  | _ => []

/-- `assignedIds` of the elements of a pattern. (scope.assign.patterns) -/
def assignedIdsL : List Es → List (String × Span)
  | [] => []
  | e :: es => assignedIds e ++ assignedIdsL es

end

mutual

/-- The fallback values (default values) of a binding pattern, at any depth
    (derived.referenced-locally: "the fallback value of a property in the destructuring
    pattern"). -/
def fallbacks : Es → List Es
  | .objectPat ps _ => fallbacksL ps
  | .arrayPat es _ => fallbacksL es
  | .property _ v _ => fallbacks v
  | .defaultVal t v _ => v :: fallbacks t
  | .rest a _ => fallbacks a
  | _ => []

/-- `fallbacks` of the elements of a pattern. (derived.referenced-locally) -/
def fallbacksL : List Es → List Es
  | [] => []
  | e :: es => fallbacks e ++ fallbacksL es

end

/-! ## Programs -/

/-- What the root of a fragment is: a statement of a script or of a module, a declaration tag, the
    initializer of a `{@const}` tag (IsValidStateRunePlacement step 2.a), a binding pattern of the
    template whose names have the declaration form `form`, the expression of a `bind:` directive, or
    another template expression (sec-template-expressions). -/
inductive Role where
  | stmt
  | declTag
  | constInit
  | pattern (form : DeclForm)
  | bind
  | expr
deriving Repr, DecidableEq, Inhabited

/-- A fragment of a program: its root tree, what it is, where it is, and the context in which it
    occurs: the scope chain outside it, and in `encl` the top level it belongs to ("the top level
    of the script counts as one function", derived.referenced-locally). -/
structure Frag where
  root : Es
  role : Role
  place : Es.Place
  ctx : Es.Ctx

/-- A Svelte module or a component (sec-svelte-modules, sec-component-structure): its fragments;
    the spans of the exports that module_illegal_default_export rejects
    (source.export.default-declaration, source.export.default-specifier); and what
    IsStoreSubscription (sec-isstoresubscription) reads: whether the effective `runes` option is
    false, the scope chain of the instance scope (none for a Svelte module, which has no store
    subscriptions), and the local names imported from `svelte/store`. `runesOn` is whether the mode
    is runes mode for a reason other than a rune reference (sec-determinecomponentmode): the
    effective `runes` option is true, or it is absent and an `await` expression is outside every
    function of the instance script or of the template. -/
structure Prog where
  frags : List Frag
  illegalDefaults : List Span := []
  runesOff : Bool := false
  runesOn : Bool := false
  storeChain : Option (List ScopeId) := none
  storeImports : List Span := []
  rootScope : ScopeId := outerScope

/-- The mode in which `sw` reads the root of a fragment (sec-identifier-resolution). -/
def Role.smode : Role → SMode
  | .pattern _ => .decl
  | _ => .expr

/-- The mode in which `walk` reads the root of a fragment (sec-scope-tree). -/
def Role.wmode : Role → Es.Mode
  | .pattern f => .decl f []
  | _ => .expr

/-- The identifier references of a fragment with their sites (sec-identifier-resolution,
    sec-getrunename). -/
def Frag.sites (f : Frag) : List SiteRef := sw f.role.smode [] .other f.ctx f.root

/-- The occurrences of the scope analysis of a fragment (sec-scope-tree). -/
def Frag.items (f : Frag) : List Item := walk f.role.wmode f.ctx f.root

/-- Whether a fragment of the instance script or of the template has an `await` expression outside
    every function (sec-containstoplevelawait). -/
def Frag.hasTopAwait (f : Frag) : Bool :=
  decide (f.place ≠ .moduleScript) &&
    f.items.any (fun | .await _ c false => c.fns.isEmpty | _ => false)

/-- The references of a program (sec-identifier-resolution). -/
def Prog.sites (p : Prog) : List SiteRef := p.frags.flatMap Frag.sites

/-- The declarations of a program (sec-scope-tree). -/
def Prog.decls (p : Prog) : List Decl := Es.decls (p.frags.flatMap Frag.items)

/-- The nodes of the trees of a program (sec-annex-d-static-es). -/
def Prog.nodes (p : Prog) : List Es := nodesL (p.frags.map (·.root))

/-- ResolveBinding of a reference in the scopes of the program (sec-resolvebinding). -/
def Prog.resolve (p : Prog) (r : SiteRef) : Option Decl := resolveIn p.decls r.ctx.chain r.name

/-- The declaration that the reference at the span `s` denotes (sec-resolvebinding). -/
def Prog.lookup (p : Prog) (s : Span) : Option Decl :=
  (p.sites.find? (fun r => decide (r.sp = s))).bind p.resolve

/-! ## Rune references -/

/-- The keypath of a callee and the identifier at its root (GetRuneName steps 2-5,
    sec-getrunename), on the syntax tree. -/
def calleeKeypath : Es → Option (String × String)
  | .ident n _ => some (n, "")
  | .member o [] (.name k) _ => (calleeKeypath o).map (fun (b, kp) => (b, kp ++ "." ++ k))
  | .call (.ident n _) _ _ _ => some (n, "()")
  | _ => none

/-- The rune that the initializer of a declarator calls, by its callee (IsStoreSubscription
    steps 5 and 6, sec-isstoresubscription). -/
def initRuneName : List Es → Option Rune
  | [.call f _ _ _] => (calleeKeypath f).bind (fun (b, kp) => Rune.ofName? (b ++ kp))
  | _ => none

/-- IsStoreSubscription for the base rune name `n` (sec-isstoresubscription, as
    `SvelteStatic.isStoreSubscription`): whether a dollar reference `n` of the component is a
    store subscription and not a rune. In a Svelte module there are none. -/
def Prog.isSub (p : Prog) (n : String) : Bool :=
  p.runesOff ||
  match p.storeChain with
  | none => false
  | some ch =>
    let s := dropChars n 1
    match resolveIn p.decls ch s with
    | none => false
    | some d =>
      let step7 := !(n == "$derived" && spanIn d.sp p.storeImports)
      match initRuneName d.init with
      | some r => r == .props && s != "props" && step7
      | none => step7

/-- FreeRuneReference (sec-freerunereference): the name of the reference is a base rune name, it
    resolves to no binding, and it is not a store subscription. Such a reference decides the mode. -/
def Prog.isFreeRune (p : Prog) (r : SiteRef) : Bool :=
  Rune.baseNames.contains r.name && (p.resolve r).isNone && !p.isSub r.name

/-- Whether the program is in runes mode (sec-determinecomponentmode), as its fields and its
    references say. A Svelte module always is. -/
def Prog.runes (p : Prog) : Bool :=
  !p.runesOff && (p.storeChain.isNone || p.runesOn || p.sites.any p.isFreeRune)

/-- Whether a reference is outside the instance scope, where the store subscriptions are declared
    (ClassifyDollarReferences step i, sec-classifydollarreferences): in a component, a reference of
    the module script. -/
def Prog.outsideInstance (p : Prog) (r : SiteRef) : Bool :=
  match p.storeChain with
  | some (s :: _) => r.ctx.chain.all (fun x => decide (x ≠ s))
  | _ => false

/-- Whether a reference is the callee of a call expression (ClassifyDollarReferences step h). -/
def isCalleeSite (r : SiteRef) : Bool :=
  match r.steps with
  | .callee .. :: _ => true
  | _ => false

/-- Whether a reference is a rune reference (sec-rune-references): its name is a base rune name,
    it resolves to no binding, and it is not a store subscription, or, in runes mode, it is the callee
    of a call in the module script, where the store subscription is not declared
    (store.sub.module-script-rune-callee). -/
def Prog.isRune (p : Prog) (r : SiteRef) : Bool :=
  Rune.baseNames.contains r.name && (p.resolve r).isNone &&
    (!p.isSub r.name || (p.runes && p.outsideInstance r && isCalleeSite r))

theorem Prog.isRune_of_free {p : Prog} {r : SiteRef} (h : p.isFreeRune r = true) :
    p.isRune r = true := by
  simp only [Prog.isFreeRune, Bool.and_eq_true] at h
  simp only [Prog.isRune, h.1.1, h.1.2, h.2, Bool.true_and, Bool.true_or]

/-- Whether the identifier at the span `s` is a rune reference (sec-rune-references). -/
def Prog.runeAt (p : Prog) (s : Span) : Bool :=
  p.sites.any (fun r => decide (r.sp = s) && p.isRune r)

/-! ## Early errors of the rune calls -/

/-- The early errors of the references `$derived` and `$effect` (derived.arguments,
    derived.placement.invalid, effect.placement, effect.arguments, effect.root.arguments, and the
    keypath and spread rules of sec-runes-early-errors): the rules of `modKeypathCodes`, which for
    the runes of these names are the same in a module and in a component. -/
def Prog.runeDiags (p : Prog) : List UDiag :=
  p.sites.flatMap (fun r =>
    if (r.name == "$derived" || r.name == "$effect") && p.isRune r then
      (modKeypathCodes r.parent r.name r.steps).map (fun c => (⟨.base c, r.sp⟩ : UDiag))
    else [])

/-! ## Derived variables -/

/-- The identifier of the rune name of a call `$derived(...)` or `$derived.by(...)`
    (sec-derived-syntax). -/
def derivedCallee : Es → Option Span
  | .ident "$derived" s => some s
  | .member (.ident "$derived" s) [] (.name "by") _ => some s
  | _ => none

/-- Whether an initializer is a rune call of `$derived` or `$derived.by` (sec-derived-syntax: a
    derived declarator). -/
def Prog.isDerivedInit (p : Prog) : List Es → Bool
  | [.call f _ _ _] => (derivedCallee f).any p.runeAt
  | _ => false

/-- Whether a declaration cannot be assigned (scope.assign.const, scope.assign.import). -/
def isConst (d : Decl) : Bool := d.form == .const_ || d.form == .import_

/-- The names that the assignment and update expressions of the program assign (sec-assignments,
    scope.assign.patterns). -/
def Prog.assigned (p : Prog) : List (String × Span) :=
  p.nodes.flatMap fun
    | .assign _ t _ _ => assignedIds t
    | .update t _ => assignedIds t
    | _ => []

/-- `constant_assignment` (derived.override.const, scope.assign.const, scope.assign.import), at the
    assigned identifier. -/
def Prog.constDiags (p : Prog) : List UDiag :=
  p.assigned.filterMap (fun (_, s) =>
    if (p.lookup s).any isConst then some ⟨.base .constant_assignment, s⟩ else none)

/-- `constant_binding` (derived.override.const-binding, scope.assign.binding-const), at the
    identifier that the `bind:` directive binds. -/
def Prog.bindDiags (p : Prog) : List UDiag :=
  p.frags.filterMap (fun f =>
    match f.role, f.root with
    | .bind, .ident _ s =>
      if (p.lookup s).any isConst then some ⟨.base .constant_binding, s⟩ else none
    | _, _ => none)

/-! ## Exports -/

/-- The declaration of the identifier at the span `s`, if it is one (sec-scope-tree). -/
def Prog.declAt (p : Prog) (s : Span) : Option Decl := p.decls.find? (fun d => decide (d.sp = s))

/-- The exported bindings of a fragment that derived.export constrains, each with the span of the
    exported identifier: the names of an exported variable declaration of any script; the local
    names of an export specifier in a Svelte module or in the module script; and `export default`
    of an identifier in a Svelte module. -/
def Prog.exportsOf (p : Prog) (f : Frag) : List (Span × Option Decl) :=
  match f.role, f.root with
  | .stmt, .node "ExportNamedDeclaration" [.varDecl _ ds _] _ =>
    ds.flatMap fun
      | .declarator t _ _ => (boundIds t).map (fun (_, s) => (s, p.declAt s))
      | _ => []
  | .stmt, .exportNamed ls _ =>
    if f.place == .svelteModule || f.place == .moduleScript then
      ls.filterMap fun
        | .ident n s => some (s, resolveIn p.decls f.ctx.chain n)
        | _ => none
    else []
  | .stmt, .node "ExportDefaultDeclaration" [.ident n s] _ =>
    if f.place == .svelteModule then [(s, resolveIn p.decls f.ctx.chain n)] else []
  | _, _ => []

/-- The exported bindings of a program (derived.export). -/
def Prog.exports (p : Prog) : List (Span × Option Decl) := p.frags.flatMap p.exportsOf

/-- `derived_invalid_export` (derived.export), at the exported identifier, and
    `module_illegal_default_export` (source.export.default-declaration,
    source.export.default-specifier). -/
def Prog.exportDiags (p : Prog) : List UDiag :=
  p.exports.filterMap (fun (s, d) =>
    if d.any (fun d => p.isDerivedInit d.init) then some ⟨.base .derived_invalid_export, s⟩
    else none) ++
  p.illegalDefaults.map (fun s => ⟨.base .module_illegal_default_export, s⟩)

/-! ## state_referenced_locally for derived variables -/

/-- The spans of the identifiers of a list of trees (sec-identifier-resolution). -/
def identSpans (es : List Es) : List Span :=
  (nodesL es).filterMap fun | .ident _ s => some s | _ => none

/-- Whether the identifier at `s` is the left operand of an assignment expression or the operand of
    an update expression (derived.referenced-locally). -/
def Prog.written (p : Prog) (s : Span) : Bool :=
  p.nodes.any fun
    | .assign _ (.ident _ s') _ _ => decide (s' = s)
    | .update (.ident _ s') _ => decide (s' = s)
    | _ => false

/-- Whether the identifier at `s` is inside an argument of a rune call `$derived(...)` or
    `$inspect(...)` (derived.referenced-locally). -/
def Prog.inTrackedArg (p : Prog) (s : Span) : Bool :=
  p.nodes.any fun
    | .call (.ident n s') args _ _ =>
      (n == "$derived" || n == "$inspect") && p.runeAt s' && spanIn s (identSpans args)
    | _ => false

/-- Whether the identifier at `s` is inside a fallback value of the pattern of a `$props()`
    declaration (derived.referenced-locally, state.warn.referenced-locally-props-fallback). -/
def Prog.inPropsFallback (p : Prog) (s : Span) : Bool :=
  p.nodes.any fun
    | .declarator t [.call (.ident "$props" s') _ _ _] _ =>
      p.runeAt s' && spanIn s (identSpans (fallbacks t))
    | _ => false

/-- Whether a fragment of the template is one in which decl.warn.referenced-locally reports the
    reads of the binding `d` of a declaration tag: a declaration tag of the same scope, or the
    initializer of a `{@const}` tag when `d` is declared in the root fragment. -/
def Prog.tagReads (p : Prog) (f : Frag) (d : Decl) : Bool :=
  (decide (f.role = .declTag) && decide (d.scope = headScope f.ctx.chain)) ||
    (decide (f.role = .constInit) && decide (d.scope = p.rootScope))

/-- derived.referenced-locally: whether the reference `r` of the fragment `f` causes the warning
    `state_referenced_locally`: it denotes a derived variable `d`, it is a read, it is not inside
    an argument of `$derived` or `$inspect` or a fallback of a props declaration, the innermost
    function around it (or top level) is the one around the declaration of `d`, and it is in a
    script, or inside a function of the template (or decl.warn.referenced-locally applies). -/
def Prog.warns (p : Prog) (f : Frag) (r : SiteRef) : Bool :=
  match p.resolve r with
  | none => false
  | some d =>
    p.isDerivedInit d.init && !p.written r.sp && !p.inTrackedArg r.sp && !p.inPropsFallback r.sp &&
      decide ((r.ctx.encl.map (·.sp)).head? = (d.ctx.encl.map (·.sp)).head?) &&
      (!decide (f.place = .template) || decide (r.ctx.encl.length > f.ctx.encl.length) || p.tagReads f d)

/-- `state_referenced_locally` for the reads of derived variables (derived.referenced-locally). -/
def Prog.warnDiags (p : Prog) : List UDiag :=
  p.frags.flatMap (fun f => f.sites.filterMap (fun r =>
    if p.warns f r then some ⟨.es .state_referenced_locally, r.sp⟩ else none))

/-! ## The shape of the trees -/

/-- Whether a tree can be the target of an assignment with an identifier, a member expression or a
    pattern (ECMA-262 AssignmentTargetType; scope.assign.invalid-target rejects any other). -/
def isTarget : Es → Bool
  | .ident .. | .member .. | .objectPat .. | .arrayPat .. => true
  | _ => false

mutual

/-- Whether a tree has the shape that an ECMAScript parser gives (sec-annex-d-static-es): `d` is
    whether the position is one of a binding pattern. A binding pattern consists of identifiers,
    object and array patterns, properties, default values and rest elements; a declaration
    consists of declarators; an assignment target is an identifier, a member expression or a
    pattern; a constructor has no computed key; an export specifier has an identifier as local
    name. -/
def wf (d : Bool) : Es → Bool
  | .ident _ _ => true
  | .leaf _ _ | .lit _ _ | .importDecl _ _ _ _ => !d
  | .exportNamed ls _ => !d && ls.all (fun | .ident .. => true | _ => false)
  | .node _ ks _ => !d && wfL false ks
  | .call f args _ _ | .new f args _ => !d && wf false f && wfL false args
  | .member o p _ _ => !d && wf false o && wfL false p
  | .assign _ t v _ => !d && isTarget t && wf false t && wf false v
  | .update t _ => !d && wf false t
  | .await a _ => !d && wf false a
  | .func _ _ ps body _ _ => !d && wfL true ps && wfL false body
  | .cls _ _ sup ms _ => !d && wfL false sup && wfL false ms
  | .field _ _ ke v _ => !d && wfL false ke && wfL false v
  | .method k _ _ ke f _ => !d && (k != .constructor || ke.isEmpty) && wfL false ke && wf false f
  | .staticBlock body _ => !d && wfL false body
  | .objectPat ps _ => wfL d ps
  | .arrayPat es _ => wfL d es
  | .property ke v _ => wfL false ke && wf d v
  | .defaultVal t v _ => wf d t && wf false v
  | .rest a _ => wf d a
  | .varDecl _ ds _ => !d && ds.all (fun | .declarator .. => true | _ => false) && wfL false ds
  | .declarator t i _ => !d && wf true t && wfL false i
  | .block body _ => !d && wfL false body
  | .forStmt h b _ => !d && wfL false h && wf false b
  | .forInOf _ l r b _ => !d && wf false l && wf false r && wf false b
  | .catchClause ps b _ => !d && wfL true ps && wfL false b
  | .switchStmt e cs _ => !d && wf false e && wfL false cs
  | .labeled _ b _ => !d && wf false b

/-- `wf` of the nodes of a list. (sec-annex-d-static-es) -/
def wfL (d : Bool) : List Es → Bool
  | [] => true
  | e :: es => wf d e && wfL d es

end

/-- Whether a role is one of a binding pattern (sec-template-declarations). -/
def Role.isPattern : Role → Bool
  | .pattern _ => true
  | _ => false

/-- Whether a node is a function (sec-functiondepth; the closest enclosing function of
    derived.referenced-locally: a class field and a class static block are not functions). -/
def isFunc : Es → Bool
  | .func .. => true
  | _ => false

/-- The spans of the functions of a program (derived.referenced-locally). -/
def Prog.fnSpans (p : Prog) : List Span := (p.nodes.filter isFunc).map Es.span

/-- The second part of the test of the input: the functions have different spans, which are not the
    spans that mark the top levels, and a `bind:` expression is not an exported name
    (sec-source-positions). -/
def Prog.okSpans (p : Prog) : Bool :=
  decide p.fnSpans.Nodup &&
  p.frags.all (fun f => (f.ctx.encl.map (·.sp)).all (fun s => !spanIn s p.fnSpans) &&
    (match f.role, f.root with
      | .bind, .ident _ s => !spanIn s (p.exports.map (·.1) ++ p.illegalDefaults)
      | _, _ => true))

/-- The test of the input of `check` (sec-annex-d-static-es): the trees have the shape of parsed
    trees, and spans identify what they are used to identify, as in every source text: no two
    references, no two declarations, no two functions and no two exported names have the same span,
    and no exported name has the span of a reference to a rune. -/
def Prog.ok (p : Prog) : Bool :=
  p.frags.all (fun f => wf f.role.isPattern f.root) && p.okSpans &&
  decide (p.sites.map (·.sp)).Nodup && decide (p.decls.map (·.sp)).Nodup &&
  decide (p.exports.map (·.1)).Nodup &&
  p.sites.all (fun r => !Rune.baseNames.contains r.name ||
    !spanIn r.sp (p.exports.map (·.1) ++ p.illegalDefaults))

/-- The diagnostics of the rules of this package (sec-derived-early-errors, sec-derived-warnings,
    sec-effects-early-errors, sec-effect-root). -/
def Prog.diags (p : Prog) : List UDiag :=
  p.runeDiags ++ p.constDiags ++ p.bindDiags ++ p.exportDiags ++ p.warnDiags

/-- **The check of the package** (sec-derived-early-errors, sec-derived-warnings,
    sec-effects-early-errors, sec-effect-root): the diagnostics of a program whose trees have the
    shape of parsed trees. -/
def check (p : Prog) : Except String (List UDiag) :=
  if p.ok then .ok p.diags else .error "the trees do not have the shape of parsed trees"

/-- A Svelte module as a program (sec-svelte-modules): every statement is a fragment in the scope
    of the module. -/
def moduleProg (roots : List Es) : Prog where
  frags := roots.map (fun e => ⟨e, .stmt, .svelteModule, { Es.Ctx.root with encl := [⟨⟨0, 0⟩, false, false⟩] }⟩)

/-! ## TypeScript erasure (ts.erase.static) -/

/-- The TypeScript-only wrappers of an expression (sec-typescript-erasure): a non-null assertion, a
    `satisfies` expression, an `as` expression, an angle-bracket type assertion, and an
    instantiation expression. -/
def tsWrappers : List String :=
  ["TSNonNullExpression", "TSSatisfiesExpression", "TSAsExpression", "TSTypeAssertion",
   "TSInstantiationExpression"]

/-- Whether a node is a TypeScript-only wrapper around one expression (sec-typescript-erasure). -/
def isWrapper : Es → Bool
  | .node t [_] _ => tsWrappers.contains t
  | _ => false

mutual

/-- TypeScript erasure of a tree (ts.erase.static): every wrapper is replaced with its operand. -/
def erase : Es → Es
  | .ident n s => .ident n s
  | .leaf t s => .leaf t s
  | .lit l s => .lit l s
  | .importDecl a b c s => .importDecl a b c s
  | .exportNamed ls s => .exportNamed (eraseL ls) s
  | .node t ks s =>
    match ks with
    | [e] => if tsWrappers.contains t then erase e else .node t [erase e] s
    | ks => .node t (eraseL ks) s
  | .call f args o s => .call (erase f) (eraseL args) o s
  | .new f args s => .new (erase f) (eraseL args) s
  | .member o p k s => .member (erase o) (eraseL p) k s
  | .assign op t v s => .assign op (erase t) (erase v) s
  | .update t s => .update (erase t) s
  | .await a s => .await (erase a) s
  | .func k n ps body eb s => .func k n (eraseL ps) (eraseL body) eb s
  | .cls d n sup ms s => .cls d n (eraseL sup) (eraseL ms) s
  | .field st k ke v s => .field st k (eraseL ke) (eraseL v) s
  | .method k st key ke f s => .method k st key (eraseL ke) (erase f) s
  | .staticBlock body s => .staticBlock (eraseL body) s
  | .objectPat ps s => .objectPat (eraseL ps) s
  | .arrayPat es s => .arrayPat (eraseL es) s
  | .property ke v s => .property (eraseL ke) (erase v) s
  | .defaultVal t v s => .defaultVal (erase t) (erase v) s
  | .rest a s => .rest (erase a) s
  | .varDecl k ds s => .varDecl k (eraseL ds) s
  | .declarator t i s => .declarator (erase t) (eraseL i) s
  | .block body s => .block (eraseL body) s
  | .forStmt h b s => .forStmt (eraseL h) (erase b) s
  | .forInOf aw l r b s => .forInOf aw (erase l) (erase r) (erase b) s
  | .catchClause ps b s => .catchClause (eraseL ps) (eraseL b) s
  | .switchStmt e cs s => .switchStmt (erase e) (eraseL cs) s
  | .labeled d b s => .labeled d (erase b) s

/-- `erase` of the nodes of a list. (ts.erase.static) -/
def eraseL : List Es → List Es
  | [] => []
  | e :: es => erase e :: eraseL es

end

/-- TypeScript erasure of a program (ts.erase.static: "MUST be applied to the program after the
    removals"). -/
def Prog.erase (p : Prog) : Prog :=
  { p with frags := p.frags.map (fun f => { f with root := Pkg05DerivedEffects01.erase f.root }) }

/-- The check of a program whose trees may contain TypeScript wrappers: the rules are applied to the
    erased program (ts.erase.static, effect.placement.ts). This is what the executable runs, for
    modules and for components. -/
def checkTs (p : Prog) : Except String (List UDiag) := check p.erase

end SvelteStatic.Pkg05DerivedEffects01
