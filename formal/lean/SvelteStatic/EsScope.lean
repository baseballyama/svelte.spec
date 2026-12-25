/-
  Annex D.5 (SvelteStatic): the scope analysis inside JavaScript fragments, with only the syntax
  of ECMAScript as an oracle (sec-scope-tree item 4 and item 6, sec-functiondepth,
  sec-identifier-resolution, sec-resolvebinding, sec-assignments).

  ECMAScript itself is an external standard and is not formalized: the oracle is the syntax tree
  that an ECMAScript parser gives for a fragment (`Es`, the ESTree of the fragment with
  TypeScript-only wrappers erased), a parameter of every definition and theorem, never an axiom.
  What earlier versions of the model took as answers of the oracles `JsSyntax` and `JsStatic`
  (the bindings declared inside a fragment with their forms, scopes and function depths, the free
  references with their roles, `await` and `for await`, the names of class expressions, the
  assignment targets, the statements labelled `$`) is computed here from that tree by the rules
  of ECMA-262 that the specification cites: the scopes of function bodies, blocks, `for`
  statements, `switch` statements, `catch` clauses and class static blocks
  (ECMA-262 8.1, syntax-directed operations of scope analysis), `var` declarations in the scope of
  the nearest function (VarScopedDeclarations), lexical declarations in the innermost scope
  (LexicallyScopedDeclarations), the scope of the name of a function expression and of a class
  expression (sec-scope-tree item 6), and the parameters of a function in a scope of their own
  (scope.duplicate, the NOTE of sec-functiondepth). See spec/93-annex-d-formal/05-static.md
  (sec-annex-d-static-es).
-/
import SvelteStatic.Scope
import SvelteStatic.Syntax

namespace SvelteStatic

open SvelteCore

namespace Es

/-- The key of a class member or of a member access (sec-state-field-declarations): an
    identifier name, a private name (with its `#`), the value of a string or numeric literal as
    a String (a numeric literal converted to a String), or a computed key that is not a literal
    (its name is known only at run time, state.field.invalid-assignment-field-identifier-key). -/
inductive Key where
  | name (n : String)
  | privateName (n : String)
  | literal (s : String)
  | computed
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The kind of a function node (ECMA-262 14.1-14.7): a function declaration, a function
    expression (including methods, getters and setters, whose `FunctionExpression` has no name),
    or an arrow function (sec-functiondepth). -/
inductive FnKind where
  | declaration
  | expression
  | arrow
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The kind of a method of a class body (ECMA-262 `MethodDefinition`, sec-checkduplicateclassmembers):
    `"method"`, `"get"`, `"set"` or `"constructor"`. -/
inductive MethodKind where
  | method
  | get
  | set
  | constructor
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The syntax of ECMAScript as the oracle gives it: the ESTree of a fragment (ECMA-262 parse
    nodes), with TypeScript-only wrappers removed (sec-typescript-erasure) and with the
    constructs that scope analysis does not distinguish merged into `node`. Positions are spans
    of code points (sec-annex-d-core). The constructors are the ECMA-262 productions that create
    scopes, declare bindings, reference names, or that the static rules of this library read:

* `ident n`: an identifier (IdentifierReference in an expression, BindingIdentifier in a
  pattern of a declaration, the target of an assignment pattern);
* `leaf t`, `lit l`: a node without names (of ESTree type `t`, for example `ThisExpression`), a
  literal;
* `node t ks`: any other node of ESTree type `t` whose children `ks` are in the scope of the
  node, in source order (binary and logical expressions, conditionals, sequences, object and
  array literals, templates, `if`, `while`, `return`, `throw`, `try`, expression statements,
  `case` clauses, ...);
* `call`, `new`, `member` (with the computed property expression, if any, and the key),
  `assign` (with its operator), `update`, `await`;
* `func k name params body exprBody`: a function (sec-functiondepth); `cls decl name super
  members`: a class declaration or expression; `field`, `method`, `staticBlock`: the elements
  of a class body;
* the binding patterns and assignment patterns `objectPat`, `arrayPat`, `property` (with the
  computed key expression, if any), `defaultVal` (`AssignmentPattern`) and `rest`
  (`RestElement` or `SpreadElement`);
* the statements that create scopes or declare names: `varDecl`, `declarator`, `block`,
  `forStmt`, `forInOf`, `catchClause`, `switchStmt`, `labeled` (with whether the label is `$`),
  `importDecl` (the module specifier, the local names with whether they are type-only, and the
  imported names written as identifiers, sec-script-imports-early-errors), `exportNamed` (the
  local names of an `export { ... }` without `from`).

Optional children are lists of zero or one element. -/
inductive Es where
  | ident (name : String) (sp : Span)
  | leaf (type : String) (sp : Span)
  | lit (lit : JsLiteral) (sp : Span)
  | node (type : String) (kids : List Es) (sp : Span)
  | call (callee : Es) (args : List Es) (optional : Bool) (sp : Span)
  | new (callee : Es) (args : List Es) (sp : Span)
  | member (object : Es) (property : List Es) (key : Key) (sp : Span)
  | assign (operator : String) (target : Es) (value : Es) (sp : Span)
  | update (target : Es) (sp : Span)
  | await (arg : Es) (sp : Span)
  | func (kind : FnKind) (name : List Ident) (params : List Es) (body : List Es)
      (exprBody : Bool) (sp : Span)
  | cls (decl : Bool) (name : List Ident) (superClass : List Es) (members : List Es) (sp : Span)
  | field (static : Bool) (key : Key) (keyExpr : List Es) (value : List Es) (sp : Span)
  | method (kind : MethodKind) (static : Bool) (key : Key) (keyExpr : List Es) (fn : Es)
      (sp : Span)
  | staticBlock (body : List Es) (sp : Span)
  | objectPat (props : List Es) (sp : Span)
  | arrayPat (elems : List Es) (sp : Span)
  | property (keyExpr : List Es) (value : Es) (sp : Span)
  | defaultVal (target : Es) (value : Es) (sp : Span)
  | rest (arg : Es) (sp : Span)
  | varDecl (kind : VarKind) (decls : List Es) (sp : Span)
  | declarator (target : Es) (init : List Es) (sp : Span)
  | block (body : List Es) (sp : Span)
  | forStmt (head : List Es) (body : Es) (sp : Span)
  | forInOf (isAwait : Bool) (left : Es) (right : Es) (body : Es) (sp : Span)
  | catchClause (param : List Es) (body : List Es) (sp : Span)
  | switchStmt (disc : Es) (cases : List Es) (sp : Span)
  | labeled (dollar : Bool) (body : Es) (sp : Span)
  | importDecl (source : String) (specs : List (Ident × Bool)) (imported : List String) (sp : Span)
  | exportNamed (locals : List Es) (sp : Span)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The span of a node (sec-annex-d-core: spans of code points). -/
def Es.span : Es → Span
  | ident _ sp | leaf _ sp | lit _ sp | node _ _ sp | call _ _ _ sp | new _ _ sp | member _ _ _ sp
  | assign _ _ _ sp | update _ sp | await _ sp | func _ _ _ _ _ sp | cls _ _ _ _ sp
  | field _ _ _ _ sp | method _ _ _ _ _ sp | staticBlock _ sp | objectPat _ sp | arrayPat _ sp
  | property _ _ sp | defaultVal _ _ sp | rest _ sp | varDecl _ _ sp | declarator _ _ sp
  | block _ sp | forStmt _ _ sp | forInOf _ _ _ _ sp | catchClause _ _ sp | switchStmt _ _ sp
  | labeled _ _ sp | importDecl _ _ _ sp | exportNamed _ sp => sp

/-! ## Scopes -/

/-- The kinds of the scopes of a fragment (sec-scope-tree items 4 and 6): the scope in which the
    fragment occurs (`outer`, not part of the fragment), a block, the scope of the name of a
    function expression, the scope of the parameters of a function, the scope of a function
    body, the class scope of a named class expression and the scope of its class body, a
    `catch` clause, a `for` statement, a `switch` statement, a class static block, and a reactive
    statement (`Ctx.label`). -/
inductive ScopeTag where
  | outer
  | block
  | fnName
  | fnParams
  | fnBody
  | classScope
  | classBody
  | catchScope
  | forScope
  | switchScope
  | staticBlock
  | reactive
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A scope of a fragment: the span of the node that creates it and its kind. A node creates at
    most one scope of each kind, so the pair identifies the scope. -/
structure ScopeId where
  sp : Span
  tag : ScopeTag
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The scope in which the analysed fragments occur (the scope chain of the component above
    them; the model resolves free references there, sec-resolvebinding). -/
def outerScope : ScopeId := ⟨⟨0, 0⟩, .outer⟩

/-- The scopes that receive `var` declarations (ECMA-262 VarScopedDeclarations, sec-scope-tree
    item 4): function bodies, class static blocks, reactive statements, and the scope in which the
    fragment occurs. -/
def ScopeId.isVarScope (s : ScopeId) : Bool :=
  s.tag == .fnBody || s.tag == .staticBlock || s.tag == .reactive || s.tag == .outer

/-- The scopes that increase FunctionDepth (sec-functiondepth step 5): function bodies and class
    static blocks. -/
def ScopeId.isBody (s : ScopeId) : Bool :=
  s.tag == .fnBody || s.tag == .staticBlock

/-- An enclosing function body (or class static block) of a node: its span, whether it is the
    body of an arrow function (sec-functiondepth, scope.arguments), and whether that body is an
    expression (an arrow function whose body is an expression does not count for the function
    depth of sec-state-fields-warnings). -/
structure FnInfo where
  sp : Span
  arrow : Bool
  exprBody : Bool := false
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The context of a node: its scope chain (innermost first, ending with `outerScope`), the
    function bodies and class static blocks that enclose it (innermost first, sec-functiondepth
    step 5), the functions that contain it syntactically, its parameters included (innermost
    first: the closest enclosing function of state.warn.referenced-locally, and the functions of
    scope.arguments; a class static block is not a function), the calls of `$derived`
    and `$inspect` in whose arguments it is (`runeArgs`: the name of the callee and the scope chain
    of the call; state.warn.referenced-locally-inspect, derived.referenced-locally), whether it is inside a fallback (default value) of the pattern
    of a props declaration, `let {...} = $props()` (props.warn.referenced-locally), and whether
    it is the target of a default value that is a `$bindable()` call (a bindable prop,
    sec-bindable-rune). -/
structure Ctx where
  chain : List ScopeId
  fns : List FnInfo
  encl : List FnInfo
  runeArgs : List (String × List ScopeId) := []
  propsDefault : Bool := false
  bindable : Bool := false
  derivedArg : Bool := false
deriving Repr, BEq, DecidableEq, Inhabited

/-- The context of the root of a fragment: the outer scope only (sec-scope-tree item 4). -/
def Ctx.root : Ctx := ⟨[outerScope], [], [], [], false, false, false⟩

/-- The context inside a new scope `s` (sec-scope-tree item 4). -/
def Ctx.push (c : Ctx) (s : ScopeId) : Ctx := { c with chain := s :: c.chain }

/-- The context inside a function node with span `sp` (its parameters and its body): the function
    contains them syntactically (state.warn.referenced-locally: the closest enclosing function;
    scope.arguments: "contained in a function declaration or function expression"). It does not
    change the scope chain or the function depth (NOTE of sec-functiondepth). -/
def Ctx.enterFn (c : Ctx) (sp : Span) (arrow : Bool) : Ctx :=
  { c with encl := ⟨sp, arrow, false⟩ :: c.encl }

/-- The context inside a function body or class static block `s`, which is also an enclosing
    function of the nodes inside it (sec-functiondepth step 5). -/
def Ctx.enter (c : Ctx) (s : ScopeId) (arrow : Bool) (exprBody : Bool := false) : Ctx :=
  { c with chain := s :: c.chain, fns := ⟨s.sp, arrow, exprBody⟩ :: c.fns, derivedArg := false }

/-- The context inside the arguments of a call of `$derived` or `$inspect`
    (state.warn.referenced-locally-inspect, derived.referenced-locally); an argument of `$derived`
    is the root of the awaits in it (sec-issuspendingawait step 2.b). The scope chain of the call is
    kept with the name, because the call is no rune call where a declaration has the name
    (state.rune.shadowed, `Ctx.inRuneArg`). -/
def Ctx.tracked (c : Ctx) (callee : Es) : Ctx :=
  { c with
    runeArgs := (match callee with
      | .ident n _ => n
      | _ => "", c.chain) :: c.runeArgs
    derivedArg := c.derivedArg || (match callee with
      | .ident n _ => n == "$derived"
      | _ => false) }

/-- The context of the body of a labelled statement: a statement labelled `$` at the top level of a
    script is a reactive statement, and its scope receives the `var` declarations inside it
    (sec-scope-tree item 4, sec-functiondepth step 5). In the module script `$` is an ordinary
    label; tools/lean-check/es.js puts such a statement in a block, whose scope declares nothing. -/
def Ctx.label (c : Ctx) (dollar : Bool) (sp : Span) : Ctx :=
  if dollar && c.chain == [outerScope] then c.push ⟨sp, .reactive⟩ else c

theorem Ctx.label_encl (c : Ctx) (d : Bool) (sp : Span) : (c.label d sp).encl = c.encl := by
  unfold Ctx.label; split <;> rfl

theorem Ctx.label_fns (c : Ctx) (d : Bool) (sp : Span) : (c.label d sp).fns = c.fns := by
  unfold Ctx.label; split <;> rfl

/-- The scope that a `var` declaration in context `c` declares in: the nearest function body,
    class static block, reactive statement or outer scope (ECMA-262 VarScopedDeclarations). -/
def varScope (chain : List ScopeId) : ScopeId := (chain.find? ScopeId.isVarScope).getD outerScope

/-- The innermost scope of a chain, where a lexical declaration declares
    (ECMA-262 LexicallyScopedDeclarations). -/
def headScope (chain : List ScopeId) : ScopeId := chain.headD outerScope

/-- The scope that a declaration of form `f` in context `c` declares in: the nearest variable
    scope for `var`, the innermost scope otherwise (sec-scope-tree item 4). -/
def declScopeOf (f : DeclForm) (c : Ctx) : ScopeId :=
  if f == .var_ then varScope c.chain else headScope c.chain

/-! ## The analysis -/

/-- An occurrence that the analysis records (sec-scope-tree, sec-identifier-resolution):
* `decl n sp f c init`: a binding `n` declared with form `f` in context `c` (its scope is
  `declScopeOf f c`), with the initializer of its declarator, if any;
* `ref n sp r c head updateRoot pat`: an identifier reference with its role (sec-assignments);
  `head` for an identifier that is not evaluated as an expression: the left-hand side of a
  `for`-`in` or `for`-`of` statement, and the local name of an export specifier; `updateRoot`
  for the root of a member expression that is the operand of an update expression; `pat` for an
  assignment target inside a destructuring pattern (it is not itself the left operand of the
  assignment, state.warn.referenced-locally);
* `await sp c forAwait`: an `AwaitExpression`, or a `for await` statement;
* `arrowAwait fn`: an arrow function whose body contains an `await` outside nested functions and
  outside the arguments of `$derived` calls;
* `label sp`: a statement labelled `$`;
* `classExpr n sp c`: the name of a named class expression, in the context of the class
  expression (scope.dollar.class-expression);
* `classNode decl members sp c`: a class, with its members (sec-state-fields);
* `newClass sp c`: a `new` expression whose callee is a class expression (state.perf.inline-class). -/
inductive Item where
  | decl (name : String) (sp : Span) (form : DeclForm) (ctx : Ctx) (init : List Es)
  | ref (name : String) (sp : Span) (role : RefRole) (ctx : Ctx) (head : Bool)
      (updateRoot : Bool) (pat : Bool)
  | await (sp : Span) (ctx : Ctx) (forAwait : Bool)
  | arrowAwait (fn : Span)
  | label (sp : Span)
  | classExpr (name : String) (sp : Span) (ctx : Ctx)
  | classNode (decl : Bool) (members : List Es) (sp : Span) (ctx : Ctx)
  | newClass (sp : Span) (ctx : Ctx)
deriving Inhabited

/-- How a node is walked: as an expression or statement, as the binding pattern of a
    declaration of form `form` (with the initializer of its declarator), or as an assignment
    target with role `role` (`head` for the left-hand side of `for`-`in` and `for`-`of`, `pat`
    inside a destructuring pattern), sec-assignments. -/
inductive Mode where
  | expr
  | decl (form : DeclForm) (init : List Es)
  | assign (role : RefRole) (head : Bool) (pat : Bool)
  | memberRoot (mutate : Bool) (updateRoot : Bool)
  | compound
  | updateOp
deriving Inhabited

/-- The mode of the nodes that are not identifiers or member expressions: a member root, the
    target of a compound assignment and the operand of an update expression are walked as
    expressions when they are neither (sec-assignments). -/
def Mode.base : Mode → Mode
  | .memberRoot _ _ | .compound | .updateOp => .expr
  | m => m

/-- The declaration form of a variable declaration of kind `k` (sec-scope-tree item 4). -/
def varForm : VarKind → DeclForm
  | .var_ => .var_
  | .let_ => .let_
  | .const_ => .const_

/-- Whether a callee is an identifier `$derived` or `$inspect`, whose arguments are treated as
    inside a nested function (derived.referenced-locally, state.warn.referenced-locally-inspect). -/
def isTrackedRuneCallee : Es → Bool
  | .ident n _ => n == "$derived" || n == "$inspect"
  | _ => false

/-- Whether a default value is a call `$bindable(...)` (sec-bindable-rune). -/
def isBindableCall : Es → Bool
  | .call (.ident "$bindable" _) _ _ _ => true
  | _ => false

/-- Whether the initializer of a declarator is a call `$props()` (a props declaration,
    sec-props-rune), whose fallbacks props.warn.referenced-locally exempts. -/
def isPropsInit : List Es → Bool
  | [.call (.ident "$props" _) _ _ _] => true
  | _ => false

/-- Whether a node is a class expression (state.perf.inline-class). -/
def isClassExpr : Es → Bool
  | .cls false _ _ _ _ => true
  | _ => false

/-- The items of an `await` expression in context `c`: the `AwaitExpression`, and the innermost
    enclosing function if it is an arrow function (bind.early.await). (sec-containstoplevelawait) -/
def awaitItems (sp : Span) (c : Ctx) : List Item :=
  .await sp c false :: (match c.fns with
    | f :: _ => if f.arrow && !c.derivedArg then [.arrowAwait f.sp] else []
    | [] => [])

mutual

/-- The scope analysis of a node in mode `m` and context `c` (sec-scope-tree item 4, item 6;
    sec-identifier-resolution; sec-assignments; ECMA-262 VarScopedDeclarations,
    LexicallyScopedDeclarations, BoundNames, FunctionDeclarationInstantiation,
    ClassDefinitionEvaluation): the occurrences of the node, in source order. -/
def walk (m : Mode) (c : Ctx) : Es → List Item
  | .ident n sp =>
    match m with
    | .expr => [.ref n sp .read c false false false]
    | .decl f init => [.decl n sp f c init]
    | .assign r h p => [.ref n sp r c h false p]
    | .memberRoot mu ur => [.ref n sp (if mu then .mutate else .read) c false ur false]
    | .compound | .updateOp => [.ref n sp .update c false false false]
  | .leaf _ _ => []
  | .lit _ _ => []
  | .node _ ks _ =>
    match m with
    | .decl _ _ => []
    | _ => walkList .expr c ks
  | .call callee args _ _ =>
    match m with
    | .decl _ _ => []
    | _ =>
      walk .expr c callee ++
        walkList .expr (if isTrackedRuneCallee callee then Es.Ctx.tracked c callee else c) args
  | .new callee args sp =>
    match m with
    | .decl _ _ => []
    | _ => (if isClassExpr callee then [.newClass sp c] else []) ++ walk .expr c callee ++
        walkList .expr c args
  | .member o p _ _ =>
    match m with
    | .decl _ _ => []
    | .expr => walk (.memberRoot false false) c o ++ walkList .expr c p
    | .assign _ _ _ | .compound => walk (.memberRoot true false) c o ++ walkList .expr c p
    | .memberRoot mu ur => walk (.memberRoot mu ur) c o ++ walkList .expr c p
    | .updateOp => walk (.memberRoot true true) c o ++ walkList .expr c p
  | .assign op t v _ =>
    match m with
    | .decl _ _ => []
    | _ =>
      (if op == "=" then walk (.assign .assign false false) c t else walk .compound c t) ++
        walk .expr c v
  | .update t _ =>
    match m with
    | .decl _ _ => []
    | _ => walk .updateOp c t
  | .await a sp =>
    match m with
    | .decl _ _ => []
    | _ => awaitItems sp c ++ walk .expr c a
  | .func k name params body exprBody sp =>
    match m with
    | .decl _ _ => []
    | _ =>
      let c1 := if k == .expression && !name.isEmpty then c.push ⟨sp, .fnName⟩ else c
      let nameItems := name.flatMap (fun i =>
        if k == .declaration then [Item.decl i.name i.span .function_ c []]
        else if k == .expression then [Item.decl i.name i.span .functionName (c.push ⟨sp, .fnName⟩) []]
        else [])
      let cp := (c1.enterFn sp (k == .arrow)).push ⟨sp, .fnParams⟩
      let cb := cp.enter ⟨sp, .fnBody⟩ (k == .arrow) exprBody
      nameItems ++ walkList (.decl .parameter []) cp params ++ walkList .expr cb body
  | .cls decl name sup members sp =>
    match m with
    | .decl _ _ => []
    | _ =>
      let c1 := if !decl && !name.isEmpty then c.push ⟨sp, .classScope⟩ else c
      let nameItems := name.flatMap (fun i =>
        if decl then [Item.decl i.name i.span .class_ c []]
        else [Item.classExpr i.name i.span c,
          Item.decl i.name i.span .className (c.push ⟨sp, .classScope⟩) []])
      let cb := c1.push ⟨sp, .classBody⟩
      nameItems ++ [.classNode decl members sp c] ++ walkList .expr cb sup ++
        walkList .expr cb members
  | .field _ _ ke v _ =>
    match m with
    | .decl _ _ => []
    | _ => walkList .expr c ke ++ walkList .expr c v
  | .method _ _ _ ke f _ =>
    match m with
    | .decl _ _ => []
    | _ => walkList .expr c ke ++ walk .expr c f
  | .staticBlock body sp =>
    match m with
    | .decl _ _ => []
    | _ => walkList .expr (c.enter ⟨sp, .staticBlock⟩ false) body
  | .objectPat ps _ =>
    match m.base with
    | .expr => walkList (.assign .assign false true) c ps
    | .assign r h _ => walkList (.assign r h true) c ps
    | b => walkList b c ps
  | .arrayPat es _ =>
    match m.base with
    | .expr => walkList (.assign .assign false true) c es
    | .assign r h _ => walkList (.assign r h true) c es
    | b => walkList b c es
  | .property ke v _ => walkList .expr c ke ++ walk m.base c v
  | .defaultVal t v _ =>
    match m with
    | .decl _ init =>
      walk m { c with bindable := isBindableCall v } t ++
        walk .expr { c with propsDefault := c.propsDefault || isPropsInit init } v
    | _ => walk m.base c t ++ walk .expr c v
  | .rest a _ => walk m.base c a
  | .varDecl k ds _ =>
    match m with
    | .decl _ _ => []
    | _ => walkDecls k c ds
  | .declarator t i _ =>
    match m with
    | .decl _ _ => []
    | _ => walk (.decl .let_ i) c t ++ walkList .expr c i
  | .block body sp =>
    match m with
    | .decl _ _ => []
    | _ => walkList .expr (c.push ⟨sp, .block⟩) body
  | .forStmt head body sp =>
    match m with
    | .decl _ _ => []
    | _ =>
      let s := c.push ⟨sp, .forScope⟩
      walkList .expr s head ++ walk .expr s body
  | .forInOf isAwait l r body sp =>
    match m with
    | .decl _ _ => []
    | _ =>
      let s := c.push ⟨sp, .forScope⟩
      (if isAwait then [Item.await sp c true] else []) ++ walk (.assign .assign true false) s l ++
        walk .expr s r ++
        walk .expr s body
  | .catchClause ps body sp =>
    match m with
    | .decl _ _ => []
    | _ =>
      let s := c.push ⟨sp, .catchScope⟩
      walkList (.decl .catchParameter []) s ps ++ walkList .expr s body
  | .switchStmt d cs sp =>
    match m with
    | .decl _ _ => []
    | _ => walk .expr c d ++ walkList .expr (c.push ⟨sp, .switchScope⟩) cs
  | .labeled dollar body sp =>
    match m with
    | .decl _ _ => []
    | _ => (if dollar then [Item.label sp] else []) ++ walk .expr (c.label dollar sp) body
  | .importDecl _ specs _ _ =>
    match m with
    | .decl _ _ => []
    | _ => specs.map (fun (i, t) => Item.decl i.name i.span (if t then .typeImport else .import_) c [])
  | .exportNamed ls _ =>
    match m with
    | .decl _ _ => []
    | _ => ls.flatMap (fun
      | .ident n sp => [Item.ref n sp .read c true false false]
      | _ => [])

/-- The analysis of a list of nodes, in order (sec-scope-tree item 4). -/
def walkList (m : Mode) (c : Ctx) : List Es → List Item
  | [] => []
  | e :: es => walk m c e ++ walkList m c es

/-- The declarators of a variable declaration of kind `k` (ECMA-262 BoundNames of each binding
    target, declared in `declScopeOf`; the initializer evaluated in the scope of the
    declaration). -/
def walkDecls (k : VarKind) (c : Ctx) : List Es → List Item
  | [] => []
  | .declarator t i _ :: ds => walk (.decl (varForm k) i) c t ++ walkList .expr c i ++ walkDecls k c ds
  | e :: ds => walk .expr c e ++ walkDecls k c ds

end

/-- The analysis of a group of root nodes that share one scope (the statements of a script,
    which form one fragment per statement, sec-annex-d-static-javascript; or the root of one
    template expression, pattern, parameter list or declaration). -/
def analyze (roots : List Es) : List Item := walkList .expr Ctx.root roots

/-! ## Declarations, references and resolution -/

/-- A declaration of the analysis: its name, span, form, context and initializer
    (sec-scope-tree item 4). -/
structure Decl where
  name : String
  sp : Span
  form : DeclForm
  ctx : Ctx
  init : List Es

/-- The scope that a declaration declares in (sec-scope-tree item 4). -/
def Decl.scope (d : Decl) : ScopeId := declScopeOf d.form d.ctx

/-- A reference of the analysis (sec-identifier-resolution, sec-assignments). -/
structure Ref where
  name : String
  sp : Span
  role : RefRole
  ctx : Ctx
  head : Bool
  updateRoot : Bool
  pat : Bool

/-- The declarations of the items, in order (sec-scope-tree item 4). -/
def decls (A : List Item) : List Decl :=
  A.filterMap fun
    | .decl n sp f c i => some ⟨n, sp, f, c, i⟩
    | _ => none

/-- The references of the items, in order (sec-identifier-resolution). -/
def refs (A : List Item) : List Ref :=
  A.filterMap fun
    | .ref n sp r c h u p => some ⟨n, sp, r, c, h, u, p⟩
    | _ => none

/-- The bindings that scope `s` declares, as a frame of the model (sec-scopes): the declarations
    whose scope is `s`, in order. -/
def frameOf (ds : List Decl) (s : ScopeId) : List Decl := ds.filter (fun d => decide (d.scope = s))

/-- ResolveBinding(name, scope) inside the analysed fragments (sec-resolvebinding): the first
    declaration of `n` in the innermost scope of the chain that declares `n`, or `none` when no
    scope of the fragments declares it (the reference is then resolved by the model in the
    scopes of the component). -/
def resolveIn (ds : List Decl) : List ScopeId → String → Option Decl
  | [], _ => none
  | s :: ch, n =>
    match (frameOf ds s).find? (fun d => d.name == n) with
    | some d => some d
    | none => resolveIn ds ch n

/-- Whether the context is in the arguments of a rune call `$derived(...)` or `$inspect(...)`
    (state.warn.referenced-locally-inspect, derived.referenced-locally): a call whose callee
    resolves to no declaration (state.rune.shadowed). -/
def Ctx.inRuneArg (ds : List Decl) (c : Ctx) : Bool :=
  c.runeArgs.any fun (n, ch) => (resolveIn ds ch n).isNone

/-- The declaration that a reference resolves to inside the analysed fragments
    (sec-resolvebinding). -/
def Ref.resolved (ds : List Decl) (r : Ref) : Option Decl := resolveIn ds r.ctx.chain r.name

/-! ## The answers for one fragment -/

/-- Whether span `a` lies inside span `f` (sec-annex-d-core: the occurrences of a fragment). -/
def within (f a : Span) : Bool := f.start ≤ a.start && a.stop ≤ f.stop

/-- Whether a scope belongs to the fragment `f` (it is created by a node inside `f`,
    sec-scope-tree item 4). -/
def scopeIn (f : Span) (s : ScopeId) : Bool := s.tag != .outer && within f s.sp

/-- The function bodies of a context that belong to the fragment `f` (sec-functiondepth: the
    depth of a node inside a fragment, relative to the fragment). -/
def fnsIn (f : Span) (c : Ctx) : List FnInfo := c.fns.filter (fun x => within f x.sp)

/-- The FunctionDepth of a declaring scope relative to the fragment `f` (sec-functiondepth
    step 5): the function bodies of `f` that are block statements, and the class static blocks of
    `f`, that enclose it. The body of an arrow function that is an expression is not a block
    statement and creates no scope, so it does not count. -/
def declDepthIn (f : Span) (c : Ctx) : Nat := ((fnsIn f c).filter (fun x => !x.exprBody)).length

/-- The bindings declared inside the fragment `f`, with their forms and their depth relative to
    the fragment (`JsSyntax.declarations`, sec-scope-tree item 4, sec-functiondepth). -/
def fragDeclarations (A : List Item) (f : Span) : List JsBinding :=
  ((decls A).filter (fun d => within f d.sp)).map (fun d =>
    ⟨d.name, d.sp, d.form, declDepthIn f d.ctx⟩)

/-- `fragDeclarations` with the convention of tools/lean-check/convert.js, which also counts the
    body of an arrow function that is an expression (used only to report that deviation in the
    differential test, sec-annex-d-static-es-differential). -/
def fragDeclarationsConvert (A : List Item) (f : Span) : List JsBinding :=
  ((decls A).filter (fun d => within f d.sp)).map (fun d =>
    ⟨d.name, d.sp, d.form, (fnsIn f d.ctx).length⟩)

/-- The functions of the fragment `f` that contain a context syntactically, parameters included
    (scope.arguments). -/
def enclIn (f : Span) (c : Ctx) : List FnInfo := c.encl.filter (fun x => within f x.sp)

/-- Whether a reference of the fragment `f` is free in `f`: it does not resolve to a declaration
    whose scope belongs to `f` (`JsSyntax.references`, sec-identifier-resolution). -/
def isFreeIn (ds : List Decl) (f : Span) (r : Ref) : Bool :=
  match r.resolved ds with
  | none => true
  | some d => !scopeIn f d.scope

/-- The free references of the fragment `f`, with their roles, their depth relative to the
    fragment (the enclosing function bodies, `JsSyntax.references`), and whether a function of
    `f` that is not an arrow function contains them, parameters included (scope.arguments: "not
    contained in a function declaration or function expression"). -/
def fragReferences (A : List Item) (f : Span) : List JsReference :=
  ((refs A).filter (fun r => within f r.sp && isFreeIn (decls A) f r)).map (fun r =>
    ⟨r.name, r.sp, r.role, (fnsIn f r.ctx).length, (enclIn f r.ctx).any (fun x => !x.arrow)⟩)

/-- `fragReferences` with the convention of tools/lean-check/convert.js, which counts only the
    function bodies for scope.arguments (a reference in a parameter list is then outside the
    function); used only to report that deviation in the differential test. -/
def fragReferencesConvert (A : List Item) (f : Span) : List JsReference :=
  ((refs A).filter (fun r => within f r.sp && isFreeIn (decls A) f r)).map (fun r =>
    ⟨r.name, r.sp, r.role, (fnsIn f r.ctx).length, (fnsIn f r.ctx).any (fun x => !x.arrow)⟩)

/-- Whether the fragment `f` has an `await` expression (or, with `forAwait`, a `for await`
    statement) that is not inside a function of `f` (ContainsTopLevelAwait,
    sec-containstoplevelawait; source.tla.for-await). -/
def fragAwait (A : List Item) (f : Span) (forAwait : Bool) : Bool :=
  A.any fun
    | .await sp c fa => fa == forAwait && within f sp && (fnsIn f c).isEmpty
    | _ => false

/-- The names of the class expressions of `f` that do not resolve to a binding declared inside
    `f` (`JsStatic.classNames`, scope.dollar.class-expression). -/
def fragClassNames (A : List Item) (f : Span) : List Ident :=
  A.filterMap fun
    | .classExpr n sp c =>
      if within f sp && (match resolveIn (decls A) c.chain n with
          | none => true
          | some d => !scopeIn f d.scope) then some ⟨n, sp⟩ else none
    | _ => none

/-- The targets of the assignment and update expressions of `f`, at any depth
    (`JsStatic.assignTargets`, sec-legacy-reactive-dependencies). -/
def fragAssignTargets (A : List Item) (f : Span) : List Ident :=
  ((refs A).filter (fun r => within f r.sp &&
    (r.role == .update || (r.role == .assign && !r.head) || (r.role == .mutate && r.updateRoot)))).map
    (fun r => ⟨r.name, r.sp⟩)

/-- The statements labelled `$` inside `f`, other than `f` itself (`JsStatic.dollarLabels`). (sec-legacy-reactive-declarations) -/
def fragLabels (A : List Item) (f : Span) : List Span :=
  A.filterMap fun
    | .label sp => if within f sp && sp != f then some sp else none
    | _ => none

/-- The arrow functions whose body has an `await` outside nested functions
    (`JsStatic.arrowBodyAwait`, bind.early.await). (bind.early.await) -/
def arrowAwaits (A : List Item) : List Span :=
  A.filterMap fun
    | .arrowAwait sp => some sp
    | _ => none

/-- The distinct scopes of the declarations, in order of first declaration; `scopeNumber` numbers
    them from 1 (`JsStatic.declScope` identifies the scope of a declaration within its fragment,
    scope.duplicate). -/
def scopeList (A : List Item) : List ScopeId :=
  (decls A).foldl (fun acc d => if acc.contains d.scope then acc else acc ++ [d.scope]) []

/-- The number of a scope in `scopeList` (from 1). -/
def scopeNumber (A : List Item) (s : ScopeId) : Nat := ((scopeList A).idxOf s) + 1

end Es

end SvelteStatic
