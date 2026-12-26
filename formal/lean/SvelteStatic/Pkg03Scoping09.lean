/-
  Annex D.5 (SvelteStatic), package 03-scoping-09: the syntax trees of a component with TypeScript
  syntax (sec-typescript), and what the compiler does with them:

  * `Ts` are the trees with their types, modifiers, wrappers and TypeScript declarations;
  * `erase` is the erasure of sec-typescript-erasure: it gives a tree `Es` of ECMAScript, on which
    every other model of the library works. The type `Es` has no place for a type, a modifier or a
    TypeScript declaration;
  * `removed` says which declarations, class members and imports are removed as a whole
    (ts.erase.declarations, ts.erase.imports);
  * `constructs` lists the constructs of sec-typescript-early-errors, from which the rule
    `XCtx.checkTypeScript` of the library decides `typescript_invalid_feature`.

  Which text is which TypeScript construct is the syntax of TypeScript, an external language: the
  tree is a parameter of every definition and theorem. See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.UnifiedTree
import SvelteStatic.CodesRules

namespace SvelteStatic.Pkg03Scoping09

open SvelteCore SvelteStatic.Es

/-! ## The trees -/

/-- The syntax of types (ts.erase.annotations, ts.erase.static): an entity name (`Foo`, `$foo`), a
    type query (`typeof $count`), and any other type, type parameter list, type argument list,
    type predicate, assertion signature or heritage clause, with the types in it. -/
inductive Ty where
  | name (name : String) (sp : Span)
  | query (name : String) (sp : Span)
  | node (type : String) (kids : List Ty) (sp : Span)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The accessibility modifiers (ts.erase.annotations, ts.invalid.parameter-property). -/
inductive Access where
  | public_
  | private_
  | protected_
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The modifiers and markers of a binding, a parameter or a class member (ts.erase.annotations):
    accessibility, `readonly`, `override`, the optional marker `?`, the definite assignment
    assertion `!`, and `declare` and `abstract`. -/
structure Mods where
  access : Option Access := none
  readonly : Bool := false
  override : Bool := false
  optional : Bool := false
  definite : Bool := false
  declare_ : Bool := false
  abstract_ : Bool := false
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The wrappers of an expression (ts.erase.expressions): `x as T`, `x satisfies T`, `x!`, `<T>x`,
    `f<T>`. -/
inductive WrapKind where
  | as_
  | satisfies
  | nonNull
  | assertion
  | instantiation
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The type-only declarations (ts.erase.declarations): `interface`, `type`, and the index
    signature of a class. -/
inductive TypeDeclKind where
  | interface
  | alias
  | indexSignature
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A specifier of an import declaration (ts.erase.imports): whether it is marked `type`, the
    imported name when it is written as an identifier, and the local name. -/
structure ImportSpec where
  typeOnly : Bool := false
  imported : Option String := none
  «local» : Ident
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- A specifier of an export declaration (ts.erase.imports): whether it is marked `type`, the local
    name and the exported name. -/
structure ExportSpec where
  typeOnly : Bool := false
  «local» : Ident
  exported : String
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The syntax tree of a fragment with TypeScript syntax (sec-typescript). The first constructors
    are those of `Es`; `tys` holds the types that are attached to a node (type arguments; the type
    parameters, return type, type predicate and assertion signature of a function; the type
    parameters, `implements` clause and super type arguments of a class; the annotation of a
    field). The others are TypeScript only:

* `typed t m tys`: a binding or parameter `t` with an annotation, `?` or `!`;
* `wrap k e tys`: a wrapper of an expression (ts.erase.expressions);
* `decorated ds t`: a class, member or parameter with decorators (ts.invalid.decorator);
* `paramProp m p`: a parameter with an accessibility modifier, `readonly` or `override`
  (ts.invalid.parameter-property);
* `typeDecl k n tys`: an interface, a type alias or an index signature;
* `declared d`: a variable, function, class or enum declaration with `declare`;
* `signature ps tys`: a function without a body: an overload signature, an abstract method, or
  the function of a `declare function`;
* `enum n inits` (ts.invalid.enum); `ns d body`: a `namespace`, `module` or `global`
  declaration, with whether it has `declare` (ts.invalid.namespace). The body of `A.B` is the
  namespace `B`.

A `this` parameter is a first parameter with the name `this`, which is no ECMAScript parameter. -/
inductive Ts where
  | ident (name : String) (sp : Span)
  | leaf (type : String) (sp : Span)
  | lit (lit : JsLiteral) (sp : Span)
  | node (type : String) (kids : List Ts) (tys : List Ty) (sp : Span)
  | call (callee : Ts) (args : List Ts) (optional : Bool) (tys : List Ty) (sp : Span)
  | new (callee : Ts) (args : List Ts) (tys : List Ty) (sp : Span)
  | member (object : Ts) (property : List Ts) (key : Key) (sp : Span)
  | assign (operator : String) (target : Ts) (value : Ts) (sp : Span)
  | update (target : Ts) (sp : Span)
  | await (arg : Ts) (sp : Span)
  | func (kind : FnKind) (name : List Ident) (params : List Ts) (body : List Ts)
      (exprBody : Bool) (tys : List Ty) (sp : Span)
  | cls (decl : Bool) (isAbstract : Bool) (name : List Ident) (superClass : List Ts)
      (members : List Ts) (tys : List Ty) (sp : Span)
  | field (static : Bool) (key : Key) (keyExpr : List Ts) (value : List Ts) (mods : Mods)
      (accessor : Bool) (tys : List Ty) (sp : Span)
  | method (kind : MethodKind) (static : Bool) (key : Key) (keyExpr : List Ts) (fn : Ts)
      (mods : Mods) (sp : Span)
  | staticBlock (body : List Ts) (sp : Span)
  | objectPat (props : List Ts) (sp : Span)
  | arrayPat (elems : List Ts) (sp : Span)
  | property (keyExpr : List Ts) (value : Ts) (sp : Span)
  | defaultVal (target : Ts) (value : Ts) (sp : Span)
  | rest (arg : Ts) (sp : Span)
  | varDecl (kind : VarKind) (decls : List Ts) (sp : Span)
  | declarator (target : Ts) (init : List Ts) (sp : Span)
  | block (body : List Ts) (sp : Span)
  | forStmt (head : List Ts) (body : Ts) (sp : Span)
  | forInOf (isAwait : Bool) (left : Ts) (right : Ts) (body : Ts) (sp : Span)
  | catchClause (param : List Ts) (body : List Ts) (sp : Span)
  | switchStmt (disc : Ts) (cases : List Ts) (sp : Span)
  | labeled (dollar : Bool) (body : Ts) (sp : Span)
  | importDecl (typeOnly : Bool) (source : String) (specs : List ImportSpec) (sp : Span)
  | exportSpecs (typeOnly : Bool) (source : Option String) (specs : List ExportSpec) (sp : Span)
  | exportAll (typeOnly : Bool) (alias : Option String) (source : String) (sp : Span)
  | exportDecl (decl : Ts) (sp : Span)
  | typed (target : Ts) (mods : Mods) (tys : List Ty) (sp : Span)
  | wrap (kind : WrapKind) (operand : Ts) (tys : List Ty) (sp : Span)
  | decorated (decorators : List Ts) (target : Ts) (sp : Span)
  | paramProp (mods : Mods) (param : Ts) (sp : Span)
  | typeDecl (kind : TypeDeclKind) (name : String) (tys : List Ty) (sp : Span)
  | declared (decl : Ts) (sp : Span)
  | signature (params : List Ts) (tys : List Ty) (sp : Span)
  | enum (name : Ident) (inits : List Ts) (sp : Span)
  | ns (declare_ : Bool) (body : List Ts) (sp : Span)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The span of a node (sec-source-positions). -/
def Ts.span : Ts → Span
  | ident _ sp | leaf _ sp | lit _ sp | node _ _ _ sp | call _ _ _ _ sp | new _ _ _ sp
  | member _ _ _ sp | assign _ _ _ sp | update _ sp | await _ sp | func _ _ _ _ _ _ sp
  | cls _ _ _ _ _ _ sp | field _ _ _ _ _ _ _ sp | method _ _ _ _ _ _ sp | staticBlock _ sp
  | objectPat _ sp | arrayPat _ sp | property _ _ sp | defaultVal _ _ sp | rest _ sp
  | varDecl _ _ sp | declarator _ _ sp | block _ sp | forStmt _ _ sp | forInOf _ _ _ _ sp
  | catchClause _ _ sp | switchStmt _ _ sp | labeled _ _ sp | importDecl _ _ _ sp
  | exportSpecs _ _ _ sp | exportAll _ _ _ sp | exportDecl _ sp | typed _ _ _ sp | wrap _ _ _ sp
  | decorated _ _ sp | paramProp _ _ sp | typeDecl _ _ _ sp | declared _ sp | signature _ _ sp
  | enum _ _ sp | ns _ _ sp => sp

/-- The direct children of a node in the syntax, types apart (sec-typescript): decorators, the
    parameters of signatures, the initializers of enum members and the bodies of namespaces
    included. -/
def Ts.kids : Ts → List Ts
  | ident _ _ | leaf _ _ | lit _ _ | importDecl _ _ _ _ | exportSpecs _ _ _ _
  | exportAll _ _ _ _ | typeDecl _ _ _ _ => []
  | node _ ks _ _ => ks
  | call f args _ _ _ => f :: args
  | new f args _ _ => f :: args
  | member o p _ _ => o :: p
  | assign _ t v _ => [t, v]
  | update t _ => [t]
  | await a _ => [a]
  | func _ _ ps b _ _ _ => ps ++ b
  | cls _ _ _ sup ms _ _ => sup ++ ms
  | field _ _ ke v _ _ _ _ => ke ++ v
  | method _ _ _ ke f _ _ => ke ++ [f]
  | staticBlock b _ => b
  | objectPat ps _ => ps
  | arrayPat es _ => es
  | property ke v _ => ke ++ [v]
  | defaultVal t v _ => [t, v]
  | rest a _ => [a]
  | varDecl _ ds _ => ds
  | declarator t i _ => t :: i
  | block b _ => b
  | forStmt h b _ => h ++ [b]
  | forInOf _ l r b _ => [l, r, b]
  | catchClause ps b _ => ps ++ b
  | switchStmt d cs _ => d :: cs
  | labeled _ b _ => [b]
  | exportDecl d _ => [d]
  | typed t _ _ _ => [t]
  | wrap _ e _ _ => [e]
  | decorated ds t _ => ds ++ [t]
  | paramProp _ p _ => [p]
  | declared d _ => [d]
  | signature ps _ _ => ps
  | enum _ is _ => is
  | ns _ b _ => b

/-! ## Which nodes are removed -/

mutual

/-- Whether a statement of a namespace body is a type declaration (ts.invalid.namespace:
    "interfaces, type aliases, `declare` declarations, and nested namespaces that satisfy this
    rule"), exported or not. -/
def typesOnly : Ts → Bool
  | .typeDecl _ _ _ _ => true
  | .declared _ _ => true
  | .ns d body _ => d || typesOnlyL body
  | .exportDecl d _ => typesOnly d
  | _ => false

/-- Whether all statements of a namespace body are type declarations (ts.invalid.namespace). -/
def typesOnlyL : List Ts → Bool
  | [] => true
  | t :: ts => typesOnly t && typesOnlyL ts

end

/-- Whether a node is a function without a body (ts.erase.declarations: an overload signature). -/
def isSignature : Ts → Bool
  | .signature _ _ _ => true
  | _ => false

/-- Whether an import or export declaration is removed (ts.erase.imports): it is type-only, or it
    has named specifiers, all of which are marked `type`. -/
def dropsAll (typeOnly : Bool) (marks : List Bool) : Bool :=
  typeOnly || (!marks.isEmpty && marks.all id)

/-- Whether a statement or class member is removed as a whole (ts.erase.declarations,
    ts.erase.imports, and abstract and `declare` members, ts.erase.annotations). -/
def removed : Ts → Bool
  | .typeDecl _ _ _ _ | .declared _ _ | .signature _ _ _ => true
  | .ns d body _ => d || typesOnlyL body
  | .field _ _ _ _ m _ _ _ => m.declare_ || m.abstract_
  | .method _ _ _ _ f m _ => m.abstract_ || isSignature f
  | .importDecl t _ specs _ => dropsAll t (specs.map (·.typeOnly))
  | .exportSpecs t _ specs _ => dropsAll t (specs.map (·.typeOnly))
  | .exportAll t _ _ _ => t
  | .exportDecl d _ => removed d
  | .decorated _ t _ => removed t
  | _ => false

/-- Whether a parameter is a `this` parameter (ts.erase.annotations). -/
def isThis : Ts → Bool
  | .ident n _ => n == "this"
  | .typed t _ _ _ => isThis t
  | _ => false

/-- The parameters without a `this` parameter (ts.erase.annotations). -/
def dropThis : List Ts → List Ts
  | [] => []
  | p :: ps => if isThis p then ps else p :: ps

/-! ## The erasure -/

/-- The export specifier `local as exported` of an `export ... from` declaration, which refers to
    no binding of the component (ECMA-262 16.2.3). -/
def fromSpec (s : ExportSpec) (sp : Span) : Es :=
  .node "ExportSpecifier" [.lit (.string s.local.name) s.local.span, .lit (.string s.exported) sp] sp

mutual

/-- **The erasure** (sec-typescript-erasure): the ECMAScript tree of a TypeScript tree. A wrapper, an
    annotated binding, a decorated node and a parameter property are their operand; types and
    modifiers disappear; in a list of statements, class members or parameters, the removed nodes
    and a `this` parameter disappear (`eraseL`, `eraseParams`). A removed node that is not in a list
    is an empty statement. An `export` declaration with a module specifier is a node
    `ExportFromDeclaration` or `ExportAllDeclaration`, whose last child is the specifier. -/
def erase : Ts → Es
  | .ident n s => .ident n s
  | .leaf t s => .leaf t s
  | .lit l s => .lit l s
  | .node t ks _ s => .node t (eraseL ks) s
  | .call f args o _ s => .call (erase f) (eraseL args) o s
  | .new f args _ s => .new (erase f) (eraseL args) s
  | .member o p k s => .member (erase o) (eraseL p) k s
  | .assign op t v s => .assign op (erase t) (erase v) s
  | .update t s => .update (erase t) s
  | .await a s => .await (erase a) s
  | .func k n ps b eb _ s => .func k n (eraseParams ps) (eraseL b) eb s
  | .cls d _ n sup ms _ s => .cls d n (eraseL sup) (eraseL ms) s
  | .field st k ke v _ _ _ s => .field st k (eraseL ke) (eraseL v) s
  | .method mk st k ke f _ s => .method mk st k (eraseL ke) (erase f) s
  | .staticBlock b s => .staticBlock (eraseL b) s
  | .objectPat ps s => .objectPat (eraseL ps) s
  | .arrayPat es s => .arrayPat (eraseL es) s
  | .property ke v s => .property (eraseL ke) (erase v) s
  | .defaultVal t v s => .defaultVal (erase t) (erase v) s
  | .rest a s => .rest (erase a) s
  | .varDecl k ds s => .varDecl k (eraseL ds) s
  | .declarator t i s => .declarator (erase t) (eraseL i) s
  | .block b s => .block (eraseL b) s
  | .forStmt h b s => .forStmt (eraseL h) (erase b) s
  | .forInOf a l r b s => .forInOf a (erase l) (erase r) (erase b) s
  | .catchClause ps b s => .catchClause (eraseL ps) (eraseL b) s
  | .switchStmt d cs s => .switchStmt (erase d) (eraseL cs) s
  | .labeled d b s => .labeled d (erase b) s
  | .importDecl _ src specs s =>
    let vs := specs.filter (fun x => !x.typeOnly)
    .importDecl src (vs.map (fun x => (x.local, false))) (vs.filterMap (·.imported)) s
  | .exportSpecs _ src specs s =>
    let vs := specs.filter (fun x => !x.typeOnly)
    match src with
    | none => .exportNamed (vs.map (fun x => .ident x.local.name x.local.span)) s
    | some m => .node "ExportFromDeclaration" (vs.map (fromSpec · s) ++ [.lit (.string m) s]) s
  | .exportAll _ a src s =>
    .node "ExportAllDeclaration" (a.toList.map (fun n => .lit (.string n) s) ++ [.lit (.string src) s]) s
  | .exportDecl d s => .node "ExportNamedDeclaration" [erase d] s
  | .typed t _ _ _ => erase t
  | .wrap _ e _ _ => erase e
  | .decorated _ t _ => erase t
  | .paramProp _ p _ => erase p
  | .typeDecl _ _ _ s | .declared _ s | .signature _ _ s | .enum _ _ s | .ns _ _ s =>
    .leaf "EmptyStatement" s

/-- The erasure of a list of nodes: the removed nodes are left out (ts.erase.declarations,
    ts.erase.imports). -/
def eraseL : List Ts → List Es
  | [] => []
  | t :: ts => if removed t then eraseL ts else erase t :: eraseL ts

/-- The erasure of the parameters of a function: a `this` parameter is left out
    (ts.erase.annotations). -/
def eraseParams : List Ts → List Es
  | [] => []
  | t :: ts => if isThis t || removed t then eraseL ts else erase t :: eraseL ts

end

/-! ## The constructs of sec-typescript-early-errors -/

/-- The class of a statement of a namespace body (`TsMember`, ts.invalid.namespace). -/
def memberOf (t : Ts) : TsMember := if typesOnly t then .typeDecl else .other

/-- The parameter properties among the parameters of a constructor
    (ts.invalid.parameter-property), with decorators or not. -/
def propSpan : Ts → List Span
  | .paramProp m _ s => if m.access.isSome || m.readonly || m.override then [s] else []
  | .decorated _ t _ => propSpan t
  | _ => []

/-- The parameters of a function, with or without a body. -/
def paramsOf : Ts → List Ts
  | .func _ _ ps _ _ _ _ => ps
  | .signature ps _ _ => ps
  | _ => []

/-- Whether the nodes in a node are ambient: the node is an ambient declaration
    (sec-typescript-early-errors), that is, a `declare namespace`, `declare module` or `declare global`
    declaration, or a declaration of a variable, a function or a class with `declare`, with decorators or
    not. A `declare enum` is none (ts.invalid.enum), and neither is a class field with `declare`. -/
def ambientBody : Ts → Bool
  | .ns d _ _ => d
  | .declared (.enum _ _ _) _ => false
  | .declared _ _ => true
  | .decorated _ t _ => ambientBody t
  | _ => false

/-- The constructs of sec-typescript-early-errors that a node itself is, without the nodes in it.
    `amb` is whether the node is in an ambient declaration; the decorators of an ambient declaration
    are in it. -/
def ownConstructs (amb : Bool) : Ts → List TsConstruct
  | .enum _ _ s => [⟨.enum_, s, amb⟩]
  | .decorated ds t _ => ds.map (fun d => ⟨.decorator, d.span, amb || ambientBody t⟩)
  | .field _ _ _ _ _ acc _ s => if acc then [⟨.accessor, s, amb⟩] else []
  | .method .constructor _ _ _ f _ _ =>
    ((paramsOf f).flatMap propSpan).map (fun s => ⟨.parameterProperty, s, amb⟩)
  | .ns d body s => [⟨.namespace d (body.map memberOf), s, amb⟩]
  | _ => []

mutual

/-- The constructs of sec-typescript-early-errors of a tree, at any depth: the answer
    `JsCodes.tsConstructs` for the tree. -/
def constructs (amb : Bool) : Ts → List TsConstruct
  | t@(.ident _ _) | t@(.leaf _ _) | t@(.lit _ _) | t@(.importDecl _ _ _ _)
  | t@(.exportSpecs _ _ _ _) | t@(.exportAll _ _ _ _) | t@(.typeDecl _ _ _ _) => ownConstructs amb t
  | t@(.node _ ks _ _) => ownConstructs amb t ++ constructsL amb ks
  | t@(.call f args _ _ _) => ownConstructs amb t ++ (constructs amb f ++ constructsL amb args)
  | t@(.new f args _ _) => ownConstructs amb t ++ (constructs amb f ++ constructsL amb args)
  | t@(.member o p _ _) => ownConstructs amb t ++ (constructs amb o ++ constructsL amb p)
  | t@(.assign _ a v _) => ownConstructs amb t ++ (constructs amb a ++ constructs amb v)
  | t@(.update a _) => ownConstructs amb t ++ constructs amb a
  | t@(.await a _) => ownConstructs amb t ++ constructs amb a
  | t@(.func _ _ ps b _ _ _) => ownConstructs amb t ++ (constructsL amb ps ++ constructsL amb b)
  | t@(.cls _ _ _ sup ms _ _) => ownConstructs amb t ++ (constructsL amb sup ++ constructsL amb ms)
  | t@(.field _ _ ke v _ _ _ _) => ownConstructs amb t ++ (constructsL amb ke ++ constructsL amb v)
  | t@(.method _ _ _ ke f _ _) => ownConstructs amb t ++ (constructsL amb ke ++ constructs amb f)
  | t@(.staticBlock b _) => ownConstructs amb t ++ constructsL amb b
  | t@(.objectPat ps _) => ownConstructs amb t ++ constructsL amb ps
  | t@(.arrayPat es _) => ownConstructs amb t ++ constructsL amb es
  | t@(.property ke v _) => ownConstructs amb t ++ (constructsL amb ke ++ constructs amb v)
  | t@(.defaultVal a v _) => ownConstructs amb t ++ (constructs amb a ++ constructs amb v)
  | t@(.rest a _) => ownConstructs amb t ++ constructs amb a
  | t@(.varDecl _ ds _) => ownConstructs amb t ++ constructsL amb ds
  | t@(.declarator a i _) => ownConstructs amb t ++ (constructs amb a ++ constructsL amb i)
  | t@(.block b _) => ownConstructs amb t ++ constructsL amb b
  | t@(.forStmt h b _) => ownConstructs amb t ++ (constructsL amb h ++ constructs amb b)
  | t@(.forInOf _ l r b _) =>
    ownConstructs amb t ++ (constructs amb l ++ (constructs amb r ++ constructs amb b))
  | t@(.catchClause ps b _) => ownConstructs amb t ++ (constructsL amb ps ++ constructsL amb b)
  | t@(.switchStmt d cs _) => ownConstructs amb t ++ (constructs amb d ++ constructsL amb cs)
  | t@(.labeled _ b _) => ownConstructs amb t ++ constructs amb b
  | t@(.exportDecl d _) => ownConstructs amb t ++ constructs amb d
  | t@(.typed a _ _ _) => ownConstructs amb t ++ constructs amb a
  | t@(.wrap _ e _ _) => ownConstructs amb t ++ constructs amb e
  | t@(.decorated ds a _) => ownConstructs amb t ++
    (constructsL (amb || ambientBody a) ds ++ constructs (amb || ambientBody a) a)
  | t@(.paramProp _ p _) => ownConstructs amb t ++ constructs amb p
  | t@(.declared d s) => ownConstructs amb t ++ constructs (amb || ambientBody (.declared d s)) d
  | t@(.signature ps _ _) => ownConstructs amb t ++ constructsL amb ps
  | t@(.enum _ is _) => ownConstructs amb t ++ constructsL amb is
  | t@(.ns d b _) => ownConstructs amb t ++ constructsL (amb || d) b

/-- `constructs` of the nodes of a list (sec-typescript-early-errors). -/
def constructsL (amb : Bool) : List Ts → List TsConstruct
  | [] => []
  | t :: ts => constructs amb t ++ constructsL amb ts

end

theorem constructsL_append (amb : Bool) (a b : List Ts) :
    constructsL amb (a ++ b) = constructsL amb a ++ constructsL amb b := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp [constructsL, ih]

/-- The constructs of a tree are those of its root and those of its children, which are ambient in
    an ambient declaration. -/
theorem constructs_eq (amb : Bool) (t : Ts) :
    constructs amb t = ownConstructs amb t ++ constructsL (amb || ambientBody t) t.kids := by
  cases t <;> simp [constructs, Ts.kids, constructsL, constructsL_append, ambientBody]

/-! ## Occurrences in a tree -/

/-- `Sub x t`: the node `x` occurs in the tree `t`, at any depth (sec-typescript). -/
inductive Sub : Ts → Ts → Prop
  | refl (t : Ts) : Sub t t
  | kid {x c t : Ts} : c ∈ t.kids → Sub x c → Sub x t

theorem sizeOf_kid {c t : Ts} (h : c ∈ t.kids) : sizeOf c < sizeOf t := by
  cases t <;> simp only [Ts.kids, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at h <;>
    first
    | (rcases h with rfl | h <;> simp <;>
        first | omega | (have := List.sizeOf_lt_of_mem h; omega))
    | (rcases h with h | h <;> simp <;>
        first | omega | (subst h; omega) | (have := List.sizeOf_lt_of_mem h; omega))
    | (rcases h with rfl | rfl | rfl <;> simp <;> omega)
    | (rcases h with rfl | rfl <;> simp <;> omega)
    | (subst h; simp; omega)
    | (simp; have := List.sizeOf_lt_of_mem h; omega)

/-- Induction on the nodes of a tree. -/
theorem Ts.kidsInduction {P : Ts → Prop} (h : ∀ t, (∀ c ∈ t.kids, P c) → P t) (t : Ts) : P t := by
  induction t using (measure (fun t : Ts => sizeOf t)).wf.induction with
  | h t ih => exact h t (fun c hc => ih c (sizeOf_kid hc))

theorem removed_erase {t : Ts} : eraseL [t] = if removed t then [] else [erase t] := by
  simp [eraseL]

/-- **What the erasure of a list leaves out** (ts.erase.declarations, ts.erase.imports): exactly the
    removed nodes; the others stay in their order. -/
theorem eraseL_eq (l : List Ts) : eraseL l = (l.filter (fun t => !removed t)).map erase := by
  induction l with
  | nil => rfl
  | cons t ts ih => cases h : removed t <;> simp [eraseL, h, ih]

theorem isThis_removed {t : Ts} : isThis t = true → removed t = false := by
  cases t <;> simp [isThis, removed]

/-- The erasure of the parameters is that of the parameters without `this` (ts.erase.annotations). -/
theorem eraseParams_eq (l : List Ts) : eraseParams l = eraseL (dropThis l) := by
  cases l with
  | nil => rfl
  | cons t ts =>
    cases h : isThis t <;> cases h' : removed t <;> simp [eraseParams, dropThis, eraseL, h, h']

end SvelteStatic.Pkg03Scoping09
