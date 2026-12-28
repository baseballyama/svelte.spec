/-
  Annex D.6 (SvelteRender), package 00-front-21: the syntax of a Svelte module, for the whole of
  ECMAScript (conformance.compiler.module, sec-svelte-modules-syntax).

  `Es` (SvelteStatic) keeps of a tree what the static rules read: it has no operators, no keys of object
  literals, and no marks of async functions and generators. `J` is the whole syntax tree of ECMA-262 (chapters 13 to
  15): every node that an ECMAScript parser can give has a constructor, and `toEs` is the tree that the static rules
  read. So the acceptance of a module (`Pkg00Front14.accepted_iff`) and its semantics speak about one tree.

  The constructors after `importMeta` that are marked "generated" are not in a source text. They are the forms of the
  output of `comp` (Pkg00Front21Compile.lean): a call of a function of the runtime, and abbreviations for
  arrow functions that are called where they are written.
-/
import SvelteStatic.Pkg00Front14Source

namespace SvelteRender.Pkg00Front21

open SvelteCore (Span JsLiteral Ident VarKind)
open SvelteStatic.Es (Es Key FnKind MethodKind)

/-- The functions of the runtime that compiled code calls, and that the clauses of this document name as operations:
  CreateSource, CreateStateProxy, Get, Set (sec-createsource, sec-createstateproxy, sec-get, sec-set), CreateDerived,
  AssignDerived (sec-createderived, sec-assignderived), an async derived (sec-async-derived-runtime), the operations around
  a suspending `await` (sec-async-dependency-tracking), those around another `await` and on the operand of a `for await`, which find
  reads after them (sec-async-expressions-warnings), CreateUserEffect, CreatePreEffect, CreateEffectRoot
  (sec-createusereffect, sec-createpreeffect, sec-createeffectroot), the function that `$effect.root` returns on the
  server (effect.root.server), `$effect.tracking()`, EvaluateEffectPending, Snapshot with its warning flag,
  EvaluateEager, EvaluateInspect (sec-evaluateinspect) with and without callback, `$inspect` on the server,
  `$inspect.trace`; the checks of development mode (sec-state-dev-diagnostics): an equality operator, a console call,
  and an assignment to a member whose value is used; and the steps of DesugarDerivedDestructuring
  (sec-desugarderiveddestructuring): the list of an array pattern with `n` elements, its element `i`, its rest from `i` on. -/
inductive RtOp where
  | source | proxy | get | set
  | derived | assignDerived | asyncDerived | save | restore | tracked | resumed | trackedIter
  | effect | effectPre | effectRoot | noRoot | tracking | pending
  | snapshot (warn : Bool) | eager
  | inspect | inspectWith | inspectServer (withType : Bool) | trace
  | equals (op : String) | logged (method : String) | assigned
  | toList (n : Nat) (rest : Bool) | item (i : Nat) | slice (i : Nat)
deriving Repr, DecidableEq, Inhabited

/-- A part of a template (ECMA-262 13.2.8): its cooked value, if it has one, its raw text, and its span. -/
structure Quasi where
  cooked : Option String
  raw : String
  sp : Span
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- `&&`, `||`, `??`. -/
inductive LogOp where
  | and | or | nullish
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The operator of an assignment: `=`, an operator with a binary operator, or one with a logical operator. -/
inductive AsgOp where
  | eq
  | arith (op : String)
  | logic (op : LogOp)
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The definition of a property of an object literal (ECMA-262 13.2.5): a value, `__proto__: v`, a method, a getter, a
  setter. -/
inductive PropKind where
  | init | proto | method | get | set
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- What ECMA-262 says of a function apart from its parameters and its body (15.2 to 15.8): its kind, its binding
  identifier, the name that NamedEvaluation gives it, its `length`, whether the body is an expression, and whether it is
  async or a generator. -/
structure FnInfo where
  kind : FnKind
  id : Option Ident := none
  name : String := ""
  len : Nat := 0
  exprBody : Bool := false
  async : Bool := false
  gen : Bool := false
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The head of a `for`-`in` or `for`-`of` statement that declares its variable: the kind of the declaration, and the
  spans of the declaration and of its declarator. -/
structure HeadDecl where
  kind : VarKind
  sp : Span
  dsp : Span
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The syntax of ECMAScript (ECMA-262 chapters 13 to 15). An optional child is a list of at most one element. A key
  is a name, a string or number as a string, a private name with its `#`, or an expression in `keyExpr`.

  * Expressions: `ident` .. `importMeta`. `hole` is an elision of an array; `spread` occurs in arguments, arrays and
    object literals; `prop` in object literals; `chain` is the whole of an optional chain, in which `opt` marks `?.`.
  * Classes: `field`, `method`, `staticBlock` are the members of `cls`; `inferred` is the name of NamedEvaluation.
  * Patterns, of declarations and of assignments: `objPat` with `patProp` and `rest`, `arrPat` with elements, `hole`
    and `rest`; `defVal` is a target with a default value.
  * Statements: `expr` .. `debugger`. A function or class declaration is `func` or `cls`.
  * Generated: `rt`, a call of a function of the runtime; `callVia m f args`, the call `f(...$.logged(m, ...args))`;
    `undef`, `void 0`; `tgt opt base g s`, the assignment target `$.ref(b => g, (b, w) => s)`, whose value is that of
    `g` and to which `w` is assigned by `s`, where `b` is the value of `base`, if there is one, and `arg i` is the
    `i`-th parameter from the inside; `init x e`, the initialization of the declared variable `x`; `letv x e body`,
    `(x => body)(e)`; `orElse a b`, the value of `a`, or that of `b` if it is undefined; `restOf e ps`, the
    properties of `e` that the elements `ps` of a pattern do not name; `declare xs body`, `let xs; body`; `group`, some
    members of a class. -/
inductive J where
  | ident (n : String) (sp : Span)
  | lit (l : JsLiteral) (sp : Span)
  | this (sp : Span)
  | newTarget (sp : Span)
  | template (quasis : List Quasi) (exprs : List J) (sp : Span)
  | tagged (tag : J) (quasis : List Quasi) (exprs : List J) (tsp sp : Span)
  | array (elems : List J) (sp : Span)
  | hole (sp : Span)
  | spread (e : J) (sp : Span)
  | object (props : List J) (sp : Span)
  | prop (kind : PropKind) (key : Key) (keyExpr : List J) (value : J) (anon : Bool) (sp : Span)
  | func (fi : FnInfo) (params : List J) (body : List J) (sp : Span)
  | cls (decl : Bool) (id : Option Ident) (inferred : String) (super : List J) (members : List J) (sp : Span)
  | field (static : Bool) (key : Key) (keyExpr : List J) (value : List J) (anon : Bool) (sp : Span)
  | method (kind : MethodKind) (static : Bool) (key : Key) (keyExpr : List J) (fn : J) (sp : Span)
  | staticBlock (body : List J) (sp : Span)
  | unary (op : String) (e : J) (sp : Span)
  | update (inc : Bool) (pre : Bool) (t : J) (sp : Span)
  | binary (op : String) (a b : J) (sp : Span)
  | logical (op : LogOp) (a b : J) (sp : Span)
  | privIn (n : String) (e : J) (nsp : Span) (sp : Span)
  | assign (op : AsgOp) (checked : Bool) (t v : J) (sp : Span)
  | cond (c a b : J) (sp : Span)
  | call (f : J) (args : List J) (opt : Bool) (sp : Span)
  | new (f : J) (args : List J) (sp : Span)
  | superCall (args : List J) (ssp : Span) (sp : Span)
  | member (o : J) (key : Key) (keyExpr : List J) (opt : Bool) (sp : Span)
  | superMember (key : Key) (keyExpr : List J) (ssp : Span) (sp : Span)
  | chain (e : J) (sp : Span)
  | seq (es : List J) (sp : Span)
  | yield (delegate : Bool) (e : List J) (sp : Span)
  | await (e : J) (sp : Span)
  | importCall (args : List J) (sp : Span)
  | importMeta (sp : Span)
  | objPat (ps : List J) (sp : Span)
  | arrPat (es : List J) (sp : Span)
  | patProp (key : Key) (keyExpr : List J) (t : J) (sp : Span)
  | defVal (t v : J) (sp : Span)
  | rest (t : J) (sp : Span)
  | expr (e : J) (sp : Span)
  | varDecl (kind : VarKind) (ds : List J) (sp : Span)
  | declarator (kind : VarKind) (t : J) (init : List J) (sp : Span)
  | block (body : List J) (sp : Span)
  | ifS (c a : J) (b : List J) (sp : Span)
  | forS (init test update : List J) (body : J) (sp : Span)
  | forIn (head : Option HeadDecl) (l r body : J) (sp : Span)
  | forOf (await : Bool) (head : Option HeadDecl) (l r body : J) (sp : Span)
  | whileS (c body : J) (sp : Span)
  | doWhile (body c : J) (sp : Span)
  | ret (e : List J) (sp : Span)
  | brk (label : Option String) (sp : Span)
  | cont (label : Option String) (sp : Span)
  | throw (e : J) (sp : Span)
  | tryS (body : List J) (bsp : Span) (caught : Bool) (param handler : List J) (csp : Span) (hasFinal : Bool)
      (final : List J) (fsp : Span) (sp : Span)
  | switch (d : J) (cases : List J) (sp : Span)
  | case (test : List J) (body : List J) (sp : Span)
  | labeled (l : String) (body : J) (sp : Span)
  | empty (sp : Span)
  | debugger (sp : Span)
  | rt (o : RtOp) (args : List J)
  | callVia (method : String) (f : J) (args : List J) (opt : Bool)
  | undef
  | tgt (opt : Bool) (base : List J) (g s : J)
  | arg (i : Nat)
  | init (x : String) (e : J)
  | letv (x : String) (e body : J)
  | orElse (a b : J)
  | restOf (e : J) (ps : List J)
  | declare (xs : List String) (body : J)
  | group (ms : List J)
deriving Inhabited

/-! ## The tree that the static rules read -/

/-- The operator of an assignment as it is written. -/
def asgText : AsgOp → String
  | .eq => "="
  | .arith op => op ++ "="
  | .logic .and => "&&="
  | .logic .or => "||="
  | .logic .nullish => "??="

/-- The left side of a `for`-`in` or `for`-`of` statement. -/
def headEs (h : Option HeadDecl) (l : Es) : Es :=
  match h with
  | none => l
  | some d => .varDecl d.kind [.declarator l [] d.dsp] d.sp

mutual

/-- The tree of `Es` for a tree of `J`: that of tools/lean-check/es.js for the same ESTree node. The generated forms have no
  place in it. An elision has no node. -/
def toEs : J → Es
  | .ident n sp => .ident n sp
  | .lit l sp => .lit l sp
  | .this sp => .leaf "ThisExpression" sp
  | .newTarget sp | .importMeta sp => .leaf "MetaProperty" sp
  | .template qs es sp => .node "TemplateLiteral" (toEsL es ++ qs.map fun q => .leaf "TemplateElement" q.sp) sp
  | .tagged t qs es tsp sp => .node "TaggedTemplateExpression"
      [toEs t, .node "TemplateLiteral" (toEsL es ++ qs.map fun q => .leaf "TemplateElement" q.sp) tsp] sp
  | .array es sp => .node "ArrayExpression" (toEsE es) sp
  | .hole sp => .leaf "Elision" sp
  | .spread e sp => .rest (toEs e) sp
  | .object ps sp => .node "ObjectExpression" (toEsL ps) sp
  | .prop _ _ ke v _ sp => .property (toEsL ke) (toEs v) sp
  | .func fi ps b sp => .func fi.kind fi.id.toList (toEsL ps) (toEsL b) fi.exprBody sp
  | .cls d i _ s ms sp => .cls d i.toList (toEsL s) (toEsL ms) sp
  | .field s k ke v _ sp => .field s k (toEsL ke) (toEsL v) sp
  | .method k s key ke f sp => .method k s key (toEsL ke) (toEs f) sp
  | .staticBlock b sp => .staticBlock (toEsL b) sp
  | .unary _ e sp => .node "UnaryExpression" [toEs e] sp
  | .update _ _ t sp => .update (toEs t) sp
  | .binary _ a b sp => .node "BinaryExpression" [toEs a, toEs b] sp
  | .logical _ a b sp => .node "LogicalExpression" [toEs a, toEs b] sp
  | .privIn _ e nsp sp => .node "BinaryExpression" [.leaf "PrivateIdentifier" nsp, toEs e] sp
  | .assign op _ t v sp => .assign (asgText op) (toEs t) (toEs v) sp
  | .cond c a b sp => .node "ConditionalExpression" [toEs c, toEs a, toEs b] sp
  | .call f as o sp => .call (toEs f) (toEsL as) o sp
  | .new f as sp => .new (toEs f) (toEsL as) sp
  | .superCall as ssp sp => .call (.leaf "Super" ssp) (toEsL as) false sp
  | .member o k ke _ sp => .member (toEs o) (toEsL ke) k sp
  | .superMember k ke ssp sp => .member (.leaf "Super" ssp) (toEsL ke) k sp
  | .chain e sp => .node "ChainExpression" [toEs e] sp
  | .seq es sp => .node "SequenceExpression" (toEsL es) sp
  | .yield _ e sp => .node "YieldExpression" (toEsL e) sp
  | .await e sp => .await (toEs e) sp
  | .importCall as sp => .node "ImportExpression" (toEsL as) sp
  | .objPat ps sp => .objectPat (toEsL ps) sp
  | .arrPat es sp => .arrayPat (toEsE es) sp
  | .patProp _ ke t sp => .property (toEsL ke) (toEs t) sp
  | .defVal t v sp => .defaultVal (toEs t) (toEs v) sp
  | .rest t sp => .rest (toEs t) sp
  | .expr e sp => .node "ExpressionStatement" [toEs e] sp
  | .varDecl k ds sp => .varDecl k (toEsL ds) sp
  | .declarator _ t i sp => .declarator (toEs t) (toEsL i) sp
  | .block b sp => .block (toEsL b) sp
  | .ifS c a b sp => .node "IfStatement" (toEs c :: toEs a :: toEsL b) sp
  | .forS i t u b sp => .forStmt (toEsL i ++ toEsL t ++ toEsL u) (toEs b) sp
  | .forIn h l r b sp => .forInOf false (headEs h (toEs l)) (toEs r) (toEs b) sp
  | .forOf a h l r b sp => .forInOf a (headEs h (toEs l)) (toEs r) (toEs b) sp
  | .whileS c b sp => .node "WhileStatement" [toEs c, toEs b] sp
  | .doWhile b c sp => .node "DoWhileStatement" [toEs b, toEs c] sp
  | .ret e sp => .node "ReturnStatement" (toEsL e) sp
  | .brk _ sp => .leaf "BreakStatement" sp
  | .cont _ sp => .leaf "ContinueStatement" sp
  | .throw e sp => .node "ThrowStatement" [toEs e] sp
  | .tryS b bsp c p h csp hf f fsp sp => .node "TryStatement"
      (.block (toEsL b) bsp :: ((if c then [.catchClause (toEsL p) (toEsL h) csp] else []) ++
        (if hf then [.block (toEsL f) fsp] else []))) sp
  | .switch d cs sp => .switchStmt (toEs d) (toEsL cs) sp
  | .case t b sp => .node "SwitchCase" (toEsL t ++ toEsL b) sp
  | .labeled l b sp => if l = "$" then .block [.labeled true (toEs b) sp] sp else .labeled false (toEs b) sp
  | .empty sp => .leaf "EmptyStatement" sp
  | .debugger sp => .leaf "DebuggerStatement" sp
  | .rt _ _ | .callVia _ _ _ _ | .undef | .tgt _ _ _ _ | .arg _ | .init _ _ | .letv _ _ _ | .orElse _ _ | .restOf _ _
  | .declare _ _ | .group _ => .leaf "Generated" ⟨0, 0⟩

/-- The children, in order. -/
def toEsL : List J → List Es
  | [] => []
  | e :: es => toEs e :: toEsL es

/-- The elements of an array literal or pattern: an elision has no node. -/
def toEsE : List J → List Es
  | [] => []
  | e :: es => match e with
    | .hole _ => toEsE es
    | e => toEs e :: toEsE es

end

end SvelteRender.Pkg00Front21
