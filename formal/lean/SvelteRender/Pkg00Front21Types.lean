/-
  Annex D.6 (SvelteRender), package 00-front-21: a Svelte module with TypeScript syntax as whole syntax trees, and the
  removal of its erasable TypeScript syntax (conformance.compiler.module: "`.svelte.ts` after removal of erasable
  TypeScript syntax", sec-typescript-erasure).

  `Ts` (SvelteStatic) keeps of a tree what the static rules read, so two modules with different operators can have one
  `Ts`. `TJ` is `J` with the TypeScript syntax: `strip` gives the ECMAScript tree with everything that the evaluation reads, and `toTs`
  the tree that the static rules read. `strip_toEs` says that the two erasures agree.
-/
import SvelteRender.Pkg00Front21Module
import SvelteStatic.Pkg00Front14Source

namespace SvelteRender.Pkg00Front21

open SvelteCore (Span JsLiteral Ident VarKind Rune)
open SvelteStatic.Es (Es Key FnKind MethodKind)
open SvelteStatic.Unified (UDiag SideTable)
open SvelteStatic.Pkg03Scoping09 (Ts Ty Mods WrapKind TypeDeclKind removed isThis typesOnlyL isSignature erase eraseL
  eraseParams At Invalid)
open SvelteStatic.Pkg00Front14 (Imported Stm TStm Source TSource Acceptable unmarked)

/-- The syntax of ECMAScript with TypeScript. The constructors with the name of one of `J` are that node, with the types and
  modifiers that TypeScript adds to it: `tys` are the type arguments, type parameters, annotations and heritage clauses of a node.
  A function has the `FnInfo` of the function without types. The last nine are TypeScript only, as in `Ts`: a binding or parameter with
  an annotation or marker, a wrapper of an expression, a decorated node, a parameter property, and the declarations without a value
  or that are not erasable, whose content is kept as `Ts`, because no evaluation reads it. -/
inductive TJ where
  | ident (n : String) (sp : Span)
  | lit (l : JsLiteral) (sp : Span)
  | this (sp : Span)
  | newTarget (sp : Span)
  | template (quasis : List Quasi) (exprs : List TJ) (sp : Span)
  | tagged (tag : TJ) (quasis : List Quasi) (exprs : List TJ) (tys : List Ty) (tsp sp : Span)
  | array (elems : List TJ) (sp : Span)
  | hole (sp : Span)
  | spread (e : TJ) (sp : Span)
  | object (props : List TJ) (sp : Span)
  | prop (kind : PropKind) (key : Key) (keyExpr : List TJ) (value : TJ) (anon : Bool) (sp : Span)
  | func (fi : FnInfo) (params : List TJ) (body : List TJ) (tys : List Ty) (sp : Span)
  | cls (decl : Bool) (isAbstract : Bool) (id : Option Ident) (inferred : String) (super : List TJ) (members : List TJ)
      (tys : List Ty) (sp : Span)
  | field (static : Bool) (key : Key) (keyExpr : List TJ) (value : List TJ) (anon : Bool) (mods : Mods) (accessor : Bool)
      (tys : List Ty) (sp : Span)
  | method (kind : MethodKind) (static : Bool) (key : Key) (keyExpr : List TJ) (fn : TJ) (mods : Mods) (sp : Span)
  | staticBlock (body : List TJ) (sp : Span)
  | unary (op : String) (e : TJ) (sp : Span)
  | update (inc : Bool) (pre : Bool) (t : TJ) (sp : Span)
  | binary (op : String) (a b : TJ) (sp : Span)
  | logical (op : LogOp) (a b : TJ) (sp : Span)
  | privIn (n : String) (e : TJ) (nsp : Span) (sp : Span)
  | assign (op : AsgOp) (t v : TJ) (sp : Span)
  | cond (c a b : TJ) (sp : Span)
  | call (f : TJ) (args : List TJ) (opt : Bool) (tys : List Ty) (sp : Span)
  | new (f : TJ) (args : List TJ) (tys : List Ty) (sp : Span)
  | superCall (args : List TJ) (ssp : Span) (sp : Span)
  | member (o : TJ) (key : Key) (keyExpr : List TJ) (opt : Bool) (sp : Span)
  | superMember (key : Key) (keyExpr : List TJ) (ssp : Span) (sp : Span)
  | chain (e : TJ) (sp : Span)
  | seq (es : List TJ) (sp : Span)
  | yield (delegate : Bool) (e : List TJ) (sp : Span)
  | await (e : TJ) (sp : Span)
  | importCall (args : List TJ) (sp : Span)
  | importMeta (sp : Span)
  | objPat (ps : List TJ) (sp : Span)
  | arrPat (es : List TJ) (sp : Span)
  | patProp (key : Key) (keyExpr : List TJ) (t : TJ) (sp : Span)
  | defVal (t v : TJ) (sp : Span)
  | rest (t : TJ) (sp : Span)
  | expr (e : TJ) (sp : Span)
  | varDecl (kind : VarKind) (ds : List TJ) (sp : Span)
  | declarator (kind : VarKind) (t : TJ) (init : List TJ) (sp : Span)
  | block (body : List TJ) (sp : Span)
  | ifS (c a : TJ) (b : List TJ) (sp : Span)
  | forS (init test update : List TJ) (body : TJ) (sp : Span)
  | forIn (head : Option HeadDecl) (l r body : TJ) (sp : Span)
  | forOf (await : Bool) (head : Option HeadDecl) (l r body : TJ) (sp : Span)
  | whileS (c body : TJ) (sp : Span)
  | doWhile (body c : TJ) (sp : Span)
  | ret (e : List TJ) (sp : Span)
  | brk (label : Option String) (sp : Span)
  | cont (label : Option String) (sp : Span)
  | throw (e : TJ) (sp : Span)
  | tryS (body : List TJ) (bsp : Span) (caught : Bool) (param handler : List TJ) (csp : Span) (hasFinal : Bool)
      (final : List TJ) (fsp : Span) (sp : Span)
  | switch (d : TJ) (cases : List TJ) (sp : Span)
  | case (test : List TJ) (body : List TJ) (sp : Span)
  | labeled (l : String) (body : TJ) (sp : Span)
  | empty (sp : Span)
  | debugger (sp : Span)
  | typed (t : TJ) (mods : Mods) (tys : List Ty) (sp : Span)
  | wrap (kind : WrapKind) (e : TJ) (tys : List Ty) (sp : Span)
  | decorated (ds : List Ts) (t : TJ) (sp : Span)
  | paramProp (mods : Mods) (t : TJ) (sp : Span)
  | typeDecl (kind : TypeDeclKind) (name : String) (tys : List Ty) (sp : Span)
  | declared (decl : Ts) (sp : Span)
  | signature (params : List Ts) (tys : List Ty) (sp : Span)
  | enum (name : Ident) (inits : List Ts) (sp : Span)
  | ns (declare_ : Bool) (body : List Ts) (sp : Span)
deriving Inhabited

/-! ## Which nodes are removed as a whole -/

def TJ.isSig : TJ → Bool
  | .signature _ _ _ => true
  | _ => false

/-- Whether a statement or class member is removed as a whole (ts.erase.declarations, ts.erase.annotations). -/
def TJ.gone : TJ → Bool
  | .typeDecl _ _ _ _ | .declared _ _ | .signature _ _ _ => true
  | .ns d b _ => d || typesOnlyL b
  | .field _ _ _ _ _ m _ _ _ => m.declare_ || m.abstract_
  | .method _ _ _ _ f m _ => m.abstract_ || f.isSig
  | .decorated _ t _ => t.gone
  | _ => false

/-- Whether a parameter is a `this` parameter (ts.erase.annotations). -/
def TJ.isThis : TJ → Bool
  | .ident n _ => n == "this"
  | .typed t _ _ _ => t.isThis
  | _ => false

/-- Whether an element of an array is an elision. -/
def TJ.isElision : TJ → Bool
  | .hole _ => true
  | .typed t _ _ _ | .wrap _ t _ _ | .decorated _ t _ | .paramProp _ t _ => t.isElision
  | _ => false

/-! ## The removal -/

mutual

/-- **The removal of the TypeScript syntax** (sec-typescript-erasure) from a whole tree. Everything that ECMAScript has is
  kept: operators, keys, labels, `async`, generators, elisions. A removed node that is in no list, such as the body of an `if`, is an
  empty statement. -/
def strip : TJ → J
  | .ident n sp => .ident n sp
  | .lit l sp => .lit l sp
  | .this sp => .this sp
  | .newTarget sp => .newTarget sp
  | .template qs es sp => .template qs (stripL es) sp
  | .tagged t qs es _ tsp sp => .tagged (strip t) qs (stripL es) tsp sp
  | .array es sp => .array (stripL es) sp
  | .hole sp => .hole sp
  | .spread e sp => .spread (strip e) sp
  | .object ps sp => .object (stripL ps) sp
  | .prop k key ke v a sp => .prop k key (stripL ke) (strip v) a sp
  | .func fi ps b _ sp => .func fi (stripP ps) (stripL b) sp
  | .cls d _ i inf s ms _ sp => .cls d i inf (stripL s) (stripL ms) sp
  | .field s k ke v a _ _ _ sp => .field s k (stripL ke) (stripL v) a sp
  | .method k s key ke f _ sp => .method k s key (stripL ke) (strip f) sp
  | .staticBlock b sp => .staticBlock (stripL b) sp
  | .unary o e sp => .unary o (strip e) sp
  | .update i p t sp => .update i p (strip t) sp
  | .binary o a b sp => .binary o (strip a) (strip b) sp
  | .logical o a b sp => .logical o (strip a) (strip b) sp
  | .privIn n e nsp sp => .privIn n (strip e) nsp sp
  | .assign o t v sp => .assign o false (strip t) (strip v) sp
  | .cond c a b sp => .cond (strip c) (strip a) (strip b) sp
  | .call f as o _ sp => .call (strip f) (stripL as) o sp
  | .new f as _ sp => .new (strip f) (stripL as) sp
  | .superCall as ssp sp => .superCall (stripL as) ssp sp
  | .member o k ke opt sp => .member (strip o) k (stripL ke) opt sp
  | .superMember k ke ssp sp => .superMember k (stripL ke) ssp sp
  | .chain e sp => .chain (strip e) sp
  | .seq es sp => .seq (stripL es) sp
  | .yield d e sp => .yield d (stripL e) sp
  | .await e sp => .await (strip e) sp
  | .importCall as sp => .importCall (stripL as) sp
  | .importMeta sp => .importMeta sp
  | .objPat ps sp => .objPat (stripL ps) sp
  | .arrPat es sp => .arrPat (stripL es) sp
  | .patProp k ke t sp => .patProp k (stripL ke) (strip t) sp
  | .defVal t v sp => .defVal (strip t) (strip v) sp
  | .rest t sp => .rest (strip t) sp
  | .expr e sp => .expr (strip e) sp
  | .varDecl k ds sp => .varDecl k (stripL ds) sp
  | .declarator k t i sp => .declarator k (strip t) (stripL i) sp
  | .block b sp => .block (stripL b) sp
  | .ifS c a b sp => .ifS (strip c) (strip a) (stripL b) sp
  | .forS i t u b sp => .forS (stripL i) (stripL t) (stripL u) (strip b) sp
  | .forIn h l r b sp => .forIn h (strip l) (strip r) (strip b) sp
  | .forOf a h l r b sp => .forOf a h (strip l) (strip r) (strip b) sp
  | .whileS c b sp => .whileS (strip c) (strip b) sp
  | .doWhile b c sp => .doWhile (strip b) (strip c) sp
  | .ret e sp => .ret (stripL e) sp
  | .brk l sp => .brk l sp
  | .cont l sp => .cont l sp
  | .throw e sp => .throw (strip e) sp
  | .tryS b bsp c p h csp hf f fsp sp => .tryS (stripL b) bsp c (stripL p) (stripL h) csp hf (stripL f) fsp sp
  | .switch d cs sp => .switch (strip d) (stripL cs) sp
  | .case t b sp => .case (stripL t) (stripL b) sp
  | .labeled l b sp => .labeled l (strip b) sp
  | .empty sp => .empty sp
  | .debugger sp => .debugger sp
  | .typed t _ _ _ => strip t
  | .wrap _ e _ _ => strip e
  | .decorated _ t _ => strip t
  | .paramProp _ t _ => strip t
  | .typeDecl _ _ _ sp => .empty sp
  | .declared _ sp => .empty sp
  | .signature _ _ sp => .empty sp
  | .enum _ _ sp => .empty sp
  | .ns _ _ sp => .empty sp

/-- The nodes of a list that are not removed. -/
def stripL : List TJ → List J
  | [] => []
  | t :: ts => if t.gone then stripL ts else strip t :: stripL ts

/-- The parameters without a `this` parameter. -/
def stripP : List TJ → List J
  | [] => []
  | t :: ts => if t.isThis || t.gone then stripL ts else strip t :: stripL ts

end

/-! ## The tree that the static rules read -/

/-- The parts of a template. -/
def quasisTs (qs : List Quasi) : List Ts := qs.map fun q => .leaf "TemplateElement" q.sp

/-- The left side of a `for`-`in` or `for`-`of` statement. -/
def headTs (h : Option HeadDecl) (l : Ts) : Ts :=
  match h with
  | none => l
  | some d => .varDecl d.kind [.declarator l [] d.dsp] d.sp

/-- The child `x` of a node that has a fixed number of children: `Ts.node` has one list for all of them, from which
  `erase` drops a removed node; here it stays, as an empty statement. No text has a removed expression. -/
def single (t : TJ) (x : Ts) : Ts := if t.gone then .wrap .as_ x [] x.span else x

mutual

/-- The tree of `Ts` for a tree of `TJ`. -/
def toTs : TJ → Ts
  | .ident n sp => .ident n sp
  | .lit l sp => .lit l sp
  | .this sp => .leaf "ThisExpression" sp
  | .newTarget sp => .leaf "MetaProperty" sp
  | .template qs es sp => .node "TemplateLiteral" (toTsL es ++ quasisTs qs) [] sp
  | .tagged t qs es tys tsp sp => .node "TaggedTemplateExpression"
      [single t (toTs t), .node "TemplateLiteral" (toTsL es ++ quasisTs qs) [] tsp] tys sp
  | .array es sp => .node "ArrayExpression" (toTsE es) [] sp
  | .hole sp => .leaf "Elision" sp
  | .spread e sp => .rest (toTs e) sp
  | .object ps sp => .node "ObjectExpression" (toTsL ps) [] sp
  | .prop _ _ ke v _ sp => .property (toTsL ke) (toTs v) sp
  | .func fi ps b tys sp => .func fi.kind fi.id.toList (toTsL ps) (toTsL b) fi.exprBody tys sp
  | .cls d ab i _ s ms tys sp => .cls d ab i.toList (toTsL s) (toTsL ms) tys sp
  | .field s k ke v _ m ac tys sp => .field s k (toTsL ke) (toTsL v) m ac tys sp
  | .method k s key ke f m sp => .method k s key (toTsL ke) (toTs f) m sp
  | .staticBlock b sp => .staticBlock (toTsL b) sp
  | .unary _ e sp => .node "UnaryExpression" [single e (toTs e)] [] sp
  | .update _ _ t sp => .update (toTs t) sp
  | .binary _ a b sp => .node "BinaryExpression" [single a (toTs a), single b (toTs b)] [] sp
  | .logical _ a b sp => .node "LogicalExpression" [single a (toTs a), single b (toTs b)] [] sp
  | .privIn _ e nsp sp => .node "BinaryExpression" [.leaf "PrivateIdentifier" nsp, single e (toTs e)] [] sp
  | .assign o t v sp => .assign (asgText o) (toTs t) (toTs v) sp
  | .cond c a b sp => .node "ConditionalExpression"
      [single c (toTs c), single a (toTs a), single b (toTs b)] [] sp
  | .call f as o tys sp => .call (toTs f) (toTsL as) o tys sp
  | .new f as tys sp => .new (toTs f) (toTsL as) tys sp
  | .superCall as ssp sp => .call (.leaf "Super" ssp) (toTsL as) false [] sp
  | .member o k ke _ sp => .member (toTs o) (toTsL ke) k sp
  | .superMember k ke ssp sp => .member (.leaf "Super" ssp) (toTsL ke) k sp
  | .chain e sp => .node "ChainExpression" [single e (toTs e)] [] sp
  | .seq es sp => .node "SequenceExpression" (toTsL es) [] sp
  | .yield _ e sp => .node "YieldExpression" (toTsL e) [] sp
  | .await e sp => .await (toTs e) sp
  | .importCall as sp => .node "ImportExpression" (toTsL as) [] sp
  | .importMeta sp => .leaf "MetaProperty" sp
  | .objPat ps sp => .objectPat (toTsL ps) sp
  | .arrPat es sp => .arrayPat (toTsE es) sp
  | .patProp _ ke t sp => .property (toTsL ke) (toTs t) sp
  | .defVal t v sp => .defaultVal (toTs t) (toTs v) sp
  | .rest t sp => .rest (toTs t) sp
  | .expr e sp => .node "ExpressionStatement" [single e (toTs e)] [] sp
  | .varDecl k ds sp => .varDecl k (toTsL ds) sp
  | .declarator _ t i sp => .declarator (toTs t) (toTsL i) sp
  | .block b sp => .block (toTsL b) sp
  | .ifS c a b sp => .node "IfStatement" (single c (toTs c) :: single a (toTs a) :: toTsL b) [] sp
  | .forS i t u b sp => .forStmt (toTsL i ++ toTsL t ++ toTsL u) (toTs b) sp
  | .forIn h l r b sp => .forInOf false (headTs h (toTs l)) (toTs r) (toTs b) sp
  | .forOf a h l r b sp => .forInOf a (headTs h (toTs l)) (toTs r) (toTs b) sp
  | .whileS c b sp => .node "WhileStatement" [single c (toTs c), single b (toTs b)] [] sp
  | .doWhile b c sp => .node "DoWhileStatement" [single b (toTs b), single c (toTs c)] [] sp
  | .ret e sp => .node "ReturnStatement" (toTsL e) [] sp
  | .brk _ sp => .leaf "BreakStatement" sp
  | .cont _ sp => .leaf "ContinueStatement" sp
  | .throw e sp => .node "ThrowStatement" [single e (toTs e)] [] sp
  | .tryS b bsp c p h csp hf f fsp sp => .node "TryStatement"
      (.block (toTsL b) bsp :: ((if c then [.catchClause (toTsL p) (toTsL h) csp] else []) ++
        (if hf then [.block (toTsL f) fsp] else []))) [] sp
  | .switch d cs sp => .switchStmt (toTs d) (toTsL cs) sp
  | .case t b sp => .node "SwitchCase" (toTsL t ++ toTsL b) [] sp
  | .labeled l b sp => if l = "$" then .block [.labeled true (toTs b) sp] sp else .labeled false (toTs b) sp
  | .empty sp => .leaf "EmptyStatement" sp
  | .debugger sp => .leaf "DebuggerStatement" sp
  | .typed t m tys sp => .typed (toTs t) m tys sp
  | .wrap k e tys sp => .wrap k (toTs e) tys sp
  | .decorated ds t sp => .decorated ds (toTs t) sp
  | .paramProp m t sp => .paramProp m (toTs t) sp
  | .typeDecl k n tys sp => .typeDecl k n tys sp
  | .declared d sp => .declared d sp
  | .signature ps tys sp => .signature ps tys sp
  | .enum n is sp => .enum n is sp
  | .ns d b sp => .ns d b sp

def toTsL : List TJ → List Ts
  | [] => []
  | t :: ts => toTs t :: toTsL ts

/-- The elements of an array literal or pattern: an elision has no node. -/
def toTsE : List TJ → List Ts
  | [] => []
  | t :: ts => if t.isElision then toTsE ts else toTs t :: toTsE ts

end

/-! ## The two erasures agree -/

theorem isSig_toTs (t : TJ) : isSignature (toTs t) = t.isSig := by
  cases t
  case labeled l b sp => simp only [toTs, TJ.isSig]; by_cases h : l = "$" <;> simp [h, isSignature]
  all_goals rfl

theorem removed_toTs : ∀ t : TJ, removed (toTs t) = t.gone
  | .decorated ds t sp => by simp only [toTs, removed, TJ.gone, removed_toTs t]
  | .method .. => by simp only [toTs, removed, TJ.gone, isSig_toTs]
  | .labeled l b sp => by simp only [toTs, TJ.gone]; split <;> rfl
  | .ident .. => rfl
  | .lit .. => rfl
  | .this .. => rfl
  | .newTarget .. => rfl
  | .template .. => rfl
  | .tagged .. => rfl
  | .array .. => rfl
  | .hole .. => rfl
  | .spread .. => rfl
  | .object .. => rfl
  | .prop .. => rfl
  | .func .. => rfl
  | .cls .. => rfl
  | .field .. => rfl
  | .staticBlock .. => rfl
  | .unary .. => rfl
  | .update .. => rfl
  | .binary .. => rfl
  | .logical .. => rfl
  | .privIn .. => rfl
  | .assign .. => rfl
  | .cond .. => rfl
  | .call .. => rfl
  | .new .. => rfl
  | .superCall .. => rfl
  | .member .. => rfl
  | .superMember .. => rfl
  | .chain .. => rfl
  | .seq .. => rfl
  | .yield .. => rfl
  | .await .. => rfl
  | .importCall .. => rfl
  | .importMeta .. => rfl
  | .objPat .. => rfl
  | .arrPat .. => rfl
  | .patProp .. => rfl
  | .defVal .. => rfl
  | .rest .. => rfl
  | .expr .. => rfl
  | .varDecl .. => rfl
  | .declarator .. => rfl
  | .block .. => rfl
  | .ifS .. => rfl
  | .forS .. => rfl
  | .forIn .. => rfl
  | .forOf .. => rfl
  | .whileS .. => rfl
  | .doWhile .. => rfl
  | .ret .. => rfl
  | .brk .. => rfl
  | .cont .. => rfl
  | .throw .. => rfl
  | .tryS .. => rfl
  | .switch .. => rfl
  | .case .. => rfl
  | .empty .. => rfl
  | .debugger .. => rfl
  | .typed .. => rfl
  | .wrap .. => rfl
  | .paramProp .. => rfl
  | .typeDecl .. => rfl
  | .declared .. => rfl
  | .signature .. => rfl
  | .enum .. => rfl
  | .ns .. => rfl

theorem isThis_toTs : ∀ t : TJ, isThis (toTs t) = t.isThis
  | .typed t m tys sp => by simp only [toTs, isThis, TJ.isThis, isThis_toTs t]
  | .labeled l b sp => by simp only [toTs, TJ.isThis]; split <;> rfl
  | .ident .. => rfl
  | .lit .. => rfl
  | .this .. => rfl
  | .newTarget .. => rfl
  | .template .. => rfl
  | .tagged .. => rfl
  | .array .. => rfl
  | .hole .. => rfl
  | .spread .. => rfl
  | .object .. => rfl
  | .prop .. => rfl
  | .func .. => rfl
  | .cls .. => rfl
  | .field .. => rfl
  | .method .. => rfl
  | .staticBlock .. => rfl
  | .unary .. => rfl
  | .update .. => rfl
  | .binary .. => rfl
  | .logical .. => rfl
  | .privIn .. => rfl
  | .assign .. => rfl
  | .cond .. => rfl
  | .call .. => rfl
  | .new .. => rfl
  | .superCall .. => rfl
  | .member .. => rfl
  | .superMember .. => rfl
  | .chain .. => rfl
  | .seq .. => rfl
  | .yield .. => rfl
  | .await .. => rfl
  | .importCall .. => rfl
  | .importMeta .. => rfl
  | .objPat .. => rfl
  | .arrPat .. => rfl
  | .patProp .. => rfl
  | .defVal .. => rfl
  | .rest .. => rfl
  | .expr .. => rfl
  | .varDecl .. => rfl
  | .declarator .. => rfl
  | .block .. => rfl
  | .ifS .. => rfl
  | .forS .. => rfl
  | .forIn .. => rfl
  | .forOf .. => rfl
  | .whileS .. => rfl
  | .doWhile .. => rfl
  | .ret .. => rfl
  | .brk .. => rfl
  | .cont .. => rfl
  | .throw .. => rfl
  | .tryS .. => rfl
  | .switch .. => rfl
  | .case .. => rfl
  | .empty .. => rfl
  | .debugger .. => rfl
  | .wrap .. => rfl
  | .decorated .. => rfl
  | .paramProp .. => rfl
  | .typeDecl .. => rfl
  | .declared .. => rfl
  | .signature .. => rfl
  | .enum .. => rfl
  | .ns .. => rfl

/-- An elision stays one, and is not removed. -/
theorem elision_strip : ∀ t : TJ, isHole (strip t) = t.isElision
  | .typed t _ _ _ => by simp only [strip, TJ.isElision, elision_strip t]
  | .wrap _ t _ _ => by simp only [strip, TJ.isElision, elision_strip t]
  | .decorated _ t _ => by simp only [strip, TJ.isElision, elision_strip t]
  | .paramProp _ t _ => by simp only [strip, TJ.isElision, elision_strip t]
  | .ident .. => rfl
  | .lit .. => rfl
  | .this .. => rfl
  | .newTarget .. => rfl
  | .template .. => rfl
  | .tagged .. => rfl
  | .array .. => rfl
  | .hole .. => rfl
  | .spread .. => rfl
  | .object .. => rfl
  | .prop .. => rfl
  | .func .. => rfl
  | .cls .. => rfl
  | .field .. => rfl
  | .method .. => rfl
  | .staticBlock .. => rfl
  | .unary .. => rfl
  | .update .. => rfl
  | .binary .. => rfl
  | .logical .. => rfl
  | .privIn .. => rfl
  | .assign .. => rfl
  | .cond .. => rfl
  | .call .. => rfl
  | .new .. => rfl
  | .superCall .. => rfl
  | .member .. => rfl
  | .superMember .. => rfl
  | .chain .. => rfl
  | .seq .. => rfl
  | .yield .. => rfl
  | .await .. => rfl
  | .importCall .. => rfl
  | .importMeta .. => rfl
  | .objPat .. => rfl
  | .arrPat .. => rfl
  | .patProp .. => rfl
  | .defVal .. => rfl
  | .rest .. => rfl
  | .expr .. => rfl
  | .varDecl .. => rfl
  | .declarator .. => rfl
  | .block .. => rfl
  | .ifS .. => rfl
  | .forS .. => rfl
  | .forIn .. => rfl
  | .forOf .. => rfl
  | .whileS .. => rfl
  | .doWhile .. => rfl
  | .ret .. => rfl
  | .brk .. => rfl
  | .cont .. => rfl
  | .throw .. => rfl
  | .tryS .. => rfl
  | .switch .. => rfl
  | .case .. => rfl
  | .labeled .. => rfl
  | .empty .. => rfl
  | .debugger .. => rfl
  | .typeDecl .. => rfl
  | .declared .. => rfl
  | .signature .. => rfl
  | .enum .. => rfl
  | .ns .. => rfl

theorem elision_gone : ∀ t : TJ, t.isElision = true → t.gone = false
  | .decorated _ t _ => by simp only [TJ.isElision, TJ.gone]; exact elision_gone t
  | .ident .. => by simp [TJ.isElision, TJ.gone]
  | .lit .. => by simp [TJ.isElision, TJ.gone]
  | .this .. => by simp [TJ.isElision, TJ.gone]
  | .newTarget .. => by simp [TJ.isElision, TJ.gone]
  | .template .. => by simp [TJ.isElision, TJ.gone]
  | .tagged .. => by simp [TJ.isElision, TJ.gone]
  | .array .. => by simp [TJ.isElision, TJ.gone]
  | .hole .. => by simp [TJ.isElision, TJ.gone]
  | .spread .. => by simp [TJ.isElision, TJ.gone]
  | .object .. => by simp [TJ.isElision, TJ.gone]
  | .prop .. => by simp [TJ.isElision, TJ.gone]
  | .func .. => by simp [TJ.isElision, TJ.gone]
  | .cls .. => by simp [TJ.isElision, TJ.gone]
  | .field .. => by simp [TJ.isElision, TJ.gone]
  | .method .. => by simp [TJ.isElision, TJ.gone]
  | .staticBlock .. => by simp [TJ.isElision, TJ.gone]
  | .unary .. => by simp [TJ.isElision, TJ.gone]
  | .update .. => by simp [TJ.isElision, TJ.gone]
  | .binary .. => by simp [TJ.isElision, TJ.gone]
  | .logical .. => by simp [TJ.isElision, TJ.gone]
  | .privIn .. => by simp [TJ.isElision, TJ.gone]
  | .assign .. => by simp [TJ.isElision, TJ.gone]
  | .cond .. => by simp [TJ.isElision, TJ.gone]
  | .call .. => by simp [TJ.isElision, TJ.gone]
  | .new .. => by simp [TJ.isElision, TJ.gone]
  | .superCall .. => by simp [TJ.isElision, TJ.gone]
  | .member .. => by simp [TJ.isElision, TJ.gone]
  | .superMember .. => by simp [TJ.isElision, TJ.gone]
  | .chain .. => by simp [TJ.isElision, TJ.gone]
  | .seq .. => by simp [TJ.isElision, TJ.gone]
  | .yield .. => by simp [TJ.isElision, TJ.gone]
  | .await .. => by simp [TJ.isElision, TJ.gone]
  | .importCall .. => by simp [TJ.isElision, TJ.gone]
  | .importMeta .. => by simp [TJ.isElision, TJ.gone]
  | .objPat .. => by simp [TJ.isElision, TJ.gone]
  | .arrPat .. => by simp [TJ.isElision, TJ.gone]
  | .patProp .. => by simp [TJ.isElision, TJ.gone]
  | .defVal .. => by simp [TJ.isElision, TJ.gone]
  | .rest .. => by simp [TJ.isElision, TJ.gone]
  | .expr .. => by simp [TJ.isElision, TJ.gone]
  | .varDecl .. => by simp [TJ.isElision, TJ.gone]
  | .declarator .. => by simp [TJ.isElision, TJ.gone]
  | .block .. => by simp [TJ.isElision, TJ.gone]
  | .ifS .. => by simp [TJ.isElision, TJ.gone]
  | .forS .. => by simp [TJ.isElision, TJ.gone]
  | .forIn .. => by simp [TJ.isElision, TJ.gone]
  | .forOf .. => by simp [TJ.isElision, TJ.gone]
  | .whileS .. => by simp [TJ.isElision, TJ.gone]
  | .doWhile .. => by simp [TJ.isElision, TJ.gone]
  | .ret .. => by simp [TJ.isElision, TJ.gone]
  | .brk .. => by simp [TJ.isElision, TJ.gone]
  | .cont .. => by simp [TJ.isElision, TJ.gone]
  | .throw .. => by simp [TJ.isElision, TJ.gone]
  | .tryS .. => by simp [TJ.isElision, TJ.gone]
  | .switch .. => by simp [TJ.isElision, TJ.gone]
  | .case .. => by simp [TJ.isElision, TJ.gone]
  | .labeled .. => by simp [TJ.isElision, TJ.gone]
  | .empty .. => by simp [TJ.isElision, TJ.gone]
  | .debugger .. => by simp [TJ.isElision, TJ.gone]
  | .typed .. => by simp [TJ.isElision, TJ.gone]
  | .wrap .. => by simp [TJ.isElision, TJ.gone]
  | .paramProp .. => by simp [TJ.isElision, TJ.gone]
  | .typeDecl .. => by simp [TJ.isElision, TJ.gone]
  | .declared .. => by simp [TJ.isElision, TJ.gone]
  | .signature .. => by simp [TJ.isElision, TJ.gone]
  | .enum .. => by simp [TJ.isElision, TJ.gone]
  | .ns .. => by simp [TJ.isElision, TJ.gone]

theorem removed_single (t : TJ) : removed (single t (toTs t)) = false := by
  unfold single
  split
  · rfl
  · rename_i h; rw [removed_toTs]; simpa using h

theorem erase_single (t : TJ) (x : Ts) : erase (single t x) = erase x := by
  unfold single; split <;> simp only [erase]

theorem eraseL_append (a b : List Ts) : eraseL (a ++ b) = eraseL a ++ eraseL b := by
  simp only [SvelteStatic.Pkg03Scoping09.eraseL_eq, List.filter_append, List.map_append]

theorem eraseL_quasis (qs : List Quasi) :
    eraseL (quasisTs qs) = qs.map fun q => .leaf "TemplateElement" q.sp := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [quasisTs, List.map_cons, eraseL, removed, Bool.false_eq_true, ite_false, erase] at *; rw [ih]

theorem erase_head (h : Option HeadDecl) (l : Ts) : erase (headTs h l) = headEs h (erase l) := by
  cases h <;> simp [headTs, headEs, erase, eraseL, removed]

theorem toEsE_cons (e : J) (es : List J) : toEsE (e :: es) = if isHole e then toEsE es else toEs e :: toEsE es := by
  cases e <;> simp [toEsE, isHole]

set_option linter.unusedSimpArgs false

mutual

/-- **The removal keeps what the static rules read**: the tree without types, read by the static rules, is the erasure
  (package 03-scoping-09) of the tree with types, read by them. -/
theorem strip_toEs : ∀ t : TJ, toEs (strip t) = erase (toTs t) := by
  intro t
  cases t
  case labeled l b sp =>
    simp only [strip, toEs, toTs, strip_toEs b]
    split <;> simp only [erase, eraseL, removed, Bool.false_eq_true, ite_false]
  case tryS b bsp c p h csp hf f fsp sp =>
    cases c <;> cases hf <;> simp only [strip, toEs, toTs, erase, eraseL, removed, Bool.false_eq_true, ite_false, ite_true,
      List.nil_append, List.append_nil, List.cons_append, stripL_toEs b, stripL_toEs p, stripL_toEs h, stripL_toEs f]
  case ident n sp => simp only [strip, toEs, toTs, erase]
  case lit l sp => simp only [strip, toEs, toTs, erase]
  case this sp => simp only [strip, toEs, toTs, erase]
  case newTarget sp => simp only [strip, toEs, toTs, erase]
  case template qs es sp => simp only [strip, toEs, toTs, erase, eraseL_append, eraseL_quasis, eraseL, removed, Bool.false_eq_true, ite_false, stripL_toEs es]
  case tagged t qs es tys tsp sp => simp only [strip, toEs, toTs, erase, removed_single, erase_single, eraseL_append, eraseL_quasis, eraseL, removed, Bool.false_eq_true, ite_false, strip_toEs t, stripL_toEs es]
  case array es sp => simp only [strip, toEs, toTs, erase, eraseL, removed, Bool.false_eq_true, ite_false, stripE_toEs es]
  case hole sp => simp only [strip, toEs, toTs, erase]
  case spread e sp => simp only [strip, toEs, toTs, erase, strip_toEs e]
  case object ps sp => simp only [strip, toEs, toTs, erase, eraseL, removed, Bool.false_eq_true, ite_false, stripL_toEs ps]
  case prop k key ke v a sp => simp only [strip, toEs, toTs, erase, stripL_toEs ke, strip_toEs v]
  case func fi ps b tys sp => simp only [strip, toEs, toTs, erase, stripP_toEs ps, stripL_toEs b]
  case cls d ab i inf s ms tys sp => simp only [strip, toEs, toTs, erase, stripL_toEs s, stripL_toEs ms]
  case field s k ke v a m ac tys sp => simp only [strip, toEs, toTs, erase, stripL_toEs ke, stripL_toEs v]
  case method k s key ke f m sp => simp only [strip, toEs, toTs, erase, stripL_toEs ke, strip_toEs f]
  case staticBlock b sp => simp only [strip, toEs, toTs, erase, stripL_toEs b]
  case unary o e sp => simp only [strip, toEs, toTs, erase, removed_single, erase_single, eraseL, removed, Bool.false_eq_true, ite_false, strip_toEs e]
  case update i p t sp => simp only [strip, toEs, toTs, erase, strip_toEs t]
  case binary o a b sp => simp only [strip, toEs, toTs, erase, removed_single, erase_single, eraseL, removed, Bool.false_eq_true, ite_false, strip_toEs a, strip_toEs b]
  case logical o a b sp => simp only [strip, toEs, toTs, erase, removed_single, erase_single, eraseL, removed, Bool.false_eq_true, ite_false, strip_toEs a, strip_toEs b]
  case privIn n e nsp sp => simp only [strip, toEs, toTs, erase, removed_single, erase_single, eraseL, removed, Bool.false_eq_true, ite_false, strip_toEs e]
  case assign o t v sp => simp only [strip, toEs, toTs, erase, strip_toEs t, strip_toEs v]
  case cond c a b sp => simp only [strip, toEs, toTs, erase, removed_single, erase_single, eraseL, removed, Bool.false_eq_true, ite_false, strip_toEs c, strip_toEs a, strip_toEs b]
  case call f as o tys sp => simp only [strip, toEs, toTs, erase, strip_toEs f, stripL_toEs as]
  case new f as tys sp => simp only [strip, toEs, toTs, erase, strip_toEs f, stripL_toEs as]
  case superCall as ssp sp => simp only [strip, toEs, toTs, erase, eraseL, removed, Bool.false_eq_true, ite_false, stripL_toEs as]
  case member o k ke opt sp => simp only [strip, toEs, toTs, erase, strip_toEs o, stripL_toEs ke]
  case superMember k ke ssp sp => simp only [strip, toEs, toTs, erase, stripL_toEs ke]
  case chain e sp => simp only [strip, toEs, toTs, erase, removed_single, erase_single, eraseL, removed, Bool.false_eq_true, ite_false, strip_toEs e]
  case seq es sp => simp only [strip, toEs, toTs, erase, eraseL, removed, Bool.false_eq_true, ite_false, stripL_toEs es]
  case yield d e sp => simp only [strip, toEs, toTs, erase, eraseL, removed, Bool.false_eq_true, ite_false, stripL_toEs e]
  case await e sp => simp only [strip, toEs, toTs, erase, strip_toEs e]
  case importCall as sp => simp only [strip, toEs, toTs, erase, eraseL, removed, Bool.false_eq_true, ite_false, stripL_toEs as]
  case importMeta sp => simp only [strip, toEs, toTs, erase]
  case objPat ps sp => simp only [strip, toEs, toTs, erase, stripL_toEs ps]
  case arrPat es sp => simp only [strip, toEs, toTs, erase, stripE_toEs es]
  case patProp k ke t sp => simp only [strip, toEs, toTs, erase, stripL_toEs ke, strip_toEs t]
  case defVal t v sp => simp only [strip, toEs, toTs, erase, strip_toEs t, strip_toEs v]
  case rest t sp => simp only [strip, toEs, toTs, erase, strip_toEs t]
  case expr e sp => simp only [strip, toEs, toTs, erase, removed_single, erase_single, eraseL, removed, Bool.false_eq_true, ite_false, strip_toEs e]
  case varDecl k ds sp => simp only [strip, toEs, toTs, erase, stripL_toEs ds]
  case declarator k t i sp => simp only [strip, toEs, toTs, erase, strip_toEs t, stripL_toEs i]
  case block b sp => simp only [strip, toEs, toTs, erase, stripL_toEs b]
  case ifS c a b sp => simp only [strip, toEs, toTs, erase, removed_single, erase_single, eraseL, removed, Bool.false_eq_true, ite_false, strip_toEs c, strip_toEs a, stripL_toEs b]
  case forS i t u b sp => simp only [strip, toEs, toTs, erase, eraseL_append, stripL_toEs i, stripL_toEs t, stripL_toEs u, strip_toEs b]
  case forIn h l r b sp => simp only [strip, toEs, toTs, erase, erase_head, strip_toEs l, strip_toEs r, strip_toEs b]
  case forOf a h l r b sp => simp only [strip, toEs, toTs, erase, erase_head, strip_toEs l, strip_toEs r, strip_toEs b]
  case whileS c b sp => simp only [strip, toEs, toTs, erase, removed_single, erase_single, eraseL, removed, Bool.false_eq_true, ite_false, strip_toEs c, strip_toEs b]
  case doWhile b c sp => simp only [strip, toEs, toTs, erase, removed_single, erase_single, eraseL, removed, Bool.false_eq_true, ite_false, strip_toEs b, strip_toEs c]
  case ret e sp => simp only [strip, toEs, toTs, erase, eraseL, removed, Bool.false_eq_true, ite_false, stripL_toEs e]
  case brk l sp => simp only [strip, toEs, toTs, erase]
  case cont l sp => simp only [strip, toEs, toTs, erase]
  case throw e sp => simp only [strip, toEs, toTs, erase, removed_single, erase_single, eraseL, removed, Bool.false_eq_true, ite_false, strip_toEs e]
  case switch d cs sp => simp only [strip, toEs, toTs, erase, strip_toEs d, stripL_toEs cs]
  case case t b sp => simp only [strip, toEs, toTs, erase, eraseL_append, eraseL, removed, Bool.false_eq_true, ite_false, stripL_toEs t, stripL_toEs b]
  case empty sp => simp only [strip, toEs, toTs, erase]
  case debugger sp => simp only [strip, toEs, toTs, erase]
  case typed t m tys sp => simp only [strip, toEs, toTs, erase, strip_toEs t]
  case wrap k e tys sp => simp only [strip, toEs, toTs, erase, strip_toEs e]
  case decorated ds t sp => simp only [strip, toEs, toTs, erase, strip_toEs t]
  case paramProp m t sp => simp only [strip, toEs, toTs, erase, strip_toEs t]
  case typeDecl k n tys sp => simp only [strip, toEs, toTs, erase]
  case declared d sp => simp only [strip, toEs, toTs, erase]
  case signature ps tys sp => simp only [strip, toEs, toTs, erase]
  case enum n is sp => simp only [strip, toEs, toTs, erase]
  case ns d b sp => simp only [strip, toEs, toTs, erase]

theorem stripL_toEs : ∀ ts : List TJ, toEsL (stripL ts) = eraseL (toTsL ts)
  | [] => rfl
  | t :: ts => by
    simp only [stripL, toTsL, eraseL, removed_toTs]
    split
    · exact stripL_toEs ts
    · simp only [toEsL, strip_toEs t, stripL_toEs ts]

theorem stripP_toEs : ∀ ts : List TJ, toEsL (stripP ts) = eraseParams (toTsL ts)
  | [] => rfl
  | t :: ts => by
    simp only [stripP, toTsL, eraseParams, removed_toTs, isThis_toTs]
    split
    · exact stripL_toEs ts
    · simp only [toEsL, strip_toEs t, stripL_toEs ts]

theorem stripE_toEs : ∀ ts : List TJ, toEsE (stripL ts) = eraseL (toTsE ts)
  | [] => rfl
  | t :: ts => by
    cases he : t.isElision
    · simp only [stripL, toTsE, he, Bool.false_eq_true, ite_false, eraseL, removed_toTs]
      split
      · exact stripE_toEs ts
      · simp only [toEsE_cons, elision_strip, he, Bool.false_eq_true, ite_false, strip_toEs t, stripE_toEs ts]
    · simp only [stripL, toTsE, he, ite_true, elision_gone t he, Bool.false_eq_true, ite_false, toEsE_cons, elision_strip,
        stripE_toEs ts]

end

/-! ## Modules -/

/-- An item of a `.svelte.ts` module: `typeOnly` for `import type` and `export type`, and for each specifier whether it is
  marked `type` (ts.erase.imports). -/
structure TItem where
  typeOnly : Bool := false
  marks : List Bool := []
  stm : Stm TJ

/-- The item that the static rules read. -/
def TItem.toT (t : TItem) : TStm := ⟨t.typeOnly, t.marks, mapStm toTs t.stm⟩

/-- The item without types, and without the specifiers that are marked `type`. -/
def TItem.strip (t : TItem) : Stm J :=
  match t.stm with
  | .plain a => .plain (Pkg00Front21.strip a)
  | .exported a => .exported (Pkg00Front21.strip a)
  | .exportDefault a => .exportDefault (Pkg00Front21.strip a)
  | .importDecl src specs sp => .importDecl src (unmarked specs t.marks) sp
  | .exportList specs sp => .exportList (unmarked specs t.marks) sp
  | .exportFrom src specs sp => .exportFrom src (unmarked specs t.marks) sp
  | .exportStar src a sp => .exportStar src a sp

/-- A `.svelte.ts` module: its items with whole syntax trees and types; the other fields are those of `Mod`. -/
structure TMod where
  stms : List TItem
  span : Span
  side : SideTable := {}
  ignored : List Span := []
  attrs : List (Span × List (String × String)) := []
  quiet : List Span := []

/-- The module that the static rules read. -/
def TMod.source (t : TMod) : TSource := ⟨t.stms.map TItem.toT, t.span, t.side⟩

/-- **The module after removal of its erasable TypeScript syntax**; `none` if it has syntax of sec-typescript-early-errors. -/
def TMod.strip (t : TMod) : Option Mod :=
  if t.stms.any (·.toT.unerasable) then none
  else some ⟨(t.stms.filter (!·.toT.removed)).map TItem.strip, t.span, t.side, t.ignored, t.attrs, t.quiet⟩

/-- The compilation of a `.svelte.ts` module. -/
def TMod.compile (t : TMod) (co : SvelteStatic.OptValue) (f : List String) : Option Output :=
  t.strip.map fun m => m.compile co f

theorem item_strip (t : TItem) : mapStm toEs t.strip = t.toT.erase := by
  obtain ⟨to, ms, s⟩ := t
  cases s <;> simp only [TItem.strip, TItem.toT, TStm.erase, mapStm, strip_toEs]

/-- The module without types, read by the static rules, is the erasure of the module that they read. -/
theorem strip_source (t : TMod) : t.strip.map (·.source) = t.source.erase := by
  unfold TMod.strip TSource.erase
  have h : t.source.stms.any TStm.unerasable = t.stms.any (·.toT.unerasable) := by
    simp only [TMod.source, List.any_map]; rfl
  rw [h]
  split
  · rfl
  · simp only [Option.map_some, Mod.source, TMod.source, List.filter_map, List.map_map]
    congr 2
    exact List.map_congr_left fun x _ => item_strip x

/-- **[conformance.compiler.module]** for a Svelte module with TypeScript syntax (`.svelte.ts`): if it has no syntax of
  sec-typescript-early-errors, it has an ECMAScript module `m` after removal of its types; it is accepted if and only if no rule rejects
  `m`, and its output has the semantics that this document defines for `m`. -/
theorem ts_module_compiles (t : TMod) (co : SvelteStatic.OptValue) (f : List String)
    (h : ∀ st ∈ t.source.stms, ∀ a, st.tree = some a → ∀ x s, At x a → ¬ Invalid x s) :
    ∃ m, t.strip = some m ∧ t.source.erase = some m.source ∧
      ((∃ r ds, t.compile co f = some (.accepted r ds)) ↔ Acceptable m.source co) ∧
        ∀ r ds, t.compile co f = some (.accepted r ds) → ∀ (V : Type) [Dom V] (n : Nat),
          evMod (V := V) .js n r = evMod (m.info (optsOf co)) n m.record := by
  obtain ⟨s, h1, _, _⟩ := SvelteStatic.Pkg00Front14.ts_accepted (co := co) (f := f) h
  have h2 := strip_source t
  rw [h1] at h2
  cases hm : t.strip with
  | none => rw [hm] at h2; cases h2
  | some m =>
    rw [hm] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    subst h2
    have hc : t.compile co f = some (m.compile co f) := by simp only [TMod.compile, hm, Option.map_some]
    simp only [hc, Option.some.injEq]
    exact ⟨m, rfl, h1, module_compiles m co f⟩

/-- A module with syntax that is not erasable has no ECMAScript module. -/
theorem strip_none (t : TMod) : t.strip = none ↔
    ∃ st ∈ t.source.stms, ∃ a, st.tree = some a ∧ ∃ x s, At x a ∧ Invalid x s := by
  rw [← SvelteStatic.Pkg00Front14.erase_none, ← strip_source, Option.map_eq_none_iff]

end SvelteRender.Pkg00Front21
