/-
  Annex D.5 (SvelteStatic), package 03-scoping-09: the evaluation of programs with TypeScript syntax
  (ts.erase.expressions, and the instances of ts.erase.annotations and ts.erase.declarations).

  `evalW view prog` is an evaluator of a part of ECMAScript over any type of trees: it reads a tree
  only through `view`, which gives the construct at its root with its parts. `esView` reads the trees
  `Es` of ECMAScript; `tsView` reads the trees `Ts`: a wrapper evaluates its operand, an annotated
  binding binds its name, a TypeScript declaration does nothing, and an overload signature or a
  `declare` or abstract field does not exist. `run_erase` proves that evaluating the erased program,
  which is what the executable does, is evaluating the TypeScript program, with its values, its
  output and its state.

  The language: literals (integers, strings, booleans, `null`), `undefined`, `this`, variables,
  operators, conditionals, array and object literals, member access, assignments and updates of
  variables and of properties of variables, calls of declared functions (also as methods), of `log`
  and of `Object.keys`, `new` of declared classes with their fields and superclasses, variable
  declarations, `if`, `return` and blocks (sec-annex-d-static-typescript-simplifications).
-/
import SvelteStatic.Pkg03Scoping09Erase

namespace SvelteStatic.Pkg03Scoping09

open SvelteCore SvelteStatic.Es

/-! ## Values and constructs -/

/-- The values of the evaluator. `fn` and `cls` are declared functions and classes, `host` a
    function or object that is given (`log`, `Object`). Objects have no identity. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (vs : List Val)
  | obj (kvs : List (String × Val))
  | fn (name : String)
  | cls (name : String)
  | host (name : String)
deriving Repr, Inhabited, BEq

/-- The construct at the root of a tree, with its parts of type `α`. -/
inductive Shape (α : Type) where
  | lit (v : Val)
  | var (name : String)
  | op (o : String) (args : List α)
  | logic (o : String) (a b : α)
  | cond (c a b : α)
  | set (o : String) (target value : α)
  | inc (target : α)
  | mem (object : α) (key : String)
  | idx (object index : α)
  | call (callee : α) (args : List α)
  | new_ (callee : α)
  | arr (es : List α)
  | obj (keys : List String) (es : List α)
  | decls (ds : List (String × List α))
  | expr (e : α)
  | ret (es : List α)
  | ite (c a : α) (b : List α)
  | block (ss : List α)
  | fn (name : String) (params : List (String × List α)) (body : List α)
  | cls (name : String) (sup : Option String) (fields : List (String × List α))
  | skip
  | stuck
deriving Inhabited

/-- A pair of a name and trees, with a function applied to the trees. -/
def mapP {α β : Type} (f : α → β) (p : String × List α) : String × List β := (p.1, p.2.map f)

/-- A construct with a function applied to its parts. -/
def Shape.map {α β : Type} (f : α → β) : Shape α → Shape β
  | lit v => .lit v
  | var n => .var n
  | op o as => .op o (as.map f)
  | logic o a b => .logic o (f a) (f b)
  | cond c a b => .cond (f c) (f a) (f b)
  | set o t v => .set o (f t) (f v)
  | inc t => .inc (f t)
  | mem o k => .mem (f o) k
  | idx o i => .idx (f o) (f i)
  | call c as => .call (f c) (as.map f)
  | new_ c => .new_ (f c)
  | arr es => .arr (es.map f)
  | obj ks es => .obj ks (es.map f)
  | decls ds => .decls (ds.map (mapP f))
  | expr e => .expr (f e)
  | ret es => .ret (es.map f)
  | ite c a b => .ite (f c) (f a) (b.map f)
  | block ss => .block (ss.map f)
  | fn n ps b => .fn n (ps.map (mapP f)) (b.map f)
  | cls n s fs => .cls n s (fs.map (mapP f))
  | skip => .skip
  | stuck => .stuck

/-! ## The constructs of the trees -/

/-- The construct of a node with the ESTree type `ty`. The tree carries what `Es` does not keep in
    the type, after a colon: the operator (`BinaryExpression:+`), and the property names of an
    object literal, whose children are the values (`ObjectExpression:a,b`). Exported declarations
    are not in the language of the evaluator. -/
def nodeShape {α : Type} (ty : String) (ks : List α) : Shape α :=
  if ty = "ExportAllDeclaration" ∨ ty = "ExportFromDeclaration" then .skip
  else if ty = "ExportNamedDeclaration" then .stuck
  else match ty.splitOn ":" with
  | ["BinaryExpression", o] | ["UnaryExpression", o] => .op o ks
  | ["LogicalExpression", o] => match ks with | [a, b] => .logic o a b | _ => .stuck
  | ["ConditionalExpression"] => match ks with | [c, a, b] => .cond c a b | _ => .stuck
  | ["ArrayExpression"] => .arr ks
  | ["ObjectExpression", keys] => .obj (keys.splitOn ",") ks
  | ["ExpressionStatement"] => match ks with | [e] => .expr e | _ => .stuck
  | ["ReturnStatement"] => .ret ks
  | ["IfStatement"] => match ks with | c :: a :: b => .ite c a b | _ => .stuck
  | _ => .stuck

/-- The construct of a leaf. -/
def leafShape {α : Type} (ty : String) : Shape α :=
  if ty = "ThisExpression" then .var "this" else if ty = "EmptyStatement" then .skip else .stuck

/-- The construct of an identifier. -/
def identShape {α : Type} (n : String) : Shape α := if n = "undefined" then .lit .undef else .var n

/-- The value of a literal; number literals are integers in the evaluator. -/
def litShape {α : Type} : JsLiteral → Shape α
  | .string s => .lit (.str s)
  | .number t => match t.toInt? with | some n => .lit (.num n) | none => .stuck
  | .boolean b => .lit (.bool b)
  | .null => .lit .null
  | _ => .stuck

/-- The construct of a member access. -/
def memShape {α : Type} (o : α) (p : List α) (k : Key) : Shape α :=
  match p, k with
  | [], .name k => .mem o k
  | [i], _ => .idx o i
  | _, _ => .stuck

/-- The name that a binding or parameter declares, with its default value. -/
def esName : Es → String × List Es
  | .ident n _ => (n, [])
  | .defaultVal t d _ => ((esName t).1, [d])
  | _ => ("?", [])

/-- The name and the initializer of a declarator. -/
def esDecl : Es → String × List Es
  | .declarator t i _ => ((esName t).1, i)
  | _ => ("?", [])

/-- The property that a class member with a key defines, when the key is an identifier or a literal. A
    private name defines no property; a computed key is not in the language of the evaluator. -/
def fieldKey : Key → Option String
  | .name k | .literal k => some k
  | _ => none

/-- An instance field of a class body with a name (ECMA-262 ClassFieldDefinitionEvaluation). -/
def esField : Es → Option (String × List Es)
  | .field false k _ v _ => (fieldKey k).map (·, v)
  | _ => none

/-- The construct of a function declaration. -/
def fnShape {α : Type} (k : FnKind) (n : List Ident) (ps : List (String × List α)) (b : List α)
    (eb : Bool) : Shape α :=
  match k, n, eb with
  | .declaration, [i], false => .fn i.name ps b
  | _, _, _ => .stuck

/-- The construct of a class declaration. -/
def clsShape {α : Type} (d : Bool) (n : List Ident) (sup : List String)
    (fs : List (String × List α)) : Shape α :=
  match d, n with
  | true, [i] => .cls i.name sup.head? fs
  | _, _ => .stuck

/-- The construct at the root of an ECMAScript tree. -/
def esView : Es → Shape Es
  | .ident n _ => identShape n
  | .leaf t _ => leafShape t
  | .lit l _ => litShape l
  | .node t ks _ => nodeShape t ks
  | .call f as _ _ => .call f as
  | .new f _ _ => .new_ f
  | .member o p k _ => memShape o p k
  | .assign op t v _ => .set op t v
  | .update t _ => .inc t
  | .func k n ps b eb _ => fnShape k n (ps.map esName) b eb
  | .cls d n sup ms _ => clsShape d n (sup.map (fun s => (esName s).1)) (ms.filterMap esField)
  | .varDecl _ ds _ => .decls (ds.map esDecl)
  | .block b _ => .block b
  | .importDecl _ _ _ _ | .exportNamed _ _ => .skip
  | _ => .stuck

/-- `esName` of a TypeScript binding: the annotation, the markers and the modifiers do not matter. -/
def tsName : Ts → String × List Ts
  | .ident n _ => (n, [])
  | .defaultVal t d _ => ((tsName t).1, [d])
  | .typed t _ _ _ | .wrap _ t _ _ | .decorated _ t _ | .paramProp _ t _ => tsName t
  | _ => ("?", [])

/-- `esDecl` of a TypeScript declarator. -/
def tsDecl : Ts → String × List Ts
  | .declarator t i _ => ((tsName t).1, kept i)
  | .typed t _ _ _ | .wrap _ t _ _ | .decorated _ t _ | .paramProp _ t _ => tsDecl t
  | _ => ("?", [])

/-- `esField` of a TypeScript class member: its annotation and modifiers do not matter. -/
def tsField : Ts → Option (String × List Ts)
  | .field false k _ v _ _ _ _ => (fieldKey k).map (·, kept v)
  | .typed t _ _ _ | .wrap _ t _ _ | .decorated _ t _ | .paramProp _ t _ => tsField t
  | _ => none

/-- The construct at the root of a TypeScript tree: a wrapper is its operand
    (ts.erase.expressions: "MUST evaluate to the value of their operand, with no other effect"), a
    TypeScript declaration does nothing, and a list has the nodes that exist at run time. -/
def tsView : Ts → Shape Ts
  | .ident n _ => identShape n
  | .leaf t _ => leafShape t
  | .lit l _ => litShape l
  | .node t ks _ _ => nodeShape t (kept ks)
  | .call f as _ _ _ => .call f (kept as)
  | .new f _ _ _ => .new_ f
  | .member o p k _ => memShape o (kept p) k
  | .assign op t v _ => .set op t v
  | .update t _ => .inc t
  | .func k n ps b eb _ _ => fnShape k n ((keptParams ps).map tsName) (kept b) eb
  | .cls d _ n sup ms _ _ =>
    clsShape d n ((kept sup).map (fun s => (tsName s).1)) ((kept ms).filterMap tsField)
  | .varDecl _ ds _ => .decls ((kept ds).map tsDecl)
  | .block b _ => .block (kept b)
  | .importDecl _ _ _ _ | .exportSpecs _ _ _ _ | .exportAll _ _ _ _ => .skip
  | .typed t _ _ _ | .wrap _ t _ _ | .decorated _ t _ | .paramProp _ t _ => tsView t
  | .typeDecl _ _ _ _ | .declared _ _ | .signature _ _ _ | .enum _ _ _ | .ns _ _ _ => .skip
  | _ => .stuck

/-! ## The evaluator -/

/-- The state: the variables of the program, those of the running function (with `this`), and the
    lines that `log` has written. -/
structure St where
  globals : List (String × Val) := []
  locals : Option (List (String × Val)) := none
  out : List String := []
deriving Repr, Inhabited, BEq

/-- The result of a statement: a value, or the value of a `return` statement. -/
inductive Res where
  | val (v : Val)
  | ret (v : Val)
deriving Repr, Inhabited, BEq

/-- A computation; `none` when the program throws, leaves the language or needs more steps. -/
abbrev M (β : Type) := St → Option (β × St)

mutual

/-- ToString (ECMA-262 7.1.17). -/
def toStr : Val → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .str s => s
  | .arr vs => ",".intercalate (toStrL vs)
  | .obj _ => "[object Object]"
  | .fn n | .cls n | .host n => n

/-- The elements of an array in Array.prototype.join. -/
def toStrL : List Val → List String
  | [] => []
  | .undef :: vs | .null :: vs => "" :: toStrL vs
  | v :: vs => toStr v :: toStrL vs

end

/-- ToBoolean (ECMA-262 7.1.2). -/
def truthy : Val → Bool
  | .undef | .null => false
  | .bool b => b
  | .num n => n != 0
  | .str s => s != ""
  | _ => true

/-- The `typeof` operator (ECMA-262 13.5.3). -/
def typeOf : Val → String
  | .undef => "undefined"
  | .bool _ => "boolean"
  | .num _ => "number"
  | .str _ => "string"
  | .fn _ | .cls _ | .host "log" => "function"
  | _ => "object"

/-- A property of an object, or the element of an array. -/
def getProp : Val → String → Option Val
  | .obj kvs, k => some ((kvs.lookup k).getD .undef)
  | .arr vs, "length" => some (.num vs.length)
  | .arr vs, k => k.toNat?.map (fun i => vs.getD i .undef)
  | .str s, "length" => some (.num s.length)
  | _, _ => none

/-- CreateDataProperty: the value of an existing property is replaced, another one is added last. -/
def setKv (k : String) (v : Val) : List (String × Val) → List (String × Val)
  | [] => [(k, v)]
  | (k', v') :: kvs => if k' = k then (k, v) :: kvs else (k', v') :: setKv k v kvs

/-- The operators of the evaluator. -/
def applyOp : String → List Val → Option Val
  | "+", [.num a, .num b] => some (.num (a + b))
  | "+", [a, b] => some (.str (toStr a ++ toStr b))
  | "-", [.num a, .num b] => some (.num (a - b))
  | "*", [.num a, .num b] => some (.num (a * b))
  | "<", [.num a, .num b] => some (.bool (a < b))
  | ">", [.num a, .num b] => some (.bool (a > b))
  | "===", [a, b] => some (.bool (a == b))
  | "!==", [a, b] => some (.bool (a != b))
  | "in", [.str k, .obj kvs] => some (.bool (kvs.lookup k).isSome)
  | "!", [a] => some (.bool (!truthy a))
  | "-", [.num a] => some (.num (-a))
  | "typeof", [a] => some (.str (typeOf a))
  | "void", [_] => some .undef
  | _, _ => none

/-- The value of a variable: of the running function, or of the program. -/
def getVar (n : String) (s : St) : Option Val :=
  match s.locals.bind (·.lookup n) with
  | some v => some v
  | none => s.globals.lookup n

/-- Declares or assigns a variable of the innermost scope that has it, or of the current one. -/
def putVar (n : String) (v : Val) (new : Bool) (s : St) : St :=
  match s.locals with
  | some ls =>
    if new || (ls.lookup n).isSome then { s with locals := some (setKv n v ls) }
    else { s with globals := setKv n v s.globals }
  | none => { s with globals := setKv n v s.globals }

section Eval

variable {α : Type} (view : α → Shape α) (prog : List α)

/-- The parameters and the body of a declared function. An overload signature has no body and is none. -/
def findFn (n : String) : Option (List (String × List α) × List α) :=
  prog.findSome? (fun a => match view a with
    | .fn m ps b => if m = n then some (ps, b) else none
    | _ => none)

/-- The superclass and the fields of a declared class. -/
def findCls (n : String) : Option (Option String × List (String × List α)) :=
  prog.findSome? (fun a => match view a with
    | .cls m sup fs => if m = n then some (sup, fs) else none
    | _ => none)

variable (rec : α → M Res)

/-- The value of an expression. -/
def ex (a : α) : M Val := fun s =>
  match rec a s with
  | some (.val v, s') => some (v, s')
  | _ => none

/-- The values of expressions, from left to right. -/
def exL : List α → M (List Val)
  | [], s => some ([], s)
  | a :: as, s =>
    match ex rec a s with
    | some (v, s') => match exL as s' with
      | some (vs, s'') => some (v :: vs, s'')
      | none => none
    | none => none

/-- The value of an optional expression. -/
def exO : List α → M Val
  | [], s => some (.undef, s)
  | a :: _, s => ex rec a s

/-- Statements, up to a `return`. -/
def stmts : List α → M Res
  | [], s => some (.val .undef, s)
  | a :: as, s =>
    match rec a s with
    | some (.val _, s') => stmts as s'
    | r => r

/-- The declarators of a variable declaration. -/
def declare : List (String × List α) → M Res
  | [], s => some (.val .undef, s)
  | (n, i) :: ds, s =>
    match exO rec i s with
    | some (v, s') => declare ds (putVar n v true s')
    | none => none

/-- FunctionDeclarationInstantiation: each parameter gets its argument, or its default value. -/
def params : List (String × List α) → List Val → M Unit
  | [], _, s => some ((), s)
  | (n, d) :: ps, vs, s =>
    match vs.head?.getD .undef with
    | .undef => match exO rec d s with
      | some (v, s') => params ps vs.tail (putVar n v true s')
      | none => none
    | v => params ps vs.tail (putVar n v true s)

/-- The call of a value with a `this` value. -/
def apply (f : Val) (this : Val) (vs : List Val) : M Val := fun s =>
  match f with
  | .host "log" => some (.undef, { s with out := s.out ++ [",".intercalate (vs.map toStr)] })
  | .fn n => match findFn view prog n with
    | some (ps, body) =>
      match params rec ps vs { s with locals := some [("this", this)] } with
      | some (_, s1) => match stmts rec body s1 with
        | some (.ret v, s2) => some (v, { s2 with locals := s.locals })
        | some (.val _, s2) => some (.undef, { s2 with locals := s.locals })
        | none => none
      | none => none
    | none => none
  | _ => none

/-- DefineField for the fields of a class, in order. -/
def defineFields : List (String × List α) → List (String × Val) → M (List (String × Val))
  | [], kvs, s => some (kvs, s)
  | (k, i) :: fs, kvs, s =>
    match exO rec i s with
    | some (v, s') => defineFields fs (setKv k v kvs) s'
    | none => none

/-- The own properties of a new instance of a declared class: the fields of its superclasses, then
    its own (ECMA-262 InitializeInstanceElements). -/
def construct : Nat → String → M (List (String × Val))
  | 0, _, _ => none
  | n + 1, c, s =>
    match findCls view prog c with
    | some (none, fs) => defineFields rec fs [] s
    | some (some sup, fs) => match construct n sup s with
      | some (kvs, s') => defineFields rec fs kvs s'
      | none => none
    | none => none

/-- The new value of an assignment. -/
def assigned (o : String) (old : Option Val) (v : Val) : Option Val :=
  if o = "=" then some v
  else match old with
    | some w => applyOp (o.dropEnd 1).toString [w, v]
    | none => none

/-- An assignment to a variable or to a property of a variable. A compound assignment reads the old
    value before it evaluates the right operand (ECMA-262 13.15.2). -/
def store (o : String) (t : α) (value : M Val) : M Val := fun s =>
  match view t with
  | .var n => match value s with
    | some (v, s') => match assigned o (getVar n s) v with
      | some w => some (w, putVar n w false s')
      | none => none
    | none => none
  | .mem x k => match view x with
    | .var n => match value s with
      | some (v, s') => match getVar n s' with
        | some (.obj kvs) => match assigned o ((getVar n s).bind (getProp · k)) v with
          | some w => some (w, putVar n (.obj (setKv k w kvs)) false s')
          | none => none
        | _ => none
      | none => none
    | _ => none
  | _ => none

/-- A value as the result of a statement. -/
def ok : Option (Val × St) → Option (Res × St)
  | some (v, s) => some (.val v, s)
  | none => none

/-- One step of the evaluation; `rec` evaluates the parts, `n` bounds the chain of superclasses. -/
def step (n : Nat) : Shape α → M Res
  | .lit v, s => some (.val v, s)
  | .var x, s => ok ((getVar x s).map (·, s))
  | .op o as, s => match exL rec as s with
    | some (vs, s') => ok ((applyOp o vs).map (·, s'))
    | none => none
  | .logic o a b, s => match ex rec a s with
    | some (v, s') =>
      if (o = "&&" && !truthy v) || (o = "||" && truthy v) ||
          (o = "??" && !(v == .undef || v == .null)) then some (.val v, s') else ok (ex rec b s')
    | none => none
  | .cond c a b, s => match ex rec c s with
    | some (v, s') => ok (if truthy v then ex rec a s' else ex rec b s')
    | none => none
  | .set o t v, s => ok (store view o t (ex rec v) s)
  | .inc t, s => match store view "+=" t (fun s => some (.num 1, s)) s with
    | some (.num w, s') => some (.val (.num (w - 1)), s')
    | _ => none
  | .mem o k, s => match ex rec o s with
    | some (v, s') => ok ((getProp v k).map (·, s'))
    | none => none
  | .idx o i, s => match ex rec o s with
    | some (v, s') => match ex rec i s' with
      | some (w, s'') => ok ((getProp v (toStr w)).map (·, s''))
      | none => none
    | none => none
  | .call f as, s => match view f with
    | .mem o k => match ex rec o s with
      | some (r, s') => match exL rec as s' with
        | some (vs, s'') => match r, k, vs with
          | .host "Object", "keys", [.obj kvs] => some (.val (.arr (kvs.map (fun p => .str p.1))), s'')
          | _, _, _ => match getProp r k with
            | some g => ok (apply view prog rec g r vs s'')
            | none => none
        | none => none
      | none => none
    | _ => match ex rec f s with
      | some (g, s') => match exL rec as s' with
        | some (vs, s'') => ok (apply view prog rec g .undef vs s'')
        | none => none
      | none => none
  | .new_ f, s => match ex rec f s with
    | some (.cls c, s') => match construct view prog rec n c s' with
      | some (kvs, s'') => some (.val (.obj kvs), s'')
      | none => none
    | _ => none
  | .arr es, s => match exL rec es s with
    | some (vs, s') => some (.val (.arr vs), s')
    | none => none
  | .obj ks es, s => match exL rec es s with
    | some (vs, s') => some (.val (.obj (ks.zip vs)), s')
    | none => none
  | .decls ds, s => declare rec ds s
  | .expr e, s => ok (ex rec e s)
  | .ret es, s => match exO rec es s with
    | some (v, s') => some (.ret v, s')
    | none => none
  | .ite c a b, s => match ex rec c s with
    | some (v, s') => if truthy v then rec a s' else stmts rec b s'
    | none => none
  | .block ss, s => stmts rec ss s
  | .fn _ _ _, s | .cls _ _ _, s | .skip, s => some (.val .undef, s)
  | .stuck, _ => none

/-- The evaluation of a tree in a program, in at most `n` nested steps. -/
def evalW : Nat → α → M Res
  | 0, _, _ => none
  | n + 1, a, s => step view prog (evalW n) n (view a) s

/-- The names of the functions and classes that a program declares, with their values. -/
def declaredValues : List (String × Val) :=
  prog.filterMap (fun a => match view a with
    | .fn m _ _ => some (m, .fn m)
    | .cls m _ _ => some (m, .cls m)
    | _ => none)

/-- The state before the first statement. -/
def initial : St := { globals := declaredValues view prog ++ [("log", .host "log"), ("Object", .host "Object")] }

/-- The run of a program: its statements, then the expressions `xs` of the template, whose values
    are rendered as strings. -/
def runW (n : Nat) (xs : List α) : Option (List String × List String) :=
  match stmts (evalW view prog n) prog (initial view prog) with
  | some (.val _, s) => match exL (evalW view prog n) xs s with
    | some (vs, s') => some (s'.out, vs.map toStr)
    | none => none
  | _ => none

end Eval

/-- The run of an ECMAScript program (sec-annex-d-core-executable). -/
def runEs (n : Nat) (prog xs : List Es) : Option (List String × List String) := runW esView prog n xs

/-- The run of a TypeScript program: of the statements that exist at run time. -/
def runTs (n : Nat) (prog xs : List Ts) : Option (List String × List String) :=
  runW tsView (kept prog) n (kept xs)

/-! ## The evaluator reads trees only through `view` -/

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

section Natural

variable {α β : Type} {f : α → β} {v₁ : α → Shape α} {v₂ : β → Shape β} {prog : List α}
variable {r₁ : α → M Res} {r₂ : β → M Res}

theorem ex_map (h : ∀ a s, r₂ (f a) s = r₁ a s) (a : α) (s : St) : ex r₂ (f a) s = ex r₁ a s := by
  simp only [ex, h]

theorem exL_map (h : ∀ a s, r₂ (f a) s = r₁ a s) : ∀ (l : List α) (s : St),
    exL r₂ (l.map f) s = exL r₁ l s
  | [], _ => rfl
  | a :: as, s => by simp only [List.map_cons, exL, ex_map h, exL_map h as]

theorem exO_map (h : ∀ a s, r₂ (f a) s = r₁ a s) (l : List α) (s : St) :
    exO r₂ (l.map f) s = exO r₁ l s := by
  cases l <;> simp [exO, ex_map h]

theorem stmts_map (h : ∀ a s, r₂ (f a) s = r₁ a s) : ∀ (l : List α) (s : St),
    stmts r₂ (l.map f) s = stmts r₁ l s
  | [], _ => rfl
  | a :: as, s => by simp only [List.map_cons, stmts, h, stmts_map h as]

theorem declare_map (h : ∀ a s, r₂ (f a) s = r₁ a s) : ∀ (l : List (String × List α)) (s : St),
    declare r₂ (l.map (mapP f)) s = declare r₁ l s
  | [], _ => rfl
  | (n, i) :: as, s => by simp only [List.map_cons, mapP, declare, exO_map h, declare_map h as]

theorem params_map (h : ∀ a s, r₂ (f a) s = r₁ a s) :
    ∀ (l : List (String × List α)) (vs : List Val) (s : St),
      params r₂ (l.map (mapP f)) vs s = params r₁ l vs s
  | [], _, _ => rfl
  | (n, i) :: as, vs, s => by simp only [List.map_cons, mapP, params, exO_map h, params_map h as]

theorem defineFields_map (h : ∀ a s, r₂ (f a) s = r₁ a s) :
    ∀ (l : List (String × List α)) (kvs : List (String × Val)) (s : St),
      defineFields r₂ (l.map (mapP f)) kvs s = defineFields r₁ l kvs s
  | [], _, _ => rfl
  | (n, i) :: as, vs, s => by
    simp only [List.map_cons, mapP, defineFields, exO_map h, defineFields_map h as]

theorem findFn_map (hv : ∀ a, v₂ (f a) = (v₁ a).map f) (n : String) :
    findFn v₂ (prog.map f) n = (findFn v₁ prog n).map (fun p => (p.1.map (mapP f), p.2.map f)) := by
  unfold findFn
  induction prog with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.findSome?_cons, hv, ih]
    cases v₁ a <;> simp only [Shape.map]
    rename_i m _ _
    by_cases hm : m = n <;> simp [hm]

theorem findCls_map (hv : ∀ a, v₂ (f a) = (v₁ a).map f) (n : String) :
    findCls v₂ (prog.map f) n = (findCls v₁ prog n).map (fun p => (p.1, p.2.map (mapP f))) := by
  unfold findCls
  induction prog with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.findSome?_cons, hv, ih]
    cases v₁ a <;> simp only [Shape.map]
    rename_i m _ _
    by_cases hm : m = n <;> simp [hm]

theorem apply_map (hv : ∀ a, v₂ (f a) = (v₁ a).map f) (h : ∀ a s, r₂ (f a) s = r₁ a s)
    (g this : Val) (vs : List Val) (s : St) :
    apply v₂ (prog.map f) r₂ g this vs s = apply v₁ prog r₁ g this vs s := by
  unfold apply
  split
  · rfl
  · rw [findFn_map hv]
    cases findFn v₁ prog _ with
    | none => rfl
    | some p => simp only [Option.map_some, params_map h, stmts_map h]
  · rfl

theorem construct_map (hv : ∀ a, v₂ (f a) = (v₁ a).map f) (h : ∀ a s, r₂ (f a) s = r₁ a s) :
    ∀ (n : Nat) (c : String) (s : St),
      construct v₂ (prog.map f) r₂ n c s = construct v₁ prog r₁ n c s
  | 0, _, _ => rfl
  | n + 1, c, s => by
    simp only [construct, findCls_map hv]
    cases findCls v₁ prog c with
    | none => rfl
    | some p =>
      obtain ⟨sup, fs⟩ := p
      cases sup <;> simp only [Option.map_some, defineFields_map h, construct_map hv h n]

theorem store_map (hv : ∀ a, v₂ (f a) = (v₁ a).map f) (o : String) (t : α) (m : M Val) (s : St) :
    store v₂ o (f t) m s = store v₁ o t m s := by
  unfold store
  rw [hv]
  cases v₁ t <;> simp only [Shape.map]
  rename_i x k
  rw [hv]
  cases v₁ x <;> simp only [Shape.map]

theorem step_map (hv : ∀ a, v₂ (f a) = (v₁ a).map f) (h : ∀ a s, r₂ (f a) s = r₁ a s) (n : Nat)
    (e : Shape α) (s : St) :
    step v₂ (prog.map f) r₂ n (e.map f) s = step v₁ prog r₁ n e s := by
  have h' : ∀ a, ex r₂ (f a) = ex r₁ a := fun a => funext (ex_map h a)
  cases e <;> simp only [Shape.map, step, h', ex_map h, exL_map h, exO_map h, stmts_map h,
    declare_map h, store_map hv, construct_map hv h, h]
  rename_i c as
  rw [hv]
  cases v₁ c <;> simp only [Shape.map, h', apply_map hv h]

/-- Two programs whose trees show the same constructs have the same evaluation: value, output and
    state. -/
theorem evalW_map (hv : ∀ a, v₂ (f a) = (v₁ a).map f) : ∀ (n : Nat) (a : α) (s : St),
    evalW v₂ (prog.map f) n (f a) s = evalW v₁ prog n a s
  | 0, _, _ => rfl
  | n + 1, a, s => by
    simp only [evalW, hv]
    exact step_map hv (evalW_map hv n) n (v₁ a) s

theorem runW_map (hv : ∀ a, v₂ (f a) = (v₁ a).map f) (n : Nat) (xs : List α) :
    runW v₂ (prog.map f) n (xs.map f) = runW v₁ prog n xs := by
  have hi : initial v₂ (prog.map f) = initial v₁ prog := by
    unfold initial declaredValues
    rw [List.filterMap_map]
    congr 2
    apply filterMap_congr_mem
    intro a _
    simp only [Function.comp, hv]
    cases v₁ a <;> rfl
  simp only [runW, stmts_map (evalW_map hv n), exL_map (evalW_map hv n), hi]

end Natural

/-! ## The erased program -/

theorem nodeShape_map {α β : Type} (f : α → β) (ty : String) (ks : List α) :
    nodeShape ty (ks.map f) = (nodeShape ty ks).map f := by
  unfold nodeShape
  split
  · rfl
  split
  · rfl
  split <;> try rfl
  all_goals
    (rcases ks with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ks⟩⟩⟩⟩ <;> rfl)

theorem esName_erase (t : Ts) : esName (erase t) = mapP erase (tsName t) := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t <;> first
      | rfl
      | (simp only [erase, tsName]; exact ih _ (by simp [Ts.kids]))
      | (simp only [erase, tsName, esName, mapP, ih _ (show _ ∈ Ts.kids (.defaultVal _ _ _) from
          List.mem_cons_self), List.map_cons, List.map_nil])
      | (rename_i a b c; cases a <;> cases b <;> rfl)
      | (rename_i a src b c; cases src <;> rfl)

theorem esDecl_erase (t : Ts) : esDecl (erase t) = mapP erase (tsDecl t) := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t <;> first
      | rfl
      | (rename_i a src b c; cases src <;> rfl)
      | (simp only [erase, tsDecl]; exact ih _ (by simp [Ts.kids]))
      | (simp only [erase, tsDecl, esDecl, mapP, esName_erase, eraseL_kept])

theorem esField_erase (t : Ts) : esField (erase t) = (tsField t).map (mapP erase) := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | field st k ke v m acc tys s =>
      cases st <;> cases k <;> simp [erase, tsField, esField, fieldKey, mapP, eraseL_kept]
    | exportSpecs a src b c => cases src <;> rfl
    | _ => first
      | rfl
      | (simp only [erase, tsField]; exact ih _ (by simp [Ts.kids]))

/-- **The constructs of an erased tree** are those of the tree, with their parts erased. -/
theorem esView_erase (t : Ts) : esView (erase t) = (tsView t).map erase := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | ident n s => simp only [erase, esView, tsView, identShape]; split <;> rfl
    | leaf t s => simp only [erase, esView, tsView, leafShape]; repeat' split
                  all_goals rfl
    | lit l s =>
      simp only [erase, esView, tsView]
      cases l <;> try rfl
      simp only [litShape]; split <;> rfl
    | node t ks tys s => simp only [erase, esView, tsView, eraseL_kept, nodeShape_map]
    | call => simp only [erase, esView, tsView, eraseL_kept, Shape.map]
    | member o p k s =>
      simp only [erase, esView, tsView, eraseL_kept]
      rcases kept p with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> cases k <;> rfl
    | func k n ps b eb tys s =>
      simp only [erase, esView, tsView, eraseL_kept, eraseParams_kept]
      have : ((keptParams ps).map erase).map esName = ((keptParams ps).map tsName).map (mapP erase) := by
        simp [esName_erase]
      rw [this]
      cases k <;> cases eb <;> rcases n with _ | ⟨i, _ | ⟨j, l⟩⟩ <;> rfl
    | cls d a n sup ms tys s =>
      simp only [erase, esView, tsView, eraseL_kept]
      have h1 : ((kept sup).map erase).map (fun s => (esName s).1) =
          (kept sup).map (fun s => (tsName s).1) := by simp [esName_erase, mapP]
      have h2 : ((kept ms).map erase).filterMap esField =
          ((kept ms).filterMap tsField).map (mapP erase) := by
        rw [List.filterMap_map, List.map_filterMap]
        apply filterMap_congr_mem; intro t _; exact esField_erase t
      rw [h1, h2]
      cases d <;> rcases n with _ | ⟨i, _ | ⟨j, l⟩⟩ <;> rfl
    | varDecl k ds s =>
      simp only [erase, esView, tsView, eraseL_kept, Shape.map, List.map_map]
      congr 1; apply List.map_congr_left; intro t _; exact esDecl_erase t
    | block b s => simp only [erase, esView, tsView, eraseL_kept, Shape.map]
    | exportSpecs a src b c =>
      cases src with
      | none => rfl
      | some m => simp [erase, esView, tsView, nodeShape, Shape.map]
    | exportAll a b src c => simp [erase, esView, tsView, nodeShape, Shape.map]
    | exportDecl d s => simp [erase, esView, tsView, nodeShape, Shape.map]
    | _ => first
      | rfl
      | (simp only [erase, tsView]; exact ih _ (by simp [Ts.kids]))

/-- **A TypeScript expression evaluates as its erasure** (ts.erase.expressions): value, output and
    state. -/
theorem eval_erase (prog : List Ts) (n : Nat) (t : Ts) (s : St) :
    evalW esView (eraseL prog) n (erase t) s = evalW tsView (kept prog) n t s := by
  rw [eraseL_kept]; exact evalW_map esView_erase n t s

/-- **A wrapper evaluates to its operand, with no other effect** (ts.erase.expressions): in the
    program that runs, `x as T`, `x satisfies T`, `x!`, `<T>x` and `f<T>` give the result of `x` in
    the TypeScript program, in every state: the same value and the same state after it, or no value
    when `x` has none. -/
theorem wrap_eval (prog : List Ts) (n : Nat) (k : WrapKind) (e : Ts) (tys : List Ty) (sp : Span)
    (s : St) :
    evalW esView (eraseL prog) n (erase (.wrap k e tys sp)) s = evalW tsView (kept prog) n e s := by
  rw [eval_erase]
  cases n <;> rfl

/-- **The run of the erased program is the run of the TypeScript program** (sec-typescript-erasure:
    "The behavior of a component that uses TypeScript is the behavior of the ECMAScript component
    obtained by the following removals"; ts.erase.expressions at any depth). -/
theorem run_erase (n : Nat) (prog xs : List Ts) : runEs n (eraseL prog) (eraseL xs) = runTs n prog xs := by
  rw [eraseL_kept, eraseL_kept]; exact runW_map esView_erase n (kept xs)

/-! ## The fields of an instance -/

/-- The class `c` of the program, or a superclass of it, has the instance field `k`. -/
inductive HasField {α : Type} (view : α → Shape α) (prog : List α) : String → String → Prop
  | own {c k : String} {sup : Option String} {fs : List (String × List α)} :
      findCls view prog c = some (sup, fs) → k ∈ fs.map (·.1) → HasField view prog c k
  | inherited {c d k : String} {fs : List (String × List α)} :
      findCls view prog c = some (some d, fs) → HasField view prog d k → HasField view prog c k

theorem mem_setKv {k k' : String} {v : Val} {kvs : List (String × Val)} :
    k' ∈ (setKv k v kvs).map (·.1) ↔ k' = k ∨ k' ∈ kvs.map (·.1) := by
  induction kvs with
  | nil => simp [setKv]
  | cons p kvs ih =>
    obtain ⟨a, b⟩ := p
    simp only [setKv]
    split
    · rename_i h; subst h; simp
    · simp only [List.map_cons, List.mem_cons, ih]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

theorem defineFields_keys {α : Type} {rec : α → M Res} :
    ∀ {fs : List (String × List α)} {kvs kvs' : List (String × Val)} {s s' : St},
      defineFields rec fs kvs s = some (kvs', s') →
      ∀ k, k ∈ kvs'.map (·.1) ↔ k ∈ kvs.map (·.1) ∨ k ∈ fs.map (·.1)
  | [], kvs, kvs', s, s', h, k => by cases h; simp
  | (a, i) :: fs, kvs, kvs', s, s', h, k => by
    simp only [defineFields] at h
    split at h
    · rw [defineFields_keys h k, mem_setKv, List.map_cons, List.mem_cons]
      constructor
      · rintro ((h | h) | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]
    · cases h

/-- The own properties of a new instance are the instance fields of its class and superclasses. -/
theorem construct_keys {α : Type} {view : α → Shape α} {prog : List α} {rec : α → M Res} :
    ∀ {n : Nat} {c : String} {kvs : List (String × Val)} {s s' : St},
      construct view prog rec n c s = some (kvs, s') →
      ∀ k, k ∈ kvs.map (·.1) ↔ HasField view prog c k
  | 0, _, _, _, _, h, _ => by cases h
  | n + 1, c, kvs, s, s', h, k => by
    simp only [construct] at h
    split at h
    · rename_i fs hc
      rw [defineFields_keys h k]
      constructor
      · rintro (h | h)
        · cases h
        · exact .own hc h
      · intro h
        cases h with
        | own hc' hk => rw [hc] at hc'; cases hc'; exact .inr hk
        | inherited hc' _ => rw [hc] at hc'; cases hc'
    · rename_i sup fs hc
      split at h
      · rename_i kvs1 s1 h1
        rw [defineFields_keys h k, construct_keys h1 k]
        constructor
        · rintro (h | h)
          · exact .inherited hc h
          · exact .own hc h
        · intro h
          cases h with
          | own hc' hk => rw [hc] at hc'; cases hc'; exact .inr hk
          | inherited hc' hk => rw [hc] at hc'; cases hc'; exact .inl hk
      · cases h
    · cases h

/-- The member `t` of a class body declares the instance field `k`, with decorators or not, with any
    modifiers and any annotation. -/
inductive FieldNamed (k : String) : Ts → Prop
  | field {key : Key} (ke v : List Ts) (m : Mods) (acc : Bool) (tys : List Ty) (s : Span) :
      fieldKey key = some k → FieldNamed k (.field false key ke v m acc tys s)
  | typed {t : Ts} (m : Mods) (tys : List Ty) (s : Span) : FieldNamed k t → FieldNamed k (.typed t m tys s)
  | wrap {t : Ts} (w : WrapKind) (tys : List Ty) (s : Span) : FieldNamed k t → FieldNamed k (.wrap w t tys s)
  | decorated {t : Ts} (ds : List Ts) (s : Span) : FieldNamed k t → FieldNamed k (.decorated ds t s)
  | paramProp {t : Ts} (m : Mods) (s : Span) : FieldNamed k t → FieldNamed k (.paramProp m t s)

theorem tsField_iff {t : Ts} {k : String} : (∃ v, tsField t = some (k, v)) ↔ FieldNamed k t := by
  induction t using Ts.kidsInduction with
  | h t ih =>
    cases t with
    | field st k' ke v m acc tys s =>
      constructor
      · rintro ⟨w, h⟩
        cases st with
        | true => simp [tsField] at h
        | false =>
          simp only [tsField, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨_, h, rfl, _⟩ := h
          exact .field _ _ _ _ _ _ h
      · intro h; cases h with
        | field _ _ _ _ _ _ h => exact ⟨kept v, by simp [tsField, h]⟩
    | typed t m tys s =>
      simp only [tsField]; rw [ih t (by simp [Ts.kids])]
      exact ⟨fun h => .typed _ _ _ h, fun h => by cases h; assumption⟩
    | wrap w t tys s =>
      simp only [tsField]; rw [ih t (by simp [Ts.kids])]
      exact ⟨fun h => .wrap _ _ _ h, fun h => by cases h; assumption⟩
    | decorated ds t s =>
      simp only [tsField]; rw [ih t (by simp [Ts.kids])]
      exact ⟨fun h => .decorated _ _ h, fun h => by cases h; assumption⟩
    | paramProp m t s =>
      simp only [tsField]; rw [ih t (by simp [Ts.kids])]
      exact ⟨fun h => .paramProp _ _ h, fun h => by cases h; assumption⟩
    | _ => exact ⟨fun ⟨_, h⟩ => by simp [tsField] at h, fun h => by cases h⟩

/-- **Which fields a class of the erased program defines on its instances** (ts.erase.annotations:
    "A field with the modifiers `public`, `private`, `protected`, `readonly` or `override` remains a
    field (it is still defined on the instance)"; ts.erase.declarations: "A removed `declare` or
    abstract field is not defined on instances"): the names of the members of the class body that
    are instance fields and are not `declare` or `abstract`. -/
theorem fields_erase (a : Bool) (i : Ident) (sup ms : List Ts) (tys : List Ty) (s : Span) :
    ∃ sup' fs, esView (erase (.cls true a [i] sup ms tys s)) = .cls i.name sup' fs ∧
      ∀ k, k ∈ fs.map (·.1) ↔ ∃ t ∈ ms, FieldNamed k t ∧ ¬ Removed t := by
  rw [esView_erase]
  refine ⟨_, _, rfl, fun k => ?_⟩
  simp only [List.map_map, List.mem_map, List.mem_filterMap, Function.comp, mapP]
  constructor
  · rintro ⟨⟨k', v⟩, ⟨t, ht, hf⟩, rfl⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
    refine ⟨t, h1, tsField_iff.mp ⟨v, hf⟩, fun h => ?_⟩
    rw [← removed_iff] at h; simp [h] at h2
  · rintro ⟨t, ht, hf, hr⟩
    obtain ⟨v, hv⟩ := tsField_iff.mpr hf
    refine ⟨(k, v), ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩, hv⟩, rfl⟩
    rw [← removed_iff] at hr; simpa using hr

/-- **The properties of a new instance in the erased program** are the instance fields of its class
    and superclasses, as `fields_erase` gives them for each class (ts.erase.annotations,
    ts.erase.declarations). -/
theorem new_erase {prog : List Ts} {n : Nat} {f : Ts} {c : String} {s s' s1 : St} {kvs : List (String × Val)}
    (hf : ex (evalW esView (eraseL prog) n) (erase f) s = some (.cls c, s1))
    (h : evalW esView (eraseL prog) (n + 1) (erase (.new f [] [] ⟨0, 0⟩)) s = some (.val (.obj kvs), s')) :
    ∀ k, k ∈ kvs.map (·.1) ↔ HasField esView (eraseL prog) c k := by
  simp only [erase, evalW, esView, step, hf] at h
  split at h
  · rename_i kvs' s'' hc
    cases h
    exact construct_keys hc
  · cases h

end SvelteStatic.Pkg03Scoping09
