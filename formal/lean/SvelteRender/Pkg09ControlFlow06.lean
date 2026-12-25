/-
  Annex D.6 (SvelteRender): binding patterns of each and await blocks, the evaluations of their
  default values, and bindings to members of each items.

  * `Prog` is a computation that asks questions about the current state: a property of an object
    of the heap, a variable of the enclosing scope, the value of an identifier of the pattern
    that is not initialized yet, the value of an earlier step of the pattern (`slot`). `out`,
    `asks` and `notes` are its result, the questions it asks and the default values it evaluates,
    for given answers.
  * `bindP` is BindingInitialization of a BindingPattern (ECMA-262 8.6.2, 14.3.3.3), by recursion
    on the pattern. An identifier of the pattern whose part has not been reached is `late`.
  * `codeOf` compiles a pattern to a list of steps, as the reference compiler does
    (`extract_paths`). `exec` runs the steps in order, once: the binding of the pattern during
    server rendering. `slotC` evaluates one step on demand and keeps the value of a default
    value in a cell of the item, with the answers that it depends on: the client.
  * `ctxW` gives the operations of `RCtx` over these values, so that `mount`, `update` and
    `render` run with real patterns.
  * `Block`, `flush` and `setMember` are the items of an each block with the cells of their
    default values, and the set function of a `bind:` directive whose expression is a member.

  Simplifications (Annex D.6): Numbers are integers; an object that a pattern, a default value or
  a literal creates is its contents, without an identity, and is never written to; objects have
  data properties only, without a prototype; an iterator ends and does not throw.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Blocks
import SvelteRender.Tiny
import SvelteRender.Pkg09ControlFlow05Values

namespace SvelteRender.Pkg09ControlFlow06

open SvelteCore
open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)

/-! ## Values -/

/-- A value (sec-annex-d-render-javascript). `ref a` is the object at location `a` of the heap;
    `obj`, `arr` and `iter` are an ordinary object, an Array and another iterable (a Set, a
    generator) given by their contents: the contents of a location of the heap, or a new object
    that an expression or a rest element creates. `prom` is a promise that has not settled
    (`none`), or has been fulfilled (`some (true, v)`) or rejected (`some (false, v)`). `err` is
    an exception, by its name. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | ref (a : Nat)
  | obj (ps : List (PKey × Val))
  | arr (xs : List Val)
  | iter (xs : List Val)
  | prom (st : Option (Bool × Val))
  | err (name : String)
deriving Inhabited

mutual
/-- Equality of values, as data (sec-annex-d-render-javascript). -/
def Val.beq : Val → Val → Bool
  | .undef, .undef => true
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .ref a, .ref b => a == b
  | .obj a, .obj b => Val.beqP a b
  | .arr a, .arr b => Val.beqL a b
  | .iter a, .iter b => Val.beqL a b
  | .prom none, .prom none => true
  | .prom (some (a, x)), .prom (some (b, y)) => a == b && Val.beq x y
  | .err a, .err b => a == b
  | _, _ => false
/-- Equality of lists of values (sec-annex-d-render-javascript). -/
def Val.beqL : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => Val.beq a b && Val.beqL as bs
  | _, _ => false
/-- Equality of lists of properties (sec-annex-d-render-javascript). -/
def Val.beqP : List (PKey × Val) → List (PKey × Val) → Bool
  | [], [] => true
  | (k, a) :: as, (l, b) :: bs => decide (k = l) && Val.beq a b && Val.beqP as bs
  | _, _ => false
end

/-- The exception of a failed operation (ECMA-262 5.2.3). -/
def typeError : Val := .err "TypeError"
/-- The exception of a reference that cannot be resolved or is not initialized (ECMA-262 9.1.1.1.6,
    each.context-pattern.tdz). -/
def referenceError : Val := .err "ReferenceError"

/-- Whether a value is undefined or null (sec-annex-d-render-javascript). -/
def nullish : Val → Bool
  | .undef | .null => true
  | _ => false

/-- The text of a property key (ECMA-262 6.1.7). -/
def keyText : PKey → String
  | .idx n => toString n
  | .name s => s

/-- A property of an object given by its contents, undefined when it is missing (ECMA-262 7.3.2). -/
def propOf : Val → PKey → Val
  | .obj ps, k => (ps.lookup k).getD .undef
  | .arr xs, .idx n => xs[n]?.getD .undef
  | .arr xs, .name s => if s = "length" then .int xs.length else .undef
  | .str u, .idx n => (u.toList[n]?.map (fun c => Val.str (String.singleton c))).getD .undef
  | .str u, .name s => if s = "length" then .int u.toList.length else .undef
  | _, _ => .undef

/-- The own enumerable properties of an object given by its contents, in order (ECMA-262 7.3.25,
    CopyDataProperties). -/
def entries : Val → List (PKey × Val)
  | .obj ps => ps
  | .arr xs => xs.zipIdx.map (fun (x, i) => (.idx i, x))
  | .str u => u.toList.zipIdx.map (fun (c, i) => (.idx i, .str (String.singleton c)))
  | _ => []

/-- The values that the iterator of a value produces, `none` for a value that is not iterable
    (ECMA-262 7.4). -/
def iterate : Val → Option (List Val)
  | .arr xs => some xs
  | .iter xs => some xs
  | .str u => some (u.toList.map (fun c => .str (String.singleton c)))
  | _ => none

/-- ToBoolean (ECMA-262 7.1.2). -/
def truthy : Val → Bool
  | .undef | .null => false
  | .bool b => b
  | .int n => n != 0
  | .str s => s != ""
  | _ => true

/-- ToString of a primitive value (ECMA-262 7.1.17); objects are not converted. -/
def toText : Val → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .str s => s
  | _ => "[object Object]"

/-- IsStrictlyEqual (ECMA-262 7.2.14): a new object is equal to no value. -/
def strictEq : Val → Val → Bool
  | .obj _, _ | .arr _, _ | .iter _, _ | .prom _, _ => false
  | a, b => Val.beq a b

/-! ## Computations that ask -/

/-- A question that the evaluation of an expression or of a step of a pattern asks:

* `elem`: the value that the pattern is bound to: the [[Value]] of an each item
  (sec-createeachblock), the then value or the error of an await block;
* `slot j`: the value of step `j` of the pattern (`codeOf`);
* `late x`: the value of the identifier `x` of the pattern before the part that declares it
  (each.context-pattern.tdz);
* `glob x`: the value of the variable `x` of the enclosing scope;
* `get a k`: the property `k` of the object at `a`; `own a`: its contents. -/
inductive Q where
  | elem
  | slot (j : Nat)
  | late (x : String)
  | glob (x : String)
  | get (a : Nat) (k : PKey)
  | own (a : Nat)
deriving DecidableEq

/-- The answers to the questions: a value or an exception (sec-annex-d-render-javascript). -/
abbrev Answers := Q → Except Val Val

/-- A computation: a result, an exception, a question and what follows for each answer, or a note
    that the default value of step `i` is evaluated (each.context-pattern.default-once). -/
inductive Prog (α : Type) where
  | ret (a : α)
  | throw (e : Val)
  | ask (q : Q) (k : Val → Prog α)
  | note (i : Nat) (k : Prog α)

/-- Sequence of computations (sec-algorithm-completions). -/
def Prog.bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .ret a, f => f a
  | .throw e, _ => .throw e
  | .ask q k, f => .ask q (fun v => (k v).bind f)
  | .note i k, f => .note i (k.bind f)

instance : Monad Prog where
  pure := .ret
  bind := Prog.bind

/-- Ask one question (sec-annex-d-render-javascript). -/
def askQ (q : Q) : Prog Val := .ask q .ret

section interpret
variable {α : Type} (A : Answers)

/-- The result of a computation for the answers `A`: an exception of an answer is the exception of
    the computation (sec-algorithm-completions). -/
def out : Prog α → Except Val α
  | .ret a => .ok a
  | .throw e => .error e
  | .ask q k => match A q with
    | .ok v => out (k v)
    | .error e => .error e
  | .note _ k => out k

/-- The questions that a computation asks, in order (sec-annex-d-render-javascript). -/
def asks : Prog α → List Q
  | .ret _ => []
  | .throw _ => []
  | .ask q k => q :: match A q with
    | .ok v => asks (k v)
    | .error _ => []
  | .note _ k => asks k

/-- The steps whose default values a computation evaluates (each.context-pattern.default-once). -/
def notes : Prog α → List Nat
  | .ret _ => []
  | .throw _ => []
  | .ask q k => match A q with
    | .ok v => notes (k v)
    | .error _ => []
  | .note i k => i :: notes k
end interpret

/-! ## Expressions -/

/-- GetV(v, k) (ECMA-262 7.3.3). -/
def getP (v : Val) (k : PKey) : Prog Val :=
  match v with
  | .undef | .null => .throw typeError
  | .ref a => askQ (.get a k)
  | v => .ret (propOf v k)

/-- The contents of an object (sec-annex-d-render-javascript). -/
def ownP (v : Val) : Prog Val :=
  match v with
  | .ref a => askQ (.own a)
  | v => .ret v

/-- The binary operators that evaluate both operands (sec-annex-d-render-tiny). -/
def binop (op : String) (a b : Val) : Prog Val :=
  if op == "===" then .ret (.bool (strictEq a b))
  else if op == "!==" then .ret (.bool (!strictEq a b))
  else match a, b with
    | .int x, .int y =>
      if op == "+" then .ret (.int (x + y)) else if op == "-" then .ret (.int (x - y))
      else if op == "*" then .ret (.int (x * y)) else .throw (.err "unsupported operator")
    | a, b => if op == "+" then .ret (.str (toText a ++ toText b)) else .throw (.err "unsupported operator")

/-- A String literal of JSON, for texts without control characters (sec-annex-d-render-tiny). -/
def quote (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap (fun c => if c = '"' ∨ c = '\\' then ['\\', c] else [c])) ++ "\""

/-- The results of `f` for the elements of a list, in order, without the absent ones
    (sec-annex-d-render-tiny). -/
def collectP {α : Type} (f : α → Prog (Option String)) : List α → Prog (List String)
  | [] => pure []
  | a :: l => do
    let s ← f a
    let ss ← collectP f l
    pure (s.toList ++ ss)

/-- `JSON.stringify(v)` (ECMA-262 25.5.2), the function `J` of the generated tests, with a bound on
    the nesting: `none` for undefined, which is left out of an object and is null in an array. -/
def jsonP : Nat → Val → Prog (Option String)
  | 0, _ => .throw (.err "nesting")
  | n + 1, v => do
    let c ← ownP v
    match c with
    | .undef => pure none
    | .obj ps => do
      let parts ← collectP (fun (e : PKey × Val) => do
        let s ← jsonP n e.2
        pure (s.map (fun s => quote (keyText e.1) ++ ":" ++ s))) ps
      pure (some ("{" ++ ",".intercalate parts ++ "}"))
    | .arr xs => do
      let parts ← collectP (fun x => do
        let s ← jsonP n x
        pure (some (s.getD "null"))) xs
      pure (some ("[" ++ ",".intercalate parts ++ "]"))
    | .str s => pure (some (quote s))
    | .iter _ | .prom _ => pure (some "{}")
    | v => pure (some (toText v))

/-- A literal of the tiny language (sec-annex-d-render-tiny). -/
def ofTiny : Tiny.TV → Val
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .num n => .int n
  | .str s => .str s
  | _ => .undef

mutual
/-- Evaluate(e) (sec-algorithm-runtime-semantics), where `look x` is the evaluation of the
    identifier `x`. -/
def evalE (look : String → Prog Val) : TE → Prog Val
  | .lit v => .ret (ofTiny v)
  | .var x => look x
  | .arr es => do
    let vs ← evalL look es
    pure (.arr vs)
  | .obj kvs => do
    let ps ← evalPs look kvs
    pure (.obj ps)
  | .mem e k opt => do
    let v ← evalE look e
    if opt && nullish v then pure .undef else getP v (toKey k)
  | .idx e i => do
    let v ← evalE look e
    let k ← evalE look i
    getP v (toKey (toText k))
  | .un op e => do
    let v ← evalE look e
    if op == "!" then pure (.bool (!truthy v))
    else match v with
      | .int n => pure (.int (-n))
      | _ => .throw (.err "unsupported operator")
  | .bin op a b => do
    let x ← evalE look a
    if op == "&&" then (if truthy x then evalE look b else pure x)
    else if op == "||" then (if truthy x then pure x else evalE look b)
    else if op == "??" then (if nullish x then evalE look b else pure x)
    else do
      let y ← evalE look b
      binop op x y
  | .cond c a b => do
    let x ← evalE look c
    if truthy x then evalE look a else evalE look b
  | .call f args => do
    let vs ← evalL look args
    match f with
    | .var "J" => do
      let s ← jsonP 16 (vs.headD .undef)
      pure ((s.map Val.str).getD .undef)
    | _ => .throw (.err "unsupported call")
/-- Evaluate a list of expressions (sec-annex-d-render-tiny). -/
def evalL (look : String → Prog Val) : List TE → Prog (List Val)
  | [] => pure []
  | e :: es => do
    let v ← evalE look e
    let vs ← evalL look es
    pure (v :: vs)
/-- Evaluate the properties of an object literal (sec-annex-d-render-tiny). -/
def evalPs (look : String → Prog Val) : List (String × TE) → Prog (List (PKey × Val))
  | [] => pure []
  | (k, e) :: kvs => do
    let v ← evalE look e
    let ps ← evalPs look kvs
    pure ((toKey k, v) :: ps)
end

/-! ## Binding patterns -/

/-- A PropertyName of an object pattern (ECMA-262 13.2.5): a literal key, or a computed one. -/
inductive Key where
  | lit (k : PKey)
  | comp (e : TE)
deriving Inhabited

mutual
/-- A binding element (ECMA-262 14.3.3; each.context-pattern, await.value-pattern): an identifier,
    an object pattern, an array pattern, or one of them with a default value. -/
inductive Pat where
  | id (x : String)
  | obj (ps : Props)
  | arr (es : Elems)
  | dflt (p : Pat) (e : TE)
/-- The properties of an object pattern, in order; a rest element, which is an identifier, is the
    last one (ECMA-262 14.3.3, BindingPropertyList and BindingRestProperty). -/
inductive Props where
  | nil
  | rest (x : String)
  | cons (k : Key) (p : Pat) (ps : Props)
/-- The elements of an array pattern, in order; `hole` is an elision, and a rest element is the
    last one (ECMA-262 14.3.3, BindingElementList and BindingRestElement). -/
inductive Elems where
  | nil
  | rest (p : Pat)
  | hole (es : Elems)
  | cons (p : Pat) (es : Elems)
end

instance : Inhabited Pat := ⟨.id ""⟩

mutual
/-- The identifiers that a pattern declares, in order: BoundNames (ECMA-262 8.2.1;
    each.context-bindings). -/
def Pat.names : Pat → List String
  | .id x => [x]
  | .obj ps => ps.names
  | .arr es => es.names
  | .dflt p _ => p.names
/-- The identifiers of the properties of an object pattern (ECMA-262 8.2.1). -/
def Props.names : Props → List String
  | .nil => []
  | .rest x => [x]
  | .cons _ p ps => p.names ++ ps.names
/-- The identifiers of the elements of an array pattern (ECMA-262 8.2.1). -/
def Elems.names : Elems → List String
  | .nil => []
  | .rest p => p.names
  | .hole es => es.names
  | .cons p es => p.names ++ es.names
end

/-- The identifiers of a pattern that are initialized, with their values, in the order in which
    they are declared (ECMA-262 9.1.1.1). -/
abbrev Env := List (String × Val)

/-- The value of the identifier `x` in an expression of a pattern that declares the identifiers
    `all`: an initialized identifier has its value; another identifier of the pattern is `late`;
    any other identifier is a variable of the enclosing scope (each.context-pattern,
    each.context-pattern.tdz). -/
def lookE (all : List String) (E : Env) (x : String) : Prog Val :=
  match E.lookup x with
  | some v => .ret v
  | none => if all.contains x then askQ (.late x) else askQ (.glob x)

/-- The property key of a PropertyName (ECMA-262 13.2.5.5, ToPropertyKey). -/
def keyP (look : String → Prog Val) : Key → Prog PKey
  | .lit k => .ret k
  | .comp e => do
    let v ← evalE look e
    pure (toKey (toText v))

/-- RequireObjectCoercible(v) (ECMA-262 7.2.1). -/
def coerceP (v : Val) : Prog Val := if nullish v then .throw typeError else .ret v

/-- The object of a rest element: the own enumerable properties of `v` whose keys are not in `ks`,
    in order (ECMA-262 7.3.25, CopyDataProperties). -/
def restObj (v : Val) (ks : List PKey) : Val := .obj ((entries v).filter (fun e => !ks.contains e.1))

/-- The values of the iterator of `v`; a TypeError if it has none (ECMA-262 7.4.2, GetIterator). -/
def listP (v : Val) : Prog Val := do
  let c ← ownP v
  match iterate c with
  | some xs => .ret (.arr xs)
  | none => .throw typeError

/-- The array of a rest element: the values from number `n` on (ECMA-262 8.6.3). -/
def dropV (v : Val) (n : Nat) : Val :=
  match v with
  | .arr xs => .arr (xs.drop n)
  | _ => .arr []

section bind
variable (all : List String)

mutual
/-- BindingInitialization of a binding element with the value `v` (ECMA-262 8.6.2, 8.6.3 and
    14.3.3.3; each.context-pattern, await.value-pattern): `E` has the identifiers that are
    initialized; the result adds those of the pattern. -/
def bindP : Pat → Val → Env → Prog Env
  | .id x, v, E => pure (E ++ [(x, v)])
  | .obj ps, v, E => do
    let o ← coerceP v
    bindPs ps o [] E
  | .arr es, v, E => do
    let l ← listP v
    bindEs es l 0 E
  | .dflt p e, .undef, E => do
    let d ← evalE (lookE all E) e
    bindP p d E
  | .dflt p _, v, E => bindP p v E
/-- BindingInitialization of the properties of an object pattern with the object `o`; `ks` are the
    keys of the earlier properties (ECMA-262 14.3.3.1, 14.3.3.2). -/
def bindPs : Props → Val → List PKey → Env → Prog Env
  | .nil, _, _, E => pure E
  | .rest x, o, ks, E => do
    let c ← ownP o
    pure (E ++ [(x, restObj c ks)])
  | .cons k p ps, o, ks, E => do
    let k' ← keyP (lookE all E) k
    let v ← getP o k'
    let E' ← bindP p v E
    bindPs ps o (ks ++ [k']) E'
/-- BindingInitialization of the elements of an array pattern with the values `l` of the iterator,
    from number `n` on (ECMA-262 8.6.3). -/
def bindEs : Elems → Val → Nat → Env → Prog Env
  | .nil, _, _, E => pure E
  | .rest p, l, n, E => bindP p (dropV l n) E
  | .hole es, l, n, E => bindEs es l (n + 1) E
  | .cons p es, l, n, E => do
    let E' ← bindP p (propOf l (.idx n)) E
    bindEs es l (n + 1) E'
end
end bind

/-! ## The steps of a pattern -/

/-- A property key in a step: a literal key, or the value of the step that evaluates it. -/
inductive KRef where
  | lit (k : PKey)
  | slot (j : Nat)

/-- An operation of a step (sec-eachitemkey, sec-createeachblock): the element itself; the
    evaluation of a computed key; RequireObjectCoercible; a property; the object of a rest element;
    the values of the iterator; one of them; the array of a rest element; a default value. `s` is
    the step that gives the operand. -/
inductive Op where
  | elem
  | key (e : TE)
  | coerce (s : Nat)
  | get (s : Nat) (k : KRef)
  | rest (s : Nat) (ks : List KRef)
  | list (s : Nat)
  | at (s n : Nat)
  | drop (s n : Nat)
  | dflt (s : Nat) (e : TE)

/-- The steps that hold the values of the identifiers, in the order of their declarations. -/
abbrev Names := List (String × Nat)

/-- A step: its operation, and the identifiers that are initialized before it
    (each.context-pattern.tdz). -/
structure Instr where
  op : Op
  env : Names

/-- The steps of a pattern, in the order in which BindingInitialization performs them. -/
abbrev Code := List Instr

mutual
/-- Compile a binding element whose value is that of step `s`: add its steps to `c` and its
    identifiers to `env` (sec-createeachblock). -/
def cPat : Pat → Nat → Code → Names → Code × Names
  | .id x, s, c, env => (c, env ++ [(x, s)])
  | .obj ps, s, c, env => cProps ps c.length [] (c ++ [⟨.coerce s, env⟩]) env
  | .arr es, s, c, env => cElems es c.length 0 (c ++ [⟨.list s, env⟩]) env
  | .dflt p e, s, c, env => cPat p c.length (c ++ [⟨.dflt s e, env⟩]) env
/-- Compile the properties of an object pattern (sec-createeachblock). -/
def cProps : Props → Nat → List KRef → Code → Names → Code × Names
  | .nil, _, _, c, env => (c, env)
  | .rest x, s, ks, c, env => (c ++ [⟨.rest s ks, env⟩], env ++ [(x, c.length)])
  | .cons (.lit k) p ps, s, ks, c, env =>
    let r := cPat p c.length (c ++ [⟨.get s (.lit k), env⟩]) env
    cProps ps s (ks ++ [.lit k]) r.1 r.2
  | .cons (.comp e) p ps, s, ks, c, env =>
    let r := cPat p (c.length + 1) (c ++ [⟨.key e, env⟩] ++ [⟨.get s (.slot c.length), env⟩]) env
    cProps ps s (ks ++ [.slot c.length]) r.1 r.2
/-- Compile the elements of an array pattern (sec-createeachblock). -/
def cElems : Elems → Nat → Nat → Code → Names → Code × Names
  | .nil, _, _, c, env => (c, env)
  | .rest p, s, n, c, env => cPat p c.length (c ++ [⟨.drop s n, env⟩]) env
  | .hole es, s, n, c, env => cElems es s (n + 1) c env
  | .cons p es, s, n, c, env =>
    let r := cPat p c.length (c ++ [⟨.at s n, env⟩]) env
    cElems es s (n + 1) r.1 r.2
end

/-- The steps of the pattern `p`, and the step of each identifier. Step 0 is the
    value itself (sec-createeachblock). -/
def codeOf (p : Pat) : Code × Names := cPat p 0 [⟨.elem, []⟩] []

/-- The value of the identifier `x` in an expression of a step (`lookE`, with the steps of the
    initialized identifiers instead of their values). -/
def lookN (all : List String) (env : Names) (x : String) : Prog Val :=
  match env.lookup x with
  | some j => askQ (.slot j)
  | none => if all.contains x then askQ (.late x) else askQ (.glob x)

/-- The property key of a reference (ECMA-262 13.2.5.5). -/
def krefP : KRef → Prog PKey
  | .lit k => .ret k
  | .slot j => do
    let v ← askQ (.slot j)
    pure (toKey (toText v))

/-- The property keys of a list of references (ECMA-262 14.3.3.1). -/
def krefsP : List KRef → Prog (List PKey)
  | [] => pure []
  | k :: ks => do
    let k' ← krefP k
    let ks' ← krefsP ks
    pure (k' :: ks')

/-- The computation of step number `i` (sec-createeachblock). The operand of a step is asked for
    with `slot`; a default value is noted and evaluated only when the operand is undefined
    (each.context-pattern, each.context-pattern.default-once). -/
def Instr.prog (all : List String) (i : Nat) (ins : Instr) : Prog Val :=
  match ins.op with
  | .elem => askQ .elem
  | .key e => do
    let v ← evalE (lookN all ins.env) e
    pure (.str (toText v))
  | .coerce s => do
    let v ← askQ (.slot s)
    coerceP v
  | .get s k => do
    let k' ← krefP k
    let o ← askQ (.slot s)
    getP o k'
  | .rest s ks => do
    let ks' ← krefsP ks
    let o ← askQ (.slot s)
    let c ← ownP o
    pure (restObj c ks')
  | .list s => do
    let v ← askQ (.slot s)
    listP v
  | .at s n => do
    let l ← askQ (.slot s)
    pure (propOf l (.idx n))
  | .drop s n => do
    let l ← askQ (.slot s)
    pure (dropV l n)
  | .dflt s e => do
    let v ← askQ (.slot s)
    match v with
    | .undef => .note i (evalE (lookN all ins.env) e)
    | v => .ret v

/-- The exception of a step that refers to a step that has no value; no step of a compiled pattern
    does (`exec_eq_bindP`). -/
def noSlot : Val := .err "no such step"

/-- The answers `A`, with the values `vs` of the steps (sec-annex-d-render-javascript). -/
def withSlots (A : Answers) (vs : List Val) : Answers
  | .slot j => match vs[j]? with
    | some v => .ok v
    | none => .error noSlot
  | q => A q

/-! ## The binding of a pattern during server rendering -/

section exec
variable (A : Answers) (all : List String)

/-- Run the steps of a pattern in order, each once; `vs` are the values of the earlier steps
    (each.server, each.context-pattern). -/
def exec : Code → List Val → Except Val (List Val)
  | [], vs => .ok vs
  | ins :: c, vs => match out (withSlots A vs) (ins.prog all vs.length) with
    | .ok v => exec c (vs ++ [v])
    | .error e => .error e

/-- The default values that `exec` evaluates, by their steps (each.context-pattern.default-once). -/
def execNotes : Code → List Val → List Nat
  | [], _ => []
  | ins :: c, vs => notes (withSlots A vs) (ins.prog all vs.length) ++
    match out (withSlots A vs) (ins.prog all vs.length) with
    | .ok v => execNotes c (vs ++ [v])
    | .error _ => []
end exec

/-- The values of the identifiers, from the values of the steps (each.context-pattern). -/
def valuesOf (env : Names) (vs : List Val) : Env := env.map (fun (x, j) => (x, vs[j]?.getD .undef))

/-- The binding of a pattern during server rendering: the identifiers with their values, or the
    exception (each.server, each.context-pattern.tdz). -/
def serverBind (A : Answers) (p : Pat) : Except Val Env :=
  let r := codeOf p
  (exec A p.names r.1 []).map (valuesOf r.2)

/-- The default values that the binding of a pattern evaluates during server rendering
    (each.context-pattern.default-once). -/
def serverNotes (A : Answers) (p : Pat) : List Nat :=
  execNotes A p.names (codeOf p).1 []

/-! ## The binding of a pattern on the client -/

/-- The value of a default value that an item keeps, with the answers from which it was computed:
    the derived signal of the reference (each.context-pattern.default-once). -/
structure Cell where
  val : Val
  reads : List (Q × Val)

/-- The cells of an item, by step (each.context-pattern.default-once). -/
abbrev Cache := List (Nat × Cell)

/-- Whether the answers from which a cell was computed are still the current ones: none of the
    signals that it depends on has changed (sec-updatederived). -/
def Cell.valid (A : Answers) (c : Cell) : Bool :=
  c.reads.all (fun (q, v) => match A q with
    | .ok w => Val.beq w v
    | .error _ => false)

/-- The result of an evaluation on the client: the value or the exception, the answers that it
    depends on, the cells after it, and the default values that it evaluated, in order
    (each.context-pattern.default-once). -/
structure Res where
  out : Except Val Val
  reads : List (Q × Val)
  cache : Cache
  log : List Nat

/-- Interpret a computation on the client: a question about a step evaluates this step with `sl`
    (each.context-pattern). -/
def interpC (A : Answers) (sl : Nat → Cache → Res) : Prog Val → Cache → Res
  | .ret a, c => ⟨.ok a, [], c, []⟩
  | .throw e, c => ⟨.error e, [], c, []⟩
  | .note i k, c =>
    let r := interpC A sl k c
    { r with log := i :: r.log }
  | .ask (.slot j) k, c =>
    let r := sl j c
    match r.out with
    | .error e => { r with out := .error e }
    | .ok v =>
      let r' := interpC A sl (k v) r.cache
      { r' with reads := r.reads ++ r'.reads, log := r.log ++ r'.log }
  | .ask q k, c => match A q with
    | .error e => ⟨.error e, [], c, []⟩
    | .ok v =>
      let r' := interpC A sl (k v) c
      { r' with reads := (q, v) :: r'.reads }

/-- Whether a step is a default value, whose value the item keeps (sec-createeachblock). -/
def Instr.keeps (ins : Instr) : Bool := match ins.op with
  | .dflt _ _ => true
  | _ => false

section client
variable (A : Answers) (all : List String) (code : Code)

/-- Evaluate step `i` of a pattern on the client when it is needed (each.context-pattern): the
    parts of the element are read again each time; the value of a default value is taken from its
    cell while the cell is valid, and computed and kept otherwise
    (each.context-pattern.default-once). -/
def slotC (i : Nat) (c : Cache) : Res :=
  match code[i]? with
  | none => ⟨.error noSlot, [], c, []⟩
  | some ins =>
    let run := fun c => interpC A
      (fun j c => if _h : j < i then slotC j c else ⟨.error noSlot, [], c, []⟩) (ins.prog all i) c
    if ins.keeps then
      match (c.lookup i).filter (·.valid A) with
      | some cell => ⟨.ok cell.val, cell.reads, c, []⟩
      | none =>
        let r := run c
        match r.out with
        | .ok v => { r with cache := (i, ⟨v, r.reads⟩) :: r.cache }
        | .error _ => r
    else run c
termination_by i

/-- Evaluate a computation in the body of an item: the text of an expression tag, the object of a
    `bind:` directive (each.render, each.bind-member). -/
def bodyC (m : Prog Val) (c : Cache) : Res := interpC A (slotC A all code) m c
end client

/-! ## The state of a program -/

/-- The state: the objects of the heap, by location, and the variables of the component
    (sec-annex-d-render-javascript). -/
structure World where
  heap : List Val
  vars : List (String × Val)
deriving Inhabited

/-- What an identifier of a pattern gives before the part that declares it
    (each.context-pattern.tdz): a ReferenceError during server rendering and in development mode;
    in production mode on the client any value, which is implementation-defined
    (sec-annex-e-control-flow-list). -/
inductive Late where
  | strict
  | lenient (v : String → Val)

/-- The answer to a question about an identifier that is not initialized
    (each.context-pattern.tdz). -/
def Late.answer : Late → String → Except Val Val
  | .strict, _ => .error referenceError
  | .lenient v, x => .ok (v x)

/-- The contents of a location of the heap (sec-annex-d-render-javascript). -/
def World.at (W : World) (a : Nat) : Val := W.heap[a]?.getD .undef

/-- The answers in the state `W` when a pattern is bound to `v`, with the variables `sc` of the
    template scope in front of those of the component (sec-resolvebinding). -/
def World.answers (W : World) (sc : List (String × Val)) (l : Late) (v : Val) : Answers
  | .elem => .ok v
  | .slot _ => .error noSlot
  | .late x => l.answer x
  | .glob x => match (sc ++ W.vars).lookup x with
    | some v => .ok v
    | none => .error referenceError
  | .get a k => .ok (propOf (W.at a) k)
  | .own a => .ok (W.at a)

/-! ## The parser of patterns -/

mutual
/-- Parse a binding element (ECMA-262 14.3.3). -/
def pPat : Nat → List Tiny.Tok → Option (Pat × List Tiny.Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (p, ts) ← match ts with
      | .ident x :: ts => pure (Pat.id x, ts)
      | .punct "[" :: ts => do let (es, ts) ← pElems n ts; pure (Pat.arr es, ts)
      | .punct "{" :: ts => do let (ps, ts) ← pProps n ts; pure (Pat.obj ps, ts)
      | _ => none
    match ts with
    | .punct "=" :: ts => do let (e, ts) ← Tiny.pExpr n ts; pure (.dflt p e, ts)
    | _ => pure (p, ts)
/-- Parse the elements of an array pattern up to `]` (ECMA-262 14.3.3). -/
def pElems : Nat → List Tiny.Tok → Option (Elems × List Tiny.Tok)
  | 0, _ => none
  | n + 1, ts => match ts with
    | .punct "]" :: ts => pure (.nil, ts)
    | .punct "," :: ts => do let (es, ts) ← pElems n ts; pure (.hole es, ts)
    | .punct "..." :: ts => do
      let (p, ts) ← pPat n ts
      match ts with
      | .punct "]" :: ts => pure (.rest p, ts)
      | _ => none
    | ts => do
      let (p, ts) ← pPat n ts
      match ts with
      | .punct "," :: ts => do let (es, ts) ← pElems n ts; pure (.cons p es, ts)
      | .punct "]" :: ts => pure (.cons p .nil, ts)
      | _ => none
/-- Parse the properties of an object pattern up to `}` (ECMA-262 14.3.3). -/
def pProps : Nat → List Tiny.Tok → Option (Props × List Tiny.Tok)
  | 0, _ => none
  | n + 1, ts => match ts with
    | .punct "}" :: ts => pure (.nil, ts)
    | .punct "..." :: .ident x :: .punct "}" :: ts => pure (.rest x, ts)
    | .ident k :: .punct ":" :: ts | .str k :: .punct ":" :: ts => pProp n (.lit (toKey k)) ts
    | .num k :: .punct ":" :: ts => pProp n (.lit (toKey (toString k))) ts
    | .punct "[" :: ts => do
      let (e, ts) ← Tiny.pExpr n ts
      match ts with
      | .punct "]" :: .punct ":" :: ts => pProp n (.comp e) ts
      | _ => none
    | .ident k :: .punct "=" :: ts => do
      let (e, ts) ← Tiny.pExpr n ts
      pPropEnd n (.lit (toKey k)) (.dflt (.id k) e) ts
    | .ident k :: ts => pPropEnd n (.lit (toKey k)) (.id k) ts
    | _ => none
/-- Parse the binding element of a property (ECMA-262 14.3.3). -/
def pProp : Nat → Key → List Tiny.Tok → Option (Props × List Tiny.Tok)
  | 0, _, _ => none
  | n + 1, k, ts => do let (p, ts) ← pPat n ts; pPropEnd n k p ts
/-- Continue the properties of an object pattern (ECMA-262 14.3.3). -/
def pPropEnd : Nat → Key → Pat → List Tiny.Tok → Option (Props × List Tiny.Tok)
  | 0, _, _, _ => none
  | n + 1, k, p, ts => match ts with
    | .punct "," :: ts => do let (ps, ts) ← pProps n ts; pure (.cons k p ps, ts)
    | .punct "}" :: ts => pure (.cons k p .nil, ts)
    | _ => none
end

/-- Parse a whole binding pattern (ECMA-262 14.3.3; sec-annex-d-render-tiny). -/
def parsePat (s : String) : Option Pat := do
  let ts ← Tiny.tokenize (s.length + 1) s.toList
  match pPat (Tiny.fuelOf s) ts with
  | some (p, []) => some p
  | _ => none

/-! ## The operations of rendering -/

/-- The bindings of a template scope that are values (sec-scopes-runtime). -/
def valsOf (sc : Scope Val) : List (String × Val) := sc.filterMap (fun (x, b) => match b with
  | .val v => some (x, v)
  | .snip _ _ => none)

/-- An exception of JavaScript as an abrupt completion of rendering (sec-algorithm-completions). -/
def liftR {α : Type} : Except Val α → R Val α
  | .ok a => .ok a
  | .error e => .error (.js e)

/-- The operations of rendering in the state `W` (sec-annex-d-render-javascript): `mount`, `update`
    and `render` run with them. The context pattern of an each block and the patterns of the
    clauses of an await block are bound with `serverBind` (each.context-pattern,
    await.value-pattern). `settles` is false during server rendering, which does not wait for a
    promise (await.server.pending). -/
def ctxW (W : World) (l : Late) (settles : Bool) : RCtx Val where
  eval sc e := match Tiny.parseExpr e.text with
    | some t => liftR (out (W.answers (valsOf sc) l .undef) (evalE (fun x => askQ (.glob x)) t))
    | none => .error (.model s!"SyntaxError: {e.text}")
  text v := .ok (if nullish v then "" else toText v)
  truthy := truthy
  nullish := nullish
  string? v := match v with | .str s => some s | _ => none
  list v := .ok ((iterate (match v with | .ref a => W.at a | v => v)).getD [])
  bind sc p v := match parsePat p.text with
    | some q => liftR (serverBind (W.answers (valsOf sc) l v) q)
    | none => .error (.model s!"SyntaxError: {p.text}")
  bindParams _ _ _ := .error (.model "unsupported: parameters")
  sameValueZero := strictEq
  strictEq := strictEq
  isUndefined v := match v with | .undef => true | _ => false
  classOf _ v := .ok (if nullish v then none else some (toText v))
  awaitState v := .ok (match (match v with | .ref a => W.at a | v => v) with
    | .prom none => .pending
    | .prom (some (true, w)) => if settles then .value w else .pending
    | .prom (some (false, w)) => if settles then .rejected w else .pending
    | _ => .value v)
  index i := .int i
  ofString := .str
  true_ := .bool true
  undefined := .undef
  duplicateKey := .err "each_key_duplicate"
  reset := .err "%reset%"

/-! ## The items of an each block on the client -/

/-- An each block with a context pattern: its collection, pattern, index, key, the expressions that
    its body reads, in order, and the expressions of the `bind:` directives of its body, which are
    member expressions (sec-each-block, each.bind-member). -/
structure Block where
  coll : TE
  pat : Pat
  idx : Option String
  key : Option TE
  body : List TE
  binds : List TE

/-- An item on the client: its key, its element, its position, and the cells of the default values
    of the pattern (sec-createeachblock). -/
structure Item where
  key : Val
  elem : Val
  index : Nat
  cache : Cache

/-- The variables that the index of a block adds to the scope of an item (sec-createeachblock step
    3.d.vi.2). -/
def Block.indexVars (b : Block) (i : Nat) : List (String × Val) := match b.idx with
  | some n => [(n, .int i)]
  | none => []

/-- The answers in an item (sec-createeachblock step 3.d.vi.2). -/
def Block.answers (b : Block) (W : World) (l : Late) (it : Item) : Answers :=
  W.answers (b.indexVars it.index) l it.elem

/-- Evaluate expressions of the body one after the other, until one throws: the values, the cells
    and the default values evaluated (each.context-pattern.default-once). -/
def runAll (A : Answers) (all : List String) (code : Code) :
    List (Prog Val) → Cache → Except Val (List Val) × Cache × List Nat
  | [], c => (.ok [], c, [])
  | m :: ms, c =>
    let r := bodyC A all code m c
    match r.out with
    | .error e => (.error e, r.cache, r.log)
    | .ok v =>
      let (vs, c', l) := runAll A all code ms r.cache
      (vs.map (v :: ·), c', r.log ++ l)

/-- The computation of an expression of the body (each.render). -/
def Block.expr (b : Block) (env : Names) (e : TE) : Prog Val := evalE (lookN b.pat.names env) e

/-- What an item evaluates when it runs: in development mode, when the item is created, first every
    identifier of the pattern, so that a reference to a later identifier is detected
    (each.context-pattern.tdz); then the expressions of the body and of its `bind:` directives. -/
def Block.work (b : Block) (env : Names) (touch : Bool) : List (Prog Val) :=
  (if touch then env.map (fun (_, j) => askQ (.slot j)) else []) ++
    (b.body ++ b.binds).map (b.expr env)

/-- Run an item: the values of the expressions of its body and of its `bind:` directives, the item
    with its new cells, and the default values evaluated (each.item.reactive). -/
def Block.runItem (b : Block) (W : World) (l : Late) (touch : Bool) (it : Item) :
    Except Val (List Val) × Item × List Nat :=
  let r := codeOf b.pat
  let (vs, c, log) := runAll (b.answers W l it) b.pat.names r.1 (b.work r.2 touch) it.cache
  (vs.map (·.drop (if touch then r.2.length else 0)), { it with cache := c }, log)

/-- Write the property `k` of an object given by its contents (ECMA-262 10.1.9): the value of the
    property is replaced, or the property is added at the end; `none` for a write that the model
    does not support. -/
def setProp : Val → PKey → Val → Option Val
  | .obj ps, k, v =>
    some (.obj (if (ps.lookup k).isSome then ps.map (fun e => if e.1 = k then (k, v) else e)
      else ps ++ [(k, v)]))
  | .arr xs, .idx n, v =>
    if n < xs.length then some (.arr (xs.set n v)) else none
  | _, _, _ => none

/-- Write the property `k` of the object at `a` (ECMA-262 7.3.4, Set). -/
def World.write (W : World) (a : Nat) (k : PKey) (v : Val) : Option World :=
  if a < W.heap.length then (setProp (W.at a) k v).map (fun c => { W with heap := W.heap.set a c })
  else none

/-- The object and the key of a member expression, as expressions; the key is a literal for `e.k`
    (each.bind-member). -/
def memberOf : TE → Option (TE × TE)
  | .mem e k _ => some (e, .lit (.str k))
  | .idx e i => some (e, i)
  | _ => none

/-- The set function of a `bind:` directive with the member expression `t` in the item `it`: the
    object and the key of `t` are evaluated in the item, and `v` is written to this property
    (each.bind-member). The result is the new state, with the item and the default values
    evaluated. -/
def Block.setMember (b : Block) (W : World) (l : Late) (it : Item) (t : TE) (v : Val) :
    Except Val World × Item × List Nat :=
  match memberOf t with
  | none => (.error (.err "not a member"), it, [])
  | some (e, k) =>
    let r := codeOf b.pat
    let (vs, c, log) := runAll (b.answers W l it) b.pat.names r.1 [b.expr r.2 e, b.expr r.2 k] it.cache
    let it' := { it with cache := c }
    match vs with
    | .ok [.ref a, k] => match W.write a (toKey (toText k)) v with
      | some W' => (.ok W', it', log)
      | none => (.error (.err "unsupported write"), it', log)
    | .ok _ => (.error typeError, it', log)
    | .error x => (.error x, it', log)

/-- The elements of the collection of the block in the state `W` (sec-eachcollectiontolist). -/
def Block.list (b : Block) (W : World) : Except Val (List Val) :=
  (out (W.answers [] .strict .undef) (evalE (fun x => askQ (.glob x)) b.coll)).map
    (fun v => (iterate (match v with | .ref a => W.at a | v => v)).getD [])

/-- EachItemKey (sec-eachitemkey): the index of an unkeyed block, and otherwise the value of the key
    expression in a scope in which the pattern is bound to the element, apart from the binding of the
    item itself. -/
def Block.keyOf (b : Block) (W : World) (l : Late) (x : Val) (i : Nat) : Except Val Val :=
  match b.key with
  | none => .ok (.int i)
  | some k => do
    let E ← serverBind (W.answers (b.indexVars i) l x) b.pat
    out (W.answers (E ++ b.indexVars i) l x) (evalE (fun x => askQ (.glob x)) k)

/-- The items of the block for the list `xs` from position `i` on: an element takes over the item with
    its key, with the cells, and gets a new item otherwise (sec-createeachblock step 3.d). The item
    of an element is marked as new when it is created. -/
def Block.items (b : Block) (W : World) (l : Late) (old : List Item) :
    List Val → Nat → Except Val (List (Item × Bool))
  | [], _ => .ok []
  | x :: xs, i => do
    let k ← b.keyOf W l x i
    let rest ← b.items W l old xs (i + 1)
    match old.find? (fun it => strictEq it.key k) with
    | some it => pure (({ it with elem := x, index := i }, false) :: rest)
    | none => pure ((⟨k, x, i, []⟩, true) :: rest)

/-- Run items in order until one throws (sec-term-flush). -/
def Block.runItems (b : Block) (W : World) (l : Late) (dev : Bool) :
    List (Item × Bool) → Except Val (List (Item × List Val)) × List (Nat × Nat)
  | [] => (.ok [], [])
  | (it, isNew) :: rest =>
    let (vs, it', log) := b.runItem W l (dev && isNew) it
    let log := log.map (fun n => (it.index, n))
    match vs with
    | .error e => (.error e, log)
    | .ok vs =>
      let (r, log') := b.runItems W l dev rest
      (r.map ((it', vs) :: ·), log ++ log')

/-- Run the block in the state `W` from the items `old`: the items with the values that their body
    shows, or the exception, and the default values evaluated, each with the position of its item
    (sec-createeachblock). -/
def Block.flush (b : Block) (W : World) (l : Late) (dev : Bool) (old : List Item) :
    Except Val (List (Item × List Val)) × List (Nat × Nat) :=
  match (b.list W).bind (fun xs => b.items W l old xs 0) with
  | .error e => (.error e, [])
  | .ok its => b.runItems W l dev its

end SvelteRender.Pkg09ControlFlow06
