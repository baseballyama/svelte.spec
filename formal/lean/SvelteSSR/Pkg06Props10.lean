/-
  Annex D.7 (SvelteSSR), package 06-props-10: props, `$props.id()` and component bindings during server
  rendering (sec-props-rune-server, sec-props-id-server, sec-bindable-rune-server).

  `rComp` renders an instance of a component: it issues the value of `$props.id()`, evaluates the props
  declaration (`rDecl`: the destructuring of the props object), runs the instance script and renders the
  template until no binding is assigned during a rendering (sec-server-bind-rerender). `rNode` of a
  component element makes the props object (sec-createcomponentprops), renders the child and then writes
  the final values of its bindable props back (`writeBack`, bindable.server.writeback).

  What `Pkg18SsrHydration02.lean`, which has the contexts, the callbacks and all the blocks, leaves out
  and these requirements speak about: the rest and identifier forms of the declaration, objects with an
  identity, keys and local names that differ, the keys that the implementation reserves, every form of
  binding (a variable, a member expression, a getter and a setter), and the identifiers of the instances
  with the markers that carry them.

  Every step is recorded in the trace of the state (`Ev`), about which the theorems speak.
-/
import SvelteSSR.RoundTrip
import SvelteReactivity.StateIntEager
import SvelteStatic.Pkg06Props03

namespace SvelteSSR.Pkg06Props10

open SvelteReactivity.StateExt (Decimal sid)
open SvelteStatic.Pkg06Props03 (PropKey propNameOf)

/-! ## Identifiers -/

/-- The decimal representation of a number (ECMA-262, Number::toString for integral Numbers). -/
def decimal : Decimal where
  rep n := Nat.toDigits 10 n
  inj m n h := by rw [← Nat.ofDigitChars_ten_toDigits (n := m), h, Nat.ofDigitChars_ten_toDigits]
  noS n h := by have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h; revert this; decide
  noC n h := by have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h; revert this; decide

/-- The value of the `n`-th call of `$props.id()` of a render with the `idPrefix` option `pre`
    (sec-props-id-server; the format is that of the reference implementation, Annex E). -/
def uidOf (pre : Option Str) (n : Nat) : Str := sid decimal pre n

/-! ## Values and expressions -/

/-- The values: `undefined`, `null`, Booleans, natural Numbers, Strings, a reference to an object, and a
    function (the snippet that the content of a component element passes). -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Nat)
  | str (s : String)
  | ref (a : Nat)
  | fn
deriving DecidableEq, Repr, Inhabited

/-- ToString (ECMA-262). The source text of a function is not modelled. -/
def Val.toStr : Val → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .str s => s
  | .ref _ => "[object Object]"
  | .fn => "[function]"

/-- The text of an expression tag (sec-expression-tag-server): the empty String for `undefined` and
    `null`. -/
def Val.text : Val → String
  | .undef => ""
  | .null => ""
  | v => v.toStr

/-- ToBoolean (ECMA-262). -/
def Val.truthy : Val → Bool
  | .undef => false
  | .null => false
  | .bool b => b
  | .num n => n != 0
  | .str s => s != ""
  | _ => true

/-- The `typeof` operator (ECMA-262). -/
def Val.typeof : Val → String
  | .undef => "undefined"
  | .null => "object"
  | .bool _ => "boolean"
  | .num _ => "number"
  | .str _ => "string"
  | .ref _ => "object"
  | .fn => "function"

mutual
/-- Expressions (sec-annex-d-core-javascript): a literal, a variable, an assignment `x = e`, a member
    `e.k`, a member assignment `e.k = v`, `{}`, `{ ...e, k: v }`, `Object.keys(e)` as one String,
    `typeof e`, `a === b`, a call that logs a label and returns its argument, a sequence, the
    concatenation of two values as Strings, a call that throws, `$inspect(...es)`, and
    `$inspect(...es).with((pre, (type, ...values) => body))`: the callback expression is any expression
    `pre` and then a function, whose parameters are the next variables. -/
inductive Expr where
  | lit (v : Val)
  | var (i : Nat)
  | set (i : Nat) (e : Expr)
  | get (e : Expr) (k : String)
  | put (e : Expr) (k : String) (v : Expr)
  | new
  | ext (e : Expr) (k : String) (v : Expr)
  | keys (e : Expr)
  | typeof (e : Expr)
  | same (a b : Expr)
  | log (l : String) (e : Expr)
  | seq (a b : Expr)
  | cat (a b : Expr)
  | fail (l : String)
  | inspect (es : Exprs)
  | inspectW (es : Exprs) (pre body : Expr)

/-- The inspected expressions of `$inspect` (sec-inspect-rune-syntax). -/
inductive Exprs where
  | nil
  | cons (e : Expr) (es : Exprs)
end

instance : Inhabited Expr := ⟨.new⟩

/-! ## Components -/

/-- A property of the pattern of a props declaration (sec-props-rune-syntax): its key, its fallback
    expression, and whether the fallback is the argument of `$bindable`. Its local binding is the next
    variable. -/
structure Param where
  key : PropKey
  fallback : Option Expr
  bindable : Bool

/-- The name of the prop (sec-propnameof). -/
def Param.name (d : Param) : String := propNameOf d.key

/-- The props declaration of a component: none, a pattern with or without a rest property, or the
    identifier form (sec-props-rune-syntax). -/
inductive Decl where
  | none
  | pattern (ps : List Param) (rest : Bool)
  | ident

/-- A binding expression (sec-bind-directive-static-semantics): a variable, a member `e.k`, or a function
    binding: the bodies of the getter and of the setter, whose parameter is the next variable. -/
inductive Bnd where
  | var (i : Nat)
  | mem (e : Expr) (k : String)
  | fn (get set : Expr)

/-- An attribute of a component element (sec-createcomponentprops): `name={e}`, `{...e}`,
    `bind:name={b}`. -/
inductive Arg where
  | prop (name : String) (e : Expr)
  | spread (e : Expr)
  | bind (name : String) (b : Bnd)

/-- A statement of an instance script: the declaration of a variable (`let x = $state(e)`; on the server
    a plain variable), or an expression. -/
inductive Stmt where
  | letv (e : Expr)
  | expr (e : Expr)

mutual
/-- The nodes of a template: an expression tag or text, an element, an if block, and a component element
    (`content`: whether it has content that gives the prop `children`). -/
inductive Node where
  | text (e : Expr)
  | el (tag : String) (kids : Frag)
  | ifc (e : Expr) (a b : Frag)
  | comp (args : List Arg) (content : Bool) (c : Comp)

/-- A fragment. -/
inductive Frag where
  | nil
  | cons (n : Node) (rest : Frag)

/-- A component: whether it calls `$props.id()`, its props declaration, its instance script and its
    template. The variable of `$props.id()` comes first, then the props, the rest or identifier-form
    binding, and the variables of the script. -/
inductive Comp where
  | mk (usesId : Bool) (decl : Decl) (script : List Stmt) (body : Frag)
end

/-! ## Output -/

/-- The output of a render: a text, an element, the content of a branch of an if block, and that of an
    instance with the value of `$props.id()` if the component calls it. -/
inductive OT where
  | text (s : Str)
  | el (tag : Str) (kids : List OT)
  | blk (b : Bool) (kids : List OT)
  | inst (uid : Option Str) (kids : List OT)

/-- A text before other nodes: nothing for the empty text, and one text node with a text that follows,
    as the two are adjacent in the HTML. -/
def consText (d : Str) (ns : List (DNode Unit)) : List (DNode Unit) :=
  if d = [] then ns
  else match ns with
    | .text e :: r => .text (d ++ e) :: r
    | _ => .text d :: ns

/-- The hydration marker with the identifier of an instance (sec-hydration-markers; the format is that of
    the reference implementation, Annex E). -/
def uidMark (u : Str) : DNode Unit := .comment ('$' :: u)

mutual
/-- The nodes of the output followed by the nodes `r`, with the hydration markers
    (sec-hydration-markers). -/
def OT.flat : OT → List (DNode Unit) → List (DNode Unit)
  | .text s, r => consText s r
  | .el tag kids, r => .element .html tag [] [] (flatL kids []) :: r
  | .blk b kids, r => .comment (if b then ['['] else ['[', '!']) :: flatL kids (.comment [']'] :: r)
  | .inst u kids, r =>
    match u with
    | some u => uidMark u :: flatL kids (.comment [] :: r)
    | none => flatL kids (.comment [] :: r)
/-- `OT.flat` of each node, in order. -/
def flatL : List OT → List (DNode Unit) → List (DNode Unit)
  | [], r => r
  | t :: ts, r => t.flat (flatL ts r)
end

/-- The nodes of the `body` of a render whose root has the output `o`. -/
def bodyNodes (o : OT) : List (DNode Unit) := .comment ['['] :: o.flat [.comment [']']]

/-- The `body` of the render: the HTML text (sec-render-result). -/
def bodyText (o : OT) : Str := serList (bodyNodes o)

mutual
/-- The identifiers of the instances of the output that have one, in document order. -/
def OT.ids : OT → List Str
  | .text _ => []
  | .el _ kids => idsL kids
  | .blk _ kids => idsL kids
  | .inst u kids => u.toList ++ idsL kids
/-- `OT.ids` of each node. -/
def idsL : List OT → List Str
  | [] => []
  | t :: ts => t.ids ++ idsL ts
end

mutual
/-- The identifiers that hydration finds in a node: the data of the markers, in document order. -/
def idsIn : DNode Unit → List Str
  | .comment ('$' :: u) => [u]
  | .element _ _ _ _ cs => idsInL cs
  | _ => []
/-- `idsIn` of each node. -/
def idsInL : List (DNode Unit) → List Str
  | [] => []
  | t :: ts => idsIn t ++ idsInL ts
end

/-! ## State -/

/-- An instance: its number and those of its ancestors, from the inside. -/
abbrev IPath := List Nat

/-- What happens during a render: a call of `log`; the creation of the variable with the next address, and
    an assignment by code of the instance `p`; the declaration of the instance `p` reads the property `k`
    of the props object, or evaluates the fallback expression of its `i`-th prop; the instance `p` gets an
    identifier; a rendering of the template of the instance `p` starts; the value `v` is assigned to the
    binding of the instance `p` for the prop `k` of a child, and `again` says whether this makes the
    instance render again. For `$inspect` in code of the instance `p`: the evaluation of the callback
    expression starts, the evaluation of the inspected expressions starts, the callback is called with
    `vs`, or the plain form writes `vs` to the console. -/
inductive Ev where
  | log (l : String)
  | alloc (v : Val)
  | write (p : IPath) (a : Nat) (v : Val)
  | get (p : IPath) (k : String)
  | fb (p : IPath) (i : Nat)
  | uid (p : IPath) (u : Str)
  | render (p : IPath)
  | wb (p : IPath) (k : String) (v : Val) (again : Bool)
  | cbExpr (p : IPath)
  | thunk (p : IPath)
  | call (p : IPath) (vs : List Val)
  | out (p : IPath) (vs : List Val)
deriving DecidableEq, Repr

/-- An object: its own enumerable data properties, in order. -/
abbrev Obj := List (String × Val)

/-- The state of a render: the variables, the objects, the number of the last identifier, whether no
    binding of the current instance was assigned since the last rendering of its template started, the
    number of instances, and the trace. -/
structure St where
  cells : List Val := []
  heap : List Obj := []
  nextId : Nat := 0
  settled : Bool := true
  nInst : Nat := 0
  trace : List Ev := []

/-- How a computation ends abruptly: an exception of `fail`, a TypeError, a ReferenceError, a Svelte runtime
    error, or the bound on the renderings of a template. -/
inductive Err where
  | user (l : String)
  | typeErr
  | refErr
  | svelte (code : String)
  | fuel
deriving DecidableEq, Repr

/-- A computation with effects: it keeps the state also when it throws. -/
def M (α : Type) := St → Except Err α × St

/-- The computation that does nothing. -/
def M.pure {α : Type} (a : α) : M α := fun s => (.ok a, s)

/-- One computation after another; an exception skips the second. -/
def M.bind {α β : Type} (m : M α) (f : α → M β) : M β := fun s =>
  match m s with
  | (.ok a, s') => f a s'
  | (.error e, s') => (.error e, s')

instance : Monad M where
  pure := M.pure
  bind := M.bind

/-- Record an event. -/
def emit (e : Ev) : M Unit := fun s => (.ok (), { s with trace := s.trace ++ [e] })

/-- An exception. -/
def raise {α : Type} (e : Err) : M α := fun s => (.error e, s)

/-- The value of the variable at an address. Without an address the variable is not initialized yet (a name
    whose declaration comes later): a ReferenceError (ECMA-262, GetBindingValue). -/
def readCell (a : Option Nat) : M Val := fun s =>
  match a with
  | some a => (.ok ((s.cells[a]?).getD .undef), s)
  | none => (.error .refErr, s)

/-- A new variable. -/
def alloc (v : Val) : M Nat := fun s =>
  (.ok s.cells.length, { s with cells := s.cells ++ [v], trace := s.trace ++ [.alloc v] })

/-- The assignment of a variable by code of the instance `p`; a ReferenceError if the variable is not
    initialized yet (ECMA-262, SetMutableBinding). -/
def writeCell (p : IPath) (a : Option Nat) (v : Val) : M Unit := fun s =>
  match a with
  | some a => (.ok (), { s with cells := s.cells.set a v, trace := s.trace ++ [.write p a v] })
  | none => (.error .refErr, s)

/-- Sets a property of an object: in place, or at the end. -/
def Obj.put (o : Obj) (k : String) (v : Val) : Obj :=
  if o.any (·.1 == k) then o.map (fun p => if p.1 == k then (k, v) else p) else o ++ [(k, v)]

/-- A new object (OrdinaryObjectCreate, ECMA-262). -/
def newObj (o : Obj) : M Val := fun s => (.ok (.ref s.heap.length), { s with heap := s.heap ++ [o] })

/-- The own properties of a value that a spread copies. -/
def fields (v : Val) : M Obj := fun s =>
  match v with
  | .ref a => (.ok (s.heap[a]?.getD []), s)
  | _ => (.ok [], s)

/-- `v.k` (ECMA-262 GetV): a TypeError for `undefined` and `null`; a primitive value has no property in
    the model. -/
def getProp (v : Val) (k : String) : M Val :=
  match v with
  | .undef => raise .typeErr
  | .null => raise .typeErr
  | v => do pure (((← fields v).lookup k).getD .undef)

/-- `v.k = w` in strict mode code, for an ordinary object. -/
def putProp (v : Val) (k : String) (w : Val) : M Unit := fun s =>
  match v with
  | .ref a => (.ok (), { s with heap := s.heap.set a ((s.heap[a]?.getD []).put k w) })
  | _ => (.error .typeErr, s)

/-- What code sees: the addresses of the variables in scope that are initialized, and the instance to which it belongs; and
    whether it is compiled in development mode. -/
structure Env where
  vars : List Nat := []
  path : IPath := []
  dev : Bool := false

/-- The scope with one more variable. -/
def Env.add (env : Env) (a : Nat) : Env := { env with vars := env.vars ++ [a] }

/-- New variables with the values `vs`, such as the parameters of a function. -/
def allocs (env : Env) : List Val → M Env
  | [] => pure env
  | v :: vs => do
    let a ← alloc v
    allocs (env.add a) vs

mutual
/-- The evaluation of an expression. In production mode `$inspect` evaluates nothing
    (inspect.production). In development mode (inspect.server.with), the callback expression is evaluated,
    then the inspected expressions, and the callback is called once with `"init"` and the values
    themselves; the plain form writes the values to the console. -/
def ev (env : Env) : Expr → M Val
  | .lit v => pure v
  | .var i => readCell env.vars[i]?
  | .set i e => do
    let v ← ev env e
    writeCell env.path env.vars[i]? v
    pure v
  | .get e k => do
    let v ← ev env e
    getProp v k
  | .put e k w => do
    let v ← ev env e
    let w ← ev env w
    putProp v k w
    pure w
  | .new => newObj []
  | .ext e k w => do
    let v ← ev env e
    let fs ← fields v
    let w ← ev env w
    newObj (fs.put k w)
  | .keys e => do
    let v ← ev env e
    let fs ← fields v
    pure (.str (",".intercalate (fs.map (·.1))))
  | .typeof e => do
    let v ← ev env e
    pure (.str v.typeof)
  | .same a b => do
    let x ← ev env a
    let y ← ev env b
    pure (.bool (x == y))
  | .log l e => do
    let v ← ev env e
    emit (.log l)
    pure v
  | .seq a b => do
    let _ ← ev env a
    ev env b
  | .cat a b => do
    let x ← ev env a
    let y ← ev env b
    pure (.str (x.toStr ++ y.toStr))
  | .fail l => raise (.user l)
  | .inspect es =>
    if env.dev then do
      emit (.thunk env.path)
      let vs ← evs env es
      emit (.out env.path vs)
      pure .undef
    else pure .undef
  | .inspectW es pre body =>
    if env.dev then do
      emit (.cbExpr env.path)
      let _ ← ev env pre
      emit (.thunk env.path)
      let vs ← evs env es
      emit (.call env.path (.str "init" :: vs))
      let env' ← allocs env (.str "init" :: vs)
      let _ ← ev env' body
      pure .undef
    else pure .undef

/-- The values of the inspected expressions, in order. -/
def evs (env : Env) : Exprs → M (List Val)
  | .nil => pure []
  | .cons e es => do
    let v ← ev env e
    let vs ← evs env es
    pure (v :: vs)
end

/-! ## The props object -/

/-- A property of a props object (sec-component-props-layers): a value, or the accessor of a `bind:`
    directive with the scope of the element. -/
inductive Slot where
  | val (v : Val)
  | acc (env : Env) (b : Bnd)

/-- A props object: its definitions in the order of the layers. A later definition of a key replaces an
    earlier one, and the key keeps its first position. -/
abbrev PObj := List (String × Slot)

/-- [[Get]] of BindingAccessors(directive) (sec-bindingaccessors). -/
def getB (env : Env) : Bnd → M Val
  | .var i => ev env (.var i)
  | .mem e k => ev env (.get e k)
  | .fn g _ => ev env g

/-- [[Set]] of BindingAccessors(directive) (sec-bindingaccessors): an assignment, or a call of the
    setter. -/
def setB (env : Env) (b : Bnd) (v : Val) : M Unit :=
  match b with
  | .var i => writeCell env.path env.vars[i]? v
  | .mem e k => do
    let o ← ev env e
    putProp o k v
  | .fn _ body => do
    let a ← alloc v
    let _ ← ev (env.add a) body
    pure ()

/-- The definition of the key `k` that counts: the last one. -/
def slotOf (P : PObj) (k : String) : Option Slot := P.reverse.lookup k

/-- [[Get]] of a props object. -/
def pget (P : PObj) (k : String) : M Val :=
  match slotOf P k with
  | some (.val v) => pure v
  | some (.acc env b) => getB env b
  | none => pure .undef

/-- The keys without repetitions, each at its first position. -/
def firsts (l : List String) : List String := l.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) []

/-- [[OwnPropertyKeys]] of a props object (sec-component-props-layers). The position of array indices is
    implementation-defined. -/
def pkeys (P : PObj) : List String := firsts (P.map (·.1))

/-! ## The props declaration -/

/-- The value of a property of the pattern for the value `v` of the props object (ECMA-262,
    KeyedBindingInitialization): the fallback of the `i`-th prop is evaluated if `v` is `undefined`. -/
def orFallback (env : Env) (i : Nat) (v : Val) (fb : Option Expr) : M Val :=
  if v = .undef then
    match fb with
    | some e => do
      emit (.fb env.path i)
      ev env e
    | none => pure .undef
  else pure v

/-- The properties of the pattern from the `i`-th on, in source order (props.server.fallback): the property
    of the props object is read, the fallback is evaluated at this point, in the scope of the bindings
    before it, and the local binding is initialized. -/
def rParams (P : PObj) : Env → Nat → List Param → M Env
  | env, _, [] => pure env
  | env, i, d :: ds => do
    emit (.get env.path d.name)
    let v ← pget P d.name
    let w ← orFallback env i v d.fallback
    let a ← alloc w
    rParams P (env.add a) (i + 1) ds

/-- The values of the properties `ks`, read in order (ECMA-262, CopyDataProperties). -/
def rGets (p : IPath) (P : PObj) : List String → M Obj
  | [] => pure []
  | k :: ks => do
    emit (.get p k)
    let v ← pget P k
    let r ← rGets p P ks
    pure ((k, v) :: r)

/-- The keys that a rest property receives: those that are neither the name of another property of the
    pattern nor reserved. -/
def restKeys (P : PObj) (hidden : List String) : List String := (pkeys P).filter (fun k => !hidden.contains k)

/-- A rest property (ECMA-262, RestBindingInitialization): a new ordinary object with the properties that
    are not `hidden`. -/
def rRest (env : Env) (P : PObj) (hidden : List String) : M Env := do
  let o ← rGets env.path P (restKeys P hidden)
  let r ← newObj o
  let a ← alloc r
  pure (env.add a)

/-- What does not change during a render: whether the components are compiled in development mode, the keys that the implementation reserves, which every props
    object has (sec-props-conventions), the `idPrefix` option, the bound on the renderings of a template,
    and whether an instance also renders again after a setter of a function binding was called with a value
    of a child (bindable.server.writeback requires it; the reference implementation does not do it). -/
structure Cfg where
  dev : Bool := false
  reserved : List String := ["$$slots", "$$events"]
  pre : Option Str := none
  fuel : Nat := 20
  fnAgain : Bool := true

/-- The props declaration of an instance with the props object `P` (props.server.fallback): the scope with
    the local bindings, and the addresses of those of the pattern, in order. -/
def rDecl (C : Cfg) (P : PObj) (env : Env) : Decl → M (Env × List Nat)
  | .none => pure (env, [])
  | .pattern ps rest => do
    let env1 ← rParams P env 0 ps
    let locals := env1.vars.drop env.vars.length
    if rest then do
      let env2 ← rRest env1 P (ps.map Param.name ++ C.reserved)
      pure (env2, locals)
    else pure (env1, locals)
  | .ident => do
    let env1 ← rRest env P C.reserved
    pure (env1, [])

/-! ## Instances -/

/-- The value of `$props.id()` for the instance `p`: the next number of the render
    (props.id.server-unique). -/
def issue (C : Cfg) (p : IPath) : M Str := fun s =>
  (.ok (uidOf C.pre (s.nextId + 1)),
    { s with nextId := s.nextId + 1, trace := s.trace ++ [.uid p (uidOf C.pre (s.nextId + 1))] })

/-- The declaration of `$props.id()`, which comes before the rest of the instance script. -/
def rId (C : Cfg) (env : Env) (usesId : Bool) : M (Env × Option Str) :=
  if usesId then do
    let u ← issue C env.path
    let a ← alloc (.str (String.ofList u))
    pure (env.add a, some u)
  else pure (env, none)

/-- The instance script. -/
def rScript : Env → List Stmt → M Env
  | env, [] => pure env
  | env, .letv e :: ss => do
    let v ← ev env e
    let a ← alloc v
    rScript (env.add a) ss
  | env, .expr e :: ss => do
    let _ ← ev env e
    rScript env ss

/-- The name of each bindable prop of the pattern with the value of its local binding in the state `s`. -/
def finals : List Param → List Nat → St → List (String × Val)
  | d :: ds, a :: as, s =>
    if d.bindable then (d.name, s.cells[a]?.getD .undef) :: finals ds as s else finals ds as s
  | _, _, _ => []

/-- `finals` of the declaration in the current state. -/
def readFinals (d : Decl) (locals : List Nat) : M (List (String × Val)) := fun s =>
  (.ok (match d with | .pattern ps _ => finals ps locals s | _ => []), s)

/-- A binding of the instance `p` is assigned the value `v` of the prop `k` of a child. -/
def assigned (p : IPath) (k : String) (v : Val) (again : Bool) : M Unit := fun s =>
  (.ok (), { s with settled := s.settled && !again, trace := s.trace ++ [.wb p k v again] })

/-- Whether the assignment to a binding makes the instance render again. -/
def Cfg.again (C : Cfg) : Bnd → Bool
  | .fn _ _ => C.fnAgain
  | _ => true

/-- One bindable prop `k` after a child of the instance `p` was rendered with the props object `P`
    (bindable.server.writeback): if it is bound, the value of the binding is `undefined` and the final
    value `v` of the local binding of the child is not, `v` is assigned to the binding. -/
def writeBack1 (C : Cfg) (p : IPath) (P : PObj) (k : String) (v : Val) : M Unit :=
  match slotOf P k with
  | some (.acc env b) => do
    let u ← getB env b
    if u = .undef ∧ v ≠ .undef then do
      assigned p k v (C.again b)
      setB env b v
    else pure ()
  | _ => pure ()

/-- `writeBack1` for the final values of the bindable props of the child, in order. -/
def writeBack (C : Cfg) (p : IPath) (P : PObj) : List (String × Val) → M Unit
  | [] => pure ()
  | (k, v) :: fs => do
    writeBack1 C p P k v
    writeBack C p P fs

/-- The attributes and spread attributes of a component element, in source order
    (sec-createcomponentprops, step 2). -/
def rArgs (env : Env) : List Arg → M PObj
  | [] => pure []
  | .prop n e :: as => do
    let v ← ev env e
    let r ← rArgs env as
    pure ((n, .val v) :: r)
  | .spread e :: as => do
    let v ← ev env e
    let fs ← fields v
    let r ← rArgs env as
    pure (fs.map (fun f => (f.1, .val f.2)) ++ r)
  | .bind _ _ :: as => rArgs env as

/-- The definitions of the bindings, which come after all layers (sec-createcomponentprops, step 3). -/
def bindSlots (env : Env) : List Arg → PObj
  | [] => []
  | .bind n b :: as => (n, .acc env b) :: bindSlots env as
  | _ :: as => bindSlots env as

/-- The props object of a component element with the attributes `args`, for the definitions `r` of its
    attributes and spread attributes: the bindings, `children`, and what the implementation adds. -/
def propsOf (C : Cfg) (env : Env) (args : List Arg) (content : Bool) (r : PObj) : PObj :=
  r ++ bindSlots env args ++ (if content then [("children", .val .fn)] else []) ++
    C.reserved.map (fun k => (k, .val .fn))

/-- An instance `f id` is created in the instance `p`, and its bindings are not those of `p`. -/
def withInst {α : Type} (f : Nat → M α) : M α := fun s =>
  match f s.nInst { s with nInst := s.nInst + 1, settled := true } with
  | (r, s') => (r, { s' with settled := s.settled })

/-- A rendering of the template of the instance `p` starts, and no binding is assigned yet. -/
def startRender (p : IPath) : M Unit := fun s =>
  (.ok (), { s with settled := true, trace := s.trace ++ [.render p] })

/-- Whether no binding of the current instance was assigned in this rendering. -/
def readSettled : M Bool := fun s => (.ok s.settled, s)

/-- The template of the instance `p`, rendered by `body` again until no binding is assigned during a
    rendering; the output is that of the last one (sec-server-bind-rerender). -/
def settle (p : IPath) (body : M (List OT)) : Nat → M (List OT)
  | 0 => raise .fuel
  | n + 1 => do
    startRender p
    let o ← body
    let done ← readSettled
    if done then pure o else settle p body n

mutual
/-- The server output of a node. -/
def rNode (C : Cfg) (env : Env) : Node → M (List OT)
  | .text e => do
    let v ← ev env e
    pure [.text v.text.toList]
  | .el tag kids => do
    let o ← rFrag C env kids
    pure [.el tag.toList o]
  | .ifc e a b => do
    let v ← ev env e
    if v.truthy then do
      let o ← rFrag C env a
      pure [.blk true o]
    else do
      let o ← rFrag C env b
      pure [.blk false o]
  | .comp args content c => do
    let r ← rArgs env args
    let (o, fs) ← rComp C env.path (propsOf C env args content r) c
    writeBack C env.path (propsOf C env args content r) fs
    pure [o]

/-- The server output of the nodes of a fragment, in order. -/
def rFrag (C : Cfg) (env : Env) : Frag → M (List OT)
  | .nil => pure []
  | .cons n rest => do
    let a ← rNode C env n
    let b ← rFrag C env rest
    pure (a ++ b)

/-- An instance in the instance `path` with the props object `P`: its identifier, its props declaration,
    its script and its template; with the final values of its bindable props. -/
def rComp (C : Cfg) (path : IPath) (P : PObj) : Comp → M (OT × List (String × Val))
  | .mk usesId decl script body => withInst fun id => do
    let (env0, u) ← rId C { path := id :: path, dev := C.dev } usesId
    let (env1, locals) ← rDecl C P env0 decl
    let env2 ← rScript env1 script
    let o ← settle (id :: path) (rFrag C env2 body) C.fuel
    let fs ← readFinals decl locals
    pure (.inst u o, fs)
end

/-- A server render (sec-rendercomponent) of the component `c` with the `props` option `props`: an
    `idPrefix` that contains `--` is rejected (sec-render-options). -/
def render (C : Cfg) (props : List (String × Val)) (c : Comp) : Except Err OT × St :=
  match SvelteReactivity.StateExt.renderStart C.pre with
  | .error code => (.error (.svelte code), {})
  | .ok _ =>
    match rComp C [] (props.map (fun p => (p.1, .val p.2)) ++ C.reserved.map (fun k => (k, .val .fn))) c {} with
    | (.ok (o, _), s) => (.ok o, s)
    | (.error e, s) => (.error e, s)

/-! ## The laws of sequencing -/

theorem bind_eq {α β : Type} (m : M α) (f : α → M β) : (m >>= f) = M.bind m f := rfl

theorem pure_eq {α : Type} (a : α) : (pure a : M α) = M.pure a := rfl

theorem bind_apply {α β : Type} (m : M α) (f : α → M β) (s : St) :
    M.bind m f s = match m s with
      | (.ok a, s') => f a s'
      | (.error e, s') => (.error e, s') := rfl

theorem pure_apply {α : Type} (a : α) (s : St) : M.pure a s = (.ok a, s) := rfl

theorem bind_ok {α β : Type} {m : M α} {f : α → M β} {s s' : St} {a : α} (h : m s = (.ok a, s')) :
    M.bind m f s = f a s' := by simp only [bind_apply, h]

theorem bind_error {α β : Type} {m : M α} {f : α → M β} {s s' : St} {e : Err}
    (h : m s = (.error e, s')) : M.bind m f s = (.error e, s') := by simp only [bind_apply, h]

theorem bind_ok_inv {α β : Type} {m : M α} {f : α → M β} {s s' : St} {b : β}
    (h : M.bind m f s = (.ok b, s')) : ∃ a s1, m s = (.ok a, s1) ∧ f a s1 = (.ok b, s') := by
  rw [bind_apply] at h
  rcases hm : m s with ⟨_ | a, s1⟩
  · simp [hm] at h
  · rw [hm] at h; exact ⟨a, s1, rfl, h⟩

attribute [irreducible] M.bind M.pure

end SvelteSSR.Pkg06Props10
