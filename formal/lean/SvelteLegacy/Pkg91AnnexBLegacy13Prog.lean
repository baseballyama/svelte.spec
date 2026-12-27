/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): trees of legacy component instances with
  lifecycle callbacks (sec-legacy-lifecycle), as syntax, and the system of effects that they create.

  A component (`Comp`) has props, an instance script (declarations, imports of objects, and calls of
  `beforeUpdate`, `afterUpdate` and `onMount`), reactive statements `$: x = e`, a template of
  expressions and child components, and functions that its buttons call. IsLegacyState
  (sec-islegacystate), the implicit declarations and the update signals (sec-legacy-lifecycle-client)
  are computed from that syntax. Objects are references to a heap; some are state proxies
  (sec-state-proxies). Values, their equality and InternalSet step 1 are those of
  `Pkg91AnnexBLegacy07` and `LegacyFull.jsSet`.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy13
import SvelteLegacy.Pkg91AnnexBLegacy07

namespace SvelteLegacy.Pkg91AnnexBLegacy13

open SvelteLegacy.LegacyFull (jsSet)
open Pkg91AnnexBLegacy07 (Val O seq)

/-! ## Syntax -/

/-- Expressions: literals, variables, members `x.k`, `a + b` and `a < b ? a : b`. -/
inductive Expr where
  | lit (v : Val)
  | var (x : String)
  | mem (x k : String)
  | add (a b : Expr)
  | min (a b : Expr)
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- The variables that an expression references. -/
def Expr.refs : Expr → List String
  | .lit _ => []
  | .var x => [x]
  | .mem x _ => [x]
  | .add a b => a.refs ++ b.refs
  | .min a b => a.refs ++ b.refs

/-- Whether an expression is an identifier or a member expression. The value of any other attribute of a
    component is memoized by the reference (a derived with SafeEquals), which the model does not do. -/
def Expr.simple : Expr → Bool
  | .var _ | .mem _ _ => true
  | _ => false

/-- Whether an expression contains a member expression. -/
def Expr.hasMem : Expr → Bool
  | .mem _ _ => true
  | .add a b => a.hasMem || b.hasMem
  | .min a b => a.hasMem || b.hasMem
  | _ => false

/-- An expression of the script or of the template: `e`, or a store subscription `$s`. -/
inductive TE where
  | expr (e : Expr)
  | sub (s : String)
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- The variables that it references. -/
def TE.refs : TE → List String
  | .expr e => e.refs
  | .sub _ => []

/-- The stores that it subscribes to. -/
def TE.subs : TE → List String
  | .expr _ => []
  | .sub s => [s]

/-- Statements: `x = e`, `x.k = e`, `s.set(e)` of a store, and an assignment `o.k = e` to the object
    `r` made by a function of another module. -/
inductive Stmt where
  | set (x : String) (e : Expr)
  | mut (x k : String) (e : Expr)
  | setStore (s : String) (e : Expr)
  | setField (r : Nat) (k : String) (e : Expr)
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- A callback: the variables whose values it logs, and its statements. -/
structure CB where
  logs : List String
  body : List Stmt
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- An item of the instance script: `let x = e`, an import of the object `r`, or a call of one of the
    lifecycle functions (sec-legacy-lifecycle-registration). -/
inductive Item where
  | letD (x : String) (init : TE)
  | imp (x : String) (r : Nat)
  | before (cb : CB)
  | after (cb : CB)
  | mount (cb : CB)
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- A legacy component (sec-annex-b-legacy); `immutable` is sec-legacy-immutable. The functions
    `handlers` are declared in the instance script. -/
structure Comp where
  immutable : Bool
  props : List String
  script : List Item
  stmts : List (String × TE)
  texts : List TE
  handlers : List (List Stmt)
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- An instance: its component and the attributes of its component element. -/
structure Inst where
  comp : Comp
  args : List (String × Expr)
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- The tree of the instances: an instance, its child instances in template order, and its next
    sibling. -/
inductive Tree where
  | nil
  | node (i : Nat) (kids next : Tree)
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- An object of the heap: whether it is a state proxy, and its properties. -/
structure Obj where
  proxy : Bool
  fields : List (String × Val)
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- A program: instances, their tree, objects, and stores with their initial values. -/
structure Prog where
  insts : List Inst
  tree : Tree
  objs : List Obj
  stores : List (String × Val)
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-! ## Trees -/

/-- The instances at the top of a tree. -/
def Tree.roots : Tree → List Nat
  | .nil => []
  | .node i _ nx => i :: nx.roots

/-- The child instances of `q`. -/
def Tree.kids : Tree → Nat → List Nat
  | .nil, _ => []
  | .node i ks nx, q => (if i = q then ks.roots else []) ++ (ks.kids q ++ nx.kids q)

/-- The instances of a tree. -/
def Tree.ids : Tree → List Nat
  | .nil => []
  | .node i ks nx => i :: (ks.ids ++ nx.ids)

/-! ## Static semantics -/

/-- The component of instance `i`. -/
def Prog.comp (p : Prog) (i : Nat) : Comp := ((p.insts[i]?).map (·.comp)).getD default

/-- The attributes of the component element of instance `i`. -/
def Prog.args (p : Prog) (i : Nat) : List (String × Expr) := ((p.insts[i]?).map (·.args)).getD []

/-- Whether a statement assigns `x`. -/
def Stmt.assigns (x : String) : Stmt → Bool
  | .set y _ => y == x
  | _ => false

/-- Whether a statement mutates `x` (its target is a member expression rooted at `x`). -/
def Stmt.mutates (x : String) : Stmt → Bool
  | .mut y _ _ => y == x
  | _ => false

/-- The callback of a script item. -/
def Item.cb? : Item → Option CB
  | .before cb | .after cb | .mount cb => some cb
  | _ => none

/-- The statements of the functions of a component: its handlers and its callbacks. -/
def Comp.fnStmts (c : Comp) : List Stmt :=
  c.handlers.flatten ++ (c.script.filterMap Item.cb?).flatMap (·.body)

/-- The names that the script declares with `let`. -/
def Comp.lets (c : Comp) : List String :=
  c.script.filterMap fun | .letD x _ => some x | _ => none

/-- The names that the script imports. -/
def Comp.imports (c : Comp) : List String :=
  c.script.filterMap fun | .imp x _ => some x | _ => none

/-- Whether `x` is updated in the component: assigned or mutated. -/
def Comp.updated (c : Comp) (x : String) : Bool :=
  c.fnStmts.any (fun s => s.assigns x || s.mutates x) || c.stmts.any (·.1 == x)

/-- Whether a reactive statement references `x` (sec-legacy-reactive-declarations). -/
def Comp.inStmt (c : Comp) (x : String) : Bool :=
  c.stmts.any fun r => r.1 == x || r.2.refs.contains x

/-- Whether the template of instance `i` references `x`: in an expression or in an attribute of a
    child component. -/
def Prog.inTemplate (p : Prog) (i : Nat) (x : String) : Bool :=
  (p.comp i).texts.any (·.refs.contains x) ||
    (p.tree.kids i).any fun j => (p.args j).any (·.2.refs.contains x)

/-- IsLegacyState (sec-islegacystate) for the bindings of instance `i` (no each blocks, so step 4
    does not apply). -/
def isLegacyState (p : Prog) (i : Nat) (x : String) : Bool :=
  let c := p.comp i
  c.lets.contains x && !c.props.contains x && c.updated x && (p.inTemplate i x || c.inStmt x)

/-- Whether `x` is implicitly declared by a reactive statement (sec-legacy-reactive-implicit). -/
def Comp.implicit (c : Comp) (x : String) : Bool :=
  c.stmts.any (·.1 == x) && !c.lets.contains x && !c.imports.contains x && !c.props.contains x

/-- Whether `x` is an import that the component mutates (legacy.state.import-mutation). -/
def Comp.mutImport (c : Comp) (x : String) : Bool :=
  c.imports.contains x && !c.props.contains x && !c.lets.contains x && c.fnStmts.any (·.mutates x)

/-- Whether an assignment or a mutation of `x` in instance `i` is reactive. -/
def reactive (p : Prog) (i : Nat) (x : String) : Bool :=
  isLegacyState p i x || (p.comp i).implicit x || (p.comp i).mutImport x

/-! ## Sources -/

/-- The locations of the machine. Sources (sec-createsource) are `var` (a reactive variable of an
    instance), `prop` (the derived of a prop, sec-createlegacyprop), `sub` (a store subscription,
    sec-store-subscriptions), `field` of a state proxy, and `ver` (the version of the props of an
    immutable instance, sec-legacy-lifecycle-client). The others are not reactive: `raw` (a variable
    that is not reactive), `store` (the value of a store), `field` of an ordinary object, `prev` (the
    props at the last computation of `ver`), `dom` (what the template of an instance shows) and `log`
    (the calls of the callbacks). -/
inductive Src where
  | var (i : Nat) (x : String)
  | raw (i : Nat) (x : String)
  | prop (i : Nat) (x : String)
  | sub (i : Nat) (s : String)
  | store (s : String)
  | field (r : Nat) (k : String)
  | ver (i : Nat)
  | prev (i : Nat)
  | dom (i : Nat)
  | log
deriving DecidableEq, Repr

/-- The functions whose calls are logged. -/
inductive Kind where
  | script
  | before
  | after
  | mount
deriving DecidableEq, Repr, Lean.ToJson

/-- A call: of the instance script, or of callback number `fn` of a list of the instance, with the
    values of the variables that it logs and what the template of the instance shows. -/
structure Call where
  inst : Nat
  kind : Kind
  fn : Nat
  vals : List Val
  dom : Option (List Val)
deriving DecidableEq, Repr, Lean.ToJson

/-- The contents of a location. A value has the number of its invalidations (`LegacyFull.jsSet`). -/
inductive Cell where
  | val (v : Val) (n : Nat)
  | vals (vs : List Val)
  | log (cs : List Call)
deriving DecidableEq, Repr

abbrev E := Env Src Cell
abbrev W := List (Src × Cell)

/-- The value at a location. -/
def valOf (env : E) (s : Src) : Val :=
  match env s with
  | some (.val v _) => v
  | _ => .undef

/-- The location of variable `x` of instance `i`. -/
def src (p : Prog) (i : Nat) (x : String) : Src :=
  if (p.comp i).props.contains x then .prop i x
  else if reactive p i x then .var i x
  else .raw i x

/-- The signals that a read of `x` reads: its source if it is reactive. -/
def sig (p : Prog) (i : Nat) (x : String) : List Src :=
  if (p.comp i).props.contains x then [.prop i x]
  else if reactive p i x then [.var i x]
  else []

/-! ## Evaluation -/

/-- `a + b` on the values of the model. -/
def addV : Val → Val → Val
  | .num a, .num b => .num (a + b)
  | _, _ => .nan

/-- `a < b ? a : b`. -/
def minV : Val → Val → Val
  | .num a, .num b => .num (if a < b then a else b)
  | _, b => b

/-- `v.k`. -/
def memV (env : E) (v : Val) (k : String) : Val :=
  match v with
  | .obj r => valOf env (.field r k)
  | _ => .undef

/-- The value of an expression in instance `i`. -/
def evalE (p : Prog) (i : Nat) (env : E) : Expr → Val
  | .lit v => v
  | .var x => valOf env (src p i x)
  | .mem x k => memV env (valOf env (src p i x)) k
  | .add a b => addV (evalE p i env a) (evalE p i env b)
  | .min a b => minV (evalE p i env a) (evalE p i env b)

/-- The value of a script or template expression whose subscription exists. -/
def evalT (p : Prog) (i : Nat) (env : E) : TE → Val
  | .expr e => evalE p i env e
  | .sub s => valOf env (.sub i s)

/-- The names of the properties of object `r`. -/
def Prog.keys (p : Prog) (r : Nat) : List String := ((p.objs[r]?).map (·.fields.map Prod.fst)).getD []

/-- Whether object `r` is a state proxy. -/
def Prog.isProxy (p : Prog) (r : Nat) : Bool := ((p.objs[r]?).map (·.proxy)).getD false

/-- ReadNestedState step 2 (sec-readnestedstate): every property of proxy `r`, and of the objects found
    in this way, to the depth `f`. -/
def deep (p : Prog) (env : E) : Nat → Nat → List Src
  | 0, _ => []
  | f + 1, r => (p.keys r).flatMap fun k =>
      Src.field r k :: (match valOf env (.field r k) with
        | .obj r' => deep p env f r'
        | _ => [])

/-- ReadNestedState step 2 for a value that is a state proxy; nothing for other values. A path without
    repetitions has at most as many objects as the heap. -/
def nestedProxy (p : Prog) (env : E) : Val → List Src
  | .obj r => if p.isProxy r then deep p env p.objs.length r else []
  | _ => []

/-- ReadNestedState (sec-readnestedstate): the signals that it reads. -/
def nested (p : Prog) (env : E) : Val → List Src
  | .obj r =>
    if p.isProxy r then deep p env p.objs.length r
    else (p.keys r).flatMap fun k => nestedProxy p env (valOf env (.field r k))
  | _ => []

/-- Whether ReadNestedState is applied to the static dependency `x`
    (sec-legacytemplatedependencies). -/
def readsNested (c : Comp) (x : String) : Bool := c.props.contains x || c.imports.contains x

/-- The signals that the evaluation of a template expression of a marked legacy component reads
    (sec-legacytemplatedependencies). -/
def sigT (p : Prog) (i : Nat) (env : E) (e : Expr) : List Src :=
  e.refs.flatMap fun x => sig p i x ++
    (if e.hasMem && readsNested (p.comp i) x then nested p env (valOf env (src p i x)) else [])

/-- The signals that a reactive statement `$: x = e` reads (sec-legacy-reactive-client). -/
def sigR (p : Prog) (i : Nat) (env : E) (e : Expr) : List Src :=
  e.refs.flatMap fun x => sig p i x ++
    (if readsNested (p.comp i) x then nested p env (valOf env (src p i x)) else [])

/-- The signals that the evaluation of an expression in a function reads (sec-get). -/
def sigC (p : Prog) (i : Nat) (env : E) : Expr → List Src
  | .lit _ => []
  | .var x => sig p i x
  | .mem x k => sig p i x ++ (match valOf env (src p i x) with
      | .obj r => if p.isProxy r then [.field r k] else []
      | _ => [])
  | .add a b => sigC p i env a ++ sigC p i env b
  | .min a b => sigC p i env a ++ sigC p i env b

/-! ## Writes -/

/-- InternalSet step 1 on a cell (sec-internalset): `jsSet` with SafeEquals, or StrictEquals if
    `imm`. A location that does not exist is created. -/
def setCell (imm : Bool) (env : E) (s : Src) (v : Val) : Cell :=
  match env s with
  | some (.val old n) => let r := jsSet O imm (old, n) v; .val r.1 r.2
  | _ => .val v 0

/-- `x = v` in instance `i` (sec-legacyassign for legacy state). -/
def assignW (p : Prog) (i : Nat) (x : String) (v : Val) (env : E) : W :=
  match src p i x with
  | .raw j y => [(.raw j y, .val v 0)]
  | s => [(s, setCell (p.comp i).immutable env s v)]

/-- An assignment to property `k` of object `r`: a source with StrictEquals if `r` is a proxy. -/
def fieldW (p : Prog) (r : Nat) (k : String) (v : Val) (env : E) : W :=
  [(.field r k, if p.isProxy r then setCell true env (.field r k) v else .val v 0)]

/-- The invalidation of `x` after a mutation (sec-legacymutate step 3; legacy.state.import-mutation: an
    import has no equality of its own). -/
def invalidateW (p : Prog) (i : Nat) (x : String) (env : E) : W :=
  match src p i x with
  | .raw _ _ => []
  | s => [(s, setCell ((p.comp i).immutable && !(p.comp i).mutImport x) env s (valOf env s))]

/-- The writes of a store's `set`: the store, and the sources of its subscriptions that exist
    (sec-store-subscriptions). -/
def storeW (p : Prog) (s : String) (v : Val) (env : E) : W :=
  (.store s, .val v 0) :: (List.range p.insts.length).flatMap fun j =>
    if (env (.sub j s)).isSome then [(.sub j s, setCell false env (.sub j s) v)] else []

/-- The writes of a statement in instance `i`. -/
def stmtW (p : Prog) (i : Nat) : Stmt → E → W
  | .set x e, env => assignW p i x (evalE p i env e) env
  | .mut x k e, env =>
    match valOf env (src p i x) with
    | .obj r => seqW [fieldW p r k (evalE p i env e), invalidateW p i x] env
    | _ => []
  | .setStore s e, env => storeW p s (evalE p i env e) env
  | .setField r k e, env => fieldW p r k (evalE p i env e) env

/-- The creation of the subscription `$s` of instance `i` at its first read
    (sec-store-subscriptions). -/
def subW (i : Nat) (s : String) (env : E) : W :=
  if (env (.sub i s)).isSome then [] else [(.sub i s, .val (valOf env (.store s)) 0)]

/-- The calls logged so far. -/
def logOf (env : E) : List Call :=
  match env .log with
  | some (.log cs) => cs
  | _ => []

/-- A call is logged. -/
def logW (c : E → Call) (env : E) : W := [(.log, .log (logOf env ++ [c env]))]

/-- What the template of instance `i` shows. -/
def domOf (env : E) (i : Nat) : Option (List Val) :=
  match env (.dom i) with
  | some (.vals vs) => some vs
  | _ => none

/-- The call of a callback. -/
def callOf (p : Prog) (i : Nat) (k : Kind) (fn : Nat) (cb : CB) (env : E) : Call :=
  ⟨i, k, fn, cb.logs.map fun x => valOf env (src p i x), domOf env i⟩

/-- Steps 2 of the effects of sec-legacy-lifecycle-client: every callback of a list is called in
    order. The first one has number `n`. -/
def callsW (p : Prog) (i : Nat) (k : Kind) : Nat → List CB → List (E → W)
  | _, [] => []
  | n, cb :: cbs => logW (callOf p i k n cb) :: (cb.body.map (stmtW p i) ++ callsW p i k (n + 1) cbs)

/-! ## Registration -/

/-- The lists of callbacks of a component context (sec-legacy-lifecycle-registration). -/
structure Regs where
  before : List CB
  after : List CB
  mount : List CB

/-- Client or server. -/
inductive Side where
  | client
  | server
deriving DecidableEq, Repr

/-- What a script item does to the lists: on the client `beforeUpdate`, `afterUpdate` and `onMount`
    append to a list; on the server they do nothing (sec-legacy-lifecycle-server,
    lifecycle.onmount.server). -/
def register : Side → Regs → Item → Regs
  | .client, r, .before cb => { r with before := r.before ++ [cb] }
  | .client, r, .after cb => { r with after := r.after ++ [cb] }
  | .client, r, .mount cb => { r with mount := r.mount ++ [cb] }
  | _, r, _ => r

/-- The lists after the instance script. -/
def regs (sd : Side) (c : Comp) : Regs := c.script.foldl (register sd) ⟨[], [], []⟩

/-! ## Entries -/

/-- What an instance contributes to the tree (sec-legacy-lifecycle-client,
    sec-legacy-reactive-client): the derived of each prop (attribute number `k`), the version of the
    props, the instance script, the effect of each reactive statement, the `beforeUpdate` effect, the
    effect of the template, and the `onMount` and `afterUpdate` effects. -/
inductive Role where
  | prop (k : Nat)
  | ver
  | script
  | stmt (k : Nat)
  | before
  | tmpl
  | mount
  | after
deriving DecidableEq, Repr

/-- An entry: the parent instance, the instance and the role. -/
structure Lab where
  par : Option Nat
  i : Nat
  role : Role
deriving DecidableEq, Repr

/-- Whether a role is a user effect. -/
def Role.isUser : Role → Bool
  | .mount | .after => true
  | _ => false

/-- The entries of instance `i` created before its template: the deriveds of the props are read by the
    script, and the `beforeUpdate` effect is created after the script and the reactive statements. -/
def preE (p : Prog) (sd : Side) (par : Option Nat) (i : Nat) : List Lab :=
  let c := p.comp i
  (List.range (p.args i).length).map (fun k => ⟨par, i, .prop k⟩) ++
    ((if c.immutable then [⟨par, i, .ver⟩] else []) ++ (⟨par, i, .script⟩ ::
      ((List.range c.stmts.length).map (fun k => ⟨par, i, .stmt k⟩) ++
        (if (regs sd c).before.isEmpty then [] else [⟨par, i, .before⟩]))))

/-- The entries of instance `i` after those of its children. -/
def postE (p : Prog) (sd : Side) (par : Option Nat) (i : Nat) : List Lab :=
  let r := regs sd (p.comp i)
  ⟨par, i, .tmpl⟩ :: ((if r.mount.isEmpty then [] else [⟨par, i, .mount⟩]) ++
    (if r.after.isEmpty then [] else [⟨par, i, .after⟩]))

/-- The entries of a tree, in tree order. -/
def flat (p : Prog) (sd : Side) : Option Nat → Tree → List Lab
  | _, .nil => []
  | par, .node i ks nx =>
    preE p sd par i ++ (flat p sd (some i) ks ++ (postE p sd par i ++ flat p sd par nx))

/-- The entries of a program. -/
def Prog.entries (p : Prog) (sd : Side) : List Lab := flat p sd none p.tree

/-! ## What the entries read -/

/-- The attributes of instance `i` with the instance that evaluates them. -/
def argsAt (p : Prog) (l : Lab) : List (Nat × Expr) :=
  match l.par with
  | some q => (p.args l.i).map fun a => (q, a.2)
  | none => []

/-- The stores that the instance references. -/
def Comp.subs (c : Comp) : List String :=
  (c.script.flatMap fun | .letD _ te => te.subs | _ => []) ++ c.stmts.flatMap (·.2.subs) ++
    c.texts.flatMap TE.subs

/-- The names of the legacy state and of the implicitly declared bindings of an instance. -/
def stateNames (p : Prog) (i : Nat) : List String :=
  let c := p.comp i
  c.lets.filter (isLegacyState p i) ++ (c.stmts.map Prod.fst).filter c.implicit

/-- The signals that ReadNestedState of the props object reads (sec-readnestedstate; the props object is
    not a state proxy, so step 4 applies): those of the expression of every attribute, and, if its
    value is a state proxy, the state nested in it. -/
def propSignals (p : Prog) (l : Lab) (env : E) : List Src :=
  (argsAt p l).flatMap fun a => sigT p a.1 env a.2 ++ nestedProxy p env (evalE p a.1 env a.2)

/-- The **update signals** of an instance (sec-legacy-lifecycle-client): the sources that exist for its
    legacy state, its implicitly declared bindings and its store subscriptions, the signals of its
    props, or the version of the props in an immutable component, and the deriveds of its declared props
    (step 6 of sec-createlegacyprop), which an assignment or a mutation by the instance itself changes. In
    the model no parent binds a prop. -/
def updateSignals (p : Prog) (l : Lab) (env : E) : List Src :=
  ((stateNames p l.i).map (Src.var l.i) ++ (p.comp l.i).subs.map (Src.sub l.i)).filter
      (fun s => (env s).isSome) ++
    ((if (p.comp l.i).immutable then [Src.ver l.i] else propSignals p l env) ++
      (p.comp l.i).props.map (Src.prop l.i))

/-- The signals that the code of a callback reads. -/
def cbReads (p : Prog) (i : Nat) (env : E) (cb : CB) : List Src :=
  cb.logs.flatMap (sig p i) ++ cb.body.flatMap fun
    | .set _ e => sigC p i env e
    | .mut x _ e => sig p i x ++ sigC p i env e
    | .setStore _ e => sigC p i env e
    | .setField _ _ e => sigC p i env e

/-- Whether an entry stands for a derived (sec-createderived): that of a prop, or that of the version of the
    props of an immutable instance. -/
def Role.isDer : Role → Bool
  | .prop _ | .ver => true
  | _ => false

/-- The signals that the computation of a derived reads. -/
def derReads (p : Prog) (l : Lab) (env : E) : List Src :=
  match l.role with
  | .prop k => match (argsAt p l)[k]? with
    | some a => sigT p a.1 env a.2
    | none => []
  | .ver => (argsAt p l).flatMap fun a => sigT p a.1 env a.2
  | _ => []

/-- The signals that a run of an entry reads. The deriveds are not effects: nothing makes them run
    (`derGo` computes them). -/
def readsL (p : Prog) (sd : Side) (l : Lab) (env : E) : List Src :=
  let r := regs sd (p.comp l.i)
  match l.role with
  | .prop _ => []
  | .ver => []
  | .script => []
  | .stmt k => match (p.comp l.i).stmts[k]? with
    | some (_, .expr e) => sigR p l.i env e
    | some (_, .sub s) => [.sub l.i s]
    | none => []
  | .before => updateSignals p l env ++ r.before.flatMap (cbReads p l.i env)
  | .tmpl => (p.comp l.i).texts.flatMap fun
    | .expr e => sigT p l.i env e
    | .sub s => [.sub l.i s]
  | .mount => []
  | .after => updateSignals p l env ++ r.after.flatMap (cbReads p l.i env)

/-! ## What the entries do -/

/-- The subscription of a script or template expression. -/
def teSubW (i : Nat) (te : TE) (env : E) : W :=
  match te with
  | .expr _ => []
  | .sub s => subW i s env

/-- The location of a variable is created with the value of its initializer. -/
def declW (p : Prog) (i : Nat) (x : String) (te : TE) (env : E) : W := [(src p i x, .val (evalT p i env te) 0)]

/-- The assignment of a reactive statement `$: x = te`. -/
def stmtSetW (p : Prog) (i : Nat) (x : String) (te : TE) (env : E) : W := assignW p i x (evalT p i env te) env

/-- The template shows the values of its expressions. -/
def domW (p : Prog) (i : Nat) (env : E) : W := [(.dom i, .vals ((p.comp i).texts.map (evalT p i env)))]

/-- A script item: a declaration creates the location of its variable. -/
def itemW (p : Prog) (i : Nat) : Item → E → W
  | .letD x te, env => seqW [teSubW i te, declW p i x te] env
  | .imp x r, _ => [(src p i x, .val (.obj r) 0)]
  | _, _ => []

/-- The source of an implicitly declared binding is created when the script starts. -/
def implicitW (i : Nat) (y : String) (_ : E) : W := [(.var i y, .val .undef 0)]

/-- The derived of the prop with attribute `(q, e)` of name `x` (sec-createlegacyprop). -/
def propW (p : Prog) (i : Nat) (x : String) (a : Nat × Expr) (env : E) : W :=
  [(.prop i x, setCell (p.comp i).immutable env (.prop i x) (evalE p a.1 env a.2))]

/-- The values of the props. -/
def propVals (p : Prog) (l : Lab) (env : E) : List Val := (argsAt p l).map fun a => evalE p a.1 env a.2

/-- Whether the props changed since `prev` (sec-legacy-lifecycle-client, last paragraph): some value is
    not StrictEquals to the previous one. -/
def propsChanged : Option Cell → List Val → Bool
  | some (.vals old), vs => !(old.length == vs.length) || (old.zip vs).any fun (a, b) => !seq b a
  | _, _ => true

/-- The version of the props of an immutable instance changes only when the props changed. -/
def verW (p : Prog) (l : Lab) (env : E) : W :=
  if propsChanged (env (.prev l.i)) (propVals p l env) then
    [(.prev l.i, .vals (propVals p l env)),
     (.ver l.i, match env (.ver l.i) with
        | some (.val v n) => .val v (n + 1)
        | _ => .val (.num 0) 0)]
  else []

/-- The writes of a run of an entry. -/
def bodyL (p : Prog) (sd : Side) (l : Lab) (env : E) : W :=
  let c := p.comp l.i
  match l.role with
  | .prop k => match (p.args l.i)[k]?, (argsAt p l)[k]? with
    | some (x, _), some a => propW p l.i x a env
    | _, _ => []
  | .ver => verW p l env
  | .script =>
    seqW (logW (fun env => ⟨l.i, .script, 0, [], domOf env l.i⟩) ::
      (((c.stmts.map Prod.fst).filter c.implicit).map (implicitW l.i) ++ c.script.map (itemW p l.i))) env
  | .stmt k => match c.stmts[k]? with
    | some (x, te) => seqW [teSubW l.i te, stmtSetW p l.i x te] env
    | none => []
  | .before => seqW (callsW p l.i .before 0 (regs sd c).before) env
  | .tmpl => seqW (c.texts.map (teSubW l.i) ++ [domW p l.i]) env
  | .mount => seqW (callsW p l.i .mount 0 (regs sd c).mount) env
  | .after => seqW (callsW p l.i .after 0 (regs sd c).after) env

/-! ## Deriveds -/

/-- The deriveds of a program, in tree order: the derived of a prop comes after those that it reads. -/
def derLabs (p : Prog) : List Lab := (p.entries .client).filter (·.role.isDer)

/-- Whether a derived has been computed. -/
def derDone (p : Prog) (l : Lab) (env : E) : Bool :=
  match l.role with
  | .prop k => match (p.args l.i)[k]? with
    | some (x, _) => (env (.prop l.i x)).isSome
    | none => false
  | .ver => (env (.prev l.i)).isSome
  | _ => false

/-- Whether a derived is computed again: it was computed, and a signal that it read is in `ch`. `env0` has
    the values of its last computation. -/
def trig (p : Prog) (env0 : E) (ch : List Src) (l : Lab) : Bool :=
  derDone p l env0 && (derReads p l env0).any fun s => decide (s ∈ ch)

/-- The deriveds `ls` after the signals `ch` have changed: those that read one of them are computed again, and
    a derived that gets another value changes too. -/
def derGo (p : Prog) (env0 : E) : List Lab → List Src → E → W
  | [], _, _ => []
  | l :: ls, ch, env =>
    if trig p env0 ch l then
      bodyL p .client l env ++
        derGo p env0 ls (ch ++ changed env (bodyL p .client l env)) (applyW env (bodyL p .client l env))
    else derGo p env0 ls ch env

/-- The writes `ws`, made from `env` by a run of an effect or by an event, with the changes of the deriveds
    that they cause. MarkReactions (sec-markreactions) reaches the effects that depend on such a derived as
    part of the write, so these changes belong to the code that made the writes: it does not mark the effect
    that runs this code (step 1.a), neither directly nor through a derived. -/
def total (p : Prog) (env : E) (ws : W) : W :=
  ws ++ derGo p env (derLabs p) (changed env ws) (applyW env ws)

/-- The writes of a run of an entry on the client, with those of the deriveds. -/
def bodyT (p : Prog) (l : Lab) (env : E) : W :=
  if l.role.isDer then bodyL p .client l env else total p env (bodyL p .client l env)

/-! ## Runs of a program -/

/-- The system of effects of a program on the client. -/
def sysOf (p : Prog) : Sys Src Cell where
  n := (p.entries .client).length
  user e := (((p.entries .client)[e]?).map (·.role.isUser)).getD false
  once e := (((p.entries .client)[e]?).map (·.role == .script)).getD false
  reads e env := match (p.entries .client)[e]? with
    | some l => readsL p .client l env
    | none => []
  body e env := match (p.entries .client)[e]? with
    | some l => bodyT p l env
    | none => []

/-- The locations before `mount`: the stores and the objects. -/
def Prog.env0 (p : Prog) : E := fun s =>
  match s with
  | .store s => (p.stores.lookup s).map fun v => .val v 0
  | .field r k => ((p.objs[r]?).bind fun o => o.fields.lookup k).map fun v => .val v 0
  | _ => none

/-- An event: a call of handler `h` of instance `i`, or statements of another module. -/
inductive Ev where
  | call (i h : Nat)
  | ext (ss : List Stmt)
deriving DecidableEq, Repr, Lean.FromJson

/-- The statements of an event with the instance whose variables they use. -/
def evStmts (p : Prog) : Ev → Nat × List Stmt
  | .call i h => (i, ((p.comp i).handlers[h]?).getD [])
  | .ext ss => (p.insts.length, ss)

/-- The writes of the statements of an event. -/
def evW0 (p : Prog) (ev : Ev) (env : E) : W :=
  seqW ((evStmts p ev).2.map (stmtW p (evStmts p ev).1)) env

/-- The writes of an event, with those of the deriveds. -/
def evW (p : Prog) (ev : Ev) (env : E) : W := total p env (evW0 p ev env)

abbrev St := MState Src Cell

/-- The state after `mount` returns, before the first flush. -/
def Prog.mounted (p : Prog) : St := creation (sysOf p) (start p.env0)

/-- An event. -/
def Prog.event (p : Prog) (ev : Ev) (st : St) : St := external (sysOf p) (evW p ev st.env) st

/-- A flush of at most `f` batches. -/
def Prog.flush (p : Prog) (f : Nat) (st : St) : St := Pkg91AnnexBLegacy13.flush (sysOf p) f st

/-- The states after `mount` and its flush, and after each event and its flush. -/
def states (p : Prog) (f : Nat) : St → List Ev → List St
  | _, [] => []
  | st, ev :: evs => let st' := p.flush f (p.event ev st); st' :: states p f st' evs

/-! ## Server rendering -/

/-- Server rendering (sec-legacy-lifecycle-server): the instances run in tree order, each entry once,
    without effects; the entries are those of the lists that the server versions of the lifecycle
    functions leave. -/
def Prog.server (p : Prog) : E :=
  (p.entries .server).foldl (fun env l => applyW env (bodyL p .server l env)) p.env0

end SvelteLegacy.Pkg91AnnexBLegacy13
