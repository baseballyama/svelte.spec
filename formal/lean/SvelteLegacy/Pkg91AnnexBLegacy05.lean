/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-05): assignment to the context bindings of
  each blocks in legacy mode (sec-legacy-each-item-assignment): IsLegacyState (sec-islegacystate),
  EachCollectionBindings (sec-eachcollectionbindings), LegacyEachItemAssign
  (sec-legacyeachitemassign), and the update of the reactive statements and of the template that
  follows.

  A component (`Comp`) is a list of declarations, a list of reactive statements and a template of
  texts, buttons with handlers, inputs with `bind:value` and nested each blocks, over a small
  language of values, objects by reference and expressions. The static semantics is computed from
  that syntax: name resolution with shadowing, IsLegacyState, the implicitly declared bindings
  (`implicitDeclarations`) and the dependencies of the statements (`stmtOf`). At run time, the
  bindings are the versioned sources of `jsSet` (sec-internalset step 1 with SafeEquals), the
  statements run in the flush of `SvelteLegacy.Flush`, and the template is a tree in which a text
  is evaluated again only when a binding it references is invalidated
  (sec-legacytemplatedependencies).

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.LegacyFullProps

namespace SvelteLegacy.Pkg91AnnexBLegacy05

open SvelteCore

/-! ## Values, objects, expressions -/

/-- The values of the model: undefined, integers, strings, functions of two parameters that
    return the parameter number `k` (0 or 1), and references to objects of the heap. -/
inductive Val where
  | undef
  | num (n : Int)
  | str (s : String)
  | fn (k : Nat)
  | ref (r : Nat)
deriving DecidableEq, Repr, Inhabited

/-- The heap: object `r` is the list of its properties. An array has the keys `"0"`, `"1"`, ... -/
abbrev Heap := List (List (String × Val))

/-- ECMA-262 Get on object `r`: the value of property `k`, or undefined. -/
def Heap.get (h : Heap) (r : Nat) (k : String) : Val :=
  (((h[r]?).getD []).lookup k).getD .undef

/-- An object with property `k` set to `v`. -/
def setProp : List (String × Val) → String → Val → List (String × Val)
  | [], k, v => [(k, v)]
  | p :: t, k, v => if p.1 = k then (k, v) :: t else p :: setProp t k v

/-- ECMA-262 Set(object `r`, `k`, `v`, true) on an ordinary object. -/
def Heap.put (h : Heap) (r : Nat) (k : String) (v : Val) : Heap :=
  h.modify r fun o => setProp o k v

/-- ECMA-262 Type of the values of the model (a function is an object). -/
def valTypeOf : Val → JsType
  | .undef => .undefined
  | .num _ => .number
  | .str _ => .string
  | .fn _ => .object
  | .ref _ => .object

/-- The runtime oracle of the model's values: only `typeOf` and `isStrictlyEqual`, which the
    equality of legacy sources uses (sec-legacy-state-runtime), are used; every operation that
    would run JavaScript throws. -/
def O : JsOracle Val Unit where
  undefined := .undef
  null := .undef
  ofBool b := .num (if b then 1 else 0)
  ofString := .str
  ofNat n := .num n
  ofHost := .ref
  toHost? _ := none
  intrinsic _ := .undef
  typeOf := valTypeOf
  toBoolean v := decide (v ≠ .undef)
  isStrictlyEqual a b := decide (a = b)
  sameValue a b := decide (a = b)
  sameValueZero a b := decide (a = b)
  isCallable _ _ := false
  isArray _ _ := false
  evaluate _ _ := throwThe Val .undef
  execute _ _ := throwThe Val .undef
  instantiate _ _ := throwThe Val .undef
  bindPattern _ _ _ := throwThe Val .undef
  bindParameters _ _ _ := throwThe Val .undef
  call _ _ _ _ := throwThe Val .undef
  get _ _ _ := throwThe Val .undef
  set _ _ _ _ := throwThe Val .undef
  toStr _ _ := throwThe Val .undef
  listFromArrayLike _ _ := throwThe Val .undef
  ownEntries _ _ := throwThe Val .undef

/-- Reading the property chain `ks` of `v`: `none` is a thrown TypeError (a property of
    undefined). -/
def walk (h : Heap) : Val → List String → Option Val
  | v, [] => some v
  | .undef, _ :: _ => none
  | .ref r, k :: ks => walk h (h.get r k) ks
  | _, _ :: ks => walk h .undef ks

/-- The place (object and key) that the member expression with the property chain `ks` on the
    value `v` denotes; `none` when evaluating it, or assigning to it, throws. -/
def placeOf (h : Heap) : Val → List String → Option (Nat × String)
  | .ref r, [k] => if r < h.length then some (r, k) else none
  | .ref r, k :: k' :: ks => placeOf h (h.get r k) (k' :: ks)
  | _, _ => none

/-- Expressions: a member expression `root.k1.k2...`, or a call `f(a, b)` of a function of two
    parameters. -/
inductive Expr where
  | path (root : String) (keys : List String)
  | call (f : String) (a b : Expr)
deriving DecidableEq, Repr, Inhabited

/-- The names referenced by identifiers in an expression, in source order. -/
def Expr.refs : Expr → List String
  | .path r _ => [r]
  | .call f a b => f :: (a.refs ++ b.refs)

/-- Evaluate(e) in the environment `ρ` (`none`: a thrown exception). -/
def evalE (ρ : String → Option Val) (h : Heap) : Expr → Option Val
  | .path r ks => (ρ r).bind fun v => walk h v ks
  | .call f a b =>
    match ρ f, evalE ρ h a, evalE ρ h b with
    | some (.fn k), some x, some y => some (if k = 0 then x else y)
    | _, _, _ => none

/-- EachCollectionToList (sec-eachcollectiontolist) on the values of the model: the elements of an
    array. -/
def itemsOf (h : Heap) : Val → List Val
  | .ref r => ((h[r]?).getD []).map Prod.snd
  | _ => []

/-! ## Components -/

/-- The place in an item that a binding of a context pattern is destructured from
    (sec-legacyeachitemassign step 2): the property path `keys` (empty for an identifier), and the
    default value, a number, of the pattern `x = d` (each.context-pattern). -/
structure Acc where
  keys : List String
  dflt : Option Int := none
deriving DecidableEq, Repr, Inhabited

/-- The value of the binding whose place holds `v`: the default value for undefined
    (each.context-pattern). -/
def Acc.fill (p : Acc) : Val → Val
  | .undef => match p.dflt with
    | some d => .num d
    | none => .undef
  | v => v

/-- How an instance binding is declared (sec-islegacystate step 4). -/
inductive DKind where
  | let_ | const_ | var_ | func | class_ | import_
deriving DecidableEq, Repr, Inhabited

/-- A declaration of the instance script: `prop` for `export let`; `val` is the value after the
    instance script (for a prop, the value the parent passes). -/
structure Decl where
  name : String
  kind : DKind
  prop : Bool
  val : Val
deriving DecidableEq, Repr, Inhabited

/-- A reactive statement: `$: x = e`, whose body is an assignment expression, `$: { x = e }`,
    whose body is not, or `$: console.log(i, e)`. -/
inductive Stmt where
  | assign (x : String) (e : Expr)
  | block (x : String) (e : Expr)
  | log (e : Expr)
deriving DecidableEq, Repr, Inhabited

/-- The right-hand side of an assignment: `= v`, or `+= k`. -/
inductive Rhs where
  | const (v : Val)
  | inc (k : Nat)
deriving DecidableEq, Repr, Inhabited

/-- An assignment `root.k1.k2... = rhs` (an assignment to the binding itself when `keys` is
    empty, a mutation otherwise). -/
structure Op where
  root : String
  keys : List String
  rhs : Rhs
deriving DecidableEq, Repr, Inhabited

/-- A template: a list of nodes, each followed by the rest of its fragment. `text e` is
    `{s(e)}` with a function `s` of the module script, so that it is a call with static
    dependencies (sec-legacytemplatedependencies); `button ops` a button whose click handler makes
    the assignments `ops`; `input root keys` an input with `bind:value={root.k1...}`;
    `each coll pat key body` is `{#each coll as pat (key)}body{/each}`, where `pat` lists the names
    of the context pattern with the place of each (`[(x, ⟨[], none⟩)]` for an identifier), and
    `key` is the property path of the key expression on the item (`none`: no key). -/
inductive Tpl where
  | nil
  | text (e : Expr) (next : Tpl)
  | button (ops : List Op) (next : Tpl)
  | input (root : String) (keys : List String) (next : Tpl)
  | each (coll : Expr) (pat : List (String × Acc)) (key : Option (List String))
    (body next : Tpl)
deriving DecidableEq, Repr, Inhabited

/-- A legacy component, with the heap of the objects its values refer to. -/
structure Comp where
  decls : List Decl
  stmts : List Stmt
  tpl : Tpl
  heap : Heap
deriving Repr, Inhabited

/-! ## Static semantics -/

/-- The declaration of the instance binding `n`. -/
def Comp.decl? (c : Comp) (n : String) : Option Decl := c.decls.find? (·.name == n)

/-- Whether the instance script declares `n`. -/
def Comp.declared (c : Comp) (n : String) : Bool := (c.decl? n).isSome

/-- The declaration kind of `n`. -/
def Comp.kindOf (c : Comp) (n : String) : Option DKind := (c.decl? n).map (·.kind)

/-- Whether `n` is a prop (sec-legacy-props). -/
def Comp.isProp (c : Comp) (n : String) : Bool := ((c.decl? n).map (·.prop)).getD false

/-- The left-hand sides of the reactive statements whose body is an assignment expression
    (sec-legacy-reactive-implicit). -/
def Comp.lhs (c : Comp) : List String :=
  c.stmts.filterMap fun | .assign x _ => some x | _ => none

/-- Whether `n` is implicitly declared by a reactive statement (sec-legacy-reactive-implicit). -/
def Comp.implicit (c : Comp) (n : String) : Bool :=
  (implicitDeclarations c.lhs c.declared).contains n

/-- Whether `n` resolves to a binding of the component. -/
def Comp.known (c : Comp) (n : String) : Bool := c.declared n || c.implicit n

/-- What the syntax says about the body of a statement (sec-legacy-reactive-dependencies): the
    target of `=` is an excluded reference. -/
def Stmt.reactiveRefs : Stmt → ReactiveRefs
  | .assign x e | .block x e => { refs := (x, true) :: e.refs.map (·, false), targets := [x] }
  | .log e => { refs := e.refs.map (·, false), targets := [] }

/-- The statement at source position `i` with its dependencies and assignments (`stmtOf`). -/
def Comp.rstmt (c : Comp) (s : Stmt) (i : Nat) : RStmt := stmtOf i c.known s.reactiveRefs

/-- The reactive statements in source order (sec-orderreactivestatements). -/
def Comp.rstmts (c : Comp) : List RStmt := c.stmts.zipIdx.map fun (s, i) => c.rstmt s i

/-- The reactive statements in the order in which they run (OrderReactiveStatements,
    sec-orderreactivestatements); empty when the compiler rejects the component. -/
def Comp.order (c : Comp) : List RStmt :=
  match orderReactiveStatements c.rstmts with
  | .ok o => o
  | .error _ => []

/-- The scope of an each block of the template: `pos` is its position in the template (its
    identity), `coll` its collection expression and `pat` its context pattern
    (sec-legacy-each-item-assignment). -/
structure SFrame where
  pos : List Nat
  coll : Expr
  pat : List (String × Acc)
deriving DecidableEq, Repr, Inhabited

/-- A binding: an instance binding, or a binding declared by the context pattern of the each block
    at a position. -/
inductive Bind where
  | inst (n : String)
  | ctx (pos : List Nat) (n : String)
deriving DecidableEq, Repr, Inhabited

/-- Whether the context pattern of the block declares `n`. -/
def SFrame.declares (f : SFrame) (n : String) : Bool := (f.pat.lookup n).isSome

/-- ResolveBinding (sec-resolvebinding) of `n` in the scope of the each blocks `scope`, innermost
    first: a context binding shadows the bindings outside its block. -/
def resolve : List SFrame → String → Bind
  | [], n => .inst n
  | f :: fs, n => if f.declares n then .ctx f.pos n else resolve fs n

/-- The dependencies of the last reactive statement, in source order, whose body is an assignment
    expression that assigns `x` (step 2.c of sec-eachcollectionbindings). -/
def Comp.lastDeps (c : Comp) (x : String) : List String :=
  c.stmts.zipIdx.foldl (fun acc (s, i) =>
    match s with
    | .assign y _ => if y = x then (c.rstmt s i).deps else acc
    | _ => acc) []

/-- The bindings that Add visits after `b` (step 2.c of sec-eachcollectionbindings): for an
    implicitly declared binding, the dependencies of the last statement that assigns it; for every
    other binding, none. -/
def Comp.follow (c : Comp) : Bind → List Bind
  | .inst n => if c.implicit n then (c.lastDeps n).map .inst else []
  | .ctx _ _ => []

/-- The steps Add(b) of EachCollectionBindings (sec-eachcollectionbindings step 2), with the list
    `result` passed explicitly and a fuel argument (`addAll_spec` proves that the fuel of
    `eachCollectionBindings` suffices). -/
def addB {α : Type} [DecidableEq α] (next : α → List α) : Nat → List α → α → List α
  | 0, res, _ => res
  | k + 1, res, b => if b ∈ res then res else (next b).foldl (addB next k) (res ++ [b])

/-- Whether `b` is declared by a function declaration (step 3 of sec-eachcollectionbindings). -/
def Comp.isFunc (c : Comp) : Bind → Bool
  | .inst n => c.kindOf n == some .func
  | .ctx _ _ => false

/-- The bindings referenced by the collection expression of block `f`, which is evaluated in the
    scope `outer` around the block, except function declarations (step 3 of
    sec-eachcollectionbindings). -/
def Comp.direct (c : Comp) (f : SFrame) (outer : List SFrame) : List Bind :=
  (f.coll.refs.map (resolve outer)).filter fun b => !c.isFunc b

/-- The fuel of Add: more than the number of bindings it can visit. -/
def Comp.fuel (c : Comp) (start : List Bind) : Nat :=
  (start ++ c.lhs.flatMap fun x => (c.lastDeps x).map Bind.inst).length + 1

/-- EachCollectionBindings of the block `f` inside the blocks `outer`
    (sec-eachcollectionbindings). -/
def Comp.eachCollectionBindings (c : Comp) (f : SFrame) (outer : List SFrame) : List Bind :=
  (c.direct f outer).foldl (addB c.follow (c.fuel (c.direct f outer))) []

/-- The bindings that step 3 of LegacyEachItemAssign invalidates (sec-legacyeachitemassign) for a
    block: those of EachCollectionBindings of the block and of the blocks that enclose it. The
    list is the scope of the item, the block first. -/
def Comp.itemBindings (c : Comp) : List SFrame → List Bind
  | [] => []
  | f :: outer => c.eachCollectionBindings f outer ++ c.itemBindings outer

/-- A place of the template that references bindings: the names referenced and, for an assignment
    or a `bind:`, its target with whether it is a member expression. -/
structure Site where
  scope : List SFrame
  refs : List String
  target : Option (String × Bool)
deriving DecidableEq, Repr, Inhabited

/-- The position of the next node of the same fragment. -/
def bump : List Nat → List Nat
  | [] => []
  | n :: t => (n + 1) :: t

/-- The assignment that a `bind:value={root.k1...}` makes for the event value `v`
    (sec-legacyeachitemassign: "or binding with bind:"). -/
def bindOp (root : String) (keys : List String) (v : Val) : Op := { root, keys, rhs := .const v }

/-- The site of an assignment. -/
def opSite (scope : List SFrame) (o : Op) : Site :=
  { scope, refs := [o.root], target := some (o.root, !o.keys.isEmpty) }

/-- The sites of a template (the references of sec-islegacystate, "anywhere in the template"),
    from position `pos` in the scope `scope`. -/
def sites : Tpl → List Nat → List SFrame → List Site
  | .nil, _, _ => []
  | .text e nx, pos, sc => { scope := sc, refs := e.refs, target := none } :: sites nx (bump pos) sc
  | .button ops nx, pos, sc => ops.map (opSite sc) ++ sites nx (bump pos) sc
  | .input r ks nx, pos, sc => opSite sc (bindOp r ks .undef) :: sites nx (bump pos) sc
  | .each e p _ b nx, pos, sc =>
    { scope := sc, refs := e.refs, target := none } ::
      (sites b (0 :: pos) (⟨pos, e, p⟩ :: sc) ++ sites nx (bump pos) sc)

/-- The each blocks of a template, each with the blocks around it, innermost first. -/
def blocks : Tpl → List Nat → List SFrame → List (SFrame × List SFrame)
  | .nil, _, _ => []
  | .text _ nx, pos, sc => blocks nx (bump pos) sc
  | .button _ nx, pos, sc => blocks nx (bump pos) sc
  | .input _ _ nx, pos, sc => blocks nx (bump pos) sc
  | .each e p _ b nx, pos, sc =>
    (⟨pos, e, p⟩, sc) :: (blocks b (0 :: pos) (⟨pos, e, p⟩ :: sc) ++ blocks nx (bump pos) sc)

/-- The sites of the template of a component. -/
def Comp.sites (c : Comp) : List Site := Pkg91AnnexBLegacy05.sites c.tpl [0] []

/-- The each blocks of the template of a component. -/
def Comp.blocks (c : Comp) : List (SFrame × List SFrame) := Pkg91AnnexBLegacy05.blocks c.tpl [0] []

/-- Whether the instance binding `n` is updated (sec-legacy-terminology): the root of the target
    of an assignment or a `bind:` anywhere in the component. -/
def Comp.updated (c : Comp) (n : String) : Bool :=
  (c.sites.any fun s => match s.target with
    | some (r, _) => resolve s.scope r == .inst n
    | none => false) ||
  c.rstmts.any fun r => r.assigns.contains n

/-- Whether `n` has a reference in the template (sec-islegacystate step 3.a). -/
def Comp.inTemplate (c : Comp) (n : String) : Bool :=
  c.sites.any fun s => s.refs.any fun r => resolve s.scope r == .inst n

/-- Whether `n` has a reference in a reactive statement (sec-islegacystate step 3.b). -/
def Comp.inStatement (c : Comp) (n : String) : Bool :=
  c.stmts.any fun s => s.reactiveRefs.refs.any fun p => p.1 == n

/-- Whether one of the context bindings of block `f` is updated (`onlyMutated` false,
    sec-islegacystate step 4.a) or mutated (`onlyMutated` true, step 4.b). -/
def Comp.ctxUpdated (c : Comp) (onlyMutated : Bool) (f : SFrame) : Bool :=
  c.sites.any fun s => match s.target with
    | some (r, m) => (!onlyMutated || m) && resolve s.scope r == .ctx f.pos r
    | none => false

/-- Step 4 of IsLegacyState without its condition on the declaration (sec-islegacystate). -/
def Comp.eachState (c : Comp) (n : String) : Bool :=
  c.blocks.any fun (f, outer) =>
    (c.ctxUpdated false f && (f.coll.refs.any fun r => resolve outer r == .inst n)) ||
    (c.ctxUpdated true f && (c.eachCollectionBindings f outer).contains (.inst n))

/-- IsLegacyState (sec-islegacystate): step 2 excludes props, implicitly declared bindings and
    imports. -/
def isLegacyState (c : Comp) (n : String) : Bool :=
  c.declared n && !c.isProp n && !c.implicit n && c.kindOf n != some .import_ &&
    ((c.updated n && (c.inTemplate n || c.inStatement n)) ||
      ((c.kindOf n == some .let_ || c.kindOf n == some .const_ || c.kindOf n == some .var_) &&
        c.eachState n))

/-- The classification of the reference implementation (svelte 5.59.2), which differs from
    `isLegacyState` in step 4.a: it excludes only imports and functions, so that a class
    declaration becomes legacy state (the NOTE of sec-islegacystate,
    legacy.state.each-item-class). -/
def refLegacyState (c : Comp) (n : String) : Bool :=
  isLegacyState c n || (c.kindOf n == some .class_ && !c.isProp n && c.eachState n)

/-! ## Run-time semantics -/

/-- A component with a classification of its bindings: `isLegacyState c` for the specification.
    `viaSource` is whether the bindings classified as legacy state are read from their sources, as
    sec-legacy-state-runtime says; with `viaSource` false every binding is read as the value of its
    declaration, as in JavaScript (used to state legacy.state.each-item-class). `classSource` is
    whether the declaration of a class creates a source, as sec-legacy-state-runtime says of every
    declaration of legacy state; it does not in the reference implementation. -/
structure Cfg where
  c : Comp
  state : String → Bool
  viaSource : Bool := true
  classSource : Bool := true

/-- The configuration of the specification (sec-islegacystate). -/
def specCfg (c : Comp) : Cfg := { c, state := isLegacyState c }

/-- Whether the binding is held in a source: legacy state, an implicitly declared reactive binding
    or a prop (step 3 of sec-legacyeachitemassign). -/
def Cfg.reactive (g : Cfg) (n : String) : Bool := g.state n || g.c.implicit n || g.c.isProp n

/-- The value and the number of invalidations of a binding (`LegacyFull.jsSet`). -/
abbrev VV := Val × Nat

/-- Two states of a source are the same when the source was not invalidated in between. -/
def veq (a b : VV) : Bool := a.2 == b.2

/-- Reading the binding `n`, which holds `v`. A binding classified as legacy state is read from
    its source (sec-legacy-state-runtime); when the declaration of a class did not create one, that
    read yields undefined (the NOTE of sec-islegacystate). -/
def Cfg.readAs (g : Cfg) (n : String) (v : Val) : Val :=
  if g.viaSource && !g.classSource && g.state n && g.c.kindOf n == some .class_ then .undef else v

/-- One iteration of an each block in the DOM: the collection it was rendered from, its index, its
    item, its key, whether the last update invalidated the item (`inv`), and the index that the
    iteration had before the last update (`prev`). -/
structure Iter where
  coll : Val
  idx : Nat
  item : Val
  key : Val
  inv : Bool
  prev : Nat
deriving DecidableEq, Repr, Inhabited

/-- An iteration together with its block. -/
structure RFrame where
  sf : SFrame
  it : Iter
deriving DecidableEq, Repr, Inhabited

/-- The scope of a list of iterations. -/
def scopeOf (fs : List RFrame) : List SFrame := fs.map (·.sf)

/-- The identity of the innermost iteration of `fs`: the positions of the blocks and the indices. -/
def ipath (fs : List RFrame) : List (List Nat × Nat) := fs.map fun f => (f.sf.pos, f.it.idx)

/-- The identity that the innermost iteration of `fs` had before the last update. -/
def ppath (fs : List RFrame) : List (List Nat × Nat) := fs.map fun f => (f.sf.pos, f.it.prev)

/-- The key of an item (sec-each-block-runtime): the index without a key expression. -/
def keyOf (h : Heap) (q : Option (List String)) (i : Nat) (x : Val) : Val :=
  match q with
  | none => .num i
  | some ks => (walk h x ks).getD .undef

/-- Whether the key expression throws for no item and no key occurs twice (each.key.duplicate). -/
def keysOk (h : Heap) (q : Option (List String)) (xs : List Val) : Bool :=
  match q with
  | none => true
  | some ks => (xs.all fun x => (walk h x ks).isSome) &&
      decide ((xs.map fun x => (walk h x ks).getD .undef).Nodup)

/-- A new iteration. -/
def Iter.new (h : Heap) (q : Option (List String)) (v : Val) (i : Nat) (x : Val) : Iter :=
  ⟨v, i, x, keyOf h q i x, false, i⟩

/-- The value of the name `n` in the iterations `fs` and the instance environment `ρ`. A context
    binding is the property path of the pattern on the item, or its default value. -/
def lookupR (ρ : String → Val) (h : Heap) : List RFrame → String → Option Val
  | [], n => some (ρ n)
  | f :: fs, n =>
    match f.sf.pat.lookup n with
    | some p => (walk h f.it.item p.keys).map p.fill
    | none => lookupR ρ h fs n

/-- Whether a value is an object (or a function): a source that holds it is invalidated when it is
    set to its own value (sec-safeequals). -/
def isObj : Val → Bool
  | .ref _ | .fn _ => true
  | _ => false

/-- Evaluation of a template expression in the iterations `fs`. -/
def evalT (ρ : String → Val) (h : Heap) (fs : List RFrame) (e : Expr) : Option Val :=
  evalE (lookupR ρ h fs) h e

/-- Whether an update invalidated the binding that `n` denotes: `inv` for the instance bindings,
    and the item of the iteration for a context binding. -/
def hitName (inv : String → Bool) : List RFrame → String → Bool
  | [], n => inv n
  | f :: fs, n => if f.sf.declares n then f.it.inv else hitName inv fs n

/-- Whether one of the static dependencies of `e` was invalidated
    (sec-legacytemplatedependencies). -/
def hit (inv : String → Bool) (fs : List RFrame) (e : Expr) : Bool := e.refs.any (hitName inv fs)

/-- The DOM of a template: the values shown by the texts and the inputs (`none`: the evaluation
    threw), and the iterations of the each blocks (`ok` false: the collection expression threw). -/
inductive Dom where
  | nil
  | leaf (v : Option Val) (next : Dom)
  | btn (next : Dom)
  | each (ok : Bool) (its : List (Iter × Dom)) (next : Dom)
deriving Inhabited

/-- Instantiation of a template (sec-each-block-runtime). -/
def mountT (ρ : String → Val) (h : Heap) : Tpl → List Nat → List RFrame → Dom
  | .nil, _, _ => .nil
  | .text e nx, pos, fs => .leaf (evalT ρ h fs e) (mountT ρ h nx (bump pos) fs)
  | .button _ nx, pos, fs => .btn (mountT ρ h nx (bump pos) fs)
  | .input r ks nx, pos, fs => .leaf (evalT ρ h fs (.path r ks)) (mountT ρ h nx (bump pos) fs)
  | .each e p q b nx, pos, fs =>
    match evalT ρ h fs e with
    | none => .each false [] (mountT ρ h nx (bump pos) fs)
    | some v =>
      if keysOk h q (itemsOf h v) = false then .each false [] (mountT ρ h nx (bump pos) fs) else
      .each true
        ((itemsOf h v).zipIdx.map fun (x, i) =>
          let it : Iter := .new h q v i x
          (it, mountT ρ h b (0 :: pos) (⟨⟨pos, e, p⟩, it⟩ :: fs)))
        (mountT ρ h nx (bump pos) fs)

/-- Whether the source of an item that held `old` is invalidated by the new item `new`
    (InternalSet step 1 with SafeEquals, sec-each-block-runtime, sec-internalset). -/
def itemChanged (old new : Val) : Bool := assignInvalidates O false old new

/-- The update of a template after a flush that invalidated the instance bindings `inv` and the
    items `cinv` (identified by `ipath`): a text or an input is evaluated again when one of its
    static dependencies was invalidated, and an each block when one of those of its collection
    expression was, which gives each iteration its new item and index: an item continues the
    iteration that has its key, or a new one (sec-each-block-runtime). An iteration whose item was
    invalidated through one of its context bindings is found by the index that it had. -/
def updateT (ρ : String → Val) (h : Heap) (inv : String → Bool)
    (cinv : List (List (List Nat × Nat))) : Tpl → List Nat → List RFrame → Dom → Dom
  | .nil, _, _, _ => .nil
  | .text e nx, pos, fs, .leaf old nd =>
    .leaf (if hit inv fs e then evalT ρ h fs e else old) (updateT ρ h inv cinv nx (bump pos) fs nd)
  | .button _ nx, pos, fs, .btn nd => .btn (updateT ρ h inv cinv nx (bump pos) fs nd)
  | .input r ks nx, pos, fs, .leaf old nd =>
    .leaf (if hit inv fs (.path r ks) then evalT ρ h fs (.path r ks) else old)
      (updateT ρ h inv cinv nx (bump pos) fs nd)
  | .each e p q b nx, pos, fs, .each ok its nd =>
    if hit inv fs e then
      match evalT ρ h fs e with
      | none => .each false [] (updateT ρ h inv cinv nx (bump pos) fs nd)
      | some v =>
        if keysOk h q (itemsOf h v) = false then
          .each false [] (updateT ρ h inv cinv nx (bump pos) fs nd)
        else
        .each true
          ((itemsOf h v).zipIdx.map fun (x, i) =>
            match its.find? (fun y => y.1.key == keyOf h q i x) with
            | some (o, d) =>
              let it : Iter := ⟨v, i, x, keyOf h q i x, itemChanged o.item x ||
                (isObj x && cinv.contains ((pos, o.idx) :: ppath fs)), o.idx⟩
              (it, updateT ρ h inv cinv b (0 :: pos) (⟨⟨pos, e, p⟩, it⟩ :: fs) d)
            | none =>
              let it : Iter := .new h q v i x
              (it, mountT ρ h b (0 :: pos) (⟨⟨pos, e, p⟩, it⟩ :: fs)))
          (updateT ρ h inv cinv nx (bump pos) fs nd)
    else
      .each ok
        (its.map fun (o, d) =>
          let it : Iter :=
            { o with
              inv := isObj o.item && cinv.contains ((pos, o.idx) :: ppath fs), prev := o.idx }
          (it, updateT ρ h inv cinv b (0 :: pos) (⟨⟨pos, e, p⟩, it⟩ :: fs) d))
        (updateT ρ h inv cinv nx (bump pos) fs nd)
  | t, pos, fs, _ => mountT ρ h t pos fs

/-- The texts and inputs of a DOM in document order: the iterations around each, its expression
    and the value it shows. -/
def leaves : Tpl → List Nat → List RFrame → Dom → List (List RFrame × Expr × Option Val)
  | .text e nx, pos, fs, .leaf v nd => (fs, e, v) :: leaves nx (bump pos) fs nd
  | .button _ nx, pos, fs, .btn nd => leaves nx (bump pos) fs nd
  | .input r ks nx, pos, fs, .leaf v nd => (fs, .path r ks, v) :: leaves nx (bump pos) fs nd
  | .each e p _ b nx, pos, fs, .each _ its nd =>
    (its.flatMap fun x => leaves b (0 :: pos) (⟨⟨pos, e, p⟩, x.1⟩ :: fs) x.2) ++
      leaves nx (bump pos) fs nd
  | _, _, _, _ => []

/-- A control of the DOM: a button with its handler, or an input with its `bind:value`. -/
inductive Ctl where
  | button (ops : List Op)
  | input (root : String) (keys : List String)
deriving DecidableEq, Repr, Inhabited

/-- The controls of a DOM in document order, each with the iterations around it. -/
def controls : Tpl → List Nat → List RFrame → Dom → List (List RFrame × Ctl)
  | .text _ nx, pos, fs, .leaf _ nd => controls nx (bump pos) fs nd
  | .button ops nx, pos, fs, .btn nd => (fs, .button ops) :: controls nx (bump pos) fs nd
  | .input r ks nx, pos, fs, .leaf _ nd => (fs, .input r ks) :: controls nx (bump pos) fs nd
  | .each e p _ b nx, pos, fs, .each _ its nd =>
    (its.flatMap fun x => controls b (0 :: pos) (⟨⟨pos, e, p⟩, x.1⟩ :: fs) x.2) ++
      controls nx (bump pos) fs nd
  | _, _, _, _ => []

/-- Whether no evaluation of the DOM threw. -/
def okT : Tpl → Dom → Bool
  | .nil, .nil => true
  | .text _ nx, .leaf v nd => v.isSome && okT nx nd
  | .button _ nx, .btn nd => okT nx nd
  | .input _ _ nx, .leaf v nd => v.isSome && okT nx nd
  | .each _ _ _ b nx, .each ok its nd => ok && (its.all fun x => okT b x.2) && okT nx nd
  | _, _ => false

/-- The assignments that an event on a control makes: those of the handler, or the assignment of
    the value `v` of the input to the expression of its `bind:value`. -/
def Ctl.ops : Ctl → Val → List Op
  | .button ops, _ => ops
  | .input r ks, v => [bindOp r ks v]

/-- The state of a handler: the sources and statements, the heap, the items invalidated so far,
    and whether no assignment threw. -/
structure HState where
  rs : RState VV
  heap : Heap
  cinv : List (List (List Nat × Nat))
  ok : Bool

/-- Invalidation of the instance binding `n` as by LegacyMutate step 3 (sec-legacymutate): its
    source, if it has one, is set to its own value. -/
def Cfg.invalidate (g : Cfg) (st : RState VV) (n : String) : RState VV :=
  if g.reactive n then
    write veq g.c.order st (n, LegacyFull.jsSet O false (st.env n) (st.env n).1)
  else st

/-- The iteration of the block at position `p` among `fs`. -/
def ipathAt : List RFrame → List Nat → List (List Nat × Nat)
  | [], _ => []
  | f :: fs, p => if f.sf.pos = p then ipath (f :: fs) else ipathAt fs p

/-- Invalidation of one element of step 3 of LegacyEachItemAssign (sec-legacyeachitemassign): an
    instance binding as by LegacyMutate; a context binding of an enclosing block, the item of its
    iteration. -/
def Cfg.invalidateB (g : Cfg) (fs : List RFrame) (st : HState) : Bind → HState
  | .inst n => { st with rs := g.invalidate st.rs n }
  | .ctx p _ => { st with cinv := st.cinv ++ [ipathAt fs p] }

/-- The value that a right-hand side assigns to a target that holds `old`. -/
def Rhs.eval : Rhs → Val → Val
  | .const v, _ => v
  | .inc k, .num n => .num (n + k)
  | .inc k, .str s => .str (s ++ toString k)
  | .inc _, _ => .undef

/-- The value that the target of an assignment through the binding with the place `p` has before
    the assignment, when its place holds `v`: the value of the binding, with its default, when the
    target is the binding itself. -/
def Op.old (o : Op) (p : Acc) (v : Val) : Val := if o.keys = [] then p.fill v else v

/-- The innermost iteration whose pattern declares `n`, with the place of the pattern and the
    iterations around it. -/
def findFrame : List RFrame → String → Option (RFrame × List RFrame × Acc)
  | [], _ => none
  | f :: fs, n =>
    match f.sf.pat.lookup n with
    | some p => some (f, fs, p)
    | none => findFrame fs n

/-- One assignment of a handler in the iterations `fs`.

* If the root is a context binding: LegacyEachItemAssign (sec-legacyeachitemassign). The place is
  `collection[i]` for a context that is an identifier, the property of `collection[i]` that the
  binding was destructured from otherwise, or a member of those for a mutation; then step 3
  invalidates `itemBindings`.
* If the root is an instance binding: LegacyAssign (sec-legacyassign) or LegacyMutate
  (sec-legacymutate). -/
def Cfg.execOp (g : Cfg) (fs : List RFrame) (st : HState) (o : Op) : HState :=
  if !st.ok then st else
  match findFrame fs o.root with
  | some (f, outer, p) =>
    match placeOf st.heap f.it.coll (toString f.it.idx :: (p.keys ++ o.keys)) with
    | none => { st with ok := false }
    | some (r, k) =>
      (g.c.itemBindings (scopeOf (f :: outer))).foldl (g.invalidateB fs)
        { st with heap := st.heap.put r k (o.rhs.eval (o.old p (st.heap.get r k))) }
  | none =>
    if o.keys = [] then
      let cur := st.rs.env o.root
      { st with rs := write veq g.c.order st.rs (o.root, LegacyFull.jsSet O false cur (o.rhs.eval cur.1)) }
    else
      match placeOf st.heap (st.rs.env o.root).1 o.keys with
      | none => { st with ok := false }
      | some (r, k) =>
        { st with
          heap := st.heap.put r k (o.rhs.eval (st.heap.get r k))
          rs := g.invalidate st.rs o.root }

/-- The values that the instance bindings of `env` have when read. -/
def Cfg.rho (g : Cfg) (env : String → VV) : String → Val := fun n => g.readAs n (env n).1

/-- The expression that a statement evaluates. -/
def Stmt.expr : Stmt → Expr
  | .assign _ e | .block _ e | .log e => e

/-- The body of the statement `r` with the heap `h` (sec-legacy-reactive-client): it assigns the
    value of its expression with LegacyAssign. -/
def Cfg.body (g : Cfg) (h : Heap) (r : RStmt) (env : String → VV) : List (String × VV) :=
  match g.c.stmts[r.id]? with
  | some (.assign x e) | some (.block x e) =>
    [(x, LegacyFull.jsSet O false (env x) ((evalT (g.rho env) h [] e).getD .undef))]
  | _ => []

/-- The state of an instance between events. -/
structure MState where
  rs : RState VV
  heap : Heap
  dom : Dom
  ok : Bool

/-- The environment after the instance script. -/
def Comp.env0 (c : Comp) (n : String) : VV := (((c.decl? n).map (·.val)).getD .undef, 0)

/-- Whether none of the runs `seg` of statements threw. -/
def Cfg.runsOk (g : Cfg) (h : Heap) (seg : List (RStmt × (String → VV))) : Bool :=
  seg.all fun (r, env) => match g.c.stmts[r.id]? with
    | some s => (evalT (g.rho env) h [] s.expr).isSome
    | none => true

/-- Instantiation: the reactive statements run at the initial flush, and the template is
    instantiated. -/
def Cfg.mount (g : Cfg) : MState :=
  let rs := flush veq g.c.order (g.body g.c.heap) (initial g.c.order g.c.env0)
  let dom := mountT (g.rho rs.env) g.c.heap g.c.tpl [0] []
  { rs, heap := g.c.heap, dom, ok := g.runsOk g.c.heap rs.trace && okT g.c.tpl dom }

/-- The state of the handler after the assignments `ops`. -/
def Cfg.handler (g : Cfg) (m : MState) (fs : List RFrame) (ops : List Op) : HState :=
  ops.foldl (g.execOp fs) { rs := m.rs, heap := m.heap, cinv := [], ok := true }

/-- The instance bindings invalidated between two states. -/
def changed (e1 e2 : String → VV) (n : String) : Bool := !veq (e1 n) (e2 n)

/-- The flush after a handler: the reactive statements run (sec-legacy-reactive-client), then the
    template is updated. -/
def Cfg.settle (g : Cfg) (m : MState) (a : HState) : MState :=
  let rs := flush veq g.c.order (g.body a.heap) a.rs
  let dom := updateT (g.rho rs.env) a.heap (changed m.rs.env rs.env) a.cinv g.c.tpl [0] [] m.dom
  { rs, heap := a.heap, dom,
    ok := a.ok && g.runsOk a.heap (rs.trace.drop m.rs.trace.length) && okT g.c.tpl dom }

/-- An event on the control number `k` of the document, with the value `v` typed into an input,
    followed by `flushSync()`. -/
def Cfg.step (g : Cfg) (m : MState) (k : Nat) (v : Val) : MState :=
  match (controls g.c.tpl [0] [] m.dom)[k]? with
  | none => m
  | some (fs, ctl) => g.settle m (g.handler m fs (ctl.ops v))

end SvelteLegacy.Pkg91AnnexBLegacy05
