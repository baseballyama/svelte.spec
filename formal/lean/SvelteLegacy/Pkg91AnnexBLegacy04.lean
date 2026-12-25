/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-04): legacy state from the syntax of a
  component, and the dependencies of its template expressions (sec-legacy-state,
  sec-legacy-select-indirect, sec-legacy-template-expressions).

  A component (`Comp`) has declarations of its module script and of its instance script, functions
  whose bodies are expressions or lists of assignments, reactive statements, and a template of
  texts, `svelte:element` tags (or `svelte:component`), buttons with handlers, `select` elements with `bind:value` and
  nested each blocks. IsLegacyState (sec-islegacystate), LegacyTemplateDependencies
  (sec-legacytemplatedependencies) and the bindings that a mutation of the binding of a `select`
  invalidates are computed from that syntax with name resolution.

  At run time every evaluation of a template expression gives its value and the signals that it
  depends on (`evalT`): those read during the evaluation, or the static dependencies in a marked
  component. A flush evaluates an expression again when one of the recorded signals changed
  (`updateT`). Signals are the sources of the bindings, the items of each blocks and the properties
  of deeply reactive objects (`Dep`). Values, objects and the versioned sources are those of
  `Pkg91AnnexBLegacy05`; the reactive statements run in the flush of `SvelteLegacy.Flush`.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy05

namespace SvelteLegacy.Pkg91AnnexBLegacy04

open SvelteCore
open Pkg91AnnexBLegacy05 (Val Heap O DKind Bind VV veq isObj addB bump setProp)

/-! ## Syntax -/

/-- Expressions: literals, member expressions `root.k1.k2...`, calls `f(a)` of a function of one
    parameter, `a + b` and `c ? a : b`. -/
inductive Expr where
  | lit (v : Val)
  | path (root : String) (keys : List String)
  | call (f : String) (a : Expr)
  | add (a b : Expr)
  | cond (c a b : Expr)
deriving DecidableEq, Repr, Inhabited

/-- The names referenced by identifiers in an expression. -/
def Expr.refs : Expr → List String
  | .lit _ => []
  | .path r _ => [r]
  | .call f a => f :: a.refs
  | .add a b => a.refs ++ b.refs
  | .cond c a b => c.refs ++ a.refs ++ b.refs

/-- Whether the expression contains a call or a member expression, so that it has static
    dependencies in a marked component (sec-legacy-template-expressions). Assignments do not
    occur in the expressions of the model. -/
def Expr.coarse : Expr → Bool
  | .lit _ => false
  | .path _ ks => !ks.isEmpty
  | .call _ _ => true
  | .add a b => a.coarse || b.coarse
  | .cond c a b => c.coarse || a.coarse || b.coarse

/-- Whether the expression contains a call (legacy.template.coarse). -/
def Expr.hasCall : Expr → Bool
  | .lit _ | .path _ _ => false
  | .call _ _ => true
  | .add a b => a.hasCall || b.hasCall
  | .cond c a b => c.hasCall || a.hasCall || b.hasCall

/-- The methods of Array of the model that mutate their array (legacy.state.method-call). -/
inductive Method where
  | push (e : Expr)
  | pop
  | fill (e : Expr)
deriving DecidableEq, Repr, Inhabited

/-- The names referenced by the argument of a method call. -/
def Method.refs : Method → List String
  | .push e | .fill e => e.refs
  | .pop => []

/-- The statements of handlers and functions: an assignment `root.k1... = e` (to the binding itself
    without keys, a mutation otherwise), a call `root.k1....m(e)` of a method, and a call `f(e)` of
    a function of the script. -/
inductive Op where
  | assign (root : String) (keys : List String) (e : Expr)
  | method (root : String) (keys : List String) (m : Method)
  | call (f : String) (a : Expr)
deriving DecidableEq, Repr, Inhabited

/-- The body of a function: `return e`, or a list of statements. -/
inductive FnBody where
  | ret (e : Expr)
  | proc (ops : List Op)
deriving DecidableEq, Repr, Inhabited

/-- A function of the script with its parameter, which shadows the bindings of the script. -/
structure Fn where
  param : String
  body : FnBody
deriving DecidableEq, Repr, Inhabited

/-- A declaration: of the module script (`modScript`) or of the instance script, `prop` for
    `export let`; `val` is the value after the scripts (`Val.fn i`: the function number `i` of the
    component). -/
structure Decl where
  name : String
  kind : DKind
  prop : Bool := false
  modScript : Bool := false
  val : Val
deriving DecidableEq, Repr, Inhabited

/-- A reactive statement: `$: x = e`, `$: { x = e }` or `$: console.log(i, e)`. -/
inductive Stmt where
  | assign (x : String) (e : Expr)
  | block (x : String) (e : Expr)
  | log (e : Expr)
deriving DecidableEq, Repr, Inhabited

/-- A template: a list of nodes, each followed by the rest of its fragment: `{e}` (or another place
    that shows the value of an expression, such as an attribute), `<svelte:element this={e}>` or
    `<svelte:component this={e}>`, a button whose click handler runs `ops`,
    `<select bind:value={root.k1...}>body</select>`, and `{#each coll as x}body{/each}`. -/
inductive Tpl where
  | nil
  | text (e : Expr) (next : Tpl)
  | elem (e : Expr) (next : Tpl)
  | button (ops : List Op) (next : Tpl)
  | select (root : String) (keys : List String) (body next : Tpl)
  | each (coll : Expr) (x : String) (body next : Tpl)
deriving DecidableEq, Repr, Inhabited

/-- A legacy component: `forced` is whether the `runes` option is `false`; `proxies` are the
    objects of the heap that are deeply reactive state (`$state` of a module, sec-state-proxies);
    `stores` are its store subscriptions (sec-store-subscriptions), each a name `$s` with the value
    of the store after the scripts. A store of the model is a `writable` that only the component
    sets, and its subscription is first read in the instance script. -/
structure Comp where
  decls : List Decl
  fns : List Fn
  stmts : List Stmt
  tpl : Tpl
  heap : Heap
  proxies : List Nat
  forced : Bool
  stores : List (String × Val) := []
deriving Repr, Inhabited

/-! ## Static semantics -/

/-- The declaration of `n`. -/
def Comp.decl? (c : Comp) (n : String) : Option Decl := c.decls.find? (·.name == n)

/-- Whether the scripts declare `n`. -/
def Comp.declared (c : Comp) (n : String) : Bool := (c.decl? n).isSome

/-- Whether `n` is a binding of the instance script with the property `p`. -/
def Comp.inst (c : Comp) (n : String) (p : Decl → Bool) : Bool :=
  ((c.decl? n).map fun d => !d.modScript && p d).getD false

/-- Whether `n` is a prop (sec-legacy-props). -/
def Comp.isProp (c : Comp) (n : String) : Bool := c.inst n (·.prop)

/-- Whether `n` is an import binding, of either script. -/
def Comp.isImport (c : Comp) (n : String) : Bool :=
  ((c.decl? n).map fun d => d.kind == .import_).getD false

/-- Whether `n` is a store subscription (sec-store-subscriptions): it is not a declared binding. -/
def Comp.isStore (c : Comp) (n : String) : Bool :=
  (c.decl? n).isNone && (c.stores.map Prod.fst).contains n

/-- The left-hand sides of the reactive statements whose body is an assignment expression. -/
def Comp.lhs (c : Comp) : List String :=
  c.stmts.filterMap fun | .assign x _ => some x | _ => none

/-- Whether `n` is implicitly declared by a reactive statement (sec-legacy-reactive-implicit). -/
def Comp.implicit (c : Comp) (n : String) : Bool :=
  (implicitDeclarations c.lhs c.declared).contains n

/-- The references of a statement (sec-legacy-reactive-dependencies): the target of `=` is
    excluded. -/
def Stmt.reactiveRefs : Stmt → ReactiveRefs
  | .assign x e | .block x e => { refs := (x, true) :: e.refs.map (·, false), targets := [x] }
  | .log e => { refs := e.refs.map (·, false), targets := [] }

/-- The scope of an each block: its position in the template (its identity), its collection
    expression and the name of its context. -/
structure SFrame where
  pos : List Nat
  coll : Expr
  ctx : String
deriving DecidableEq, Repr, Inhabited

/-- ResolveBinding (sec-resolvebinding) of `n` in the scope of the each blocks `sc`, innermost
    first. -/
def resolve : List SFrame → String → Bind
  | [], n => .inst n
  | f :: fs, n => if f.ctx = n then .ctx f.pos n else resolve fs n

/-- A place that references bindings: the names referenced and, for an assignment or a `bind:`,
    its target with whether it is a member expression. -/
structure Site where
  scope : List SFrame
  refs : List String
  target : Option (String × Bool)
deriving DecidableEq, Repr, Inhabited

/-- The site of a statement in the scope `sc`. A call of a method is not an assignment. -/
def Op.site (sc : List SFrame) : Op → Site
  | .assign r ks e => { scope := sc, refs := r :: e.refs, target := some (r, !ks.isEmpty) }
  | .method r _ m => { scope := sc, refs := r :: m.refs, target := none }
  | .call f a => { scope := sc, refs := f :: a.refs, target := none }

/-- The sites of a template, from position `pos` in the scope `sc`. -/
def sites : Tpl → List Nat → List SFrame → List Site
  | .nil, _, _ => []
  | .text e nx, pos, sc => { scope := sc, refs := e.refs, target := none } :: sites nx (bump pos) sc
  | .elem e nx, pos, sc => { scope := sc, refs := e.refs, target := none } :: sites nx (bump pos) sc
  | .button ops nx, pos, sc => ops.map (Op.site sc) ++ sites nx (bump pos) sc
  | .select r ks b nx, pos, sc =>
    { scope := sc, refs := [r], target := some (r, !ks.isEmpty) } ::
      (sites b (0 :: pos) sc ++ sites nx (bump pos) sc)
  | .each e x b nx, pos, sc =>
    { scope := sc, refs := e.refs, target := none } ::
      (sites b (0 :: pos) (⟨pos, e, x⟩ :: sc) ++ sites nx (bump pos) sc)

/-- The each blocks of a template, each with the blocks around it, innermost first. -/
def blocks : Tpl → List Nat → List SFrame → List (SFrame × List SFrame)
  | .nil, _, _ => []
  | .text _ nx, pos, sc | .elem _ nx, pos, sc | .button _ nx, pos, sc => blocks nx (bump pos) sc
  | .select _ _ b nx, pos, sc => blocks b (0 :: pos) sc ++ blocks nx (bump pos) sc
  | .each e x b nx, pos, sc =>
    (⟨pos, e, x⟩, sc) :: (blocks b (0 :: pos) (⟨pos, e, x⟩ :: sc) ++ blocks nx (bump pos) sc)

/-- The `select` elements with `bind:value`: for each, the scope around it, the root of the
    expression, and the sites of its content (sec-legacy-select-indirect). -/
def selects : Tpl → List Nat → List SFrame → List (List SFrame × String × List Site)
  | .nil, _, _ => []
  | .text _ nx, pos, sc | .elem _ nx, pos, sc | .button _ nx, pos, sc => selects nx (bump pos) sc
  | .select r _ b nx, pos, sc =>
    (sc, r, sites b (0 :: pos) sc) :: (selects b (0 :: pos) sc ++ selects nx (bump pos) sc)
  | .each e x b nx, pos, sc =>
    selects b (0 :: pos) (⟨pos, e, x⟩ :: sc) ++ selects nx (bump pos) sc

/-- The sites of the template. -/
def Comp.tplSites (c : Comp) : List Site := sites c.tpl [0] []

/-- The sites of the statements of the bodies of the functions. The parameter of a function
    shadows the bindings of the script. -/
def Comp.fnSites (c : Comp) : List Site :=
  c.fns.flatMap fun f => match f.body with
    | .ret _ => []
    | .proc ops => ops.map fun o =>
      let s := o.site []
      { s with refs := s.refs.filter (· != f.param), target := s.target.filter (·.1 != f.param) }

/-- Whether `s` assigns `b` (with `member`: mutates `b`, that is, its target is a member expression
    rooted at `b`). -/
def Site.assigns (s : Site) (member : Bool) (b : Bind) : Bool :=
  match s.target with
  | some (r, m) => (!member || m) && resolve s.scope r == b
  | none => false

/-- Whether `s` references `b`. -/
def Site.references (s : Site) (b : Bind) : Bool := s.refs.any fun r => resolve s.scope r == b

/-- Whether the binding `n` of a script is updated (sec-legacy-terminology). -/
def Comp.updated (c : Comp) (n : String) : Bool :=
  (c.tplSites ++ c.fnSites).any (·.assigns false (.inst n)) ||
    c.stmts.any fun s => s.reactiveRefs.targets.contains n

/-- Whether the binding `n` of a script is mutated: the root of a target that is a member
    expression. -/
def Comp.mutated (c : Comp) (n : String) : Bool :=
  (c.tplSites ++ c.fnSites).any (·.assigns true (.inst n))

/-- Whether `n` has a reference in the template (sec-islegacystate step 3.a). -/
def Comp.inTemplate (c : Comp) (n : String) : Bool := c.tplSites.any (·.references (.inst n))

/-- Whether `n` has a reference in a reactive statement (sec-islegacystate step 3.b). -/
def Comp.inStatement (c : Comp) (n : String) : Bool :=
  c.stmts.any fun s => s.reactiveRefs.refs.any fun p => p.1 == n

/-- The dependencies of the last statement, in source order, whose body is an assignment expression
    that assigns `x` (step 2.c of sec-eachcollectionbindings). -/
def Comp.lastDeps (c : Comp) (x : String) : List String :=
  c.stmts.foldl (fun acc s => match s with
    | .assign y e => if y = x then e.refs.filter fun n => c.declared n || c.implicit n else acc
    | _ => acc) []

/-- The bindings that Add visits after `b` (step 2.c of sec-eachcollectionbindings). -/
def Comp.follow (c : Comp) : Bind → List Bind
  | .inst n => if c.implicit n then (c.lastDeps n).map .inst else []
  | .ctx _ _ => []

/-- The bindings of the collection expression of `f`, in the scope `outer`, except function
    declarations (step 3 of sec-eachcollectionbindings). -/
def Comp.direct (c : Comp) (f : SFrame) (outer : List SFrame) : List Bind :=
  (f.coll.refs.map (resolve outer)).filter fun
    | .inst n => !(((c.decl? n).map (·.kind)) == some .func)
    | .ctx _ _ => true

/-- EachCollectionBindings (sec-eachcollectionbindings), with the closure `addB` of
    `Pkg91AnnexBLegacy05`. -/
def Comp.eachCollectionBindings (c : Comp) (f : SFrame) (outer : List SFrame) : List Bind :=
  (c.direct f outer).foldl
    (addB c.follow ((c.direct f outer ++ c.lhs.flatMap fun x => (c.lastDeps x).map Bind.inst).length + 1))
    []

/-- The bindings that step 3 of LegacyEachItemAssign invalidates (sec-legacyeachitemassign), for an
    item with the scope given. -/
def Comp.itemBindings (c : Comp) : List SFrame → List Bind
  | [] => []
  | f :: outer => c.eachCollectionBindings f outer ++ c.itemBindings outer

/-- Whether the context of block `f` is updated, or mutated (`member`). -/
def Comp.ctxUpdated (c : Comp) (member : Bool) (f : SFrame) : Bool :=
  c.tplSites.any (·.assigns member (.ctx f.pos f.ctx))

/-- Step 4 of IsLegacyState without the condition on the declaration. -/
def Comp.eachState (c : Comp) (n : String) : Bool :=
  (blocks c.tpl [0] []).any fun (f, outer) =>
    (c.ctxUpdated false f && f.coll.refs.any fun r => resolve outer r == .inst n) ||
    (c.ctxUpdated true f && (c.eachCollectionBindings f outer).contains (.inst n))

/-- IsLegacyState (sec-islegacystate). A binding of the module script, a prop, an import (step 2) and an
    implicitly declared binding are not legacy state. -/
def isLegacyState (c : Comp) (n : String) : Bool :=
  c.inst n fun d => !d.prop && d.kind != .import_ &&
    ((c.updated n && (c.inTemplate n || c.inStatement n)) ||
      ((d.kind == .let_ || d.kind == .const_ || d.kind == .var_) && c.eachState n))

/-- Whether `n` is an import of the instance script that the component mutates
    (legacy.state.import-mutation). -/
def Comp.mutatedImport (c : Comp) (n : String) : Bool :=
  c.inst n (·.kind == .import_) && c.mutated n

/-- Whether the binding `n` of a script is held in a source or, for a mutated import, has a signal
    that its mutations change. The value of a store subscription is held in a source, which setting
    the store sets (sec-store-subscriptions). -/
def Comp.reactive (c : Comp) (n : String) : Bool :=
  isLegacyState c n || c.isProp n || c.implicit n || c.isStore n || c.mutatedImport n

/-- The statement at source position `i` with its assignments and its reactive dependencies
    (sec-legacy-reactive-dependencies: only those can cause a run). -/
def Comp.rstmts (c : Comp) : List RStmt :=
  c.stmts.zipIdx.map fun (s, i) => stmtOf i c.reactive s.reactiveRefs

/-- The statements in the order in which they run (sec-orderreactivestatements); empty when the
    compiler rejects the component. -/
def Comp.order (c : Comp) : List RStmt :=
  match orderReactiveStatements c.rstmts with
  | .ok o => o
  | .error _ => []

/-- Whether the component is marked (sec-unmarked-legacy): the `runes` option is `false`, or it has
    an `export let` or a reactive statement. -/
def Comp.marked (c : Comp) : Bool := c.forced || !c.stmts.isEmpty || c.decls.any (·.prop)

/-- Step 2.a of LegacyTemplateDependencies (sec-legacytemplatedependencies): whether the binding is
    a static dependency of the expressions that reference it. -/
def Comp.isDependency (c : Comp) : Bind → Bool
  | .ctx _ _ => true
  | .inst n => isLegacyState c n || c.isProp n || c.implicit n || c.isStore n || c.isImport n

/-- Whether every property of the value of a static dependency is read recursively: props, bindings
    of the template and imports (sec-legacy-template-expressions). -/
def Comp.isDeep (c : Comp) : Bind → Bool
  | .ctx _ _ => true
  | .inst n => c.isProp n || c.isImport n

/-- LegacyTemplateDependencies (sec-legacytemplatedependencies) of an expression in the scope
    `sc`. -/
def Comp.legacyTemplateDeps (c : Comp) (sc : List SFrame) (e : Expr) : List Bind :=
  (e.refs.map (resolve sc)).filter c.isDependency

/-- The legacy state bindings that a mutation rooted at `b` also invalidates
    (sec-legacy-select-indirect): for each `select` whose `bind:value` is rooted at `b`, those
    referenced in the scope of the `select` element and in the scopes nested in it, except `b`. The
    clause says "in the scope in which the `select` element appears"; an element has a scope of its
    own (sec-template-declarations), and the bindings referenced only next to the `select` are not
    invalidated by the reference implementation. -/
def Comp.indirect (c : Comp) (b : Bind) : List String :=
  ((selects c.tpl [0] []).filter fun x => resolve x.1 x.2.1 == b).flatMap fun x =>
    x.2.2.flatMap fun s => s.refs.filterMap fun r => match resolve s.scope r with
      | .inst n => if isLegacyState c n && Bind.inst n != b then some n else none
      | .ctx _ _ => none

/-! ## Signals and evaluation -/

/-- A signal: the source of a binding of a script (or the signal of a mutated import), a property
    of a deeply reactive object, the set of its keys, or the item of an iteration, identified by
    the positions of the blocks and the indices. -/
inductive Dep where
  | src (n : String)
  | prop (r : Nat) (k : String)
  | keys (r : Nat)
  | item (p : List (List Nat × Nat))
deriving DecidableEq, Repr, Inhabited

/-- The result of an evaluation: the value (`none`: it threw) and the signals read. -/
abbrev Ev := Option Val × List Dep

/-- How names are read: the value, with the signals that the read reads. -/
abbrev Rd := String → Val × List Dep

/-- Reading the property chain `ks` of `v`. A property of an object of `pr` is a signal
    (sec-state-proxies). -/
def walk (pr : List Nat) (h : Heap) : Val → List String → Ev
  | v, [] => (some v, [])
  | .undef, _ :: _ => (none, [])
  | .ref r, k :: ks =>
    let w := walk pr h (h.get r k) ks
    (w.1, (if r ∈ pr then [.prop r k] else []) ++ w.2)
  | .num _, _ :: ks | .str _, _ :: ks | .fn _, _ :: ks => walk pr h .undef ks

/-- ToBoolean on the values of the model. -/
def truthy : Val → Bool
  | .undef => false
  | .num n => n != 0
  | .str s => s != ""
  | _ => true

/-- `a + b` on numbers and strings; the other cases are not modelled. -/
def addV : Val → Val → Option Val
  | .num a, .num b => some (.num (a + b))
  | .num a, .str b => some (.str (toString a ++ b))
  | .str a, .num b => some (.str (a ++ toString b))
  | .str a, .str b => some (.str (a ++ b))
  | _, _ => none

/-- Evaluation of an expression with the names read by `rd`; `callee i v` is the call of the
    function number `i` with the argument `v`. The signals read inside a called function are part
    of the result (sec-get). -/
def evalE (pr : List Nat) (h : Heap) (callee : Nat → Val → Ev) (rd : Rd) : Expr → Ev
  | .lit v => (some v, [])
  | .path r ks =>
    let w := walk pr h (rd r).1 ks
    (w.1, (rd r).2 ++ w.2)
  | .call f a =>
    let x := evalE pr h callee rd a
    match (rd f).1, x.1 with
    | .fn i, some v =>
      let y := callee i v
      (y.1, (rd f).2 ++ x.2 ++ y.2)
    | _, _ => (none, (rd f).2 ++ x.2)
  | .add a b =>
    let x := evalE pr h callee rd a
    let y := evalE pr h callee rd b
    (match x.1, y.1 with
      | some v, some w => addV v w
      | _, _ => none, x.2 ++ y.2)
  | .cond t a b =>
    let x := evalE pr h callee rd t
    match x.1 with
    | none => (none, x.2)
    | some v =>
      let y := if truthy v then evalE pr h callee rd a else evalE pr h callee rd b
      (y.1, x.2 ++ y.2)

/-- The names inside a function whose parameter `p` has the value `v`: the parameter shadows the
    names of the script. -/
def withParam (top : Rd) (p : String) (v : Val) : Rd := fun n => if n = p then (v, []) else top n

/-- A call of the function `i` in an expression, with at most `k` nested calls. A function whose
    body is a list of statements is not modelled in an expression. -/
def callFn (c : Comp) (h : Heap) (top : Rd) : Nat → Nat → Val → Ev
  | 0, _, _ => (none, [])
  | k + 1, i, v =>
    match c.fns[i]? with
    | some ⟨p, .ret e⟩ => evalE c.proxies h (callFn c h top k) (withParam top p v) e
    | _ => (none, [])

/-- The bound on nested calls; a deeper recursion is treated as a stack overflow. -/
def depth : Nat := 32

/-- A component with the choices that the specification leaves open or that distinguish the
    reference implementation. `thisFine`: the `this` expression of `svelte:element` also depends on
    the signals read inside the functions that it calls (implementation-defined,
    sec-annex-e-legacy). `classSource`: the declaration of a class that is legacy state creates a
    source, as sec-legacy-state-runtime says; it does not in the reference implementation. -/
structure Cfg where
  c : Comp
  thisFine : Bool := false
  classSource : Bool := true

/-- The values of the bindings of the scripts, and the heap. -/
structure Snap where
  env : String → VV
  heap : Heap

/-- An iteration of an each block: its block, the value of the collection, the index, and the
    versioned source of the item. -/
structure RFrame where
  sf : SFrame
  coll : Val
  idx : Nat
  item : VV
deriving DecidableEq, Repr, Inhabited

/-- The scope of a list of iterations. -/
def scopeOf (fs : List RFrame) : List SFrame := fs.map (·.sf)

/-- The identity of the innermost iteration of `fs`. -/
def ipath (fs : List RFrame) : List (List Nat × Nat) := fs.map fun f => (f.sf.pos, f.idx)

/-- Whether reading the source of `n` finds no source: the declaration of a class creates none in
    the reference implementation (the NOTE of sec-islegacystate). -/
def Cfg.noSource (g : Cfg) (n : String) : Bool :=
  !g.classSource && isLegacyState g.c n && g.c.inst n (·.kind == .class_)

/-- Reading the binding `n` of a script: the value of its source, which is a signal when the
    binding is reactive (sec-legacy-state-runtime). -/
def Cfg.top (g : Cfg) (s : Snap) : Rd := fun n =>
  (if g.noSource n then .undef else (s.env n).1, if g.c.reactive n then [.src n] else [])

/-- Reading a name inside the iterations `fs`. -/
def Cfg.rd (g : Cfg) (s : Snap) : List RFrame → Rd
  | [], n => g.top s n
  | f :: fs, n => if f.sf.ctx = n then (f.item.1, [.item (ipath (f :: fs))]) else g.rd s fs n

/-- Evaluation of an expression inside the iterations `fs`, with the signals read. -/
def Cfg.eval (g : Cfg) (s : Snap) (fs : List RFrame) (e : Expr) : Ev :=
  evalE g.c.proxies s.heap (callFn g.c s.heap (g.top s) depth) (g.rd s fs) e

/-- The objects that a value refers to. -/
def refsOf : Val → List Nat
  | .ref r => [r]
  | _ => []

/-- The objects that the properties of object `r` refer to. -/
def children (h : Heap) (r : Nat) : List Nat := ((h[r]?).getD []).flatMap fun p => refsOf p.2

/-- The objects reachable from `v`. -/
def reach (h : Heap) (v : Val) : List Nat :=
  (refsOf v).foldl (addB (children h) ((refsOf v ++ (h.flatMap fun o => o.flatMap fun p => refsOf p.2)).length + 1)) []

/-- The signals of the object `r`: its keys and its properties, when it is deeply reactive. -/
def objSignals (pr : List Nat) (h : Heap) (r : Nat) : List Dep :=
  if r ∈ pr then .keys r :: ((h[r]?).getD []).map fun p => .prop r p.1 else []

/-- The signals read by ReadNestedState (sec-readnestedstate), in an implementation that also reads
    the state proxies in arrays and those nested more deeply in objects that are not proxies, which
    the clause leaves to the implementation: every property of `v` is read recursively. -/
def deepReads (pr : List Nat) (h : Heap) (v : Val) : List Dep :=
  (reach h v).flatMap (objSignals pr h)

/-- The value and the signal of a binding in the iterations `fs`. -/
def Cfg.readB (g : Cfg) (s : Snap) : List RFrame → Bind → Val × List Dep
  | _, .inst n => g.top s n
  | [], .ctx _ _ => (.undef, [])
  | f :: fs, .ctx p n =>
    if f.sf.pos = p ∧ f.sf.ctx = n then (f.item.1, [.item (ipath (f :: fs))]) else g.readB s fs (.ctx p n)

/-- The signals that reading a static dependency reads (sec-legacy-template-expressions): the
    source of the binding and, for a prop, a binding of the template or an import, every property of
    the value, recursively. -/
def Cfg.bindSignals (g : Cfg) (s : Snap) (fs : List RFrame) (b : Bind) : List Dep :=
  let x := g.readB s fs b
  x.2 ++ if g.c.isDeep b then deepReads g.c.proxies s.heap x.1 else []

/-- The signals of the static dependencies of an expression. -/
def Cfg.staticSignals (g : Cfg) (s : Snap) (fs : List RFrame) (e : Expr) : List Dep :=
  (g.c.legacyTemplateDeps (scopeOf fs) e).flatMap (g.bindSignals s fs)

/-- The kinds of the expressions of a template: a text, the `this` expression of `svelte:element`,
    the collection expression of an each block. -/
inductive Kind where
  | text
  | this
  | coll
deriving DecidableEq, Repr, Inhabited

/-- The elements of an array. -/
def itemsOf (h : Heap) : Val → List Val
  | .ref r => ((h[r]?).getD []).map Prod.snd
  | _ => []

/-- The signals on which a template expression depends after an evaluation that read `reads`
    (sec-legacy-template-expressions): its static dependencies when the component is marked and the
    expression contains a call or a member expression, and the signals read otherwise. -/
def Cfg.exprDeps (g : Cfg) (s : Snap) (fs : List RFrame) (k : Kind) (e : Expr) (reads : List Dep) :
    List Dep :=
  if g.c.marked && e.coarse then
    g.staticSignals s fs e ++ if k = .this && g.thisFine then reads else []
  else reads

/-- The signals that an each block reads to list the elements of its collection `v`. -/
def collReads (pr : List Nat) (h : Heap) (k : Kind) (v : Option Val) : List Dep :=
  if k = .coll then (refsOf (v.getD .undef)).flatMap (objSignals pr h) else []

/-- Evaluation of a template expression: its value, and the signals on which it depends until its
    next evaluation. -/
def Cfg.evalT (g : Cfg) (s : Snap) (fs : List RFrame) (k : Kind) (e : Expr) : Ev :=
  let x := g.eval s fs e
  (x.1, g.exprDeps s fs k e x.2 ++ collReads g.c.proxies s.heap k x.1)

/-! ## The template at run time -/

/-- An expression of an instantiated template: its value, the signals recorded by its last
    evaluation, and the number of evaluations. -/
structure Leaf where
  v : Option Val
  deps : List Dep
  runs : Nat
deriving DecidableEq, Repr, Inhabited

/-- The DOM of a template: the expressions, and the iterations of the each blocks with the sources
    of their items. -/
inductive Dom where
  | nil
  | leaf (l : Leaf) (next : Dom)
  | btn (next : Dom)
  | sel (body next : Dom)
  | each (l : Leaf) (its : List (VV × Dom)) (next : Dom)
deriving Inhabited

/-- The first evaluation, or the evaluation number `n + 1`, of a template expression. -/
def Cfg.fresh (g : Cfg) (s : Snap) (fs : List RFrame) (k : Kind) (e : Expr) (n : Nat) : Leaf :=
  let x := g.evalT s fs k e
  ⟨x.1, x.2, n + 1⟩

/-- Instantiation of a template in the iterations `fs`. -/
def Cfg.mountT (g : Cfg) (s : Snap) : Tpl → List Nat → List RFrame → Dom
  | .nil, _, _ => .nil
  | .text e nx, pos, fs => .leaf (g.fresh s fs .text e 0) (g.mountT s nx (bump pos) fs)
  | .elem e nx, pos, fs => .leaf (g.fresh s fs .this e 0) (g.mountT s nx (bump pos) fs)
  | .button _ nx, pos, fs => .btn (g.mountT s nx (bump pos) fs)
  | .select _ _ b nx, pos, fs => .sel (g.mountT s b (0 :: pos) fs) (g.mountT s nx (bump pos) fs)
  | .each e x b nx, pos, fs =>
    let l := g.fresh s fs .coll e 0
    .each l
      ((itemsOf s.heap (l.v.getD .undef)).zipIdx.map fun (y, i) =>
        ((y, 0), g.mountT s b (0 :: pos) (⟨⟨pos, e, x⟩, l.v.getD .undef, i, (y, 0)⟩ :: fs)))
      (g.mountT s nx (bump pos) fs)

/-- Whether the items of the iterations changed between `os` (before the update) and `fs`: the
    signal `d` is the item of one of them, and its source was invalidated. -/
def itemsChg : List RFrame → List RFrame → Dep → Bool
  | o :: os, f :: fs, d =>
    (d == .item (ipath (f :: fs)) && !veq o.item f.item) || itemsChg os fs d
  | _, _, _ => false

/-- Whether an expression is evaluated again: one of the signals that its last evaluation recorded
    changed. `chg` is about the bindings and the deeply reactive objects. -/
def touched (chg : Dep → Bool) (os fs : List RFrame) (l : Leaf) : Bool :=
  l.deps.any fun d => chg d || itemsChg os fs d

/-- The update of an expression (sec-legacy-template-expressions). -/
def Cfg.refresh (g : Cfg) (s : Snap) (chg : Dep → Bool) (os fs : List RFrame) (k : Kind) (e : Expr)
    (l : Leaf) : Leaf :=
  if touched chg os fs l then g.fresh s fs k e l.runs else l

/-- The source of an item after an update: it is set to the new item when the block was updated
    (InternalSet with SafeEquals, sec-each-block-runtime), and invalidated when the item was
    assigned through its context binding (sec-legacyeachitemassign step 3). -/
def nextItem (set inv : Bool) (old : VV) (x : Val) : VV :=
  let a := if set then LegacyFull.jsSet O false old x else old
  if inv then LegacyFull.jsSet O false a a.1 else a

/-- The update of a template in a flush in which the signals `chg` changed. `os` are the iterations
    before the update and `fs` the current ones. An each block whose collection expression is
    evaluated again keeps its iterations by index. -/
def Cfg.updateT (g : Cfg) (s : Snap) (chg : Dep → Bool) :
    Tpl → List Nat → List RFrame → List RFrame → Dom → Dom
  | .text e nx, pos, os, fs, .leaf l nd =>
    .leaf (g.refresh s chg os fs .text e l) (g.updateT s chg nx (bump pos) os fs nd)
  | .elem e nx, pos, os, fs, .leaf l nd =>
    .leaf (g.refresh s chg os fs .this e l) (g.updateT s chg nx (bump pos) os fs nd)
  | .button _ nx, pos, os, fs, .btn nd => .btn (g.updateT s chg nx (bump pos) os fs nd)
  | .select _ _ b nx, pos, os, fs, .sel bd nd =>
    .sel (g.updateT s chg b (0 :: pos) os fs bd) (g.updateT s chg nx (bump pos) os fs nd)
  | .each e x b nx, pos, os, fs, .each l its nd =>
    let l' := g.refresh s chg os fs .coll e l
    let set := touched chg os fs l
    let vals := if set then itemsOf s.heap (l'.v.getD .undef) else its.map (·.1.1)
    .each l'
      (vals.zipIdx.map fun (y, i) =>
        match its[i]? with
        | some (o, d) =>
          let it := nextItem set (chg (.item ((pos, i) :: ipath fs))) o y
          (it, g.updateT s chg b (0 :: pos) (⟨⟨pos, e, x⟩, l.v.getD .undef, i, o⟩ :: os)
            (⟨⟨pos, e, x⟩, l'.v.getD .undef, i, it⟩ :: fs) d)
        | none =>
          ((y, 0), g.mountT s b (0 :: pos) (⟨⟨pos, e, x⟩, l'.v.getD .undef, i, (y, 0)⟩ :: fs)))
      (g.updateT s chg nx (bump pos) os fs nd)
  | _, _, _, _, d => d

/-! ## Handlers -/

/-- An assignment or a mutation that a handler performed: the binding at the root of the target,
    whether the target is a member expression, the scope of the root when it is the context of an
    each block, and the values of the bindings before it. -/
structure Target where
  bind : Bind
  member : Bool
  scope : List SFrame
  env : String → VV

/-- The state of a handler: the sources and the reactive statements, the heap, the parameter of the
    function that runs, the signals other than sources that changed (`log`), the assignments
    performed so far, and whether nothing threw. -/
structure HState where
  rs : RState VV
  heap : Heap
  loc : Option (String × Val)
  log : List Dep
  targets : List Target
  ok : Bool

/-- Storing `v` in the binding `n` of a script: LegacyAssign (sec-legacyassign) on its source when
    it is reactive; otherwise the variable is assigned as in JavaScript, and no signal changes. -/
def Cfg.store (g : Cfg) (st : HState) (n : String) (v : Val) : HState :=
  if g.c.reactive n then
    { st with rs := write veq g.c.order st.rs (n, LegacyFull.jsSet O false (st.rs.env n) v) }
  else { st with rs := { st.rs with env := upd st.rs.env n (v, (st.rs.env n).2) } }

/-- Invalidation of the binding `n` as by step 3 of LegacyMutate (sec-legacymutate). -/
def Cfg.invalidate (g : Cfg) (st : HState) (n : String) : HState :=
  if g.c.reactive n then g.store st n (st.rs.env n).1 else st

/-- The identity of the iteration of the block at position `p`. -/
def ipathAt : List RFrame → List Nat → List (List Nat × Nat)
  | [], _ => []
  | f :: fs, p => if f.sf.pos = p then ipath (f :: fs) else ipathAt fs p

/-- Invalidation of one element of step 3 of LegacyEachItemAssign (sec-legacyeachitemassign). -/
def Cfg.invalidateB (g : Cfg) (fs : List RFrame) (st : HState) : Bind → HState
  | .inst n => g.invalidate st n
  | .ctx p _ => { st with log := st.log ++ [.item (ipathAt fs p)] }

/-- The signals that change when the object `r` of the heap `h` gets the properties `o'`. -/
def objChanges (pr : List Nat) (h : Heap) (r : Nat) (o' : List (String × Val)) : List Dep :=
  if r ∈ pr then
    let o := (h[r]?).getD []
    let ks := (o ++ o').map Prod.fst
    (if o.map Prod.fst = o'.map Prod.fst then [] else [.keys r]) ++
      (ks.filter fun k => decide (o.lookup k ≠ o'.lookup k)).map (.prop r)
  else []

/-- The object `r` gets the properties `o'`: the signals of a deeply reactive object change. -/
def HState.setObj (st : HState) (pr : List Nat) (r : Nat) (o' : List (String × Val)) : HState :=
  { st with heap := st.heap.modify r fun _ => o', log := st.log ++ objChanges pr st.heap r o' }

/-- Whether `v` can be stored in the object `r`: storing an object that is not deeply reactive in
    one that is creates a proxy (sec-state-proxies), which is not modelled. -/
def storable (pr : List Nat) (r : Nat) (v : Val) : Bool :=
  match v with
  | .ref q => decide (r ∈ pr → q ∈ pr)
  | _ => true

/-- Reading a name in a handler or function. -/
def Cfg.hrd (g : Cfg) (fs : List RFrame) (st : HState) : Rd :=
  match st.loc with
  | some (p, v) => withParam (g.rd ⟨st.rs.env, st.heap⟩ fs) p v
  | none => g.rd ⟨st.rs.env, st.heap⟩ fs

/-- Evaluation of an expression in a handler or function (its reads have no effect). -/
def Cfg.heval (g : Cfg) (fs : List RFrame) (st : HState) (e : Expr) : Option Val :=
  (evalE g.c.proxies st.heap (callFn g.c st.heap (g.top ⟨st.rs.env, st.heap⟩) depth) (g.hrd fs st) e).1

/-- The innermost iteration whose context is `n`, with the iterations around it. -/
def findFrame : List RFrame → String → Option (RFrame × List RFrame)
  | [], _ => none
  | f :: fs, n => if f.sf.ctx = n then some (f, fs) else findFrame fs n

/-- Whether `n` can be assigned: not a constant and not an import (constant_assignment). -/
def Comp.assignable (c : Comp) (n : String) : Bool :=
  ((c.decl? n).map fun d => !(d.kind == .const_ || d.kind == .import_)).getD
    (c.implicit n || c.isStore n)

/-- Records an assignment that is about to be performed. -/
def HState.note (st : HState) (b : Bind) (member : Bool) (sc : List SFrame) : HState :=
  { st with targets := st.targets ++ [⟨b, member, sc, st.rs.env⟩] }

/-- The object and the key of the place `v.ks` (`none`: the evaluation throws, or the place is not
    in the model). -/
def placeOf (h : Heap) (v : Val) (ks : List String) : Option (Nat × String) :=
  Pkg91AnnexBLegacy05.placeOf h v ks

/-- `v` written to the property `k` of object `r`. -/
def HState.put (st : HState) (pr : List Nat) (r : Nat) (k : String) (v : Val) : HState :=
  st.setObj pr r (setProp ((st.heap[r]?).getD []) k v)

/-- The invalidations that follow a mutation rooted at `b` (sec-legacymutate step 3,
    sec-legacyeachitemassign step 3, sec-legacy-select-indirect). -/
def Cfg.afterMutation (g : Cfg) (fs : List RFrame) (st : HState) (b : Bind) (sc : List SFrame) :
    HState :=
  let st := match b with
    | .inst n => g.invalidate st n
    | .ctx _ _ => (g.c.itemBindings sc).foldl (g.invalidateB fs) st
  (g.c.indirect b).foldl g.invalidate st

/-- Whether the properties are those of an array: `"0"`, `"1"`, ... -/
def isArray (o : List (String × Val)) : Bool :=
  o.map Prod.fst == (List.range o.length).map toString

/-- The properties of an array after a call of a method. -/
def Method.apply (o : List (String × Val)) (v : Val) : Method → List (String × Val)
  | .push _ => o ++ [(toString o.length, v)]
  | .pop => o.dropLast
  | .fill _ => o.map fun p => (p.1, v)

/-- The argument of a method call. -/
def Method.arg : Method → Expr
  | .push e | .fill e => e
  | .pop => .lit .undef

/-- One statement of a handler or function, in the iterations `fs`; `callee i v` runs the body of
    the function `i` with the argument `v`.

* An assignment to a binding: LegacyAssign (sec-legacyassign), or LegacyEachItemAssign for the
  context of an each block (sec-legacyeachitemassign).
* A mutation: the property is written, then the binding is invalidated (sec-legacymutate), with the
  bindings of sec-legacy-select-indirect.
* A call of a method changes the array and invalidates no binding (legacy.state.method-call). -/
def Cfg.execOp (g : Cfg) (callee : Nat → Val → HState → HState) (fs : List RFrame) (st : HState)
    (o : Op) : HState :=
  if !st.ok then st else
  let isLoc (r : String) : Bool := (st.loc.map fun p => p.1 == r).getD false
  let fail := { st with ok := false }
  match o with
  | .assign r ks e =>
    match g.heval fs st e with
    | none => fail
    | some v =>
      match ks, isLoc r, findFrame fs r with
      | [], true, _ => { st with loc := some (r, v) }
      | [], false, some (f, outer) =>
        match placeOf st.heap f.coll [toString f.idx] with
        | none => fail
        | some (q, k) =>
          if !storable g.c.proxies q v then fail else
          (g.c.itemBindings (scopeOf (f :: outer))).foldl (g.invalidateB fs)
            ((st.note (.ctx f.sf.pos r) false (scopeOf (f :: outer))).put g.c.proxies q k v)
      | [], false, none =>
        if !g.c.assignable r then fail else g.store (st.note (.inst r) false []) r v
      | k0 :: ks, loc, frame =>
        match placeOf st.heap (g.hrd fs st r).1 (k0 :: ks) with
        | none => fail
        | some (q, k) =>
          if !storable g.c.proxies q v then fail else
          match loc, frame with
          | true, _ => st.put g.c.proxies q k v
          | false, some (f, outer) =>
            g.afterMutation fs ((st.note (.ctx f.sf.pos r) true (scopeOf (f :: outer))).put
              g.c.proxies q k v) (.ctx f.sf.pos r) (scopeOf (f :: outer))
          | false, none =>
            g.afterMutation fs ((st.note (.inst r) true []).put g.c.proxies q k v) (.inst r) []
  | .method r ks m =>
    match (walk g.c.proxies st.heap (g.hrd fs st r).1 ks).1, g.heval fs st m.arg with
    | some (.ref q), some v =>
      if isArray ((st.heap[q]?).getD []) && storable g.c.proxies q v then
        st.setObj g.c.proxies q (m.apply ((st.heap[q]?).getD []) v)
      else fail
    | _, _ => fail
  | .call f a =>
    match (g.hrd fs st f).1, g.heval fs st a with
    | .fn i, some v => { callee i v st with loc := st.loc }
    | _, _ => fail

/-- A call of the function `i` as a statement, with at most `k` nested calls: its statements run
    outside the each blocks, with the parameter. -/
def Cfg.callProc (g : Cfg) : Nat → Nat → Val → HState → HState
  | 0, _, _, st => { st with ok := false }
  | k + 1, i, v, st =>
    match g.c.fns[i]? with
    | some ⟨p, .proc ops⟩ => ops.foldl (g.execOp (g.callProc k) []) { st with loc := some (p, v) }
    | some ⟨_, .ret _⟩ => st
    | none => { st with ok := false }

/-! ## Instances -/

/-- The `beforeUpdate` and `afterUpdate` callbacks: the update signals that they read at their last
    run (sec-legacy-lifecycle-client), and the number of flushes in which they ran. -/
structure Callbacks where
  deps : List Dep
  runs : Nat
deriving DecidableEq, Repr, Inhabited

/-- The state of an instance between events. -/
structure MState where
  rs : RState VV
  heap : Heap
  dom : Dom
  cb : Callbacks
  ok : Bool

/-- The state of the bindings and the heap. -/
def MState.snap (m : MState) : Snap := ⟨m.rs.env, m.heap⟩

/-- The names of the bindings of the scripts. -/
def Comp.names (c : Comp) : List String :=
  dedup (c.decls.map (·.name) ++ c.lhs ++ c.stores.map Prod.fst)

/-- The update signals of the component (sec-legacy-lifecycle-client): the sources of its legacy
    state and implicitly declared bindings and of its store subscriptions, and its props, read
    recursively. An import is not legacy state (step 2 of sec-islegacystate), so it is none of them, also
    when the component mutates it. -/
def Cfg.updateSignals (g : Cfg) (s : Snap) : List Dep :=
  g.c.names.flatMap fun n =>
    if g.c.isProp n then .src n :: deepReads g.c.proxies s.heap (s.env n).1
    else if isLegacyState g.c n || g.c.implicit n || g.c.isStore n then
      [.src n]
    else []

/-- The body of the statement `r` with the heap `h` (sec-legacy-reactive-client). -/
def Cfg.body (g : Cfg) (h : Heap) (r : RStmt) (env : String → VV) : List (String × VV) :=
  match g.c.stmts[r.id]? with
  | some (.assign x e) | some (.block x e) =>
    [(x, LegacyFull.jsSet O false (env x) ((g.eval ⟨env, h⟩ [] e).1.getD .undef))]
  | _ => []

/-- The expression that a statement evaluates. -/
def Stmt.expr : Stmt → Expr
  | .assign _ e | .block _ e | .log e => e

/-- Whether none of the runs `seg` of statements threw. -/
def Cfg.runsOk (g : Cfg) (h : Heap) (seg : List (RStmt × (String → VV))) : Bool :=
  seg.all fun (r, env) => match g.c.stmts[r.id]? with
    | some s => (g.eval ⟨env, h⟩ [] s.expr).1.isSome
    | none => true

/-- Whether no evaluation of the DOM threw. -/
def okT : Tpl → Dom → Bool
  | .nil, .nil => true
  | .text _ nx, .leaf l nd | .elem _ nx, .leaf l nd => l.v.isSome && okT nx nd
  | .button _ nx, .btn nd => okT nx nd
  | .select _ _ b nx, .sel bd nd => okT b bd && okT nx nd
  | .each _ _ b nx, .each l its nd => l.v.isSome && (its.all fun x => okT b x.2) && okT nx nd
  | _, _ => false

/-- The values of the bindings after the scripts. -/
def Comp.env0 (c : Comp) (n : String) : VV :=
  (((c.decl? n).map (·.val)).getD ((c.stores.lookup n).getD .undef), 0)

/-- Instantiation: the reactive statements run at the initial flush, the template is instantiated
    and the callbacks run. -/
def Cfg.mount (g : Cfg) : MState :=
  let rs := flush veq g.c.order (g.body g.c.heap) (initial g.c.order g.c.env0)
  let s : Snap := ⟨rs.env, g.c.heap⟩
  let dom := g.mountT s g.c.tpl [0] []
  { rs, heap := g.c.heap, dom, cb := ⟨g.updateSignals s, 1⟩,
    ok := g.runsOk g.c.heap rs.trace && okT g.c.tpl dom }

/-- The signals that changed in an event: a source whose version differs, or a signal of the
    log. -/
def changedSig (e1 e2 : String → VV) (log : List Dep) : Dep → Bool
  | .src n => !veq (e1 n) (e2 n)
  | d => log.contains d

/-- The flush after a handler: the dirty reactive statements run, then the expressions of the
    template and the callbacks that recorded a changed signal. -/
def Cfg.settle (g : Cfg) (m : MState) (a : HState) : MState :=
  let rs := flush veq g.c.order (g.body a.heap) a.rs
  let s : Snap := ⟨rs.env, a.heap⟩
  let chg := changedSig m.rs.env rs.env a.log
  let dom := g.updateT s chg g.c.tpl [0] [] [] m.dom
  { rs, heap := a.heap, dom,
    cb := if m.cb.deps.any chg then ⟨g.updateSignals s, m.cb.runs + 1⟩ else m.cb,
    ok := a.ok && g.runsOk a.heap (rs.trace.drop m.rs.trace.length) && okT g.c.tpl dom }

/-- The state of a handler that starts in `m`. -/
def MState.start (m : MState) : HState :=
  { rs := m.rs, heap := m.heap, loc := none, log := [], targets := [], ok := true }

/-- The state after the statements `ops` of a handler in the iterations `fs`. -/
def Cfg.handler (g : Cfg) (m : MState) (fs : List RFrame) (ops : List Op) : HState :=
  ops.foldl (g.execOp (g.callProc depth) fs) m.start

/-- The handlers of the buttons of a DOM in document order, each with the iterations around it. -/
def controls : Tpl → List Nat → List RFrame → Dom → List (List RFrame × List Op)
  | .text _ nx, pos, fs, .leaf _ nd | .elem _ nx, pos, fs, .leaf _ nd => controls nx (bump pos) fs nd
  | .button ops nx, pos, fs, .btn nd => (fs, ops) :: controls nx (bump pos) fs nd
  | .select _ _ b nx, pos, fs, .sel bd nd =>
    controls b (0 :: pos) fs bd ++ controls nx (bump pos) fs nd
  | .each e x b nx, pos, fs, .each l its nd =>
    (its.zipIdx.flatMap fun ((it, d), i) =>
      controls b (0 :: pos) (⟨⟨pos, e, x⟩, l.v.getD .undef, i, it⟩ :: fs) d) ++
      controls nx (bump pos) fs nd
  | _, _, _, _ => []

/-- An event: a click on the button number `k` of the document, or the parent passes `v` to the
    prop `n`. -/
inductive Event where
  | click (k : Nat)
  | prop (n : String) (v : Val)
deriving DecidableEq, Repr, Inhabited

/-- What an event does before the flush. -/
def Cfg.fire (g : Cfg) (m : MState) : Event → HState
  | .click k => match (controls g.c.tpl [0] [] m.dom)[k]? with
    | some (fs, ops) => g.handler m fs ops
    | none => m.start
  | .prop n v => if g.c.isProp n then g.store (m.start.note (.inst n) false []) n v else m.start

/-- An event followed by `flushSync()`. -/
def Cfg.step (g : Cfg) (m : MState) (ev : Event) : MState := g.settle m (g.fire m ev)

/-- The states that an instance reaches. -/
inductive Reach (g : Cfg) : MState → Prop where
  | mount : Reach g g.mount
  | step {m : MState} (ev : Event) : Reach g m → Reach g (g.step m ev)

/-! ## Places of the template -/

/-- A step of a path in a DOM: to the next node, or into the body (of iteration `i`). -/
inductive Dir where
  | next
  | into (i : Nat)
deriving DecidableEq, Repr, Inhabited

/-- The template expression at the path `p` of a DOM: the iterations around it, its kind, the
    expression, and its state. -/
def leafAt : Tpl → List Nat → List RFrame → Dom → List Dir → Option (List RFrame × Kind × Expr × Leaf)
  | .text e nx, pos, fs, .leaf l nd, p => match p with
    | [] => some (fs, .text, e, l)
    | .next :: p => leafAt nx (bump pos) fs nd p
    | _ => none
  | .elem e nx, pos, fs, .leaf l nd, p => match p with
    | [] => some (fs, .this, e, l)
    | .next :: p => leafAt nx (bump pos) fs nd p
    | _ => none
  | .button _ nx, pos, fs, .btn nd, p => match p with
    | .next :: p => leafAt nx (bump pos) fs nd p
    | _ => none
  | .select _ _ b nx, pos, fs, .sel bd nd, p => match p with
    | .next :: p => leafAt nx (bump pos) fs nd p
    | .into _ :: p => leafAt b (0 :: pos) fs bd p
    | _ => none
  | .each e x b nx, pos, fs, .each l its nd, p => match p with
    | [] => some (fs, .coll, e, l)
    | .next :: p => leafAt nx (bump pos) fs nd p
    | .into i :: p => match its[i]? with
      | some (it, d) => leafAt b (0 :: pos) (⟨⟨pos, e, x⟩, l.v.getD .undef, i, it⟩ :: fs) d p
      | none => none
  | _, _, _, _, _ => none

/-- The template expression at the path `p` of the instance. -/
def Cfg.at (g : Cfg) (m : MState) (p : List Dir) : Option (List RFrame × Kind × Expr × Leaf) :=
  leafAt g.c.tpl [0] [] m.dom p

end SvelteLegacy.Pkg91AnnexBLegacy04
