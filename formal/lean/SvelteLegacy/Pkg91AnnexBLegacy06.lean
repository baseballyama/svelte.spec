/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-06): reactive statements with their bodies
  (sec-legacy-reactive-declarations), in a chain of legacy component instances.

  A component (`Comp`) is a list of declarations, functions, and script statements, some of them
  labelled `$`, over a small statement language (`Stmt`) with blocks, `if`, loops, `break`,
  `break $`, functions, destructuring and member assignments. The static semantics is computed from
  that syntax: the references with the excluded ones (sec-legacy-reactive-dependencies), handed to
  `stmtOf` and `orderReactiveStatements` of `SvelteLegacy.Reactive`, and the implicit declarations
  (`implicitDeclarations`). An application (`App`) is a chain of instances, each one the child of
  the one before, with props passed as constants, expressions `{x}` or `bind:`, and stores.

  At run time (sec-legacy-reactive-client) the bindings are sources (`Src`): a bound prop is the
  source of the parent, `$store` is the store, and an unbound prop is a source of its own that is
  brought up to date when its instance is reached. A batch visits the instances in tree order and
  runs, for each, two passes over its dirty reactive statement effects (the effects, and the extra
  effect of sec-legacy-reactive-client); a flush repeats batches until nothing is dirty. Every write
  goes through CheckMutation (sec-checkmutation). The state keeps a trace of the events, on which
  the theorems are stated.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.FlushProofs
import SvelteLegacy.State

namespace SvelteLegacy.Pkg91AnnexBLegacy06

open SvelteCore

/-! ## Values -/

/-- The primitive values of the model. -/
inductive Sc where
  | undef
  | nan
  | num (n : Int)
deriving DecidableEq, Repr, Inhabited

/-- The values of the model: primitives, and objects as the list of their properties. Objects have
    no identity (a binding owns its object); the property values are primitives. -/
inductive Val where
  | sc (s : Sc)
  | obj (fs : List (Sc × Sc))
deriving DecidableEq, Repr, Inhabited

/-- ECMA-262 Type of the values of the model. -/
def valTypeOf : Val → JsType
  | .sc .undef => .undefined
  | .sc _ => .number
  | .obj _ => .object

/-- ECMA-262 IsStrictlyEqual on the values of the model: NaN is not equal to itself. -/
def seq (a b : Val) : Bool := decide (a = b) && decide (a ≠ .sc .nan)

/-- The runtime oracle of the model's values: only `typeOf` and `isStrictlyEqual`, which SafeEquals
    (sec-safeequals) uses, are used; every operation that would run JavaScript throws. -/
def O : JsOracle Val Unit where
  undefined := .sc .undef
  null := .sc .undef
  ofBool b := .sc (.num (if b then 1 else 0))
  ofString _ := .sc .undef
  ofNat n := .sc (.num n)
  ofHost _ := .sc .undef
  toHost? _ := none
  intrinsic _ := .sc .undef
  typeOf := valTypeOf
  toBoolean v := decide (v ≠ .sc .undef)
  isStrictlyEqual := seq
  sameValue a b := decide (a = b)
  sameValueZero a b := decide (a = b)
  isCallable _ _ := false
  isArray _ _ := false
  evaluate _ _ := throwThe Val (.sc .undef)
  execute _ _ := throwThe Val (.sc .undef)
  instantiate _ _ := throwThe Val (.sc .undef)
  bindPattern _ _ _ := throwThe Val (.sc .undef)
  bindParameters _ _ _ := throwThe Val (.sc .undef)
  call _ _ _ _ := throwThe Val (.sc .undef)
  get _ _ _ := throwThe Val (.sc .undef)
  set _ _ _ _ := throwThe Val (.sc .undef)
  toStr _ _ := throwThe Val (.sc .undef)
  listFromArrayLike _ _ := throwThe Val (.sc .undef)
  ownEntries _ _ := throwThe Val (.sc .undef)

/-- The equality of the source of a legacy binding (sec-legacy-state-runtime): SafeEquals
    (sec-safeequals, `safeEquals`), of the new value and the current one. -/
def same (new old : Val) : Bool := safeEquals O new old

/-- ECMA-262 addition on the primitives of the model: a sum with undefined or NaN is NaN. -/
def addV : Val → Val → Val
  | .sc (.num a), .sc (.num b) => .sc (.num (a + b))
  | _, _ => .sc .nan

/-- A value as a property key or a property value. -/
def Val.toSc : Val → Sc
  | .sc s => s
  | .obj _ => .nan

/-- ECMA-262 Get of property `k`. -/
def memGet : Val → Sc → Val
  | .obj fs, k => .sc ((fs.lookup k).getD .undef)
  | .sc _, _ => .sc .undef

/-- An object with property `k` set to `v`. -/
def setField : List (Sc × Sc) → Sc → Sc → List (Sc × Sc)
  | [], k, v => [(k, v)]
  | p :: t, k, v => if p.1 = k then (k, v) :: t else p :: setField t k v

/-! ## Syntax -/

/-- Expressions: numbers, identifiers, member expressions `o[k]`, `$$props.n`, `$$restProps.n`,
    sums, and calls `g()` of a function of the instance script. -/
inductive Expr where
  | lit (n : Int)
  | var (x : String)
  | mem (o : String) (k : Expr)
  | prop (n : String)
  | rest (n : String)
  | add (a b : Expr)
  | call (g : String)
deriving DecidableEq, Repr, Inhabited

/-- Conditions: an expression, or `a < b`. -/
inductive Cond where
  | truthy (e : Expr)
  | lt (a b : Expr)
deriving DecidableEq, Repr, Inhabited

/-- Assignment targets: an identifier or a member expression `o[k]`. -/
inductive Tgt where
  | id (x : String)
  | mem (o : String) (k : Expr)
deriving DecidableEq, Repr, Inhabited

/-- Statements (ECMA-262 §14), the possible bodies of a reactive statement
    (legacy.reactive.statement-kinds).

* `assign t e`: `t = e;`, `compound t e`: `t += e;`, `update t`: `t++;`;
* `destr ps`: a destructuring assignment `[t1, t2] = [e1, e2];`;
* `log k e`: `console.log(k, e);`;
* `ite c a b`: `if (c) a else b`; `block s`: `{ s }`;
* `constIn x e b`: `{ const x = e; b }`;
* `loop n b`: `for (let i = 0; i < n; i++) b`;
* `brk`: `break;`, `brkS`: `break $;`;
* `iife b`: `(() => { b })();`, `fn b`: a function with the body `b` that is defined and not called;
* `call f`: `f();` for a function of the instance script. -/
inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | block (s : Stmt)
  | assign (t : Tgt) (e : Expr)
  | compound (t : Tgt) (e : Expr)
  | update (t : Tgt)
  | destr (ps : List (Tgt × Expr))
  | log (k : Nat) (e : Expr)
  | ite (c : Cond) (a b : Stmt)
  | constIn (x : String) (e : Expr) (b : Stmt)
  | loop (n : Nat) (b : Stmt)
  | brk
  | brkS
  | iife (b : Stmt)
  | fn (b : Stmt)
  | call (f : String)
deriving DecidableEq, Repr, Inhabited

/-- A declaration of the instance script: `export let name;` when `prop`, otherwise
    `let name = init;`. -/
structure Decl where
  name : String
  prop : Bool
  init : Val
deriving DecidableEq, Repr, Inhabited

/-- A legacy component. `getters` are functions `function g() { return e; }`, `procs` functions
    `function f() { s }`; `script` is the rest of the instance script in source order, each
    statement with whether it is labelled `$`; `shows` are the expressions that the template
    renders. `module` are the `let` bindings of the module script, which are not reactive
    (legacy.state.module-script). An import whose value is only mutated behaves as a declaration
    `let name = init;` (sec-legacy-reactive-dependencies: imports are reactive dependencies). -/
structure Comp where
  decls : List Decl
  getters : List (String × Expr)
  procs : List (String × Stmt)
  script : List (Bool × Stmt)
  shows : List Expr
  module : List (String × Val) := []
deriving DecidableEq, Repr, Inhabited

/-- How the parent passes a prop: a constant, `p={x}`, or `bind:p={x}`. -/
inductive Pass where
  | const (v : Val)
  | var (x : String)
  | bind (x : String)
deriving DecidableEq, Repr, Inhabited

/-- An instance: a component and the props that it is passed. -/
structure Inst where
  comp : Comp
  passes : List (String × Pass)
deriving DecidableEq, Repr, Inhabited

/-- A chain of instances: instance `i + 1` is the child of instance `i`. `stores` are the stores
    that every component imports, named with the `$` of their subscriptions. -/
structure App where
  insts : List Inst
  stores : List (String × Val)
deriving DecidableEq, Repr, Inhabited

/-! ## Static semantics -/

/-- The identifier references of an expression in source order, each with whether it is excluded
    (sec-legacy-reactive-dependencies). `ex` is whether the expression is the target of an `=`
    assignment or reached from it through member expressions only; an operand of a sum and a callee
    are never excluded. -/
def Expr.refsIn (ex : Bool) : Expr → List (String × Bool)
  | .lit _ => []
  | .var x => [(x, ex)]
  | .mem o k => (o, ex) :: k.refsIn ex
  | .prop _ => [("$$props", ex)]
  | .rest _ => [("$$restProps", ex)]
  | .add a b => a.refsIn false ++ b.refsIn false
  | .call g => [(g, false)]

/-- The references of an expression that is not an assignment target. -/
def Expr.refs (e : Expr) : List (String × Bool) := e.refsIn false

/-- The references of a condition. -/
def Cond.refs : Cond → List (String × Bool)
  | .truthy e => e.refs
  | .lt a b => a.refs ++ b.refs

/-- The references of a target; `ex` is whether it is the left-hand side of `=`. -/
def Tgt.refs (ex : Bool) : Tgt → List (String × Bool)
  | .id x => [(x, ex)]
  | .mem o k => (o, ex) :: k.refsIn ex

/-- The identifiers that an assignment to the target assigns (sec-legacy-reactive-dependencies: a
    member expression contributes nothing). -/
def Tgt.assigned : Tgt → List String
  | .id x => [x]
  | .mem _ _ => []

/-- The root identifier of a target. -/
def Tgt.root : Tgt → String
  | .id x => x
  | .mem o _ => o

/-- The identifier references of a statement, nested functions included, in source order, with the
    excluded ones marked (sec-legacy-reactive-dependencies). An element of a destructuring pattern is
    not the left-hand side itself, so it is not excluded. A reference that the `const` of an
    enclosing block binds is not a reference to a binding of the component. -/
def Stmt.refs : Stmt → List (String × Bool)
  | .skip | .brk | .brkS => []
  | .seq a b => a.refs ++ b.refs
  | .block s => s.refs
  | .assign t e => t.refs true ++ e.refs
  | .compound t e => t.refs false ++ e.refs
  | .update t => t.refs false
  | .destr ps => (ps.flatMap fun p => p.1.refs false) ++ ps.flatMap fun p => p.2.refs
  | .log _ e => e.refs
  | .ite c a b => c.refs ++ a.refs ++ b.refs
  | .constIn x e b => e.refs ++ b.refs.filter fun p => p.1 != x
  | .loop _ b => b.refs
  | .iife b => b.refs
  | .fn b => b.refs
  | .call f => [(f, false)]

/-- The targets of the assignment and update expressions of a statement, nested functions included
    (sec-legacy-reactive-dependencies): the identifiers of the target of an assignment, and the root
    of the operand of an update expression. -/
def Stmt.targets : Stmt → List String
  | .skip | .brk | .brkS | .log _ _ | .call _ => []
  | .seq a b => a.targets ++ b.targets
  | .block s => s.targets
  | .assign t _ => t.assigned
  | .compound t _ => t.assigned
  | .update t => [t.root]
  | .destr ps => ps.flatMap fun p => p.1.assigned
  | .ite _ a b => a.targets ++ b.targets
  | .constIn _ _ b => b.targets
  | .loop _ b => b.targets
  | .iife b => b.targets
  | .fn b => b.targets

/-- What `stmtOf` reads about the body of a reactive statement. -/
def Stmt.reactiveRefs (s : Stmt) : ReactiveRefs := { refs := s.refs, targets := s.targets }

/-- The identifiers of the left-hand side when the statement is an expression statement whose
    expression is an assignment (sec-legacy-reactive-implicit); an update expression is not an
    assignment expression, and a block is not an expression statement. -/
def Stmt.lhs : Stmt → List String
  | .assign t _ => t.assigned
  | .compound t _ => t.assigned
  | .destr ps => ps.flatMap fun p => p.1.assigned
  | _ => []

/-- The bodies of the reactive statements, in source order. -/
def Comp.bodies (c : Comp) : List Stmt := c.script.filterMap fun p => if p.1 then some p.2 else none

/-- The other statements of the instance script, in source order, as one statement. -/
def Comp.plain (c : Comp) : Stmt := c.script.foldr (fun p s => if p.1 then s else .seq p.2 s) .skip

/-- Whether the instance script or the module script declares `n`. -/
def Comp.declared (c : Comp) (n : String) : Bool :=
  c.decls.any (·.name == n) || c.getters.any (·.1 == n) || c.procs.any (·.1 == n) ||
    c.module.any (·.1 == n)

/-- Whether `n` is a declared prop (sec-legacy-props). -/
def Comp.isProp (c : Comp) (n : String) : Bool := c.decls.any fun d => d.name == n && d.prop

/-- The implicitly declared bindings (sec-legacy-reactive-implicit). -/
def Comp.implicit (c : Comp) : List String := implicitDeclarations (c.bodies.flatMap Stmt.lhs) c.declared

/-- Instance `i`. -/
def App.inst (app : App) (i : Nat) : Inst := app.insts[i]?.getD default

/-- The component of instance `i`. -/
def App.comp (app : App) (i : Nat) : Comp := (app.inst i).comp

/-- Whether `n` resolves to a binding of the component of instance `i`: a declared one, an implicitly
    declared one, a store subscription, `$$props` or `$$restProps`. -/
def App.known (app : App) (i : Nat) (n : String) : Bool :=
  (app.comp i).declared n || (app.comp i).implicit.contains n || app.stores.any (·.1 == n) ||
    n == "$$props" || n == "$$restProps"

/-- The reactive statements of instance `i` in source order, with their dependencies and
    assignments (`stmtOf`, sec-legacy-reactive-dependencies). -/
def App.rstmts (app : App) (i : Nat) : List RStmt :=
  (app.comp i).bodies.zipIdx.map fun p => stmtOf p.2 (app.known i) p.1.reactiveRefs

/-- The reactive statements of instance `i` in the order of OrderReactiveStatements
    (sec-orderreactivestatements); empty when the component is rejected. -/
def App.order (app : App) (i : Nat) : List RStmt :=
  match orderReactiveStatements (app.rstmts i) with
  | .ok o => o
  | .error _ => []

/-- The body of the reactive statement `r` of instance `i`. -/
def App.body (app : App) (i : Nat) (r : RStmt) : Stmt := ((app.comp i).bodies[r.id]?).getD .skip

/-! ## Sources -/

/-- A source: an instance binding, or a store. -/
inductive Src where
  | own (i : Nat) (n : String)
  | store (n : String)
deriving DecidableEq, Repr, Inhabited

/-- Whether a name is that of a store subscription. -/
def isStore (n : String) : Bool := n.startsWith "$"

/-- Whether `n` refers to a binding of the module script: one that no declaration of the instance
    script shadows. -/
def Comp.isModule (c : Comp) (n : String) : Bool :=
  c.module.any (·.1 == n) && !(c.decls.any (·.name == n)) && !isStore n

/-- The source behind the binding `n` of instance `i`: the store of `$s`, for a prop passed with
    `bind:` the source of the parent's binding (sec-legacy-props-runtime), otherwise a source of
    the instance. -/
def App.loc (app : App) : Nat → String → Src
  | 0, n => if isStore n then .store n else .own 0 n
  | i + 1, n =>
    if isStore n then .store n
    else if (app.comp (i + 1)).isProp n then
      match (app.inst (i + 1)).passes.lookup n with
      | some (.bind x) => app.loc i x
      | _ => .own (i + 1) n
    else .own (i + 1) n

/-- The source of the parent that a passed prop of instance `i` reads. -/
def App.feedOf (app : App) : Nat → Pass → Option Src
  | i + 1, .var x => some (app.loc i x)
  | i + 1, .bind x => some (app.loc i x)
  | _, _ => none

/-- The sources behind the props passed to instance `i` whose names satisfy `keep`. -/
def App.propSrcs (app : App) (i : Nat) (keep : String → Bool) : List Src :=
  (app.inst i).passes.filterMap fun p => if keep p.1 then app.feedOf i p.2 else none

/-- The sources that a reactive statement effect of instance `i` reads for the dependency `n`
    (sec-legacy-reactive-client step 1): for `$$props`, every prop, ReadNestedState of the view; none
    for a binding of the module script, which is not reactive. -/
def App.srcs (app : App) (i : Nat) (n : String) : List Src :=
  if n = "$$props" then app.propSrcs i fun _ => true
  else if n = "$$restProps" then app.propSrcs i fun p => !(app.comp i).isProp p
  else if (app.comp i).isModule n then []
  else [app.loc i n]

/-- The sources that the effect of the reactive statement `r` of instance `i` reads. -/
def App.reads (app : App) (i : Nat) (r : RStmt) : List Src := r.deps.flatMap (app.srcs i)

/-- The props of instance `i` that are passed as `p={x}`, with `x`: each has a source of its own
    that follows the parent's value. -/
def App.unbound (app : App) (i : Nat) : List (String × String) :=
  (app.inst i).passes.filterMap fun p => match p.2 with
    | .var x => if (app.comp i).isProp p.1 then some (p.1, x) else none
    | _ => none

/-! ## Evaluation of expressions -/

/-- The value of the property `n` of `$$props` in instance `i`: the value that the parent passes. -/
def App.propVal (app : App) (i : Nat) (env : Src → Val) (n : String) : Val :=
  match (app.inst i).passes.lookup n with
  | some (.const v) => v
  | some p => match app.feedOf i p with
    | some s => env s
    | none => .sc .undef
  | none => .sc .undef

/-- The value of an identifier: a constant of an enclosing block (`ρ`) or a binding. -/
def App.look (app : App) (i : Nat) (ρ : List (String × Val)) (env : Src → Val) (x : String) : Val :=
  (ρ.lookup x).getD (env (app.loc i x))

/-- Evaluate(e), where `G` gives the values of the calls. -/
def App.evalP (app : App) (i : Nat) (G : String → Val) (ρ : List (String × Val)) (env : Src → Val) :
    Expr → Val
  | .lit n => .sc (.num n)
  | .var x => app.look i ρ env x
  | .mem o k => memGet (app.look i ρ env o) (app.evalP i G ρ env k).toSc
  | .prop n => app.propVal i env n
  | .rest n => if (app.comp i).isProp n then .sc .undef else app.propVal i env n
  | .add a b => addV (app.evalP i G ρ env a) (app.evalP i G ρ env b)
  | .call g => G g

/-- Evaluate(e) in instance `i`. A function of the script reads the bindings when it is called. -/
def App.eval (app : App) (i : Nat) (ρ : List (String × Val)) (env : Src → Val) (e : Expr) : Val :=
  app.evalP i (fun g => match (app.comp i).getters.lookup g with
    | some b => app.evalP i (fun _ => .sc .undef) [] env b
    | none => .sc .undef) ρ env e

/-- ToBoolean on the values of the model. -/
def truthy : Val → Bool
  | .sc .undef | .sc .nan => false
  | .sc (.num n) => decide (n ≠ 0)
  | .obj _ => true

/-- `a < b` on the values of the model: false unless both are numbers. -/
def ltV : Val → Val → Bool
  | .sc (.num a), .sc (.num b) => decide (a < b)
  | _, _ => false

/-- The value of a condition. -/
def App.cond (app : App) (i : Nat) (ρ : List (String × Val)) (env : Src → Val) : Cond → Bool
  | .truthy e => truthy (app.eval i ρ env e)
  | .lt a b => ltV (app.eval i ρ env a) (app.eval i ρ env b)

/-! ## The state -/

/-- Who makes a write: the instance script of `i`, the body of a reactive statement of `i`, the
    update of a prop of `i` from its parent, or an event handler. -/
inductive Who where
  | script (i : Nat)
  | stmt (i : Nat) (r : RStmt)
  | sync (i : Nat)
  | handler
deriving DecidableEq, Repr, Inhabited

/-- The events of a run.

* `chg w s v`: a write by `w` changed the source `s` to `v` (InternalSet past step 1);
* `sync i p old new`: the prop `p` of instance `i`, whose value is `old`, is brought up to date
  with the value `new` of the parent;
* `script i`: the instance script of `i` starts;
* `turn i`: a run of the reactive statement effects of instance `i` starts;
* `run i r`: the body of the reactive statement `r` of instance `i` starts;
* `log i k v`: `console.log(k, v)`;
* `template i vs`: the template of instance `i` is evaluated (server), with the values shown. -/
inductive Ev where
  | chg (w : Who) (s : Src) (v : Val)
  | sync (i : Nat) (p : String) (old new : Val)
  | script (i : Nat)
  | turn (i : Nat)
  | run (i : Nat) (r : RStmt)
  | log (i k : Nat) (v : Val)
  | template (i : Nat) (vs : List Val)
deriving DecidableEq, Repr, Inhabited

/-- The state of an application (sec-legacy-reactive-client):

* `env`: the values of the sources;
* `dirty i r`: the effect of the reactive statement `r` of instance `i` is dirty;
* `ran r`: `r` has already run in the current run of the reactive statement effects;
* `fed i p`: the parent's source of the unbound prop `p` of `i` was written since `p` was last
  brought up to date;
* `trace`: the events so far;
* `err`: the code of an error that a reactive statement, a script or a handler threw. -/
structure St where
  env : Src → Val
  dirty : Nat → RStmt → Bool
  ran : RStmt → Bool
  fed : Nat → String → Bool
  trace : List Ev
  err : Option String

/-- An event is recorded. -/
def emit (e : Ev) (st : St) : St := { st with trace := st.trace ++ [e] }

/-! ## CheckMutation -/

/-- The kinds of the active reaction (sec-reactivity-effect-kinds). -/
inductive RKind where
  | derived
  | block
  | async
  | eager
  | effect
deriving DecidableEq, Repr, Inhabited

/-- The context of a write (sec-checkmutation): ActiveReaction (`none`: null), Untracking, the runes
    flag, and the sources that ActiveReaction owns. -/
structure MutCtx where
  reaction : Option RKind
  untracking : Bool
  runes : Bool
  owned : Src → Bool

/-- CheckMutation (sec-checkmutation): the code of the error, if any. -/
def checkMutation (ctx : MutCtx) (s : Src) : Option String :=
  match ctx.reaction with
  | none => none
  | some k =>
    if ctx.untracking && k != .eager then none
    else if !ctx.runes then none
    else if (k == .derived || k == .block || k == .async || k == .eager) && !ctx.owned s then
      some "state_unsafe_mutation"
    else none

/-- The context in which each writer runs in a legacy component. The body of a reactive statement
    runs in an effect of kind `render`, with Untrack (sec-legacy-reactive-client step 1). -/
def ctxOf : Who → MutCtx
  | .stmt _ _ => { reaction := some .effect, untracking := true, runes := false, owned := fun _ => false }
  | _ => { reaction := none, untracking := false, runes := false, owned := fun _ => false }

/-! ## Writes -/

/-- InternalSet (sec-internalset) of the source `s`: nothing if the value is SafeEquals to the
    current one (step 1); otherwise the value is stored, every reactive statement effect that
    reads `s` becomes dirty (MarkReactions, sec-markreactions), and so does every unbound prop that
    follows `s`. -/
def App.setSrc (app : App) (w : Who) (s : Src) (v : Val) (st : St) : St :=
  if same v (st.env s) then st
  else { st with
    env := fun t => if t = s then v else st.env t
    dirty := fun i r => st.dirty i r || (app.reads i r).contains s
    fed := fun i p => st.fed i p || (app.unbound i).any fun q => q.1 == p && decide (app.loc (i - 1) q.2 = s)
    trace := st.trace ++ [.chg w s v] }

/-- How the execution of a statement ends (ECMA-262 Completion Records): normally, by `break;`, by
    `break $;`, or by an exception with an error code. -/
inductive Cpl where
  | normal
  | brk
  | brkS
  | thrown (code : String)
deriving DecidableEq, Repr, Inhabited

/-- Set(s, v) (sec-set): CheckMutation, then InternalSet. -/
def App.write (app : App) (w : Who) (s : Src) (v : Val) (st : St) : St × Cpl :=
  match checkMutation (ctxOf w) s with
  | some c => (st, .thrown c)
  | none => (app.setSrc w s v st, .normal)

/-- PutValue on a target (sec-legacyassign, sec-legacymutate): a member expression changes the
    object and invalidates the binding as a whole. -/
def App.put (app : App) (w : Who) (i : Nat) (ρ : List (String × Val)) (t : Tgt) (v : Val) (st : St) :
    St × Cpl :=
  match t with
  | .id x => app.write w (app.loc i x) v st
  | .mem o k =>
    match st.env (app.loc i o) with
    | .obj fs => app.write w (app.loc i o) (.obj (setField fs (app.eval i ρ st.env k).toSc v.toSc)) st
    | .sc _ => (st, .normal)

/-- The value of a target, for a compound assignment and an update expression. -/
def App.getT (app : App) (i : Nat) (ρ : List (String × Val)) (env : Src → Val) : Tgt → Val
  | .id x => app.eval i ρ env (.var x)
  | .mem o k => app.eval i ρ env (.mem o k)

/-- The assignments of a destructuring pattern, in order, after the right-hand side has been
    evaluated. -/
def App.putAll (app : App) (w : Who) (i : Nat) (ρ : List (String × Val)) :
    List (Tgt × Val) → St → St × Cpl
  | [], st => (st, .normal)
  | (t, v) :: ps, st => match app.put w i ρ t v st with
    | (st1, .normal) => app.putAll w i ρ ps st1
    | r => r

/-- A loop that runs `f` at most `n` times. -/
def iter (f : St → St × Cpl) : Nat → St → St × Cpl
  | 0, st => (st, .normal)
  | n + 1, st => match f st with
    | (st1, .normal) => iter f n st1
    | (st1, .brk) => (st1, .normal)
    | r => r

/-- The completion of a call whose body completed with `c`. -/
def Cpl.ofCall : Cpl → Cpl
  | .thrown e => .thrown e
  | _ => .normal

/-- The execution of a statement by `w` in instance `i`; `P` runs the functions of the script. -/
def App.exec (app : App) (w : Who) (i : Nat) (P : String → St → St × Cpl) :
    List (String × Val) → Stmt → St → St × Cpl
  | _, .skip, st => (st, .normal)
  | ρ, .seq a b, st => match app.exec w i P ρ a st with
    | (st1, .normal) => app.exec w i P ρ b st1
    | r => r
  | ρ, .block s, st => app.exec w i P ρ s st
  | ρ, .assign t e, st => app.put w i ρ t (app.eval i ρ st.env e) st
  | ρ, .compound t e, st =>
    app.put w i ρ t (addV (app.getT i ρ st.env t) (app.eval i ρ st.env e)) st
  | ρ, .update t, st => app.put w i ρ t (addV (app.getT i ρ st.env t) (.sc (.num 1))) st
  | ρ, .destr ps, st => app.putAll w i ρ (ps.map fun p => (p.1, app.eval i ρ st.env p.2)) st
  | ρ, .log k e, st => (emit (.log i k (app.eval i ρ st.env e)) st, .normal)
  | ρ, .ite c a b, st => if app.cond i ρ st.env c then app.exec w i P ρ a st else app.exec w i P ρ b st
  | ρ, .constIn x e b, st => app.exec w i P ((x, app.eval i ρ st.env e) :: ρ) b st
  | ρ, .loop n b, st => iter (app.exec w i P ρ b) n st
  | _, .brk, st => (st, .brk)
  | _, .brkS, st => (st, .brkS)
  | ρ, .iife b, st => ((app.exec w i P ρ b st).1, (app.exec w i P ρ b st).2.ofCall)
  | _, .fn _, st => (st, .normal)
  | _, .call f, st => P f st

/-- A call of the function `f` of the script of instance `i`. (A function that calls another one is
    outside the model, `Comp.ok`.) -/
def App.callProc (app : App) (w : Who) (i : Nat) (f : String) (st : St) : St × Cpl :=
  match (app.comp i).procs.lookup f with
  | some b =>
    ((app.exec w i (fun _ st => (st, .normal)) [] b st).1,
      (app.exec w i (fun _ st => (st, .normal)) [] b st).2.ofCall)
  | none => (st, .normal)

/-- The execution of a statement at the top level of the script, of a reactive statement or of a
    handler; an exception is recorded. -/
def App.execTop (app : App) (w : Who) (i : Nat) (s : Stmt) (st : St) : St :=
  match app.exec w i (app.callProc w i) [] s st with
  | (st1, .thrown c) => { st1 with err := some c }
  | (st1, _) => st1

/-! ## The client -/

/-- A run of the reactive statement effect of `r` (sec-legacy-reactive-client step 1): the effect
    becomes clean, and unless `r` has already run in this run of the effects, its body runs. -/
def App.runEffect (app : App) (i : Nat) (r : RStmt) (st : St) : St :=
  if st.ran r then { st with dirty := fun j s => if j = i ∧ s = r then false else st.dirty j s }
  else app.execTop (.stmt i r) i (app.body i r)
    { st with
      dirty := fun j s => if j = i ∧ s = r then false else st.dirty j s
      ran := fun s => if s = r then true else st.ran s
      trace := st.trace ++ [.run i r] }

/-- The effect of `r` runs if it is dirty. -/
def App.stepR (app : App) (i : Nat) (st : St) (r : RStmt) : St :=
  if st.dirty i r then app.runEffect i r st else st

/-- A pass over the reactive statement effects of instance `i` in the order of
    OrderReactiveStatements. -/
def App.pass (app : App) (i : Nat) (st : St) : St := (app.order i).foldl (app.stepR i) st

/-- The unbound prop `q = (p, x)` of instance `i` is brought up to date if the parent's `x` was
    written (a prop follows the value that the parent passes, legacy.props.updates). -/
def App.syncProp (app : App) (i : Nat) (st : St) (q : String × String) : St :=
  if st.fed i q.1 then
    app.setSrc (.sync i) (.own i q.1) (st.env (app.loc (i - 1) q.2))
      { st with
        fed := fun j p => if j = i ∧ p = q.1 then false else st.fed j p
        trace := st.trace ++ [.sync i q.1 (st.env (.own i q.1)) (st.env (app.loc (i - 1) q.2))] }
  else st

/-- The unbound props of instance `i` are brought up to date. -/
def App.syncAll (app : App) (i : Nat) (st : St) : St := (app.unbound i).foldl (app.syncProp i) st

/-- A run of the reactive statement effects of instance `i` (sec-legacy-reactive-client): the dirty
    effects run in order; then the extra effect runs those that are dirty (again) in order and
    marks every statement as not having run. -/
def App.turn (app : App) (i : Nat) (st : St) : St :=
  { app.pass i (app.pass i (emit (.turn i) (app.syncAll i st))) with ran := fun _ => false }

/-- The instance script of `i`: the statements that are not labelled `$`. -/
def App.runScript (app : App) (i : Nat) (st : St) : St :=
  app.execTop (.script i) i (app.comp i).plain (emit (.script i) st)

/-- The creation of instance `i`: its script, then its reactive statements. -/
def App.create (app : App) (st : St) (i : Nat) : St := app.turn i (app.runScript i (app.syncAll i st))

/-- The initial value of a source. -/
def App.init (app : App) : Src → Val
  | .store n => (app.stores.lookup n).getD (.sc .undef)
  | .own i n =>
    match (app.comp i).decls.find? (·.name == n) with
    | some d => if d.prop then
        match (app.inst i).passes.lookup n with
        | some (.const v) => v
        | _ => .sc .undef
      else d.init
    | none => ((app.comp i).module.lookup n).getD (.sc .undef)

/-- The state before the application is mounted. -/
def App.start (app : App) : St where
  env := app.init
  dirty := fun _ _ => true
  ran := fun _ => false
  fed := fun _ _ => true
  trace := []
  err := none

/-- The positions of the instances, in tree order. -/
def App.ids (app : App) : List Nat := List.range app.insts.length

/-- One batch (sec-processbatch): the traversal of the tree. -/
def App.batch (app : App) (st : St) : St := app.ids.foldl (fun st i => app.turn i st) st

/-- Whether an effect is dirty or an unbound prop is out of date. -/
def App.pending (app : App) (st : St) : Bool :=
  app.ids.any fun i => (app.order i).any (st.dirty i) || (app.unbound i).any fun q => st.fed i q.1

/-- A flush (sec-flushbatch): batches until nothing is pending, at most `n`. -/
def App.flush (app : App) : Nat → St → St
  | 0, st => st
  | n + 1, st => if app.pending st then app.flush n (app.batch st) else st

/-- `mount` followed by `flushSync()`. -/
def App.mount (app : App) (n : Nat) : St := app.flush n (app.ids.foldl app.create app.start)

/-- An event handler in the template of instance `i` with the body `s`, followed by
    `flushSync()`. -/
def App.event (app : App) (n : Nat) (st : St) (i : Nat) (s : Stmt) : St :=
  app.flush n (app.execTop .handler i s st)

/-- The values that the template of instance `i` shows. -/
def App.shown (app : App) (i : Nat) (env : Src → Val) : List Val :=
  (app.comp i).shows.map (app.eval i [] env)

/-! ## The server -/

/-- A reactive statement on the server: its body runs as an ordinary labelled statement. -/
def App.runServer (app : App) (i : Nat) (st : St) (r : RStmt) : St :=
  app.execTop (.script i) i (app.body i r) (emit (.run i r) st)

/-- The rendering of instance `i` (sec-legacy-reactive-server): the instance script, the reactive
    statements in order, the template (the child instance comes last in it). -/
def App.serverInst (app : App) (st : St) (i : Nat) : St :=
  let st := (app.order i).foldl (app.runServer i) (app.runScript i (app.syncAll i st))
  emit (.template i (app.shown i st.env)) st

/-- Server rendering. -/
def App.server (app : App) : St := app.ids.foldl app.serverInst app.start

/-! ## Well-formed applications -/

/-- The functions that a statement calls. -/
def Stmt.calls : Stmt → List String
  | .seq a b => a.calls ++ b.calls
  | .block s | .loop _ s | .iife s | .fn s | .constIn _ _ s => s.calls
  | .ite _ a b => a.calls ++ b.calls
  | .call f => [f]
  | _ => []

/-- Whether every function called by the statements of the script is declared, and no function
    calls another one. -/
def Comp.ok (c : Comp) : Bool :=
  (c.script.all fun p => p.2.calls.all fun f => (c.procs.lookup f).isSome) &&
    c.procs.all fun p => p.2.calls.isEmpty

/-- Whether every name that a statement references or assigns resolves to a binding of the component
    (the others would be a ReferenceError, which is outside the model). -/
def App.closed (app : App) (i : Nat) (s : Stmt) : Bool :=
  (s.refs.map Prod.fst ++ s.targets).all (app.known i)

/-- Whether the application is inside the model: the components are `Comp.ok`, reference only their
    bindings (`App.closed`) and are not rejected by OrderReactiveStatements, and no source is both followed by an unbound prop of an instance and
    written through a binding of that instance (between the write and the next batch, the model
    does not show the new value through the unbound prop). -/
def App.ok (app : App) : Bool :=
  app.ids.all fun i => (app.comp i).ok &&
    ((app.comp i).script.all fun p => app.closed i p.2) &&
    ((app.comp i).procs.all fun p => app.closed i p.2) &&
    ((app.comp i).getters.all fun p => app.closed i (.log 0 p.2)) &&
    (match orderReactiveStatements (app.rstmts i) with
      | .ok _ => true
      | .error _ => false) &&
    (app.unbound i).all fun q => (app.inst i).passes.all fun p => match p.2 with
      | .bind x => decide (app.loc (i - 1) x ≠ app.loc (i - 1) q.2)
      | _ => true

end SvelteLegacy.Pkg91AnnexBLegacy06
