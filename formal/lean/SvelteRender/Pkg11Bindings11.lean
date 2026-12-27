/-
  Annex D.6 (SvelteRender), work package 11-bindings-11: the setup of the bindings of an element among its attributes, spread
  attributes and event attributes, the steps of an async instance script, the events that call [[Set]], and the development mode check
  of a binding (sec-bind-runtime-setup, sec-bind-runtime-events, sec-bind-runtime-dev, sec-applyspreadattributes, sec-async-script-steps).

  The program state is the machine of deriveds, sources and objects of Annex D.1 (`Pkg05DerivedEffects02Machine.lean`), whose operations
  (`step`), UpdateDerived (`upd`) and IsDirty (`checkDeps`) are used as they are. Around it, this file keeps the *agent state* of
  sec-reactivity-agent-state as state: the active reaction (`G.active`) and its run record (`G.run`) are variables that the runtime sets and
  restores, so that what a listener does while an effect runs is computed and not assumed.

  * `Cmd`: programs: the operations of Annex D.1, `$effect.tracking()`, `element.dispatchEvent(...)` and `console.log`;
  * `Expr`, `Target`: binding expressions with the variables that they read (`names`), and function bindings;
  * `Item`, `Elem`: the start tag of an element, in source order, and the place of the element in the template;
  * `plan`: the tasks that instantiate an element; `need`: the number of steps of the instance script that must have completed first;
  * `runTask`, `drain`: the tasks run in order; a task that needs a later step waits (sec-async-script);
  * `call`: the listeners of an event, and the accessor properties of ordinary objects, up to a depth of nested calls;
  * `checkBody`: CheckBindingReactivity (sec-checkbindingreactivity);
  * `mount`, `Op`, `G.step`: the creation of a page, and what may happen on it.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-11.
-/
import SvelteReactivity.Pkg05DerivedEffects02Update

namespace SvelteRender.Pkg11Bindings11

open SvelteReactivity (Sig Dep fset)
open SvelteReactivity.Values
open SvelteReactivity.Pkg05DerivedEffects02

variable {P : Type}

/-! ## Programs and binding expressions -/

/-- A program (the code of a function, with the functions that it calls inlined): it returns, throws, performs an operation of Annex D.1
  and continues with its completion, asks `$effect.tracking()`, dispatches an event of a type on an element, or logs a value. -/
inductive Cmd (P : Type) where
  | ret (v : JV P)
  | throw (x : JV P)
  | act (a : Act P) (k : Cmp P → Cmd P)
  | tracking (k : Bool → Cmd P)
  | fire (e : Nat) (type : String) (k : Cmd P)
  | log (v : JV P) (k : Cmd P)

/-- The completion as a program. -/
def Cmd.done : Cmp P → Cmd P
  | .ok v => .ret v
  | .error x => .throw x

/-- `c`, then `k` with its value; an exception ends the program. -/
def Cmd.andThen (c : Cmd P) (k : JV P → Cmd P) : Cmd P :=
  match c with
  | .ret v => k v
  | .throw x => .throw x
  | .act a f => .act a (fun r => (f r).andThen k)
  | .tracking f => .tracking (fun b => (f b).andThen k)
  | .fire e t f => .fire e t (f.andThen k)
  | .log v f => .log v (f.andThen k)

/-- A binding expression, or a part of one (sec-bind-directive): a constant (a variable that is no state, a literal in a key); the state
  variable of source `i`; a derived; the store subscription `$s`, whose value is in source `i`; item `i` of an each block over `coll`; a
  prop of the component, for which the parent gives `e`, with `bind:` if `bound`; or the member expression `o[k]`. -/
inductive Expr (P : Type) where
  | val (v : JV P)
  | var (i : Nat)
  | der (d : Nat)
  | store (i : Nat)
  | item (coll : Expr P) (i : Nat)
  | prop (e : Expr P) (bound : Bool)
  | mem (o k : Expr P)

/-- The variables that an expression reads (sec-async-script-steps: "a binding that the expression reads"). -/
def Expr.names : Expr P → List Sig
  | .val _ => []
  | .var i | .store i => [.src i]
  | .der d => [.der d]
  | .item c _ => c.names
  | .prop e _ => e.names
  | .mem o k => o.names ++ k.names

/-- Whether the innermost object of the expression is a store subscription (bind.dev.non-reactive). -/
def Expr.storeRoot : Expr P → Bool
  | .store _ => true
  | .mem o _ => o.storeRoot
  | _ => false

/-- Whether the expression references a store subscription anywhere. -/
def Expr.hasStore : Expr P → Bool
  | .store _ => true
  | .mem o k => o.hasStore || k.hasStore
  | .item c _ => c.hasStore
  | .prop e _ => e.hasStore
  | _ => false

/-- Whether evaluating the expression reads a store value indirectly (sec-checkbindingreactivity step 3): it is, or is reached from, the item
  of an each block whose collection expression references a store subscription, or a prop that the parent binds to a store
  subscription or to a member of one (or to an expression that itself reads one indirectly). -/
def Expr.viaStore : Expr P → Bool
  | .item c _ => c.hasStore || c.viaStore
  | .prop e bound => bound && (e.storeRoot || e.viaStore)
  | .mem o _ => o.viaStore
  | _ => false

/-- Evaluate(target) (sec-bindingaccessors step 3). `K` is ToPropertyKey, `ix` the key of an index. Every read is tracked. -/
def Expr.get (K : JV P → String) (ix : Nat → JV P) : Expr P → Cmd P
  | .val v => .ret v
  | .var i | .store i => .act (.get true (.src i)) Cmd.done
  | .der d => .act (.get true (.der d)) Cmd.done
  | .item c i => (c.get K ix).andThen (fun a => .act (.prop a (K (ix i))) Cmd.done)
  | .prop e _ => e.get K ix
  | .mem o k => (o.get K ix).andThen (fun a => (k.get K ix).andThen (fun b => .act (.prop a (K b)) Cmd.done))

/-- The assignment `target = v` (sec-bindingaccessors step 4). -/
def Expr.set (K : JV P → String) (ix : Nat → JV P) : Expr P → JV P → Cmd P
  | .val _, v => .ret v
  | .var i, v | .store i, v => .act (.set i v) Cmd.done
  | .der d, v => .act (.assign d v) Cmd.done
  | .item c i, v => (c.get K ix).andThen (fun a => .act (.setProp a (K (ix i)) v) Cmd.done)
  | .prop e _, v => e.set K ix v
  | .mem o k, v => (o.get K ix).andThen (fun a => (k.get K ix).andThen (fun b => .act (.setProp a (K b) v) Cmd.done))

/-- What a directive binds: an expression, or a getter and a setter that are any programs, with the variables that they read (sec-bindingaccessors).
  A getter `null` is not callable: `none`. -/
inductive Target (P : Type) where
  | expr (e : Expr P)
  | fn (names : List Sig) (getter : Option (Cmd P)) (setter : JV P → Cmd P)

def Target.names : Target P → List Sig
  | .expr e => e.names
  | .fn ns _ _ => ns

/-- Whether the target is a member expression whose innermost object is no store subscription. -/
def Target.member : Target P → Bool
  | .expr (.mem o k) => !(Expr.mem o k).storeRoot
  | _ => false

/-- What a binding name sets up: BindProperty for a property and an event (sec-bindproperty), `bind:value` on an input (sec-bindvalue), `bind:checked`
  (sec-bindchecked), or `bind:this`. -/
inductive Kind where
  | prop (p event : String) (twoWay : Bool)
  | value
  | checked
  | this
  deriving DecidableEq, Repr

/-- The event to which the binding listens. -/
def Kind.event : Kind → Option String
  | .prop _ ev _ => some ev
  | .value => some "input"
  | .checked => some "change"
  | .this => none

/-- The property of the element that the binding reads and writes. -/
def Kind.property : Kind → String
  | .prop p _ _ => p
  | .value => "value"
  | .checked => "checked"
  | .this => "this"

/-- Whether the binding has a binding effect (sec-bind-runtime-two-way). -/
def Kind.twoWay : Kind → Bool
  | .prop _ _ t => t
  | .value | .checked => true
  | .this => false

/-- A `bind:` directive. `ignored`: a `svelte-ignore binding_property_non_reactive` comment applies to the element (sec-svelte-ignore). -/
structure Bind (P : Type) where
  kind : Kind
  target : Target P
  ignored : Bool := false

/-- An item of a start tag: an attribute or a spread attribute (its expression, with the variables that it reads), an event attribute, or a `bind:` directive. -/
inductive Item (P : Type) where
  | attr (name : String) (names : List Sig) (v : Cmd P)
  | spread (names : List Sig) (v : Cmd P)
  | on (type : String) (h : Cmd P)
  | bind (b : Bind P)

/-- What encloses an element in the template of its component. -/
inductive Enc where
  | ifB | eachB | awaitB | keyB | snippet | boundary | element | component
  deriving DecidableEq, Repr

/-- An if, each, await or key block (bind.dev.non-reactive). -/
def Enc.isBlock : Enc → Bool
  | .ifB | .eachB | .awaitB | .keyB => true
  | _ => false

/-- An element: the items of its start tag in source order, its properties before the instantiation, what encloses it, and whether it is a component
  element (whose directives are only checked here; sec-bind-component-props sets them up). -/
structure Elem (P : Type) where
  items : List (Item P)
  init : List (String × JV P) := []
  path : List Enc := []
  comp : Bool := false

/-- Directive `i` of an element is the item `i`, if that is a `bind:` directive. -/
def Elem.bindAt (el : Elem P) (i : Nat) : Option (Bind P) :=
  match el.items[i]? with
  | some (.bind b) => some b
  | _ => none

/-- An accessor property of an ordinary object. -/
structure Acc (P : Type) where
  get : Cmd P
  set : JV P → Cmd P

/-- A page. `conv p v`: the value of the property `p` of an element after it was set to `v` (the conversion of the IDL attribute; a nullish `value` becomes the
  empty String); `toNum`: ToBoundNumber; `numLike`: whether a type is number-like (sec-bind-value). `runes`, `dev`: the mode of the component and of the
  compilation. `effs`: the effects of the program, each with whether it is a block effect (whose writes CheckMutation rejects). `steps`: the steps of
  the instance script (sec-async-script-steps), each with the variables that it declares or assigns, and its code; `script`: the statements before the first step. -/
structure Sys (P : Type) where
  N : Ora P
  K : JV P → String
  ix : Nat → JV P
  acc : Nat → String → Option (Acc P)
  nd : Nat
  decl : Nat → Decl P
  vals : List (JV P)
  objs : List (List (String × JV P))
  conv : String → JV P → JV P
  toNum : JV P → JV P
  numLike : JV P → Bool
  nullish : JV P → Bool
  empty : JV P
  runes : Bool := true
  dev : Bool := false
  els : List (Elem P)
  effs : List (Bool × Cmd P) := []
  steps : List (List Sig × Cmd P) := []
  script : Cmd P := .ret .undef

/-- The deriveds of the page as a graph of Annex D.1. -/
def Sys.graph (S : Sys P) : Graph P := ⟨S.N, S.decl, fun _ => .ret .undef, 0⟩

def Sys.bindAt (S : Sys P) (e i : Nat) : Option (Bind P) := (S.els[e]?).bind (·.bindAt i)

/-- [[Get]] of the accessors of a directive (sec-bindingaccessors). -/
def Sys.getC (S : Sys P) (b : Bind P) : Cmd P :=
  match b.target with
  | .expr e => e.get S.K S.ix
  | .fn _ g _ => g.getD (.act (.prop .undef "call") Cmd.done)

/-- [[Set]] of the accessors of a directive (sec-bindingaccessors). -/
def Sys.setC (S : Sys P) (b : Bind P) (v : JV P) : Cmd P :=
  match b.target with
  | .expr e => e.set S.K S.ix v
  | .fn _ _ s => s v

/-! ## Tasks -/

/-- A task of the instantiation of an element: the effect of CheckBindingReactivity of directive `i`, the effect that applies the attributes, the setup of
  directive `i`, or the listener of the event attribute `i`. -/
inductive Task where
  | check (e i : Nat)
  | attrs (e : Nat)
  | bind (e i : Nat)
  | on (e i : Nat)
  deriving DecidableEq, Repr

/-- The indexes of the `bind:` directives of an element. -/
def Elem.binds (el : Elem P) : List Nat := (List.range el.items.length).filter (fun i => (el.bindAt i).isSome)

/-- The indexes of the event attributes of an element. -/
def Elem.ons (el : Elem P) : List Nat :=
  (List.range el.items.length).filter (fun i => match el.items[i]? with | some (.on _ _) => true | _ => false)

/-- Whether CheckBindingReactivity is made for a directive (bind.dev.non-reactive): in development mode and runes mode, for an assignment binding to a member
  expression whose innermost object is no store subscription; for `bind:this` on an element only in an if, each, await or key block; and not
  if the warning is ignored. -/
def Sys.checked (S : Sys P) (el : Elem P) (b : Bind P) : Bool :=
  S.dev && S.runes && !b.ignored && (b.kind != .this || el.comp || el.path.any Enc.isBlock) && b.target.member

/-- The tasks of element `e`: the checks, then the attributes, then the bindings, then the event attributes, each in source order
  (bind.runtime.after-attributes, event.attach.after-bindings). -/
def Sys.planEl (S : Sys P) (e : Nat) (el : Elem P) : List Task :=
  ((el.binds.filter (fun i => ((el.bindAt i).map (S.checked el)).getD false)).map (Task.check e)) ++
    if el.comp then [] else .attrs e :: (el.binds.map (Task.bind e) ++ el.ons.map (Task.on e))

/-- The tasks of the template. -/
def Sys.plan (S : Sys P) : List Task := (S.els.zipIdx.map (fun x => S.planEl x.2 x.1)).flatten

/-- The number of steps of the instance script that must have completed before something that reads `names` is created: up to the last step that declares or
  assigns one of them (sec-async-script-steps). -/
def Sys.needOf (S : Sys P) (names : List Sig) : Nat :=
  S.steps.zipIdx.foldl (fun m x => if x.1.1.any (fun s => names.contains s) then max m (x.2 + 1) else m) 0

/-- The variables that the attributes of an element read. -/
def Elem.attrNames (el : Elem P) : List Sig :=
  el.items.flatMap (fun it => match it with
    | .attr _ ns _ | .spread ns _ => ns
    | _ => [])

/-- The variables that the directives of an element read. -/
def Elem.bindNames (el : Elem P) : List Sig :=
  el.items.flatMap (fun it => match it with
    | .bind b => b.target.names
    | _ => [])

/-- The variables on which a task depends. A binding is set up after the attributes, and an event attribute after the bindings, so they also depend on what these read. -/
def Sys.taskNames (S : Sys P) : Task → List Sig
  | .check e i => ((S.bindAt e i).map (·.target.names)).getD []
  | .attrs e => ((S.els[e]?).map (·.attrNames)).getD []
  | .bind e i => ((S.els[e]?).map (·.attrNames)).getD [] ++ ((S.bindAt e i).map (·.target.names)).getD []
  | .on e _ => ((S.els[e]?).map (fun el => el.attrNames ++ el.bindNames)).getD []

/-- The number of steps that must have completed before a task runs (bind.runtime.after-blockers). -/
def Sys.need (S : Sys P) (t : Task) : Nat := S.needOf (S.taskNames t)

/-! ## The state -/

/-- An effect: the check of a directive, the attributes of an element, a binding effect, or effect `n` of the program. -/
inductive EId where
  | check (e i : Nat)
  | attrs (e : Nat)
  | bind (e i : Nat)
  | prog (n : Nat)
  deriving DecidableEq, Repr

/-- A listener of an element: that of directive `i`, or of event attribute `i`. -/
inductive Lis where
  | bind (i : Nat)
  | on (i : Nat)
  deriving DecidableEq, Repr

/-- An entry of the log:
  * `step k`: step `k` of the instance script completed;
  * `attr e p v`: the property `p` of element `e` was set to `v` by its attributes; `attrs e`: all the attributes of `e` are applied;
  * `setup e i`: the setup of directive `i` of `e` starts; `bound e i v t`: it is done without a failure, and the property
    of the binding is `v`, the type of the element `t`;
  * `get e i r`, `set e i v`: [[Get]] of the directive gave `r`; [[Set]] is called with `v`;
  * `handler e i`: event attribute `i` of `e` is called;
  * `tracking b`: a program asked `$effect.tracking()`; `print v`: `console.log(v)`;
  * `warn e i`: the warning `binding_property_non_reactive` for directive `i` of `e`. -/
inductive Ev (P : Type) where
  | step (k : Nat)
  | attr (e : Nat) (p : String) (v : JV P)
  | attrs (e : Nat)
  | setup (e i : Nat)
  | bound (e i : Nat) (v type : JV P)
  | get (e i : Nat) (r : Cmp P)
  | set (e i : Nat) (v : JV P)
  | handler (e i : Nat)
  | tracking (b : Bool)
  | print (v : JV P)
  | warn (e i : Nat)

/-- The state of a page: the sources, deriveds and objects (element `e` is object `e`); the active reaction and its run record; the listeners of each
  element, in the order in which they were added; the tasks that wait; the number of completed steps of the script; whether the instantiation failed;
  the merged attributes that were applied last (`previous` of sec-applyspreadattributes); the effects in creation order, whether each has run, and its
  dependencies; the number of effect runs; the directives that have been warned about; and the log. -/
structure G (P : Type) where
  st : St P
  active : Mode := .none
  run : Run P := {}
  lis : Nat → List (String × Lis) := fun _ => []
  wait : List Task := []
  done : Nat := 0
  dead : Bool := false
  prev : Nat → List (String × JV P) := fun _ => []
  effs : List EId := []
  ran : EId → Bool := fun _ => false
  deps : EId → List (Dep (Cmp P)) := fun _ => []
  runs : Nat := 0
  warned : List (Nat × Nat) := []
  log : List (Ev P) := []

/-- Adds an entry to the log. -/
def G.note (g : G P) (x : Ev P) : G P := { g with log := g.log ++ [x] }

/-- A table of effects with another entry. -/
def eset {α : Type} (f : EId → α) (id : EId) (x : α) : EId → α := fun i => if i = id then x else f i

/-- Runs something outside of any reaction: the active reaction is unset and restored afterwards (sec-reactivity-tracking). -/
def outside {α : Type} (f : G P → G P × α) (g : G P) : G P × α :=
  let q := f { g with active := .none, run := {} }
  ({ q.1 with active := g.active, run := g.run }, q.2)

/-- What runs in a program that has to be called: the listeners of an event, a getter, or a setter. -/
inductive Call (P : Type) where
  | fire (e : Nat) (type : String)
  | get (o : Nat) (key : String)
  | set (o : Nat) (key : String) (v : JV P)

/-- A property of an element. -/
def elGet (g : G P) (e : Nat) (p : String) : JV P :=
  match g.st.heap[e]? with
  | some (.plain ps) => (ps.lookup p).getD .undef
  | _ => .undef

section
variable [DecidableEq P] (S : Sys P)

/-- Sets a property of an element. (HTML: the setter of the IDL attribute converts the value) -/
def elPut (e : Nat) (p : String) (v : JV P) (g : G P) : G P :=
  match g.st.heap[e]? with
  | some (.plain ps) => { g with st := { g.st with heap := g.st.heap.set e (.plain (putProp ps p (S.conv p v))) } }
  | _ => g

/-- An operation of Annex D.1 with the active reaction and its run record. -/
def prim (a : Act P) (g : G P) : G P × Cmp P :=
  let o := step S.N (upd S.graph) g.active a g.st g.run
  ({ g with st := o.st, run := o.run }, o.res)

/-- An operation; a read or a write of an accessor property calls the getter or the setter. -/
def doAct (call : Call P → G P → G P × Cmp P) (a : Act P) (g : G P) : G P × Cmp P :=
  match a with
  | .prop (.obj o) key => if (S.acc o key).isSome then call (.get o key) g else prim S a g
  | .setProp (.obj o) key v => if (S.acc o key).isSome then call (.set o key v) g else prim S a g
  | _ => prim S a g

/-- Runs a program. `$effect.tracking()` is whether there is an active reaction. An event is dispatched synchronously, and an exception of a listener
  does not reach the dispatcher (DOM). -/
def exec (call : Call P → G P → G P × Cmp P) : Cmd P → G P → G P × Cmp P
  | .ret v, g => (g, .ok v)
  | .throw x, g => (g, .error x)
  | .act a k, g => let q := doAct S call a g; exec call (k q.2) q.1
  | .tracking k, g => exec call (k (g.active != .none)) (g.note (.tracking (g.active != .none)))
  | .fire e t k, g => exec call k (call (.fire e t) g).1
  | .log v k, g => exec call k (g.note (.print v))

/-- The value that the listener of a binding passes to [[Set]] (sec-bindproperty step 1.a, sec-bindvalue step 2.b, sec-bindchecked step 1). -/
def Kind.read (k : Kind) (e : Nat) (g : G P) : JV P :=
  match k with
  | .value => if S.numLike (elGet g e "type") then S.toNum (elGet g e "value") else elGet g e "value"
  | .this => .obj e
  | k => elGet g e k.property

/-- [[Get]] of directive `i` of element `e`. -/
def bGet (call : Call P → G P → G P × Cmp P) (e i : Nat) (b : Bind P) (g : G P) : G P × Cmp P :=
  let q := exec S call (S.getC b) g
  (q.1.note (.get e i q.2), q.2)

/-- [[Set]] of directive `i` of element `e`. -/
def bSet (call : Call P → G P → G P × Cmp P) (e i : Nat) (b : Bind P) (v : JV P) (g : G P) : G P × Cmp P :=
  exec S call (S.setC b v) (g.note (.set e i v))

/-- A listener is called: that of a binding reads the element and calls [[Set]], that of an event attribute calls the handler; both outside of any reaction
  (bind.runtime.set-untracked). -/
def callLis (call : Call P → G P → G P × Cmp P) (e : Nat) (l : Lis) (g : G P) : G P :=
  match l with
  | .bind i => match S.bindAt e i with
    | some b => (outside (fun g => bSet S call e i b (b.kind.read S e g) g) g).1
    | none => g
  | .on i => match (S.els[e]?).bind (·.items[i]?) with
    | some (.on _ h) => (outside (fun g => exec S call h (g.note (.handler e i))) g).1
    | _ => g

/-- The listeners of element `e` for a type, in the order in which they were added. -/
def G.listeners (g : G P) (e : Nat) (t : String) : List Lis := (g.lis e).filterMap (fun x => if x.1 = t then some x.2 else none)

/-- A call, with at most `n` nested calls; a deeper one throws a RangeError ("Maximum call stack size exceeded"). -/
def callN : Nat → Call P → G P → G P × Cmp P
  | 0, _, g =>
    let o := throwErr "RangeError" g.st g.run
    ({ g with st := o.st }, o.res)
  | n + 1, .fire e t, g => ((g.listeners e t).foldl (fun g l => callLis S (callN n) e l g) g, .ok .undef)
  | n + 1, .get o key, g => match S.acc o key with
    | some a => exec S (callN n) a.get g
    | none => (g, .ok .undef)
  | n + 1, .set o key v, g => match S.acc o key with
    | some a => exec S (callN n) (a.set v) g
    | none => (g, .ok .undef)

/-! ## The effects of an element -/

/-- Reads the properties `keys` of an object, as object spread does. -/
def readKeys (call : Call P → G P → G P × Cmp P) (o : JV P) : List String → List (String × JV P) → G P → G P × Except (JV P) (List (String × JV P))
  | [], next, g => (g, .ok next)
  | k :: ks, next, g =>
    let q := doAct S call (.prop o k) g
    match q.2 with
    | .ok v => readKeys call o ks (putProp next k v) q.1
    | .error x => (q.1, .error x)

/-- The own enumerable keys of a value. -/
def ownKeys (g : G P) (o : JV P) : List String :=
  match o with
  | .obj a => match g.st.heap[a]? with
    | some (.plain ps) => ps.map (·.1)
    | some (.proxy _ keys) => keys
    | _ => []
  | _ => []

/-- Steps 1 and 2 of ApplySpreadAttributes: the attributes and spread attributes are evaluated and merged in source order (sec-applyspreadattributes). -/
def merge (call : Call P → G P → G P × Cmp P) : List (Item P) → List (String × JV P) → G P → G P × Except (JV P) (List (String × JV P))
  | [], next, g => (g, .ok next)
  | .attr n _ v :: is, next, g =>
    let q := exec S call v g
    match q.2 with
    | .ok x => merge call is (putProp next n x) q.1
    | .error x => (q.1, .error x)
  | .spread _ v :: is, next, g =>
    let q := exec S call v g
    match q.2 with
    | .ok o =>
      let r := readKeys S call o (ownKeys q.1 o) next q.1
      match r.2 with
      | .ok next => merge call is next r.1
      | .error x => (r.1, .error x)
    | .error x => (q.1, .error x)
  | _ :: is, next, g => merge call is next g

/-- Step 3 of ApplySpreadAttributes: a key that is gone gets no value. -/
def withRemoved (prev next : List (String × JV P)) : List (String × JV P) :=
  next ++ (prev.filter (fun x => (next.lookup x.1).isNone)).map (fun x => (x.1, .undef))

/-- Step 6 of ApplySpreadAttributes for one key: a value that is the same as the previous one is not set again (step 6.c). -/
def applyKey (e : Nat) (prev : List (String × JV P)) (g : G P) (x : String × JV P) : G P :=
  if prev.lookup x.1 = some x.2 then g else (elPut S e x.1 x.2 g).note (.attr e x.1 x.2)

/-- The effect of the attributes of element `e`. -/
def attrsBody (call : Call P → G P → G P × Cmp P) (e : Nat) (el : Elem P) (g : G P) : G P × Cmp P :=
  let q := merge S call el.items [] g
  match q.2 with
  | .error x => (q.1, .error x)
  | .ok next =>
    let g1 := (withRemoved (q.1.prev e) next).foldl (applyKey S e (q.1.prev e)) q.1
    (({ g1 with prev := fset g1.prev e next } : G P).note (.attrs e), .ok .undef)

/-- What the binding effect does with the value of [[Get]] (sec-bindproperty step 3.a.ii, sec-bindvalue steps 5.c and 5.e, sec-bindchecked). -/
def Kind.write (k : Kind) (e : Nat) (v : JV P) (g : G P) : G P :=
  match k with
  | .value =>
    if S.numLike (elGet g e "type") ∧ v = S.toNum (elGet g e "value") then g
    else if v = elGet g e "value" then g else elPut S e "value" v g
  | .this => g
  | k => elPut S e k.property v g

/-- The binding effect of directive `i` of element `e` (sec-bind-runtime-two-way). -/
def bindBody (call : Call P → G P → G P × Cmp P) (e i : Nat) (b : Bind P) (g : G P) : G P × Cmp P :=
  let q := bGet S call e i b g
  match q.2 with
  | .error x => (q.1, .error x)
  | .ok v => (b.kind.write S e v q.1, .ok .undef)

/-- CheckBindingReactivity(directive) for the member expression `o[k]` (sec-checkbindingreactivity). Step 4 reads the property with a run record of its own. -/
def checkBody (call : Call P → G P → G P × Cmp P) (e i : Nat) (o k : Expr P) (g : G P) : G P × Cmp P :=
  if (e, i) ∈ g.warned then (g, .ok .undef) else
  let q := exec S call (o.get S.K S.ix) g
  match q.2 with
  | .error x => (q.1, .error x)
  | .ok obj =>
    let r := exec S call (k.get S.K S.ix) q.1
    match r.2 with
    | .error x => (r.1, .error x)
    | .ok key =>
      if o.viaStore then (r.1, .ok .undef) else
      let d := doAct S call (.prop obj (S.K key)) { r.1 with run := {} }
      let g1 : G P := { d.1 with run := r.1.run }
      match d.2 with
      | .error x => (g1, .error x)
      | .ok _ => if d.1.run.acc.isEmpty then (({ g1 with warned := (e, i) :: g1.warned } : G P).note (.warn e i), .ok .undef) else (g1, .ok .undef)

/-- The mode in which an effect runs: CheckMutation rejects the writes of a block effect like those of a derived (sec-checkmutation). -/
def Sys.mode (S : Sys P) : EId → Mode
  | .prog n => if ((S.effs[n]?).map (·.1)).getD false then .derived S.nd else .effect
  | _ => .effect

/-- The function of an effect. -/
def body (call : Call P → G P → G P × Cmp P) (id : EId) (g : G P) : G P × Cmp P :=
  match id with
  | .check e i => match S.bindAt e i with
    | some ⟨_, .expr (.mem o k), _⟩ => checkBody S call e i o k g
    | _ => (g, .ok .undef)
  | .attrs e => match S.els[e]? with
    | some el => attrsBody S call e el g
    | none => (g, .ok .undef)
  | .bind e i => match S.bindAt e i with
    | some b => bindBody S call e i b g
    | none => (g, .ok .undef)
  | .prog n => match S.effs[n]? with
    | some x => exec S call x.2 g
    | none => (g, .ok .undef)

/-- RunEffect (sec-runeffect): the effect is the active reaction with a new run record, whose reads become its dependencies; the active reaction before is restored. -/
def runE (call : Call P → G P → G P × Cmp P) (id : EId) (g : G P) : G P × Cmp P :=
  let q := body S call id { g with active := S.mode id, run := {} }
  ({ q.1 with active := g.active, run := g.run, ran := eset q.1.ran id true, deps := eset q.1.deps id q.1.run.acc, runs := q.1.runs + 1 }, q.2)

/-- CreateEffect for a render effect: it runs at once. An exception makes the instantiation fail. -/
def newEffect (call : Call P → G P → G P × Cmp P) (id : EId) (g : G P) : G P :=
  let q := runE S call id { g with effs := g.effs ++ [id] }
  match q.2 with
  | .ok _ => q.1
  | .error _ => { q.1 with dead := true }

/-! ## The setup -/

/-- Adds a listener to an element: after those that it has (DOM). -/
def G.listen (g : G P) (e : Nat) (t : String) (l : Lis) : G P := { g with lis := fset g.lis e (g.lis e ++ [(t, l)]) }

/-- An exception of the setup makes the instantiation fail. -/
def orDie (q : G P × Cmp P) : G P :=
  match q.2 with
  | .ok _ => q.1
  | .error _ => { q.1 with dead := true }

/-- What the setup does before the binding effect: a read-only binding and `bind:this` assign (sec-bindproperty step 4, sec-bindthis); `bind:value` and
  `bind:checked` assign the value of the element if the bound value, read outside of tracking, is nullish (sec-bindvalue step 4, sec-bindchecked step 3). -/
def initial (call : Call P → G P → G P × Cmp P) (e i : Nat) (b : Bind P) (g : G P) : G P :=
  match b.kind with
  | .prop _ _ true => g
  | .prop _ _ false | .this => orDie (bSet S call e i b (b.kind.read S e g) g)
  | .value | .checked =>
    let q := outside (bGet S call e i b) g
    match q.2 with
    | .error _ => { q.1 with dead := true }
    | .ok v =>
      if S.nullish v ∧ (b.kind = .value → elGet q.1 e "value" ≠ S.empty) then orDie (bSet S call e i b (b.kind.read S e q.1) q.1) else q.1

/-- The start of the setup of a binding: the entry of the log, and the listener. -/
def started (e i : Nat) (b : Bind P) (g : G P) : G P :=
  match b.kind.event with
  | some t => (g.note (.setup e i)).listen e t (.bind i)
  | none => g.note (.setup e i)

/-- The end of the setup of a binding: the binding effect, and the entry of the log. -/
def finish (call : Call P → G P → G P × Cmp P) (e i : Nat) (b : Bind P) (g : G P) : G P :=
  let g2 := if b.kind.twoWay && !g.dead then newEffect S call (.bind e i) g else g
  if g2.dead then g2 else g2.note (.bound e i (elGet g2 e b.kind.property) (elGet g2 e "type"))

/-- The setup of directive `i` of element `e` (sec-bind-runtime-setup): the listener, the first assignment, the binding effect. -/
def setup (call : Call P → G P → G P × Cmp P) (e i : Nat) (b : Bind P) (g : G P) : G P :=
  finish S call e i b (initial S call e i b (started e i b g))

/-- A task runs. -/
def runTask (call : Call P → G P → G P × Cmp P) (t : Task) (g : G P) : G P :=
  if g.dead then g else
  match t with
  | .check e i => newEffect S call (.check e i) g
  | .attrs e => newEffect S call (.attrs e) g
  | .bind e i => match S.bindAt e i with
    | some b => setup S call e i b g
    | none => g
  | .on e i => match (S.els[e]?).bind (·.items[i]?) with
    | some (.on t _) => g.listen e t (.on i)
    | _ => g

/-- A task runs if the steps that it needs have completed, and waits otherwise (bind.runtime.after-blockers, sec-async-script). -/
def tryTask (call : Call P → G P → G P × Cmp P) (g : G P) (t : Task) : G P :=
  if S.need t ≤ g.done then runTask S call t g else { g with wait := g.wait ++ [t] }

/-- The waiting tasks are tried again, in order. -/
def drain (call : Call P → G P → G P × Cmp P) (g : G P) : G P := g.wait.foldl (tryTask S call) { g with wait := [] }

/-! ## Flushes and operations -/

/-- The visit of an effect by a flush: it runs if IsDirty is true for it (sec-isdirty): it has not run, or a dependency has another version. -/
def visit (call : Call P → G P → G P × Cmp P) (g : G P) (id : EId) : G P :=
  let q := if g.ran id then checkDeps (upd S.graph) (g.deps id) g.st else (true, g.st)
  if q.1 then (runE S call id { g with st := q.2 }).1 else { g with st := q.2 }

/-- Whether an effect is a user effect, which runs after the others (sec-processbatch). -/
def Sys.isUser (S : Sys P) : EId → Bool
  | .prog n => !(((S.effs[n]?).map (·.1)).getD false)
  | _ => false

/-- A round of a flush: the render and block effects, then the user effects, each in creation order. -/
def round (call : Call P → G P → G P × Cmp P) (g : G P) : G P :=
  (g.effs.filter (fun x => !S.isUser x) ++ g.effs.filter S.isUser).foldl (visit S call) g

/-- A flush (sec-flush): rounds, at most `n`, until one runs no effect. -/
def flush (call : Call P → G P → G P × Cmp P) : Nat → G P → G P
  | 0, g => g
  | n + 1, g =>
    let g' := round S call g
    if g'.runs = g.runs then g' else flush call n g'

/-- What may happen on a page: code that runs outside any reaction; the user gives properties of element `e` values, and an event is dispatched on it; the next
  step of the instance script completes: its code runs, then what waited for it is created; a flush. -/
inductive Op (P : Type) where
  | code (c : Cmd P)
  | user (e : Nat) (ps : List (String × JV P)) (type : String)
  | settle
  | flush

/-- The completion of step `k` of the instance script, whose code is `c`. -/
def settle (call : Call P → G P → G P × Cmp P) (c : Cmd P) (g : G P) : G P :=
  let g1 := orDie (exec S call c g)
  if g1.dead then g1 else drain S call (({ g1 with done := g1.done + 1 } : G P).note (.step g1.done))

def G.step (call : Call P → G P → G P × Cmp P) (g : G P) : Op P → G P
  | .code c => (exec S call c g).1
  | .user e ps t => (call (.fire e t) (ps.foldl (fun g x => elPut S e x.1 x.2 g) g)).1
  | .settle => match S.steps[g.done]? with
    | some x => if g.dead then g else settle S call x.2 g
    | none => g
  | .flush => flush S call 20 g

/-- The state before the instantiation: the elements are the first objects, then the ordinary objects of the program; the deriveds are declared. -/
def Sys.blank (S : Sys P) : G P :=
  let st := St.init S.vals
  { st := { st with made := fun d => decide (d < S.nd), heap := S.els.map (fun el => .plain el.init) ++ S.objs.map .plain } }

/-- The page after its instantiation: the script runs up to its first step, the tasks run, and the effects of the program are created. They run in the first flush. -/
def mount (call : Call P → G P → G P × Cmp P) : G P :=
  let g := S.plan.foldl (tryTask S call) (orDie (exec S call S.script S.blank))
  { g with effs := g.effs ++ (List.range S.effs.length).map EId.prog }

/-- The page after operations, with at most `n` nested calls. -/
def run (n : Nat) (ops : List (Op P)) : G P := ops.foldl (G.step S (callN S n)) (mount S (callN S n))

end

end SvelteRender.Pkg11Bindings11
