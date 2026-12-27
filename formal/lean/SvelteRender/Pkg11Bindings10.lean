/-
  Annex D.6 (SvelteRender), work package 11-bindings-10: the accessors of `bind:` directives, and what elements and
  component elements do with them, on the machine of deriveds, effects, objects and prop references of Annex D.1
  (`Pkg05DerivedEffects02Machine.lean`, `Pkg06Props04.lean`, `Pkg06Props05.lean`).

  * `Expr`: a binding expression: a state variable, a derived, or a member expression with a computed key; `Expr.get` evaluates
    it and `Expr.set` assigns it;
  * `Target`: what a directive binds: an expression, or a getter and a setter that are any functions; `Target.accessors` is
    BindingAccessors (sec-bindingaccessors);
  * `bindProperty`: BindProperty (sec-bindproperty): the listener, the binding effect, and what the setup does;
  * `Item`, `propsObj`: the attributes, spread attributes and directives of a component element, and its props object
    (sec-createcomponentprops);
  * `Page`: a component with bound elements, other effects, and a component element whose component may change; `PSt`: its state;
    `create`, `switch` and `PSt.flush`: the creation of the instance of the current component (sec-instantiatecomponentelement);
    `POp`: what may happen on a page.

  The place of a store subscription is modelled with the store machine of Annex D.10 (`SvelteStdlib/Pkg11Bindings10.lean`).
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-10.
-/
import SvelteReactivity.Pkg06Props05Bound

namespace SvelteRender.Pkg11Bindings10

open SvelteReactivity (Sig Dep)
open SvelteReactivity.Values SvelteReactivity.Pkg06Props04
open SvelteReactivity.Pkg05DerivedEffects02 hiding round
open SvelteReactivity.Pkg06Props05 (typeError assignC PRef Binding initRef after)

variable {P : Type}

/-! ### Accessors -/

/-- A binding expression (sec-bind-directive): a constant (a variable that is no state and that nothing assigns, a literal in a key), the
  state variable of source `i`, the derived variable `d`, or the member expression `o[k]`; `o.name` has the constant `name` as its key. -/
inductive Expr (P : Type) where
  | val (v : JV P)
  | var (i : Nat)
  | der (d : Nat)
  | mem (o k : Expr P)

/-- Evaluate(target), step 3 of sec-bindingaccessors. `K` is ToPropertyKey (ECMA-262). -/
def Expr.get (K : JV P → String) : Expr P → Code P
  | .val v => .ret v
  | .var i => getC (.src i)
  | .der d => getC (.der d)
  | .mem o k => (o.get K).andThen (fun a => (k.get K).andThen (fun b => .act (.prop a (K b)) Code.done))

/-- The assignment `target = v`, step 4 of sec-bindingaccessors: a Set of the source of a state variable, AssignDerived for a derived, and
  PutValue for a member expression, whose object and key are evaluated by this assignment. A constant is no assignment target. -/
def Expr.set (K : JV P → String) : Expr P → JV P → Code P
  | .val _, v => .ret v
  | .var i, v => .act (.set i v) Code.done
  | .der d, v => assignC d v
  | .mem o k, v => (o.get K).andThen (fun a => (k.get K).andThen (fun b => .act (.setProp a (K b) v) Code.done))

/-- What a `bind:` directive binds: an expression (an assignment binding), or a function binding `{getter, setter}`. The functions are any programs;
  a getter that is `none` is an expression that is not callable, such as `null` (bind.runtime.function-readonly). -/
inductive Target (P : Type) where
  | expr (e : Expr P)
  | fn (getter : Option (Code P)) (setter : JV P → Code P)

/-- BindingAccessors(directive) (sec-bindingaccessors): [[Get]] and [[Set]]. A call of a getter that is not callable throws a TypeError. -/
def Target.accessors (K : JV P → String) : Target P → Binding P
  | .expr e => ⟨e.get K, e.set K⟩
  | .fn g s => ⟨g.getD typeError, s⟩

/-! ### Elements -/

/-- An element with a binding: the property of the element, its value before the binding is set up, whether the binding is two-way
  (sec-bind-targets-table), and the directive. -/
structure El (P : Type) where
  prop : String
  init : JV P
  twoWay : Bool
  target : Target P

/-- What BindProperty sets up: the listener of the events, the binding effect, and what it performs at once. -/
structure Setup (P : Type) where
  handler : Code P
  effect : Option (Code P)
  now : Code P

/-- Step 1 of sec-bindproperty: the property of the element is read and passed to [[Set]]. The element is the object `el` of the heap. -/
def handler (el : Nat) (prop : String) (B : Binding P) : Code P :=
  .act (.prop (.obj el) prop) (fun r => match r with
    | .ok v => B.set v
    | .error x => .throw x)

/-- Step 3.a of sec-bindproperty: [[Get]], then the write of the property. -/
def bindEffect (el : Nat) (prop : String) (B : Binding P) : Code P :=
  B.get.andThen (fun v => .act (.setProp (.obj el) prop v) Code.done)

/-- BindProperty(element, property, events, accessors, direction) (sec-bindproperty). -/
def bindProperty (el : Nat) (prop : String) (B : Binding P) (twoWay : Bool) : Setup P :=
  if twoWay then ⟨handler el prop B, some (bindEffect el prop B), .ret .undef⟩
  else ⟨handler el prop B, none, handler el prop B⟩

/-! ### Component elements -/

/-- An item of the start tag of a component element: an attribute, a spread attribute, whose program gives the value of a key or the marker of
  an absent one (`Layer.spread`), or a `bind:` directive. -/
inductive Item (P : Type) where
  | attr (name : String) (d : Def P)
  | spread (look : String → Code P)
  | bind (name : String) (t : Target P)

/-- Adds a definition to the last static layer, or to a new one after a spread layer (step 2.b of sec-createcomponentprops). `ls` is in reverse order. -/
def addDef (n : String) (d : Def P) : List (Layer P) → List (Layer P)
  | .static ds :: ls => .static (ds ++ [(n, d)]) :: ls
  | ls => .static [(n, d)] :: ls

/-- Step 2 of sec-createcomponentprops, in reverse order: attributes and spread attributes in source order. -/
def addItem (ls : List (Layer P)) : Item P → List (Layer P)
  | .attr n d => addDef n d ls
  | .spread look => .spread look :: ls
  | .bind _ _ => ls

/-- Step 3 of sec-createcomponentprops: a directive adds an accessor with the getter and the setter of its accessors. -/
def addBind (K : JV P → String) (ls : List (Layer P)) : Item P → List (Layer P)
  | .bind n t => addDef n (.accessor (t.accessors K).get (t.accessors K).set) ls
  | _ => ls

/-- The props object of a component element (sec-createcomponentprops). -/
def propsObj (K : JV P → String) (items : List (Item P)) : PropsObj P :=
  .layers (items.foldl (addBind K) (items.foldl addItem [])).reverse

/-- A property of the `$props()` pattern of a child component: its key, its fallback, and whether it is `$bindable` and assigned. -/
structure Decl' (P : Type) where
  key : String
  fallback : Option (Code P)
  bindable : Bool
  written : Bool

/-- A child component: its props, and its effects (given its prop references). -/
structure Comp (P : Type) where
  decls : List (Decl' P)
  effs : List (PRef P) → List (Code P)

/-- A component element: its component expression (a constant for a static element, for `svelte:self`), the components that its values are, its items, and its
  `bind:this` directive. A value that is no component of the table is `undefined` or `null`: nothing is rendered. -/
structure CompEl (P : Type) where
  which : Code P
  table : JV P → Option (Comp P)
  items : List (Item P)
  this : Option (Target P)

/-! ### Pages -/

/-- A component: the oracle, ToPropertyKey, the marker of absent properties, the deriveds `0 .. nd - 1`, the initial values of the state variables, the elements,
  the other effects, ordinary objects that constants refer to, the instance script, and the component element. -/
structure Page (P : Type) where
  N : Ora P
  K : JV P → String
  u : P
  nd : Nat
  decl : Nat → Decl P
  vals : List (JV P)
  els : List (El P)
  effs : List (Code P)
  objs : List (List (String × JV P))
  script : Code P
  comp : Option (CompEl P)

/-- An instance of a child component: the value that is its component, its prop references before and after their initialization, its effects, and its component
  instance object (sec-component-instance-exports), which is an opaque object of the heap. -/
structure Inst (P : Type) where
  comp : JV P
  raw : List (Ref P)
  refs : List (PRef P)
  effs : List (Code P)
  self : JV P

/-- The state of a page: the machine, the number of the next derived, and the current instance of the component element. -/
structure PSt (P : Type) where
  w : W P
  next : Nat
  cur : Option (Inst P)

section
variable [DecidableEq P]

/-- The setup of element `e`. -/
def Page.setup (p : Page P) (e : Nat) (el : El P) : Setup P := bindProperty e el.prop (el.target.accessors p.K) el.twoWay

/-- The effects of the page itself: the binding effect of element `e` is effect `e` (it does nothing for a read-only binding), then the other effects. -/
def Page.pageEffs (p : Page P) : List (Code P) :=
  p.els.zipIdx.map (fun x => (p.setup x.2 x.1).effect.getD (.ret .undef)) ++ p.effs

/-- The derived `d` of an instance: [[FallbackDerived]] or [[Local]] of one of its prop references (sec-initializeprop). -/
def instDecl (u : P) (raw : List (Ref P)) (d : Nat) : Decl P :=
  match raw.find? (fun R => R.fd = d ∨ R.loc = some d) with
  | some R => if R.fd = d then .expr (fallbackFn R.bindable (R.fallback.getD (.ret .undef))) else .expr (R.value u)
  | none => .expr (.ret .undef)

/-- The deriveds and the effects of the page while the instance with the references `raw` and the effects `ieffs` exists. -/
def Page.graph (p : Page P) (raw : List (Ref P)) (ieffs : List (Code P)) : Graph P where
  N := p.N
  decl := fun d => if d < p.nd then p.decl d else instDecl p.u raw d
  eff := fun e => (p.pageEffs ++ ieffs).getD e (.ret .undef)
  nEff := (p.pageEffs ++ ieffs).length

/-- The graph of a state. -/
def PSt.graph (p : Page P) (s : PSt P) : Graph P :=
  match s.cur with
  | some i => p.graph i.raw i.effs
  | none => p.graph [] []

/-- The prop references of a new instance; its deriveds have the numbers from `n` on. -/
def rawRefs (O : PropsObj P) : Nat → List (Decl' P) → List (Ref P)
  | _, [] => []
  | n, d :: ds => ⟨O, d.key, d.fallback, d.bindable, n, some (n + 1)⟩ :: rawRefs O (n + 2) ds

/-- InitializeProp (sec-initializeprop) for each property of the pattern, in order: the references, the state, and whether one threw. -/
def initAll (g : Graph P) (u : P) : List (Ref P × Bool) → St P → List (PRef P) × St P × Bool
  | [], st => ([], st, true)
  | (R, w) :: rs, st =>
    let i := initRef g .effect u R w st {}
    match i.2.res with
    | .error _ => ([], i.2.st, false)
    | .ok _ => let q := initAll g u rs i.2.st; (i.1 :: q.1, q.2)

/-- BindThis for a component (sec-bindthis, step 2.a.iii): the component instance object `self` is assigned if the bound value is another value. -/
def bindThis (B : Binding P) (self : JV P) : Code P :=
  B.get.andThen (fun v => if v = self then .ret .undef else B.set self)

/-- Step 2.b of sec-bindthis: null (the value `nul`) is assigned if the bound value is still `self`. -/
def unbindThis (B : Binding P) (nul self : JV P) : Code P :=
  B.get.andThen (fun v => if v = self then B.set nul else .ret .undef)

/-- The effects from number `n` on are new: they have not run. -/
def renew (n : Nat) (w : W P) : W P :=
  { w with eran := fun e => if n ≤ e then false else w.eran e, edeps := fun e => if n ≤ e then [] else w.edeps e }

/-- Runs code outside any reaction. -/
def outside (g : Graph P) (c : Code P) (w : W P) : W P := after g .none c w {}

/-- A new object that is neither an ordinary object nor a state proxy: a component instance object. -/
def newObj (st : St P) : St P := { st with heap := st.heap ++ [.err "component instance"] }

/-- The prop references that a new instance of the component `C` starts with. -/
def newRefs (p : Page P) (c : CompEl P) (C : Comp P) (s : PSt P) : List (Ref P) := rawRefs (propsObj p.K c.items) s.next C.decls

/-- The initialization of the props of a new instance: the props object is that of the element (sec-instantiatecomponentelement). -/
def newInit (p : Page P) (c : CompEl P) (C : Comp P) (s : PSt P) : List (PRef P) × St P × Bool :=
  initAll (p.graph (newRefs p c C s) []) p.u ((newRefs p c C s).zip (C.decls.map (·.written))) s.w.st

/-- The new instance. -/
def newInst (p : Page P) (c : CompEl P) (v : JV P) (C : Comp P) (s : PSt P) : Inst P :=
  let q := newInit p c C s
  ⟨v, newRefs p c C s, q.1, C.effs q.1, .obj q.2.1.heap.length⟩

/-- The machine after the new instance was created, before its `bind:this`: its effects have not run. -/
def mounted (p : Page P) (c : CompEl P) (C : Comp P) (s : PSt P) : W P :=
  renew p.pageEffs.length { s.w with st := newObj (newInit p c C s).2.1 }

/-- An instance of the component `C`, which is the value `v`, is created, and `bind:this` assigns its instance object. If the initialization of a prop throws, there is
  no instance. -/
def mountInst (p : Page P) (c : CompEl P) (v : JV P) (C : Comp P) (s : PSt P) : PSt P :=
  if (newInit p c C s).2.2 then
    ⟨match c.this with
      | some t => outside (p.graph (newRefs p c C s) []) (bindThis (t.accessors p.K) (newInst p c v C s).self) (mounted p c C s)
      | none => mounted p c C s, s.next + 2 * C.decls.length, some (newInst p c v C s)⟩
  else ⟨{ s.w with st := (newInit p c C s).2.1 }, s.next + 2 * C.decls.length, none⟩

/-- The instance that was the current one is destroyed: its `bind:this` assigns null (`nul`) if the place still has it (sec-bindthis, step 2.b). -/
def leave (p : Page P) (nul : JV P) (c : CompEl P) (old : Option (Inst P)) (s : PSt P) : PSt P :=
  match old, c.this with
  | some i, some t => { s with w := outside (s.graph p) (unbindThis (t.accessors p.K) nul i.self) s.w }
  | _, _ => s

/-- The current instance is replaced by one of the component `v`, or by nothing if `v` is no component (sec-instantiatecomponentelement, component.dynamic.switch). -/
def create (p : Page P) (nul : JV P) (c : CompEl P) (v : JV P) (s : PSt P) : PSt P :=
  leave p nul c s.cur (match c.table v with
    | some C => mountInst p c v C s
    | none => { s with cur := none })

/-- Whether the component element shows the component `v`: the current instance is one of `v`, or there is none and `v` is no component. -/
def shows (N : Ora P) (c : CompEl P) (cur : Option (Inst P)) (v : JV P) : Bool :=
  match cur with
  | some i => jsEq N.toPrimOracle v i.comp
  | none => (c.table v).isNone

/-- The evaluation of the component expression (component.dynamic.reactive). -/
def evalWhich (p : Page P) (c : CompEl P) (s : PSt P) : Out P := exec p.N (upd (s.graph p)) .effect c.which s.w.st {}

/-- The component element in a flush: the component expression is evaluated, and the instance is replaced if its value is another component. -/
def switch (p : Page P) (nul : JV P) (c : CompEl P) (s : PSt P) : PSt P :=
  let o := evalWhich p c s
  let s1 := { s with w := { s.w with st := o.st } }
  match o.res with
  | .error _ => s1
  | .ok v => if shows p.N c s.cur v then s1 else create p nul c v s1

/-- Whether the component element shows the component that its expression gives in the state `s`. -/
def upToDate (p : Page P) (s : PSt P) : Bool :=
  match p.comp with
  | none => true
  | some c => match (evalWhich p c s).res with
    | .ok v => shows p.N c s.cur v
    | .error _ => true

/-- The component element of the page, if it has one, in a flush. -/
def showComp (p : Page P) (nul : JV P) (s : PSt P) : PSt P :=
  match p.comp with
  | some c => switch p nul c s
  | none => s

/-- A round of a flush: the component element, then the effects. -/
def round (p : Page P) (nul : JV P) (s : PSt P) : PSt P :=
  let s1 := showComp p nul s
  { s1 with w := SvelteReactivity.Pkg05DerivedEffects02.flush (s1.graph p) 100 s1.w }

/-- A flush: a round, and another one while the effects changed the component. -/
def PSt.flush (p : Page P) (nul : JV P) : Nat → PSt P → PSt P
  | 0, s => s
  | n + 1, s => if upToDate p (round p nul s) then round p nul s else (round p nul s).flush p nul n

/-- What may happen on a page:
  * `code c`: code outside any reaction (an event handler of the page);
  * `child k v`: the child assigns `v` to its prop number `k`, in an event handler; `childRead k`: it reads it;
  * `event e v`: the user gives the property of element `e` the value `v`, and an event of the binding is dispatched;
  * `flush`. -/
inductive POp (P : Type) where
  | code (c : Code P)
  | child (k : Nat) (v : JV P)
  | childRead (k : Nat)
  | event (e : Nat) (v : JV P)
  | flush

/-- The code of the child that uses its prop number `k`. -/
def PSt.onProp (s : PSt P) (k : Nat) (f : PRef P → Code P) : Code P :=
  match s.cur.bind (fun i => i.refs[k]?) with
  | some q => f q
  | none => .ret .undef

/-- The code that an operation runs outside any reaction. -/
def POp.run (p : Page P) (s : PSt P) : POp P → Code P
  | .code c => c
  | .child k v => s.onProp k (fun q => q.write p.u v)
  | .childRead k => s.onProp k (fun q => q.ref.read p.u)
  | .event e v => match p.els[e]? with
    | some el => .act (.setProp (.obj e) el.prop v) (fun _ => (p.setup e el).handler)
    | none => .ret .undef
  | .flush => .ret .undef

/-- An operation. -/
def PSt.step (p : Page P) (nul : JV P) (s : PSt P) : POp P → PSt P
  | .flush => s.flush p nul 20
  | o => { s with w := outside (s.graph p) (o.run p s) s.w }

/-- Operations one after the other. -/
def PSt.steps (p : Page P) (nul : JV P) (s : PSt P) (ops : List (POp P)) : PSt P := ops.foldl (PSt.step p nul) s

/-- The state before the instance script: the elements are the first objects of the heap, then an object for the text of the child, then the ordinary objects; the
  deriveds of the page are declared. -/
def Page.blank (p : Page P) : PSt P :=
  let st := St.init p.vals
  ⟨{ W.init p.vals with st := { st with
      made := fun d => decide (d < p.nd)
      heap := p.els.map (fun el => .plain [(el.prop, el.init)]) ++ .plain [] :: p.objs.map .plain } }, p.nd, none⟩

/-- The page after its creation: the instance script runs, the read-only bindings call [[Set]] (step 4 of sec-bindproperty), and the component element is
  instantiated. The effects run in the first flush. -/
def Page.start (p : Page P) (nul : JV P) : PSt P :=
  let s := p.blank
  let g := s.graph p
  let w1 := after g .effect p.script s.w {}
  let w2 := (p.els.zipIdx.map (fun x => (p.setup x.2 x.1).now)).foldl (fun w c => outside g c w) w1
  showComp p nul { s with w := w2 }

/-- The page after its creation and the operations `ops`. -/
def Page.run (p : Page P) (nul : JV P) (ops : List (POp P)) : PSt P := (p.start nul).steps p nul ops

end

end SvelteRender.Pkg11Bindings10
