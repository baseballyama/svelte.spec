/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-10": the remaining constructs with a renderer
  (sec-custom-renderer-constructs, sec-custom-renderer-slots): bindings of components, actions and attachments, legacy
  components with reactive statements and slots, and the order of effects.

  The source language is `Src`: components with a renderer, a script, attributes, component bindings, `bind:this` and slot content,
  and templates with texts, elements with attributes, actions and attachments, if blocks, components and `<slot>`
  elements. `elab` puts the slot content that a component gets at its `<slot>` elements, with the renderer of the component that
  contains it; the result is a `Tpl`.

  The machine has the state of the runtime: the node stores of the renderers and the log of the connections (`World` of package
  22-custom-renderers-07), the `setAttribute` calls, the current renderer, the signals, the instance exports objects and the console.

  * `mk` instantiates a template before an anchor; `upd` is one traversal of the effect tree (template effects, `$effect.pre`,
    reactive statements, updates of actions, changed attachments); `react` runs the effects that are due (`$effect`, `onMount`,
    actions, attachments, `bind:this`); `tear` runs the teardowns;
  * `flushL` is a flush: traversals until none writes a signal, then the effects, and again when they wrote a signal;
  * `mount` and `op`: a root instance and what its caller does.

  `Pkg22CustomRenderers10Async.lean` has `await` expressions.
-/
import SvelteElements.Pkg22CustomRenderers07InPlace
import SvelteLegacy.Reactive

namespace SvelteElements.Pkg22CustomRenderers10

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn Answers Err Ev crOf cm Tm kill)

set_option autoImplicit false

/-! ## Values, signals and expressions -/

/-- A value: undefined, null, a String, or an instance exports object (sec-component-instance-exports), by its number. -/
inductive Val where
  | undef
  | null
  | str (s : String)
  | obj (i : Nat)
deriving DecidableEq, Repr

/-- The text of a value in a template. -/
def Val.txt : Val → String
  | .str s => s
  | .obj _ => "[object Object]"
  | _ => ""

/-- A value on the console. -/
def Val.log : Val → String
  | .undef => "undefined"
  | .null => "null"
  | .str s => s
  | .obj _ => "object"

def Val.truthy : Val → Bool
  | .str s => s != ""
  | .obj _ => true
  | _ => false

/-- The value of an attribute (renderer.attr.nullish): a nullish one is no attribute. -/
def Val.attr : Val → Option Val
  | .undef => none
  | .null => none
  | v => some v

/-- The signals: each with its value and the number of its writes. -/
abbrev Cells := List (Val × Nat)

/-- An expression whose names are resolved: a value, the value of a signal, a concatenation, or `x ? 'y' : 'n'`. `arg` is the parameter of the
    setter of a binding, which `fill` replaces. -/
inductive RX where
  | arg
  | val (v : Val)
  | cell (n : Nat)
  | cat (a b : RX)
  | has (a : RX)
deriving DecidableEq, Repr

def cellOf (c : Cells) (n : Nat) : Val := (c[n]?.map (·.1)).getD .undef

def RX.eval (c : Cells) : RX → Val
  | .arg => .undef
  | .val v => v
  | .cell n => cellOf c n
  | .cat a b => .str ((a.eval c).txt ++ (b.eval c).txt)
  | .has a => .str (if (a.eval c).truthy then "y" else "n")

/-- The signals that an expression reads. -/
def RX.deps : RX → List Nat
  | .arg => []
  | .val _ => []
  | .cell n => [n]
  | .cat a b => a.deps ++ b.deps
  | .has a => a.deps

/-- The body of a setter for the argument `x`. -/
def RX.fill : RX → RX → RX
  | .arg, x => x
  | .cat a b, x => .cat (a.fill x) (b.fill x)
  | .has a, x => .has (a.fill x)
  | a, _ => a

/-- What the signals of an expression were when it was evaluated: the numbers of their writes. -/
def vers (c : Cells) (x : RX) : List Nat := x.deps.map fun n => (c[n]?.map (·.2)).getD 0

/-- Set a signal. An equal value is no write. -/
def write (c : Cells) (n : Nat) (v : Val) : Cells := match c[n]? with
  | some (u, k) => if u = v then c else c.set n (v, k + 1)
  | none => c

/-- What an assignment of a value does: it sets a signal to an expression in which `arg` is the value. That of a state variable is `(n, .arg)`; the
    setter of a function binding can compute another value. -/
abbrev Setter := Nat × RX

/-- The scope of a component: what its names stand for, and what an assignment to them does, if they can be assigned: its state, and its
    props that are bound (sec-bind-component-props) or not given. -/
abbrev Scope := List (String × Option Setter × RX)

/-- The scope of a component and those of the components that contain it, from the inside out. -/
abbrev Env := List Scope

/-- An expression of a component. -/
inductive Ex where
  | undef
  | str (s : String)
  | var (x : String)
  | cat (a b : Ex)
  | has (a : Ex)
deriving DecidableEq, Repr

def Ex.vars : Ex → List String
  | .var x => [x]
  | .cat a b => a.vars ++ b.vars
  | .has a => a.vars
  | _ => []

def Ex.close (σ : Scope) : Ex → RX
  | .undef => .val .undef
  | .str s => .val (.str s)
  | .var x => ((σ.lookup x).map (·.2)).getD (.val .undef)
  | .cat a b => .cat (a.close σ) (b.close σ)
  | .has a => .has (a.close σ)

/-- What an assignment to a name does. -/
def target (σ : Scope) (x : String) : Option Setter := (σ.lookup x).bind (·.1)

/-- The assignment `x = e`: the signal that it sets, and the expression of the new value. -/
def assigned (σ : Scope) (x : String) (e : RX) : Option Setter := (target σ x).map fun w => (w.1, w.2.fill e)

/-- The value of an attribute of a component element: an expression; `bind:x={y}`; or the function binding
    `bind:x={() => get, (v) => { y = set }}` (sec-component-bindings), where `v` is a name in `set`. Also what `bind:this` has. -/
inductive Arg where
  | val (e : Ex)
  | bind (y : String)
  | fn (get : Ex) (y : String) (set : Ex)
deriving DecidableEq, Repr

/-- What the prop is in the scope of the component: how it is assigned, and its expression in the scope of the element. -/
def Arg.entry (σ : Scope) : Arg → Option Setter × RX
  | .val e => (none, e.close σ)
  | .bind y => (σ.lookup y).getD (none, .val .undef)
  | .fn g y s => (assigned σ y (s.close (("v", none, .arg) :: σ)), g.close σ)

/-! ## The state without renderers -/

/-- A function of an instance exports object: `() => { x = e }`, `() => e` and `() => x?.m()`. -/
inductive Mem where
  | put (n : Nat) (x : RX)
  | get (x : RX)
  | call (x : RX) (m : String)
deriving DecidableEq, Repr

/-- The signals, the exports objects and the console. -/
structure PS where
  cells : Cells := []
  objs : List (List (String × Mem)) := []
  out : List String := []
deriving DecidableEq, Repr

def PS.say (p : PS) (l : List String) : PS := { p with out := p.out ++ l }

/-- Call the function `m` of the exports object `i`: the signals afterwards, and the result. The first argument bounds the
    depth of calls. -/
def callM (objs : List (List (String × Mem))) : Nat → Cells → Nat → String → Cells × Val
  | 0, c, _, _ => (c, .undef)
  | k + 1, c, i, m => match (objs[i]?).bind (·.lookup m) with
    | some (.put n x) => (write c n (x.eval c), .undef)
    | some (.get x) => (c, x.eval c)
    | some (.call x m) => match x.eval c with
      | .obj j => callM objs k c j m
      | _ => (c, .undef)
    | none => (c, .undef)

/-! ## Effects -/

/-- What an effect is. `user`, `pre`: `$effect` and `$effect.pre`, which log a value and return a teardown that logs it; `mount`: `onMount`
    with a function that returns a teardown; `gone`: `onDestroy`; `re` and `assign`: the reactive statements `$: log(e)` and `$: x = e`; `act`: an
    action with an argument, with `update` and `destroy`; `att`: an attachment made by a call with an argument; `this`:
    BindThis (sec-bindthis) of the exports object `o`, with the getter `g` and the setter `(n, w)`. -/
inductive Kind where
  | user (s : String)
  | pre (s : String)
  | mount (s : String)
  | gone (s : String)
  | re (s : String)
  | assign (n : Nat)
  | act (s : String)
  | att (s : String)
  | this (n : Nat) (g w : RX) (o : Nat)
deriving DecidableEq, Repr

/-- An effect: whether it runs in the next run of effects; whether it has run and is not torn down; its signals and the value of its
    expression at the last evaluation; and the nodes that an action or attachment was called with, each with its renderer. -/
structure Eff where
  k : Kind
  x : RX := .val .undef
  due : Bool := true
  live : Bool := false
  seen : List Nat := []
  old : Val := .undef
  at' : List (Rd × Nat) := []
deriving DecidableEq, Repr

/-- The expression is evaluated for the signals `c`. -/
def Eff.eval (e : Eff) (c : Cells) : Eff := { e with seen := vers c e.x, old := e.x.eval c }

/-- Whether a signal of the expression was written since the last evaluation. -/
def Eff.dirty (e : Eff) (c : Cells) : Bool := decide (e.seen ≠ vers c e.x)

/-- What the teardown of an effect logs, if it is live. -/
def Eff.offs (e : Eff) : List String := if e.live then match e.k with
    | .user s | .pre s | .att s => [s ++ " off " ++ e.old.log]
    | .mount s => [s ++ " unmount"]
    | .gone s => [s ++ " gone"]
    | .act s => [s ++ " destroy"]
    | _ => []
  else []

/-- Run an effect of a traversal at once: `$effect.pre` and reactive statements. -/
def Eff.now (e : Eff) (p : PS) : PS × Eff :=
  let e' := { e.eval p.cells with live := true, due := false }
  match e.k with
  | .pre s => (p.say (e.offs ++ [s ++ " " ++ e'.old.log]), e')
  | .re s => (p.say [s ++ " " ++ e'.old.log], e')
  | .assign n => ({ p with cells := write p.cells n e'.old }, e')
  | _ => (p, e')

/-- The creation of an effect in a template: the function of an attachment is made at once. -/
def Eff.start (e : Eff) (p : PS) : Eff := match e.k with
  | .att _ => e.eval p.cells
  | _ => e

/-- **Visit an effect in a traversal** (sec-flush): `$effect.pre` and reactive statements run when they are dirty, an action gets its
    `update`, a changed attachment is torn down and is due, and a dirty `$effect` is due. -/
def Eff.visit (e : Eff) (p : PS) : PS × Eff := match e.k with
  | .pre _ | .re _ | .assign _ => if e.dirty p.cells then e.now p else (p, e)
  | .user _ => (p, { e with due := e.due || e.dirty p.cells })
  | .act s => if e.live && e.dirty p.cells then
      let e' := e.eval p.cells
      (p.say [s ++ " update " ++ e'.old.log], e')
    else (p, e)
  | .att _ => if e.dirty p.cells then (p.say e.offs, { e.eval p.cells with due := true, live := false }) else (p, e)
  | _ => (p, e)

/-- **Run an effect that is due.** An action and an attachment are called with the node `n` of the renderer `r`, an element with the
    name `el`. -/
def Eff.fire (r : Rd) (n : Nat) (el : String) (e : Eff) (p : PS) : PS × Eff :=
  if e.due then
    let e' := { e with due := false, live := true }
    let ev := e'.eval p.cells
    match e.k with
    | .user s => (p.say (e.offs ++ [s ++ " " ++ ev.old.log]), ev)
    | .mount s => (p.say [s ++ " mount"], e')
    | .act s => (p.say [s ++ " on " ++ el ++ " " ++ ev.old.log], { ev with at' := e.at' ++ [(r, n)] })
    | .att s => (p.say [s ++ " on " ++ el ++ " " ++ e.old.log], { e' with at' := e.at' ++ [(r, n)] })
    | .this m g w o => (if g.eval p.cells = .obj o then p else { p with cells := write p.cells m ((w.fill (.val (.obj o))).eval p.cells) }, e')
    | _ => (p, e')
  else (p, e)

/-- **Tear down an effect.** That of `bind:this` assigns null when the getter still gives the object (bind.this.destroy). -/
def Eff.tear (e : Eff) (p : PS) : PS := match e.k with
  | .this m g w o => if e.live && g.eval p.cells == .obj o then { p with cells := write p.cells m ((w.fill (.val .null)).eval p.cells) } else p
  | _ => p.say e.offs

def each (f : Eff → PS → PS × Eff) : List Eff → PS → PS × List Eff
  | [], p => (p, [])
  | e :: l, p =>
    let q := f e p
    let r := each f l q.1
    (r.1, q.2 :: r.2)

def tearL (l : List Eff) (p : PS) : PS := l.foldl (fun p e => e.tear p) p

/-! ## Scripts -/

/-- A statement of a script. `let x = $state(e)`, or `let x = e` in a legacy component; `log(s, e)`; `$effect` and `$effect.pre` with a
    teardown; `onMount` and `onDestroy`; exported functions `n`; and the reactive statements `$: log(s, e)` and `$: x = e`. -/
inductive Stmt where
  | state (x : String) (e : Ex)
  | log (s : String) (e : Ex)
  | user (s : String) (e : Ex)
  | pre (s : String) (e : Ex)
  | mount (s : String)
  | gone (s : String)
  | exSet (n x : String) (e : Ex)
  | exGet (n : String) (e : Ex)
  | exCall (n x m : String)
  | re (s : String) (e : Ex)
  | assign (x : String) (e : Ex)
deriving DecidableEq, Repr

/-- What a component instance keeps of its script: the effects that run in a traversal, and the others; and its exports object. -/
structure Cx where
  pre : List Eff := []
  effs : List Eff := []
  obj : Option Nat := none
deriving DecidableEq, Repr

/-- A script that runs. -/
structure Run where
  p : PS
  σ : Scope
  cx : Cx := {}
  exs : List (String × Mem) := []

/-- Create an effect that runs at once. -/
def Run.early (a : Run) (e : Eff) : Run :=
  let q := e.now a.p
  { a with p := q.1, cx := { a.cx with pre := a.cx.pre ++ [q.2] } }

def Run.late (a : Run) (e : Eff) : Run := { a with cx := { a.cx with effs := a.cx.effs ++ [e] } }

def Run.step (a : Run) : Stmt → Run
  | .state x e => { a with p := { a.p with cells := a.p.cells ++ [((e.close a.σ).eval a.p.cells, 0)] }, σ := (x, some (a.p.cells.length, .arg), .cell a.p.cells.length) :: a.σ }
  | .log s e => { a with p := a.p.say [s ++ " " ++ ((e.close a.σ).eval a.p.cells).log] }
  | .user s e => a.late { k := .user s, x := e.close a.σ }
  | .pre s e => a.early { k := .pre s, x := e.close a.σ }
  | .mount s => a.late { k := .mount s }
  | .gone s => a.late { k := .gone s }
  | .exSet n x e => match assigned a.σ x (e.close a.σ) with
    | some m => { a with exs := a.exs ++ [(n, .put m.1 m.2)] }
    | none => a
  | .exGet n e => { a with exs := a.exs ++ [(n, .get (e.close a.σ))] }
  | .exCall n x m => { a with exs := a.exs ++ [(n, .call ((Ex.var x).close a.σ) m)] }
  | .re _ _ => a
  | .assign _ _ => a

/-- A reactive statement runs for the first time. -/
def Run.react (a : Run) : Stmt → Run
  | .re s e => a.early { k := .re s, x := e.close a.σ }
  | .assign x e => match assigned a.σ x (e.close a.σ) with
    | some m => a.early { k := .assign m.1, x := m.2 }
    | none => a
  | _ => a

/-- What OrderReactiveStatements (sec-orderreactivestatements) needs to know of a statement. -/
def Stmt.reactive : Stmt → Option (List String × List String)
  | .re _ e => some (e.vars, [])
  | .assign x e => some (e.vars, [x])
  | _ => none

/-- **The reactive statements of a script in the order in which they run** (sec-orderreactivestatements): that of `SvelteLegacy`. -/
def reactives (sc : List Stmt) : List Stmt :=
  let rs := sc.zipIdx.filterMap fun x => x.1.reactive.map fun d => (⟨x.2, SvelteLegacy.dedup d.1, d.2⟩ : SvelteLegacy.RStmt)
  match SvelteLegacy.orderReactiveStatements rs with
  | .ok l => l.filterMap fun r => sc[r.id]?
  | .error _ => []

/-- The attributes and `bind:` directives of a component element, each with the name of the prop. -/
abbrev Atts := List (String × Arg)

/-- **The props of a component** (`$props()`, `export let`), with their default values. A bound prop is the variable that is bound, or
    the getter and the setter (sec-bind-component-props); one that is not given is a signal of the component with the default value; the others are the expressions in the
    scope of the element. -/
def props (σ : Scope) (ats : Atts) : List (String × String) → Cells → Cells × Scope
  | [], c => (c, [])
  | (x, d) :: ps, c => match ats.lookup x with
    | some a => let q := props σ ats ps c; (q.1, (x, a.entry σ) :: q.2)
    | none => let q := props σ ats ps (c ++ [(.str d, 0)]); (q.1, (x, some (c.length, .arg), .cell c.length) :: q.2)

/-- What surrounds a template that is instantiated for itself. `comp`: the script of a component with its props, its attributes and the
    variable of `bind:this`. `slot`: slot content, with the names of its `let:` directives and the expressions of the attributes of the
    `<slot>` element, which are those of the component with this element. -/
inductive Frame where
  | comp (ps : List (String × String)) (sc : List Stmt) (ats : Atts) (this : Option Arg)
  | slot (lets : List (String × Ex))
deriving DecidableEq, Repr

def Env.top (E : Env) : Scope := E.headD []

/-- Run the script of a component: the statements in order, then the reactive statements; and make its exports object. -/
def script (sc : List Stmt) (a : Run) : Run :=
  let a := (reactives sc).foldl Run.react (sc.foldl Run.step a)
  { a with p := { a.p with objs := a.p.objs ++ [a.exs] }, cx := { a.cx with obj := some a.p.objs.length } }

/-- The effect of `bind:this` on a component, created after the component. -/
def thisEff (σ : Scope) (this : Option Arg) (o : Option Nat) : List Eff := match this.map (Arg.entry σ), o with
  | some (some w, g), some o => [{ k := .this w.1 g w.2 o }]
  | _, _ => []

/-- **Enter a frame**: the scopes for the template, and what the instance keeps. A component adds its scope to those around it. Slot content
    has the scopes of the component that contains it, which are those around the component with the `<slot>` element, and the names of `let:`. -/
def enter : Frame → Env → PS → Env × PS × Cx
  | .comp ps sc ats this, E, p =>
    let q := props E.top ats ps p.cells
    let a := script sc { p := { p with cells := q.1 }, σ := q.2 }
    (a.σ :: E, a.p, { a.cx with effs := a.cx.effs ++ thisEff E.top this a.cx.obj })
  | .slot lets, E, p => ((lets.map (fun l => (l.1, none, l.2.close E.top)) ++ Env.top (E.drop 1)) :: E.drop 2, p, {})

/-! ## Templates -/

/-- An action (`true`) or an attachment of an element: its name and the argument. -/
abbrev Use := Bool × String × Ex

/-- A template whose slots are filled: `comp g f k` is a component or slot content of the renderer `g`. -/
inductive Tpl where
  | nil
  | seq (a b : Tpl)
  | text (e : Ex)
  | elem (name : String) (ats : List (String × Ex)) (us : List Use) (k : Tpl)
  | cond (e : Ex) (k : Tpl)
  | comp (g : Rd) (f : Frame) (k : Tpl)
deriving DecidableEq, Repr

/-- The source of a component's template. `comp` has the renderer of the component, its props, script, the attributes, the variable
    of `bind:this`, the content of the element (`fill` nodes) and the template of the component. `slot` is a `<slot>` element with its
    attributes and its fallback content. `fill` is the content for a slot, with the pairs `(prop, name)` of its `let:` directives. -/
inductive Src where
  | nil
  | seq (a b : Src)
  | text (e : Ex)
  | elem (name : String) (ats : List (String × Ex)) (us : List Use) (k : Src)
  | cond (e : Ex) (k : Src)
  | comp (g : Rd) (ps : List (String × String)) (sc : List Stmt) (ats : Atts) (this : Option Arg) (content k : Src)
  | slot (name : String) (ps : List (String × Ex)) (fallback : Src)
  | fill (name : String) (lets : List (String × String)) (k : Src)
deriving DecidableEq, Repr

/-- Slot content that a component gets: the renderer of the component that contains it, its `let:` directives, and the content. -/
structure Fill where
  g : Rd
  lets : List (String × String)
  t : Tpl

abbrev Fills := String → Option Fill

/-- **Put slot content at the `<slot>` elements** (sec-legacy-slots, sec-custom-renderer-slots). The source is of a component with the renderer
    `g` that gets the slot content `E`. The second result is the slot content that the source gives to a component. -/
def elab' : Src → Rd → Fills → Tpl × Fills
  | .nil, _, _ => (.nil, fun _ => none)
  | .seq a b, g, E =>
    let x := elab' a g E
    let y := elab' b g E
    (.seq x.1 y.1, fun n => (x.2 n).or (y.2 n))
  | .text e, _, _ => (.text e, fun _ => none)
  | .elem name ats us k, g, E => (.elem name ats us (elab' k g E).1, fun _ => none)
  | .cond e k, g, E => (.cond e (elab' k g E).1, fun _ => none)
  | .comp g' ps sc ats this content k, g, E => (.comp g' (.comp ps sc ats this) (elab' k g' (elab' content g E).2).1, fun _ => none)
  | .slot name ps fallback, g, E => (match E name with
      | some c => .comp c.g (.slot (c.lets.map fun l => (l.2, (ps.lookup l.1).getD .undef))) c.t
      | none => (elab' fallback g E).1, fun _ => none)
  | .fill name lets k, g, E => (.nil, fun n => if n = name then some ⟨g, lets, (elab' k g E).1⟩ else none)

/-- The template of a program: the source of a component element, without slot content around it. -/
def Src.tpl (s : Src) : Tpl := (elab' s .dom fun _ => none).1

/-! ## Instances -/

/-- An attribute of an element: its name, the value that it has, and its expression. -/
abbrev Att := String × Val × RX

/-- Rendered content, with its nodes: of a text; of an element, with a marker at its end; the marker of an if block. A component
    or slot content has the crossing across which it is rendered, or none. -/
inductive Inst where
  | nil
  | seq (a b : Inst)
  | text (n : Nat) (v : String) (x : RX)
  | elem (n m : Nat) (name : String) (ats : List Att) (us : List Eff) (k : Inst)
  | cond (m : Nat) (b : Bool) (x : RX) (t : Tpl) (E : Env) (k : Inst)
  | comp (c : Option Cr) (cx : Cx) (k : Inst)
deriving DecidableEq, Repr

def Inst.txt : Inst → String
  | .text _ v _ => v
  | _ => ""

def Inst.flag : Inst → Bool
  | .cond _ b _ _ _ _ => b
  | _ => false

def Inst.fst : Inst → Inst
  | .seq a _ => a
  | i => i

def Inst.snd : Inst → Inst
  | .seq _ b => b
  | i => i

def Inst.kid : Inst → Inst
  | .elem _ _ _ _ _ k => k
  | .cond _ _ _ _ _ k => k
  | .comp _ _ k => k
  | i => i

/-- The template as one of package 22-custom-renderers-07, which has no scripts and signals: its scope is the content that is to
    be shown, and `π` finds the part of the template in it. -/
def tr : Tpl → (Inst → Inst) → Tm Inst
  | .nil, _ => .nil
  | .seq a b, π => .seq (tr a fun z => (π z).fst) (tr b fun z => (π z).snd)
  | .text _, π => .text fun z => .ok (π z).txt
  | .elem name _ _ k, π => .elem name (tr k fun z => (π z).kid)
  | .cond _ k, π => .cond (fun z => .ok (π z).flag) (tr k fun z => (π z).kid) .nil
  | .comp g _ k, π => .place g id (tr k fun z => (π z).kid)

/-- The same for an instance: its nodes and crossings. -/
def trI : Inst → (Inst → Inst) → Pkg22CustomRenderers07.Inst Inst
  | .nil, _ => .nil
  | .seq a b, π => .seq (trI a fun z => (π z).fst) (trI b fun z => (π z).snd)
  | .text n v _, π => .text n v fun z => .ok (π z).txt
  | .elem n m name _ _ k, π => .elem n m name (trI k fun z => (π z).kid)
  | .cond m b _ t _ k, π => .cond m b (fun z => .ok (π z).flag) (tr t fun z => (π z).kid) .nil (trI k fun z => (π z).kid)
  | .comp none _ k, π => .here id (trI k fun z => (π z).kid)
  | .comp (some c) _ k, π => .cross c id (trI k fun z => (π z).kid)

/-! ## The machine -/

/-- A call of `setAttribute` (with a value) or `removeAttribute` of a renderer. -/
abbrev ACall := Rd × Nat × String × Option Val

/-- The state of the runtime: the renderers with their nodes, the calls for attributes, the current renderer, and the rest. -/
structure St where
  w : World
  atts : List ACall := []
  cur : Rd := .dom
  p : PS := {}

/-- What the renderers answer to `embed` and `host`: always a connection. Exceptions are the subject of the packages 06, 07 and 09. -/
abbrev Conns := Nat → Conn

def Conns.ans (P : Conns) : Answers := fun n => .ok (P n)

/-- Perform steps with `r` as the current renderer; the previous one is current afterwards. -/
def under (r : Rd) (go : St → St × Inst) (s : St) : St × Inst :=
  let o := go { s with cur := r }
  ({ o.1 with cur := s.cur }, o.2)

/-- Enter a frame and instantiate its template by `go`. -/
def inside (c : Option Cr) (f : Frame) (E : Env) (go : Env → St → St × Inst) (s : St) : St × Inst :=
  let q := enter f E s.p
  let o := go q.1 { s with p := q.2.1 }
  (o.1, .comp c q.2.2 o.2)

/-- The attributes of a new element. -/
def attsOf (σ : Scope) (c : Cells) (ats : List (String × Ex)) : List Att := ats.map fun a => (a.1, (a.2.close σ).eval c, a.2.close σ)

/-- The attributes of an element after an update. -/
def attsUpd (c : Cells) (ats : List Att) : List Att := ats.map fun a => (a.1, a.2.2.eval c, a.2.2)

/-- The calls for a new element: none for a nullish value (renderer.attr.nullish). -/
def setCalls (r : Rd) (n : Nat) (ats : List Att) : List ACall :=
  ats.filterMap fun a => a.2.1.attr.map fun v => (r, n, a.1, some v)

/-- The calls for an update: for every attribute that changed (renderer.attr.update). -/
def updCalls (r : Rd) (n : Nat) (c : Cells) (ats : List Att) : List ACall :=
  ats.filterMap fun a => if a.2.1 = a.2.2.eval c then none else some (r, n, a.1, (a.2.2.eval c).attr)

/-- The actions and attachments of a new element. -/
def usesOf (σ : Scope) (p : PS) (us : List Use) : List Eff :=
  us.map fun u => Eff.start { k := if u.1 then .act u.2.1 else .att u.2.1, x := u.2.2.close σ } p

/-- **Instantiate a template before the anchor `a`** with the current renderer. A component or slot content whose renderer is not the current
    one is rendered across a crossing (sec-custom-renderer-component-instantiation, sec-crossrenderers). When neither renderer has a method for
    it nothing is rendered, where the runtime throws; `Linked` excludes this. -/
def mk (P : Conns) : Tpl → Env → Nat → St → St × Inst
  | .nil, _, _, s => (s, .nil)
  | .seq x y, E, a, s =>
    let o := mk P x E a s
    let q := mk P y E a o.1
    (q.1, .seq o.2 q.2)
  | .text e, E, a, s =>
    let v := ((e.close E.top).eval s.p.cells).txt
    ({ s with w := s.w.add s.cur (.text v) a }, .text s.w.next v (e.close E.top))
  | .elem name ats us k, E, a, s =>
    let l := attsOf E.top s.p.cells ats
    let o := mk P k E (s.w.next + 1) { s with w := s.w.openElem s.cur name a, atts := s.atts ++ setCalls s.cur s.w.next l }
    (o.1, .elem s.w.next (s.w.next + 1) name l (usesOf E.top o.1.p us) o.2)
  | .cond e k, E, a, s =>
    let b := ((e.close E.top).eval s.p.cells).truthy
    let s1 := { s with w := s.w.add s.cur cm a }
    if b then
      let o := mk P k E s.w.next s1
      (o.1, .cond s.w.next b (e.close E.top) k E o.2)
    else (s1, .cond s.w.next b (e.close E.top) k E .nil)
  | .comp g f k, E, a, s => match place s.cur g with
    | .inPlace => under g (inside none f E fun E s => mk P k E a s) s
    | .cannotCross => (s, .nil)
    | _ =>
      let c := P s.w.calls
      let cr := crOf s.w s.cur g c
      under g (inside (some cr) f E fun E s => mk P k E cr.stop s) { s with w := s.w.cross s.cur g c a }

/-- **Tear down an instance** (sec-destroyeffect): the effects in tree order, those of a component after its content. -/
def tear : Inst → PS → PS
  | .seq a b, p => tear b (tear a p)
  | .elem _ _ _ _ us k, p => tearL us (tear k p)
  | .cond _ _ _ _ _ k, p => tear k p
  | .comp _ cx k, p => tearL cx.effs (tear k (tearL cx.pre p))
  | _, p => p

/-- **A traversal of the effect tree** (sec-flush): every effect runs with the renderer that was current when it was created. An if block that
    changes destroys its content, or instantiates new content. -/
def upd (P : Conns) : Inst → St → St × Inst
  | .nil, s => (s, .nil)
  | .seq a b, s =>
    let o := upd P a s
    let q := upd P b o.1
    (q.1, .seq o.2 q.2)
  | .text n _ x, s =>
    let v := (x.eval s.p.cells).txt
    ({ s with w := s.w.on s.cur (·.setText n v) }, .text n v x)
  | .elem n m name ats us k, s =>
    let o := upd P k s
    let q := each Eff.visit us o.1.p
    ({ o.1 with p := q.1, atts := o.1.atts ++ updCalls o.1.cur n q.1.cells ats }, .elem n m name (attsUpd q.1.cells ats) q.2 o.2)
  | .cond m b x t E k, s =>
    let b' := (x.eval s.p.cells).truthy
    if b' = b then
      let o := upd P k s
      (o.1, .cond m b x t E o.2)
    else
      let s1 := { s with w := kill (trI k id) s.cur s.w, p := tear k s.p }
      if b' then
        let o := mk P t E m s1
        (o.1, .cond m b' x t E o.2)
      else (s1, .cond m b' x t E .nil)
  | .comp none cx k, s =>
    let q := each Eff.visit cx.pre s.p
    let o := upd P k { s with p := q.1 }
    let u := each Eff.visit cx.effs o.1.p
    ({ o.1 with p := u.1 }, .comp none { cx with pre := q.2, effs := u.2 } o.2)
  | .comp (some c) cx k, s =>
    let q := each Eff.visit cx.pre s.p
    let o := under c.guest (upd P k) { s with p := q.1 }
    let u := each Eff.visit cx.effs o.1.p
    ({ o.1 with p := u.1 }, .comp (some c) { cx with pre := q.2, effs := u.2 } o.2)

/-- **Run the effects that are due**, in tree order: those of an element after those of its content, and those of a component after those of
    its template. `r` is the renderer of the content. -/
def react : Rd → Inst → PS → PS × Inst
  | r, .seq a b, p =>
    let q := react r a p
    let u := react r b q.1
    (u.1, .seq q.2 u.2)
  | r, .elem n m name ats us k, p =>
    let q := react r k p
    let u := each (Eff.fire r n name) us q.1
    (u.1, .elem n m name ats u.2 q.2)
  | r, .cond m b x t E k, p => let q := react r k p; (q.1, .cond m b x t E q.2)
  | r, .comp none cx k, p =>
    let q := react r k p
    let u := each (Eff.fire r 0 "") cx.effs q.1
    (u.1, .comp none { cx with effs := u.2 } q.2)
  | r, .comp (some c) cx k, p =>
    let q := react c.guest k p
    let u := each (Eff.fire r 0 "") cx.effs q.1
    (u.1, .comp (some c) { cx with effs := u.2 } q.2)
  | _, i, p => (p, i)

/-- Traversals until one writes no signal. The number bounds them; the result says whether it was enough. -/
def settle (P : Conns) : Nat → Inst → St → St × Inst × Bool
  | 0, i, s => (s, i, false)
  | k + 1, i, s =>
    let o := upd P i s
    if o.1.p.cells = s.p.cells then (o.1, o.2, true) else settle P k o.2 o.1

/-- **A flush** (sec-flush): traversals, then the effects that are due, and the same again when these wrote a signal. -/
def flushL (P : Conns) : Nat → Inst → St → St × Inst × Bool
  | 0, i, s => (s, i, false)
  | k + 1, i, s =>
    let o := settle P (k + 1) i s
    if o.2.2 then
      let q := react o.1.cur o.2.1 o.1.p
      if q.1.cells = o.1.p.cells then ({ o.1 with p := q.1 }, q.2, true) else flushL P k q.2 { o.1 with p := q.1 }
    else o

/-! ## Root instances -/

/-- A root instance: the renderer that it was mounted with; its content; its marker at the end of the target, if there was no
    anchor; and whether it is mounted. -/
structure Root where
  r : Rd
  i : Inst
  marker : Option Nat
  live : Bool := true
deriving DecidableEq, Repr

/-- **MountWithRenderer** (sec-custom-renderer-mount) with the renderer `r`, null for the DOM, of a component element without attributes. -/
def mount (P : Conns) (r : Rd) (t : Tpl) (tg : Nat) (anchor : Option Nat) (s : St) : St × Root :=
  let a := Pkg22CustomRenderers07.anchored r tg anchor s.w
  let o := under r (mk P t [] a.1) { s with w := a.2 }
  (o.1, { r := r, i := o.2, marker := if anchor.isSome then none else some s.w.next })

/-- What a caller does with a root instance: call a function of its exports, flush, and `unmount`. -/
inductive Op where
  | call (n : String)
  | flush
  | destroy
deriving DecidableEq, Repr

/-- The exports object of the root component. -/
def Root.obj (R : Root) : Option Nat := match R.i with
  | .comp _ cx _ => cx.obj
  | _ => none

/-- One operation, with a bound `N` for the depth of calls and the rounds of a flush. The third result says whether it was enough. The
    result of a call goes to the console. -/
def op (P : Conns) (N : Nat) (s : St) (R : Root) : Op → St × Root × Bool
  | .call n => match R.obj with
    | some i =>
      let q := callM s.p.objs N s.p.cells i n
      ({ s with p := { s.p with cells := q.1, out := s.p.out ++ [n ++ " gives " ++ q.2.log] } }, R, true)
    | none => (s, R, true)
  | .flush => if R.live then
      let o := flushL P N R.i { s with cur := R.r }
      ({ o.1 with cur := s.cur }, { R with i := o.2.1 }, o.2.2)
    else (s, R, true)
  | .destroy => if R.live then
      let w := kill (trI R.i id) R.r s.w
      ({ s with w := match R.marker with
          | some m => w.drop R.r [m]
          | none => w, p := tear R.i s.p }, { R with live := false }, true)
    else (s, R, true)

/-- Operations, one after the other, while the bound is enough. -/
def ops (P : Conns) (N : Nat) : List Op → St → Root → St × Root × Bool
  | [], s, R => (s, R, true)
  | x :: l, s, R =>
    let o := op P N s R x
    if o.2.2 then ops P N l o.1 o.2.1 else o

end SvelteElements.Pkg22CustomRenderers10
