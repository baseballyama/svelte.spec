/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-09": the entry points that create a root instance, with
  renderers (sec-custom-renderer-mount, sec-custom-renderer-class-components, sec-renderer-crossings-requirements,
  sec-context).

  A machine with the state of the runtime: the node stores and the log of the renderers (`World` of package
  22-custom-renderers-07), the current renderer, the signals, the `Map` objects, the component contexts with the current one,
  and the console. A component has a renderer, props, a script with state, context, effects, `console.log`, exports and
  exceptions, and a template with texts, elements, if blocks and components.

  * `mk` instantiates a template before an anchor, `upd` runs the template effects of an instance, `react` its user effects;
  * `mountW r` is MountWithRenderer (sec-custom-renderer-mount) with the renderer `r`, null for the DOM. `mount`,
    `createClass` (`createClassComponent`), `newClass` (`new` with `compatibility.componentApi` 4) and `hostCE` (the instance of a
    custom element) are calls of it;
  * `op` is what the caller does with the instance afterwards: exports, props (`$set`), `$on`, a flush, `$destroy`.

  Contexts are as in the runtime: a component context has a pointer to a `Map` object, which `getContext` and `setContext` make
  when it is null, as a copy of that of the nearest ancestor that has one. The `context` option is a pointer to the
  `Map` of the caller.
-/
import SvelteElements.Pkg22CustomRenderers07

namespace SvelteElements.Pkg22CustomRenderers09

open SvelteElements
open SvelteElements.Pkg22CustomRenderers07 (World Cr Conn Answers Err Ev crOf cm Tm kill)

set_option autoImplicit false

/-! ## Values, signals and expressions -/

/-- A value: a String, or undefined. -/
abbrev Val := Option String

/-- The text of a value in a template (undefined gives the empty String). -/
def Val.txt (v : Val) : String := v.getD ""

/-- The value as `String(v)`, for the console. -/
def Val.log (v : Val) : String := v.getD "undefined"

/-- The signals: each with its value and the number of its writes. -/
abbrev Cells := List (Val × Nat)

/-- An expression whose names are resolved: a value, the value of a signal, or a concatenation. -/
inductive RX where
  | val (v : Val)
  | cell (n : Nat)
  | cat (a b : RX)
deriving DecidableEq, Repr

def RX.eval (c : Cells) : RX → Val
  | .val v => v
  | .cell n => (c[n]?.map (·.1)).getD none
  | .cat a b => some ((a.eval c).txt ++ (b.eval c).txt)

/-- The signals that an expression reads. -/
def RX.deps : RX → List Nat
  | .val _ => []
  | .cell n => [n]
  | .cat a b => a.deps ++ b.deps

/-- What the signals of an expression were when it was evaluated: the numbers of their writes. -/
def vers (c : Cells) (x : RX) : List Nat := x.deps.map fun n => (c[n]?.map (·.2)).getD 0

/-- Set a signal. An equal value is no write. -/
def write (c : Cells) (n : Nat) (v : Val) : Cells := match c[n]? with
  | some (u, k) => if u = v then c else c.set n (v, k + 1)
  | none => c

/-- The scope of a component: what its names stand for. A prop is an expression of the scope around it. -/
abbrev Scope := List (String × RX)

/-- An expression of a component. -/
inductive Ex where
  | str (s : String)
  | var (x : String)
  | cat (a b : Ex)
deriving DecidableEq, Repr

def Ex.close (σ : Scope) : Ex → RX
  | .str s => .val (some s)
  | .var x => (σ.lookup x).getD (.val none)
  | .cat a b => .cat (a.close σ) (b.close σ)

/-! ## Contexts -/

/-- The part of the state that is not about renderers: the signals; the `Map` objects; for every component context the
    `Map` object that it has, if any; the current component context, with those of its ancestors after it; and the
    console. -/
structure PS where
  cells : Cells := []
  maps : List (List (String × Val)) := []
  boxes : List (Option Nat) := []
  ctx : List Nat := []
  out : List String := []
deriving DecidableEq, Repr

/-- The `Map` object of the nearest component context that has one. -/
def PS.near (p : PS) (ch : List Nat) : Option Nat := ch.findSome? fun i => (p.boxes[i]?).join

/-- The entries of a `Map` object. -/
def PS.entries (p : PS) : Option Nat → List (String × Val)
  | some m => (p.maps[m]?).getD []
  | none => []

/-- The entries that a component context inherits or has. -/
def PS.visible (p : PS) (ch : List Nat) : List (String × Val) := p.entries (p.near ch)

/-- The `Map` object of the current component context, made as a copy of the inherited one when there is none. -/
def PS.own (p : PS) : List Nat → Option Nat × PS
  | [] => (none, p)
  | i :: up => match (p.boxes[i]?).join with
    | some m => (some m, p)
    | none => (some p.maps.length, { p with maps := p.maps ++ [p.visible up], boxes := p.boxes.set i (some p.maps.length) })

/-- `getContext(k)`. -/
def PS.get (p : PS) (k : String) : Val × PS :=
  let q := p.own p.ctx
  (((q.2.entries q.1).lookup k).getD none, q.2)

/-- `setContext(k, v)`. -/
def PS.put (p : PS) (k : String) (v : Val) : PS :=
  let q := p.own p.ctx
  match q.1 with
  | some m => { q.2 with maps := q.2.maps.set m ((k, v) :: q.2.entries (some m)) }
  | none => q.2

/-! ## Components -/

/-- A statement of a script: `let x = $state(e)`, `const x = getContext(k)`, `setContext(k, e)`, `console.log(e)`,
    `$effect(() => console.log(e))`, `export const n = e`, `export function n() { x = e }`, `export function n() { return e }`,
    `export function n() { dispatch(ty, e) }` for a dispatcher of component events, and `throw m`. -/
inductive Stmt where
  | state (x : String) (e : Ex)
  | get (x k : String)
  | set (k : String) (e : Ex)
  | log (e : Ex)
  | effect (e : Ex)
  | exVal (n : String) (e : Ex)
  | exSet (n x : String) (e : Ex)
  | exGet (n : String) (e : Ex)
  | exFire (n ty : String) (e : Ex)
  | fail (m : String)
deriving DecidableEq, Repr

/-- A template: a component has its renderer (null for a DOM component), its script, its attributes and its template. A snippet that is
    rendered is a component with the empty script: its renderer is that of the component that contains the snippet, and its attributes are the
    arguments. Its component context is empty, so that it changes nothing (`snippet_context`). -/
inductive Tpl where
  | nil
  | seq (a b : Tpl)
  | text (e : Ex)
  | elem (name : String) (k : Tpl)
  | cond (e : Ex) (k : Tpl)
  | comp (g : Rd) (sc : List Stmt) (ats : List (String × Ex)) (k : Tpl)
deriving DecidableEq, Repr

/-- What a script did with the context functions, in order: `setContext`, and `getContext` with its result. -/
inductive CEv where
  | set (k : String) (v : Val)
  | get (k : String) (v : Val)
deriving DecidableEq, Repr

/-- A property of the instance exports object: a value, or one of the functions. -/
inductive Mem where
  | val (v : Val)
  | put (n : Nat) (x : RX)
  | get (x : RX)
  | fire (ty : String) (x : RX)
deriving DecidableEq, Repr

/-- What a component instance keeps of its script: its calls of the context functions, its effects with the signals at their
    last run, and its exports. -/
structure Cx where
  tr : List CEv := []
  effs : List (RX × Option (List Nat)) := []
  exs : List (String × Mem) := []
deriving DecidableEq, Repr

/-- A script that runs. -/
structure Run where
  p : PS
  σ : Scope
  own : List (String × Nat) := []
  cx : Cx := {}
deriving DecidableEq, Repr

def Run.step (a : Run) : Stmt → Except Err Run
  | .state x e =>
    let n := a.p.cells.length
    .ok { a with p := { a.p with cells := a.p.cells ++ [((e.close a.σ).eval a.p.cells, 0)] }, σ := (x, .cell n) :: a.σ, own := (x, n) :: a.own }
  | .get x k =>
    let q := a.p.get k
    .ok { a with p := q.2, σ := (x, .val q.1) :: a.σ, cx := { a.cx with tr := a.cx.tr ++ [.get k q.1] } }
  | .set k e =>
    let v := (e.close a.σ).eval a.p.cells
    .ok { a with p := a.p.put k v, cx := { a.cx with tr := a.cx.tr ++ [.set k v] } }
  | .log e => .ok { a with p := { a.p with out := a.p.out ++ [((e.close a.σ).eval a.p.cells).log] } }
  | .effect e => .ok { a with cx := { a.cx with effs := a.cx.effs ++ [(e.close a.σ, none)] } }
  | .exVal n e => .ok { a with cx := { a.cx with exs := a.cx.exs ++ [(n, .val ((e.close a.σ).eval a.p.cells))] } }
  | .exSet n x e => match a.own.lookup x with
    | some m => .ok { a with cx := { a.cx with exs := a.cx.exs ++ [(n, .put m (e.close a.σ))] } }
    | none => .ok a
  | .exGet n e => .ok { a with cx := { a.cx with exs := a.cx.exs ++ [(n, .get (e.close a.σ))] } }
  | .exFire n ty e => .ok { a with cx := { a.cx with exs := a.cx.exs ++ [(n, .fire ty (e.close a.σ))] } }
  | .fail m => .error (.user m)

/-- Run a script, until it throws. -/
def script : List Stmt → Run → Run × Option Err
  | [], a => (a, none)
  | s :: l, a => match a.step s with
    | .error e => (a, some e)
    | .ok a => script l a

/-- Make a new component context, inside the current one, and run the script in it. -/
def enter (p : PS) (σ : Scope) (sc : List Stmt) : Run × Option Err :=
  script sc { p := { p with boxes := p.boxes ++ [none], ctx := p.boxes.length :: p.ctx }, σ := σ }

/-! ## Instances -/

/-- Rendered content, with its nodes: of a text; of an element, with a marker at its end; the marker of an if block. A component
    has the crossing across which it is rendered, or none. An if block keeps its component context (every effect does). -/
inductive Inst where
  | nil
  | seq (a b : Inst)
  | text (n : Nat) (v : String) (x : RX)
  | elem (n m : Nat) (name : String) (k : Inst)
  | cond (m : Nat) (b : Bool) (x : RX) (t : Tpl) (σ : Scope) (ctx : List Nat) (k : Inst)
  | comp (c : Option Cr) (cx : Cx) (k : Inst)
deriving DecidableEq, Repr

def Inst.txt : Inst → String
  | .text _ v _ => v
  | _ => ""

def Inst.flag : Inst → Bool
  | .cond _ b _ _ _ _ _ => b
  | _ => false

def Inst.fst : Inst → Inst
  | .seq a _ => a
  | i => i

def Inst.snd : Inst → Inst
  | .seq _ b => b
  | i => i

def Inst.kid : Inst → Inst
  | .elem _ _ _ k => k
  | .cond _ _ _ _ _ _ k => k
  | .comp _ _ k => k
  | i => i

/-- The template as one of package 22-custom-renderers-07, which has no scripts and signals: its scope is the content that is to
    be shown, and `π` finds the part of the template in it. -/
def tr : Tpl → (Inst → Inst) → Tm Inst
  | .nil, _ => .nil
  | .seq a b, π => .seq (tr a fun z => (π z).fst) (tr b fun z => (π z).snd)
  | .text _, π => .text fun z => .ok (π z).txt
  | .elem name k, π => .elem name (tr k fun z => (π z).kid)
  | .cond _ k, π => .cond (fun z => .ok (π z).flag) (tr k fun z => (π z).kid) .nil
  | .comp g _ _ k, π => .place g id (tr k fun z => (π z).kid)

/-- The same for an instance: its nodes and crossings. -/
def trI : Inst → (Inst → Inst) → Pkg22CustomRenderers07.Inst Inst
  | .nil, _ => .nil
  | .seq a b, π => .seq (trI a fun z => (π z).fst) (trI b fun z => (π z).snd)
  | .text n v _, π => .text n v fun z => .ok (π z).txt
  | .elem n m name k, π => .elem n m name (trI k fun z => (π z).kid)
  | .cond m b _ t _ _ k, π => .cond m b (fun z => .ok (π z).flag) (tr t fun z => (π z).kid) .nil (trI k fun z => (π z).kid)
  | .comp none _ k, π => .here id (trI k fun z => (π z).kid)
  | .comp (some c) _ k, π => .cross c id (trI k fun z => (π z).kid)

/-! ## The machine -/

/-- The state of the runtime: the renderers with their nodes, the current renderer, the rest, and the calls in which a renderer
    got a node as the anchor or the parent of an insertion. -/
structure St where
  w : World
  cur : Rd := .dom
  p : PS := {}
  uses : List (Rd × Nat) := []

/-- Which exception a renderer throws, if any, when it is asked to insert before or into a node. For a node that the caller of
    `mount` gives this can be any exception, for example when the node is not one of the renderer. -/
abbrev Refuses := Rd → Nat → Option String

/-- The result of instantiating or updating: the state, the content, also when it was not completed, and the exception. -/
structure Out where
  s : St
  i : Inst
  err : Option Err

/-- An operation of the current renderer with the node `a` as anchor or parent: it throws, or the steps go on. -/
def St.at (F : Refuses) (s : St) (a : Nat) (go : St → Out) : Out :=
  let s := { s with uses := s.uses ++ [(s.cur, a)] }
  match F s.cur a with
  | some m => ⟨s, .nil, some (.user m)⟩
  | none => go s

/-- Perform steps with `r` as the current renderer; the previous one is current afterwards, also when the steps throw. -/
def under (r : Rd) (go : St → Out) (s : St) : Out :=
  let o := go { s with cur := r }
  ⟨{ o.s with cur := s.cur }, o.i, o.err⟩

/-- The steps of a component instance: its component context, its script, and its template, instantiated by `go`. The previous
    component context is current afterwards. -/
def inside (c : Option Cr) (sc : List Stmt) (σ : Scope) (go : Scope → St → Out) (s : St) : Out :=
  let q := enter s.p σ sc
  match q.2 with
  | some e => ⟨{ s with p := { q.1.p with ctx := s.p.ctx } }, .comp c q.1.cx .nil, some e⟩
  | none =>
    let o := go q.1.σ { s with p := q.1.p }
    ⟨{ o.s with p := { o.s.p with ctx := s.p.ctx } }, .comp c q.1.cx o.i, o.err⟩

/-- The scope of a component: its props. -/
def props (σ : Scope) (ats : List (String × Ex)) : Scope := ats.map fun x => (x.1, x.2.close σ)

/-- **Instantiate a template before the anchor `a`** with the current renderer. A component whose renderer is not the current one is
    rendered across a crossing (sec-custom-renderer-component-instantiation, sec-crossrenderers; `place` of
    `Crossing.lean`): the connection of `embed` or `host`, the node in the host tree, the markers in the container, and the
    component before the end marker with the guest as the current renderer. -/
def mk (P : Answers) (F : Refuses) : Tpl → Scope → Nat → St → Out
  | .nil, _, _, s => ⟨s, .nil, none⟩
  | .seq x y, σ, a, s =>
    let o := mk P F x σ a s
    match o.err with
    | some e => ⟨o.s, .seq o.i .nil, some e⟩
    | none =>
      let q := mk P F y σ a o.s
      ⟨q.s, .seq o.i q.i, q.err⟩
  | .text e, σ, a, s => s.at F a fun s =>
    let v := ((e.close σ).eval s.p.cells).txt
    ⟨{ s with w := s.w.add s.cur (.text v) a }, .text s.w.next v (e.close σ), none⟩
  | .elem name k, σ, a, s => s.at F a fun s =>
    let o := mk P F k σ (s.w.next + 1) { s with w := s.w.openElem s.cur name a }
    ⟨o.s, .elem s.w.next (s.w.next + 1) name o.i, o.err⟩
  | .cond e k, σ, a, s => s.at F a fun s =>
    let b := decide (((e.close σ).eval s.p.cells).txt ≠ "")
    let s1 := { s with w := s.w.add s.cur cm a }
    if b then
      let o := mk P F k σ s.w.next s1
      ⟨o.s, .cond s.w.next b (e.close σ) k σ s.p.ctx o.i, o.err⟩
    else ⟨s1, .cond s.w.next b (e.close σ) k σ s.p.ctx .nil, none⟩
  | .comp g sc ats k, σ, a, s => match place s.cur g with
    | .inPlace => under g (inside none sc (props σ ats) fun σ s => mk P F k σ a s) s
    | .cannotCross => ⟨s, .nil, some (.code "renderer_cannot_cross")⟩
    | _ => s.at F a fun s => match P s.w.calls with
      | .error m => ⟨{ s with w := { s.w with calls := s.w.calls + 1 } }, .nil, some (.user m)⟩
      | .ok c =>
        let cr := crOf s.w s.cur g c
        under g (inside (some cr) sc (props σ ats) fun σ s => mk P F k σ cr.stop s) { s with w := s.w.cross s.cur g c a }

/-- **Run the template effects of an instance** (sec-flush): each runs with the renderer that was current when it was created; an
    if block that changes destroys its content, or instantiates new content in its component context. -/
def upd (P : Answers) (F : Refuses) : Inst → St → Out
  | .nil, s => ⟨s, .nil, none⟩
  | .seq a b, s =>
    let o := upd P F a s
    match o.err with
    | some e => ⟨o.s, .seq o.i b, some e⟩
    | none =>
      let q := upd P F b o.s
      ⟨q.s, .seq o.i q.i, q.err⟩
  | .text n _ x, s =>
    let v := (x.eval s.p.cells).txt
    ⟨{ s with w := s.w.on s.cur (·.setText n v) }, .text n v x, none⟩
  | .elem n m name k, s =>
    let o := upd P F k s
    ⟨o.s, .elem n m name o.i, o.err⟩
  | .cond m b x t σ ctx k, s =>
    let b' := decide ((x.eval s.p.cells).txt ≠ "")
    if b' = b then
      let o := upd P F k s
      ⟨o.s, .cond m b x t σ ctx o.i, o.err⟩
    else
      let s1 := { s with w := kill (trI k id) s.cur s.w }
      if b' then
        let o := mk P F t σ m { s1 with p := { s.p with ctx := ctx } }
        ⟨{ o.s with p := { o.s.p with ctx := s.p.ctx } }, .cond m b' x t σ ctx o.i, o.err⟩
      else ⟨s1, .cond m b' x t σ ctx .nil, none⟩
  | .comp none cx k, s =>
    let o := upd P F k s
    ⟨o.s, .comp none cx o.i, o.err⟩
  | .comp (some c) cx k, s =>
    let o := under c.guest (upd P F k) s
    ⟨o.s, .comp (some c) cx o.i, o.err⟩

/-- Run the effects of a component whose signals were written since their last run, or that did not run yet. -/
def reactL : List (RX × Option (List Nat)) → PS → List (RX × Option (List Nat)) × PS
  | [], p => ([], p)
  | (x, seen) :: l, p =>
    if seen = some (vers p.cells x) then
      let q := reactL l p
      ((x, seen) :: q.1, q.2)
    else
      let q := reactL l { p with out := p.out ++ [(x.eval p.cells).log] }
      ((x, some (vers p.cells x)) :: q.1, q.2)

/-- **Run the user effects of an instance**, in tree order, those of a component after those of its descendants. -/
def react : Inst → PS → Inst × PS
  | .seq a b, p =>
    let q := react a p
    let r := react b q.2
    (.seq q.1 r.1, r.2)
  | .elem n m name k, p => let q := react k p; (.elem n m name q.1, q.2)
  | .cond m b x t σ ctx k, p => let q := react k p; (.cond m b x t σ ctx q.1, q.2)
  | .comp c cx k, p =>
    let q := react k p
    let r := reactL cx.effs q.2
    (.comp c { cx with effs := r.1 } q.1, r.2)
  | i, p => (i, p)

/-! ## Root instances -/

/-- A component: its renderer, null for a DOM component, its props, its script and its template. -/
structure Comp where
  g : Rd
  ps : List String
  sc : List Stmt
  k : Tpl
deriving DecidableEq, Repr

/-- The options of `mount` and of the constructors: the `target`, a node; the `anchor`; the props; the `context`, a `Map` object; and
    the `renderer`, which only `mount` has. -/
structure Opts where
  target : Nat
  anchor : Option Nat := none
  props : List (String × Val) := []
  context : Option Nat := none
  renderer : Option Rd := none
deriving DecidableEq, Repr

/-- A root instance: the renderer that it was mounted with; its content; its marker at the end of the target, if there was no
    anchor; the signals of its props; the listeners for its component events, with a tag and a type; and whether it is mounted. -/
structure Root where
  r : Rd
  i : Inst
  marker : Option Nat
  props : List (String × Nat)
  evs : List (String × String) := []
  live : Bool := true
deriving DecidableEq, Repr

/-- The root component as a component element whose props are the signals of the props object. -/
def Comp.tpl (C : Comp) : Tpl := .comp C.g C.sc (C.ps.map fun x => (x, .var x)) C.k

/-- The signals of the props, from the signal `n` on. -/
def Comp.cells (C : Comp) (n : Nat) : List (String × Nat) := C.ps.zipIdx n

/-- The state in which a root instance is created: a signal for each prop, and the root component context, with the `Map` of
    the `context` option, inside the component context that is current. -/
def rooted (C : Comp) (o : Opts) (p : PS) : PS :=
  { p with cells := p.cells ++ C.ps.map (fun x => ((o.props.lookup x).getD none, 0)), boxes := p.boxes ++ [o.context], ctx := p.boxes.length :: p.ctx }

/-- The content of a root instance, with the current renderer. -/
def create (P : Answers) (F : Refuses) (C : Comp) (o : Opts) (σ : Scope) (s : St) : Out :=
  match o.anchor with
  | some a => mk P F C.tpl σ a s
  | none => s.at F o.target fun s => mk P F C.tpl σ s.w.next { s with w := (s.w.new s.cur cm).app s.cur o.target s.w.next }

/-- **MountWithRenderer** (sec-custom-renderer-mount) with the renderer `r`, null for the DOM. When an exception is thrown, the
    content is destroyed and the exception goes on. -/
def mountW (P : Answers) (F : Refuses) (r : Rd) (C : Comp) (o : Opts) (s : St) : St × Except Err Root :=
  let n := s.p.cells.length
  let q := under r (create P F C o ((C.cells n).map fun x => (x.1, .cell x.2))) { s with p := rooted C o s.p }
  let s1 := { q.s with p := { q.s.p with ctx := s.p.ctx } }
  match q.err with
  | some e => ({ s1 with w := kill (trI q.i id) r s1.w }, .error e)
  | none => (s1, .ok { r := r, i := q.i, marker := if o.anchor.isSome then none else some s.w.next, props := C.cells n })

/-- **`mount`** (sec-mount): with the renderer of the `renderer` option, and with the DOM without the option. -/
def mount (P : Answers) (F : Refuses) (C : Comp) (o : Opts) (s : St) : St × Except Err Root := mountW P F (o.renderer.getD .dom) C o s

/-- **A flush**: the template effects, with the renderer of the root instance, then the user effects. -/
def flush (P : Answers) (F : Refuses) (s : St) (R : Root) : St × Root × Option Err :=
  if R.live then
    let o := under R.r (upd P F R.i) s
    match o.err with
    | some e => (o.s, { R with i := o.i }, some e)
    | none =>
      let q := react o.i o.s.p
      ({ o.s with p := q.2 }, { R with i := q.1 }, none)
  else (s, R, none)

/-- The constructor of a class component around a mount (sec-createclasscomponent): it flushes before it returns. -/
def classOf (P : Answers) (F : Refuses) (m : St × Except Err Root) : St × Except Err Root := match m with
  | (s, .error e) => (s, .error e)
  | (s, .ok R) => match flush P F s R with
    | (s, _, some e) => (s, .error e)
    | (s, R, none) => (s, .ok R)

/-- **`createClassComponent`** (sec-createclasscomponent): a mount without the `renderer` option. -/
def createClass (P : Answers) (F : Refuses) (C : Comp) (o : Opts) (s : St) : St × Except Err Root :=
  classOf P F (mount P F C { o with renderer := none } s)

/-- **`new Component(options)`** with `compatibility.componentApi` 4 (sec-custom-renderer-class-components): the reference makes
    the renderer of the component current while `createClassComponent` runs, whose mount uses the renderer that is current. This is
    MountWithRenderer with that renderer, whatever renderer is current at the call. -/
def newClass (P : Answers) (F : Refuses) (C : Comp) (o : Opts) (s : St) : St × Except Err Root :=
  classOf P F (mount P F C { o with renderer := some C.g } s)

/-- **The instance of a custom element** (sec-custom-elements): the element `el`, with a shadow root or not, and the data for
    the props. It is created in a microtask, where there is no component context, and without a flush. -/
def hostCE (P : Answers) (F : Refuses) (C : Comp) (shadow : Option Nat) (el : Nat) (data : List (String × Val)) (s : St) : St × Except Err Root :=
  let q := mount P F C { target := shadow.getD el, props := data } { s with p := { s.p with ctx := [] } }
  ({ q.1 with p := { q.1.p with ctx := s.p.ctx } }, q.2)

/-- What a caller does with a root instance: read an export, call one, give props new values (`$set`, or a write to the props
    object), add and remove a listener for component events (`$on`), flush, and destroy it (`$destroy`, `unmount`). -/
inductive Op where
  | read (n : String)
  | call (n : String)
  | set (kv : List (String × Val))
  | on (tag ty : String)
  | off (tag : String)
  | flush
  | destroy
deriving DecidableEq, Repr

/-- The exports of the root component. -/
def Root.exs (R : Root) : List (String × Mem) := match R.i with
  | .comp _ cx _ => cx.exs
  | _ => []

/-- Set props: those that the component has. -/
def setProps (ps : List (String × Nat)) : List (String × Val) → Cells → Cells
  | [], c => c
  | (k, v) :: l, c => setProps ps l (match ps.lookup k with
    | some n => write c n v
    | none => c)

def PS.say (p : PS) (l : List String) : PS := { p with out := p.out ++ l }

/-- Remove the content of a root instance and its marker. -/
def unmount (s : St) (R : Root) : St :=
  let w := kill (trI R.i id) R.r s.w
  { s with w := match R.marker with
    | some m => w.drop R.r [m]
    | none => w }

/-- One operation. What the caller sees goes to the console: results, calls of listeners, and exceptions. -/
def op (P : Answers) (F : Refuses) (s : St) (R : Root) : Op → St × Root × Option Err
  | .read n => match R.exs.lookup n with
    | some (.val v) => ({ s with p := s.p.say [n ++ " is " ++ v.log] }, R, none)
    | some _ => ({ s with p := s.p.say [n ++ " is a function"] }, R, none)
    | none => ({ s with p := s.p.say [n ++ " is undefined"] }, R, none)
  | .call n => match R.exs.lookup n with
    | some (.put m x) => ({ s with p := { s.p with cells := write s.p.cells m (x.eval s.p.cells) } }, R, none)
    | some (.get x) => ({ s with p := s.p.say [n ++ " gives " ++ (x.eval s.p.cells).log] }, R, none)
    | some (.fire ty x) =>
      ({ s with p := s.p.say ((R.evs.filter fun e => e.2 == ty).map fun e => e.1 ++ " got " ++ (x.eval s.p.cells).log) }, R, none)
    | _ => (s, R, none)
  | .set kv => ({ s with p := { s.p with cells := setProps R.props kv s.p.cells } }, R, none)
  | .on tag ty => (s, { R with evs := R.evs ++ [(tag, ty)] }, none)
  | .off tag => (s, { R with evs := R.evs.filter fun e => e.1 != tag }, none)
  | .flush => flush P F s R
  | .destroy => if R.live then (unmount s R, { R with live := false }, none) else (s, R, none)

/-- Operations, one after the other, until one throws. -/
def ops (P : Answers) (F : Refuses) : List Op → St → Root → St × Root × Option Err
  | [], s, R => (s, R, none)
  | x :: l, s, R => match op P F s R x with
    | (s, R, some e) => (s, R, some e)
    | (s, R, none) => ops P F l s R

end SvelteElements.Pkg22CustomRenderers09
