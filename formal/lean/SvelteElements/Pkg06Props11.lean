/-
  Annex D.12 (SvelteElements), package "06-props-11": `$host()` (sec-host-rune-runtime) in every
  instance of a program that uses components in all the ways that create an instance:

  * custom elements, whose wrapper creates and destroys the instance: the host `EHost` of
    `Pkg19CustomElements06.lean`, with all its operations;
  * `mount` and `hydrate` of the same component: `evalBody` of that file without the reserved
    entries, and the machine of `SvelteRender/Rows1016Machine.lean`;
  * a render on the server (`srv`);
  * child components in the template of any of them, at any depth and in branches created later.
    Their props are built from the attributes of the component element (`Arg`), which include
    spreads of the props objects of the parent instance.

  `$host()` has one definition for all of them (`hostOf`): it reads the host entry of the props
  record of the instance in which it is evaluated (sec-host-connected step 11). Nothing in the model
  says which instances are hosted; that follows from the records.

  A program (`World.run`) is a list of operations on any number of units (elements, applications,
  renders). `World.log` records every statement of a script, effect or teardown that ran, with the
  value of `$host()` at that moment; `U.now` is the value that any other code of the live instances
  (a template expression, an event handler, an exported function) gets in the current state.
  The theorems are in `Pkg06Props11Reqs.lean`. See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteElements.Pkg19CustomElements06

namespace SvelteElements.Pkg06Props11

open Lean.Grind
open SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteElements.Pkg19CustomElements03 SvelteElements.Pkg19CustomElements06
open SvelteRender.Comp (Path CMap Tmpl Stmt Ev)
open SvelteRender.Upd (MS MNode mountM setM flushM unmountM MReach Op)

variable {K W F V : Type}

/-! ## Props records and `$host()` -/

/-- A props record (sec-component-props-layers, sec-host-connected step 11): prop values and the
    entries that the wrapper of a custom element adds. -/
abbrev Rec (V : Type) := List (String × Entry V)

/-- `$host()` in the instance with the props record `r` (host.value, host.not-custom-element): its host
    entry, undefined (`none`) without one. A prop value is not a host entry, whatever its name. -/
def hostOf (r : Rec V) : Option Nat :=
  match getAttr "$$host" r with
  | some (.host e) => some e
  | _ => none

/-- The objects through which a component passes its props on (ce.lifecycle.reserved): the rest
    element of `$props()` next to the declared props `named` (an identifier has none), `$$props` and
    `$$restProps`. -/
inductive Obj where
  | rest (named : List String)
  | dollar
  | dollarRest (named : List String)
deriving Repr

/-- The names that the object hides. -/
def Obj.hides : Obj → List String
  | .rest ns => restHides ns
  | .dollar => dollarHides
  | .dollarRest ns => dollarRestHides ns

/-- An attribute of a component element (sec-instantiatecomponentelement):

  * `lit n v`: `n={v}` with a value of the program;
  * `pass n m`: `n={props.m}`, the prop `m` of the enclosing instance;
  * `spread o`: a spread of a props object of the enclosing instance. -/
inductive Arg (V : Type) where
  | lit (n : String) (v : V)
  | pass (n m : String)
  | spread (o : Obj)
deriving Repr

/-- One attribute of a component element, added to the props record `r` of the child
    (sec-component-props-layers: a later one replaces an earlier one of the same name). `up` is the
    record of the enclosing instance and `u` undefined. -/
def addArg (u : HV V) (up : Rec V) (r : Rec V) : Arg V → Rec V
  | .lit n v => setAttr n (.val (.js v)) r
  | .pass n m => setAttr n ((seeGet reserved up m).getD (.val u)) r
  | .spread o => (up.filter fun p => !o.hides.contains p.1).foldl (fun r p => setAttr p.1 p.2 r) r

/-- The props record of a child component (sec-instantiatecomponentelement). -/
def build (u : HV V) (up : Rec V) (args : List (Arg V)) : Rec V := args.foldl (addArg u up) []

/-! ## Components -/

/-- A template as in `SvelteRender/ComponentsTree.lean` (`Tmpl`), with the attributes of the component
    elements: a component element, or a branch slot (an `{#if}` block or a dynamic component). -/
inductive HT (K W V : Type) where
  | comp (args : List (Arg V)) (script : List (Stmt K W)) (body : List (HT K W V))
  | slot (s : Nat) (alts : List (HT K W V))

mutual
/-- The template without the attributes: what the machine of the effects runs. -/
def erase : HT K W V → Tmpl K W
  | .comp _ S b => .comp S (eraseL b)
  | .slot s alts => .slot s (eraseL alts)

/-- `erase` of the nodes of a fragment. -/
def eraseL : List (HT K W V) → List (Tmpl K W)
  | [] => []
  | t :: ts => erase t :: eraseL ts
end

/-- The current record when a node of the template of an instance with the record `up` is entered: for
    a component element the record of the new instance, for a slot still that of the enclosing one. -/
def enter (u : HV V) (up : Rec V) : HT K W V → Rec V
  | .comp args _ _ => build u up args
  | .slot .. => up

/-- The nodes below a node, by position (sec-annex-d-render-components: a path extends by the position
    in the fragment, or by the key of the branch). -/
def kidsOf : HT K W V → List (HT K W V)
  | .comp _ _ b => b
  | .slot _ alts => alts

/-- Whether the node is a component element. -/
def isComp : HT K W V → Bool
  | .comp .. => true
  | .slot .. => false

/-- The props record of the instance at a path below the node `t`, where `cur` is the current record at
    `t` (`enter`); none if there is no component at the path. -/
def recAt (u : HV V) : HT K W V → Rec V → Path → Option (Rec V)
  | t, cur, [] => if isComp t then some cur else none
  | t, cur, i :: c =>
    match (kidsOf t)[i]? with
    | some t' => recAt u t' (enter u cur t') c
    | none => none

mutual
/-- `$host()` in every live instance below the node `t` at `p`, in document order; `bk` gives the key of
    the branch that a slot shows. -/
def walk (u : HV V) (bk : Path → Nat → Option Nat) (cur : Rec V) (p : Path) :
    HT K W V → List (Path × Option Nat)
  | .comp _ _ b => (p, hostOf cur) :: walkL u bk cur p 0 b
  | .slot s alts => walkSel u bk cur p (bk p s) 0 alts

/-- `walk` of the nodes of a fragment, from position `i`. -/
def walkL (u : HV V) (bk : Path → Nat → Option Nat) (cur : Rec V) (p : Path) (i : Nat) :
    List (HT K W V) → List (Path × Option Nat)
  | [] => []
  | t :: ts => walk u bk (enter u cur t) (p ++ [i]) t ++ walkL u bk cur p (i + 1) ts

/-- `walk` of the alternative that the key selects. -/
def walkSel (u : HV V) (bk : Path → Nat → Option Nat) (cur : Rec V) (p : Path) (key : Option Nat) (i : Nat) :
    List (HT K W V) → List (Path × Option Nat)
  | [] => []
  | t :: ts =>
    if key = some i then walk u bk (enter u cur t) (p ++ [i]) t else walkSel u bk cur p key (i + 1) ts
end

mutual
/-- The key of the branch of the block effect at `p` (sec-updatebranchslot, [[Branches]]). -/
def bkeyN (p : Path) : MNode K W → Option Nat
  | .user .. => none
  | .block _ c _ _ _ _ bkey kids => if c = p then bkey else bkeyL p kids

/-- `bkeyN` of the children. -/
def bkeyL (p : Path) : List (MNode K W) → Option Nat
  | [] => none
  | n :: ns => (bkeyN p n).or (bkeyL p ns)
end

/-! ## The server -/

/-- The statements of an instance script in a server render, numbered from `r` (sec-effect-server,
    sec-onmount, lifecycle.ondestroy.server): what runs at once, and the `onDestroy` callbacks.
    Effects and `onMount` callbacks do not run. The values that context functions return are not of
    interest here; their statements are recorded as `init`. -/
def srvScript (c : Path) : Nat → List (Stmt K W) → List (Ev K W) × List (Ev K W)
  | _, [] => ([], [])
  | r, s :: ss =>
    let y := srvScript c (r + 1) ss
    match s with
    | .log | .get _ | .has _ | .all => (.init c r :: y.1, y.2)
    | .onDestroy => (y.1, .teardown c r :: y.2)
    | .set .. | .pre | .onMount _ | .effect _ => y

mutual
/-- A server render of a node: what runs during the render, and the `onDestroy` callbacks, those of
    descendants before those of their ancestors (lifecycle.ondestroy.server). -/
def srv (σ : Nat → Option Nat) (p : Path) : Tmpl K W → List (Ev K W) × List (Ev K W)
  | .comp S b =>
    let x := srvScript p 0 S
    let y := srvL σ p 0 b
    (x.1 ++ y.1, y.2 ++ x.2)
  | .slot s alts => srvSel σ p (σ s) 0 alts

/-- `srv` of the nodes of a fragment, from position `i`. -/
def srvL (σ : Nat → Option Nat) (p : Path) (i : Nat) : List (Tmpl K W) → List (Ev K W) × List (Ev K W)
  | [] => ([], [])
  | t :: ts =>
    let x := srv σ (p ++ [i]) t
    let y := srvL σ p (i + 1) ts
    (x.1 ++ y.1, x.2 ++ y.2)

/-- `srv` of the alternative that the key selects. -/
def srvSel (σ : Nat → Option Nat) (p : Path) (key : Option Nat) (i : Nat) :
    List (Tmpl K W) → List (Ev K W) × List (Ev K W)
  | [] => ([], [])
  | t :: ts => if key = some i then srv σ (p ++ [i]) t else srvSel σ p key (i + 1) ts
end

/-! ## Units -/

/-- A component compiled as a custom element: its instance script and the nodes of its template with
    the attributes of the component elements; the other parts are those of `Hosted`, whose `life` is
    not used. -/
structure Cls (K W F V : Type) where
  C : Hosted K W F V
  script : List (Stmt K W)
  body : List (HT K W V)

/-- The component as the root of a tree of instances. It has no attributes: whoever creates the
    instance gives its record. -/
def Cls.tree (c : Cls K W F V) : HT K W V := .comp [] c.script c.body

/-- The component as the wrapper of its class creates it. -/
def Cls.hosted (c : Cls K W F V) : Hosted K W F V := { c.C with life := erase c.tree }

/-- What a hydration finds in the target (sec-hydrate steps 2 to 5): a server output that fits; none; or
    one that does not fit, which is detected (where is implementation-defined) when `n` statements of
    the scripts have run. -/
inductive Dom where
  | fits
  | none
  | mismatch (n : Nat)
deriving DecidableEq, Repr

/-- The function that creates an application (sec-mount, sec-hydrate). For `hydrate`: what is in the
    target, the option `recover`, and whether an exception that the component throws is a Svelte
    runtime error (step 6). -/
inductive How where
  | mount
  | hydrate (dom : Dom) (recover svelteErr : Bool)
deriving DecidableEq, Repr

/-- A root of instances:

  * `hosted`: the element `el` of the class of a component, in a template with the contexts `outer`
    (sec-custom-element-lifecycle);
  * `app`: an application of `mount` or `hydrate` with the prop values `props`: the events of the
    creations that failed (`hist`), and the instance, none if the call threw;
  * `server`: a finished server render with the prop values `props`. -/
inductive U (K W F V : Type) where
  | hosted (c : Cls K W F V) (el : Nat) (outer : List (Option (CMap K W))) (x : EHost K W F V)
  | app (how : How) (c : Cls K W F V) (props : List (String × V)) (hist : List (Ev K W))
      (ms : Option (MS K W))
  | server (c : Cls K W F V) (props : List (String × V))

/-- The props record that a program gives to `mount`, `hydrate` or `render` (sec-mount): the values. -/
def given (props : List (String × V)) : Rec V := props.map fun p => (p.1, .val (.js p.2))

/-- What the server ran for a render. -/
def srvLog (c : Cls K W F V) : List (Ev K W) :=
  let x := srv c.C.keys0 [] (erase c.tree)
  x.1 ++ x.2

/-- Everything that the scripts, effects and teardowns of a unit did so far. -/
def U.events : U K W F V → List (Ev K W)
  | .hosted _ _ _ x => x.events
  | .app _ _ _ hist ms => hist ++ (ms.map (·.log)).getD []
  | .server c _ => srvLog c

/-- `$host()` in every live instance of a unit, in document order: what a template expression, an event
    handler or any other later code of the instance gets (host.value: at any time). For a server
    render, what the template expressions got. -/
def U.now (u : HV V) : U K W F V → List (Path × Option Nat)
  | .hosted c _ _ x =>
    match x.live with
    | some l => match l.ms.root with
      | some (_, ks) => walk u (fun p _ => bkeyL p ks) x.record [] c.tree
      | none => []
    | none => []
  | .app _ c props _ ms =>
    match ms.bind (·.root) with
    | some (_, ks) => walk u (fun p _ => bkeyL p ks) (given props) [] c.tree
    | none => []
  | .server c props => walk u (fun _ s => c.C.keys0 s) (given props) [] c.tree

/-! ## The log -/

/-- When a statement ran: in the instance script (or a `pre` effect, during the creation), in the
    callback of an effect or of `onMount`, or in a teardown or `onDestroy` callback. -/
inductive Phase where
  | script
  | effect
  | teardown
deriving DecidableEq, Repr

/-- The phase of an event; the removal of nodes runs no code of a component. -/
def phaseOf : Ev K W → Option Phase
  | .init .. | .got .. | .had .. | .keys .. => some .script
  | .run .. => some .effect
  | .teardown .. => some .teardown
  | .removed _ => none

/-- An evaluation of `$host()` by the statement `stmt` of the instance at `path` of the unit `unit`.
    `host` is what it gave: `some none` is undefined, and `none` would mean that there is no such
    instance (it never occurs, `log_spec`). -/
structure Entry' where
  unit : Nat
  path : Path
  stmt : Nat
  phase : Phase
  host : Option (Option Nat)
deriving DecidableEq, Repr

/-- The evaluations of `$host()` by the statements that logged `evs` in the unit `k` with the root
    component `t` and the root record `r`. -/
def annot (u : HV V) (k : Nat) (t : HT K W V) (r : Rec V) (evs : List (Ev K W)) : List Entry' :=
  evs.filterMap fun e => (phaseOf e).map fun ph =>
    ⟨k, e.pos.1, e.pos.2, ph, (recAt u t r e.pos.1).map hostOf⟩

/-- The props record of the instance whose code runs in the step of a host from `x` to `y`: that of its
    instance; the one before, when the step destroyed it; and when a creation threw, the one that
    `mount` got (sec-host-connected steps 7 to 13). -/
def during (C : Hosted K W F V) (x y : EHost K W F V) : Rec V :=
  if y.p.h.inst.isSome then y.record
  else if x.p.h.inst.isSome then x.record
  else recordOf y.p.h.data (hostedOpts x (slotsStep C x).1 y.p.h.data : MountOpts K W V).res

/-! ## Programs -/

/-- The units of a program and every evaluation of `$host()` in a script, effect or teardown. -/
structure World (K W F V : Type) where
  units : List (U K W F V)
  log : List Entry'

/-- The start of a program. -/
def World.empty : World K W F V := ⟨[], []⟩

/-- An operation of a program: a new element of a class, `mount` or `hydrate`, a render on the server,
    an operation on an element (`EOp`: attributes, props, connection, a single microtask, `flushSync()`,
    writes to the state of its component), and a write, a flush or `unmount` of an application. -/
inductive WOp (K W F V : Type) where
  | element (c : Cls K W F V) (el : Nat) (outer : List (Option (CMap K W)))
  | app (how : How) (c : Cls K W F V) (props : List (String × V))
  | server (c : Cls K W F V) (props : List (String × V))
  | host (k : Nat) (op : EOp V)
  | appOp (k : Nat) (op : Op)

section run
variable [DecidableEq K] [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- The options of a call of `mount` or `hydrate` by a program (sec-mount): the props, and no reserved
    entry. -/
def appOpts (props : List (String × V)) : MountOpts K W V :=
  { target := .element, data := props.map fun p => (p.1, .js p.2), res := [], context := none, intro := true }

/-- The attempt `n` to create an application: its events, if it threw, or the machine. -/
def attempt (C : Hosted K W F V) (O : Oracle V) (props : List (String × V)) (n : Nat) :
    List (Ev K W) × Option (MS K W) :=
  match evalBody C O [] (appOpts props) n with
  | .error (evs, _) => (evs, none)
  | .ok (ms, _) => ([], some ms)

/-- The creation of an application (sec-mount, sec-hydrate): the events of the attempts that failed, and
    the machine of the instance, none if the call throws. A hydration that fails is followed by a
    `mount` (steps 6 to 9), but for a Svelte runtime error, and with `recover: false`. -/
def makeApp (C : Hosted K W F V) (O : Oracle V) (props : List (String × V)) :
    How → List (Ev K W) × Option (MS K W)
  | .mount => attempt C O props 0
  | .hydrate dom recover svelteErr =>
    let again (evs : List (Ev K W)) (n : Nat) : List (Ev K W) × Option (MS K W) :=
      if recover then (evs ++ (attempt C O props n).1, (attempt C O props n).2) else (evs, none)
    match dom, attempt C O props 0 with
    | .none, _ => again [] 0
    | .fits, (evs, none) => if svelteErr then (evs, none) else again evs 1
    | .fits, (_, some ms) => ([], some ms)
    | .mismatch n, (evs, ms) => again ((evs ++ (ms.map (·.log)).getD []).take n) 1

/-- Run an operation. The program catches an exception of `mount` or `hydrate`; one that another
    operation throws ends it. -/
def World.step (O : Oracle V) (w : World K W F V) : WOp K W F V → Except (HV V) (World K W F V)
  | .element c el outer =>
    pure { w with units := w.units ++ [.hosted c el outer (EHost.new el c.hosted.shadow outer)] }
  | .app how c props =>
    let u : U K W F V := .app how c props (makeApp c.hosted O props how).1 (makeApp c.hosted O props how).2
    pure { units := w.units ++ [u],
           log := w.log ++ annot (liftO O).undefined w.units.length c.tree (given props) u.events }
  | .server c props => pure
      { units := w.units ++ [.server c props],
        log := w.log ++ annot (liftO O).undefined w.units.length c.tree (given props) (srvLog c) }
  | .host k op =>
    match w.units[k]? with
    | some (.hosted c el outer x) => do
      let y ← stepE c.hosted O x op
      pure { units := w.units.set k (.hosted c el outer y),
             log := w.log ++ annot (liftO O).undefined k c.tree (during c.hosted x y)
               (y.events.drop x.events.length) }
    | _ => pure w
  | .appOp k op =>
    match w.units[k]? with
    | some (.app how c props hist (some ms)) =>
      let ms' := op.run ms
      pure { units := w.units.set k (.app how c props hist (some ms')),
             log := w.log ++ annot (liftO O).undefined k c.tree (given props) (ms'.log.drop ms.log.length) }
    | _ => pure w

/-- Run a program. -/
def World.run (O : Oracle V) : World K W F V → List (WOp K W F V) → Except (HV V) (World K W F V)
  | w, [] => pure w
  | w, op :: ops => do
    let w' ← w.step O op
    World.run O w' ops

/-- The states that programs reach. -/
def Runs (O : Oracle V) (w : World K W F V) : Prop := ∃ ops, World.run O .empty ops = .ok w

end run

end SvelteElements.Pkg06Props11
