/-
  Annex D.6 (SvelteRender), work package 16-special-elements-04: `svelte:window`, `svelte:document` and
  `svelte:body` of component instances, from their instantiation to the destruction of the instance
  (sec-svelte-window-client, sec-svelte-document-client, sec-svelte-body-client).

  `World` is a page of `SvelteRender/Pkg12Events02.lean` (a document with listeners, event delegation and
  the event attributes of elements) together with component instances that contain these elements:

  * `mount` is InstantiateWindowElement (sec-instantiatewindowelement, sec-instantiatedocumentelement,
    sec-instantiatebodyelement) for the elements of a new instance, with the target as a parameter
    (`Host.node`): the event attributes are attached with AttachEventAttribute (`pstep`, `POp.special`);
    `use:` directives, attach tags and `bind:this` create effects with the target as their node;
  * `flush` runs these effects: ApplyAction (sec-applyaction), ApplyAttachment (sec-applyattachment) and
    BindThis (sec-bindthis);
  * `destroy` removes the listeners of an instance (step 5 of InstantiateWindowElement), one by one, each
    from its target with its type and its phase, and runs the teardowns of the effects (sec-destroyeffect);
  * `set` changes a variable, `page` is any other operation on the page, by user code or by the runtime for
    other elements, and `body` gives the document another body element.

  `World.fire` dispatches an event with `ES.fire` (`SvelteRender/Pkg12Events03Reqs.lean`), the dispatch of
  the DOM with DispatchDelegated.

  Two instances can have the same event attribute, so a listener is identified by a number, its cell: the
  function L that AddManagedListener creates (sec-addmanagedlistener step 1) is another one for each event
  attribute that is instantiated. JavaScript is not formalized: functions are values of an arbitrary type
  `U`; the cleanup that an action or attachment returns is a parameter. See
  spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg12Events03Reqs

namespace SvelteRender.Pkg16SpecialElements04

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02 SvelteRender.Pkg12Events03

variable {U : Type}

/-! ## Values and expressions -/

/-- The JavaScript values of the model: undefined, null, a Boolean, a String, a function of user code, or a
    node (the Window, the document or an element). -/
inductive JS (U : Type) where
  | undef
  | null
  | bool (b : Bool)
  | str (s : String)
  | fn (u : U)
  | node (n : Nat)
  deriving DecidableEq

/-- The value as `Pkg12Events03` reads the value of a handler expression (sec-createhandlerfunction step 5):
    a node is, like `true`, neither nullish nor callable. -/
def JS.toAV : JS U → AV U
  | .undef => .undef
  | .null => .null
  | .bool b => .bool b
  | .str s => .str s
  | .fn u => .fn u
  | .node _ => .bool true

/-- ToBoolean (ECMA-262). -/
def JS.truthy : JS U → Bool
  | .undef | .null => false
  | .bool b => b
  | .str s => s != ""
  | .fn _ | .node _ => true

/-- The value of an expression, a function expression or a variable by its number
    (sec-createhandlerfunction, sec-attach-tag-runtime). -/
def evalJ (vals : Nat → JS U) : HExpr U → JS U
  | .func u => .fn u
  | .expr x => vals x

/-! ## The elements -/

/-- The three special elements that stand for an object of the page (sec-svelte-window, sec-svelte-document,
    sec-svelte-body). -/
inductive Host where
  | window
  | document
  | body
  deriving DecidableEq, Repr

/-- The target of the element (sec-instantiatewindowelement step 1, sec-instantiatedocumentelement,
    sec-instantiatebodyelement): the Window is the node 1 and the document the node 0 of the page;
    `body` is the value of `document.body` now. -/
def Host.node (body : Nat) : Host → Nat
  | .window => 1
  | .document => 0
  | .body => body

/-- The value of a `class:` or `style:` directive: an expression, or a call of a function of user code, whose
    evaluation could be observed (svelte-window.class-directive-ignored). -/
inductive DirVal (U : Type) where
  | value (e : HExpr U)
  | call (u : U)

/-- An item of the start tag of such an element, in source order: an event attribute, a `use:` directive
    (the variable of the action, and that of its parameter), an attach tag, `bind:this`, or a `class:` or
    `style:` directive with its value (svelte-window.class-directive-ignored). -/
inductive SpItem (U : Type) where
  | event (name : String) (e : HExpr U)
  | action (a : Nat) (arg : Option Nat)
  | attach (e : HExpr U)
  | bindThis (x : Nat)
  | classDir (name : String) (v : DirVal U)
  | styleDir (name : String) (v : DirVal U)

/-- The event attributes among the items, in source order (IsEventAttribute, sec-iseventattribute). -/
def eventsOf (items : List (SpItem U)) : List (String × HExpr U) :=
  items.filterMap fun
    | .event n e => if startsWithOn n then some (n, e) else none
    | _ => none

/-- What an item applies as an effect (sec-instantiatewindowelement steps 3 and 4). -/
inductive Dir (U : Type) where
  | action (a : Nat) (arg : Option Nat)
  | attach (e : HExpr U)
  | bindThis (x : Nat)

/-- The `use:` directives, attach tags and `bind:this` directives among the items, in source order. -/
def dirsOf (items : List (SpItem U)) : List (Dir U) :=
  items.filterMap fun
    | .action a arg => some (.action a arg)
    | .attach e => some (.attach e)
    | .bindThis x => some (.bindThis x)
    | _ => none

/-! ## Instances -/

/-- A listener that an instance has added: its target, the name of the event attribute, and its cell. -/
structure Handler where
  node : Nat
  name : String
  cell : Nat
  deriving DecidableEq, Repr

/-- The effect of a directive on the node `node`. For an action and `bind:this`, `ran` tells whether the
    effect has run. For an attachment, `last` is the value of the expression at the last run of the block
    effect, and `pending` tells whether the effect that calls it still has to run (sec-applyattachment).
    `cleanup` is the function that the teardown calls. -/
structure DirEff (U : Type) where
  node : Nat
  dir : Dir U
  ran : Bool := false
  last : JS U := .undef
  pending : Bool := false
  cleanup : Option U := none

/-- A component instance: the listeners and the effects of its special elements. A destroyed instance has
    none. -/
structure Inst (U : Type) where
  handlers : List Handler := []
  effs : List (DirEff U) := []

/-- An observable call that an effect of a directive makes: an action or attachment with its arguments, or
    a cleanup function (the `destroy` method of an action, or the function that an attachment returned). -/
inductive LogEv (U : Type) where
  | called (u : U) (args : List (JS U))
  | cleaned (u : U)
  deriving DecidableEq

/-- The calls of the effects, each with its instance and the number of its effect in the instance. -/
abbrev Log (U : Type) := List ((Nat × Nat) × LogEv U)

/-- The state. `cells`: the handler expression of each listener, for the cells below `next`; `vals`: the
    values of the variables; `body`: `document.body`. -/
structure World (U : Type) where
  page : Page U
  cells : Nat → HExpr U
  next : Nat
  vals : Nat → JS U
  body : Nat
  insts : List (Inst U)
  log : Log U

/-- The state before any operation. -/
def World.init : World U := ⟨Page.init, fun _ => .expr 0, 0, fun _ => .undef, 0, [], []⟩

/-! ## Instantiation -/

/-- One operation on the page that attaches a handler expression, given as a new cell. -/
def World.withCell (W : World U) (e : HExpr U) (o : HExpr U → POp U) : World U :=
  { W with
    page := pstep W.page (o (.expr W.next))
    cells := fun k => if k = W.next then e else W.cells k
    next := W.next + 1 }

/-- Step 2 of InstantiateWindowElement (sec-instantiatewindowelement) for the target `y`: a managed listener
    for each event attribute, in source order. Returns the listeners added too. -/
def addEvents (y : Nat) : List (String × HExpr U) → World U → World U × List Handler
  | [], W => (W, [])
  | (n, e) :: es, W =>
    let r := addEvents y es (W.withCell e (.special y n))
    (r.1, ⟨y, n, W.next⟩ :: r.2)

/-- InstantiateWindowElement (sec-instantiatewindowelement) for the elements of an instance, in template
    order: the listeners, and the effects of the directives, with the target as their node. -/
def addHosts : List (Host × List (SpItem U)) → World U → World U × Inst U
  | [], W => (W, {})
  | (t, items) :: els, W =>
    let y := t.node W.body
    let r := addEvents y (eventsOf items) W
    let s := addHosts els r.1
    (s.1, ⟨r.2 ++ s.2.handlers, (dirsOf items).map (⟨y, ·, false, .undef, false, none⟩) ++ s.2.effs⟩)

/-- Instantiates a component whose root fragment has these special elements. -/
def World.mount (W : World U) (els : List (Host × List (SpItem U))) : World U :=
  let r := addHosts els W
  { r.1 with insts := r.1.insts ++ [r.2] }

/-! ## Effects -/

section

variable (ret : U → List (JS U) → Option U)

/-- What one effect does in a state of the variables: its new state, the new variables, and the calls. -/
abbrev EffStep (U : Type) := (Nat → JS U) → DirEff U → DirEff U × (Nat → JS U) × List (LogEv U)

/-- Performs a step for the effects `es` of the instance `i`, from the number `j`, in order. -/
def travE (f : EffStep U) (i : Nat) : Nat → List (DirEff U) → (Nat → JS U) →
    List (DirEff U) × (Nat → JS U) × Log U
  | _, [], v => ([], v, [])
  | j, e :: es, v =>
    let r := f v e
    let s := travE f i (j + 1) es r.2.1
    (r.1 :: s.1, s.2.1, r.2.2.map (((i, j), ·)) ++ s.2.2)

/-- Performs a step for the effects of all instances, from the number `i`, in order. -/
def travI (f : EffStep U) : Nat → List (Inst U) → (Nat → JS U) → List (Inst U) × (Nat → JS U) × Log U
  | _, [], v => ([], v, [])
  | i, I :: Is, v =>
    let r := travE f i 0 I.effs v
    let s := travI f (i + 1) Is r.2.1
    ({ I with effs := r.1 } :: s.1, s.2.1, r.2.2 ++ s.2.2)

/-- The block effect of an attachment (sec-applyattachment): when the value of the expression is not the
    one before, the old effect is destroyed, which calls its cleanup function, and a truthy value gets a new
    effect. The other effects have no block effect. -/
def blockStep [DecidableEq U] : EffStep U := fun v e => match e.dir with
  | .attach f =>
    if evalJ v f = e.last then (e, v, [])
    else ({ e with last := evalJ v f, pending := (evalJ v f).truthy, cleanup := none }, v,
      e.cleanup.toList.map .cleaned)
  | _ => (e, v, [])

/-- Assigns a variable. -/
def assign (v : Nat → JS U) (x : Nat) (a : JS U) : Nat → JS U := fun z => if z = x then a else v z

/-- The user effect of a directive (sec-applyaction, sec-applyattachment, sec-bindthis), when it has not run
    yet: the action is called with the node and the value of its parameter, the attachment with the node,
    each when it is a function; `bind:this` assigns the node to its expression. `ret` gives the cleanup
    function that the call returns. (A truthy value that is not a function throws a TypeError, which is not
    modelled: nothing is called.) -/
def userStep : EffStep U := fun v e => match e.dir with
  | .action a arg =>
    if e.ran then (e, v, []) else match v a with
    | .fn u =>
      let args := .node e.node :: arg.toList.map v
      ({ e with ran := true, cleanup := ret u args }, v, [.called u args])
    | _ => ({ e with ran := true }, v, [])
  | .attach _ =>
    if !e.pending then (e, v, []) else match e.last with
    | .fn u => ({ e with pending := false, cleanup := ret u [.node e.node] }, v, [.called u [.node e.node]])
    | _ => ({ e with pending := false }, v, [])
  | .bindThis x => if e.ran then (e, v, []) else ({ e with ran := true }, assign v x (.node e.node), [])

/-- The teardown of the effect of a directive (sec-applyaction, sec-applyattachment, sec-bindthis): the
    cleanup function is called; `bind:this` assigns null when its expression still has the node. -/
def teardownStep [DecidableEq U] : EffStep U := fun v e =>
  ({ e with cleanup := none },
    match e.dir with
    | .bindThis x => if e.ran = true ∧ v x = .node e.node then assign v x .null else v
    | _ => v,
    e.cleanup.toList.map .cleaned)

/-- A flush (sec-flushsync): the block effects, then the user effects. -/
def World.flush [DecidableEq U] (W : World U) : World U :=
  let r := travI blockStep 0 W.insts W.vals
  let s := travI (userStep ret) 0 r.1 r.2.1
  { W with insts := s.1, vals := s.2.1, log := W.log ++ (r.2.2 ++ s.2.2) }

/-! ## Destruction -/

/-- The handler function is that of the cell `k` of a special element. -/
def isCellH (k : Nat) (g : H U) : Bool := match g.src, g.fn with
  | .special _ _, .reread m => m == k
  | _, _ => false

/-- The listener is the one that `removeEventListener` with the type `t`, the function of the cell `k` and
    the phase `c` removes. -/
def isLis (t : String) (c : Bool) (k : Nat) : Lis (H U) → Bool
  | .managed u d g => u == t && d == c && isCellH k g
  | _ => false

/-- Step 5 of InstantiateWindowElement (sec-instantiatewindowelement) for one listener:
    `removeEventListener` on the target with the type and the phase of the event attribute
    (sec-addmanagedlistener step 3). -/
def removeHandler (D : Page U) (h : Handler) : Page U :=
  let t := eventAttributeTarget h.name
  if h.node < D.doc.size then
    { D with
      doc := D.doc.upd h.node fun n =>
        { n with listeners := n.listeners.filter (fun l => !isLis t.type t.capture h.cell l) }
      ls := updLs D.ls h.node (·.filter (fun l => !isLis t.type t.capture h.cell l.lis)) }
  else D

/-- Destroys the instance `i` (sec-destroyeffect): its listeners are removed and its effects torn down. -/
def World.destroy [DecidableEq U] (W : World U) (i : Nat) : World U := match W.insts[i]? with
  | some I =>
    let r := travE teardownStep i 0 I.effs W.vals
    { W with
      page := I.handlers.foldl removeHandler W.page
      insts := W.insts.set i {}
      vals := r.2.1
      log := W.log ++ r.2.2 }
  | none => W

/-! ## Operations -/

/-- One operation (see the head of this file). -/
inductive Op (U : Type) where
  | page (o : POp U)
  | body (x : Nat)
  | set (x : Nat) (v : JS U)
  | mount (els : List (Host × List (SpItem U)))
  | flush
  | destroy (i : Nat)

/-- Performs one operation. An operation of the page that attaches an event attribute to a regular element
    gets a new cell for its handler expression; the listeners of special elements are added by `mount`
    only. -/
def step [DecidableEq U] (W : World U) : Op U → World U
  | .page o => match o with
    | .special .. => W
    | .attr x n e => W.withCell e (.attr x n)
    | o => { W with page := pstep W.page o }
  | .body x => if 2 ≤ x ∧ x < W.page.doc.size then { W with body := x } else W
  | .set x v => { W with vals := assign W.vals x v }
  | .mount els => W.mount els
  | .flush => W.flush ret
  | .destroy i => W.destroy i

/-- A sequence of operations. -/
def steps [DecidableEq U] (W : World U) (os : List (Op U)) : World U := os.foldl (step ret) W

/-- The states that operations produce. -/
def Reach [DecidableEq U] (W : World U) : Prop := ∃ os, W = steps ret World.init os

end

/-! ## Events -/

/-- The value of the handler expression of a cell now. -/
def World.value (W : World U) (k : Nat) : JS U := evalJ W.vals (W.cells k)

/-- The page of `Pkg12Events03` with the values that the handler expressions have now. -/
def World.es (W : World U) : ES U := ⟨W.page, fun k => (W.value k).toAV, fun _ => none⟩

/-- The dispatch of an event (sec-event-delegation, `ES.fire`). -/
def World.fire (W : World U) (ev : Ev U) : XSt U := W.es.fire ev

/-- The calls of handler functions of the dispatch, in order (`ES.log`). -/
def World.hlog (W : World U) (ev : Ev U) : List (Call (H U)) := W.es.log ev

/-- The calls of functions of user code that the listener of the cell `k` makes in the dispatch, in order. By
    `fire_calls`, they are calls of `World.fire`. -/
def World.callsOf (W : World U) (ev : Ev U) (k : Nat) : List (Key U) :=
  (sel (isCellH k) (W.hlog ev)).filterMap
    (view (W.page.env (W.es.fns ev.fx) ev.top ev.type ev.composed ev.cancelable ev.target))

/-- The calls that the effect `j` of the instance `i` has made, in order. -/
def World.trace (W : World U) (i j : Nat) : List (LogEv U) :=
  W.log.filterMap fun p => if p.1 = (i, j) then some p.2 else none

end SvelteRender.Pkg16SpecialElements04
