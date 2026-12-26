/-
  Annex D.6 (SvelteRender), work package 12-events-06: functions passed to components as
  `on`-prefixed props, and the events of the elements that the components render
  (sec-event-callback-props; event.component.no-listener, event.component.prop), as the subcommand
  `component-events` of `svelte-model`.

  A program is a list of components. A component destructures some props (`declared`) and may take
  the others as rest props; its template has elements with event attributes and `{...rest}`,
  component elements with attributes, texts, and if blocks on flags of a module. A handler records a
  label, calls a prop, passes a prop to other code that calls it, or flips a flag. `run` renders the
  program, dispatches a list of events on elements, and renders again after each event.

  The names of listeners are read with EventAttributeTarget (`eventAttributeTarget`,
  Pkg12Events02.lean). An event calls the capture handlers of its path from the outside to the
  target and then the other handlers from the target to the outside (Pkg12Events03 and 04 have the
  model of delegation, stopping and disabled elements, on which nothing here depends).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg12Events02
import SvelteCore.Command

namespace SvelteRender.Pkg12Events06

open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn)

/-! ## Programs -/

/-- What a handler or a function passed as a prop does. -/
inductive Act where
  /-- records the label `l`: the function that contains it was called -/
  | log (l : String)
  /-- calls the prop `p` of the component, if it is a function -/
  | call (p : String)
  /-- passes the prop `p` to a function of a module, which calls it -/
  | pass (p : String)
  /-- flips the flag `g` of a module -/
  | toggle (g : Nat)
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

/-- The value of an attribute: a text, an arrow function, or a prop of the component. -/
inductive Src where
  | text (s : String)
  | fn (acts : List Act)
  | prop (p : String)
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

/-- An attribute of an element: `name={src}`, or the spread attribute `{...rest}`. -/
inductive Attr where
  | attr (name : String) (src : Src)
  | rest
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

/-- A template node: an element with an identity, a component element with attributes, the text
    `{String(typeof p === "function" ? "function" : p)}`, and an if block on a flag. -/
inductive Tpl where
  | el (id : String) (attrs : List Attr) (kids : List Tpl)
  | comp (name : String) (props : List (String × Src))
  | show (p : String)
  | ifb (g : Nat) (yes no : List Tpl)
deriving Repr, Lean.ToJson, Lean.FromJson

/-- A component: the props that it destructures from `$props()`, and its template. -/
structure Def where
  declared : List String
  body : List Tpl
deriving Repr, Lean.ToJson, Lean.FromJson

/-- A program: the components by name. -/
abbrev Program := List (String × Def)

/-! ## Values -/

/-- What a call of a function does: it records labels and flips flags. -/
inductive Ev where
  | log (l : String)
  | toggle (g : Nat)
deriving Repr, DecidableEq

/-- The value of a prop. A function is what a call of it does: its body reads the props of the
    component instance that created it, which are the same as long as the instance exists. -/
inductive Value where
  | undef
  | text (s : String)
  | fn (evs : List Ev)
deriving Repr, DecidableEq

/-- The props of a component instance, by name. -/
abbrev Env := List (String × Value)

/-- The value of the prop `p` in a component that destructures `ds`. -/
def readProp (ds : List String) (env : Env) (p : String) : Value :=
  if ds.contains p then (env.lookup p).getD .undef else .undef

/-- What a call of a value does: nothing if it is not a function (the handlers of the programs test
    this, and a listener is only added for a function). -/
def callValue : Value → List Ev
  | .fn evs => evs
  | _ => []

/-- What the statements of a function do. -/
def runActs (ds : List String) (env : Env) (acts : List Act) : List Ev :=
  acts.flatMap (fun
    | .log l => [.log l]
    | .toggle g => [.toggle g]
    | .call p | .pass p => callValue (readProp ds env p))

/-- The value of an attribute. -/
def evalSrc (ds : List String) (env : Env) : Src → Value
  | .text s => .text s
  | .fn acts => .fn (runActs ds env acts)
  | .prop p => readProp ds env p

/-- The rest props: the props that are not destructured (props.rest). -/
def restProps (ds : List String) (env : Env) : Env := env.filter (fun q => !ds.contains q.1)

/-- The attributes of an element: a spread attribute gives the members of its value. -/
def attrValues (ds : List String) (env : Env) (attrs : List Attr) : Env :=
  attrs.flatMap (fun
    | .attr n s => [(n, evalSrc ds env s)]
    | .rest => restProps ds env)

/-- The last value of each name (sec-spread-attributes). -/
def lastWins : Env → Env
  | [] => []
  | q :: l => if l.any (·.1 == q.1) then lastWins l else q :: lastWins l

/-- The handlers of an element: its attributes whose names start with `on` and whose values are
    functions. -/
def handlers (ds : List String) (env : Env) (attrs : List Attr) : Env :=
  (lastWins (attrValues ds env attrs)).filter (fun q => startsWithOn q.1 && match q.2 with
    | .fn _ => true
    | _ => false)

/-! ## Rendering -/

/-- A rendered node: an element with its handlers, or a text. -/
inductive Out where
  | el (id : String) (hs : Env) (kids : List Out)
  | text (s : String)
deriving Repr

/-- The text of a value. -/
def showValue : Value → String
  | .undef => "undefined"
  | .text s => s
  | .fn _ => "function"

mutual

/-- The nodes that a template node renders in an instance of a component that destructures `ds`, with
    the props `env`;
    `fl` are the flags, and `rc name props` renders a component. -/
def outNode (rc : String → Env → List Out) (fl : Nat → Bool) (ds : List String) (env : Env) : Tpl → List Out
  | .el id attrs kids => [.el id (handlers ds env attrs) (outNodes rc fl ds env kids)]
  | .comp name props => rc name (props.map (fun q => (q.1, evalSrc ds env q.2)))
  | .show p => [.text (showValue (readProp ds env p))]
  | .ifb g yes no => if fl g then outNodes rc fl ds env yes else outNodes rc fl ds env no

/-- The nodes that a fragment renders. -/
def outNodes (rc : String → Env → List Out) (fl : Nat → Bool) (ds : List String) (env : Env) :
    List Tpl → List Out
  | [] => []
  | n :: ns => outNode rc fl ds env n ++ outNodes rc fl ds env ns

end

/-- An instance of the component `name` with the props `env`. The first argument bounds the depth of
    component instances. -/
def renderComp (P : Program) (fl : Nat → Bool) : Nat → String → Env → List Out
  | 0, _, _ => []
  | n + 1, name, env => match P.lookup name with
    | some d => outNodes (renderComp P fl n) fl d.declared env d.body
    | none => []

/-! ## Events -/

mutual

/-- The handlers of the elements from the outermost one to the element `id`, if it is rendered. -/
def pathNode (id : String) : Out → Option (List Env)
  | .el i hs kids => if i == id then some [hs] else (pathNodes id kids).map (hs :: ·)
  | .text _ => none

/-- The path to the element `id` in a list of nodes. -/
def pathNodes (id : String) : List Out → Option (List Env)
  | [] => none
  | n :: ns => (pathNode id n).orElse (fun _ => pathNodes id ns)

end

/-- What the handlers of one element for the type and the phase do. -/
def phaseEvs (type : String) (capture : Bool) (hs : Env) : List Ev :=
  hs.flatMap (fun q =>
    if (eventAttributeTarget q.1).type == type && (eventAttributeTarget q.1).capture == capture
    then callValue q.2 else [])

/-- **A dispatch** of a bubbling event of the type `type` on the element `id`: what the handlers on
    its path do, in order. An element that is not rendered gets no event. -/
def dispatch (os : List Out) (id type : String) : List Ev :=
  match pathNodes id os with
  | none => []
  | some path => path.flatMap (phaseEvs type true) ++ path.reverse.flatMap (phaseEvs type false)

/-- The labels that a dispatch records. -/
def labelsOf (evs : List Ev) : List String :=
  evs.filterMap (fun | .log l => some l | _ => none)

/-- The flags after a dispatch. -/
def flagsAfter (fl : Nat → Bool) (evs : List Ev) : Nat → Bool :=
  evs.foldl (fun fl e => match e with
    | .toggle g => fun h => if h = g then !fl h else fl h
    | _ => fl) fl

/-- **A run**: the component `root` without props is rendered with the flags `fl`, the events are
    dispatched one after the other, and the flags are applied after each. The result is, for each
    event, the labels of the functions that it called and the rendered nodes after it. -/
def run (P : Program) (depth : Nat) (root : String) : (Nat → Bool) → List (String × String) →
    List (List String × List Out)
  | _, [] => []
  | fl, (id, type) :: rest =>
    let evs := dispatch (renderComp P fl depth root []) id type
    let fl' := flagsAfter fl evs
    (labelsOf evs, renderComp P fl' depth root []) :: run P depth root fl' rest

/-! ## Components that do not use a prop -/

/-- Whether a function reads the prop `p`: it calls it or passes it to other code. -/
def Act.uses (p : String) : Act → Bool
  | .call q | .pass q => q == p
  | _ => false

/-- Whether the value of an attribute contains a use of the prop `p`. -/
def Src.uses (p : String) : Src → Bool
  | .text _ => false
  | .fn acts => acts.any (Act.uses p)
  | .prop q => q == p

/-- Whether an attribute of an element uses the prop `p`; `rest` says whether the rest props can
    contain it. -/
def Attr.uses (p : String) (rest : Bool) : Attr → Bool
  | .attr _ s => s.uses p
  | .rest => rest

mutual

/-- Whether a template node uses the prop `p`. -/
def Tpl.uses (p : String) (rest : Bool) : Tpl → Bool
  | .el _ attrs kids => attrs.any (Attr.uses p rest) || usesList p rest kids
  | .comp _ props => props.any (fun q => q.2.uses p)
  | .show q => q == p
  | .ifb _ yes no => usesList p rest yes || usesList p rest no

/-- Whether a fragment uses the prop `p`. -/
def usesList (p : String) (rest : Bool) : List Tpl → Bool
  | [] => false
  | n :: ns => n.uses p rest || usesList p rest ns

end

/-- **"The component itself makes the event call it"** (event.component.no-listener), over-approximated
    by the text of the component: somewhere in its template it uses the prop `p` as an attribute
    of an element (an event attribute), spreads rest props that contain it onto an element, calls it
    or passes it to other code in a handler or function of its own, passes it on to another
    component, or writes it as a text. -/
def Def.uses (d : Def) (p : String) : Bool := usesList p (!d.declared.contains p) d.body

/-! ## Changing what is passed -/

/-- The attributes of a component element with the value of the attribute `p` replaced. -/
def setProp (f : Src → Src) (p : String) (props : List (String × Src)) : List (String × Src) :=
  props.map (fun q => if q.1 = p then (q.1, f q.2) else q)

mutual

/-- A template node in which every element of the component `K` passes `f s` where it passed `s` as
    the prop `p`. -/
def Tpl.pass (f : Src → Src) (K p : String) : Tpl → Tpl
  | .el id attrs kids => .el id attrs (passList f K p kids)
  | .comp name props => .comp name (if name = K then setProp f p props else props)
  | .show q => .show q
  | .ifb g yes no => .ifb g (passList f K p yes) (passList f K p no)

/-- The same for a fragment. -/
def passList (f : Src → Src) (K p : String) : List Tpl → List Tpl
  | [] => []
  | n :: ns => n.pass f K p :: passList f K p ns

end

/-- The program in which every element of the component `K`, in every component, passes `f s` where
    it passed `s` as the prop `p`. -/
def passProg (f : Src → Src) (K p : String) (P : Program) : Program :=
  P.map (fun q => (q.1, { q.2 with body := passList f K p q.2.body }))

/-! ## Labels -/

/-- The labels in the value of an attribute. -/
def Src.labels : Src → List String
  | .fn acts => acts.filterMap (fun | .log l => some l | _ => none)
  | _ => []

mutual

/-- The labels in a template node. -/
def Tpl.labels : Tpl → List String
  | .el _ attrs kids =>
    attrs.flatMap (fun | .attr _ s => s.labels | .rest => []) ++ labelsList kids
  | .comp _ props => props.flatMap (fun q => q.2.labels)
  | .show _ => []
  | .ifb _ yes no => labelsList yes ++ labelsList no

/-- The labels in a fragment. -/
def labelsList : List Tpl → List String
  | [] => []
  | n :: ns => n.labels ++ labelsList ns

end

/-- The labels in a program: one for each function that records it when it is called. -/
def progLabels (P : Program) : List String := P.flatMap (fun q => labelsList q.2.body)

end SvelteRender.Pkg12Events06
