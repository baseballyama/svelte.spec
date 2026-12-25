/-
  Annex D.6 (SvelteRender), work package 11-bindings-05: a page of bound elements over the variables
  of a component, with its setup on a client mount and in hydration, the events of the user, flushes,
  microtasks and the resynchronisation after a tick.

  * `Env`: the operations on values, the host, development mode, and the bindings (`Ctl`) of the
    elements `0, ..., n - 1` in document order.
  * `Page`: the variables, the elements, which binding effects are scheduled, the queued
    microtasks, the pending resynchronisations, the errors, and the calls of [[Set]] in order.
  * `setup`, `setups`: the setup of a binding (sec-bind-runtime-setup, sec-bind-hydration).
  * `flush`: updates the contents of the elements when a variable has changed, and runs the scheduled
    binding effects in document order until none is left.
  * `drain`: the microtasks of hydration (bind.hydrate.group, bind.hydrate.remove-defaults).
  * `serverEl`: the element that the HTML parser creates from the server output.
  * `step`, `run`: the steps of a program with its user.

  The command `bindings-page` (`Pkg11Bindings05Command.lean`) runs these definitions.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-05.
-/
import SvelteRender.Pkg11Bindings05

namespace SvelteRender.Pkg11Bindings05

open SvelteRender.BindEvents

variable {V : Type}

/-! ## Bindings -/

/-- The binding of an element: `bind:value` on an input or a textarea, `bind:checked`, `bind:group` with
    the number of its static group, whether its type attribute is `checkbox`, and its group value,
    `bind:files`, a content binding, or none. -/
inductive Kind (V : Type) where
  | value
  | checked
  | group (gid : Nat) (box : Bool) (gv : V)
  | files
  | content (q : CProp)
  | plain

/-- The `contenteditable` attribute of a start tag: missing, without a value, with a static text value, or
    with an expression. -/
inductive CE where
  | absent
  | valueless
  | text (s : String)
  | dynamic
  deriving DecidableEq, Repr

/-- An element of the template: its binding, the variable that it binds, its `contenteditable` attribute, and
    whether it has a `defaultValue` or a `defaultChecked` attribute. -/
structure Ctl (V : Type) where
  kind : Kind V
  var : Nat
  ce : CE
  hasDefaults : Bool

/-- Whether the text of the expression tags in the content of the element stays as it was created
    (bind.content.children-static): it has a content binding, and its `contenteditable` attribute is
    valueless or has the static text value `true`. -/
def Ctl.frozen (c : Ctl V) : Bool :=
  match c.kind with
  | .content _ => c.ce == .valueless || c.ce == .text "true"
  | _ => false

/-- Whether hydration removes the `value` and `checked` attributes of the element
    (bind.hydrate.remove-defaults). -/
def Ctl.removes (c : Ctl V) (type : String) : Bool :=
  match c.kind with
  | .value => type != "textarea" && !c.hasDefaults
  | .checked | .group _ _ _ => !c.hasDefaults
  | _ => false

/-- A page: the operations on values, the host, whether the component was compiled in development mode, and
    the elements in document order. -/
structure Env (V : Type) where
  J : JsOps V
  H : Host V
  dev : Bool
  n : Nat
  ctl : Nat → Ctl V

/-! ## States -/

/-- A microtask that hydration queues: the removal of the default attributes of an element, or the
    assignment of the value of a group derived from the DOM for a member that differs from its default. -/
inductive Micro where
  | removeDefaults (i : Nat)
  | derive (i : Nat)
  deriving DecidableEq, Repr

/-- The state of a page (see the header). `stale` holds while a variable has changed and the contents of the
    elements have not been updated. `error` is the error that an effect threw: the page stops. `rejected`
    are the errors of event listeners. -/
structure Page (V : Type) where
  vars : Store V
  els : Nat → El V
  dirty : Nat → Bool
  stale : Bool
  resync : List (Nat × V)
  micro : List Micro
  error : Option Err
  rejected : List Err
  sets : List (Nat × V)

/-- A function changed at one argument. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

/-- [[Set]] of the variable `b` (sec-bindingaccessors, sec-set): a value that is strictly equal to the current
    one changes nothing (state.equality.strict); otherwise the binding effects that read `b` are
    scheduled. -/
def setVar (E : Env V) (b : Nat) (v : V) (p : Page V) : Page V :=
  if E.J.strictEq v (p.vars b) then { p with sets := p.sets ++ [(b, v)] }
  else { p with
    sets := p.sets ++ [(b, v)]
    vars := upd p.vars b v
    stale := true
    dirty := fun i => p.dirty i || (decide (i < E.n) && (E.ctl i).var == b) }

/-- An assignment by the program: `setVar` that is not a call of a binding. -/
def assignVar (E : Env V) (b : Nat) (v : V) (p : Page V) : Page V := { setVar E b v p with sets := p.sets }

/-- Replaces an element. -/
def setEl (i : Nat) (e : El V) (p : Page V) : Page V := { p with els := upd p.els i e }

/-- Whether two elements are radio buttons of one group of the host (HTML, radio button group; the page has no
    form). -/
def mates (a b : El V) : Bool :=
  a.type == "radio" && b.type == "radio" && (a.attr "name").getD "" != "" &&
    (a.attr "name").getD "" == (b.attr "name").getD ""

/-- Sets the checked property of an element; checking a radio button unchecks the others of its group of the
    host (HTML). -/
def setChecked (i : Nat) (c : Bool) (p : Page V) : Page V :=
  { p with els := fun j =>
      if j = i then { p.els i with checked := some c }
      else if c && mates (p.els i) (p.els j) then { p.els j with checked := some false } else p.els j }

/-- The elements and the scheduled effects of a page as tables, so that an executable computes them once. It is
    the same page (`memo_eq`). -/
def memo (n : Nat) (p : Page V) : Page V :=
  let l := (List.range n).map p.els
  let d := (List.range n).map p.dirty
  { p with els := fun i => (l[i]?).getD (p.els i), dirty := fun i => (d[i]?).getD (p.dirty i) }

@[simp] theorem memo_eq (n : Nat) (p : Page V) : memo n p = p := by
  have h : ∀ {α : Type} (f : Nat → α) (i : Nat), (((List.range n).map f)[i]?).getD (f i) = f i := by
    intro α f i
    by_cases hi : i < n
    · simp [hi]
    · simp [Nat.not_lt.mp hi]
  unfold memo
  simp only [h]

/-! ## Groups -/

/-- The group value of an element. -/
def Env.gv (E : Env V) (i : Nat) : V :=
  match (E.ctl i).kind with
  | .group _ _ g => g
  | _ => E.J.undef

/-- The members of a binding group in document order (bind.group.order). -/
def Env.members (E : Env V) (gid : Nat) : List Nat :=
  (List.range E.n).filter (fun i => match (E.ctl i).kind with
    | .group g _ _ => g == gid
    | _ => false)

/-- The checked property that the binding effect gives a member with the group value `g` (sec-bindgroup step
    5). -/
def Env.want (E : Env V) (box : Bool) (v g : V) : Bool :=
  if box then E.J.toBool v && E.J.includes v g else E.J.same g v

/-- Removes later duplicates (SameValueZero; bind.group.no-duplicates). -/
def dedup (J : JsOps V) : List V → List V
  | [] => []
  | x :: xs => x :: (dedup J xs).filter (fun y => !J.sameValueZero x y)

/-- The value that a `change` event of the member `i` assigns (sec-bindgroup step 3): the array of the group
    values of the checked members in member order, without duplicates and without the group value of `i` if it
    is not checked; for a radio button its group value. -/
def Env.changeValue (E : Env V) (els : Nat → El V) (i gid : Nat) (box : Bool) (g : V) : V :=
  if box then
    let vals := dedup E.J (((E.members gid).filter (fun j => (els j).checkedness)).map E.gv)
    E.J.arr (if (els i).checkedness then vals else vals.filter (fun y => !E.J.sameValueZero g y))
  else g

/-- The value derived from the DOM for the member `i` that differs from its default (bind.hydrate.group): for
    a checkbox group the array that a `change` event would assign, for a radio group the group value of the
    first checked member (undefined if there is none). -/
def Env.derived (E : Env V) (els : Nat → El V) (i : Nat) : V :=
  match (E.ctl i).kind with
  | .group gid true g => E.changeValue els i gid true g
  | .group gid false _ =>
    (((E.members gid).find? (fun j => (els j).checkedness)).map E.gv).getD E.J.undef
  | _ => E.J.undef

/-! ## Effects and setup -/

/-- The binding effect of the element `i` (step 5 of sec-bindvalue, step 4 of sec-bindchecked, step 5 of
    sec-bindgroup, step 4 of sec-bindfiles, step 2 of sec-bindcontent). While hydrating, the effect of a group
    leaves a member that differs from its default, and its microtask will assign the value derived from the
    DOM (bind.hydrate.group). -/
def effectBody (E : Env V) (hydrating : Bool) (i : Nat) (p : Page V) : Page V :=
  let v := p.vars (E.ctl i).var
  let e := p.els i
  match (E.ctl i).kind with
  | .value =>
    match valueEffect E.J E.H E.dev v e with
    | .ok e' => setEl i e' p
    | .error x => { p with error := some x }
  | .checked => setChecked i (E.J.toBool v) p
  | .group _ box g =>
    if hydrating && e.checkedness != e.dfltChecked then { p with micro := p.micro ++ [.derive i] }
    else setChecked i (E.want box v g) p
  | .files => setEl i (filesEffect E.H v e) p
  | .content q =>
    match contentEffect E.J E.H q v e with
    | .ok (e', none) => setEl i e' p
    | .ok (e', some w) => setVar E (E.ctl i).var w (setEl i e' p)
    | .error x => { p with error := some x }
  | .plain => p

/-- Runs the binding effect of `i`, which is then no longer scheduled. -/
def runEffect (E : Env V) (hydrating : Bool) (i : Nat) (p : Page V) : Page V :=
  effectBody E hydrating i { p with dirty := upd p.dirty i false }

/-- What the setup of the binding of `i` assigns before its effect runs (step 4 of sec-bindvalue, step 3 of
    sec-bindchecked, step 3 of sec-bindfiles). -/
def setupValue (E : Env V) (hydrating : Bool) (i : Nat) (p : Page V) : Option V :=
  let v := p.vars (E.ctl i).var
  let e := p.els i
  match (E.ctl i).kind with
  | .value => valueSetup E.J E.H hydrating v e
  | .checked => checkedSetup E.J hydrating v e
  | .files => if hydrating then e.files else none
  | _ => none

/-- The setup of the binding of `i` (sec-bind-runtime-setup): in hydration the removal of the default
    attributes is queued (bind.hydrate.remove-defaults), then the setup assigns, then the effect runs. -/
def setup (E : Env V) (hydrating : Bool) (i : Nat) (p : Page V) : Page V :=
  if p.error.isSome then p else
  let p1 := if hydrating && (E.ctl i).removes (p.els i).type then
    { p with micro := p.micro ++ [.removeDefaults i] } else p
  let p2 := match setupValue E hydrating i p with
    | some w => setVar E (E.ctl i).var w p1
    | none => p1
  runEffect E hydrating i p2

/-- The setup of the first `k` bindings, in document order. -/
def setups (E : Env V) (hydrating : Bool) (p : Page V) : Nat → Page V
  | 0 => p
  | k + 1 => memo E.n (setup E hydrating k (setups E hydrating p k))

/-! ## Flush, microtasks, tick -/

section
variable [DecidableEq V]

/-- Updates the contents of the elements to the current state. -/
def updateContents (E : Env V) (p : Page V) : Page V :=
  { p with
    stale := false
    els := fun i => if i < E.n then
      { p.els i with content := (p.els i).content.update E.J (E.ctl i).frozen p.vars } else p.els i }

/-- The first scheduled binding effect. -/
def firstDirty (E : Env V) (p : Page V) : Option Nat := (List.range E.n).find? p.dirty

/-- A flush of at most `fuel` steps (sec-flush): the contents are updated when a variable has changed, and the
    scheduled binding effects run in document order; an error ends it. -/
def flushLoop (E : Env V) : Nat → Page V → Page V
  | 0, p => if p.error.isNone && (p.stale || (firstDirty E p).isSome) then { p with error := some .depth } else p
  | fuel + 1, p =>
    if p.error.isSome then p
    else if p.stale then flushLoop E fuel (memo E.n (updateContents E p))
    else match firstDirty E p with
      | some i => flushLoop E fuel (memo E.n (runEffect E false i p))
      | none => p

/-- The limit of a flush (sec-flush). -/
def flushFuel : Nat := 1000

/-- `flushSync()` (sec-flush). -/
def flush (E : Env V) (p : Page V) : Page V := flushLoop E flushFuel p

/-- Removes the attribute `value` or `checked` and keeps the property (bind.hydrate.remove-defaults): the value
    is set again, which for a type that reflects the attribute sets the attribute again. -/
def removeValueAttr (H : Host V) (e : El V) : El V :=
  if (e.attr "value").isSome then
    ({ e with attrs := removeAttr "value" e.attrs } : El V).setVal H (e.val H) else e

/-- A microtask of hydration (`Micro`). -/
def runMicro (E : Env V) (m : Micro) (p : Page V) : Page V :=
  match m with
  | .removeDefaults i =>
    let p1 := setEl i (removeValueAttr E.H (p.els i)) p
    if ((p1.els i).attr "checked").isSome then
      setChecked i (p1.els i).checkedness
        (setEl i { p1.els i with attrs := removeAttr "checked" (p1.els i).attrs } p1)
    else p1
  | .derive i => setVar E (E.ctl i).var (E.derived p.els i) p

/-- Runs the queued microtasks. -/
def drain (E : Env V) (p : Page V) : Page V :=
  if p.error.isSome then p else p.micro.foldl (fun q m => memo E.n (runMicro E m q)) { p with micro := [] }

/-- The resynchronisation of an input after the next tick (sec-bindvalue step 1, bind.value.resync). -/
def runResync (E : Env V) (r : Nat × V) (p : Page V) : Page V :=
  let v := p.vars (E.ctl r.1).var
  if E.J.strictEq v r.2 then p else
  match outText E.J v with
  | some s => setEl r.1 ((p.els r.1).setVal E.H s) p
  | none => { p with rejected := p.rejected ++ [.typeError] }

/-- What has happened after `await tick()` (sec-tick): the microtasks, a flush, and the resynchronisations of
    the `input` events before it. -/
def tick (E : Env V) (p : Page V) : Page V :=
  let q := flush E (drain E p)
  if q.error.isSome then q else q.resync.foldl (fun q r => memo E.n (runResync E r q)) { q with resync := [] }

/-! ## Steps -/

/-- The listener of the binding of `i` for its event (step 2 of sec-bindvalue, step 1 of sec-bindchecked, step 3
    of sec-bindgroup, step 1 of sec-bindfiles, step 1 of sec-bindcontent). An error of the listener is reported
    and does not stop the page (bind.value.checkbox). -/
def listener (E : Env V) (i : Nat) (p : Page V) : Page V :=
  let b := (E.ctl i).var
  let e := p.els i
  match (E.ctl i).kind with
  | .value =>
    if E.dev && e.type == "checkbox" then { p with rejected := p.rejected ++ [.checkbox] }
    else
      let q := setVar E b (e.conv E.J (e.val E.H)) p
      { q with resync := q.resync ++ [(i, e.conv E.J (e.val E.H))] }
  | .checked => setVar E b (E.J.bool e.checkedness) p
  | .group gid box g => setVar E b (E.changeValue p.els i gid box g) p
  | .files => match e.files with
    | some f => setVar E b f p
    | none => setVar E b E.J.null p
  | .content q => setVar E b (E.J.str (getProp E.H q e.content.nodes)) p
  | .plain => p

/-- What the user does to an element before the event is dispatched: types a value, types a part of a date (the
    value is then the empty String), checks or unchecks it, chooses files, edits its content; or a program
    changes its type (HTML: the value becomes the attribute for a type that reflects it, and is sanitized
    otherwise). -/
inductive Edit (V : Type) where
  | value (s : String)
  | partialDate (s : String)
  | checked (c : Bool)
  | files (f : V)
  | content (d : List DNode)
  | type (t : String)

/-- The change of the type of an input (HTML). -/
def El.setType (H : Host V) (t : String) (e : El V) : El V :=
  if e.ownValue then
    if reflectingTypes.contains t then
      { e with type := t, attrs := if e.val H = "" then e.attrs else setAttr "value" (e.val H) e.attrs }
    else { e with type := t, value := e.value.map (fun s => H.san t s) }
  else { e with type := t, value := none }

/-- The page after an edit of the element `i`. -/
def edit (H : Host V) (i : Nat) (p : Page V) : Edit V → Page V
  | .value s => setEl i (if (p.els i).ownValue then
      { p.els i with value := some (H.san (p.els i).type s), entry := "" } else p.els i) p
  | .partialDate s => setEl i { p.els i with value := some (H.san (p.els i).type ""), entry := s } p
  | .checked c => setChecked i c p
  | .files f => setEl i { p.els i with files := some f } p
  | .content d => setEl i { p.els i with content := .dom d } p
  | .type t => setEl i ((p.els i).setType H t) p

/-- A step of a program and its user: an assignment, an edit of an element with the event of its binding, an edit
    without an event, a flush, or a tick. -/
inductive Step (V : Type) where
  | assign (b : Nat) (v : V)
  | user (i : Nat) (x : Edit V)
  | silent (i : Nat) (x : Edit V)
  | flush
  | tick

/-- One step. After an error of an effect the page does nothing any more. -/
def step (E : Env V) (p : Page V) (s : Step V) : Page V :=
  memo E.n (match s with
  | .assign b v => if p.error.isSome then p else assignVar E b v p
  | .user i x => if p.error.isSome ∨ E.n ≤ i then p else listener E i (edit E.H i p x)
  | .silent i x => if p.error.isSome ∨ E.n ≤ i then p else edit E.H i p x
  | .flush => flush E p
  | .tick => tick E p)

/-- A run. -/
def run (E : Env V) (p : Page V) (l : List (Step V)) : Page V := l.foldl (step E) p

/-- The page after `mount` or `hydrate` and `flushSync()`. -/
def mount (E : Env V) (hydrating : Bool) (p : Page V) : Page V := flush E (setups E hydrating p E.n)

end

/-! ## The elements before the setup -/

/-- What a start tag and its children give an element: its type, its attributes, and its children. -/
structure Tag (V : Type) where
  type : String
  attrs : List (String × String)
  kids : List (TNode V)

/-- An element without state. -/
def El.fresh (type : String) (attrs : List (String × String)) (c : Content V) (files : Option V) : El V :=
  ⟨type, attrs, c, none, none, files, "", []⟩

/-- The element that a client mount creates (sec-instantiatefragment). The children of a `textarea` are its
    static text (bind.value.textarea). -/
def clientEl (J : JsOps V) (σ : Store V) (noFiles : Option V) (t : Tag V) : El V :=
  El.fresh t.type t.attrs (if t.type == "textarea" then .dom (creates J σ t.kids).dom
    else .tmpl (creates J σ t.kids)) noFiles

/-- Whether the server renders the `checked` attribute for a member of a group that has a `value` attribute, for the bound
    value `v` and the group value `g` (bind.server.group, bind.server.group-nullish): unlike the client (`Env.want`), it
    compares radio buttons with strict equality, and only a nullish value counts as an empty array. -/
def serverGroup (J : JsOps V) (box : Bool) (v g : V) : Bool :=
  if box then !J.nullish v && J.includes v g else J.strictEq v g

/-- The element that the HTML parser creates from the server output (sec-bind-server-rendering):
    `bind:value` gives the `value` attribute (bind.server.value, `serverValueAttr`) or the text of a `textarea`
    (bind.server.textarea), `bind:checked` and, for a member with a `value` attribute, `bind:group` give the `checked`
    attribute (bind.server.checked, bind.server.group). A content binding is not covered. -/
def serverEl (E : Env V) (σ : Store V) (noFiles : Option V) (c : Ctl V) (t : Tag V) : El V :=
  let e := clientEl E.J σ noFiles t
  let v := σ c.var
  match c.kind with
  | .value =>
    if t.type == "textarea" then
      match serverValueAttr E.J.toB v with
      | some s => if s = "" then e else { e with content := .dom [.text s] }
      | none => e
    else match serverValueAttr E.J.toB v with
      | some s => { e with attrs := e.attrs ++ [("value", s)] }
      | none => e
  | .checked => if E.J.toBool v then { e with attrs := e.attrs ++ [("checked", "")] } else e
  | .group _ box g => if (e.attr "value").isSome && serverGroup E.J box v g then { e with attrs := e.attrs ++ [("checked", "")] } else e
  | _ => e

/-- The page before the setups. -/
def Page.start (σ : Store V) (els : Nat → El V) : Page V :=
  ⟨σ, els, fun _ => false, false, [], [], none, [], []⟩

end SvelteRender.Pkg11Bindings05
