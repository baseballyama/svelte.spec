/-
  Annex D.7 (SvelteSSR), work package 00-front-25: the machine of package 00-front-22 with the state of a dispatch, properties of
  elements that the user changes, `document.title`, the focus and the order in which special elements are created
  (conformance.runtime.client).

  `StY` is the state of the machine with what the user gave to the elements (`Ov`, by the place of the element and the version of
  its creation, so an element that is created again has none), `document.title` and the focused element. Its operations (`OpY`) are
  events, inputs of the user, writes, flushes and `unmount`:

  * an event goes through the stations of its path (`stations`): each is a node with the functions of its listeners. `runSts` calls
    them with one state (`Evt`), so `stopPropagation` ends the way and `stopImmediatePropagation` the node; an error ends one function
    only. The handlers of delegated types are called when the event has reached the mount target, from the inside out, without those
    of disabled elements around the target of the event (sec-dispatching-delegated-handlers). The writes of all functions are those
    of one function `done` (`fire_done`), so all theorems about the machine hold after an event;
  * a flush is one of the machine. An effect that sets the title is a user effect with the label `titleLabel`, and the title is what the last
    one gave. A binding of `value` writes the property again if the value that the user gave is not the bound one afterwards
    (bind.value.resync).
-/
import SvelteSSR.Pkg00Front25View
import SvelteSSR.Pkg00Front23Place

namespace SvelteSSR.Pkg00Front25

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## Elements of the tree -/

/-- The name of an element of the tree: its place, the version with which its branch or instance was created, and its number in the
    nodes of an `{@html}` tag. -/
abbrev Key := (Path × Nat) × Nat

/-- An element of the tree with its attributes and handlers. `deps`: what the effect of each attribute has read. -/
structure El where
  name : EName
  attrs : List (Str × Str)
  hs : List (Hnd (List CAct))
  key : Key
  deps : List (String × Deps) := []
deriving Repr, Inhabited

mutual
/-- The elements that an `{@html}` tag inserts, each before those around it. -/
def leafN (k : Key) (up : List El) : DNode Unit → List (List El)
  | .element ns n as _ cs => (⟨⟨ns, String.ofList n⟩, as, [], k, []⟩ :: up) :: leafL k (⟨⟨ns, String.ofList n⟩, as, [], k, []⟩ :: up) cs
  | _ => []

/-- `leafN` of each node. -/
def leafL (k : Key) (up : List El) : List (DNode Unit) → List (List El)
  | [] => []
  | n :: ns => leafN k up n ++ leafL k up ns
end

/-- Another number for the first element of each row. -/
def numbered (rows : List (List El)) : List (List El) := rows.zipIdx.map fun r => match r.1 with
  | x :: up => { x with key := (x.key.1, r.2) } :: up
  | [] => []

/-- The attributes that the machine keeps for an element. -/
def attrsOf (as : List Rec) : List (Str × Str) := attrsDom (as.map fun r => (r.name, r.v.v))

mutual
/-- The elements of the document in document order, each before its ancestors (`up`), for the node at `L` in a branch or an instance that was
    created at the version `b`. -/
def Nd.rows (L : Path) (b : Nat) (up : List El) : Nd → List (List El)
  | .text r => numbered (leafL ((L, b), 0) up (leaf r.e r.v.v.text))
  | .el tag as click kids =>
    (⟨tag, attrsOf as, click, ((L, b), 0), as.map fun r => (r.name, r.x.deps)⟩ :: up) :: rowsL' L 0 b (⟨tag, attrsOf as, click, ((L, b), 0), as.map fun r => (r.name, r.x.deps)⟩ :: up) kids
  | .blk _ _ _ _ _ _ items => rowsI L b up items
  | .item _ born s _ kids => if s then rowsL' L 0 born up kids else []
  | .inst _ born _ tpl _ => rowsL' L 0 born up tpl

/-- `Nd.rows` of a fragment from position `i`. -/
def rowsL' (L : Path) (i : Nat) (b : Nat) (up : List El) : List Nd → List (List El)
  | [] => []
  | n :: ns => Nd.rows (L ++ [i]) b up n ++ rowsL' L (i + 1) b up ns

/-- `Nd.rows` of the branches of a block. -/
def rowsI (L : Path) (b : Nat) (up : List El) : List Nd → List (List El)
  | [] => []
  | n :: ns => Nd.rows (L ++ [n.key]) b up n ++ rowsI L b up ns
end

/-- The elements of the target. -/
def inTarget (rows : List (List El)) : List (List El) := rows.filter fun r => r.all fun x => !special x.name.name.toList

/-- The special elements with a name, in the order in which they were created (svelte-window.event): by the versions of their branches or
    instances, which grow, and in document order in one pass. -/
def globals (n : String) (rows : List (List El)) : List El :=
  (rows.filterMap fun r => match r with
    | x :: _ => if x.name.name = n then some x else none
    | [] => none).mergeSort fun a b => a.key.1.2 ≤ b.key.1.2

/-! ## The way of an event -/

/-- A node on the way of an event with the functions that are called there (`cap`: in the capture phase). -/
structure Station where
  name : String
  key : Option Key
  deleg : Bool
  fns : List (List CAct)
  cap : Bool
deriving Repr

/-- The functions of an element for a type and a phase that are attached to the node (`deleg = false`), or that the mount target calls. A type
    after `!` is that of a binding, which is always attached; a type after `?` is one of a spread attribute, which is there if its
    property is (event.spread.handler). -/
def El.fns (x : El) (type : String) (cap deleg : Bool) : List (List CAct) :=
  (x.hs.filter fun h => h.cap == cap && match h.type.toList with
    | '!' :: t => String.ofList t == type && !deleg
    | '?' :: t => String.ofList t == type && (if cap || special x.name.name.toList then false else Pkg12Events02.isDelegatedEventType type) == deleg &&
        (attrOf x.attrs (" ?" ++ type ++ if cap then "capture" else "")).isSome
    | _ => h.type == type && (if cap || special x.name.name.toList then false else Pkg12Events02.isDelegatedEventType type) == deleg).map (·.fn)

/-- The elements that can be disabled (https://html.spec.whatwg.org/multipage/form-control-infrastructure.html#attr-fe-disabled). -/
def El.disabled (x : El) : Bool :=
  ["button", "input", "select", "textarea", "fieldset", "optgroup", "option"].contains x.name.name && (attrOf x.attrs "disabled").isSome

/-- The station of the window, the document or the body: the functions of all special elements for it. -/
def globalAt (rows : List (List El)) (type : String) (cap : Bool) (n : String) : Station :=
  ⟨n, none, false, (globals n rows).flatMap fun x => x.fns type cap false, cap⟩

/-- **The way of an event** (https://dom.spec.whatwg.org/#concept-event-dispatch, sec-dispatching-delegated-handlers): the capture
    listeners from the window to the target; the other listeners from the target outwards to the mount target; there the handlers of a
    delegated type, from the target of the event outwards, but not those of a disabled element around it (event.delegate.disabled); then
    the listeners of the body, the document and the window. An event that does not bubble has only its target after the capture phase. -/
def stations (e : Event) (rows : List (List El)) : List Station :=
  let out := ["<body>", "<document>", "<window>"]
  match e.on with
  | .el i => match (inTarget rows)[i]? with
    | some (x :: up) =>
      let at' := fun (cap deleg : Bool) (y : El) => (⟨y.name.name, some y.key, deleg, y.fns e.type cap deleg, cap⟩ : Station)
      out.reverse.map (globalAt rows e.type true) ++ (x :: up).reverse.map (at' true false) ++
        (if e.bubbles then (x :: up).map (at' false false) ++ (x :: up.filter fun y => !y.disabled).map (at' false true) ++ out.map (globalAt rows e.type false)
         else [at' false false x])
    | _ => []
  | .body => out.reverse.map (globalAt rows e.type true) ++ (if e.bubbles then out else out.take 1).map (globalAt rows e.type false)
  | .document => (out.drop 1).reverse.map (globalAt rows e.type true) ++
      (if e.bubbles then out.drop 1 else (out.drop 1).take 1).map (globalAt rows e.type false)
  | .window => [globalAt rows e.type true "<window>", globalAt rows e.type false "<window>"]

/-- What one call of a function did. -/
structure Called where
  done : List CAct
  logs : List (Nat × Val)
  err : Option Nat
  deleg : Bool

/-- A dispatch on its way. -/
structure Acc where
  S : Sto
  q : Evt := {}
  parts : List Called := []

/-- The fields of the event at a station. -/
abbrev Fields := Station → Bool → Nat → Val

/-- The functions of a station one after the other, until one calls `stopImmediatePropagation`. -/
def runHs (F : Fields) (pas : Bool) (st : Station) : List (List CAct) → Acc → Acc
  | [], a => a
  | f :: fs, a => if a.q.now then a else
    let o := exec (F st) pas 0 f a.q a.S
    runHs F pas st fs ⟨o.S, o.q, a.parts ++ [⟨o.done, visible (runFn none true o.done a.S).evs, o.err, st.deleg⟩]⟩

/-- The stations one after the other, until a function calls `stopPropagation`. -/
def runSts (F : Fields) (pas : Bool) : List Station → Acc → Acc
  | [], a => a
  | st :: sts, a => if a.q.stop then a else runSts F pas sts (runHs F pas st st.fns a)

/-- The statements that the functions ran. -/
def Acc.done (a : Acc) : List CAct := a.parts.flatMap (·.done)

/-- A log of a handler. -/
def logEv (x : Nat × Val) : Ev := .log none x.1 x.2

/-- An error that nothing catches, as the window sees it. -/
def errEv (l : Nat) : Ev := .log none l (.str "error")

/-- What the user sees of a dispatch: the logs, the error of an attached listener right after it, and of the errors of delegated handlers
    the first one when all of them have run, and the others after the dispatch (event.delegate.errors). -/
def seenParts (ps : List Called) : List Ev :=
  let before := ps.takeWhile (!·.deleg)
  let rest := ps.dropWhile (!·.deleg)
  let del := rest.takeWhile (·.deleg)
  let after := rest.dropWhile (·.deleg)
  let direct := fun (ps : List Called) => ps.flatMap fun p => p.logs.map logEv ++ (p.err.map errEv).toList
  let errs := del.filterMap (·.err)
  direct before ++ del.flatMap (fun p => p.logs.map logEv) ++ (errs.take 1).map errEv ++ direct after ++ (errs.drop 1).map errEv

/-! ## The state -/

/-- The label of an effect that sets `document.title`. -/
def titleLabel : Nat := 4294967294

/-- The label of a `$effect.pre` that stands for the effect that calls the `update` of an action. -/
def updateLabel : Nat := 4294967293

/-- The label of the effect that says when the action with an argument has run. -/
def startLabel : Nat := 4294967296

/-- For each action with an `update` function, the value of its last call (use.update.comparison). -/
abbrev Ups := List (Tag × Val)

/-- The machine with the document: the overrides, `document.title`, the element that has the focus, and the calls of
    `update`. -/
structure StY where
  st : Pkg00Front22.St
  ovs : List (Key × Ov) := []
  title : Option String := none
  focus : Option Key := none
  ups : Ups := []

/-- The elements of the target, each before its ancestors. -/
def StY.rows (s : StY) : List (List El) := match s.st.tree with
  | some n => Nd.rows [] 0 [] n
  | none => []

/-- The nodes of the target, without comments, with the names of the machine. -/
def StY.raw (s : StY) : List (DNode Unit) := match s.st.tree with
  | some n => liveL true n.dom
  | none => []

/-- The key of the element number `i` of the target. -/
def StY.keyAt (s : StY) (i : Nat) : Option Key := (inTarget s.rows)[i]?.bind fun r => r.head?.map (·.key)

/-- The overrides of the element number `i` of the target. -/
def StY.ovsAt (s : StY) (i : Nat) : List Ov := match s.keyAt i with
  | some k => (s.ovs.filter (·.1 = k)).map (·.2)
  | none => []

/-- The nodes of the target with what the user gave to them. -/
def StY.now (s : StY) : List (DNode Unit) := stampL s.ovsAt 0 s.raw

/-- The children of the target. -/
def StY.body (s : StY) : List (DNode Unit) := cliL s.now

/-- The watched properties of each element of the target. -/
def StY.props (s : StY) : List (List (String × Option String)) := propsL s.now

mutual
/-- The contents of the `<svelte:head>` elements, each with the version of its branch or instance; the content of one inside another comes after
    it (svelte-head.hoisted). -/
def Nd.heads (b : Nat) : Nd → List (Nat × List (DNode Unit))
  | .text _ => []
  | .el tag _ _ kids => (if tag.name = headTag then [(b, liveL true (domL kids))] else []) ++ headsL b kids
  | .blk _ _ _ _ _ _ items => headsL b items
  | .item _ born s _ kids => if s then headsL born kids else []
  | .inst _ born _ tpl _ => headsL born tpl

/-- `Nd.heads` of each node. -/
def headsL (b : Nat) : List Nd → List (Nat × List (DNode Unit))
  | [] => []
  | n :: ns => Nd.heads b n ++ headsL b ns
end

/-- The contents of the `<svelte:head>` elements in the order in which they were created: each is put at the end of `document.head`
    (svelte-head.client.insert). -/
def StY.headPieces (s : StY) : List (List (DNode Unit)) := match s.st.tree with
  | some n => ((Nd.heads 0 n).mergeSort fun a b => a.1 ≤ b.1).map (·.2)
  | none => []

/-- The content of `document.head`. -/
def StY.head (s : StY) : List (DNode Unit) := cliL s.headPieces.flatten

/-- The element with the focus, by its number in the target (attr.runtime.autofocus). -/
def StY.focused (s : StY) : Option Nat := s.focus.bind fun k => (inTarget s.rows).findIdx? fun r => r.head?.any (·.key = k)

/-! ## Operations -/

/-- The elements of the target with their `value` and whether they are checked; for a `details` element whether it is
    open, and for a media element whether it is muted. -/
def StY.values (s : StY) : List (Option El × Option String × Bool) :=
  (elemsL s.now).zipIdx.map fun x => (((inTarget s.rows)[x.2]?).bind List.head?, propOf x.1.1 x.1.2.1 x.1.2.2 "value",
    (propOf x.1.1 x.1.2.1 x.1.2.2 (if x.1.1 = "details".toList then "open" else if x.1.1 = "video".toList || x.1.1 = "audio".toList then "muted" else "checked")).isSome)
where
  /-- The name, the attributes and the content of each element, in document order. -/
  elemsN : DNode Unit → List (Str × List (Str × Str) × List (DNode Unit))
    | .element _ n as _ cs => (n, as, cs) :: elemsL cs
    | _ => []
  /-- `elemsN` of each node. -/
  elemsL : List (DNode Unit) → List (Str × List (Str × Str) × List (DNode Unit))
    | [] => []
    | n :: ns => elemsN n ++ elemsL ns

/-- The first variable that a function sets. -/
def setOf (f : List CAct) : Option Src := f.findSome? fun a => match a with
  | .set s _ => some s
  | _ => none

/-- A String of digits as a number (ToNumber); undefined for the empty one. -/
def numOf (s : String) : Val := match s.toNat? with
  | some n => .num n
  | none => .undef

/-- The values of the checked inputs of the group of the element, once each, in document order (bind.group.checkbox, bind.group.order):
    those whose binding sets the same variable. -/
def groupOf (s : StY) (me : El) : List Nat :=
  let src := fun (x : El) => (x.fns "change" false false).findSome? setOf
  let mine := (s.values.findSome? fun x => if (x.1.map (·.key)) = some me.key then some x else none)
  let all := (s.values.filterMap fun x => match x.1 with
    | some y => if (effOf y.attrs "group").isSome && src y = src me && x.2.2 then (x.2.1.getD "").toNat? else none
    | none => none).eraseDups
  match mine with
  | some (_, v, false) => all.filter fun n => some n != (v.getD "").toNat?
  | _ => all

/-- What a handler reads of the event `e` (`Fld`) at a station. -/
def fieldsOf (s : StY) (e : Event) : Fields := fun st prevented k =>
  let me := st.key.bind fun k => s.values.find? fun x => (x.1.map (·.key)) = some k
  let target := match e.on with
    | .el i => s.values[i]?
    | _ => none
  let global := match e.on with
    | .body => "<body>"
    | .document => "<document>"
    | .window => "<window>"
    | .el _ => ""
  let value := fun (x : Option (Option El × Option String × Bool)) => ((x.bind (·.2.1)).getD "")
  match Fld.all[k]? with
  | some .type => .str e.type
  | some .prevented => .bool prevented
  | some .target => .str ((target.bind (·.1)).elim global (·.name.name))
  | some .current => .str st.name
  | some (.value true) => .str (value me)
  | some (.value false) => .str (value target)
  | some .number => numOf (value me)
  | some .checked => .bool (me.elim false (·.2.2))
  | some .group => .list ((me.bind (·.1)).elim [] (groupOf s))
  | none => .undef

/-- The event types whose listeners are passive (sec-event-listener-options). -/
def passiveTypes : List String := ["touchstart", "touchmove"]

/-- The calls for an event. -/
def fire (s : StY) (e : Event) : Acc := runSts (fieldsOf s e) (passiveTypes.contains e.type) (stations e s.rows) ⟨s.st.S, {}, []⟩

/-- An operation from outside: an event; the user gives the property `prop` of the element number `i` of the target a value (nothing for a
    Boolean that is false), which dispatches an event of the type `type`; a write by other code; `flushSync()` and the microtasks after it;
    `unmount`. -/
inductive OpY where
  | event (e : Event)
  | user (i : Nat) (prop : String) (val : Option String) (type : String)
  | write (s : Src) (v : Val)
  | flush (k : Nat)
  | unmount
deriving Repr

/-- The last title that the effects gave, if there is one. -/
def titleIn (evs : List Ev) : Option String := (evs.filterMap fun e => match e with
  | .log (some _) l v => if l = titleLabel then some v.text else none
  | _ => none).getLast?

/-- The side effects that the user sees: an effect sees the nodes of the client; those that stand for the title are left out. Of an
    effect that stands for `update`, only the call is shown: not when the effect is created, nor before the effect has run in which the action is called (`startLabel`: `update` is known only
    then), and later if it was not called yet or the value is not that of the last call (use.update, use.update.comparison). -/
def seenEvs (us : Ups) : List Ev → Ups × List Ev
  | .stop t l :: .pre t' l' :: .log o n v :: es =>
    if l = updateLabel ∧ t = t' ∧ l' = updateLabel then
      if (t, v) ∈ us ∨ ¬ us.any (·.1 = (t.1, startLabel)) then seenEvs us es
      else let r := seenEvs ((t, v) :: us.filter (·.1 ≠ t)) es; (r.1, .log o n v :: r.2)
    else if l = updateLabel then seenEvs us (.pre t' l' :: .log o n v :: es)
    else let r := seenEvs us (.pre t' l' :: .log o n v :: es); (r.1, .stop t l :: r.2)
  | .pre t l :: .log o n v :: es =>
    if l = updateLabel then seenEvs (us.filter (·.1.1 ≠ t.1)) es else let r := seenEvs us (.log o n v :: es); (r.1, .pre t l :: r.2)
  | .run t l d :: es => let r := seenEvs (if l = startLabel then ((t.1, startLabel), .undef) :: us else us) es; if hides (.run t l d) then r else (r.1, .run t l (cliL (liveL true d)) :: r.2)
  | e :: es => let r := seenEvs us es; if hides e then r else (r.1, e :: r.2)
  | [] => (us, [])
where
  /-- An event of an effect that the source does not have. -/
  hides : Ev → Bool
    | .log _ l _ | .run _ l _ | .stop _ l | .pre _ l => l = titleLabel || l = updateLabel || l = startLabel

/-- The override after a flush, for the element with these attributes and this content. A binding of `value` has written the property if the value
    that the user gave is not the bound one (bind.value.resync), or for a number, not the same number (bind.value.number-same); other
    effects have written it if their value is another one (attr.runtime.update), which `Ov.holds` says. -/
def Ov.keep (n : Str) (as : List (Str × Str)) (cs : List (DNode Unit)) (o : Ov) : Option Ov :=
  if o.prop = "value" ∧ n ≠ "select".toList then
    match attrOf as (propName .bound "value"), attrOf as (propName .number "value") with
    | none, none => if o.holds n as cs then some o else none
    | _, some v => if numOf (o.val.getD "") = numOf v then some { o with base := some v } else none
    | some _, none => none
  else if o.holds n as cs then some o else none

/-- The binding of this property has run again in the flush after `old`: its effect has read other versions. It writes the property then, also
    if the bound value is the same as before (sec-bindproperty); an attribute writes it only for another value. -/
def reran (old s : StY) (k : Key) (prop : String) : Bool :=
  let deps := fun (s : StY) => (inTarget s.rows).findSome? fun r => r.head?.bind fun x => if x.key = k then
      some (x.deps.filter fun d => [prop, if prop = "checked" then "group" else prop].any fun p => d.1 = propName .bound p)
    else none
  decide (deps old ≠ deps s)

/-- The overrides after a flush: those of elements that are still there, and that no effect has replaced. -/
def resync (old s : StY) : List (Key × Ov) := s.ovs.filterMap fun o =>
  match ((inTarget s.rows).findIdx? fun r => r.head?.any (·.key = o.1)).bind fun i => (StY.values.elemsL s.raw)[i]? with
  | some (n, as, cs) => if reran old s o.1 o.2.prop then none else (o.2.keep n as cs).map fun x => (o.1, x)
  | none => none

/-- The focus after new elements were created: it stays, and if no element has it, the first new element with `autofocus` gets it. `old`
    are the elements before. -/
def refocus (s : StY) (old : List Key) : Option Key :=
  let xs := (inTarget s.rows).filterMap List.head?
  let kept := s.focus.filter fun k => xs.any (·.key = k)
  kept.or ((xs.find? fun x => !old.contains x.key && (attrOf x.attrs "autofocus").isSome).map (·.key))

/-- The keys of the elements of the target. -/
def StY.keys (s : StY) : List Key := (inTarget s.rows).filterMap fun r => r.head?.map (·.key)

/-- An event: the signals after the calls, and the marks of all writes. -/
def fireSt (s : StY) (e : Event) : StY × List Ev :=
  let a := fire s e
  let ws := (runFn none true a.done s.st.S).ws
  ({ s with st := { s.st with S := a.S, tree := s.st.tree.map fun n => n.map (markM .out s.st.S ws) } }, seenParts a.parts)

/-- The user gives a property a value. -/
def StY.give (s : StY) (i : Nat) (prop : String) (val : Option String) : StY :=
  match s.keyAt i, (elemAt s.raw i) with
  | some k, some (n, as, cs) =>
    { s with ovs := (s.ovs.filter fun o => o.1 ≠ k ∨ o.2.prop ≠ prop) ++ [(k, ⟨prop, val, propOf n as cs prop, optsL cs⟩)] }
  | _, _ => s
where
  /-- The element number `i`. -/
  elemAt (ns : List (DNode Unit)) (i : Nat) : Option (Str × List (Str × Str) × List (DNode Unit)) := (StY.values.elemsL ns)[i]?

/-- An operation: the new state, the side effects, and whether it ended. -/
def opY (o : OpY) (s : StY) : (StY × List Ev) × Bool :=
  match o with
  | .event e => (fireSt s e, true)
  | .user i p v t => (fireSt (s.give i p v) ⟨.el i, t, true⟩, true)
  | .write x v => let r := opRun (.write x v) s.st; (({ s with st := r.1.1 }, []), true)
  | .flush k =>
    let r := opRun (.flush k) s.st
    let s1 : StY := { s with st := r.1.1, title := (titleIn r.1.2).or s.title }
    let s2 : StY := { s1 with ovs := resync s s1 }
    let e := seenEvs s.ups r.1.2
    (({ s2 with focus := refocus s2 s.keys, ups := e.1 }, e.2), r.2)
  | .unmount => let r := opRun .unmount s.st; (({ s with st := r.1.1, ovs := [], focus := none }, (seenEvs s.ups r.1.2).2), true)

/-- A step as the user sees it: the side effects, the children of the target, the properties of its elements, `document.head`,
    `document.title` and the element with the focus. -/
structure Step' where
  evs : List Ev
  body : List (DNode Unit)
  props : List (List (String × Option String))
  head : List (DNode Unit)
  title : Option String
  focus : Option Nat

/-- What the user sees of a state after the side effects `evs`. -/
def StY.see (s : StY) (evs : List Ev) : Step' := ⟨evs, s.body, s.props, s.head, s.title, s.focused⟩

/-- The operations one after the other. -/
def opsY : List OpY → StY → (StY × List Step') × Bool
  | [], s => ((s, []), true)
  | o :: os, s =>
    let r := opY o s
    if r.2 then
      let y := opsY os r.1.1
      ((y.1.1, r.1.1.see r.1.2 :: y.1.2), y.2)
    else ((r.1.1, []), false)

/-- The state after `mount` or `hydrate`. -/
def startY (r : Pkg00Front22.St × List Ev) : StY × List Ev :=
  let s : StY := { st := r.1 }
  let e := seenEvs [] r.2
  ({ s with focus := refocus s [], ups := e.1 }, e.2)

/-- A component on the client: `mount`, then the operations. -/
def runY (p : App) (ops : List OpY) : (StY × List Step') × Bool :=
  let m := startY (Pkg00Front22.mountApp p)
  let r := opsY ops m.1
  ((r.1.1, m.1.see m.2 :: r.1.2), r.2)

/-! ## What a dispatch does to the signals -/

theorem runHs_done (F : Fields) (pas : Bool) (st : Station) (S0 : Sto) : ∀ (fs : List (List CAct)) (a : Acc),
    a.S = (runFn none true a.done S0).S → (runHs F pas st fs a).S = (runFn none true (runHs F pas st fs a).done S0).S
  | [], a, h => h
  | f :: fs, a, h => by
    simp only [runHs]
    split
    · exact h
    · refine runHs_done F pas st S0 fs _ ?_
      simp only [Acc.done, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h ⊢
      rw [(runFn_append none _ _ S0).1, ← h]
      exact exec_done (F st) pas f 0 a.q a.S

theorem runSts_done (F : Fields) (pas : Bool) (S0 : Sto) : ∀ (sts : List Station) (a : Acc),
    a.S = (runFn none true a.done S0).S → (runSts F pas sts a).S = (runFn none true (runSts F pas sts a).done S0).S
  | [], a, h => h
  | st :: sts, a, h => by
    simp only [runSts]
    split
    · exact h
    · exact runSts_done F pas S0 sts _ (runHs_done F pas st S0 st.fns a h)

/-- **What an event does to the signals** is what one function with the statements `done` does. -/
theorem fire_done (s : StY) (e : Event) : (fire s e).S = (runFn none true (fire s e).done s.st.S).S :=
  runSts_done _ _ _ _ _ rfl

/-! ## The rules of a dispatch -/

/-- What the calls add: the functions that ran, in order, with the signals and the event that each found. -/
inductive Calls (F : Fields) (pas : Bool) (st : Station) : List (List CAct) → Acc → Acc → Prop
  | nil {a : Acc} : Calls F pas st [] a a
  | cut {f : List CAct} {fs : List (List CAct)} {a : Acc} : a.q.now = true → Calls F pas st (f :: fs) a a
  | call {f : List CAct} {fs : List (List CAct)} {a b : Acc} : a.q.now = false →
      Calls F pas st fs ⟨(exec (F st) pas 0 f a.q a.S).S, (exec (F st) pas 0 f a.q a.S).q,
        a.parts ++ [⟨(exec (F st) pas 0 f a.q a.S).done, visible (runFn none true (exec (F st) pas 0 f a.q a.S).done a.S).evs,
          (exec (F st) pas 0 f a.q a.S).err, st.deleg⟩]⟩ b → Calls F pas st (f :: fs) a b

/-- The way of an event: a station whose turn comes when the propagation is stopped, and all after it, call nothing
    (https://dom.spec.whatwg.org/#concept-event-listener-invoke). -/
inductive Way (F : Fields) (pas : Bool) : List Station → Acc → Acc → Prop
  | nil {a : Acc} : Way F pas [] a a
  | stopped {st : Station} {sts : List Station} {a : Acc} : a.q.stop = true → Way F pas (st :: sts) a a
  | node {st : Station} {sts : List Station} {a b c : Acc} : a.q.stop = false → Calls F pas st st.fns a b → Way F pas sts b c →
      Way F pas (st :: sts) a c

theorem runHs_calls (F : Fields) (pas : Bool) (st : Station) : ∀ (fs : List (List CAct)) (a : Acc), Calls F pas st fs a (runHs F pas st fs a)
  | [], _ => .nil
  | f :: fs, a => by
    simp only [runHs]
    split
    · rename_i h; exact .cut h
    · rename_i h; exact .call (by simpa using h) (runHs_calls F pas st fs _)

/-- **The dispatch of an event** (event.delegate.path-order, event.delegate.stop, event.delegate.errors): the functions of its
    stations are called in order, an error of one does not keep the others from being called, `stopPropagation` ends the way after the
    node, and `stopImmediatePropagation` at once. -/
theorem fire_way (s : StY) (e : Event) :
    Way (fieldsOf s e) (passiveTypes.contains e.type) (stations e s.rows) ⟨s.st.S, {}, []⟩ (fire s e) := by
  unfold fire
  generalize stations e s.rows = sts
  generalize (⟨s.st.S, {}, []⟩ : Acc) = a
  induction sts generalizing a with
  | nil => exact .nil
  | cons st sts ih =>
    simp only [runSts]
    split
    · rename_i h; exact .stopped h
    · rename_i h; exact .node (by simpa using h) (runHs_calls _ _ st st.fns a) (ih _)

/-- **Delegated handlers below a disabled element** (event.delegate.disabled): for an event on the element `x`, the mount target calls no
    handler of a disabled element around `x`, but those of `x` itself also if it is disabled. -/
theorem disabled_skip {e : Event} {rows : List (List El)} {i : Nat} {x : El} {up : List El} (hi : e.on = .el i)
    (hx : (inTarget rows)[i]? = some (x :: up)) (hb : e.bubbles = true) :
    (stations e rows).filter (·.deleg) = (x :: up.filter fun y => !y.disabled).map fun y =>
      (⟨y.name.name, some y.key, true, y.fns e.type false true, false⟩ : Station) := by
  have h1 : ∀ (cap : Bool) (l : List String), (l.map (globalAt rows e.type cap)).filter (·.deleg) = [] := fun cap l =>
    List.filter_eq_nil_iff.mpr fun s hs => by obtain ⟨n, _, rfl⟩ := List.mem_map.mp hs; simp [globalAt]
  have h2 : ∀ (cap : Bool) (l : List El), (l.map fun y => (⟨y.name.name, some y.key, false, y.fns e.type cap false, cap⟩ : Station)).filter (·.deleg) = [] :=
    fun cap l => List.filter_eq_nil_iff.mpr fun s hs => by obtain ⟨n, _, rfl⟩ := List.mem_map.mp hs; simp
  have h3 : ∀ l : List El, (l.map fun y => (⟨y.name.name, some y.key, true, y.fns e.type false true, false⟩ : Station)).filter (·.deleg) =
      l.map fun y => (⟨y.name.name, some y.key, true, y.fns e.type false true, false⟩ : Station) :=
    fun l => List.filter_eq_self.mpr fun s hs => by obtain ⟨n, _, rfl⟩ := List.mem_map.mp hs; rfl
  unfold stations
  simp only [hi, hx, hb, ite_true]
  rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append, h1, h1, h2, h2, h3]
  simp

/-- The special elements with a name, in document order. -/
def namedAs (n : String) (rows : List (List El)) : List El := rows.filterMap fun r => match r with
  | x :: _ => if x.name.name = n then some x else none
  | [] => none

/-- **The order of the listeners of a special element** (event.special.parent-first): the listeners of the window, the document and the body
    are those of all special elements in the document, each once, and an element that was created earlier comes before one that was created
    later, wherever they are in the document. -/
theorem globals_ok (n : String) (rows : List (List El)) : (globals n rows).Perm (namedAs n rows) ∧
    (globals n rows).Pairwise fun a b => a.key.1.2 ≤ b.key.1.2 := by
  refine ⟨List.mergeSort_perm _ _, ?_⟩
  have := List.pairwise_mergeSort (le := fun a b : El => decide (a.key.1.2 ≤ b.key.1.2))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (namedAs n rows)
  exact this.imp fun h => by simpa using h

/-! ## What a flush keeps of the user's inputs -/

/-- **A binding of `value` shows the bound value again** after the event was handled (bind.value.resync): nothing is left of what the
    user gave. -/
theorem keep_bound {n : Str} {as : List (Str × Str)} (cs : List (DNode Unit)) {o : Ov} {v : String} (hp : o.prop = "value")
    (hn : n ≠ "select".toList) (hb : attrOf as (propName .bound "value") = some v) (hk : attrOf as (propName .number "value") = none) :
    o.keep n as cs = none := by
  simp only [Ov.keep, hp, ne_eq, hn, not_false_eq_true, and_self, ite_true, hb, hk]

/-- **Another text of the same number stays** (bind.value.number-same), and one of another number does not. -/
theorem keep_number {n : Str} {as : List (Str × Str)} (cs : List (DNode Unit)) {o : Ov} {v : String} (hp : o.prop = "value")
    (hn : n ≠ "select".toList) (hk : attrOf as (propName .number "value") = some v) :
    (o.keep n as cs).map (·.val) = if numOf (o.val.getD "") = numOf v then some o.val else none := by
  simp only [Ov.keep, hp, ne_eq, hn, not_false_eq_true, and_self, ite_true, hk]
  cases attrOf as (propName .bound "value") <;> (split <;> rfl)

/-- **Without a binding what the user gave stays as long as the value of the attribute does** (attr.runtime.update). -/
theorem keep_plain {n : Str} {as : List (Str × Str)} (cs : List (DNode Unit)) (o : Ov) (hb : attrOf as (propName .bound "value") = none)
    (hk : attrOf as (propName .number "value") = none) : o.keep n as cs = if o.holds n as cs then some o else none := by
  simp only [Ov.keep, hb, hk, ite_self]

/-! ## The state stays good -/

/-- The state of the machine inside. -/
def YOk (t : Tm) (s : StY) : Prop := StOk t s.st

theorem fire_ok {t : Tm} {s : StY} (h : YOk t s) (e : Event) : YOk t (fireSt s e).1 := by
  obtain ⟨hw, hn⟩ := h
  obtain ⟨g1, _, g3, _⟩ := runFn_ok none true (fire s e).done s.st.S hw
  have hS : (fire s e).S = _ := fire_done s e
  refine ⟨by simp only [fireSt, hS]; exact g1.wf hw, fun n hm => ?_⟩
  simp only [fireSt] at hm ⊢
  cases ht : s.st.tree with
  | none => rw [ht] at hm; cases hm
  | some n0 =>
    rw [ht] at hm; cases hm
    rw [hS]
    exact inv_map (hn n0 ht) (g1.wf hw) (mark_ok (by simp) hw g1) (keep_gets g1 g3)

theorem opY_ok {t : Tm} {s : StY} (h : YOk t s) (o : OpY) : YOk t (opY o s).1.1 := by
  cases o with
  | event e => exact fire_ok h e
  | user i p v ty =>
    have : YOk t (s.give i p v) := by unfold StY.give; split <;> exact h
    exact fire_ok this _
  | write x v => exact (op_ok h (.write x v)).1
  | flush k => exact (op_ok h (.flush k)).1
  | unmount => exact (op_ok h .unmount).1

/-- A state that the component reaches with the operations of the user. -/
inductive ReachedY (p : App) : StY → Prop
  | start : ReachedY p (startY (Pkg00Front22.mountApp p)).1
  | op {s : StY} (o : OpY) : ReachedY p s → ReachedY p (opY o s).1.1

theorem reachY_ok {p : App} {s : StY} (h : ReachedY p s) : YOk p.tm s := by
  induction h with
  | start => exact mount_ok p
  | op o _ ih => exact opY_ok ih o

/-- **Any component after a flush** (conformance.runtime.client): in every state that a component reaches with events, inputs of the user,
    writes and flushes, a flush that ends leaves the tree settled: the DOM, the effects and the handlers are those of the source for the
    current values. -/
theorem settled_y {p : AppX} {s : StY} (h : ReachedY p.lower s) {n : Nd} (hn : s.st.tree = some n) (k : Nat)
    (he : (opY (.flush k) s).2 = true) : ∃ n', (opY (.flush k) s).1.1.st.tree = some n' ∧
      Settled p.lower.tm (opY (.flush k) s).1.1.st.S n' := by
  obtain ⟨g1, g2⟩ := flush_ok k k ((reachY_ok h).2 n hn)
  simp only [opY, opRun, hn] at he ⊢
  exact ⟨_, rfl, settled_ok g1 (g2 he)⟩

/-- **The document and the properties of the elements after a flush** (conformance.runtime.client, attr.runtime.update, bind.value.initial,
    bind.checked.initial, bind.group.checkbox, bind.select.single): the nodes of the target and the properties of the elements are the
    views of what the source means for the current values, with what the user gave to the elements where that holds (`Ov.holds`). -/
theorem page_y {p : AppX} {s : StY} (h : ReachedY p.lower s) {n : Nd} (hn : s.st.tree = some n) (k : Nat)
    (he : (opY (.flush k) s).2 = true) :
    let s' := (opY (.flush k) s).1.1
    s'.raw = liveL true (p.sem (seeA s'.st.S)).dom ∧ (p.sem (seeA s'.st.S)).cur ∧
      s'.body = cliL (stampL s'.ovsAt 0 (liveL true (p.sem (seeA s'.st.S)).dom)) ∧
      s'.props = propsL (stampL s'.ovsAt 0 (liveL true (p.sem (seeA s'.st.S)).dom)) := by
  obtain ⟨n', h1, h2⟩ := settled_y h hn k he
  obtain ⟨d, c, _⟩ := settled_source h2
  have hr : ((opY (.flush k) s).1.1).raw = liveL true (p.sem (seeA (opY (.flush k) s).1.1.st.S)).dom := by
    simp only [StY.raw, h1, d]
  exact ⟨hr, c, by simp only [StY.body, StY.now, hr], by simp only [StY.props, StY.now, hr]⟩

/-- Without inputs of the user the document is the view of the source alone. -/
theorem page_plain {s : StY} (h : s.ovs = []) : s.body = cliL s.raw ∧ s.props = propsL s.raw := by
  have : s.ovsAt = fun _ => [] := by
    funext i; unfold StY.ovsAt; split
    · simp [h]
    · rfl
  simp only [StY.body, StY.props, StY.now, this, stamp_none, and_self]

/-- **An event on any component** (conformance.runtime.client, sec-event-attributes-client): the `$state` variables have the values that the
    statements of the functions give that were called (`Acts`, `fire_way`), and no other effect of the component runs. -/
theorem event_y {t : Tm} {s : StY} (h : YOk t s) (e : Event) :
    Acts s.st.S (fire s e).done (logged (runFn none true (fire s e).done s.st.S).evs) (fireSt s e).1.st.S := by
  have := fn_acts none (fire s e).done s.st.S h.1
  simp only [fireSt, fire_done]
  exact this

/-- What the user sees of the DOM does not change by an event. -/
theorem event_dom (s : StY) (e : Event) : (fireSt s e).1.raw = s.raw := by
  simp only [StY.raw, fireSt]
  cases s.st.tree with
  | none => rfl
  | some n => simp only [Option.map_some, dom_map (same_mark _ _ _)]

end SvelteSSR.Pkg00Front25
