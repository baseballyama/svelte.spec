/-
  Annex D.6 (SvelteRender), work package 16-special-elements-09: `<svelte:element>` on the client, next
  to regular elements, `#if` blocks and error boundaries: creation, change of the tag, directives and the
  checks of development mode (sec-svelte-element-client), and these checks on the server.

  * `stepN`, `stepL` instantiate a node (no instance before) or update its instance in a new scope. An
    exception ends a computation (`M`); the calls that the effects make are recorded (`Act`).
  * A regular element applies its attributes one by one with ApplyAttribute (`regActs`,
    sec-applyattribute). The element of a `<svelte:element>` applies them with ApplySpreadAttributes
    (`Unify.Spread.apply`, sec-applyspreadattributes), and its classes and styles with the rules for a
    spread attribute (`attrsOf`). These are different functions; `Pkg16SpecialElements09Attrs.lean` proves
    when they agree.
  * `Page` is a mounted component: its instance, the variables that `bind:this` assigns, and the log of the
    calls. `step` is a change of the scope followed by a flush, an assignment by user code, or the unmount.
  * `srvN`, `srvL` are server rendering, without the attributes.

  JavaScript, the DOM standard's test for names and the property setters of an element are oracles
  (`World`). See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Attrs
import SvelteRender.UnifySpread
import SvelteSSR.Basic

namespace SvelteRender.Pkg16SpecialElements09

open SvelteCore
open SvelteRender.Unify.Spread (SO EK ElS performAll apply)
open SvelteRender.BindEventsExt.Markup (Obj oget)

/-! ## Oracles -/

/-- What the model takes from JavaScript and the DOM: the evaluation of expressions and the operations on
    values (`C`, `O`); the facts of an element with a namespace and a local name (`facts`: whether it is a
    custom element, its property setters); the property attribute names (sec-attribute-runtime-client);
    whether the DOM accepts a String as the name of an element (DOM, createElement), and the exception
    that it throws otherwise; the runtime error `svelte_element_invalid_this_value`; the names that server
    rendering accepts, and its error for another one (svelte-element.server.invalid-tag); and whether the
    component is compiled in development mode. -/
structure World (V : Type) where
  C : RCtx V
  O : SO V
  facts : Ns → String → EK
  isProp : String → Bool
  valid : String → Bool
  domErr : String → V
  thisErr : V
  srvValid : String → Bool
  srvErr : String → V
  dev : Bool

/-! ## Templates -/

/-- An item of a start tag, in source order: an attribute, event attribute, `class:` or `style:` directive
    (`RAttr`), a `use:` directive with its action and parameter, an attach tag, `bind:this` with the
    variable that it assigns, or an `in:` directive, local or global. -/
inductive Item where
  | tag (a : RAttr)
  | use (f : Js) (arg : Option Js)
  | attach (e : Js)
  | bindThis (x : String)
  | intro (f : Js) (glob : Bool)

/-- A node of a template: a text run; a node that renders nothing (white space that is removed, or a
    comment), which counts as content (sec-createsvelteelement step 1.c); a regular element;
    `<svelte:element>` with its static namespace and tag expression; an `#if` block without else; and
    `<svelte:boundary>` with the parameter and the content of its `failed` snippet. -/
inductive Node where
  | text (ps : List TPart)
  | blank
  | el (ns : Ns) (tag : String) (items : List Item) (kids : List Node)
  | dyn (ns : Ns) (te : Js) (items : List Item) (kids : List Node)
  | ifb (test : Js) (body : List Node)
  | bound (kids : List Node) (failed : Option (String × List Node))

/-! ## Effects -/

/-- An observable call that an effect makes, or a warning. `use`, `update`, `destroy`: an action with the
    element (its number) and the parameter, the `update` method of what it returned, and the `destroy`
    method (sec-applyaction). `attach`, `detach`: an attachment, and the function that it returned
    (sec-applyattachment). `bind`, `unbind`: BindThis and its teardown (sec-bindthis). `intro`: the
    transition function of an intro (sec-maybescheduleintro). -/
inductive Act (V : Type) where
  | warn (code : String)
  | destroy (id : Nat) (f : V)
  | detach (id : Nat) (f : V)
  | unbind (id : Nat) (x : String)
  | update (id : Nat) (f : V) (arg : V)
  | use (id : Nat) (f : V) (arg : Option V)
  | attach (id : Nat) (f : V)
  | bind (id : Nat) (x : String)
  | intro (id : Nat) (f : V)

/-- When an act happens in a flush (sec-processbatch): 0 while the block effects run (warnings and
    teardowns), 1 for action update effects, 2 for user effects. -/
def Act.phase {V : Type} : Act V → Nat
  | .warn _ | .destroy .. | .detach .. | .unbind .. => 0
  | .update .. => 1
  | _ => 2

/-- Whether the act is a warning. -/
def Act.isWarn {V : Type} : Act V → Bool
  | .warn _ => true
  | _ => false

/-- Whether the act is an intro. -/
def Act.isIntro {V : Type} : Act V → Bool
  | .intro .. => true
  | _ => false

/-- What an item keeps of its last run: the action and its parameter, or the attachment. -/
inductive Eff (V : Type) where
  | use (f : V) (arg : Option V)
  | att (f : V)
  | other

/-! ## Computations -/

/-- The outcome of a computation: its result or the exception that ended it, the number of the next element,
    and the acts so far. -/
structure Res (V α : Type) where
  val : Except (Err V) α
  next : Nat
  acts : List (Act V)

/-- A computation that instantiates or updates: it reads the number of the next element. -/
def M (V α : Type) := Nat → Res V α

/-- An exception ends the computation (the `?` of sec-algorithm-completions). -/
instance {V : Type} : Monad (M V) where
  pure a := fun n => ⟨.ok a, n, []⟩
  bind x f := fun n => match x n with
    | ⟨.ok a, m, l⟩ => let r := f a m; ⟨r.val, r.next, l ++ r.acts⟩
    | ⟨.error e, m, l⟩ => ⟨.error e, m, l⟩

variable {V : Type}

/-- An evaluation. -/
def lift {α : Type} (x : R V α) : M V α := fun n => ⟨x, n, []⟩

/-- Record acts. -/
def emit (l : List (Act V)) : M V Unit := fun n => ⟨.ok (), n, l⟩

/-- The number of a new element. -/
def fresh : M V Nat := fun n => ⟨.ok n, n + 1, []⟩

/-! ## The attributes of an element -/

/-- The attributes of a start tag other than `class`, `style` and event attributes. -/
def general (items : List Item) : List (String × AVal) :=
  items.filterMap fun
    | .tag (.attr k a) => some (k, a)
    | _ => none

/-- The `class` and `style` attributes, the event attributes and the `class:` and `style:` directives. -/
def others (items : List Item) : List RAttr :=
  items.filterMap fun
    | .tag (.attr ..) => none
    | .tag a => some a
    | _ => none

/-- An attribute without a value or with a text value (attr.runtime.static). -/
def isStatic : AVal → Bool
  | .bool | .text _ => true
  | _ => false

section
variable (W : World V)

/-- The value of an attribute: for an element with a spread attribute, and so for `<svelte:element>`,
    EvaluateAttributeValue (sec-applyspreadattributes step 2.b); for a regular element an attribute without a
    value has the empty String (attr.runtime.static). -/
def genVal (dyn : Bool) (sc : Scope V) (a : AVal) : R V V :=
  match dyn, a with
  | false, .bool => pure W.O.empty
  | _, _ => attrValue W.C sc a

/-- The values of the attributes, in source order. -/
def evalGen (dyn : Bool) (sc : Scope V) : List (String × AVal) → R V (List (String × AVal × V))
  | [] => pure []
  | (k, a) :: as => do
    let v ← genVal W dyn sc a
    let vs ← evalGen dyn sc as
    pure ((k, a, v) :: vs)

/-- ApplyAttribute for an attribute of a regular element that is not `class`, `style` or an event attribute
    (sec-applyattribute steps 3 to 14, attr.runtime.static), as operations on the element; for a custom
    element that is defined, SetCustomElementData (sec-setcustomelementdata). -/
def regActs (E : EK) (k : String) (a : AVal) (v : V) : List (Unify.Spread.Act V) :=
  let n := E.norm k
  if E.custom then
    if E.hasSetter n then [.setProp n v]
    else if W.O.nullish v then [.removeAttr k] else [.setAttr n v]
  else if n == "autofocus" then (if W.O.truthy v then [.autofocus v] else [])
  else if n == "muted" then [.setProp n v]
  else if isStatic a then [.setAttr n v]
  else if n == "value" then [.setProp n (if W.O.nullish v then W.O.empty else v)]
  else if n == "selected" then (if W.O.truthy v then [.setAttr n W.O.empty] else [.removeAttr k])
  else if n == "checked" || n == "defaultValue" || n == "defaultChecked" || W.isProp n then [.setProp n v]
  else if W.O.nullish v then [.removeAttr k]
  else if !W.O.isStr v && E.hasSetter n then [.setProp n v]
  else [.setAttr n v]

/-- One attribute of a regular element: applied unless its value is the one applied before
    (attr.runtime.update). No value has been applied to a new element, which counts as undefined, except on a
    custom element, whose setters get undefined too (sec-setcustomelementdata). -/
def regKey (E : EK) (prev : Obj V) (s : ElS V) (p : String × AVal × V) : ElS V :=
  if W.O.sameValue p.2.2 ((oget prev p.1).getD W.O.undef) && !(E.custom && (oget prev p.1).isNone) then s
  else performAll s ((regActs W E p.1 p.2.1 p.2.2).map fun a => ⟨p.1, a⟩)

/-- The values that are applied, as an object. -/
def objOf (vs : List (String × AVal × V)) : Obj V := vs.map fun p => (p.1, p.2.2)

/-- The attributes of a start tag, applied to an element: to the element of a `<svelte:element>` (`dyn`) as
    for an element with a spread attribute (sec-createdynamicelement step 3), to a regular element one by
    one. `s` and `prev` are the element and the values applied before. The third result has the classes,
    the styles and the listeners. -/
def applyTag (dyn : Bool) (E : EK) (sc : Scope V) (items : List Item) (s : ElS V) (prev : Obj V) :
    R V (ElS V × Obj V × EData V) := do
  let vs ← evalGen W dyn sc (general items)
  let d ← attrsOf W.C dyn sc (others items)
  if dyn then
    let r := apply W.O E s prev (objOf vs)
    pure (r.1, r.2, d)
  else pure (vs.foldl (regKey W E prev) s, objOf vs, d)

/-! ## Directives -/

/-- Where a node is instantiated: IntrosEnabled (sec-intros-outros), and whether the innermost scoping block
    around it is running for the first time (sec-maybescheduleintro step 2). -/
structure Cx where
  intros : Bool
  first : Bool

/-- The value of an optional parameter expression. -/
def evalArg (sc : Scope V) : Option Js → R V (Option V)
  | none => pure none
  | some a => do
    let v ← W.C.eval sc a
    pure (some v)

/-- One item of the start tag of a new element `id`: what it keeps, and the acts of its effects
    (sec-applyaction, sec-applyattachment, sec-bindthis, sec-maybescheduleintro). -/
def dirNew1 (cx : Cx) (sc : Scope V) (id : Nat) : Item → R V (Eff V × List (Act V))
  | .tag _ => pure (.other, [])
  | .use f a => do
    let fv ← W.C.eval sc f
    let av ← evalArg W sc a
    pure (.use fv av, if W.C.nullish fv then [] else [Act.use id fv av])
  | .attach e => do
    let v ← W.C.eval sc e
    pure (.att v, if W.C.truthy v then [Act.attach id v] else [])
  | .bindThis x => pure (.other, [Act.bind id x])
  | .intro f g => do
    let v ← W.C.eval sc f
    pure (.other, if cx.intros && (g || !cx.first) then [Act.intro id v] else [])

/-- The items of the start tag of a new element, in source order. -/
def dirNew (cx : Cx) (sc : Scope V) (id : Nat) : List Item → R V (List (Eff V) × List (Act V))
  | [] => pure ([], [])
  | i :: is => do
    let r ← dirNew1 W cx sc id i
    let rs ← dirNew cx sc id is
    pure (r.1 :: rs.1, r.2 ++ rs.2)

/-- One item of an element that is kept: the parameter of an action is evaluated again (sec-applyaction step
    1.c), and an attachment that is another value replaces the one before (sec-applyattachment). -/
def dirUpd1 (sc : Scope V) (id : Nat) : Item → Eff V → R V (Eff V × List (Act V))
  | .use _ (some a), .use fv (some old) => do
    let v ← W.C.eval sc a
    pure (.use fv (some v), if W.C.nullish fv || W.C.strictEq v old then [] else [Act.update id fv v])
  | .attach e, .att old => do
    let v ← W.C.eval sc e
    pure (if W.C.strictEq v old then (.att old, []) else
      (.att v, (if W.C.truthy old then [Act.detach id old] else []) ++
        (if W.C.truthy v then [Act.attach id v] else [])))
  | _, e => pure (e, [])

/-- The items of an element that is kept, in source order. -/
def dirUpd (sc : Scope V) (id : Nat) : List Item → List (Eff V) → R V (List (Eff V) × List (Act V))
  | i :: is, e :: es => do
    let r ← dirUpd1 W sc id i e
    let rs ← dirUpd sc id is es
    pure (r.1 :: rs.1, r.2 ++ rs.2)
  | _, _ => pure ([], [])

/-- The teardown of an item (sec-destroyeffect), from what it kept. -/
def dirEnd1 (id : Nat) : Item → Option (Eff V) → List (Act V)
  | .use .., some (.use f _) => if W.C.nullish f then [] else [Act.destroy id f]
  | .attach _, some (.att f) => if W.C.truthy f then [Act.detach id f] else []
  | .bindThis x, _ => [Act.unbind id x]
  | _, _ => []

/-- The teardowns of the items of an element. -/
def dirEnd (id : Nat) : List Item → List (Eff V) → List (Act V)
  | [], _ => []
  | i :: is, es => dirEnd1 W id i es.head? ++ dirEnd id is es.tail

/-! ## Instances -/

/-- An element of the document with what its start tag did: its number (its identity), namespace and local
    name; its attributes and properties, and the values applied last; its classes, styles and listeners;
    and what its directives keep. -/
structure Elem (V : Type) where
  id : Nat
  ns : Ns
  tag : String
  els : ElS V
  prev : Obj V
  data : EData V
  effs : List (Eff V)

/-- The instance of a node. `off`: a `<svelte:element>` that shows nothing; `on t e ks`: one that shows the
    element `e`, created for the tag `t`; `ifb b ks`: an `#if` block that shows its content if `b`;
    `bound f ks`: a boundary, which shows its failed snippet for the exception `e` if `f = some e`. -/
inductive Inst (V : Type) where
  | text (s : String)
  | none
  | el (e : Elem V) (kids : List (Inst V))
  | off
  | on (t : String) (e : Elem V) (kids : List (Inst V))
  | ifb (b : Bool) (kids : List (Inst V))
  | bound (failed : Option V) (kids : List (Inst V))

/-- A new element with its start tag applied (sec-instantiateregularelement, sec-createdynamicelement steps
    2 and 3), and the acts of its directives. -/
def mkElem (cx : Cx) (sc : Scope V) (dyn : Bool) (ns : Ns) (tag : String) (items : List Item) :
    M V (Elem V × List (Act V)) := do
  let id ← fresh
  let r ← lift (applyTag W dyn (W.facts ns tag) sc items ElS.init [])
  let q ← lift (dirNew W cx sc id items)
  pure (⟨id, ns, tag, r.1, r.2.1, r.2.2, q.1⟩, q.2)

/-- An element that is kept, with its start tag applied again. -/
def updElem (sc : Scope V) (dyn : Bool) (items : List Item) (e : Elem V) : M V (Elem V × List (Act V)) := do
  let r ← lift (applyTag W dyn (W.facts e.ns e.tag) sc items e.els e.prev)
  let q ← lift (dirUpd W sc e.id items e.effs)
  pure ({ e with els := r.1, prev := r.2.1, data := r.2.2, effs := q.1 }, q.2)

/-- The element of a regular element: made, or kept. -/
def elemStep (cx : Cx) (sc : Scope V) (ns : Ns) (tag : String) (items : List Item) :
    Option (Elem V × List (Inst V)) → M V (Elem V × List (Act V))
  | some p => updElem W sc false items p.1
  | none => mkElem W cx sc false ns tag items

mutual
/-- The teardowns of a node when its instance is destroyed, in the order of sec-element-directive-destruction-order:
    those of a regular element after its content, those of `<svelte:element>` before. -/
def endN : Node → Inst V → List (Act V)
  | .el _ _ items kids, .el e ks => endL kids ks ++ dirEnd W e.id items e.effs
  | .dyn _ _ items kids, .on _ e ks => dirEnd W e.id items e.effs ++ endL kids ks
  | .ifb _ body, .ifb true ks => endL body ks
  | .bound kids _, .bound none ks => endL kids ks
  | .bound _ (some (_, fs)), .bound (some _) ks => endL fs ks
  | _, _ => []
/-- The teardowns of a fragment. -/
def endL : List Node → List (Inst V) → List (Act V)
  | n :: ns, i :: is => endN n i ++ endL ns is
  | _, _ => []
end

/-- The teardowns of a node that may have no instance yet. -/
def endO (n : Node) : Option (Inst V) → List (Act V)
  | some i => endN W n i
  | none => []

/-! ## `<svelte:element>` -/

/-- Whether an element is shown (`previous` is not null, sec-createsvelteelement step 4.c). -/
def isOn : Option (Inst V) → Bool
  | some (.on ..) => true
  | _ => false

/-- The element shown and its content, if it was created for the tag `t`: UpdateBranchSlot keeps the branch
    of an equal key (sec-createsvelteelement step 4.f). -/
def sameTag (t : String) : Option (Inst V) → Option (Elem V × List (Inst V))
  | some (.on t' e ks) => if t' = t then some (e, ks) else none
  | _ => none

/-- Step 1.b of CreateSvelteElement (sec-createsvelteelement), in development mode: an initial value that is
    truthy and not a String is an error. -/
def checkThis (first : Bool) (v : V) : M V Unit :=
  if W.dev && first && W.C.truthy v && (W.C.string? v).isNone then lift (throw (.js W.thisErr)) else pure ()

/-- Step 1.c of CreateSvelteElement (sec-createsvelteelement), in development mode: the warning for an initial
    value that is a void element name when the element has content (any node). -/
def checkVoid (first : Bool) (t : String) (kids : List Node) : M V Unit :=
  emit (if W.dev && first && SvelteSSR.isVoid t.toList && !kids.isEmpty
    then [Act.warn "dynamic_void_element_content"] else [])

/-- `document.createElement` rejects a String that is not a valid element name (DOM, createElement). -/
def checkName (t : String) : M V Unit :=
  if W.valid t then pure () else lift (throw (.js (W.domErr t)))

/-- Step 4.e of CreateSvelteElement (sec-createsvelteelement): an element that replaces another one is created
    with IntrosEnabled false. -/
def Cx.keep (cx : Cx) (old : Option (Inst V)) : Cx := { cx with intros := cx.intros && !isOn old }

/-! ## Fragments -/

/-- What an `#if` block shows. -/
def oldIf : Option (Inst V) → Option (Bool × List (Inst V))
  | some (.ifb b ks) => some (b, ks)
  | _ => none

/-- What a regular element is and contains. -/
def oldEl : Option (Inst V) → Option (Elem V × List (Inst V))
  | some (.el e ks) => some (e, ks)
  | _ => none

/-- What a boundary shows: its failed snippet for an exception, or its content. -/
def oldBound : Option (Inst V) → Option V × List (Inst V)
  | some (.bound f ks) => (f, ks)
  | _ => (none, [])

/-- An exception in the content of a boundary (sec-handleerror): the content is destroyed, and the failed
    snippet is instantiated with the exception, or, without one, the exception is thrown again. The effects
    of content that was being created never run; its warnings remain. `ends`: the teardowns of the content
    before; `fail`: the instantiation of the failed snippet for an exception, if there is one. -/
def guarded (r : M V (List (Inst V))) (ends : List (Act V)) (fail : Option (V → M V (List (Inst V)))) :
    M V (Inst V) := fun n =>
  match r n with
  | ⟨.ok ks, m, l⟩ => ⟨.ok (.bound none ks), m, l⟩
  | ⟨.error (.js e), m, l⟩ => match fail with
    | some f =>
      let q := f e m
      ⟨q.val.map (.bound (some e)), q.next, l.filter Act.isWarn ++ ends ++ q.acts⟩
    | none => ⟨.error (.js e), m, l.filter Act.isWarn⟩
  | ⟨.error (.model s), m, l⟩ => ⟨.error (.model s), m, l⟩

mutual
/-- The nodes of a fragment, in order (sec-instantiatefragment): instantiated when there are no instances. -/
def stepL (cx : Cx) (sc : Scope V) : List Node → List (Inst V) → M V (List (Inst V))
  | [], _ => pure []
  | n :: ns, is => do
    let i ← stepN cx sc n is.head?
    let rest ← stepL cx sc ns is.tail
    pure (i :: rest)

/-- One node: instantiated when there is no instance, otherwise updated in the scope `sc`. For
    `<svelte:element>` these are the steps of CreateSvelteElement (sec-createsvelteelement). -/
def stepN (cx : Cx) (sc : Scope V) : Node → Option (Inst V) → M V (Inst V)
  | .text ps, _ => do
    let s ← lift (textRun W.C sc ps)
    pure (.text s)
  | .blank, _ => pure .none
  | .el ns tag items kids, old => do
    let r ← elemStep W cx sc ns tag items (oldEl old)
    let ks ← stepL cx sc kids (((oldEl old).map (·.2)).getD [])
    emit r.2
    pure (.el r.1 ks)
  | .dyn ns te items kids, old => do
    let v ← lift (W.C.eval sc te)
    checkThis W old.isNone v
    if W.C.truthy v then
      match W.C.string? v with
      | none => lift (throw (.model "svelte:element: the tag is not a String"))
      | some t =>
        match sameTag t old with
        | some (e, ks) => do
          let r ← updElem W sc true items e
          emit r.2
          let ks' ← stepL cx sc kids ks
          pure (.on t r.1 ks')
        | none => do
          checkVoid W old.isNone t kids
          emit (endO W (.dyn ns te items kids) old)
          checkName W t
          let r ← mkElem W (cx.keep old) sc true (creationNs ns t) (normTag (creationNs ns t) t) items
          emit r.2
          let ks ← stepL (cx.keep old) sc kids []
          pure (.on t r.1 ks)
    else do
      emit (endO W (.dyn ns te items kids) old)
      pure .off
  | .ifb test body, old => do
    let v ← lift (W.C.eval sc test)
    match oldIf old, W.C.truthy v with
    | some (true, ks), true => do
      let ks' ← stepL cx sc body ks
      pure (.ifb true ks')
    | some (_, _), true => do
      let ks' ← stepL { cx with first := false } sc body []
      pure (.ifb true ks')
    | none, true => do
      let ks' ← stepL { cx with first := true } sc body []
      pure (.ifb true ks')
    | _, false => do
      emit (endO W (.ifb test body) old)
      pure (.ifb false [])
  | .bound kids failed, old =>
    match oldBound old, failed with
    | (some e, ks), some (x, fs) => do
      let ks' ← stepL cx ((x, .val e) :: sc) fs ks
      pure (.bound (some e) ks')
    | (some _, _), none => lift (throw (.model "a failed boundary without a failed snippet"))
    | (none, ks), some (x, fs) =>
      guarded (stepL cx sc kids ks) (endL W kids ks) (some fun e => stepL cx ((x, .val e) :: sc) fs [])
    | (none, ks), none => guarded (stepL cx sc kids ks) (endL W kids ks) none
end

/-! ## A mounted component -/

/-- The value of a variable: undefined, null, an element, or another value of user code. -/
inductive Ref where
  | undef
  | null
  | node (id : Nat)
  | other
  deriving DecidableEq, Repr

/-- A mounted component: its instance (none after it was unmounted, or when an exception escaped), the
    variables that `bind:this` assigns, the number of the next element, the acts so far, and the exception
    that escaped from the mount or from a flush. -/
structure Page (V : Type) where
  inst : Option (List (Inst V))
  refs : String → Ref
  next : Nat
  log : List (Act V)
  err : Option (Err V)

/-- Assign a variable. -/
def setRef (refs : String → Ref) (x : String) (v : Ref) : String → Ref := fun y => if y = x then v else refs y

/-- The effect of an act on the variables (sec-bindthis steps 2.a.iii and 2.b): the element, unless the
    variable refers to it already; and null when the variable still refers to the element. -/
def Act.run (refs : String → Ref) : Act V → String → Ref
  | .bind id x => if refs x = .node id then refs else setRef refs x (.node id)
  | .unbind id x => if refs x = .node id then setRef refs x .null else refs
  | _ => refs

/-- The acts of a flush in the order in which they happen: by phase, and in tree order in each phase. -/
def inOrder (l : List (Act V)) : List (Act V) :=
  l.filter (fun a => a.phase == 0) ++ l.filter (fun a => a.phase == 1) ++ l.filter (fun a => a.phase == 2)

/-- The page after the acts of a flush. -/
def Page.perform (p : Page V) (l : List (Act V)) : Page V :=
  { p with refs := (inOrder l).foldl Act.run p.refs, log := p.log ++ inOrder l }

/-- The page after an instantiation or update of its fragment. After an exception that no boundary handled,
    nothing more happens on the page. -/
def Page.settle (p : Page V) (r : Res V (List (Inst V))) : Page V :=
  match r.val with
  | .ok is => { p.perform r.acts with inst := some is, next := r.next }
  | .error e => { p.perform (r.acts.filter Act.isWarn) with inst := none, next := r.next, err := some e }

/-- `mount` with its option `intro` (transition.intro.mount-option): no scoping block encloses the fragment. -/
def mount (t : List Node) (intro : Bool) (sc : Scope V) : Page V :=
  (⟨none, fun _ => .undef, 0, [], none⟩ : Page V).settle (stepL W ⟨intro, false⟩ sc t [] 0)

/-- An operation: a change of the variables that the template reads, followed by a flush; an assignment of
    another value to a variable by user code; the unmount. -/
inductive Op (V : Type) where
  | update (sc : Scope V)
  | assign (x : String)
  | unmount

/-- One operation. -/
def step (t : List Node) (p : Page V) : Op V → Page V
  | .update sc => match p.inst with
    | some is => p.settle (stepL W ⟨true, false⟩ sc t is p.next)
    | none => p
  | .assign x => { p with refs := setRef p.refs x .other }
  | .unmount => match p.inst with
    | some is => { p.perform (endL W t is) with inst := none }
    | none => p

/-- A run: the mount and then the operations. -/
def run (t : List Node) (intro : Bool) (sc : Scope V) (ops : List (Op V)) : Page V :=
  ops.foldl (step W t) (mount W t intro sc)

/-! ## Server rendering -/

/-- Text in the output (sec-ssr-escaping). -/
def escape (s : String) : String := (s.replace "&" "&amp;").replace "<" "&lt;"

mutual
/-- Server rendering of a fragment. -/
def srvL (sc : Scope V) : List Node → M V String
  | [] => pure ""
  | n :: ns => do
    let a ← srvN sc n
    let b ← srvL sc ns
    pure (a ++ b)
/-- Server rendering of a node, without its attributes (sec-svelte-element-server). A boundary renders its
    content; what it does with an exception on the server is not modelled. -/
def srvN (sc : Scope V) : Node → M V String
  | .text ps => do
    let s ← lift (textRun W.C sc ps)
    pure (escape s)
  | .blank => pure ""
  | .el _ tag _ kids =>
    if SvelteSSR.isVoid tag.toList then pure s!"<{tag}>" else do
      let s ← srvL sc kids
      pure s!"<{tag}>{s}</{tag}>"
  | .dyn _ te _ kids => do
    let v ← lift (W.C.eval sc te)
    checkThis W true v
    if W.C.truthy v then
      match W.C.string? v with
      | none => lift (throw (.model "svelte:element: the tag is not a String"))
      | some t => do
        checkVoid W true t kids
        if W.srvValid t then
          if SvelteSSR.isVoid t.toList then pure s!"<{t}>" else do
            let s ← srvL sc kids
            pure s!"<{t}>{s}</{t}>"
        else lift (throw (.js (W.srvErr t)))
    else pure ""
  | .ifb test body => do
    let v ← lift (W.C.eval sc test)
    if W.C.truthy v then srvL sc body else pure ""
  | .bound kids _ => srvL sc kids
end

end

end SvelteRender.Pkg16SpecialElements09
