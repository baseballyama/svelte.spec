/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: server rendering as a computation with
  effects (sec-rendercomponent, sec-renderinstance, sec-ssr-execution, sec-server-bind-rerender).

  `rFrag` and `rComp` run the templates and the instance scripts of a tree of components over a
  store. Unlike `sRender`, the expressions have effects: they write to the console, assign state
  variables, read contexts and the abort signal, and throw. The run keeps

  * the store: the variables of the modules, which every render shares, and the cells of the
    instance variables, allocated when an instance is created (api.render.independent);
  * the context maps by reference (sec-getcontextmap, sec-setcontext, with the maps of
    `SvelteRender.Comp`); the first one is the `context` option (api.render.context);
  * the registered `onDestroy` callbacks and the state of the abort signal (sec-rendercomponent
    steps 9 and 10);
  * a trace of what happened (`Ev`), about which the theorems speak.

  `render` is RenderComponent: it runs the content, SerializeHydratables, the callbacks one at a
  time, aborts the signal and composes the `head` (ssr.output.order).

  The template is the one that CleanFragmentNodes produces (sec-cleanfragmentnodes): `svelte:head`
  is the first node of a component, const tags come first in their fragment and a title element
  last in its own. "Document order" is the order of this template. Hydration markers are left out:
  the output is the server output without its comments (`sRender` has the markers).
-/
import SvelteSSR.FullHydratable
import SvelteSSR.FullHead
import SvelteRender.ComponentsMaps

namespace SvelteSSR.Pkg18SsrHydration02

open SvelteSSR SvelteRender.Comp

/-! ## Values, expressions, templates -/

/-- The values of the model: undefined, Booleans, Strings, arrays and plain objects of Strings, a
    promise that never settles, and a Svelte runtime error with its code. -/
inductive Val where
  | undef
  | bool (b : Bool)
  | str (s : String)
  | list (xs : List String)
  | obj (fs : List (String × String))
  | thenable
  | err (code : String)
deriving DecidableEq, Repr, Inhabited

/-- ToBoolean. -/
def Val.truthy : Val → Bool
  | .undef => false
  | .bool b => b
  | .str s => s != ""
  | _ => true

/-- The String that an expression tag renders (sec-expression-tag-server): the empty String for
    undefined, ToString otherwise. -/
def Val.text : Val → String
  | .undef => ""
  | .bool b => if b then "true" else "false"
  | .str s => s
  | .list xs => ",".intercalate xs
  | .obj _ => "[object Object]"
  | .thenable => "[object Promise]"
  | .err c => c

/-- The items of an each block (sec-each-block): those of an array, none for undefined. -/
def Val.items : Val → List String
  | .list xs => xs
  | _ => []

/-- The properties that a spread copies. -/
def Val.fields : Val → List (String × String)
  | .obj fs => fs
  | _ => []

/-- The expressions (JavaScript is not modelled further, sec-annex-d-core-javascript): a literal, a
    variable of the instance or the template, a variable of a module, a call that logs a label and
    returns its argument, assignments, `x.push(e)` on an array (deeply reactive state), string
    concatenation, a call that throws its argument, a sequence, `getContext`, `hasContext`, the keys
    of `getAllContexts`, and `signal.aborted` for the signal of the render. -/
inductive Expr where
  | lit (v : Val)
  | var (i : Nat)
  | mod (i : Nat)
  | log (label : String) (e : Expr)
  | set (i : Nat) (e : Expr)
  | setMod (i : Nat) (e : Expr)
  | push (i : Nat) (e : Expr)
  | cat (a b : Expr)
  | fail (e : Expr)
  | seq (a b : Expr)
  | ctx (k : String)
  | hasCtx (k : String)
  | ctxKeys
  | aborted
deriving Repr, Inhabited

/-- An attribute of an element (sec-attribute-runtime-server): `name={e}`, `{...e}`,
    `class:name={e}`, `style:name={e}`. -/
inductive Attr where
  | attr (name : String) (e : Expr)
  | spread (e : Expr)
  | cls (name : String) (e : Expr)
  | sty (name : String) (e : Expr)
deriving Repr

/-- An attribute of a component element (sec-component-instantiation-server): `name={e}`, `{...e}`,
    and `bind:name={x}` for the variable `x` of index `i`. -/
inductive Arg where
  | prop (name : String) (e : Expr)
  | spread (e : Expr)
  | bind (name : String) (i : Nat)
deriving Repr

/-- A declared prop (sec-props-rune, sec-bindable-rune): its name, its fallback, whether it is
    `$bindable`. -/
structure Param where
  name : String
  fallback : Option Expr
  bindable : Bool
deriving Repr

/-- A statement of an instance script: a state variable, an expression, `setContext`, `onDestroy`
    with the body of the callback, and `hydratable(key, () => e)`. -/
inductive Stmt where
  | letv (e : Expr)
  | expr (e : Expr)
  | setCtx (k : String) (e : Expr)
  | onDestroy (e : Expr)
  | hydr (key : String) (e : Expr)
deriving Repr

mutual
/-- The nodes of a template (sec-ssr-construct-output): an expression tag, static text, `{@html e}`,
    an element, `svelte:element`, an if/else-if/else chain, an each block with an else fragment, a
    key block, an await block with its pending fragment and its then clause, a render tag with the
    body of the snippet, a component element, a boundary without and with a `failed` snippet,
    `svelte:head`, and a `title` element with one expression tag: a title element in the content of
    `svelte:head`, a regular element elsewhere (svelte-head.title.regular-elsewhere). -/
inductive Node where
  | text (e : Expr)
  | lit (s : String)
  | html (e : Expr)
  | el (tag : String) (as : List Attr) (kids : Frag)
  | dyn (e : Expr) (as : List Attr) (kids : Frag)
  | ifc (brs : Brs)
  | each (e : Expr) (body els : Frag)
  | key (e : Expr) (body : Frag)
  | aw (e : Expr) (pend body : Frag)
  | render (args : List Expr) (body : Frag)
  | comp (args : List Arg) (c : Comp)
  | boundary (body : Frag)
  | boundaryF (body failed : Frag)
  | head (f : Frag)
  | title (e : Expr)

/-- A fragment: its nodes in order; `const e rest` is a const tag, whose binding is visible in
    `rest`. -/
inductive Frag where
  | nil
  | cons (n : Node) (rest : Frag)
  | const (e : Expr) (rest : Frag)

/-- The branches of an if block (sec-if-block): the else fragment, or a condition with its branch
    and what follows. -/
inductive Brs where
  | els (f : Frag)
  | br (e : Expr) (f : Frag) (rest : Brs)

/-- A component: its props, its instance script, its template, and its style sheet with an identity
    when it is compiled with `css: "injected"` (sec-css-output-injected-server). -/
inductive Comp where
  | mk (params : List Param) (script : List Stmt) (body : Frag) (css : Option (Nat × String))
end

/-! ## State -/

/-- The position of an expression in a template: the index of each node and part on the way. -/
abbrev Pos := List Nat

/-- An instance: its number and those of its ancestors, from the inside. -/
abbrev IPath := List Nat

/-- What happens during a render. `start` and `val` are the evaluation of the expression at a
    position of a template rendering (`tid`) and its value; `part` a rendering of a part of a template
    that is a template of its own (an item of an each block, the body of a snippet, a `failed` snippet)
    at a position of the template rendering `tid`; `inst` the creation of an instance with the style
    sheet it injects, by the component element at a position of a template rendering (`src`, none for
    the root); `head` the rendering of a `svelte:head`, `headOut` the HTML of its content and of its
    title when it is complete; `raise` an exception
    thrown by user code, `caught` a boundary that handles the exception in flight; `alloc`, `write`
    and `wb` the creation and the assignment of a variable, `wb` by the child of a component element
    of the instance `p` with `bind:`; `render` a rendering of the template of the instance `p`; `reg` and `call` the registration and the call of an
    `onDestroy` callback, with the state of the signal, `threw` its exception; `abort` the abort of
    the signal of the render. -/
inductive Ev where
  | log (s : String)
  | start (tid : Nat) (pos : Pos)
  | val (tid : Nat) (pos : Pos) (v : Val)
  | part (tid : Nat) (pos : Pos)
  | inst (p : IPath) (css : Option (Nat × String)) (src : Option (Nat × Pos))
  | head (p : IPath)
  | headOut (html : Str) (title : Option Str)
  | setCtx (p : IPath) (k : String) (v : Val)
  | getCtx (p : IPath) (k : String) (r : Option Val)
  | hasCtx (p : IPath) (k : String) (b : Bool)
  | ctxKeys (p : IPath) (ks : List String)
  | raise (v : Val)
  | caught
  | alloc (a : Nat) (v : Val)
  | write (a : Nat) (v : Val)
  | wb (p : IPath) (a : Nat) (v : Val)
  | render (p : IPath)
  | reg (id : Nat)
  | call (id : Nat) (aborted : Bool)
  | threw (id : Nat) (v : Val)
  | abort
deriving DecidableEq, Repr

/-- A registered `onDestroy` callback (sec-ondestroy): its number, the variables in its scope and
    its body. -/
structure Cb where
  id : Nat
  vars : List Nat
  body : Expr

/-- The state of a render. `mods` and `cells` are the variables of the modules and of the instances.
    `maps` holds the context maps, and `cur` the [[Contexts]] of the current component context and
    its ancestors, `none` when the map has not been created (sec-getcontextmap). `own` are the
    callbacks of the current instance, `cbs` those of the finished instances. `settled` is false once
    a child assigned a binding of the current instance. `tmpls` are the templates that were rendered,
    by number. `styles` and `hydr` are [[Styles]] and the hydratable table. -/
structure St where
  mods : List Val := []
  cells : List Val := []
  maps : List (CMap String Val) := []
  cur : List (Option Nat) := []
  aborted : Bool := false
  settled : Bool := true
  own : List Cb := []
  cbs : List Cb := []
  tmpls : List Frag := []
  nInst : Nat := 0
  nCb : Nat := 0
  styles : List (Nat × String) := []
  hydr : Hydratable.Table Val String := []
  trace : List Ev := []

/-- How a computation ends abruptly: an exception, or the bound on the renderings of
    sec-server-bind-rerender. -/
inductive Err where
  | user (v : Val)
  | fuel
deriving DecidableEq, Repr

/-- A computation with effects: it keeps the state also when it throws. -/
def M (α : Type) := St → Except Err α × St

/-- The computation that does nothing. -/
def M.pure {α : Type} (a : α) : M α := fun s => (.ok a, s)

/-- One computation after another; an exception skips the second. -/
def M.bind {α β : Type} (m : M α) (f : α → M β) : M β := fun s =>
  match m s with
  | (.ok a, s') => f a s'
  | (.error e, s') => (.error e, s')

instance : Monad M where
  pure := M.pure
  bind := M.bind

/-- The state with one more event. -/
def St.emit (s : St) (e : Ev) : St := { s with trace := s.trace ++ [e] }

/-- Record an event. -/
def emit (e : Ev) : M Unit := fun s => (.ok (), s.emit e)

/-- User code throws `v`. -/
def raise {α : Type} (v : Val) : M α := fun s => (.error (.user v), s.emit (.raise v))

/-- The bound on the renderings is reached. -/
def outOfFuel {α : Type} : M α := fun s => (.error .fuel, s)

/-- The value of the variable at an address. -/
def readCell (a : Option Nat) : M Val := fun s =>
  (.ok ((a.bind (s.cells[·]?)).getD .undef), s)

/-- A new variable (each instance has its own, sec-component-instantiation-server). -/
def alloc (v : Val) : M Nat := fun s =>
  (.ok s.cells.length, { s with cells := s.cells ++ [v] }.emit (.alloc s.cells.length v))

/-- The assignment of a variable. -/
def writeCell (a : Option Nat) (v : Val) : M Unit := fun s =>
  match a with
  | some a => (.ok (), { s with cells := s.cells.set a v }.emit (.write a v))
  | none => (.ok (), s)

/-- The value of a variable of a module. -/
def readMod (i : Nat) : M Val := fun s => (.ok (s.mods[i]?.getD .undef), s)

/-- The assignment of a variable of a module. -/
def writeMod (i : Nat) (v : Val) : M Unit := fun s => (.ok (), { s with mods := s.mods.set i v })

/-! ## Contexts -/

/-- The map of the nearest component context, from the inside, whose map was created
    (sec-getcontextmap step 3). -/
def nearest : List (Option Nat) → Option Nat
  | [] => none
  | some r :: _ => some r
  | none :: cs => nearest cs

/-- The entries that a component context sees (sec-getcontextmap): those of the nearest map. -/
def viewOf (maps : List (CMap String Val)) (cur : List (Option Nat)) : CMap String Val :=
  match nearest cur with
  | some r => maps[r]?.getD []
  | none => []

/-- GetContextMap (sec-getcontextmap): the map of the current component context; on first use, a
    new map with the entries of the nearest map of an ancestor. Outside a component, it throws
    `lifecycle_outside_component`. -/
def ctxRef : M Nat := fun s =>
  match s.cur with
  | [] => raise (.err "lifecycle_outside_component") s
  | some r :: _ => (.ok r, s)
  | none :: cs =>
    (.ok s.maps.length, { s with maps := s.maps ++ [viewOf s.maps cs], cur := some s.maps.length :: cs })

/-- The entries of a map. -/
def readMap (r : Nat) : M (CMap String Val) := fun s => (.ok (s.maps[r]?.getD []), s)

/-- `Map.prototype.set` on a map (sec-setcontext step 3). -/
def writeMap (r : Nat) (k : String) (v : Val) : M Unit := fun s =>
  (.ok (), { s with maps := s.maps.set r (cset k v (s.maps[r]?.getD [])) })

/-- `getContext(k)` (sec-getcontext) in the instance `p`. -/
def getCtx (p : IPath) (k : String) : M Val := do
  let r ← ctxRef
  let m ← readMap r
  emit (.getCtx p k (cget k m))
  pure ((cget k m).getD .undef)

/-- `hasContext(k)` (sec-hascontext). -/
def hasCtx (p : IPath) (k : String) : M Val := do
  let r ← ctxRef
  let m ← readMap r
  emit (.hasCtx p k (cget k m).isSome)
  pure (.bool (cget k m).isSome)

/-- The keys of `getAllContexts()` (sec-getallcontexts). -/
def ctxKeys (p : IPath) : M Val := do
  let r ← ctxRef
  let m ← readMap r
  emit (.ctxKeys p (ckeys m))
  pure (.list (ckeys m))

/-- `setContext(k, v)` (sec-setcontext). -/
def setCtx (p : IPath) (k : String) (v : Val) : M Unit := do
  let r ← ctxRef
  writeMap r k v
  emit (.setCtx p k v)

/-! ## Expressions -/

/-- What an expression sees: the addresses of the variables in scope, the instance, the template
    rendering, and whether the output goes to the head. -/
structure Env where
  vars : List Nat := []
  path : IPath := []
  tid : Nat := 0
  inHead : Bool := false

/-- The environment with one more variable. -/
def Env.add (env : Env) (a : Nat) : Env := { env with vars := env.vars ++ [a] }

/-- The state of the abort signal of the render (sec-async-abort-signal-server). -/
def readAborted : M Val := fun s => (.ok (.bool s.aborted), s)

/-- The value of `x.push(e)`: the array with one more item. -/
def Val.pushed (v x : Val) : Val :=
  match v with
  | .list xs => .list (xs ++ [x.text])
  | v => v

/-- The evaluation of an expression. -/
def ev (env : Env) : Expr → M Val
  | .lit v => pure v
  | .var i => readCell env.vars[i]?
  | .mod i => readMod i
  | .log l e => do
    let v ← ev env e
    emit (.log l)
    pure v
  | .set i e => do
    let v ← ev env e
    writeCell env.vars[i]? v
    pure v
  | .setMod i e => do
    let v ← ev env e
    writeMod i v
    pure v
  | .push i e => do
    let v ← ev env e
    let x ← readCell env.vars[i]?
    writeCell env.vars[i]? (x.pushed v)
    pure .undef
  | .cat a b => do
    let x ← ev env a
    let y ← ev env b
    pure (.str (x.text ++ y.text))
  | .fail e => do
    let v ← ev env e
    raise v
  | .seq a b => do
    let _ ← ev env a
    ev env b
  | .ctx k => getCtx env.path k
  | .hasCtx k => hasCtx env.path k
  | .ctxKeys => ctxKeys env.path
  | .aborted => readAborted

/-- The evaluation of the expression at a position of the current template (ssr.single-pass). -/
def evAt (env : Env) (p : Pos) (e : Expr) : M Val := do
  emit (.start env.tid p)
  let v ← ev env e
  emit (.val env.tid p v)
  pure v

/-! ## Output -/

/-- A node of the output. -/
abbrev DN := DNode Unit

/-- The output of a part of a template (sec-ssr-output): the nodes in place, the nodes of the head,
    and the last title element. -/
structure Out where
  main : List DN := []
  head : List DN := []
  title : Option DN := none

/-- The output of one part after another; the last title wins (svelte-head.title.server). -/
def Out.app (a b : Out) : Out :=
  { main := a.main ++ b.main, head := a.head ++ b.head, title := b.title <|> a.title }

/-- A text node, or nothing for the empty String (markup.expression-tag.server). -/
def textDN (s : String) : List DN := if s = "" then [] else [.text s.toList]

/-- What the attributes of an element contribute (sec-attribute-runtime-server): the attributes,
    the class tokens and the style declarations. -/
structure AAcc where
  attrs : List (String × String) := []
  cls : List String := []
  sty : List String := []

/-- An attribute replaces an earlier one of the same name; undefined removes it
    (attr.server.nullish). -/
def AAcc.put (a : AAcc) (n : String) (v : Val) : AAcc :=
  let rest := a.attrs.filter (·.1 != n)
  { a with attrs := if v = .undef then rest else rest ++ [(n, v.text)] }

/-- One attribute with the value of its expression. -/
def AAcc.step (a : AAcc) (v : Val) : Attr → AAcc
  | .attr n _ => a.put n v
  | .spread _ => v.fields.foldl (fun a p => a.put p.1 (.str p.2)) a
  | .cls n _ => if v.truthy then { a with cls := a.cls ++ [n] } else a
  | .sty n _ => if v.truthy then { a with sty := a.sty ++ [n ++ ": " ++ v.text ++ ";"] } else a

/-- The attributes in the output: `class` and `style` after the others. -/
def AAcc.out (a : AAcc) : List (Str × Str) :=
  (a.attrs ++ (if a.cls = [] then [] else [("class", " ".intercalate a.cls)]) ++
    (if a.sty = [] then [] else [("style", " ".intercalate a.sty)])).map
    fun p => (p.1.toList, p.2.toList)

/-- The expression of an attribute. -/
def Attr.expr : Attr → Expr
  | .attr _ e | .spread e | .cls _ e | .sty _ e => e

/-- The attributes of an element, in document order. -/
def rAttrs (env : Env) (p : Pos) : Nat → List Attr → AAcc → M AAcc
  | _, [], acc => pure acc
  | k, a :: as, acc => do
    let v ← evAt env (p ++ [k]) a.expr
    rAttrs env p (k + 1) as (acc.step v a)

/-- The arguments of a render tag, in order. -/
def rExprs (env : Env) (p : Pos) : Nat → List Expr → M (List Val)
  | _, [] => pure []
  | k, e :: es => do
    let v ← evAt env (p ++ [k]) e
    let vs ← rExprs env p (k + 1) es
    pure (v :: vs)

/-- The attributes of a component element, in document order: the props with their values; a
    binding is read by the child, not here. -/
def rArgs (env : Env) (p : Pos) : Nat → List Arg → M (List (String × Val))
  | _, [] => pure []
  | k, .prop n e :: as => do
    let v ← evAt env (p ++ [k]) e
    let ps ← rArgs env p (k + 1) as
    pure ((n, v) :: ps)
  | k, .spread e :: as => do
    let v ← evAt env (p ++ [k]) e
    let ps ← rArgs env p (k + 1) as
    pure (v.fields.map (fun f => (f.1, .str f.2)) ++ ps)
  | k, .bind _ _ :: as => rArgs env p (k + 1) as

/-- The bindings of a component element: the prop and the address of the bound variable. -/
def bindsOf (env : Env) : List Arg → List (String × Nat)
  | [] => []
  | .bind n i :: as =>
    match env.vars[i]? with
    | some a => (n, a) :: bindsOf env as
    | none => bindsOf env as
  | _ :: as => bindsOf env as

/-- New variables with the values `vs`. -/
def allocs (env : Env) : List Val → M Env
  | [] => pure env
  | v :: vs => do
    let a ← alloc v
    allocs (env.add a) vs

/-! ## Instances -/

/-- The value of a prop in the props object (sec-props-rune): a binding reads the variable of the
    parent; of the other attributes with the name, the last one counts. -/
def propVal (props : List (String × Val)) (binds : List (String × Nat)) (n : String) : M Val :=
  match binds.lookup n with
  | some a => readCell (some a)
  | none => pure ((props.reverse.lookup n).getD .undef)

/-- The declared props (sec-props-rune): a variable for each, with the fallback for undefined. -/
def rParams (props : List (String × Val)) (binds : List (String × Nat)) :
    Env → List Param → M Env
  | env, [] => pure env
  | env, d :: ds => do
    let v ← propVal props binds d.name
    let v ← match v, d.fallback with
      | .undef, some e => ev env e
      | v, _ => pure v
    let a ← alloc v
    rParams props binds (env.add a) ds

/-- Register an `onDestroy` callback of the current instance (sec-ondestroy). -/
def register (vars : List Nat) (e : Expr) : M Unit := fun s =>
  (.ok (), { s with own := s.own ++ [Cb.mk s.nCb vars e], nCb := s.nCb + 1 }.emit (.reg s.nCb))

/-- What does not change during a render: the serialization of hydratable values, the
    `transformError` option (a function that returns or throws, sec-render-options), the mode
    (sec-rendercomponent), whether the runtime is in async mode (sec-async-enabling), the bound on
    the renderings of sec-server-bind-rerender, and whether a failed render aborts its signal before
    it calls the callbacks (sec-rendercomponent step 10.a: implementation-defined). -/
structure Cfg where
  Z : Hydratable.Ser Val String
  tf : Option (Val → Except Val Val) := none
  mode : Api.Mode := .sync
  asyncMode : Bool := false
  fuel : Nat := 20
  abortFirst : Bool := false

/-- The code of the exception of `hydratable` where it is not available: outside async mode, and in
    a synchronous render (sec-hydratable, api.hydratable.server.context). -/
def Cfg.hydrErr (C : Cfg) : Option String :=
  if C.asyncMode = false then some "experimental_async_required"
  else if C.mode = .sync then some "server_context_required" else none

/-- The entry of `hydratable(key, () => v)` in the table of the render (sec-hydratable-server). -/
def hydrPut (C : Cfg) (key : String) (v : Val) : M Unit := fun s =>
  match Hydratable.hydratableSrv (E := Unit) C.Z false (some s.hydr) key (.ok v) with
  | .ok _ t _ => (.ok (), { s with hydr := t })
  | _ => raise (.err "hydratable_serialization_failed") s

/-- The instance script (sec-component-instantiation-server): its statements in order. -/
def rScript (C : Cfg) : Env → List Stmt → M Env
  | env, [] => pure env
  | env, .letv e :: ss => do
    let v ← ev env e
    let a ← alloc v
    rScript C (env.add a) ss
  | env, .expr e :: ss => do
    let _ ← ev env e
    rScript C env ss
  | env, .setCtx k e :: ss => do
    let v ← ev env e
    setCtx env.path k v
    rScript C env ss
  | env, .onDestroy e :: ss => do
    register env.vars e
    rScript C env ss
  | env, .hydr k e :: ss => do
    match C.hydrErr with
    | some c => raise (.err c)
    | none => do
      let v ← ev env e
      hydrPut C k v
      rScript C env ss

/-- The values of the bindable props of an instance at the end of its rendering. -/
def finals : List Param → List Nat → St → List (String × Val)
  | d :: ds, a :: as, s =>
    if d.bindable then (d.name, s.cells[a]?.getD .undef) :: finals ds as s else finals ds as s
  | _, _, _ => []

/-- `finals` as a computation. -/
def readFinals (ds : List Param) (vars : List Nat) : M (List (String × Val)) := fun s =>
  (.ok (finals ds vars s), s)

/-- One bound variable after a child of the instance `p` was rendered (bindable.server.writeback):
    when it is undefined and the final value of the child's prop is not, it gets that value, and the
    instance has to render its template again. -/
def writeBack1 (p : IPath) (a : Nat) (v : Val) : M Unit := fun s =>
  if s.cells[a]? = some .undef ∧ v ≠ .undef then
    (.ok (), { s with cells := s.cells.set a v, settled := false }.emit (.wb p a v))
  else (.ok (), s)

/-- The bound variables after a child of the instance `p` was rendered (bindable.server.writeback),
    for the final values of its props. -/
def writeBack (p : IPath) (binds : List (String × Nat)) : List (String × Val) → M Unit
  | [] => pure ()
  | (n, v) :: fs => do
    match binds.lookup n with
    | some a => writeBack1 p a v
    | none => pure ()
    writeBack p binds fs

/-- The state in which a new instance starts: the next number is taken, its style sheet is added, it
    has a component context without a map, no callbacks, and no assigned binding. -/
def St.enter (s : St) (css : Option (Nat × String)) : St :=
  { s with
    nInst := s.nInst + 1
    styles := s.styles ++ css.toList
    cur := none :: s.cur
    own := []
    settled := true }

/-- The creation of an instance in the instance `p` (sec-component-instantiation-server): a number,
    its style sheet, a component context without a map whose parent is the current one
    (sec-context-server), and no callbacks. `src` is the component element. At the end, whether or not `f` throws, the current
    component context is the parent's again, and its callbacks come after those of the instances
    inside it (lifecycle.ondestroy.server). -/
def withInst {α : Type} (p : IPath) (src : Option (Nat × Pos)) (css : Option (Nat × String))
    (f : Nat → M α) : M α := fun s =>
  match f s.nInst ((s.enter css).emit (.inst (s.nInst :: p) css src)) with
  | (r, s') => (r, { s' with cur := s.cur, own := s.own, settled := s.settled, cbs := s'.cbs ++ s'.own })

/-- One rendering of a part `f` at the position `q` of the template rendering `t`: it gets a number, by
    which the trace refers to it. -/
def startPart (t : Nat) (q : Pos) (f : Frag) : M Nat := fun s =>
  (.ok s.tmpls.length, { s with tmpls := s.tmpls ++ [f] }.emit (.part t q))

/-- A rendering of the template `f` of the instance `p` starts, and no binding is assigned yet. -/
def startRender (p : IPath) (f : Frag) : M Nat := fun s =>
  (.ok s.tmpls.length, { s with settled := true, tmpls := s.tmpls ++ [f] }.emit (.render p))

/-- Whether no binding of the current instance was assigned in this rendering. -/
def readSettled : M Bool := fun s => (.ok s.settled, s)

/-- The rendering of the template `f` of the instance `p` (sec-server-bind-rerender) by `body`: again
    until no binding is assigned during a rendering; the output is that of the last one. -/
def settle (p : IPath) (f : Frag) (body : Nat → M Out) : Nat → M Out
  | 0 => outOfFuel
  | n + 1 => do
    let t ← startRender p f
    let o ← body t
    let done ← readSettled
    if done then pure o else settle p f body n

/-- A boundary (sec-svelte-boundary-server): when the content throws `v`, `h v` takes its place, if
    there is an `h`; otherwise the exception propagates. -/
def guard {α : Type} (body : M α) (h : Option (Val → M α)) : M α := fun s =>
  match body s with
  | (.error (.user v), s') =>
    match h with
    | some h => h v (s'.emit .caught)
    | none => (.error (.user v), s')
  | r => r

/-- The outputs of `f` for each item and its index, in order (sec-each-block). -/
def rItems (f : Nat → String → M Out) : Nat → List String → M Out
  | _, [] => pure {}
  | k, x :: xs => do
    let a ← f k x
    let b ← rItems f (k + 1) xs
    pure (a.app b)

/-- The output of an element around `o`. -/
def elOut (tag : String) (as : AAcc) (o : Out) : Out :=
  { o with main := [.element .html tag.toList as.out [] o.main] }

/-- The output of `svelte:head` (sec-svelte-head-server): in the head, also when the component is
    itself rendered in the head. -/
def headOut (inHead : Bool) (o : Out) : Out :=
  if inHead then o else { main := [], head := o.main ++ o.head, title := o.title }

/-- A `svelte:head` element with the output `o` is complete; one in the head of another component is a
    part of the content of that head. -/
def endHead (inHead : Bool) (o : Out) : M Unit :=
  if inHead then pure () else emit (.headOut (serList (o.main ++ o.head)) (o.title.map serNode))

/-! ## The template -/

mutual
/-- The server output of a node at the position `p` (sec-ssr-construct-output). -/
def rNode (C : Cfg) (env : Env) (p : Pos) : Node → M Out
  | .text e => do
    let v ← evAt env (p ++ [0]) e
    pure { main := textDN v.text }
  | .lit s => pure { main := textDN s }
  | .html e => do
    let v ← evAt env (p ++ [0]) e
    pure { main := if v.text = "" then [] else [.raw v.text.toList] }
  | .el tag as kids => do
    let a ← rAttrs env (p ++ [0]) 0 as {}
    let o ← rFrag C env (p ++ [1]) 0 kids
    pure (elOut tag a o)
  | .dyn e as kids => do
    let v ← evAt env (p ++ [0]) e
    if v.truthy then do
      let a ← rAttrs env (p ++ [1]) 0 as {}
      let o ← rFrag C env (p ++ [2]) 0 kids
      pure (elOut v.text a o)
    else pure {}
  | .ifc brs => rBrs C env p 0 brs
  | .each e body els => do
    let v ← evAt env (p ++ [0]) e
    if v.items = [] then rFrag C env (p ++ [1]) 0 els
    else rItems (fun k x => do
      let t ← startPart env.tid (p ++ [2] ++ [k]) body
      let a ← alloc (.str x)
      rFrag C { (env.add a) with tid := t } [] 0 body) 0 v.items
  | .key _ body => rFrag C env (p ++ [1]) 0 body
  | .aw e pend body => do
    let v ← evAt env (p ++ [0]) e
    if v = .thenable then rFrag C env (p ++ [1]) 0 pend
    else do
      let a ← alloc v
      rFrag C (env.add a) (p ++ [2]) 0 body
  | .render args body => do
    let vs ← rExprs env p 0 args
    let t ← startPart env.tid (p ++ [args.length]) body
    let env' ← allocs env vs
    rFrag C { env' with tid := t } [] 0 body
  | .comp args c => do
    let props ← rArgs env p 0 args
    let (o, fs) ← rComp C env.path (some (env.tid, p ++ [args.length])) env.inHead props
      (bindsOf env args) c
    writeBack env.path (bindsOf env args) fs
    pure o
  | .boundary body => guard (rFrag C env (p ++ [1]) 0 body) none
  | .boundaryF body failed =>
    guard (rFrag C env (p ++ [1]) 0 body) (C.tf.map fun tf v =>
      match tf v with
      | .error w => raise w
      | .ok w => do
        let t ← startPart env.tid (p ++ [2]) failed
        let a ← alloc w
        rFrag C { (env.add a) with tid := t } [] 0 failed)
  | .head f => do
    emit (.head env.path)
    let o ← rFrag C { env with inHead := true } (p ++ [1]) 0 f
    endHead env.inHead o
    pure (headOut env.inHead o)
  | .title e => do
    let v ← evAt env (p ++ [0]) e
    let t : DN := .element .html "title".toList [] [] (textDN v.text)
    pure (if env.inHead then { title := some t } else { main := [t] })

/-- The server output of the nodes of a fragment at the position `p`, from the node number `i`, in
    order (markup.fragment.order). -/
def rFrag (C : Cfg) (env : Env) (p : Pos) (i : Nat) : Frag → M Out
  | .nil => pure {}
  | .cons n rest => do
    let a ← rNode C env (p ++ [i]) n
    let b ← rFrag C env p (i + 1) rest
    pure (a.app b)
  | .const e rest => do
    let v ← evAt env (p ++ [i] ++ [0]) e
    let a ← alloc v
    rFrag C (env.add a) p (i + 1) rest

/-- The first branch whose condition is truthy, or the else fragment (sec-if-block). -/
def rBrs (C : Cfg) (env : Env) (p : Pos) (j : Nat) : Brs → M Out
  | .els f => rFrag C env (p ++ [j] ++ [1]) 0 f
  | .br e f rest => do
    let v ← evAt env (p ++ [j] ++ [0]) e
    if v.truthy then rFrag C env (p ++ [j] ++ [1]) 0 f else rBrs C env p (j + 1) rest

/-- RenderInstance (sec-renderinstance) in the instance `path`, for the component element `src`: the declared props, the script, the
    template, and the final values of the bindable props. -/
def rComp (C : Cfg) (path : IPath) (src : Option (Nat × Pos)) (inHead : Bool) (props : List (String × Val))
    (binds : List (String × Nat)) : Comp → M (Out × List (String × Val))
  | .mk params script body css => withInst path src css fun id => do
    let env ← rParams props binds { path := id :: path, inHead := inHead } params
    let env ← rScript C env script
    let o ← settle (id :: path) body (fun t => rFrag C { env with tid := t } [] 0 body) C.fuel
    let fs ← readFinals params env.vars
    pure (o, fs)
end

/-! ## RenderComponent -/

/-- What outlives a render: the variables of the modules, the cells of the instances of earlier
    renders, and the `Map` that the caller gives as the `context` option. -/
structure World where
  mods : List Val := []
  cells : List Val := []
  context : CMap String Val := []

/-- The options of `render` that the model reads (sec-render-options): the props, and whether the
    `context` option is given (it is the `Map` of the world). -/
structure Opts where
  props : List (String × Val) := []
  context : Bool := false

/-- The state in which RenderInstance starts (sec-rendercomponent steps 2 and 3): a new render
    record, and a component context whose map is the `context` option itself. -/
def St.init (o : Opts) (w : World) : St :=
  { mods := w.mods, cells := w.cells, maps := [w.context], cur := [if o.context then some 0 else none] }

/-- Step 5 of RenderComponent (sec-rendercomponent): RenderInstance for the root. -/
def content (C : Cfg) (o : Opts) (c : Comp) (w : World) : Except Err Out × St :=
  match rComp C [] none false o.props [] c (St.init o w) with
  | (.ok (out, _), s) => (.ok out, s)
  | (.error e, s) => (.error e, s)

/-- Outside every component (sec-ondestroy): no component context is current, so the context functions
    throw `lifecycle_outside_component` (sec-context-server). -/
def St.outside (s : St) : St := { s with cur := [] }

/-- Call the callbacks one at a time (sec-rendercomponent step 9.b); an exception does not stop the
    others, and the first one is kept. They run outside any component. -/
def runCbs : List Cb → Option Val → St → Option Val × St
  | [], first, s => (first, s)
  | cb :: cbs, first, s =>
    match ev { vars := cb.vars } cb.body (s.emit (.call cb.id s.aborted)) with
    | (.error (.user v), s') => runCbs cbs (first <|> some v) (s'.emit (.threw cb.id v))
    | (_, s') => runCbs cbs first s'

/-- Abort the controller of the render (sec-rendercomponent step 9.c). -/
def St.abort (s : St) : St := if s.aborted then s else { s with aborted := true }.emit .abort

/-- SerializeHydratables in async mode (sec-rendercomponent step 7): the `script` element. -/
def serialize (C : Cfg) (s : St) : Except Err (Option DN) :=
  if C.mode = .async then
    match (Hydratable.serializeHydratables C.Z [] false s.hydr).2 with
    | .ok sc => .ok sc
    | .error c => .error (.user (.err c))
  else .ok none

/-- The `style` element of a style sheet (css.injected.server). -/
def styleDN (p : Nat × String) : DN := .element .html "style".toList [] [] [.text p.2.toList]

/-- The nodes of the `head` (sec-rendercomponent step 12, ssr.output.order). -/
def headNodes (sc : Option DN) (o : Out) (styles : List (Nat × String)) : List DN :=
  sc.toList ++ o.head ++ o.title.toList ++ (Head.dedupFirst styles).map styleDN

/-- The result of RenderComponent (sec-rendercomponent step 14) before serialization. -/
structure Res where
  head : List DN
  body : List DN

/-- Steps 5 to 7 (sec-rendercomponent): the completion of the content and of the serialization. -/
def completion (C : Cfg) (o : Opts) (c : Comp) (w : World) : Except Err Res × St :=
  match content C o c w with
  | (.ok out, s) =>
    (match serialize C s with
      | .ok sc => .ok ⟨headNodes sc out s.styles, out.main⟩
      | .error e => .error e, s)
  | (.error e, s) => (.error e, s)

/-- RenderComponent(component, options, mode) (sec-rendercomponent), in the world `w`: the result or
    the exception, and the state at the end. -/
def render (C : Cfg) (o : Opts) (c : Comp) (w : World) : Except Err Res × St :=
  match completion C o c w with
  | (.ok r, s) =>
    match runCbs s.cbs none s.outside with
    | (first, s) =>
      (match first with
        | some v => .error (.user v)
        | none => .ok r, s.abort)
  | (.error e, s) =>
    (.error e, (runCbs s.cbs none (if C.abortFirst then s.outside.abort else s.outside)).2.abort)

/-- The world after a render. -/
def St.world (s : St) : World := { mods := s.mods, cells := s.cells, context := s.maps[0]?.getD [] }

/-! ## The render result -/

/-- An exception as the exceptions of the server API (`Api.Exc`). -/
def Err.exc : Err → Api.Exc Val
  | .user (.err c) => .svelte c
  | .user v => .user v
  | .fuel => .svelte "fuel"

/-- The properties of a render result that render synchronously (sec-render-result). -/
inductive Key where
  | head
  | body
  | html
deriving DecidableEq, Repr

/-- The String of a property. -/
def Key.get (r : Res) : Key → String
  | .head => String.ofList (serList r.head)
  | .body | .html => String.ofList (serList r.body)

/-- Reading a property of a new render result (sec-render-result): RenderComponent in sync mode. -/
def readKey (C : Cfg) (o : Opts) (c : Comp) (w : World) (k : Key) : Except (Api.Exc Val) String × St :=
  match render { C with mode := .sync } o c w with
  | (.ok r, s) => (.ok (k.get r), s)
  | (.error e, s) => (.error e.exc, s)

/-- How a promise settles. -/
inductive Settled (α : Type) where
  | fulfilled (a : α)
  | rejected (e : Api.Exc Val)

/-- Awaiting a new render result (sec-render-result): RenderComponent in async mode when the runtime
    is in async mode, and in sync mode otherwise; the promise is fulfilled with the `head` and the
    `body`, or rejected with the exception. -/
def awaitResult (C : Cfg) (o : Opts) (c : Comp) (w : World) : Settled (String × String) × St :=
  match render { C with mode := if C.asyncMode then .async else .sync } o c w with
  | (.ok r, s) => (.fulfilled (Key.get r .head, Key.get r .body), s)
  | (.error e, s) => (.rejected e.exc, s)

/-! ## The laws of sequencing -/

theorem bind_eq {α β : Type} (m : M α) (f : α → M β) : (m >>= f) = M.bind m f := rfl

theorem pure_eq {α : Type} (a : α) : (pure a : M α) = M.pure a := rfl

theorem bind_apply {α β : Type} (m : M α) (f : α → M β) (s : St) :
    M.bind m f s = match m s with
      | (.ok a, s') => f a s'
      | (.error e, s') => (.error e, s') := rfl

theorem pure_apply {α : Type} (a : α) (s : St) : M.pure a s = (.ok a, s) := rfl

theorem bind_ok {α β : Type} {m : M α} {f : α → M β} {s s' : St} {a : α} (h : m s = (.ok a, s')) :
    M.bind m f s = f a s' := by simp only [bind_apply, h]

theorem bind_error {α β : Type} {m : M α} {f : α → M β} {s s' : St} {e : Err}
    (h : m s = (.error e, s')) : M.bind m f s = (.error e, s') := by simp only [bind_apply, h]

theorem bind_assoc {α β γ : Type} (m : M α) (f : α → M β) (g : β → M γ) :
    M.bind (M.bind m f) g = M.bind m fun a => M.bind (f a) g := by
  funext s
  simp only [M.bind]
  rcases m s with ⟨_ | _, _⟩ <;> rfl

theorem pure_bind {α β : Type} (a : α) (f : α → M β) : M.bind (M.pure a) f = f a := rfl

theorem raise_bind {α β : Type} (v : Val) (f : α → M β) : M.bind (raise v) f = raise v := rfl

attribute [irreducible] M.bind M.pure

end SvelteSSR.Pkg18SsrHydration02
