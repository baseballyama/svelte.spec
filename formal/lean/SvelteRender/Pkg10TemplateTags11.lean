/-
  Annex D.6 (SvelteRender), package 10-template-tags-11: const tags as derived signals
  (sec-const-tag-runtime, sec-const-tag-server, sec-snippets-children-const).

  A const tag is a cell of a store. It is created when the fragment that contains it is instantiated, and
  its initializer runs when a binding is read, if it has not run yet or if one of its dependencies has
  another version than at the last run.

  * `Tag`: a const tag, with an expression and a binding pattern of package 09-control-flow-06; `Tag.prog` is
    the evaluation of the initializer and the destructuring (ECMA-262 14.3.3.3);
  * `Bnd`, `Scope`: what a name of a scope is bound to: a state variable, a name of a const tag, or a name of
    a const tag that is not initialized yet where the scope is used (`late`);
  * `get`: Get(d) of sec-evaluateconsttags with the store: `check` refreshes the dependencies in the order in
    which the last run read them, `evalTag` runs the initializer, and every run is written to the log;
  * `refs`, `legacyOrder`: LegacyTagOrder (sec-legacytagorder);
  * `declare`: EvaluateConstTags (sec-evaluateconsttags). On the server and in development mode each
    initializer runs at once;
  * `Nd`, `upN`: templates with if blocks, each blocks, component elements with snippet props, and boundaries,
    and the creation and the update of their instances.

  Simplifications: an object that a program creates is its contents, without an identity; there are no
  closures and no `$state` proxies; `each` blocks have no key; a component is given by the names of the
  snippets that its template renders. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow06

namespace SvelteRender.Pkg10TemplateTags11

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers Pat Props Elems Key askQ evalE evalL evalPs bindP bindPs
  bindEs lookE out asks nullish truthy toText typeError referenceError noSlot strictEq)

set_option autoImplicit false

/-- A computation that asks for the values of names (sec-annex-d-render-javascript). -/
abbrev P := SvelteRender.Pkg09ControlFlow06.Prog

/-! ## Const tags and scopes -/

/-- A const tag (sec-const-tag): its pattern, its initializer, and the label that the generated tests log
    when the initializer has run. -/
structure Tag where
  label : Option String
  pat : Pat
  init : TE

/-- What the names of a scope are bound to (sec-scopes-runtime): the state variable number `n`; the name `x` of
    the const tag `d` whose cell is number `c` and whose initializer is evaluated in `env`; the name `x` of the
    const tag with the cell `c`, in a scope that is used before the tag is initialized
    (const.forward-reference-runes); or a value. -/
inductive Bnd where
  | sig (n : Nat)
  | tag (c : Nat) (d : Tag) (x : String) (env : List (String × Bnd))
  | late (c : Nat) (x : String)
  | value (v : Val)

/-- A scope, innermost binding first (sec-resolvebinding). -/
abbrev Scope := List (String × Bnd)

/-- The values of the names of a pattern. -/
abbrev Vals := List (String × Val)

/-- The names that the pattern declares (const.value). -/
def Tag.names (d : Tag) : List String := d.pat.names

/-- The evaluation of a const tag (const.value): the initializer, then BindingInitialization of the pattern with
    its value (ECMA-262 14.3.3.3). -/
def Tag.prog (d : Tag) : P Vals := do
  let v ← evalE (fun x => askQ (.glob x)) d.init
  bindP d.names d.pat v []

/-- The evaluation of an expression of the template (sec-algorithm-runtime-semantics). -/
def exprP (e : TE) : P Val := evalE (fun x => askQ (.glob x)) e

/-- The value of one name of the pattern (const.value). -/
def pick (V : Vals) (x : String) : Except Val Val := match V.lookup x with
  | some v => .ok v
  | none => .error noSlot

/-- The value of one name after a run, which may have thrown (derived.error): then a read throws its exception. -/
def pickR (V : Except Val Vals) (x : String) : Except Val Val := match V with
  | .ok V => pick V x
  | .error e => .error e

/-! ## The store -/

/-- A read of the last run of an initializer: the name, the version of what it is bound to, and the value, or the
    exception that the read threw. -/
abbrev Dep := String × Nat × Except Val Val

/-- What a derived keeps (sec-derived): the values or the exception of the last run (reactivity.derived.error-value),
    the number of its changes, and its dependencies. -/
structure Memo where
  value : Except Val Vals
  ver : Nat
  deps : List Dep

/-- The cell of a const tag: not initialized, or a derived, which has run or not (const.lazy). -/
inductive Cell where
  | uninit
  | live (d : Tag) (env : Scope) (m : Option Memo)

/-- The state of a component: the state variables with the number of their changes, the cells, and the runs of
    initializers, in order, those that threw included. -/
structure Store where
  sigs : List (Nat × Val)
  cells : List Cell
  log : List (Nat × Option String)

/-- The version and the value of a state variable. -/
def Store.sig (s : Store) (n : Nat) : Nat × Val := (s.sigs[n]?).getD (0, .undef)

/-- An evaluation in a store: a value or an exception, and the new store. -/
abbrev Res (α : Type) := Except Val α × Store

/-- Continue unless an exception was thrown (sec-algorithm-completions). -/
def Res.andThen {α β : Type} (r : Res α) (f : α → Store → Res β) : Res β := match r with
  | (.ok a, s) => f a s
  | (.error e, s) => (.error e, s)

/-- Where the component runs (sec-ssr, sec-compile-options); `transform`: `render` was called with `transformError`,
    so that a boundary shows its snippet `failed` on the server (sec-svelte-boundary). `unspec x` is what the client yields for a read of
    the later const binding `x` that is no exception (const.forward-reference-runes.lazy); `known d x` is the
    value of the name `x` of `d` if it is known at compile time (snippet.props.const-reference). Nothing else
    is assumed about them. -/
structure Cfg where
  server : Bool
  dev : Bool
  legacy : Bool
  unspec : String → Val
  known : Tag → String → Option Val
  transform : Bool

/-- Whether a boundary with a snippet `failed` handles an exception of its content (sec-svelte-boundary). -/
def Cfg.catches (C : Cfg) : Bool := !C.server || C.transform

/-- Whether an initializer runs when its const tag is created: on the server and in development mode
    (const.server, const.forward-reference-runes). -/
def Cfg.eager (C : Cfg) : Bool := C.server || C.dev

/-- Whether a new value is no change (sec-equality): in legacy mode an object is always a change. -/
def Cfg.eqv (C : Cfg) (a b : Val) : Bool := strictEq a b && !(C.legacy && isRef a)
where
  /-- A reference to an object. -/
  isRef : Val → Bool
    | .ref _ => true
    | _ => false

/-- Whether a run of the initializer did not change a derived. What a run of a const tag with a destructuring
    pattern yields is always new, and so is an exception. -/
def Cfg.same (C : Cfg) (a b : Except Val Vals) : Bool := match a, b with
  | .ok [(x, v)], .ok [(y, w)] => x == y && C.eqv v w
  | _, _ => false

/-- The version after a run (const.lazy): it changes exactly when the value changes. -/
def Cfg.next (C : Cfg) (d : Tag) (old : Option Memo) (V : Except Val Vals) : Nat := match old, d.pat with
  | none, _ => 0
  | some m, .id _ => if C.same m.value V then m.ver else m.ver + 1
  | some m, _ => m.ver + 1

/-- Assign to a state variable (sec-set). -/
def write (C : Cfg) (n : Nat) (v : Val) (s : Store) : Store :=
  if C.eqv (s.sig n).2 v then s else { s with sigs := s.sigs.set n ((s.sig n).1 + 1, v) }

/-! ## Reading -/

/-- Run a computation, where `rd` reads a name and gives its version and its value (or the exception that is its
    value); the result has the value or the exception of the computation, and the reads. `rd` itself fails only for a
    const tag that is not initialized; then there is no result. -/
def runP {α : Type} (rd : String → Store → Res (Nat × Except Val Val)) : P α → Store → Res (Except Val α × List Dep)
  | .ret a, s => (.ok (.ok a, []), s)
  | .throw e, s => (.ok (.error e, []), s)
  | .note _ k, s => runP rd k s
  | .ask (.glob x) k, s => (rd x s).andThen fun nv s => match nv.2 with
      | .ok v => (runP rd (k v) s).andThen fun r s => (.ok (r.1, (x, nv.1, .ok v) :: r.2), s)
      | .error e => (.ok (.error e, [(x, nv.1, .error e)]), s)
  | .ask (.late _) _, s => (.ok (.error referenceError, []), s)
  | .ask _ _, s => (.ok (.error noSlot, []), s)

/-- Whether no dependency changed since the last run: they are read in order, up to the first one with another
    version. -/
def check (rd : String → Store → Res (Nat × Except Val Val)) : List Dep → Store → Res Bool
  | [], s => (.ok true, s)
  | (x, n, _) :: ds, s => (rd x s).andThen fun nv s => if nv.1 = n then check rd ds s else (.ok false, s)

/-- Run the initializer of the const tag with the cell `c` (step 3.b of sec-evaluateconsttags). The derived keeps what
    the run gave, also an exception (reactivity.derived.error-value). -/
def evalTag (C : Cfg) (rd : String → Store → Res (Nat × Except Val Val)) (c : Nat) (d : Tag) (env : Scope)
    (old : Option Memo) (s : Store) : Res Memo :=
  (runP rd d.prog s).andThen fun r s =>
    let m : Memo := ⟨r.1, C.next d old r.1, r.2⟩
    (.ok m, { s with cells := s.cells.set c (.live d env (some m)), log := s.log ++ [(c, d.label)] })

/-- Get(d) (sec-get) for the derived of a const tag: run the initializer if it has not run, or if a dependency
    changed (const.lazy, const.reactive). -/
def refresh (C : Cfg) (rd : String → Store → Res (Nat × Except Val Val)) (c : Nat) (d : Tag) (env : Scope)
    (s : Store) : Res Memo := match s.cells[c]? with
  | some (.live _ _ (some m)) => (check rd m.deps s).andThen fun ok s =>
      if ok then (.ok m, s) else evalTag C rd c d env (some m) s
  | some (.live _ _ none) => evalTag C rd c d env none s
  | _ => (.error referenceError, s)

mutual
/-- Read what a name is bound to (step 3.c of sec-evaluateconsttags): its version and its value, or the exception
    that is the value of the derived. For a name of a const tag that is not initialized there is no version, but a
    ReferenceError (const.forward-reference-runes); an initialized one whose tag follows is unspecified
    (const.forward-reference-runes.lazy). -/
def get (C : Cfg) : Bnd → Store → Res (Nat × Except Val Val)
  | .sig n, s => (.ok ((s.sig n).1, .ok (s.sig n).2), s)
  | .value v, s => (.ok (0, .ok v), s)
  | .late c x, s => match s.cells[c]? with
    | some (.live _ _ _) => (.ok (0, .ok (C.unspec x)), s)
    | _ => (.error referenceError, s)
  | .tag c d x env, s => (refresh C (getS C env) c d env s).andThen fun m s => (.ok (m.ver, pickR m.value x), s)
/-- Read a name in a scope (sec-resolvebinding): a ReferenceError without a binding. -/
def getS (C : Cfg) : List (String × Bnd) → String → Store → Res (Nat × Except Val Val)
  | [], _, s => (.ok (0, .error referenceError), s)
  | (y, b) :: env, x, s => if y = x then get C b s else getS C env x s
end

/-- Evaluate(e) in a scope (sec-algorithm-runtime-semantics). -/
def evalS (C : Cfg) (env : Scope) (e : TE) (s : Store) : Res Val :=
  (runP (getS C env) (exprP e) s).andThen fun r s => (r.1, s)

/-! ## The order in legacy mode -/

mutual
/-- The names that an expression references, in source text order (sec-legacytagorder step 2.b). -/
def refs : TE → List String
  | .lit _ => []
  | .var x => [x]
  | .arr es => refsL es
  | .obj kvs => refsP kvs
  | .mem e _ _ => refs e
  | .idx e i => refs e ++ refs i
  | .un _ e => refs e
  | .bin _ a b => refs a ++ refs b
  | .cond c a b => refs c ++ (refs a ++ refs b)
  | .call f args => refs f ++ refsL args
/-- `refs` for a list. -/
def refsL : List TE → List String
  | [] => []
  | e :: es => refs e ++ refsL es
/-- `refs` for the properties of an object literal. -/
def refsP : List (String × TE) → List String
  | [] => []
  | (_, e) :: kvs => refs e ++ refsP kvs
end

mutual
/-- The names that the default values and the computed keys of a pattern reference. -/
def patRefs : Pat → List String
  | .id _ => []
  | .obj ps => propRefs ps
  | .arr es => elemRefs es
  | .dflt p e => refs e ++ patRefs p
/-- `patRefs` for the properties of an object pattern. -/
def propRefs : Props → List String
  | .nil => []
  | .rest _ => []
  | .cons (.lit _) p ps => patRefs p ++ propRefs ps
  | .cons (.comp e) p ps => refs e ++ (patRefs p ++ propRefs ps)
/-- `patRefs` for the elements of an array pattern. -/
def elemRefs : Elems → List String
  | .nil => []
  | .rest p => patRefs p
  | .hole es => elemRefs es
  | .cons p es => patRefs p ++ elemRefs es
end

/-- All names that a const tag references. -/
def Tag.refs (d : Tag) : List String := Pkg10TemplateTags11.refs d.init ++ patRefs d.pat

/-- The const tags whose bindings the initializer of tag number `i` references, in the order of the first
    reference (sec-legacytagorder step 2.b). -/
def tagDeps (tags : List Tag) (i : Nat) : List Nat := match tags[i]? with
  | some d => (Pkg10TemplateTags11.refs d.init).filterMap fun x => tags.findIdx? (·.names.contains x)
  | none => []

/-- The abstract closure Visit of LegacyTagOrder (sec-legacytagorder): `path` are the tags that are being
    visited, `res` is the result so far. `none` is a cycle (const.cycle). -/
def visit (tags : List Tag) : Nat → List Nat → List Nat → Nat → Option (List Nat)
  | 0, _, _, _ => none
  | n + 1, path, res, i =>
    if i ∈ res then some res
    else if i ∈ path then none
    else ((tagDeps tags i).foldlM (visit tags n (i :: path)) res).map (· ++ [i])

/-- LegacyTagOrder ( tags ) (sec-legacytagorder), as the positions of the tags. -/
def legacyOrder (tags : List Tag) : Option (List Nat) :=
  (List.range tags.length).foldlM (visit tags (tags.length + 1) []) []

/-- The const tags in the order of their evaluation (sec-evaluateconsttags steps 1 and 2). A component with a
    cycle does not compile (const.cycle), so what it does is of no importance. -/
def Cfg.order (C : Cfg) (tags : List Tag) : List Tag :=
  if C.legacy then match legacyOrder tags with
    | some l => l.filterMap (tags[·]?)
    | none => tags
  else tags

/-! ## EvaluateConstTags -/

/-- The names of the const tags `ds`, whose first cell is `c`, before they are initialized. -/
def lates : Nat → List Tag → Scope
  | _, [] => []
  | c, d :: ds => d.names.map (fun x => (x, .late c x)) ++ lates (c + 1) ds

/-- The names of the const tag `d`, whose initializer is evaluated in `env` (step 3.c of
    sec-evaluateconsttags). -/
def binds (c : Nat) (d : Tag) (env : Scope) : Scope := d.names.map (fun x => (x, .tag c d x env))

/-- The scope after the const tags `ds`. -/
def scopeAfter : Nat → List Tag → Scope → Scope
  | _, [], env => env
  | c, d :: ds, env => scopeAfter (c + 1) ds (binds c d env ++ env)

/-- Step 3 of EvaluateConstTags (sec-evaluateconsttags): create the derived of each const tag, in order, and run
    it at once if `eager`. While it runs, it and the later ones are not initialized. -/
def declareL (C : Cfg) (eager : Bool) : Nat → List Tag → Scope → Store → Res Scope
  | _, [], env, s => (.ok env, s)
  | c, d :: ds, env, s =>
    if eager then (evalTag C (getS C env) c d env none s).andThen fun m s => match m.value with
      | .ok _ => declareL C eager (c + 1) ds (binds c d env ++ env) s
      | .error e => (.error e, s)
    else declareL C eager (c + 1) ds (binds c d env ++ env)
      { s with cells := s.cells.set c (.live d env none) }

/-- EvaluateConstTags (sec-evaluateconsttags): the scope of a new instance of a fragment with the const tags
    `tags`, in the scope `env`. All names are in scope from the start (sec-const-tag-scoping). -/
def declare (C : Cfg) (eager : Bool) (tags : List Tag) (env : Scope) (s : Store) : Res Scope :=
  declareL C eager s.cells.length (C.order tags) (lates s.cells.length (C.order tags) ++ env)
    { s with cells := s.cells ++ (C.order tags).map (fun _ => .uninit) }

/-! ## Templates and instances -/

/-- A node of a template (sec-annex-d-render-core). `comp uses kids` is a component element whose component
    renders, in this order, the snippets `uses` (`children` is the implicit children snippet), if they are
    given; its snippet props are the snippet blocks among `kids` (sec-snippets-as-props). The snippet blocks of
    a boundary are `failed` and `pending` (sec-svelte-boundary). -/
inductive Nd where
  | text (e : TE)
  | el (tag : String) (kids : List Nd)
  | const (d : Tag)
  | ifb (test : TE) (cons alt : List Nd)
  | each (coll : TE) (pat : Pat) (idx : Option String) (body : List Nd)
  | comp (uses : List String) (kids : List Nd)
  | boundary (kids : List Nd)
  | snippet (x : String) (body : List Nd)

/-- An instance (sec-instantiatefragment): `ifb b f` shows the branch `b`; `boundary true f` shows the snippet
    `failed`; `frag env kids` is a fragment with its scope and `item env f` an item with its scope. -/
inductive In where
  | text (s : String)
  | el (tag : String) (f : In)
  | none
  | ifb (b : Bool) (f : In)
  | each (items : List In)
  | item (env : Scope) (f : In)
  | comp (fs : List In)
  | boundary (failed : Bool) (f : In)
  | frag (env : Scope) (kids : List In)

mutual
/-- The HTML of an instance. -/
def view : In → String
  | .text s => s
  | .el tag f => "<" ++ tag ++ ">" ++ view f ++ "</" ++ tag ++ ">"
  | .none => ""
  | .ifb _ f | .item _ f | .boundary _ f => view f
  | .each fs | .comp fs | .frag _ fs => viewL fs
/-- `view` for a list. -/
def viewL : List In → String
  | [] => ""
  | x :: xs => view x ++ viewL xs
end

/-- The const tags that are direct children of a fragment (step 1 of sec-evaluateconsttags). -/
def tagsOf : List Nd → List Tag
  | [] => []
  | .const d :: ns => d :: tagsOf ns
  | _ :: ns => tagsOf ns

/-- Whether a fragment has a snippet block `x`. -/
def hasSnippet (x : String) : List Nd → Bool
  | [] => false
  | .snippet y _ :: ns => y == x || hasSnippet x ns
  | _ :: ns => hasSnippet x ns

/-- The text of an expression tag (sec-stringifytextvalue). -/
def textOf (v : Val) : String := if nullish v then "" else toText v

/-- The values of a collection (sec-each-block). -/
def items (v : Val) : Except Val (List Val) := match v with
  | .undef | .null => .ok []
  | .arr xs => .ok xs
  | _ => .error typeError

/-- The derived of item number `i` of an each block: the pattern of the context, with the element at this
    position (sec-createeachblock). -/
def itemTag (coll : TE) (pat : Pat) (i : Nat) : Tag := ⟨none, pat, .idx coll (.lit (.num i))⟩

/-- The binding of the index of an each block. -/
def idxBind (idx : Option String) (i : Nat) : Scope := match idx with
  | some x => [(x, .value (.int i))]
  | none => []

/-- The scope of item number `i`, whose derived has the cell `c`. -/
def itemScope (c : Nat) (coll : TE) (pat : Pat) (idx : Option String) (i : Nat) (env : Scope) : Scope :=
  binds c (itemTag coll pat i) env ++ (idxBind idx i ++ env)

/-- What a snippet prop of a component element has of the const tags `tags` of the content: the names whose value
    is known at compile time (snippet.props.const-reference). The others are not in scope. -/
def knownBinds (C : Cfg) (tags : List Tag) : Scope :=
  tags.flatMap fun d => d.names.filterMap fun x => (C.known d x).map fun v => (x, .value v)

/-- Perform `f` for each element of a list, with the old instance at its position. -/
def loop {ι : Type} (f : ι → Option In → Store → Res In) : List ι → List In → Store → Res (List In)
  | [], _, s => (.ok [], s)
  | i :: is, olds, s => (f i olds.head? s).andThen fun x s =>
      (loop f is olds.tail s).andThen fun xs s => (.ok (x :: xs), s)

/-- Create an instance of a fragment with the const tags `tags`, or update the old instance; `k` does it for its
    nodes (sec-instantiatefragment). -/
def withScope (C : Cfg) (eager : Bool) (tags : List Tag) (env : Scope)
    (k : Scope → List In → Store → Res (List In)) (old : Option In) (s : Store) : Res In := match old with
  | some (.frag env' kids) => (k env' kids s).andThen fun ks s => (.ok (.frag env' ks), s)
  | _ => (declare C eager tags env s).andThen fun env' s =>
      (k env' [] s).andThen fun ks s => (.ok (.frag env' ks), s)

/-- Create an item of an each block or update the old instance (sec-createeachblock). -/
def withItem (coll : TE) (pat : Pat) (idx : Option String) (env : Scope)
    (k : Scope → Option In → Store → Res In) (i : Nat) (old : Option In) (s : Store) : Res In := match old with
  | some (.item env' f) => (k env' (some f) s).andThen fun f s => (.ok (.item env' f), s)
  | _ =>
    let c := s.cells.length
    let env' := itemScope c coll pat idx i env
    (k env' none { s with cells := s.cells ++ [.live (itemTag coll pat i) env none] }).andThen fun f s =>
      (.ok (.item env' f), s)

/-- The old instance of the branch `b`. -/
def oldIf (b : Bool) : Option In → Option In
  | some (.ifb b' f) => if b' = b then some f else none
  | _ => none
/-- The old instance of the content of an element. -/
def oldEl : Option In → Option In
  | some (.el _ f) => some f
  | _ => none
/-- The old items of an each block. -/
def oldItems : Option In → List In
  | some (.each fs) => fs
  | _ => []
/-- The old snippets of a component. -/
def oldComp : Option In → List In
  | some (.comp fs) => fs
  | _ => []
/-- The old instance of a boundary that shows its snippet `failed`, or (with `false`) its content. -/
def oldBoundary (b : Bool) : Option In → Option In
  | some (.boundary b' f) => if b' = b then some f else none
  | _ => none

mutual
/-- Create an instance of a node in the scope `env`, or update the old one after assignments
    (sec-instantiatefragment, sec-flushing). -/
def upN (C : Cfg) : Nd → Scope → Option In → Store → Res In
  | .text e, env, _, s => (evalS C env e s).andThen fun v s => (.ok (.text (textOf v)), s)
  | .el tag kids, env, old, s =>
    (withScope C C.eager (tagsOf kids) env (upL C kids) (oldEl old) s).andThen fun f s => (.ok (.el tag f), s)
  | .const _, _, _, s => (.ok .none, s)
  | .snippet _ _, _, _, s => (.ok .none, s)
  | .ifb t a b, env, old, s => (evalS C env t s).andThen fun v s =>
      if truthy v then (withScope C C.eager (tagsOf a) env (upL C a) (oldIf true old) s).andThen fun f s =>
        (.ok (.ifb true f), s)
      else (withScope C C.eager (tagsOf b) env (upL C b) (oldIf false old) s).andThen fun f s =>
        (.ok (.ifb false f), s)
  | .each coll pat idx body, env, old, s => (evalS C env coll s).andThen fun v s => match items v with
      | .error e => (.error e, s)
      | .ok xs => (loop (withItem coll pat idx env
          (fun env' old s => withScope C C.eager (tagsOf body) env' (upL C body) old s))
          (List.range xs.length) (oldItems old) s).andThen fun fs s => (.ok (.each fs), s)
  | .comp uses kids, env, old, s =>
    -- sec-componentsnippetprops: the snippet props are evaluated outside the scope of the content
    (loop (fun x old s =>
      if x = "children" ∧ hasSnippet "children" kids = false then
        withScope C C.eager (tagsOf kids) env (upL C kids) old s
      else upSnippet C x kids (knownBinds C (tagsOf kids) ++ env) old s) uses (oldComp old) s).andThen
      fun fs s => (.ok (.comp fs), s)
  | .boundary kids, env, old, s =>
    -- `failed` and `pending` have const tags of their own, which run when they are read
    let snip := fun (x : String) (old : Option In) (s : Store) =>
      withScope C false (tagsOf kids) env (fun env' olds s =>
        (upSnippet C x kids env' olds.head? s).andThen fun f s => (.ok [f], s)) old s
    if C.server && hasSnippet "pending" kids then
      (snip "pending" none s).andThen fun f s => (.ok (.boundary false f), s)
    else match oldBoundary true old with
      | some f => (snip "failed" (some f) s).andThen fun f s => (.ok (.boundary true f), s)
      | none => match withScope C C.eager (tagsOf kids) env (upL C kids) (oldBoundary false old) s with
        | (.ok f, s) => (.ok (.boundary false f), s)
        | (.error e, s) =>
          if C.catches && hasSnippet "failed" kids then
            (snip "failed" none s).andThen fun f s => (.ok (.boundary true f), s)
          else (.error e, s)
/-- `upN` for the nodes of a fragment, in order. -/
def upL (C : Cfg) : List Nd → Scope → List In → Store → Res (List In)
  | [], _, _, s => (.ok [], s)
  | nd :: ns, env, olds, s => (upN C nd env olds.head? s).andThen fun x s =>
      (upL C ns env olds.tail s).andThen fun xs s => (.ok (x :: xs), s)
/-- The snippet block `x` of a fragment, rendered in the scope `env`; nothing if there is none. -/
def upSnippet (C : Cfg) (x : String) : List Nd → Scope → Option In → Store → Res In
  | [], _, _, s => (.ok .none, s)
  | .snippet y body :: ns, env, old, s =>
    if y = x then withScope C C.eager (tagsOf body) env (upL C body) old s else upSnippet C x ns env old s
  | _ :: ns, env, old, s => upSnippet C x ns env old s
end

/-- Create an instance of a fragment in the scope `env` (`none`), or update the old one. -/
def upF (C : Cfg) (ns : List Nd) (env : Scope) (old : Option In) (s : Store) : Res In :=
  withScope C C.eager (tagsOf ns) env (upL C ns) old s

/-- The store before the mount, where the state variables have the values `σ`. -/
def start (σ : List Val) : Store := ⟨σ.map fun v => (0, v), [], []⟩

end SvelteRender.Pkg10TemplateTags11
