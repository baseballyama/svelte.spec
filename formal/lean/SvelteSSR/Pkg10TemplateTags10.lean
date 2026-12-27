/-
  Annex D.7 (SvelteSSR), package 10-template-tags-10: snippets created with `createRawSnippet` in the
  templates that render them (sec-create-raw-snippet).

  The expressions, scopes and parameters are those of `SvelteRender/Pkg10TemplateTags06.lean`; the parsing
  of HTML is `parseHtml` (sec-annex-d-ssr-parse), and the insertion with its warning is `rawInsert` of
  `SvelteStatic/Pkg00Front09Dom.lean`. New here:

  * `RawFn`: the function given to `createRawSnippet`, an oracle: it gets the list of its getters and
    completes with an object `Obj` that has `render` and maybe `setup`. `setup` gets the element (`El`), may
    change it, creates effects, and may return a teardown function (`Su`). An effect (`Op`) logs, changes the
    element, and may return a teardown function.
  * `getterScope`, `getters`: one function for each argument; calling it evaluates the argument in the scope
    of the render tag, with the values that the state cells have at the time of the call.
  * `rawNew`: RenderRawSnippet (sec-renderrawsnippet).
  * `mL`, `mN`: instantiation, and with the nodes of the server-rendered DOM (`Sv`) hydration; `uL`, `uN`:
    the block effects and template effects of a flush; `pN`: the user effects, after them. So a flush is
    `flushC`, a mount or a hydration `mountC`, and `Steps`, `Reach` are the runs of a component.
  * `sL`, `sN`: the server output (sec-createrawsnippet-server); `number` gives its nodes identities, as
    the parsing of the HTML by the browser does.

  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteRender.Pkg10TemplateTags06Shows
import SvelteStatic.Pkg00Front09Dom

namespace SvelteSSR.Pkg10TemplateTags10

open SvelteRender (R Err)
open SvelteRender.Pkg10TemplateTags06 (Rd Sg Res Bnd Env Ops bndVal envLook eval Param paramScope itemEnvs lift)
open SvelteStatic.Pkg00Front09 (rawInsert trim SingleElement)

set_option autoImplicit false

/-! ## What `createRawSnippet` gets -/

/-- A DOM node: the nodes that parsing HTML yields (sec-annex-d-ssr-dom). -/
abbrev Hn := DNode Unit

/-- What a run of an effect does (sec-runeffect): it logs `say`, changes the element by `edit`, and returns a
    teardown function that logs `stop`, or none. -/
structure Op (V : Type) where
  say : V
  edit : Hn → Hn
  stop : Option V

/-- What `setup` receives (snippet.raw.setup): the element `el`, whose content is `node` (none when the HTML
    has no node), and the node after it in the child list that holds it, if any. -/
structure El where
  el : Nat
  node : Option Hn
  next : Option Nat

/-- What a call of `setup` does (snippet.raw.setup, snippet.raw.teardown): it logs `say`, changes the element
    by `edit`, creates the effects `effs`, and returns a teardown function that logs `stop`, or no
    function. -/
structure Su (V : Type) where
  say : V
  edit : Hn → Hn
  effs : List (Rd V (Op V))
  stop : Option V

/-- The object that the function returns (sec-createrawsnippet): `render`, and `setup`, which is none for
    `undefined` and for `null`. -/
structure Obj (V : Type) where
  render : Rd V Str
  setup : Option (El → Rd V (Su V))

/-- The function given to `createRawSnippet` (sec-createrawsnippet): it gets the list of the getters; to call
    a getter is to perform the computation in the list. -/
abbrev RawFn (V : Type) := List (Rd V V) → Rd V (Obj V)

/-- A snippet (sec-snippet-values): a snippet block of the component, or the result of
    `createRawSnippet`. Both see the scope of the instance script. -/
inductive Def (V : Type) (N : Type) where
  | block (params : List (Param V)) (body : List N)
  | raw (fn : RawFn V)

/-- A node of a template (sec-annex-d-render-core): text, an element whose `onclick` handler performs
    assignments, an if block, an unkeyed each block, and a render tag. -/
inductive Nd (V : Type) where
  | text (e : Rd V V)
  | el (tag : String) (acts : List (String × Rd V V)) (kids : List (Nd V))
  | ifb (test : Rd V V) (cons alt : List (Nd V))
  | each (coll : Rd V V) (ctx : String) (idx : Option String) (body : List (Nd V))
  | render (callee : Rd V V) (opt : Bool) (args : List (Rd V V))

/-- What a component has besides its template: the development mode, the snippets (a snippet value names one
    by its number), and the scope of the instance script. -/
structure Prog (V : Type) where
  dev : Bool
  defs : List (Def V (Nd V))
  root : Env V

/-! ## Getters -/

section getters
variable {V : Type}

/-- The name under which the getter number `i` is in the scope of a rendered raw snippet. It is not an
    identifier, so it hides no name of the script. -/
def gname (i : Nat) : String := String.ofList (List.replicate (i + 1) '#')

/-- The bindings of the getters of the arguments `args`, numbered from `i` (sec-renderrawsnippet step 1):
    each evaluates its argument in the scope `tag` of the render tag when it is called. -/
def getterBinds (tag : Env V) : Nat → List (Rd V V) → Env V
  | _, [] => []
  | i, a :: as => (gname i, .thunk false a tag) :: getterBinds tag (i + 1) as

/-- The scope in which the code of a rendered raw snippet runs: its getters, and the scope of the script. -/
def getterScope (tag : Env V) (args : List (Rd V V)) (root : Env V) : Env V := getterBinds tag 0 args ++ root

/-- The getters that the function receives, for `n` arguments (snippet.raw.getters). -/
def getters (n : Nat) : List (Rd V V) := (List.range n).map fun i => .read (gname i) .ret

end getters

/-! ## Instances -/

/-- An event: `call id n`: the function given to `createRawSnippet` is called with `n` getters, for the
    render number `id`; `render id`: `render` is called; `warn id`: the runtime warning
    `invalid_raw_snippet_render`; `insert id a`: the element is inserted before the anchor `a`;
    `adopt id e`: the server-rendered element `e` is adopted; `setup id e v`: `setup` is called with `e` and
    logs `v`; `stop id v`: the teardown function that `setup` returned is called; `run id k v`,
    `halt id k v`: the effect number `k` that `setup` created runs, or its teardown function does. -/
inductive Ev (V : Type) where
  | call (id n : Nat)
  | render (id : Nat)
  | warn (id : Nat)
  | insert (id a : Nat)
  | adopt (id e : Nat)
  | setup (id : Nat) (e : El) (v : V)
  | stop (id : Nat) (v : V)
  | run (id k : Nat) (v : V)
  | halt (id k : Nat) (v : V)

/-- What the creation of a rendered raw snippet fixes: its number, its anchor and the identity of its
    element; the scope of its code; the number of getters; whether it was hydrated; the first node of its HTML;
    whether there was a warning; and what `setup` did. -/
structure Born (V : Type) where
  id : Nat
  anchor : Nat
  el : Nat
  env : Env V
  n : Nat
  hyd : Bool
  first : Option Hn
  warned : Bool
  su : Option (Su V)

/-- A rendered raw snippet: its creation, its element now, and for each effect that `setup` created its last
    reads and what its last run did; none before the first run. -/
structure RawIn (V : Type) where
  b : Born V
  node : Option Hn
  effs : List (Rd V (Op V) × Option (List (Sg V) × Op V))

/-- An instance of a node or of a fragment: `text id s`, `el id tag env acts kids`; `blk key frs`: the branch
    slot of an if block or the items of an each block; `tag a key ks`: a render tag with its anchor, where
    `key` is 0 without a snippet and `n + 1` for the snippet number `n`; `fr env kids`: a fragment with its
    scope; `raw r`: a rendered raw snippet. -/
inductive In (V : Type) where
  | text (id : Nat) (s : String)
  | el (id : Nat) (tag : String) (env : Env V) (acts : List (String × Rd V V)) (kids : List (In V))
  | blk (key : Nat) (frs : List (In V))
  | tag (a : Nat) (key : Nat) (ks : List (In V))
  | fr (env : Env V) (kids : List (In V))
  | raw (r : RawIn V)

/-- The next identity, and the events so far. -/
structure St (V : Type) where
  next : Nat
  log : List (Ev V)

/-! ## The server output and its DOM -/

/-- The server output (sec-ssr-construct-output): text, an element, a group for a block, an item or a render
    tag (the hydration markers), and the string that a raw snippet outputs. -/
inductive Ht where
  | text (s : String)
  | el (tag : String) (kids : List Ht)
  | grp (ks : List Ht)
  | raw (html : Str)

/-- The server-rendered DOM that hydration adopts, with the identities of its nodes. `raw id ns`: the nodes
    that the HTML of a raw snippet gave; `id` is the first of them. -/
inductive Sv where
  | text (id : Nat)
  | el (id : Nat) (tag : String) (kids : List Sv)
  | grp (ks : List Sv)
  | raw (id : Nat) (ns : List Hn)

mutual
/-- The DOM of the server output: the browser parses the HTML, and the nodes get identities from `i`. -/
def number : Nat → Ht → Sv × Nat
  | i, .text _ => (.text i, i + 1)
  | i, .el tag ks => (.el i tag (numberL (i + 1) ks).1, (numberL (i + 1) ks).2)
  | i, .grp ks => (.grp (numberL i ks).1, (numberL i ks).2)
  | i, .raw h => (.raw i (parseHtml h), i + 1)
/-- `number` for a list. -/
def numberL : Nat → List Ht → List Sv × Nat
  | i, [] => ([], i)
  | i, h :: hs => ((number i h).1 :: (numberL (number i h).2 hs).1, (numberL (number i h).2 hs).2)
end

section
variable {V : Type}

/-- The server-rendered DOM does not have the node that the template expects. The model stops; what the
    implementation does then is sec-hydration-mismatch. -/
def mismatch {α : Type} : R V α := .error (.model "hydration mismatch")

/-- The first node of the DOM to adopt, and the rest. -/
def uncons : Option (List Sv) → R V (Option Sv × Option (List Sv))
  | none => .ok (none, none)
  | some (d :: ds) => .ok (some d, some ds)
  | some [] => mismatch
/-- No node is left. -/
def takeEnd : Option (List Sv) → R V Unit
  | some (_ :: _) => mismatch
  | _ => .ok ()
/-- A text node: a new one, or the server-rendered one. -/
def takeText : Option Sv → St V → R V (Nat × St V)
  | none, st => .ok (st.next, { st with next := st.next + 1 })
  | some (.text id), st => .ok (id, st)
  | some _, _ => mismatch
/-- An element: a new one, or the server-rendered one with the nodes of its content. -/
def takeEl (tag : String) : Option Sv → St V → R V (Nat × Option (List Sv) × St V)
  | none, st => .ok (st.next, none, { st with next := st.next + 1 })
  | some (.el id t ks), st => if t = tag then .ok (id, some ks, st) else mismatch
  | some _, _ => mismatch
/-- The content of a block, an item or a render tag. -/
def takeGrp : Option Sv → R V (Option (List Sv))
  | none => .ok none
  | some (.grp ks) => .ok (some ks)
  | some _ => mismatch
/-- The nodes of a raw snippet in the server-rendered DOM. -/
def takeRaw : Option (List Sv) → R V (Option (Nat × List Hn))
  | none => .ok none
  | some [.raw id ns] => .ok (some (id, ns))
  | some _ => mismatch

/-! ## RenderRawSnippet -/

variable (O : Ops V) (σ : List V) (P : Prog V)

/-- Insert the node `e` before the node `a` of a child list (DOM, insert). -/
def insertBefore (a e : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then e :: x :: xs else x :: insertBefore a e xs

/-- The next sibling of the node `e` in a child list (DOM, next sibling). -/
def nextOf (e : Nat) : List Nat → Option Nat
  | x :: y :: xs => if x = e then some y else nextOf e (y :: xs)
  | _ => none

/-- Steps 3 and 4 of RenderRawSnippet (sec-renderrawsnippet) for the render number `id` with the element
    identity `id` when it is created: the identity of the element, its content, whether there is a warning,
    the child list with the anchor `a` afterwards, and the events. When `srv` has the nodes of the
    server-rendered DOM, the first one is adopted, and `render` is not evaluated. -/
def element (id a : Nat) (env : Env V) (render : Rd V Str) :
    Option (Nat × List Hn) → R V (Nat × Option Hn × Bool × List Nat × List (Ev V))
  | some (e, ns) => .ok (e, ns.head?, false, [e, a], [.adopt id e])
  | none => do
    let html ← lift (eval O σ env render)
    let (first, ws) := rawInsert P.dev html
    let par := match first with | some _ => insertBefore a id [a] | none => [a]
    pure (id, first, !ws.isEmpty, par, .render id :: (ws.map fun _ => .warn id) ++
      (match first with | some _ => [.insert id a] | none => []))

/-- RenderRawSnippet (sec-renderrawsnippet) for a render tag with the anchor `a` and the arguments `args`, in
    the scope `tag`. The effects that `setup` creates have not run yet: they are user effects
    (sec-createeffect). -/
def rawNew (tag : Env V) (a : Nat) (args : List (Rd V V)) (fn : RawFn V) (srv : Option (Nat × List Hn))
    (st : St V) : R V (RawIn V × St V) := do
  let env := getterScope tag args P.root
  let obj ← lift (eval O σ env (fn (getters args.length)))
  let (e, first, warned, par, evs) ← element O σ P st.next a env obj.render srv
  let b : Born V := ⟨st.next, a, e, env, args.length, srv.isSome, first, warned, none⟩
  match obj.setup with
  | none => pure (⟨b, first, []⟩, ⟨st.next + 1, st.log ++ .call st.next args.length :: evs⟩)
  | some f => do
    let el : El := ⟨e, first, nextOf e par⟩
    let su ← lift (eval O σ env (f el))
    pure (⟨{ b with su := some su }, first.map su.edit, su.effs.map (·, none)⟩,
      ⟨st.next + 1, st.log ++ .call st.next args.length :: evs ++ [.setup st.next el su.say]⟩)

/-! ## Instantiation and hydration -/

/-- The snippet that a render tag renders (sec-renderrendertag step 3): the one that its callee evaluates to;
    none when the tag is optional and the callee is nullish. -/
def target (env : Env V) (callee : Rd V V) (opt : Bool) : R V (Option (Nat × Def V (Nd V))) :=
  match (eval O σ env callee).2 with
  | .error e => .error (.js e)
  | .ok v => match O.snip? v with
    | some n => match P.defs[n]? with
      | some d => .ok (some (n, d))
      | none => .error (.model "unknown snippet")
    | none => if opt && O.nullish v then .ok none else .error (.js O.notSnippet)

/-- A new anchor of a render tag. -/
def St.anchor (st : St V) : St V := { st with next := st.next + 1 }

mutual
/-- Instantiate the nodes of a fragment in its scope, in order (sec-instantiatefragment); hydrate them when
    the nodes of the server-rendered DOM are given. -/
def mL : Nat → Env V → List (Nd V) → Option (List Sv) → St V → R V (List (In V) × St V)
  | 0, _, _, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, _, [], ds, st => do
    takeEnd ds
    pure ([], st)
  | n + 1, env, nd :: ns, ds, st => do
    let (d, ds) ← uncons ds
    let (x, st) ← mN n env nd d st
    let (xs, st) ← mL n env ns ds st
    pure (x :: xs, st)
/-- Instantiate or hydrate one node. -/
def mN : Nat → Env V → Nd V → Option Sv → St V → R V (In V × St V)
  | 0, _, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, env, nd, d, st => match nd with
    | .text e => do
      let v ← lift (eval O σ env e)
      let (id, st) ← takeText d st
      pure (.text id (O.text v), st)
    | .el tag acts kids => do
      let (id, ds, st) ← takeEl tag d st
      let (ks, st) ← mL n env kids ds st
      pure (.el id tag env acts ks, st)
    | .ifb t c a => do
      let v ← lift (eval O σ env t)
      let ds ← takeGrp d
      let (ks, st) ← mL n env (if O.truthy v then c else a) ds st
      pure (.blk (if O.truthy v then 1 else 0) [.fr env ks], st)
    | .each coll ctx idx body => do
      let v ← lift (eval O σ env coll)
      let ds ← takeGrp d
      let (ks, st) ← mFs n (itemEnvs O env coll ctx idx (O.list v).length) body ds st
      pure (.blk 0 ks, st)
    | .render callee opt args => do
      let ds ← takeGrp d
      match ← target O σ P env callee opt with
      | none => do
        takeEnd ds
        pure (.tag st.next 0 [], st.anchor)
      | some (i, s) => do
        let (ks, st') ← mT n env st.next s args ds st.anchor
        pure (.tag st.next (i + 1) ks, st')
/-- What a render tag with the anchor `a` shows: an instance of the body of a snippet block in the snippet
    scope (sec-rendersnippet), or a rendered raw snippet (sec-renderrawsnippet). -/
def mT : Nat → Env V → Nat → Def V (Nd V) → List (Rd V V) → Option (List Sv) → St V →
    R V (List (In V) × St V)
  | 0, _, _, _, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, env, a, s, args, ds, st => match s with
    | .block ps body => do
      let (ks, st) ← mL n (paramScope O env ps args P.root) body ds st
      pure ([.fr (paramScope O env ps args P.root) ks], st)
    | .raw fn => do
      let srv ← takeRaw ds
      let (r, st) ← rawNew O σ P env a args fn srv st
      pure ([.raw r], st)
/-- Instantiate or hydrate a fragment in each of the scopes, in order (sec-createeachblock). -/
def mFs : Nat → List (Env V) → List (Nd V) → Option (List Sv) → St V → R V (List (In V) × St V)
  | 0, _, _, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, [], _, ds, st => do
    takeEnd ds
    pure ([], st)
  | n + 1, e :: es, ns, ds, st => do
    let (d, ds) ← uncons ds
    let g ← takeGrp d
    let (ks, st) ← mL n e ns g st
    let (xs, st) ← mFs n es ns ds st
    pure (.fr e ks :: xs, st)
end

/-! ## Flushes -/

/-- The teardown functions of the effects of a rendered raw snippet, numbered from `k`. -/
def halts (id : Nat) : Nat → List (Rd V (Op V) × Option (List (Sg V) × Op V)) → List (Ev V)
  | _, [] => []
  | k, (_, s) :: es => (match s with | some (_, ⟨_, _, some v⟩) => [.halt id k v] | _ => []) ++ halts id (k + 1) es

/-- The call of the teardown function that `setup` returned (sec-renderrawsnippet step 5). -/
def stopOf (b : Born V) : List (Ev V) := match b.su with
  | some ⟨_, _, _, some v⟩ => [.stop b.id v]
  | _ => []

mutual
/-- What the destruction of an instance runs (sec-destroyeffect): for a rendered raw snippet, the teardown
    functions of its effects, and then the one that `setup` returned. -/
def stops : In V → List (Ev V)
  | .text _ _ => []
  | .el _ _ _ _ ks => stopsL ks
  | .blk _ ks => stopsL ks
  | .tag _ _ ks => stopsL ks
  | .fr _ ks => stopsL ks
  | .raw r => halts r.b.id 0 r.effs ++ stopOf r.b
/-- `stops` for a list. -/
def stopsL : List (In V) → List (Ev V)
  | [] => []
  | x :: xs => stops x ++ stopsL xs
end

/-- Destroy instances. -/
def St.destroy (st : St V) (xs : List (In V)) : St V := { st with log := st.log ++ stopsL xs }

mutual
/-- The block effects and template effects of the nodes of a fragment in a flush (sec-flush). -/
def uL : Nat → Env V → List (Nd V) → List (In V) → St V → R V (List (In V) × St V)
  | 0, _, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, env, nd :: ns, x :: xs, st => do
    let (x, st) ← uN n env nd x st
    let (xs, st) ← uL n env ns xs st
    pure (x :: xs, st)
  | _ + 1, _, [], [], st => .ok ([], st)
  | _ + 1, _, _, _, _ => .error (.model "instance mismatch")
/-- The effects of one node (sec-updatebranchslot for blocks and render tags): the branch with the same key
    is kept, and its effects run; otherwise the new branch is created, and then the old one is destroyed. -/
def uN : Nat → Env V → Nd V → In V → St V → R V (In V × St V)
  | 0, _, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, env, nd, x, st => match nd, x with
    | .text e, .text id _ => do
      let v ← lift (eval O σ env e)
      pure (.text id (O.text v), st)
    | .el _ _ kids, .el id tag env0 acts ks => do
      let (ks, st) ← uL n env kids ks st
      pure (.el id tag env0 acts ks, st)
    | .ifb t c a, .blk key ks => do
      let v ← lift (eval O σ env t)
      if key = (if O.truthy v then 1 else 0) then do
        let (ks, st) ← uB n (if O.truthy v then c else a) ks st
        pure (.blk key ks, st)
      else do
        let (ks', st) ← mL O σ P n env (if O.truthy v then c else a) none st
        pure (.blk (if O.truthy v then 1 else 0) [.fr env ks'], st.destroy ks)
    | .each coll ctx idx body, .blk _ ks => do
      let v ← lift (eval O σ env coll)
      let (ks, st) ← uFs n (itemEnvs O env coll ctx idx (O.list v).length) body ks st
      pure (.blk 0 ks, st)
    | .render callee opt args, .tag a key ks => do
      match ← target O σ P env callee opt with
      | none => pure (.tag a 0 [], st.destroy ks)
      | some (i, s) =>
        if key = i + 1 then
          match s with
          | .block _ body => do
            let (ks, st) ← uB n body ks st
            pure (.tag a key ks, st)
          -- no effect calls the function or `render` again (snippet.raw.not-reactive)
          | .raw _ => pure (.tag a key ks, st)
        else do
          let (ks', st) ← mT O σ P n env a s args none st
          pure (.tag a (i + 1) ks', st.destroy ks)
    | _, _ => .error (.model "instance mismatch")
/-- The effects of the fragment that a branch slot shows. -/
def uB : Nat → List (Nd V) → List (In V) → St V → R V (List (In V) × St V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, ns, [.fr env ks], st => do
    let (ks, st) ← uL n env ns ks st
    pure ([.fr env ks], st)
  | _ + 1, _, _, _ => .error (.model "instance mismatch")
/-- The items of an unkeyed each block (each.unkeyed.positional). -/
def uFs : Nat → List (Env V) → List (Nd V) → List (In V) → St V → R V (List (In V) × St V)
  | 0, _, _, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, [], _, xs, st => .ok ([], st.destroy xs)
  | n + 1, e :: es, ns, [], st => mFs O σ P n (e :: es) ns none st
  | n + 1, _ :: es, ns, .fr env ks :: xs, st => do
    let (ks, st) ← uL n env ns ks st
    let (xs, st) ← uFs n es ns xs st
    pure (.fr env ks :: xs, st)
  | _ + 1, _, _, _, _ => .error (.model "instance mismatch")
end

variable [DecidableEq V]

/-- The user effect number `k` of a rendered raw snippet in a flush (sec-runeffect): it runs when it has not
    run yet, or when a signal that it read has another value; then its teardown function runs before. -/
def runEff (id k : Nat) (env : Env V) (node : Option Hn) :
    Rd V (Op V) × Option (List (Sg V) × Op V) →
    R V ((Rd V (Op V) × Option (List (Sg V) × Op V)) × Option Hn × List (Ev V))
  | (e, none) => do
    let o ← lift (eval O σ env e)
    pure ((e, some ((eval O σ env e).1, o)), node.map o.edit, [.run id k o.say])
  | (e, some (t, w)) =>
    if (eval O σ env e).1 = t then .ok ((e, some (t, w)), node, [])
    else do
      let o ← lift (eval O σ env e)
      pure ((e, some ((eval O σ env e).1, o)), node.map o.edit,
        (match w.stop with | some v => [.halt id k v] | none => []) ++ [.run id k o.say])

/-- The user effects of a rendered raw snippet, in the order of their creation, numbered from `k`. -/
def runEffs (id : Nat) (env : Env V) : Nat → Option Hn → List (Rd V (Op V) × Option (List (Sg V) × Op V)) →
    R V (List (Rd V (Op V) × Option (List (Sg V) × Op V)) × Option Hn × List (Ev V))
  | _, node, [] => .ok ([], node, [])
  | k, node, e :: es => do
    let (e, node, l) ← runEff O σ id k env node e
    let (es, node, l') ← runEffs id env (k + 1) node es
    pure (e :: es, node, l ++ l')

mutual
/-- The user effects of an instance, in document order, after the block effects (sec-flush). -/
def pN : In V → R V (In V × List (Ev V))
  | .text id s => .ok (.text id s, [])
  | .el id tag env acts ks => do
    let (ks, l) ← pL ks
    pure (.el id tag env acts ks, l)
  | .blk key ks => do
    let (ks, l) ← pL ks
    pure (.blk key ks, l)
  | .tag a key ks => do
    let (ks, l) ← pL ks
    pure (.tag a key ks, l)
  | .fr env ks => do
    let (ks, l) ← pL ks
    pure (.fr env ks, l)
  | .raw r => do
    let (es, node, l) ← runEffs O σ r.b.id r.b.env 0 r.node r.effs
    pure (.raw ⟨r.b, node, es⟩, l)
/-- `pN` for a list. -/
def pL : List (In V) → R V (List (In V) × List (Ev V))
  | [] => .ok ([], [])
  | x :: xs => do
    let (x, l) ← pN x
    let (xs, l') ← pL xs
    pure (x :: xs, l ++ l')
end

/-! ## Runs of a component -/

/-- Mount the template `ns`, or hydrate it when the server-rendered DOM is given, and run the effects
    (sec-term-mount). -/
def mountC (n : Nat) (ns : List (Nd V)) (ds : Option (List Sv)) (st : St V) : R V (List (In V) × St V) := do
  let (xs, st) ← mL O σ P n P.root ns ds st
  let (xs, l) ← pL O σ xs
  pure (xs, { st with log := st.log ++ l })

/-- A flush of the component, with the present values `σ` of the state cells (sec-term-flush). -/
def flushC (n : Nat) (ns : List (Nd V)) (xs : List (In V)) (st : St V) : R V (List (In V) × St V) := do
  let (xs, st) ← uL O σ P n P.root ns xs st
  let (xs, l) ← pL O σ xs
  pure (xs, { st with log := st.log ++ l })

end

section
variable {V : Type} [DecidableEq V] (O : Ops V) (P : Prog V)

/-- Unmount the component (sec-term-unmount): its instance is destroyed. -/
def unmountC (xs : List (In V)) (st : St V) : St V := st.destroy xs

/-- Any number of flushes, each after the state cells got any values. -/
inductive Steps (ns : List (Nd V)) : List V → List (In V) → St V → List V → List (In V) → St V → Prop
  | refl {σ : List V} {xs : List (In V)} {st : St V} : Steps ns σ xs st σ xs st
  | flush {σ0 σ σ' : List V} {xs0 xs xs' : List (In V)} {st0 st st' : St V} {n : Nat} :
      Steps ns σ0 xs0 st0 σ xs st → flushC O σ' P n ns xs st = .ok (xs', st') →
      Steps ns σ0 xs0 st0 σ' xs' st'

/-- The instances of the template `ns` that a run of the component reaches from the mount (`ds` is none) or
    the hydration of the server-rendered DOM `ds`: any values of the state cells, and then flushes. -/
inductive Reach (ns : List (Nd V)) (ds : Option (List Sv)) : List V → List (In V) → St V → Prop
  | mount {σ : List V} {n i : Nat} {xs : List (In V)} {st : St V} :
      mountC O σ P n ns ds ⟨i, []⟩ = .ok (xs, st) → Reach ns ds σ xs st
  | flush {σ σ' : List V} {n : Nat} {xs xs' : List (In V)} {st st' : St V} : Reach ns ds σ xs st →
      flushC O σ' P n ns xs st = .ok (xs', st') → Reach ns ds σ' xs' st'

end

/-! ## The DOM -/

section
variable {V : Type}

mutual
/-- The DOM nodes of an instance, in document order. -/
def view : In V → List Hn
  | .text _ s => [.text s.toList]
  | .el _ tag _ _ ks => [.element .html tag.toList [] [] (viewL ks)]
  | .blk _ ks => viewL ks
  | .tag _ _ ks => viewL ks
  | .fr _ ks => viewL ks
  | .raw r => r.node.toList
/-- `view` for a list. -/
def viewL : List (In V) → List Hn
  | [] => []
  | x :: xs => view x ++ viewL xs
end

mutual
/-- The rendered raw snippets of an instance, in document order. -/
def raws : In V → List (RawIn V)
  | .text _ _ => []
  | .el _ _ _ _ ks => rawsL ks
  | .blk _ ks => rawsL ks
  | .tag _ _ ks => rawsL ks
  | .fr _ ks => rawsL ks
  | .raw r => [r]
/-- `raws` for a list. -/
def rawsL : List (In V) → List (RawIn V)
  | [] => []
  | x :: xs => raws x ++ rawsL xs
end

mutual
/-- The nodes of the server output; the string of a raw snippet is verbatim. -/
def markup : Ht → List Hn
  | .text s => [.text s.toList]
  | .el tag ks => [.element .html tag.toList [] [] (markupL ks)]
  | .grp ks => markupL ks
  | .raw h => [.raw h]
/-- `markup` for a list. -/
def markupL : List Ht → List Hn
  | [] => []
  | x :: xs => markup x ++ markupL xs
end

/-! ## The server -/

variable (O : Ops V) (σ : List V) (P : Prog V)

/-- The values of the arguments of a render tag, which the server evaluates before it calls the snippet
    (sec-render-tag-server). -/
def argVals (env : Env V) : List (Rd V V) → R V (List V)
  | [] => .ok []
  | a :: as => do
    let v ← lift (eval O σ env a)
    let vs ← argVals env as
    pure (v :: vs)

/-- A raw snippet on the server (sec-createrawsnippet-server): the function gets one getter for each argument,
    which returns the value of the argument, and the output is the String that `render` returns,
    trimmed. -/
def rawServer (env : Env V) (args : List (Rd V V)) (fn : RawFn V) : R V (Str × List (Ev V)) := do
  let vs ← argVals O σ env args
  let genv := getterScope [] (vs.map .ret) P.root
  let obj ← lift (eval O σ genv (fn (getters args.length)))
  let html ← lift (eval O σ genv obj.render)
  pure (trim html, [.call 0 args.length, .render 0])

mutual
/-- The server output of the nodes of a fragment, in order, and what the code of its raw snippets did. -/
def sL : Nat → Env V → List (Nd V) → R V (List Ht × List (Ev V))
  | 0, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, _, [] => .ok ([], [])
  | n + 1, env, nd :: ns => do
    let (a, l) ← sN n env nd
    let (b, l') ← sL n env ns
    pure (a :: b, l ++ l')
/-- The server output of one node (render.server for a render tag). -/
def sN : Nat → Env V → Nd V → R V (Ht × List (Ev V))
  | 0, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, env, nd => match nd with
    | .text e => do
      let v ← lift (eval O σ env e)
      pure (.text (O.text v), [])
    | .el tag _ kids => do
      let (ks, l) ← sL n env kids
      pure (.el tag ks, l)
    | .ifb t c a => do
      let v ← lift (eval O σ env t)
      let (ks, l) ← sL n env (if O.truthy v then c else a)
      pure (.grp ks, l)
    | .each coll ctx idx body => do
      let v ← lift (eval O σ env coll)
      let (ks, l) ← sFs n (itemEnvs O env coll ctx idx (O.list v).length) body
      pure (.grp ks, l)
    | .render callee opt args => do
      match ← target O σ P env callee opt with
      | none => pure (.grp [], [])
      | some (_, s) => do
        let (ks, l) ← sT n env s args
        pure (.grp ks, l)
/-- The server output of a snippet for a render tag. -/
def sT : Nat → Env V → Def V (Nd V) → List (Rd V V) → R V (List Ht × List (Ev V))
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, env, s, args => match s with
    | .block ps body => sL n (paramScope O env ps args P.root) body
    | .raw fn => do
      let (h, l) ← rawServer O σ P env args fn
      pure ([.raw h], l)
/-- The server output of a fragment in each of the scopes, in order (each.server). -/
def sFs : Nat → List (Env V) → List (Nd V) → R V (List Ht × List (Ev V))
  | 0, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, [], _ => .ok ([], [])
  | n + 1, e :: es, ns => do
    let (a, l) ← sL n e ns
    let (b, l') ← sFs n es ns
    pure (.grp a :: b, l ++ l')
end

end

end SvelteSSR.Pkg10TemplateTags10
