/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: programs of components at run time.

  A program is a list of components (`Program`), each with the answers of the oracles for its
  JavaScript fragments; a component is evaluated on its abstract syntax (`SvelteCore.Component`),
  with the scopes of the static model: `moduleFrame`, `instanceFrame`, `rootFrame`, `contentFrame`,
  `eachFrame`, `snippetFrame`, `awaitFrame` and `plainFrame` are what is activated.

  - `evalModule` evaluates the module of a component once: one activation of the module scope.
  - `setup` makes an instance: new activations of the template scope and of the instance scope, and
    the values of the snippets of the root fragment (scope.top-level-snippet). `instantiate` then
    runs the instance script and renders the root fragment.
  - `openFrag` instantiates a fragment in a new activation of its scope; when the fragment was
    there at the last rendering, its activation is used again.

  An update evaluates every expression of the template again; when it has to do so is the subject of
  other chapters (sec-reactivity). `emit` gives the generated names: for each scope of the component
  the names that the emitted code declares there, made different from every name of the component
  (scope.hygiene, scope.hygiene-globals), as the reference implementation does.

  Outside the model, and reported as `unsupported`: attributes, `let:` directives and content of
  component elements, special elements, `use:`, transitions, `bind:`, `{@html}`, `{@debug}`, keyed
  each blocks, patterns other than one identifier, awaited promises, and references of the module
  script to snippets.

  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg03Scoping07

namespace SvelteStatic

deriving instance DecidableEq for Frame

end SvelteStatic

namespace SvelteStatic.Pkg03Scoping07

open SvelteCore

/-- A component of a program: its abstract syntax, the static facts and the code of its fragments,
    the components that its imports denote, by module specifier, and the name of the function that the
    implementation emits for it. -/
structure CompUnit where
  comp : Component
  st : JsStatic
  codes : Codes
  imports : String → Option Nat := fun _ => none
  name : String := "Component"

/-- The components of a program; a component comes after those that it imports, and the last one is
    mounted. -/
abbrev Program := List CompUnit

/-- What a node of the rendered tree is: text, an element with its attributes, or a group of nodes
    (a fragment, a block, a component). -/
inductive Label where
  | text (s : String)
  | elem (tag : String) (attrs : List (String × String))
  | group
deriving Repr, DecidableEq

/-- The rendered tree. `act` is the number of the activation of a fragment, or of the instance of a
    component; `id` tells whether the same fragment is rendered again. -/
inductive Tree where
  | node (label : Label) (act : Nat) (id : String) (kids : List Tree)
deriving Repr

/-- A node without content. -/
def Tree.leaf (l : Label) : Tree := .node l 0 "" []

/-- The text of a value in the template: nothing for `null` and `undefined`. -/
def display : Value → Option String
  | .lit .null | .lit .undef => some ""
  | .lit l => some l.toStr
  | _ => none

/-! ## Scopes -/

/-- The environment of code of the template: no function around it. -/
def Ctx.env (c : Ctx) (js : Js) : REnv := ⟨c.at js, []⟩

/-- Stores the value of the variable of a declaration in an activation. -/
def setIdent (a : Act) (i : Ident) (v : Value) : M Unit :=
  match a.cellAt i with
  | some l => put l v
  | none => fail (.unsupported "a declaration without a binding")

/-- The activation of the scope of a fragment with its number, whether it is new, and the nodes of the
    last rendering: that of the last rendering for the same fragment, and otherwise a new one. -/
def enterScope (ctx : Ctx) (key : ScopeKey) (id : String) (fr : Frame) (prev : Option Tree) :
    M (Act × Nat × Bool × List Tree) :=
  M.bind get fun σ =>
  let new : M (Act × Nat × Bool × List Tree) :=
    M.bind (activate key ctx.inst fr) fun a => M.pure (a, σ.acts.length, true, [])
  match prev with
  | none => new
  | some (.node _ i id' kids) =>
    match σ.acts[i]? with
    | none => new
    | some a =>
      if id' = id ∧ a.key = key ∧ a.inst = ctx.inst ∧ a.frame = fr then M.pure (a, i, false, kids) else new

/-- The snippets of a fragment, each with the place of its block (sec-snippet-block). -/
def defSnippets (ctx : Ctx) (a : Act) (ns : List Node) : M Unit :=
  forEach ns fun
    | .snippetBlock b => setIdent a b.name (.snip ctx b)
    | _ => M.pure ()

/-- The code of an expression. -/
def exprCode (u : CompUnit) (js : Js) : M Expr := orFail (.unsupported "expression") (u.codes.expr js)

/-- The evaluation of an expression of the template (scope.expr.evaluation). -/
def evalAt (G : Gen) (f : Nat) (u : CompUnit) (ctx : Ctx) (js : Js) : M Value :=
  M.bind (exprCode u js) fun e => eval G f (ctx.env js) e

/-- The fragment that stands for a name of the template outside JavaScript fragments, as in
    `nameRefs`. -/
def nameJs (n : String) (sp : Span) : Js := ⟨.expression, sp, n⟩

/-- The value of such a name. -/
def evalName (G : Gen) (ctx : Ctx) (n : String) (sp : Span) : M Value :=
  readRef G (ctx.env (nameJs n sp)) n

/-- The declarations of the tags of a fragment, in order: a `{@const}` tag gets its value at each
    rendering, and the declaration of a declaration tag is evaluated once. -/
def runTags (G : Gen) (f : Nat) (u : CompUnit) (ctx : Ctx) (a : Act) (fresh : Bool) (ns : List Node) :
    M Unit :=
  forEach ns fun
    | .constTag t =>
      match u.st.boundNames t.pattern with
      | [i] => M.bind (evalAt G f u ctx t.init) fun v => setIdent a i v
      | _ => fail (.unsupported "pattern")
    | .declarationTag t =>
      if fresh then
        M.bind (orFail (.unsupported "declaration") (u.codes.stmt t.declaration)) fun s =>
        M.bind (exec G f (ctx.env t.declaration) s) fun _ => M.pure ()
      else M.pure ()
    | _ => M.pure ()

/-- The text of a chunk of an attribute value. -/
def chunkText (G : Gen) (f : Nat) (u : CompUnit) (ctx : Ctx) : Chunk → M String
  | .text _ d _ => M.pure d
  | .expression e _ => M.bind (evalAt G f u ctx e) fun v => orFail (.unsupported "text") (display v)

/-- The text of a list of chunks. -/
def chunksText (G : Gen) (f : Nat) (u : CompUnit) (ctx : Ctx) : List Chunk → M String
  | [] => M.pure ""
  | c :: cs => M.bind (chunkText G f u ctx c) fun s => M.bind (chunksText G f u ctx cs) fun t => M.pure (s ++ t)

/-- Adds an event handler to those of the document. -/
def addHandler (s : Site) : M Unit := fun σ => (.ok (), { σ with handlers := σ.handlers ++ [s] })

/-- The attribute that an item of a start tag gives: an event attribute adds a handler; the shorthand
    directives `class:n` and `style:n` read the name `n`. -/
def attrItem (G : Gen) (f : Nat) (u : CompUnit) (ctx : Ctx) : AttrItem → M (List (String × String))
  | .attribute a =>
    match a.value with
    | .boolean => M.pure [(a.name, "")]
    | .expression e _ _ =>
      if a.name.startsWith "on" then M.bind (addHandler (ctx.at e)) fun _ => M.pure []
      else M.bind (evalAt G f u ctx e) fun v =>
        M.bind (orFail (.unsupported "attribute") (display v)) fun s => M.pure [(a.name, s)]
    | .chunks _ cs => M.bind (chunksText G f u ctx cs) fun s => M.pure [(a.name, s)]
  | .directive d =>
    if d.kind = .class_ ∧ d.value = none then
      M.bind (evalName G ctx d.name d.nameSpan) fun v =>
        M.pure (if truthy v then [("class:" ++ d.name, "true")] else [])
    else if d.kind = .style ∧ d.value = none then
      M.bind (evalName G ctx d.name d.nameSpan) fun v =>
        M.bind (orFail (.unsupported "style") (display v)) fun s => M.pure [("style:" ++ d.name, s)]
    else fail (.unsupported "directive")
  | _ => fail (.unsupported "start tag")

/-- The attributes of a start tag. -/
def attrItems (G : Gen) (f : Nat) (u : CompUnit) (ctx : Ctx) : List AttrItem → M (List (String × String))
  | [] => M.pure []
  | i :: is => M.bind (attrItem G f u ctx i) fun x => M.bind (attrItems G f u ctx is) fun y => M.pure (x ++ y)

/-! ## Scripts, modules and instances -/

/-- The code of a top-level statement, as a fragment (`fragOccs`). -/
abbrev itemJs (it : TopLevelItem) : Js := fragOccs.itemCode it

/-- The `var` declarations of a scope, which have the value `undefined` from the start. -/
def initVars (a : Act) : M Unit :=
  forEach a.slots fun (b, l) => if b.form = .var_ then put l undef else M.pure ()

/-- The evaluation of a script: its function declarations, then its statements, in order. -/
def runScript (G : Gen) (f : Nat) (u : CompUnit) (ctx : Ctx) (items : List TopLevelItem) : M Unit :=
  M.bind (forEach items fun it => match u.codes.stmt (itemJs it) with
    | some s => hoist G (ctx.env (itemJs it)) s
    | none => M.pure ()) fun _ =>
  forEach items fun it => match u.codes.stmt (itemJs it) with
    | some s => M.bind (exec G f (ctx.env (itemJs it)) s) fun _ => M.pure ()
    | none => match it with
      | .importDecl .. => M.pure ()
      | _ => fail (.unsupported "statement")

/-- The module script does not name a snippet that `moduleSnippetFrame` could make visible. -/
def moduleApart (u : CompUnit) : Bool :=
  (itemsOf (moduleScript u.comp)).all (fun it => (u.codes.names (itemJs it)).all (fun n =>
    ((moduleFrame u.comp).lookup n).isSome || (rootSnippets u.comp).all (fun s => s.name.name != n)))

/-- Whether the emitted code reaches its names in the scopes of a fragment. -/
def scopeCheck (G : Gen) (ctx : Ctx) : Bool := genCheck G (ctx.env default)

/-- The evaluation of the module of a component: one activation of the module scope, the imports, and the
    module script (scope.per-instance: "created once"). -/
def evalModule (G : Gen) (f : Nat) (p : Program) (m : Nat) : M Unit :=
  M.bind get fun σ =>
  match p[m]? with
  | none => fail .crash
  | some u =>
    if σ.mods.length = m ∧ moduleApart u = true then
      M.bind (activate (.module m) none (moduleFrame u.comp)) fun a =>
      M.bind (fun σ => (.ok (), { σ with mods := σ.mods ++ [a] })) fun _ =>
      let ctx : Ctx := ⟨m, none, [a]⟩
      if scopeCheck G ctx then
        M.bind (forEach a.slots fun (b, l) =>
          if b.isImport then
            match b.source.bind u.imports with
            | some k => put l (.comp k)
            | none => fail (.unsupported "import")
          else M.pure ()) fun _ =>
        M.bind (initVars a) fun _ =>
        runScript G f u ctx (itemsOf (moduleScript u.comp))
      else fail .crash
    else fail (.unsupported "module")

/-- The template scope as the instance script sees it: the snippets of the root fragment that are
    visible there, each the variable of the template scope (scope.top-level-snippet). -/
def snippetView (c : Component) (root : Act) : Act :=
  { root with
    frame := topSnippetFrame c
    cells := (topSnippetFrame c).bindings.map (fun b => (root.cellAt (Binding.ident b)).getD 0) }

/-- The place of the root fragment of an instance. -/
def rootCtx (i : Nat) (x : Instance) (mod : Act) : Ctx := ⟨x.m, some i, [x.root, x.script, mod]⟩

/-- The place of the instance script of an instance. -/
def scriptCtx (c : Component) (i : Nat) (x : Instance) (mod : Act) : Ctx :=
  ⟨x.m, some i, [snippetView c x.root, x.script, mod]⟩

/-- A new instance of the component `m` (scope.per-instance), up to the evaluation of its script: new
    variables for the template scope and the instance scope, and the snippets of the root
    fragment, which have their values before the instance script runs (scope.top-level-snippet). -/
def setup (G : Gen) (u : CompUnit) (m : Nat) : M (Nat × Instance × Act) :=
  M.bind get fun σ =>
  M.bind (orFail .crash σ.mods[m]?) fun mod =>
  let i := σ.insts.length
  M.bind (activate (.root m) (some i) (rootFrame u.st u.comp)) fun root =>
  M.bind (activate (.instance m) (some i) (instanceFrame u.st u.comp)) fun script =>
  let x : Instance := ⟨m, root, script⟩
  M.bind (fun σ => (.ok (), { σ with insts := σ.insts ++ [x] })) fun _ =>
  if scopeCheck G (rootCtx i x mod) && scopeCheck G (scriptCtx u.comp i x mod) then
    M.bind (initVars script) fun _ =>
    M.bind (defSnippets (rootCtx i x mod) root u.comp.fragment) fun _ =>
    M.pure (i, x, mod)
  else fail .crash

/-- The value of a snippet parameter. -/
def paramInit (args : List Value) (ids : List Ident) : List (Ident × Value) :=
  ids.zipIdx.map (fun (i, k) => (i, args[k]?.getD undef))

/-- An identifier for a snippet value: its block, and the first cell of the scope that declares it. -/
def snipId (ctx : Ctx) (b : SnippetBlock) : String :=
  toString b.span.start ++ ":" ++ toString ((ctx.chain.head?.bind (·.cells.head?)).getD 0)

/-- A value as an identifier of a key block. -/
def keyId (v : Value) : Option String :=
  match v with
  | .lit l => some (typeOf v ++ ":" ++ l.toStr)
  | _ => none

/-- Whether an element is a component element without attributes and content. -/
def plainComponent (e : Element) : Bool := e.attributes.isEmpty && e.children.isEmpty

mutual

/-- The rendering of a node (sec-instantiatefragment); `prev` is the node of the last rendering. -/
def renderNode (G : Gen) (p : Program) : Nat → CompUnit → Ctx → Node → Option Tree → M Tree
  | 0, _, _, _, _ => fail .fuel
  | f + 1, u, ctx, n, prev =>
    match n with
    | .text t => M.pure (.leaf (.text t.data))
    | .comment _ | .snippetBlock _ | .constTag _ | .declarationTag _ => M.pure (.leaf .group)
    | .expressionTag t => M.bind (evalAt G f u ctx t.expr) fun v =>
      M.bind (orFail (.unsupported "text") (display v)) fun s => M.pure (.leaf (.text s))
    | .element e =>
      match e.form with
      | .regular => M.bind (attrItems G f u ctx e.attributes) fun ats =>
        M.bind (openFrag G p f u ctx (.nested ctx.m e.span 0) "content"
          (contentFrame u.st e.form e.attributes e.children) [] e.children prev) fun
        | .node _ i id kids => M.pure (.node (.elem e.name ats) i id kids)
      | .component =>
        if plainComponent e then
          M.bind (evalName G ctx (firstSegment e.name) e.nameSpan) fun
            | .comp m => instantiate G p f m prev
            | _ => fail (.unsupported "component")
        else fail (.unsupported "component")
      | _ => fail (.unsupported "element")
    | .ifBlock b => renderIf G p f u ctx b 0 prev
    | .eachBlock b =>
      if b.key.isSome then fail (.unsupported "keyed each") else
      M.bind (evalAt G f u ctx b.expression) fun
      | .list ls =>
        let old := match prev with
          | some (.node _ _ id kids) => if id = (if ls.isEmpty then "else" else "each") then kids else []
          | none => []
        match ls, b.fallback with
        | [], some ns =>
          M.bind (openFrag G p f u ctx (.nested ctx.m b.span 1) "else" (plainFrame u.st .fragment [] ns) [] ns old.head?) fun t =>
          M.pure (.node .group 0 "else" [t])
        | [], none => M.pure (.leaf .group)
        | _, _ => M.bind (renderEach G p f u ctx b ls 0 old) fun ts => M.pure (.node .group 0 "each" ts)
      | _ => fail (.unsupported "each")
    | .keyBlock b => M.bind (evalAt G f u ctx b.expression) fun v =>
      M.bind (orFail (.unsupported "key") (keyId v)) fun id =>
      openFrag G p f u ctx (.nested ctx.m b.span 0) id (plainFrame u.st .fragment [] b.body) [] b.body prev
    | .awaitBlock b => M.bind (evalAt G f u ctx b.expression) fun v =>
      match b.thenClause with
      | none => M.pure (.leaf .group)
      | some cl =>
        match cl.pattern.elim [] u.st.boundNames with
        | [] => openFrag G p f u ctx (.nested ctx.m b.span 0) "then" (awaitFrame u.st .thenValue cl) [] cl.body prev
        | [i] => openFrag G p f u ctx (.nested ctx.m b.span 0) "then" (awaitFrame u.st .thenValue cl) [(i, v)] cl.body prev
        | _ => fail (.unsupported "pattern")
    | .renderTag t => M.bind (exprCode u t.expr) fun
      | .call0 e => M.bind (eval G f (ctx.env t.expr) e) fun v => renderSnippet G p f v [] prev
      | .call1 e a => M.bind (eval G f (ctx.env t.expr) e) fun v => M.bind (eval G f (ctx.env t.expr) a) fun w =>
        renderSnippet G p f v [w] prev
      | _ => fail (.unsupported "render tag")
    | _ => fail (.unsupported "tag")

/-- The branches of an if block from the branch `k`. -/
def renderIf (G : Gen) (p : Program) : Nat → CompUnit → Ctx → IfBlock → Nat → Option Tree → M Tree
  | 0, _, _, _, _, _ => fail .fuel
  | f + 1, u, ctx, b, k, prev =>
    match b.branches[k]? with
    | some br => M.bind (evalAt G f u ctx br.test) fun v =>
      if truthy v then
        openFrag G p f u ctx (.nested ctx.m br.span 1) (toString k) (plainFrame u.st .fragment [] br.body) [] br.body prev
      else renderIf G p f u ctx b (k + 1) prev
    | none =>
      match b.alternate with
      | some ns => openFrag G p f u ctx (.nested ctx.m b.span 2) "else" (plainFrame u.st .fragment [] ns) [] ns prev
      | none => M.pure (.leaf .group)

/-- The items of an each block from the item `k`. -/
def renderEach (G : Gen) (p : Program) : Nat → CompUnit → Ctx → EachBlock → List Lit → Nat → List Tree → M (List Tree)
  | 0, _, _, _, _, _, _ => fail .fuel
  | f + 1, u, ctx, b, ls, k, old =>
    match ls with
    | [] => M.pure []
    | l :: ls =>
      match b.context.elim [] u.st.boundNames with
      | _ :: _ :: _ => fail (.unsupported "pattern")
      | ids =>
        let init := ids.map (·, Value.lit l) ++ b.index.toList.map (·, Value.lit (.num k))
        M.bind (openFrag G p f u ctx (.nested ctx.m b.span 0) (toString k) (eachFrame u.st b) init b.body old.head?) fun t =>
        M.bind (renderEach G p f u ctx b ls (k + 1) old.tail) fun ts => M.pure (t :: ts)

/-- The rendering of a snippet value: its body at the place of its block. -/
def renderSnippet (G : Gen) (p : Program) : Nat → Value → List Value → Option Tree → M Tree
  | 0, _, _, _ => fail .fuel
  | f + 1, v, args, prev =>
    match v with
    | .snip ctx b => M.bind (orFail .crash p[ctx.m]?) fun u =>
      openFrag G p f u ctx (.nested ctx.m b.span 0) (snipId ctx b) (snippetFrame u.st b)
        (paramInit args (u.st.boundNames b.parameters)) b.body prev
    | _ => fail (.unsupported "render tag")

/-- The instantiation of a fragment in the scope with the bindings `fr`, or its update
    (scope.fragment, scope.per-instance): the values `init` of the variables that the construct
    declares, the snippets, the tags, and the nodes. -/
def openFrag (G : Gen) (p : Program) : Nat → CompUnit → Ctx → ScopeKey → String → Frame → List (Ident × Value) →
    List Node → Option Tree → M Tree
  | 0, _, _, _, _, _, _, _, _ => fail .fuel
  | f + 1, u, ctx, key, id, fr, init, ns, prev =>
    M.bind (enterScope ctx key id fr prev) fun (a, i, fresh, old) =>
    let ctx' : Ctx := { ctx with chain := a :: ctx.chain }
    if scopeCheck G ctx' then
      M.bind (forEach init fun (i, v) => setIdent a i v) fun _ =>
      M.bind (if fresh then defSnippets ctx' a ns else M.pure ()) fun _ =>
      M.bind (runTags G f u ctx' a fresh ns) fun _ =>
      M.bind (renderNodes G p f u ctx' ns old) fun ts => M.pure (.node .group i id ts)
    else fail .crash

/-- The rendering of the nodes of a fragment, in order. -/
def renderNodes (G : Gen) (p : Program) : Nat → CompUnit → Ctx → List Node → List Tree → M (List Tree)
  | 0, _, _, _, _ => fail .fuel
  | f + 1, u, ctx, ns, old =>
    match ns with
    | [] => M.pure []
    | n :: ns => M.bind (renderNode G p f u ctx n old.head?) fun t =>
      M.bind (renderNodes G p f u ctx ns old.tail) fun ts => M.pure (t :: ts)

/-- The instantiation of the component `m`, or the update of the instance of the last rendering. -/
def instantiate (G : Gen) (p : Program) : Nat → Nat → Option Tree → M Tree
  | 0, _, _ => fail .fuel
  | f + 1, m, prev =>
    M.bind (orFail .crash p[m]?) fun u =>
    M.bind get fun σ =>
    let new : M Tree := M.bind (setup G u m) fun (i, x, mod) =>
      M.bind (runScript G f u (scriptCtx u.comp i x mod) (itemsOf (instanceScript u.comp))) fun _ =>
      M.bind (runTags G f u (rootCtx i x mod) x.root true u.comp.fragment) fun _ =>
      M.bind (renderNodes G p f u (rootCtx i x mod) u.comp.fragment []) fun ts =>
      M.pure (.node .group i "instance" ts)
    match prev with
    | none => new
    | some (.node _ i _ kids) =>
      match σ.insts[i]?, σ.mods[m]? with
      | some x, some mod =>
        if x.m = m then
          M.bind (runTags G f u (rootCtx i x mod) x.root false u.comp.fragment) fun _ =>
          M.bind (renderNodes G p f u (rootCtx i x mod) u.comp.fragment kids) fun ts =>
          M.pure (.node .group i "instance" ts)
        else new
      | _, _ => new

end

/-! ## Runs -/

/-- An operation on a mounted program: a click of the element with the event handler number `i`, in
    document order, or a change of a property of the global object by other code; each is followed by
    an update. -/
inductive Op where
  | click (i : Nat)
  | setGlobal (n : String) (v : Lit)
deriving Repr

/-- The rendering of the mounted component, or its update. The handlers of the document are collected
    again. -/
def flush (G : Gen) (p : Program) (f : Nat) (prev : Option Tree) : M Tree :=
  M.bind (fun σ => (.ok (), { σ with handlers := [] })) fun _ => instantiate G p f (p.length - 1) prev

/-- The start of a program: the modules of its components in order, then the instantiation of the last
    component. -/
def boot (G : Gen) (p : Program) (f : Nat) : M Tree :=
  M.bind (forEach (List.range p.length) (evalModule G f p)) fun _ => flush G p f none

/-- The code of an event handler, read at the place of its attribute, and its call. -/
def dispatch (G : Gen) (p : Program) (f : Nat) (s : Site) : M Unit :=
  M.bind (orFail .crash p[s.m]?) fun u =>
  M.bind (exprCode u s.js) fun e =>
  M.bind (eval G f ⟨s, []⟩ e) fun v => M.bind (call G f v none) fun _ => M.pure ()

/-- One operation and the update after it. -/
def step (G : Gen) (p : Program) (f : Nat) (t : Tree) : Op → M Tree
  | .click i => M.bind get fun σ => M.bind (orFail (.unsupported "handler") σ.handlers[i]?) fun s =>
    M.bind (dispatch G p f s) fun _ => flush G p f (some t)
  | .setGlobal n v => M.bind (fun σ => (.ok (), { σ with globals := (n, .lit v) :: σ.globals })) fun _ =>
    flush G p f (some t)

/-- The operations, one after the other; the rendered tree after each, or the reason why the program
    stops, with the number of logged values so far. -/
def runOps (G : Gen) (p : Program) (f : Nat) : List Op → Tree → St → List (Res Tree × Nat) × St
  | [], _, σ => ([], σ)
  | o :: os, t, σ =>
    match step G p f t o σ with
    | (.ok t', σ') => let r := runOps G p f os t' σ'; ((.ok t', σ'.out.length) :: r.1, r.2)
    | (.err e, σ') => ([(.err e, σ'.out.length)], σ')

/-- The run of a program: the global object has the properties `gs`. -/
def run (G : Gen) (p : Program) (f : Nat) (gs : List (String × Lit)) (ops : List Op) :
    List (Res Tree × Nat) × St :=
  match boot G p f { globals := gs.map (fun (n, l) => (n, .lit l)) } with
  | (.ok t, σ) => let r := runOps G p f ops t σ; ((.ok t, σ.out.length) :: r.1, r.2)
  | (.err e, σ) => ([(.err e, σ.out.length)], σ)

/-! ## Generated names -/

/-- The names of the bindings of a scope chain. -/
def envNames (env : Env) : List String := env.flatMap (fun fr => fr.bindings.map (·.name))

/-- The JavaScript fragments of a component and the names outside them, each with its scope. -/
def occs (st : JsStatic) (c : Component) : List FragOcc :=
  fragOccs st c ++ ((fragVisits st c).flatMap nameRefs).map (·.occ)

/-- The names of a component: those of its declarations and those of its code, global references
    included. -/
def userNames (u : CompUnit) : List String :=
  (occs u.st u.comp).flatMap (fun f => u.codes.names f.js) ++
  ((occs u.st u.comp).flatMap (fun f => envNames f.env) ++
   ((fragVisits u.st u.comp).flatMap (fun v => envNames v.env) ++ envNames (instanceEnv u.st u.comp)))

/-- The names that sec-dollar-prefix reserves for the implementation: `$` and those that start with
    `$$`. -/
def reserved (n : String) : Bool := n == "$" || n.toList.take 2 == ['$', '$']

/-- The candidates for a generated name: `n`, `n_1`, `n_2`, ... -/
def candidate (n : String) (i : Nat) : String := if i = 0 then n else n ++ "_" ++ toString i

/-- A name that is longer than each of the names `used`. -/
def longName (used : List String) (n : String) : String :=
  n ++ String.ofList (List.replicate ((used.map String.length).sum + 1) '_')

/-- A name like `n` that is not among `used`: the first candidate that is free. (One of the first
    `used.length + 1` candidates always is; `longName` spares the proof of it.) -/
def freshName (used : List String) (n : String) : String :=
  (((List.range (used.length + 1)).map (candidate n)).find? (fun x => !used.contains x)).getD
    (longName used n)

/-- Gives each scope the names that it asks for, all different and none among `used`. -/
def assignNames : List String → List (ScopeKey × String) → List (ScopeKey × String)
  | _, [] => []
  | used, (k, n) :: r => let x := freshName used n; (k, x) :: assignNames (x :: used) r

/-- The names that the emitted code of a node asks for in the scope of its fragment. -/
def nodeWants : Node → List String
  | .element e => [if e.form == .regular then e.name else "node"]
  | .expressionTag _ => ["text"]
  | .ifBlock _ => ["node", "consequent", "alternate"]
  | .eachBlock _ | .awaitBlock _ | .keyBlock _ | .renderTag _ => ["node"]
  | _ => []

/-- The scopes that a node opens, with their nodes. -/
def nodeScopes (m : Nat) : Node → List (ScopeKey × List Node)
  | .element e => [(.nested m e.span 0, e.children)]
  | .ifBlock b => b.branches.map (fun br => (.nested m br.span 1, br.body)) ++
    b.alternate.toList.map (fun ns => (.nested m b.span 2, ns))
  | .eachBlock b => (.nested m b.span 0, b.body) :: b.fallback.toList.map (fun ns => (.nested m b.span 1, ns))
  | .keyBlock b => [(.nested m b.span 0, b.body)]
  | .awaitBlock b => b.thenClause.toList.map (fun cl => (.nested m b.span 0, cl.body))
  | .snippetBlock b => [(.nested m b.span 0, b.body)]
  | _ => []

/-- The names that the emitted code of a component asks for: in the module, the component function and
    one template for each fragment; in each fragment, variables for its nodes. -/
def wants (m : Nat) (u : CompUnit) : List (ScopeKey × String) :=
  let fs := (.root m, u.comp.fragment) :: (fragVisits u.st u.comp).flatMap (fun v => v.nodes.flatMap (nodeScopes m))
  (.module m, u.name) :: fs.map (fun _ => (.module m, "root")) ++
  fs.flatMap (fun (k, ns) => ((k, "fragment") :: (ns.flatMap nodeWants).map (k, ·)))

/-- The names that the implementation does not choose, because they are reserved for it: the runtime
    in each module, and the parameters of the component function. -/
def fixedNames (m : Nat) : List (ScopeKey × String) :=
  [(.module m, "$"), (.instance m, "$$anchor"), (.instance m, "$$props")]

/-- The generated names of the component `m`, with the scopes that declare them. -/
def nameTable (m : Nat) (u : CompUnit) : List (ScopeKey × String) :=
  fixedNames m ++ assignNames ((fixedNames m).map (·.2) ++ userNames u) (wants m u)

/-- The generated names that tables of names, one for each component, declare. -/
def genOf (ts : List (List (ScopeKey × String))) : Gen := fun k =>
  ((ts[k.comp]?.getD []).filter (fun x => x.1 = k)).map (·.2)

/-- The generated names of a program (scope.hygiene, scope.hygiene-globals). -/
def emit (p : Program) : Gen := genOf (p.zipIdx.map (fun (u, m) => nameTable m u))

/-- The names that an implementation would generate that does not look at the names of the component. -/
def emitNaive (p : Program) : Gen :=
  genOf (p.zipIdx.map (fun (u, m) => fixedNames m ++ assignNames ((fixedNames m).map (·.2)) (wants m u)))

end SvelteStatic.Pkg03Scoping07
