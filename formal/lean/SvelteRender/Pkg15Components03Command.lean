/-
  Annex D.6 (SvelteRender), package 15-components-03: the subcommand `component-names` of
  `svelte-model` (sec-annex-d-core-executable): the components that the component elements of a
  component show, after the instantiation and after each step of assignments and a flush.

  Input: one object, or an array of objects:
  `{"component", "syntax", "static", "options"}` as for `check`;
  `"reactive"`: the spans of the names that declaration tags declare with `$state`, `$state.raw`,
  `$derived` or `$derived.by` (the parameter `dr` of IsDynamicComponentElement);
  `"entries"`: what the scripts, props, imports and the global object hold, in order (`Entry`);
  `"steps"`: a list of steps, each a list `[target, text]` of assignments, where the target is a
  name or `object.property`.
  A text is an expression of the tiny language (sec-annex-d-render-tiny); an import `A` of a
  component is an entry of kind `component`.
  The template may contain elements, each blocks (of constant length), if blocks, await blocks with a
  value that is no promise, key blocks, snippet blocks, render tags, const tags and declaration tags.
  Output: `{"mode", "dynamic": [bool], "diagnostics", "views": [[{"component", "insts", "made"}]]}`,
  or `{"throws": text}` when the instantiation throws; one entry for each component element of the
  template, in document order (each item and render tag apart), and one view after the instantiation
  and after each step. `made` counts the instances of the fragment of the element, and `insts` the
  instances that the element has created in the current one.

  The branches of if blocks and the contents of key blocks are fragments (`Frag`,
  Pkg15Components03Fragments.lean); the states are those of `Frag.performAll`, which the
  theorems are about. `build_scope`: the scope of every element is the one that the static semantics
  gives it (`ElementScope`). `build_ordered`: the hypothesis `Ordered` of the theorems holds.
-/
import SvelteRender.Pkg15Components03Fragments
import SvelteRender.Tiny
import SvelteStatic.Command

namespace SvelteRender.Pkg15Components03

open SvelteCore Lean SvelteRender.Tiny
open SvelteReactivity (Sig Src trueVal)
open SvelteStatic (Binding CheckOptions JsStatic StaticTable fragVisits FragVisit)
open SvelteStatic.Pkg14ElementDirectives01 (ElementScope elementScope_iff)
open SvelteStatic.Pkg15Components03 (rootName reactiveBinding)

/-! ## Values -/

mutual
/-- Decidable equality of the values of the tiny language (sec-annex-d-render-tiny). -/
def decTV : (a b : TV) → Decidable (a = b)
  | .undef, b => by cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
  | .null, b => by cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
  | .bool x, b => by
    cases b <;> first
      | exact decidable_of_iff (x = _) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
      | exact isFalse (by intro h; cases h)
  | .num x, b => by
    cases b <;> first
      | exact decidable_of_iff (x = _) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
      | exact isFalse (by intro h; cases h)
  | .str x, b => by
    cases b <;> first
      | exact decidable_of_iff (x = _) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
      | exact isFalse (by intro h; cases h)
  | .host x, b => by
    cases b <;> first
      | exact decidable_of_iff (x = _) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
      | exact isFalse (by intro h; cases h)
  | .intr x, b => by
    cases b <;> first
      | exact decidable_of_iff (x = _) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
      | exact isFalse (by intro h; cases h)
  | .arr xs, b => match b with
    | .arr ys => match decTVs xs ys with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun e => h (by cases e; rfl))
    | .undef | .null | .bool _ | .num _ | .str _ | .obj _ | .host _ | .intr _ =>
      isFalse (by intro h; cases h)
  | .obj xs, b => match b with
    | .obj ys => match decKVs xs ys with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun e => h (by cases e; rfl))
    | .undef | .null | .bool _ | .num _ | .str _ | .arr _ | .host _ | .intr _ =>
      isFalse (by intro h; cases h)
/-- Decidable equality of lists of values (sec-annex-d-render-tiny). -/
def decTVs : (a b : List TV) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | x :: xs, y :: ys => match decTV x y, decTVs xs ys with
    | isTrue h, isTrue h' => isTrue (h ▸ h' ▸ rfl)
    | isFalse h, _ => isFalse (fun e => h (by cases e; rfl))
    | _, isFalse h => isFalse (fun e => h (by cases e; rfl))
/-- Decidable equality of lists of properties (sec-annex-d-render-tiny). -/
def decKVs : (a b : List (String × TV)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | (k, x) :: xs, (l, y) :: ys =>
    if hk : k = l then match decTV x y, decKVs xs ys with
      | isTrue h, isTrue h' => isTrue (hk ▸ h ▸ h' ▸ rfl)
      | isFalse h, _ => isFalse (fun e => h (by cases e; rfl))
      | _, isFalse h => isFalse (fun e => h (by cases e; rfl))
    else isFalse (fun e => hk (by cases e; rfl))
end

/-- Decidable equality of the values (sec-annex-d-render-tiny). -/
instance : DecidableEq TV := decTV

/-- The oracle of `component-names`: the tiny oracle, whose property reads also reach the state
    proxies (host objects, sec-createstateproxy). -/
def nameOracle : JsOracle TV Unit :=
  { Tiny.oracle with
    get := fun h v k => match v with
      | .host n => h.hostGet n k
      | _ => liftE (getProp v k) }

/-- Evaluate an expression of the tiny language with property reads through `nameOracle`; for the
    other expressions it is `Tiny.evalT` (sec-annex-d-render-tiny). -/
def evalX {m : Type → Type} [Monad m] [MonadExceptOf TV m] (h : JsHost m TV Unit) : Nat → TE → m TV
  | 0, _ => throwThe TV (.str "RangeError: evaluation bound")
  | n + 1, .mem e k _ => do
    let v ← evalX h n e
    nameOracle.get h v k
  | n + 1, .cond c a b => do
    let x ← evalX h n c
    if toBoolean x then evalX h n a else evalX h n b
  | n + 1, .arr es => do
    let vs ← es.mapM (evalX h n)
    pure (.arr vs)
  | n + 1, .obj kvs => do
    let vs ← kvs.mapM (fun p => do let v ← evalX h n p.2; pure (p.1, v))
    pure (.obj vs)
  | n + 1, e => evalT h n e

/-! ## The entries of the scripts -/

/-- What a name of the scripts, an import, a prop or a property of the global object holds:
    * `component`: a component, which `text` names;
    * `value`: the value of the expression `text`;
    * `object`: an object with the properties `props`, each with an initial value; `proxy` tells
      whether it is a state proxy (sec-createstateproxy), whose property reads are Gets;
    * `derived`: a derived whose function is the expression `text` (sec-reactivity-deriveds);
    `isGlobal`: a property of the global object, not a binding (component.name.unresolved). -/
structure Entry where
  name : String
  kind : String
  text : String := ""
  props : List (String × String) := []
  proxy : Bool := false
  isGlobal : Bool := false
deriving FromJson

/-- The input of `component-names` (sec-annex-d-core-executable). -/
structure NamesInput where
  component : Component
  «syntax» : SyntaxTable
  «static» : StaticTable
  options : CheckOptions := {}
  reactive : List Span := []
  entries : List Entry
  steps : List (List (String × String)) := []
deriving FromJson

/-- The deriveds of the program so far: the function of derived `k` is the `k`-th program. A plain
    variable that it reads is not assigned later (`runNames` checks this), so that it reads the
    source that holds it as a signal (sec-reactivity-deriveds). -/
def toProg (n : Nat) : RP TV TV → SvelteReactivity.Prog TV
  | .pure v => .pure v
  | .read (.der j) k => if j < n then .read (.der j) (fun v => toProg n (k v)) else .pure .undef
  | .read (.src i) k => .read (.src i) (fun v => toProg n (k v))
  | .plain i k => .read (.src i) (fun v => toProg n (k v))

/-- The functions of the deriveds (sec-reactivity-deriveds). -/
def fnOf (ders : List (RP TV TV)) (k : Nat) : SvelteReactivity.Prog TV :=
  toProg k (ders.getD k (.pure .undef))

theorem toProg_below (n : Nat) : ∀ p : RP TV TV, (toProg n p).Below n
  | .pure _ => trivial
  | .read (.der j) k => by
    unfold toProg
    split
    · rename_i h; exact ⟨fun j' e => by cases e; exact h, fun v => toProg_below n (k v)⟩
    · trivial
  | .read (.src i) k => ⟨fun j e => (by cases e), fun v => toProg_below n (k v)⟩
  | .plain i k => ⟨fun j e => (by cases e), fun v => toProg_below n (k v)⟩

/-- The plain variables that a program reads (sec-isdynamiccomponentelement). -/
def plains (o : Sig → TV) (u : Nat → TV) : RP TV TV → List Nat
  | .pure _ => []
  | .read s k => plains o u (k (o s))
  | .plain i k => i :: plains o u (k (u i))

/-- What the compilation of the input collects: the initial values of the sources, the properties of
    the objects, the globals, the deriveds, the component elements in document order (the number of the
    fragment, the span of the name, and the cells of the bindings of blocks and tags around it), the
    gates of the fragments (fragment 0 is the root), and the deriveds whose value may not change, the
    lengths of the each blocks
    (sec-annex-d-core-executable). -/
structure Build where
  vals : List TV := []
  objs : List (List (String × Cell)) := []
  globals : List (String × Cell) := []
  ders : List (RP TV TV) := []
  slots : List (Nat × Span × List (Span × Cell)) := []
  gates : List (RP TV (Option (List TV))) := [.pure (some [])]
  shape : List Nat := []

/-- The compilation monad (sec-annex-d-core-executable). -/
abbrev BM := StateT Build (Except String)

/-- The names in scope for the expressions of the entries and of the blocks and tags
    (sec-resolvebinding). -/
abbrev Names := List (String × Cell)

/-- The world of a build (sec-component-reference). -/
def Build.world (b : Build) : World TV Unit where
  heap := ()
  undef := .undef
  prop n k := (b.objs.getD n []).lookup k
  global n := b.globals.lookup n
  refError n := .str s!"ReferenceError: {n} is not defined"

/-- The current value of the sources (sec-reactivity-sources). -/
def Build.src (b : Build) : Src TV := ⟨fun i => b.vals.getD i .undef, fun _ => 0⟩

/-- The result of a program with the current values of the sources (sec-get). -/
def Build.now (b : Build) {α : Type} (p : RP TV α) : α :=
  p.run (trueVal { fn := fnOf b.ders, eff := fun _ => .done, nEff := 0 } b.src) b.src.val

/-- An expression as a program; an exception gives the value `throws`, which no test uses
    (sec-annex-d-render-tiny). -/
def program (w : World TV Unit) (sc : Names) (m : JsHost (PM TV Unit) TV Unit → PM TV Unit TV) :
    RP TV TV :=
  RP.bind (m (host w sc) ()) (fun r => .pure (match r with
    | .ok (v, _) => v
    | .error _ => .intr "throws"))

/-- A new source (sec-createsource). -/
def newSource (v : TV) : BM Nat := do
  let b ← get
  set { b with vals := b.vals ++ [v] }
  pure b.vals.length

/-- A new derived (sec-createderived). -/
def newDerived (sc : Names) (m : JsHost (PM TV Unit) TV Unit → PM TV Unit TV) : BM Nat := do
  let b ← get
  let p := program b.world sc m
  if b.now p = .intr "throws" then throw "an expression throws"
  set { b with ders := b.ders ++ [p] }
  pure b.ders.length

/-- The parsed expression of a text (sec-annex-d-render-tiny). -/
def parse (t : String) : BM TE := match parseExpr t with
  | some e => pure e
  | none => throw s!"unsupported expression: {t}"

/-- Evaluate a text in a scope. -/
def evalText (t : String) (h : JsHost (PM TV Unit) TV Unit) : PM TV Unit TV :=
  match parseExpr t with
  | some e => evalX h (fuelOf t) e
  | none => PM.bad "expression"

/-- The value of a text now (sec-annex-d-render-tiny). -/
def valueNow (sc : Names) (t : String) : BM TV := do
  let _ ← parse t
  let b ← get
  match b.now (program b.world sc (evalText t)) with
  | .intr "throws" => throw s!"an expression throws: {t}"
  | v => pure v

/-- Whether the binding with this name in the scripts is reactive, by the static semantics
    (`reactiveBinding`, sec-isdynamiccomponentelement): only then is it held in a signal. -/
def isSignal (reactive : String → Bool) (e : Entry) : Bool := reactive e.name

/-- Compile the entries, in order (sec-component-instance-creation). -/
def entries (reactive : String → Bool) : Names → List Entry → BM Names
  | sc, [] => pure sc
  | sc, e :: es => do
    let c : Cell ← match e.kind with
      | "derived" => do
        let _ ← parse e.text
        pure (.signal (.der (← newDerived sc (evalText e.text))))
      | "component" => pure (.plain (← newSource (.intr e.text)))
      | _ => do
        let v ← if e.kind == "object" then do
            let cells ← e.props.mapM (fun (k, t) => do
              let i ← newSource (← valueNow sc t)
              pure (k, if e.proxy then Cell.signal (.src i) else Cell.plain i))
            let b ← get
            set { b with objs := b.objs ++ [cells] }
            pure (TV.host b.objs.length)
          else valueNow sc e.text
        let i ← newSource v
        pure (if isSignal reactive e then .signal (.src i) else .plain i)
    if e.isGlobal then do
      modify (fun b => { b with globals := (e.name, c) :: b.globals })
      entries reactive sc es
    else entries reactive ((e.name, c) :: sc) es

/-! ## The template -/

/-- The scope of a fragment while it is compiled: the names for expressions, the cells of the
    bindings by the span of the declared name, the snippets with their scopes, and the number of the
    fragment
    (sec-scope-tree). -/
structure Path where
  names : Names
  cells : List (Span × Cell)
  snips : List (String × SnippetBlock × List (String × Nat))
  frag : Nat := 0
deriving Inhabited

/-- Declare the names of a pattern (sec-scopes): each is a derived that destructures the
    value of `m` (each.pattern, sec-const-tag, snippet.params.values). -/
def bindNames (st : JsStatic) (outer : Names) (p : Path) (pat : Js)
    (m : JsHost (PM TV Unit) TV Unit → PM TV Unit TV) : BM Path := do
  let some tp := parsePattern pat.text | throw s!"unsupported pattern: {pat.text}"
  (st.boundNames pat).foldlM (init := p) fun p i => do
    let k ← newDerived outer (fun h => do
      let v ← m h
      let vs ← bindP h (fuelOf pat.text) tp v
      pure ((vs.lookup i.name).getD .undef))
    pure { p with names := (i.name, .signal (.der k)) :: p.names,
                  cells := (i.span, .signal (.der k)) :: p.cells }

/-- A derived whose value may not change: the shape of a block (sec-annex-d-core-executable). -/
def shapeOf (sc : Names) (m : JsHost (PM TV Unit) TV Unit → PM TV Unit TV) : BM TV := do
  let k ← newDerived sc m
  modify (fun b => { b with shape := b.shape ++ [k] })
  let b ← get
  pure (b.now (.read (.der k) .pure))

/-- A new fragment in the fragment `p.frag`, whose gate is open when that of `p.frag` is and `g` gives
    the keys to add for the value of derived `k` (sec-if-block, sec-key-block). -/
def newFrag (p : Path) (k : Nat) (g : TV → Option (List TV)) : BM Path := do
  let b ← get
  let gate := RP.bind (b.gates.getD p.frag (.pure none)) fun
    | none => .pure none
    | some ks => .read (.der k) (fun v => .pure ((g v).map (ks ++ ·)))
  set { b with gates := b.gates ++ [gate] }
  pure { p with frag := b.gates.length }

/-- The parameters of a snippet without the parentheses (sec-snippet-block-syntax). -/
def paramPatterns (p : Js) : BM (List TP) :=
  let t := p.text.trimAscii.toString
  let t := if t.startsWith "(" && t.endsWith ")" then ((t.drop 1).dropEnd 1).toString else t
  match parseParams t with
  | some ps => pure ps
  | none => throw s!"unsupported parameters: {t}"

/-- Compile a fragment (sec-instantiatefragment): its const tags declare first (sec-const-tag), and its
    snippet blocks (snippet.scope); then its nodes in order. `n` bounds the nesting. -/
def fragment (st : JsStatic) : Nat → Path → List Node → BM Unit
  | 0, _, _ => throw "nesting"
  | n + 1, p, ns => do
    let p ← ns.foldlM (init := p) fun p node => match node with
      | .constTag t => do
        let _ ← parse t.init.text
        bindNames st p.names p t.pattern (evalText t.init.text)
      | _ => pure p
    let group := ns.filterMap (fun | .snippetBlock b => some (b.name.name, b) | _ => none)
    let p := { p with snips := group.map (fun (n, b) => (n, b, [])) ++ p.snips }
    ns.forM fun node => match node with
      | .element e => do
        if e.form == .component then
          modify (fun b => { b with slots := b.slots ++ [(p.frag, e.nameSpan, p.cells)] })
        else if e.form != .regular then throw "unsupported element"
        fragment st n p e.children
      | .eachBlock b => do
        let list ← shapeOf p.names (fun h => do
          match ← evalText b.expression.text h with
          | .arr xs => pure (.num xs.length)
          | _ => throwThe TV .undef)
        let .num len := list | throw "each"
        (List.range len.toNat).forM fun i => do
          let item : JsHost (PM TV Unit) TV Unit → PM TV Unit TV := fun h => do
            match ← evalText b.expression.text h with
            | .arr xs => pure (xs.getD i .undef)
            | _ => pure .undef
          let q ← match b.context with
            | some pat => bindNames st p.names p pat item
            | none => pure p
          let q ← match b.index with
            | some x => do
              let k ← newDerived [] (fun _ => pure (.num i))
              pure { q with names := (x.name, .signal (.der k)) :: q.names,
                            cells := (x.span, .signal (.der k)) :: q.cells }
            | none => pure q
          fragment st n q b.body
      | .ifBlock b => do
        -- the number of the branch that the block renders: that of the first test that is truthy, or
        -- of the else branch (sec-if-block)
        let rec pick (h : JsHost (PM TV Unit) TV Unit) : Nat → List IfBranch → PM TV Unit TV
          | j, [] => pure (.num j)
          | j, br :: brs => do
            if toBoolean (← evalText br.test.text h) then pure (.num j) else pick h (j + 1) brs
        b.branches.forM (fun br => do let _ ← parse br.test.text)
        let k ← newDerived p.names (fun h => pick h 0 b.branches)
        let bodies := b.branches.map (·.body) ++ b.alternate.toList
        (bodies.zipIdx).forM fun (body, j) => do
          let q ← newFrag p k (fun v => if v = .num j then some [] else none)
          fragment st n q body
      | .awaitBlock b => do
        let _ ← parse b.expression.text
        match b.thenClause with
        | some cl => do
          let q ← match cl.pattern with
            | some pat => bindNames st p.names p pat (evalText b.expression.text)
            | none => pure p
          fragment st n q cl.body
        | none => pure ()
      | .keyBlock b => do
        let _ ← parse b.expression.text
        let k ← newDerived p.names (evalText b.expression.text)
        let q ← newFrag p k (fun v => some [v])
        fragment st n q b.body
      | .renderTag t => match parseExpr t.expr.text with
        | some (.call (.var s) args) => match p.snips.find? (fun d => d.1 == s) with
          | some (_, b, _) => do
            let ps ← paramPatterns b.parameters
            let names := st.boundNames b.parameters
            let q ← names.foldlM (init := p) fun q i => do
              let k ← newDerived p.names (fun h => do
                let vs ← args.mapM (evalX h (fuelOf t.expr.text))
                let bs ← bindPs h (fuelOf b.parameters.text) ps vs
                pure ((bs.lookup i.name).getD .undef))
              pure { q with names := (i.name, .signal (.der k)) :: q.names,
                            cells := (i.span, .signal (.der k)) :: q.cells }
            fragment st n q b.body
          | none => throw "unsupported snippet"
        | _ => throw "unsupported render tag"
      | .text _ | .comment _ | .constTag _ | .snippetBlock _ | .expressionTag _
      | .declarationTag _ => pure ()
      | _ => throw "unsupported node"

/-! ## The program -/

/-- The component element whose name is at `sp`, as the static semantics visits it, with its scope
    (sec-scope-tree). -/
def visited (st : JsStatic) (c : Component) (sp : Span) : Option (Element × SvelteStatic.Env) :=
  (fragVisits st c).findSome? (fun v => v.nodes.findSome? (fun
    | .element e => if e.nameSpan == sp && decide (e.form = .component) then some (e, v.env) else none
    | _ => none))

theorem visited_scope {st : JsStatic} {c : Component} {sp : Span} {e : Element}
    {env : SvelteStatic.Env} (h : visited st c sp = some (e, env)) :
    ElementScope st c e env ∧ e.form = .component := by
  obtain ⟨v, hv, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨n, hn, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · split at h
    · rename_i e' hc
      cases h
      rw [Bool.and_eq_true] at hc
      exact ⟨(elementScope_iff st c e v.env).mp ⟨v, hv, hn, rfl⟩, by simpa using hc.2⟩
    · cases h
  · cases h

/-- A component element of the program: the element at `sp`, with its scope, and the cells of its
    bindings: those of the blocks and tags around it by the span of the declared name, the others by
    name (sec-instantiatecomponentelement). -/
def slotOf (st : JsStatic) (c : Component) (top : Names) (s : Span × List (Span × Cell)) :
    Except String Elem :=
  match visited st c s.1 with
  | none => .error "no visit"
  | some (e, env) =>
    let cell? := fun b : Binding => match s.2.lookup b.span with
      | some x => some x
      | none => top.lookup b.name
    match (SvelteStatic.resolve env (rootName e.name)).map cell? with
    | some none => .error s!"no value for the binding of {e.name}"
    | _ => .ok ⟨e.name, env, fun b => (cell? b).getD (.plain 0)⟩

/-- The component elements of fragment `k` of a build (sec-instantiatecomponentelement). -/
def elemsOf (i : NamesInput) (top : Names) (b : Build) (k : Nat) : Except String (List Elem) :=
  ((b.slots.filter (·.1 == k)).map (·.2)).mapM (slotOf i.«static».toJsStatic i.component top)

/-- The program of a fragment of a build with its component elements (sec-instantiatecomponentelement). -/
def programOf (i : NamesInput) (b : Build) (els : List Elem) : Program TV Unit where
  syn := i.«syntax».toJsSyntax
  st := i.«static».toJsStatic
  opts := i.options
  c := i.component
  dr sp := i.reactive.contains sp
  O := nameOracle
  W := b.world
  els := els
  fn := fnOf b.ders

theorem mapM_mem {α β ε : Type} (f : α → Except ε β) : ∀ (l : List α) (r : List β),
    l.mapM f = .ok r → ∀ y ∈ r, ∃ x ∈ l, f x = .ok y
  | [], r, h, y, hy => by
    rw [List.mapM_nil] at h; cases h; cases hy
  | a :: l, r, h, y, hy => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok b =>
      rw [ha] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok bs =>
        rw [hl] at h; cases h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨x, hx, h⟩ := mapM_mem f l bs hl y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- **The scopes of the executable are those of the static semantics** (component.name.capitalized,
    component.name.evaluation, "in the scope of the element"): every component element that
    `component-names` runs is a component element of the template with the scope that `ElementScope`
    gives it, so that `component_innermost` (SvelteStatic) says which binding it denotes. -/
theorem build_scope {i : NamesInput} {top : Names} {b : Build} {k : Nat} {els : List Elem}
    (h : elemsOf i top b k = .ok els) : ∀ el ∈ (programOf i b els).els, ∃ e : Element,
      e.name = el.name ∧ e.form = .component ∧
        ElementScope (programOf i b els).st (programOf i b els).c e el.env := by
  intro el hel
  obtain ⟨s, _, hs⟩ := mapM_mem _ _ _ h el hel
  unfold slotOf at hs
  split at hs
  · cases hs
  · rename_i e env hv
    dsimp only at hs
    split at hs
    · cases hs
    · cases hs
      obtain ⟨h1, h2⟩ := visited_scope hv
      exact ⟨e, rfl, h2, h1⟩

/-- **The programs of the executable satisfy the hypothesis of the theorems about dynamic elements**
    (`dynamic_follows`, `dynamic_reevaluates`, `dynamic_binding`). -/
theorem build_ordered (i : NamesInput) (b : Build) (els : List Elem) :
    (programOf i b els).Ordered := fun d => toProg_below d _

/-! ## The subcommand -/

/-- Whether the binding of the scripts or of a declaration tag with this name is held in a signal:
    in runes mode, a reactive binding (sec-isdynamiccomponentelement); in legacy mode, a variable of
    a script (legacy state, sec-annex-b-legacy), which the blocks of the template follow. -/
def reactiveNames (i : NamesInput) (n : String) : Bool :=
  let st := i.«static».toJsStatic
  let syn := i.«syntax».toJsSyntax
  let legacy := SvelteStatic.determineMode syn st i.options i.component != .runes
  ((fragVisits st i.component).flatMap (fun v => v.env.flatMap (·.bindings))).any (fun b =>
    b.name == n && [.var_, .let_, .const_, .declLet, .declConst].contains b.form &&
      (legacy || reactiveBinding syn i.component (fun sp => i.reactive.contains sp) b))

/-- What the elements show, for their fragments and their places in these (sec-updatebranchslot). -/
def viewOf (slots : List (Nat × Nat)) (fs : List (FState TV)) : Json :=
  Json.arr (slots.map (fun (k, e) =>
    let f := fs[k]?
    let sh : Option (Shown TV) := (f.bind (·.live)).map (fun L => L.state.shown e)
    Json.mkObj [
      ("component", match sh.bind (·.cur) with
        | some (.intr c) => toJson c
        | some v => toJson (s!"not a component: {toStr v}")
        | none => Json.null),
      ("insts", toJson ((sh.map (·.insts)).getD 0)),
      ("made", toJson ((f.map (·.made)).getD 0))])).toArray

/-- The place of each component element: its fragment, and its number in this fragment
    (sec-instantiatefragment). -/
def places (slots : List Nat) : List (Nat × Nat) :=
  slots.zipIdx.map (fun (k, j) => (k, ((slots.take j).filter (· == k)).length))

/-- An operation on all fragments (sec-set, sec-flush). -/
def performFrags (frags : List (Frag TV Unit)) (fs : List (FState TV)) (op : Op TV) :
    Except (Err TV) (List (FState TV)) :=
  (frags.zip fs).mapM (fun (F, f) => F.performAll f [op])

/-- The source that an assignment writes (sec-set). -/
def target (top : Names) (b : Build) (vals : Nat → TV) (t : String) : Except String Nat :=
  let index : Cell → Except String Nat
    | .signal (.src i) | .plain i => .ok i
    | .signal (.der _) => .error s!"assignment to a derived: {t}"
  match t.splitOn "." with
  | [n] => match (top.lookup n).orElse (fun _ => b.globals.lookup n) with
    | some c => index c
    | none => .error s!"unknown name: {t}"
  | [n, k] => match top.lookup n with
    | some (.signal (.src i)) | some (.plain i) => match vals i with
      | .host o => match (b.objs.getD o []).lookup k with
        | some c => index c
        | none => .error s!"unknown property: {t}"
      | _ => .error s!"not an object: {t}"
    | _ => .error s!"unknown name: {t}"
  | _ => .error s!"unsupported target: {t}"

/-- The output of `component-names` for one input (sec-annex-d-core-executable). -/
def runNames (j : Json) : Except String Json := do
  let i : NamesInput ← fromJson? j
  let st := i.«static».toJsStatic
  let ((top, _), b) ← (do
    let top ← entries (reactiveNames i) [] i.entries
    fragment st 64 ⟨top, [], [], 0⟩ i.component.fragment
    pure (top, ()) : BM (Names × Unit)).run {}
  let els ← (List.range b.gates.length).mapM (elemsOf i top b)
  let frags : List (Frag TV Unit) :=
    (els.zip b.gates).map (fun (els, gate) => ⟨programOf i b els, gate⟩)
  let places := places (b.slots.map (·.1))
  let now (vals : Nat → TV) : Build := { b with vals := (List.range b.vals.length).map vals }
  let shapes (vals : Nat → TV) : List TV :=
    b.shape.map (fun k => (now vals).now (.read (.der k) .pure))
  let read : List Nat := b.ders.flatMap (fun p =>
    plains (trueVal { fn := fnOf b.ders, eff := fun _ => .done, nEff := 0 } b.src) b.src.val p)
  match performFrags frags (frags.map (fun _ => Frag.start b.src.val)) .flush with
  | .error (.js v) => return Json.mkObj [("throws", toJson (toStr v))]
  | .error (.model m) => throw m
  | .ok fs0 =>
    let mut fs := fs0
    let mut vals := b.src.val
    let mut views := [viewOf places fs]
    for step in i.steps do
      for (t, text) in step do
        let k ← target top b vals t
        if (read.contains k) && (top.any (fun x => x.2 == .plain k)) then
          throw s!"a derived reads the plain variable {t}"
        let v := (now vals).now (program b.world top (evalText text))
        if v = .intr "throws" then throw s!"an expression throws: {text}"
        match performFrags frags fs (.set k v) with
        | .ok fs' => fs := fs'
        | .error _ => throw "set"
        vals := SvelteReactivity.fset vals k v
      match performFrags frags fs .flush with
      | .ok fs' => fs := fs'
      | .error (.js v) => throw s!"an update throws: {toStr v}"
      | .error (.model m) => throw m
      if shapes vals ≠ shapes b.src.val then throw "the length of an each block changes"
      views := views ++ [viewOf places fs]
    let P := programOf i b []
    return Json.mkObj [
      ("mode", toJson (SvelteStatic.determineMode P.syn P.st P.opts P.c)),
      ("dynamic", toJson (places.map (fun (k, e) => match frags[k]? with
        | some F => dyn F.prog e
        | none => false))),
      ("diagnostics", Json.arr ((SvelteStatic.check P.syn P.st P.opts P.c).map
        SvelteStatic.Diagnostic.toJson).toArray),
      ("views", Json.arr views.toArray)]

/-- The subcommand `component-names` (sec-annex-d-core-executable). -/
def namesCommand : SvelteCore.Command where
  name := "component-names"
  summary := "the components that the component elements of a component show, on mount and " ++
    "after assignments (input: {component, syntax, static, options, reactive, entries, steps} or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runNames x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => runNames j

end SvelteRender.Pkg15Components03
