/-
  Annex D.12 (SvelteElements), package "00-front-20": from the source text of a legacy component to
  the machine of Annex B (conformance.profile.legacy).

  * `lower` reads the syntax trees of a component as a component of `Pkg91AnnexBLegacy04` (`Comp`):
    the scripts with their variables, props, objects, arrays, functions, stores and reactive
    statements; and a template of texts, elements, `<svelte:element>`, buttons with handlers,
    `<select bind:value>` and nested each blocks. It answers `none` for every other component.
  * `program` is what the compiler of package 00-front-12 (`Source.compile`) makes of a source text:
    nothing when it is rejected; otherwise the program of the mode that DetermineComponentMode
    returns: the machine of Annex B on the component itself in legacy mode, and on the component in
    which every declaration is a plain variable in runes mode.

  This extends `Pkg00Front07.lower`, which has literal declarations, `$: x = e`, assignments and
  expression tags only.

  See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteElements.Pkg00Front07LegacyMode
import SvelteElements.Pkg00Front12Compile

namespace SvelteElements.Pkg00Front20

open SvelteCore SvelteStatic SvelteStatic.Unified
open SvelteStatic.Es (Es Key PlacedGroup)
open SvelteStatic.Pkg01SourceText01 (treesAt)
open SvelteLegacy (edges)
open SvelteLegacy.Pkg91AnnexBLegacy04
open SvelteLegacy.Pkg91AnnexBLegacy05 (Val DKind Heap)
open SvelteElements.Pkg00Front07 (between kindOf synOf stOf optsOf)
open SvelteElements.Pkg00Front12 (Source Outcome)

/-! ## Expressions and statements -/

/-- A member expression `root.k1.k2...`: the keys are identifiers or numeric literals in brackets. -/
def lowerPath : Es → Option (String × List String)
  | .ident n _ => if n = "undefined" then none else some (n, [])
  | .member o [] (.name k) _ => (lowerPath o).map fun p => (p.1, p.2 ++ [k])
  | .member o [.lit (.number t) _] _ _ =>
    match t.toNat?, lowerPath o with
    | some n, some p => some (p.1, p.2 ++ [toString n])
    | _, _ => none
  | _ => none

/-- An expression. The syntax trees do not record the operator of a binary expression; it is read
    between the operands. A call without an argument passes `undefined` (ECMA-262). -/
def lowerExpr (src : String) : Es → Option Expr
  | .lit (.number t) _ => (t.toNat?).map fun n => .lit (.num n)
  | .lit (.string s) _ => some (.lit (.str s))
  | .node "BinaryExpression" [a, b] _ =>
    if between src a.span.stop b.span.start = ['+'] then
      match lowerExpr src a, lowerExpr src b with
      | some x, some y => some (.add x y)
      | _, _ => none
    else none
  | .node "ConditionalExpression" [c, a, b] _ =>
    match lowerExpr src c, lowerExpr src a, lowerExpr src b with
    | some x, some y, some z => some (.cond x y z)
    | _, _, _ => none
  | .call (.ident f _) [] false _ => some (.call f (.lit .undef))
  | .call (.ident f _) [a] false _ => (lowerExpr src a).map (.call f)
  | .ident n sp => if n = "undefined" then some (.lit .undef) else
      (lowerPath (.ident n sp)).map fun p => .path p.1 p.2
  | .member o ps k sp => (lowerPath (.member o ps k sp)).map fun p => .path p.1 p.2
  | _ => none

/-- An assignment `t = e` or `t += e`, with a variable or a member expression as its target. -/
def lowerAssign (src : String) : Es → Option (String × List String × Expr)
  | .assign op t v _ => (lowerPath t).bind fun p => (lowerExpr src v).bind fun e =>
    if op = "=" then some (p.1, p.2, e)
    else if op = "+=" then some (p.1, p.2, .add (.path p.1 p.2) e) else none
  | _ => none

/-- A statement of a handler or function: an assignment, a call of `push`, `pop` or `fill`, or a call
    of a function. -/
def lowerOp (src : String) : Es → Option Op
  | .node "ExpressionStatement" [a] _ => go a
  | a => go a
where
  go : Es → Option Op
    | .call (.member o [] (.name "push") _) [a] false _ =>
      (lowerPath o).bind fun p => (lowerExpr src a).map fun e => .method p.1 p.2 (.push e)
    | .call (.member o [] (.name "fill") _) [a] false _ =>
      (lowerPath o).bind fun p => (lowerExpr src a).map fun e => .method p.1 p.2 (.fill e)
    | .call (.member o [] (.name "pop") _) [] false _ => (lowerPath o).map fun p => .method p.1 p.2 .pop
    | .call (.ident f _) [] false _ => some (.call f (.lit .undef))
    | .call (.ident f _) [a] false _ => (lowerExpr src a).map (.call f)
    | e => (lowerAssign src e).map fun p => .assign p.1 p.2.1 p.2.2

/-- A function with at most one parameter: `return e` or a list of statements. The parameter of a
    function without one is the empty name, which no identifier has. -/
def lowerFn (src : String) : Es → Option Fn
  | .func _ _ ps body eb _ =>
    let prm := match ps with
      | [] => some ""
      | [.ident x _] => some x
      | _ => none
    let b := match eb, body with
      | false, [.node "ReturnStatement" [e] _] => (lowerExpr src e).map FnBody.ret
      | true, [e] => match lowerExpr src e with
        | some x => some (.ret x)
        | none => (lowerOp src e).map fun o => .proc [o]
      | _, _ => (body.mapM (lowerOp src)).map FnBody.proc
    prm.bind fun p => b.map (Fn.mk p)
  | _ => none

/-- A handler of an element: a function without parameters. -/
def lowerHandler (src : String) : List Es → Option (List Op)
  | [.func _ _ [] body _ _] => body.mapM (lowerOp src)
  | _ => none

/-! ## Scripts -/

/-- What has been read of the scripts: the names of `writable`, and the parts of the component. -/
structure Scripts where
  decls : List Decl := []
  fns : List Fn := []
  stmts : List Stmt := []
  heap : Heap := []
  stores : List (String × Val) := []
  read : List String := []
  writable : List String := []

/-- The value of an initializer without objects: its names are declared before it (a function call is
    left out). -/
def constOf (src : String) (s : Scripts) (e : Es) : Option Val :=
  (lowerExpr src e).bind fun x =>
    if x.hasCall || !x.refs.all (fun n => s.decls.any (·.name == n)) then none else
    (evalE [] s.heap (fun _ _ => (none, []))
      (fun n => (((s.decls.find? (·.name == n)).map (·.val)).getD .undef, [])) x).1

mutual
/-- The value of an initializer: an object or array literal creates an object of the heap. -/
def alloc (src : String) (s : Scripts) (h : Heap) : Es → Option (Val × Heap)
  | .node "ObjectExpression" ps _ =>
    (allocProps src s h ps).map fun (o, h) => (.ref h.length, h ++ [o])
  | .node "ArrayExpression" es _ =>
    (allocElems src s h 0 es).map fun (o, h) => (.ref h.length, h ++ [o])
  | e => (constOf src { s with heap := h } e).map fun v => (v, h)
/-- The properties of an object literal; the name of a property is read before its value. -/
def allocProps (src : String) (s : Scripts) (h : Heap) : List Es → Option (List (String × Val) × Heap)
  | [] => some ([], h)
  | .property [] v sp :: ps =>
    let k := between src sp.start v.span.start
    if k.getLast? = some ':' then
      (alloc src s h v).bind fun (x, h) => (allocProps src s h ps).map fun (o, h) =>
        ((String.ofList k.dropLast, x) :: o, h)
    else none
  | _ => none
/-- The elements of an array literal, from the index `i`. -/
def allocElems (src : String) (s : Scripts) (h : Heap) (i : Nat) :
    List Es → Option (List (String × Val) × Heap)
  | [] => some ([], h)
  | e :: es => (alloc src s h e).bind fun (x, h) => (allocElems src s h (i + 1) es).map fun (o, h) =>
      ((toString i, x) :: o, h)
end

/-- The scripts with one more function, declared as `name`. -/
def Scripts.addFn (s : Scripts) (name : String) (kind : DKind) (mod : Bool) (f : Fn) : Scripts :=
  { s with fns := s.fns ++ [f],
           decls := s.decls ++ [{ name, kind, modScript := mod, val := .fn s.fns.length }] }

/-- A declarator: a store `writable(v)`, a function, or a value. -/
def lowerDeclarator (src : String) (kind : VarKind) (exported mod : Bool) (s : Scripts) :
    Es → Option Scripts
  | .declarator (.ident x _) init _ =>
    let add (v : Val) (h : Heap) : Scripts :=
      { s with heap := h, decls := s.decls ++ [{ name := x, kind := kindOf kind, prop := exported,
                                                 modScript := mod, val := v }] }
    match init with
    | [] => some (add .undef s.heap)
    | [.func k nm ps b eb sp] =>
      if exported then none else
      (lowerFn src (.func k nm ps b eb sp)).map (s.addFn x (kindOf kind) mod)
    | [.call (.ident w wsp) [a] o sp] =>
      if w ∈ s.writable then
        if exported || mod || kind != .const_ then none else
        (alloc src s s.heap a).map fun (v, h) => { s with heap := h, stores := s.stores ++ [("$" ++ x, v)] }
      else (alloc src s s.heap (.call (.ident w wsp) [a] o sp)).map fun (v, h) => add v h
    | [i] => (alloc src s s.heap i).map fun (v, h) => add v h
    | _ => none
  | _ => none

/-- The body of a reactive statement: `x = e`, `x += e`, `{ x = e; }` or `console.log(e)`. -/
def lowerReactive (src : String) : Es → Option Stmt
  | .node "ExpressionStatement" [.call (.member (.ident "console" _) [] (.name "log") _) [a] false _] _ =>
    (lowerExpr src a).map .log
  | .node "ExpressionStatement" [a] _ =>
    (lowerAssign src a).bind fun p => if p.2.1.isEmpty then some (.assign p.1 p.2.2) else none
  | .block [.node "ExpressionStatement" [a] _] _ =>
    (lowerAssign src a).bind fun p => if p.2.1.isEmpty then some (.block p.1 p.2.2) else none
  | _ => none

/-- A top-level statement of a script. An exported `const` is not a prop (sec-legacy-props). The
    statement `$s;` reads the store subscription `$s` in the instance script. -/
def lowerItem (gs : List PlacedGroup) (src : String) (mod : Bool) (s : Scripts) :
    TopLevelItem → Option Scripts
  | .importDecl "svelte/store" [.named "writable" w false] false _ =>
    some { s with writable := w.name :: s.writable }
  | .variableDecl kind _ exported code => match treesAt gs code with
    | [.varDecl _ ds _] =>
      if exported && (kind == .const_ || mod) then none
      else ds.foldlM (lowerDeclarator src kind exported mod) s
    | _ => none
  | .functionDecl name false false false code => match treesAt gs code with
    | [f] => (lowerFn src f).map (s.addFn name.name .func mod)
    | _ => none
  | .labeled "$" _ code => match treesAt gs code with
    | [.labeled true b _] => if mod then none else
      (lowerReactive src b).map fun r => { s with stmts := s.stmts ++ [r] }
    | _ => none
  | .statement code => match treesAt gs code with
    | [.node "ExpressionStatement" [.ident n _] _] =>
      if (s.stores.map Prod.fst).contains n then some { s with read := n :: s.read } else none
    | _ => none
  | _ => none

/-! ## The template -/

/-- The value of an attribute without expressions. -/
def isStatic : AttrItem → Bool
  | .attribute a => a.value.chunkList.all fun | .text .. => true | .expression .. => false
  | _ => false

/-- The path in the value of an attribute or directive. -/
def pathOf (gs : List PlacedGroup) (v : AttrValue) : Option (String × List String) :=
  v.singleExpression?.bind fun js => match treesAt gs js with
    | [e] => lowerPath e
    | _ => none

/-- The name of the context of an each block, when it is an identifier. -/
def contextOf (gs : List PlacedGroup) (js : Js) : Option String :=
  match treesAt gs js with
  | [.varDecl _ [.declarator (.ident x _) [] _] _] => some x
  | _ => none

mutual
/-- A node, followed by `k`. Static text, comments and static attributes are left out; the content of
    an element is part of the list. `xs`: the contexts of the each blocks around the node; an `option`
    may have one of them as its value. -/
def lowerNode (gs : List PlacedGroup) (src : String) (xs : List String) : Node → Tpl → Option Tpl
  | .text _, k | .comment _, k => some k
  | .expressionTag t, k => match treesAt gs t.expr with
    | [r] => (lowerExpr src r).map fun e => .text e k
    | _ => none
  | .eachBlock ⟨coll, some ctx, none, none, body, none, _⟩, k =>
    match treesAt gs coll, contextOf gs ctx with
    | [r], some x => (lowerExpr src r).bind fun e => (lowerNodes gs src (x :: xs) body .nil).map fun b =>
        .each e x b k
    | _, _ => none
  | .element ⟨.special .element, _, _, attrs, [], _, _⟩, k =>
    match attrs.filter (fun a => !isStatic a) with
    | [.attribute ⟨"this", _, v, _⟩] => v.singleExpression?.bind fun js => match treesAt gs js with
      | [r] => (lowerExpr src r).map fun e => .elem e k
      | _ => none
    | _ => none
  | .element ⟨.regular, name, _, attrs, ch, _, _⟩, k =>
    let dyn := attrs.filter fun a => !isStatic a
    if name = "select" then
      match dyn with
      | [.directive ⟨.bind, "value", [], some v, _, _⟩] =>
        (pathOf gs v).bind fun p => (lowerNodes gs src xs ch .nil).map fun b => .select p.1 p.2 b k
      | _ => none
    else if name = "button" then
      (lowerNodes gs src xs ch k).bind fun r =>
        if dyn.isEmpty then some r
        else (Pkg00Front07.clickOf dyn).bind fun js =>
          (lowerHandler src (treesAt gs js)).map fun ops => .button ops r
    else if name = "option" then
      match dyn with
      | [] => lowerNodes gs src xs ch k
      | [.attribute ⟨"value", _, v, _⟩] => match pathOf gs v with
        | some (x, []) => if x ∈ xs then lowerNodes gs src xs ch k else none
        | _ => none
      | _ => none
    else if name ∈ ["p", "div", "span", "ul", "li", "b", "i"] ∧ dyn.isEmpty then lowerNodes gs src xs ch k
    else none
  | _, _ => none
/-- `lowerNode` on a list. -/
def lowerNodes (gs : List PlacedGroup) (src : String) (xs : List String) : List Node → Tpl → Option Tpl
  | [], k => some k
  | n :: ns, k => (lowerNodes gs src xs ns k).bind (lowerNode gs src xs n)
end

/-! ## The component -/

/-- Whether the scripts bind `n`. -/
def known (k : Comp) (n : String) : Bool := k.declared n || k.implicit n || k.isStore n

/-- Whether a site references only bindings of the scripts and contexts of each blocks around it. -/
def siteKnown (k : Comp) (s : Site) : Bool :=
  s.refs.all fun r => match resolve s.scope r with
    | .inst n => known k n
    | .ctx _ _ => true

/-- The component has no global reference: every name in it is a binding of the component. -/
def wellNamed (k : Comp) : Bool :=
  k.tplSites.all (siteKnown k) && k.fnSites.all (siteKnown k) &&
    k.fns.all (fun f => match f.body with
      | .ret e => e.refs.all fun r => r == f.param || known k r
      | .proc _ => true) &&
    k.stmts.all (fun s => s.reactiveRefs.refs.all fun p => known k p.1)

/-- The graph of the reactive statements that the static semantics computes from the source text
    (`Ctx.reactiveEdges`, step 2 of sec-orderreactivestatements) has every edge of the graph that
    the machine orders. The compiler rejects a component by the first graph and runs the statements in
    the order of the second one. -/
def linked (u : UInput) (c : Component) (k : Comp) : Bool :=
  (edges k.rstmts).all ((u.ctx c).reactiveEdges.contains ·)

/-- The component of the model of Annex B that `c` denotes. `forced`: the `runes` option is `false`
    (sec-unmarked-legacy). -/
def lower (u : UInput) (c : Component) : Option Comp :=
  if !c.styles.isEmpty then none else
  match (itemsOf (moduleScript c)).foldlM (lowerItem u.groups c.source true) {} with
  | none => none
  | some s0 => match (itemsOf (instanceScript c)).foldlM (lowerItem u.groups c.source false) s0,
      lowerNodes u.groups c.source [] c.fragment .nil with
    | some s, some tpl =>
      let k : Comp :=
        { decls := s.decls, fns := s.fns, stmts := s.stmts, tpl, heap := s.heap, proxies := [],
          forced := effectiveRunes (synOf u) (optsOf u) c == some false, stores := s.stores }
      if wellNamed k && linked u c k && s.stores.all (fun p => s.read.contains p.1) then some k else none
    | _, _ => none

/-- What a component does at run time in a mode: Annex B in legacy mode. In runes mode a declaration
    without a rune is a plain variable (sec-state), and reactive statements and `export let` are early
    errors, so that there is no such program. -/
def programOf (k : Comp) : Mode → Option Cfg
  | .legacy => some { c := k }
  | .runes =>
    if k.stmts.isEmpty && k.decls.all (fun d => !d.prop) then some { c := Pkg00Front07.variables k } else none

/-- **The program that the compiler makes of a source text** (conformance.profile.legacy): none when it
    rejects the source text or when `lower` does not read the component; otherwise the mode that
    DetermineComponentMode returns selects the semantics. -/
def program (s : Source) : Option Cfg :=
  match s.compile, s.component with
  | .accepted, some c => (lower s.facts.u c).bind fun k => programOf k (s.facts.u.ctx c).mode
  | _, _ => none

/-- `lower` reads only components whose graph of reactive statements is the one that the static
    semantics checks, and whose names are bindings. -/
theorem lower_checked {u : UInput} {c : Component} {k : Comp} (h : lower u c = some k) :
    wellNamed k = true ∧ linked u c k = true ∧ k.proxies = [] := by
  unfold lower at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases h; exact ⟨hc.1.1, hc.1.2, rfl⟩
        · cases h
      · cases h

end SvelteElements.Pkg00Front20
