/-
  Annex D.12 (SvelteElements), package "00-front-07": the legacy part of the core profile
  (conformance.profile.legacy).

  * `lower` translates the syntax trees of a component to the legacy components of
    `Pkg91AnnexBLegacy04` (`Comp`), for a flat fragment of the language: declarations with literal
    values, `export let`, reactive statements `$: x = e`, assignments in click handlers, and
    expression tags. It answers `none` for every other component.
  * `program` is what a compiled component does at run time: in legacy mode the machine of Annex B
    (`Cfg`) on the component itself; in runes mode the same machine on the component in which every
    declaration is a plain variable (sec-state: a declaration without a rune is not reactive).
  * `js`, `jsRun` are the meaning of the expressions and handlers in ECMAScript, without sources,
    signals or versions.

  The theorems are in `Pkg00Front07LegacyRun` and `Pkg00Front07LegacyMode`.

  See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteElements.Pkg00Front07
import SvelteStatic.Pkg01SourceText01Read
import SvelteLegacy.Pkg91AnnexBLegacy04Reqs

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic SvelteStatic.Unified
open SvelteStatic.Es (Es PlacedGroup)
open SvelteStatic.Pkg01SourceText01 (treesAt)
open SvelteLegacy.Pkg91AnnexBLegacy04
open SvelteLegacy.Pkg91AnnexBLegacy05 (Val DKind)

/-! ## The flat fragment -/

/-- Expressions of the fragment: numbers, strings, identifiers and `+`. -/
def plain : Expr → Bool
  | .lit (.num _) | .lit (.str _) | .lit .undef => true
  | .path _ [] => true
  | .add a b => plain a && plain b
  | _ => false

/-- Statements of handlers in the fragment: assignments to a binding. -/
def plainOp : Op → Bool
  | .assign _ [] e => plain e
  | _ => false

/-- Templates of the fragment: expression tags and buttons. -/
def plainTpl : Tpl → Bool
  | .nil => true
  | .text e nx => plain e && plainTpl nx
  | .button ops nx => ops.all plainOp && plainTpl nx
  | _ => false

/-- Whether `n` is a binding of the component. -/
def known (k : Comp) (n : String) : Bool := k.declared n || k.implicit n

/-- Reactive statements of the fragment: `$: x = e`. -/
def plainStmt (k : Comp) : Stmt → Bool
  | .assign x e => plain e && known k x && e.refs.all (known k)
  | _ => false

/-- The components of the fragment. Every name that is referenced is a binding of the instance
    script (there are no globals and no store subscriptions). -/
def flat (k : Comp) : Bool :=
  k.fns.isEmpty && k.stores.isEmpty && k.proxies.isEmpty && k.heap.isEmpty &&
    k.decls.all (fun d => !d.modScript && (d.kind == .let_ || d.kind == .const_ || d.kind == .var_)) &&
    k.stmts.all (plainStmt k) && plainTpl k.tpl && k.tplSites.all (fun s => s.refs.all (known k))

/-! ## From the syntax trees to the model of Annex B -/

/-- The text between two positions, without white space. -/
def between (src : String) (a b : Nat) : List Char :=
  ((src.toList.drop a).take (b - a)).filter fun ch => !ch.isWhitespace

/-- An expression of the fragment. The syntax trees do not record the operator of a binary
    expression; it is read between the operands. -/
def lowerExpr (src : String) : Es → Option Expr
  | .lit (.number t) _ => (t.toNat?).map fun n => .lit (.num n)
  | .lit (.string s) _ => some (.lit (.str s))
  | .ident n _ => if n = "undefined" then some (.lit .undef) else some (.path n [])
  | .node "BinaryExpression" [a, b] _ =>
    if between src a.span.stop b.span.start = ['+'] then
      match lowerExpr src a, lowerExpr src b with
      | some x, some y => some (.add x y)
      | _, _ => none
    else none
  | _ => none

/-- An assignment `x = e` or `x += e`. -/
def lowerAssign (src : String) : Es → Option (String × Expr)
  | .assign op (.ident x _) v _ => (lowerExpr src v).bind fun e =>
    if op = "=" then some (x, e) else if op = "+=" then some (x, .add (.path x []) e) else none
  | _ => none

/-- A statement of a handler. -/
def lowerOp (src : String) : Es → Option Op
  | .node "ExpressionStatement" [a] _ => (lowerAssign src a).map fun p => .assign p.1 [] p.2
  | a => (lowerAssign src a).map fun p => .assign p.1 [] p.2

/-- A handler: an arrow function without parameters. -/
def lowerHandler (src : String) : List Es → Option (List Op)
  | [.func .arrow [] [] body _ _] => body.mapM (lowerOp src)
  | _ => none

/-- The click handler of a start tag, as an event attribute or as an `on:` directive
    (sec-legacy-on-directive). -/
def clickOf : List AttrItem → Option Js
  | [.attribute a] => if a.name = "onclick" then a.value.singleExpression? else none
  | [.directive d] =>
    if d.kind = .on ∧ d.name = "click" ∧ d.modifiers = [] then d.value.bind (·.singleExpression?)
    else none
  | _ => none

mutual
/-- The nodes of a fragment, followed by `k`. Static text and comments are left out; the content of
    a `p`, `div`, `span` or `button` element is part of the list. -/
def lowerNode (gs : List PlacedGroup) (src : String) : Node → Tpl → Option Tpl
  | .text _, k | .comment _, k => some k
  | .expressionTag t, k => match treesAt gs t.expr with
    | [r] => (lowerExpr src r).map fun e => .text e k
    | _ => none
  | .element ⟨.regular, name, _, attrs, ch, _, _⟩, k =>
    if name ∈ ["p", "div", "span", "button"] then
      (lowerNodes gs src ch k).bind fun r =>
        if attrs.isEmpty then some r
        else if name = "button" then
          (clickOf attrs).bind fun js => (lowerHandler src (treesAt gs js)).map fun ops => .button ops r
        else none
    else none
  | _, _ => none
/-- `lowerNode` on a list. -/
def lowerNodes (gs : List PlacedGroup) (src : String) : List Node → Tpl → Option Tpl
  | [], k => some k
  | n :: ns, k => (lowerNodes gs src ns k).bind (lowerNode gs src n)
end

/-- The kind of a declaration. -/
def kindOf : VarKind → DKind
  | .let_ => .let_
  | .const_ => .const_
  | .var_ => .var_

/-- A declarator of the fragment: an identifier with a literal, or without initializer. -/
def lowerDeclarator (src : String) (kind : VarKind) (exported : Bool) : Es → Option Decl
  | .declarator (.ident x _) init _ =>
    let d (v : Val) : Decl := { name := x, kind := kindOf kind, prop := exported, val := v }
    match init with
    | [] => some (d .undef)
    | [i] => match lowerExpr src i with
      | some (.lit v) => some (d v)
      | _ => none
    | _ => none
  | _ => none

/-- A top-level statement of the instance script: its declarations and its reactive statement. An
    exported `const` is not a prop (sec-legacy-props). -/
def lowerItem (gs : List PlacedGroup) (src : String) : TopLevelItem → Option (List Decl × List Stmt)
  | .variableDecl kind _ exported code => match treesAt gs code with
    | [.varDecl _ ds _] => if exported && kind == .const_ then none else
      (ds.mapM (lowerDeclarator src kind exported)).map fun l => (l, [])
    | _ => none
  | .labeled _ _ code => match treesAt gs code with
    | [.labeled true (.node "ExpressionStatement" [a] _) _] =>
      (lowerAssign src a).map fun p => ([], [.assign p.1 p.2])
    | _ => none
  | _ => none

/-- The component of the model of Annex B that `c` denotes, when `c` is in the fragment. `forced`: the
    `runes` option is `false` (sec-unmarked-legacy). -/
def lower (u : UInput) (c : Component) : Option Comp :=
  if (moduleScript c).isSome || !c.styles.isEmpty then none else
  match (itemsOf (instanceScript c)).mapM (lowerItem u.groups c.source),
      lowerNodes u.groups c.source c.fragment .nil with
  | some items, some tpl =>
    let k : Comp :=
      { decls := items.flatMap (·.1), fns := [], stmts := items.flatMap (·.2), tpl, heap := [],
        proxies := [],
        forced := effectiveRunes (uSyn u.groups u.syntax) (CheckOptions.ofCompile u.compileOptions) c
          == some false }
    if flat k then some k else none
  | _, _ => none

theorem lower_flat {u : UInput} {c : Component} {k : Comp} (h : lower u c = some k) :
    flat k = true := by
  unfold lower at h
  split at h
  · cases h
  · split at h
    · dsimp only at h
      split at h
      · rename_i hf; cases h; exact hf
      · cases h
    · cases h

/-! ## The compiled component -/

/-- The component with every declaration a plain variable, as in runes mode without runes
    (sec-state): no declaration is a source. -/
def variables (k : Comp) : Comp := { k with decls := k.decls.map fun d => { d with modScript := true } }

/-- What the component does at run time in a mode: Annex B in legacy mode. In runes mode reactive
    statements and `export let` are early errors, so that there is no such program. -/
def programOf (k : Comp) : Mode → Option Cfg
  | .legacy => some { c := k }
  | .runes =>
    if k.stmts.isEmpty && k.decls.all (fun d => !d.prop) then some { c := variables k } else none

/-- The program that `compile` makes of an accepted component of the fragment: the mode of `compile`
    selects the semantics (sec-determinecomponentmode, conformance.profile.legacy). -/
def program (u : UInput) (c : Component) : Option Cfg :=
  if (compile u c).accepted then (lower u c).bind fun k => programOf k (compile u c).mode else none

/-! ## The meaning in ECMAScript -/

/-- The value of an expression of the fragment in ECMAScript, where every name is a variable. -/
def js (ρ : String → Val) : Expr → Option Val
  | .lit v => some v
  | .path n [] => some (ρ n)
  | .add a b => (js ρ a).bind fun x => (js ρ b).bind fun y => addV x y
  | _ => none

/-- The variables after the statements of a handler, run as in ECMAScript. -/
def jsRun (ρ : String → Val) : List Op → String → Val
  | .assign x [] e :: ops => jsRun (fun n => if n = x then (js ρ e).getD .undef else ρ n) ops
  | _ :: ops => jsRun ρ ops
  | [] => ρ

/-- The values of the bindings in a state. -/
def values (m : MState) (n : String) : Val := (m.rs.env n).1

/-- The values that the DOM shows, in document order. -/
def shown : Dom → List (Option Val)
  | .leaf l nx => l.v :: shown nx
  | .btn nx => shown nx
  | _ => []

/-- The expression tags of a template, in document order. -/
def tags : Tpl → List Expr
  | .text e nx => e :: tags nx
  | .button _ nx => tags nx
  | _ => []

end SvelteElements.Pkg00Front07
