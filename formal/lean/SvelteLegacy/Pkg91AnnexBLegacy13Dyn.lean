/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): component elements, `svelte:component` and
  `svelte:self` (sec-legacy-dynamic-components) in programs of several components.

  A component has props, variables, and a template (`Tpl`) of texts, elements, if blocks and component
  elements with attributes and spread attributes. A component element names a variable or an import, or
  is `svelte:component` with any expression, or `svelte:self`. IsDynamicComponentElement
  (sec-isdynamiccomponentelement) decides whether an element has a block; `svelte:component` always has
  one (sec-legacy-svelte-component-runtime). Components in runes mode are in the language as well.

  `mkView` instantiates a template, `upView` updates what it shows after an assignment in some instance,
  and `ssrTpl` renders it on the server. Instances are numbered in the order of their creation, so that
  a new instance differs from an updated one.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import Lean.Data.Json

namespace SvelteLegacy.Pkg91AnnexBLegacy13.Dyn

/-! ## Values and expressions -/

/-- The values of the model; `comp k` is the component number `k` of the program. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | nan
  | str (s : String)
  | comp (k : Nat)
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- ToBoolean of ECMA-262. -/
def toBool : Val → Bool
  | .undef | .null | .nan => false
  | .bool b => b
  | .num n => decide (n ≠ 0)
  | .str s => decide (s ≠ "")
  | .comp _ => true

/-- SameValue of ECMA-262 (the model has no negative zero). -/
def sameValue (a b : Val) : Bool := decide (a = b)

/-- Expressions: literals, variables, `a + b`, and `c ? a : b`. -/
inductive Expr where
  | lit (v : Val)
  | var (x : String)
  | add (a b : Expr)
  | cond (c a b : Expr)
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- The value of a variable in an instance: its variables, then its props. -/
abbrev Look := String → Val

/-- `a + b` for numbers. -/
def addV : Val → Val → Val
  | .num a, .num b => .num (a + b)
  | _, _ => .nan

def eval (look : Look) : Expr → Val
  | .lit v => v
  | .var x => look x
  | .add a b => addV (eval look a) (eval look b)
  | .cond c a b => if toBool (eval look c) then eval look a else eval look b

/-! ## Components -/

/-- An attribute `x={e}`, or a spread attribute `{...{ x: e, ... }}`. -/
inductive Attr where
  | named (x : String) (e : Expr)
  | spread (fs : List (String × Expr))
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- The element: `<X>` for a variable or a prop `X`, `<X>` for an import of component `k`,
    `<svelte:component this={e}>`, or `<svelte:self>`. -/
inductive Target where
  | name (x : String)
  | imp (k : Nat)
  | dyn (e : Expr)
  | self
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- Templates, each node with the nodes after it. -/
inductive Tpl where
  | nil
  | text (e : Expr) (next : Tpl)
  | elem (kids next : Tpl)
  | ifb (c : Expr) (yes next : Tpl)
  | comp (t : Target) (attrs : List Attr) (next : Tpl)
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- A component, legacy or in runes mode: its variables with their initializers (legacy state, or
    `$state`; props are read by name), and its template. -/
structure Comp where
  runes : Bool
  vars : List (String × Expr)
  tpl : Tpl
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- The components of a program. -/
abbrev Mods := List Comp

/-- Component `k`. -/
def compAt (mods : Mods) (k : Nat) : Comp := (mods[k]?).getD default

/-- IsDynamicComponentElement (sec-isdynamiccomponentelement), and true for `svelte:component`: whether
    the element is a block that evaluates its component expression again. Every variable and prop of a
    component in runes mode is reactive in the model. -/
def isDynamic (c : Comp) : Target → Bool
  | .name _ => c.runes
  | .imp _ => false
  | .dyn _ => true
  | .self => false

/-- The value of the component expression of an element of component `self`. -/
def targetVal (self : Nat) (look : Look) : Target → Val
  | .name x => look x
  | .imp k => .comp k
  | .dyn e => eval look e
  | .self => .comp self

/-! ## Props -/

abbrev Rec := List (String × Val)

/-- An object with property `x` set to `v`. -/
def setR (r : Rec) (x : String) (v : Val) : Rec := (x, v) :: r.filter fun p => p.1 != x

/-- The props that the attributes give, in source order (sec-createcomponentprops). -/
def propsOf (look : Look) (attrs : List Attr) : Rec :=
  attrs.foldl (fun r a => match a with
    | .named x e => setR r x (eval look e)
    | .spread fs => fs.foldl (fun r f => setR r f.1 (eval look f.2)) r) []

/-- The variables of an instance. -/
def lookOf (vars props : Rec) : Look := fun x =>
  match vars.lookup x with
  | some v => v
  | none => (props.lookup x).getD .undef

/-- The values of the variables after the instance script. -/
def initVars (props : Rec) (vars : List (String × Expr)) : Rec :=
  vars.foldl (fun r v => setR r v.1 (eval (lookOf r props) v.2)) []

/-! ## Instances -/

/-- What a template shows: for a component element, nothing (with the value of its expression), or an
    instance with its number, its component, its props and variables, and what it shows. -/
inductive View where
  | nil
  | text (v : Val) (next : View)
  | elem (kids next : View)
  | ifb (shown : Bool) (yes next : View)
  | none (val : Val) (next : View)
  | inst (val : Val) (n k : Nat) (props vars : Rec) (body next : View)
deriving DecidableEq, Repr, Inhabited

/-- An instance: its props, variables and view. -/
structure Inst where
  props : Rec
  vars : Rec
  body : View

/-- An instantiation function: component, props and the next instance number. -/
abbrev Mk := Nat → Rec → Nat → Option (Inst × Nat)

/-- The instance of the component element with the component value `v` (sec-instantiatecomponentelement
    step 2). `none` if `v` is not a component: the instantiation throws. -/
def mkComp (mk : Mk) (v : Val) (props : Rec) (n : Nat) : Option ((View → View) × Nat) :=
  match v with
  | .comp k => (mk k props (n + 1)).map fun (i, m) => (.inst v n k i.props i.vars i.body, m)
  | _ => .none

/-- The run of the block of an element whose component expression has the value `v`
    (sec-legacy-svelte-component-runtime): an instance if `v` is truthy, and nothing otherwise. -/
def mkBlock (mk : Mk) (v : Val) (props : Rec) (n : Nat) : Option ((View → View) × Nat) :=
  if toBool v then mkComp mk v props n else some (.none v, n)

/-- The instantiation of a template of component `self`, from the instance number `n`. -/
def mkView (mk : Mk) (c : Comp) (self : Nat) (look : Look) : Tpl → Nat → Option (View × Nat)
  | .nil, n => some (.nil, n)
  | .text e nx, n => do
    let (w, m) ← mkView mk c self look nx n
    pure (.text (eval look e) w, m)
  | .elem ks nx, n => do
    let (v, m) ← mkView mk c self look ks n
    let (w, m) ← mkView mk c self look nx m
    pure (.elem v w, m)
  | .ifb e y nx, n => do
    let (v, m) ← (if toBool (eval look e) then mkView mk c self look y n else some (.nil, n))
    let (w, m) ← mkView mk c self look nx m
    pure (.ifb (toBool (eval look e)) v w, m)
  | .comp t as nx, n => do
    let (v, m) ← (if isDynamic c t then mkBlock else mkComp) mk (targetVal self look t) (propsOf look as) n
    let (w, m) ← mkView mk c self look nx m
    pure (v w, m)

/-- The instantiation of component `k` (sec-instantiatecomponent), with at most `f` nested instances. -/
def mkInst (mods : Mods) : Nat → Mk
  | 0, _, _, _ => .none
  | f + 1, k, props, n =>
    let vars := initVars props (compAt mods k).vars
    (mkView (mkInst mods f) (compAt mods k) k (lookOf vars props) (compAt mods k).tpl n).map
      fun (v, m) => (⟨props, vars, v⟩, m)

/-! ## Updates -/

/-- An assignment of `v` to variable `x` of instance number `n`. -/
structure Ev where
  n : Nat
  x : String
  v : Val
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

/-- An update function for an instance: its number, its component, its new props, its variables and its
    view. -/
abbrev Up := Nat → Nat → Rec → Rec → View → Nat → Option (Inst × Nat)

/-- The update of what a component element shows (`cur`), with the value `v` of its component expression.
    The block of a dynamic element runs again: for another value (SameValue) it creates a new instance and
    destroys the old one (sec-legacy-svelte-component-runtime). The component expression of a static
    element is not evaluated again (sec-isdynamiccomponentelement). An instance that stays gets the
    current props (component.props.live). -/
def upComp (mk : Mk) (up : Up) (dynamic : Bool) (v : Val) (props : Rec) (cur : View) (n : Nat) :
    Option ((View → View) × Nat) :=
  match cur with
  | .inst val i k _ vars body _ =>
    if dynamic && !sameValue v val then mkBlock mk v props n
    else (up i k props vars body n).map fun (j, m) => (.inst val i k j.props j.vars j.body, m)
  | .none val _ => if dynamic && !sameValue v val then mkBlock mk v props n else some (.none val, n)
  | _ => .none

/-- The nodes after the first one. -/
def View.next : View → View
  | .nil => .nil
  | .text _ w | .elem _ w | .ifb _ _ w | .none _ w | .inst _ _ _ _ _ _ w => w

/-- The update of the view of a template. -/
def upView (mk : Mk) (up : Up) (c : Comp) (self : Nat) (look : Look) : Tpl → View → Nat → Option (View × Nat)
  | .nil, _, n => some (.nil, n)
  | .text e nx, old, n => do
    let (w, m) ← upView mk up c self look nx old.next n
    pure (.text (eval look e) w, m)
  | .elem ks nx, .elem v w, n => do
    let (v, m) ← upView mk up c self look ks v n
    let (w, m) ← upView mk up c self look nx w m
    pure (.elem v w, m)
  | .ifb e y nx, .ifb shown v w, n => do
    let (v, m) ← (if toBool (eval look e) then
        (if shown then upView mk up c self look y v n else mkView mk c self look y n)
      else some (.nil, n))
    let (w, m) ← upView mk up c self look nx w m
    pure (.ifb (toBool (eval look e)) v w, m)
  | .comp t as nx, old, n => do
    let (v, m) ← upComp mk up (isDynamic c t) (targetVal self look t) (propsOf look as) old n
    let (w, m) ← upView mk up c self look nx old.next m
    pure (v w, m)
  | _, _, _ => .none

/-- The variables of instance `n` after the event. -/
def evVars (ev : Ev) (n : Nat) (vars : Rec) : Rec := if ev.n = n then setR vars ev.x ev.v else vars

/-- The update of an instance after the event `ev`. -/
def upInst (mods : Mods) (ev : Ev) : Nat → Up
  | 0, _, _, _, _, _, _ => .none
  | f + 1, i, k, props, vars, body, n =>
    let vars := evVars ev i vars
    (upView (mkInst mods f) (upInst mods ev f) (compAt mods k) k (lookOf vars props) (compAt mods k).tpl
      body n).map fun (v, m) => (⟨props, vars, v⟩, m)

/-- A running program: the root instance (number 0, component 0) and the next instance number. -/
abbrev Root := Inst × Nat

/-- `mount` of component 0 without props. -/
def mount (mods : Mods) (f : Nat) : Option Root := mkInst mods f 0 [] 1

/-- An event and the flush after it. -/
def step (mods : Mods) (f : Nat) (r : Root) (ev : Ev) : Option Root :=
  upInst mods ev f 0 0 r.1.props r.1.vars r.1.body r.2

/-- The events of a list. -/
def steps (mods : Mods) (f : Nat) : Root → List Ev → Option Root
  | r, [] => some r
  | r, ev :: evs => (step mods f r ev).bind fun r => steps mods f r evs

/-! ## HTML -/

/-- What a text shows. -/
def showV : Val → String
  | .undef | .null => ""
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .nan => "NaN"
  | .str s => s
  | .comp k => "component " ++ toString k

/-- The markup of an instance: the components of the generated tests show their number. -/
def instHtml (n : Nat) (body : String) : String := "#" ++ toString n ++ "(" ++ body ++ ")"

/-- The HTML of a view. -/
def html : View → String
  | .nil => ""
  | .text v w => showV v ++ "," ++ html w
  | .elem v w => "<b>" ++ html v ++ "</b>" ++ html w
  | .ifb _ v w => html v ++ html w
  | .none _ w => html w
  | .inst _ n _ _ _ body w => instHtml n (html body) ++ html w

/-! ## Server rendering -/

/-- A rendering function for an instance. -/
abbrev Ssr := Nat → Rec → Nat → Option (String × Nat)

/-- Server rendering of a component element whose component expression has the value `v`. -/
def ssrComp (sr : Ssr) (v : Val) (props : Rec) (n : Nat) : Option (String × Nat) :=
  match v with
  | .comp k => (sr k props (n + 1)).map fun (s, m) => (instHtml n s, m)
  | _ => .none

/-- Server rendering of a template (sec-component-instantiation-server,
    sec-legacy-svelte-component-runtime): the value of the component expression of a dynamic element is
    read once, and nothing is rendered if it is falsy. -/
def ssrTpl (sr : Ssr) (c : Comp) (self : Nat) (look : Look) : Tpl → Nat → Option (String × Nat)
  | .nil, n => some ("", n)
  | .text e nx, n => do
    let (t, m) ← ssrTpl sr c self look nx n
    pure (showV (eval look e) ++ "," ++ t, m)
  | .elem ks nx, n => do
    let (s, m) ← ssrTpl sr c self look ks n
    let (t, m) ← ssrTpl sr c self look nx m
    pure ("<b>" ++ s ++ "</b>" ++ t, m)
  | .ifb e y nx, n => do
    let (s, m) ← (if toBool (eval look e) then ssrTpl sr c self look y n else some ("", n))
    let (t, m) ← ssrTpl sr c self look nx m
    pure (s ++ t, m)
  | .comp t as nx, n => do
    let v := targetVal self look t
    let (s, m) ← (if isDynamic c t && !toBool v then some ("", n) else ssrComp sr v (propsOf look as) n)
    let (t, m) ← ssrTpl sr c self look nx m
    pure (s ++ t, m)

/-- Server rendering of an instance of component `k`. -/
def ssrInst (mods : Mods) : Nat → Ssr
  | 0, _, _, _ => .none
  | f + 1, k, props, n =>
    ssrTpl (ssrInst mods f) (compAt mods k) k (lookOf (initVars props (compAt mods k).vars) props)
      (compAt mods k).tpl n

/-- `render` of component 0. -/
def ssr (mods : Mods) (f : Nat) : Option String := (ssrInst mods f 0 [] 1).map fun (s, _) => instHtml 0 s

/-- The HTML of a running program. -/
def Root.html (r : Root) : String := instHtml 0 (Dyn.html r.1.body)

end SvelteLegacy.Pkg91AnnexBLegacy13.Dyn
