/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-12: `let:` directives, `$$slots`, and slots filled by
  snippets (sec-let-directive-runtime, sec-legacy-dollar-slots, sec-legacy-slots-interop).

  The model extends the scopes and expressions of `SvelteRender/Pkg10TemplateTags06.lean` (`Rd`, `Bnd`,
  `eval`) to components with slot content:

  * `Pat`: the pattern of a `let:` directive and of a snippet parameter: names, object and array patterns at
    any depth, with default values and rest elements; `dest` is BindingInitialization (ECMA-262), an
    expression that reads the names of the default values;
  * `Bd`: a name of a scope is a value (`val`), a snippet with the scope that it closes over (`snip`), or the
    function that throws `invalid_default_snippet` (`invalid`). Snippets are passed as props by name;
  * `Up`: what a component instance has received: the children of the component element, with its `let:`
    directives and its scope. `Up.fill` is the slot map (sec-slot-element-runtime), `propBd` the props with
    the `children` prop (sec-component-children, legacy.let.children-invalid);
  * `resolve`: what a node consists of: its head, and the fragments below it, each in its scope.
    RenderSlotElement (sec-renderslotelement) is its case for `Nd.slot`, RenderSnippet its case for
    `Nd.render`;
  * `mL`, `mN`, `mPs`: instantiation; `uL`, `uN`, `uPs`: a flush; `sL`, `sN`, `sPs`: the server.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Lower
import SvelteRender.Pkg10TemplateTags06Scopes

namespace SvelteRender.Pkg91AnnexBLegacy12

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env eval lift envCells bndCells)

/-! ## Values and patterns -/

/-- What the model needs of JavaScript values: what `Pkg10TemplateTags06.Ops` has; the value of a text
    attribute; the own properties of a value, in the order in which a read finds them, and the object with
    given properties; whether a value is `undefined`; the elements that the iteration of a value gives, and
    the array of given elements; the value `true`; and the exceptions of a destructuring of a value without
    properties or elements, and with the code `invalid_default_snippet` (sec-runtime-errors). -/
structure Ops (V : Type) extends Pkg10TemplateTags06.Ops V where
  ofText : String → V
  entries : V → List (String × V)
  obj : List (String × V) → V
  isUndef : V → Bool
  iter : V → Option (List V)
  arr : List V → V
  yes : V
  typeError : V
  invalidDefault : V

/-- What the theorems need of the values: an object has the properties that it was made with, `undefined` is
    recognized and falsy, and snippet functions are truthy. -/
structure Ops.Lawful {V : Type} (O : Ops V) : Prop where
  obj : ∀ l, O.entries (O.obj l) = l
  undef : O.isUndef O.undef = true
  falsy : O.truthy O.undef = false
  snip : ∀ n, O.truthy (O.ofSnip n) = true

/-- The value of the property `k` (`undefined` if there is none). -/
def Ops.get {V : Type} (O : Ops V) (v : V) (k : String) : V := ((O.entries v).lookup k).getD O.undef

mutual
/-- A binding pattern (sec-let-directive-syntax): a name, an object pattern, where `rest` is the name of the
    rest element, or an array pattern. -/
inductive Pat (V : Type) where
  | id (x : String)
  | obj (ps : Props V) (rest : Option String)
  | arr (ps : Items V)
/-- The properties `k: p` and `k: p = d` of an object pattern. -/
inductive Props (V : Type) where
  | nil
  | cons (k : String) (p : Pat V) (d : Option (Rd V V)) (r : Props V)
/-- The elements `p` and `p = d` of an array pattern; `hole` is an elision, which skips an element, and `rest p`
    the rest element `...p`, which is the last one. -/
inductive Items (V : Type) where
  | nil
  | hole (r : Items V)
  | rest (p : Pat V)
  | cons (p : Pat V) (d : Option (Rd V V)) (r : Items V)
end

/-- The keys of the properties of an object pattern: a rest element does not have them. -/
def Props.keys {V : Type} : Props V → List String
  | .nil => []
  | .cons k _ _ r => k :: r.keys

mutual
/-- BoundNames of a pattern (ECMA-262). -/
def Pat.names {V : Type} : Pat V → List String
  | .id x => [x]
  | .obj ps rest => ps.names ++ rest.toList
  | .arr ps => ps.names
/-- `Pat.names` for properties. -/
def Props.names {V : Type} : Props V → List String
  | .nil => []
  | .cons _ p _ r => p.names ++ r.names
/-- `Pat.names` for elements. -/
def Items.names {V : Type} : Items V → List String
  | .nil => []
  | .hole r => r.names
  | .rest p => p.names
  | .cons p _ r => p.names ++ r.names
end

section patterns
variable {V : Type} (O : Ops V)

/-- The value of a part of a pattern: the default value, if there is one and the value is `undefined`. -/
def orDefault (d : Option (Rd V V)) (v : V) : Rd V V :=
  match d with
  | some e => if O.isUndef v then e else .ret v
  | none => .ret v

/-- A default value in the scope of its pattern (ECMA-262, BindingInitialization): `own` gives the values of the
    names of the pattern that are initialized; a read of another one of the names `ns` of the pattern throws the
    exception for a name without a value; every other name is read in the scope around the pattern. -/
def within (ns : List String) (own : String → Option V) : Rd V V → Rd V V
  | .ret a => .ret a
  | .err e => .err e
  | .read x k => match own x with
    | some v => within ns own (k v)
    | none => if x ∈ ns then .err (O.unbound x) else .read x fun v => within ns own (k v)

mutual
/-- BindingInitialization of a pattern with the value `v` (ECMA-262): the names with their values, in order.
    `ns` are the names of the whole pattern, and `acc` those before this part, with their values: a default value
    can read them (`within`). Other names of default values are read in the scope of the directive. -/
def dest (ns : List String) : List (String × V) → Pat V → V → Rd V (List (String × V))
  | _, .id x, v => .ret [(x, v)]
  | acc, .obj ps rest, v =>
    if O.nullish v then .err O.typeError
    else (destP ns acc ps v).bind fun l => .ret (l ++ rest.toList.map
      (·, O.obj ((O.entries v).filter fun e => !ps.keys.contains e.1)))
  | acc, .arr ps, v => match O.iter v with
    | none => .err O.typeError
    | some vs => destI ns acc ps vs
/-- `dest` for the properties of an object pattern. -/
def destP (ns : List String) : List (String × V) → Props V → V → Rd V (List (String × V))
  | _, .nil, _ => .ret []
  | acc, .cons k p d r, v => (orDefault O (d.map (within O ns (acc.lookup ·))) (O.get v k)).bind fun w =>
    (dest ns acc p w).bind fun a => (destP ns (acc ++ a) r v).bind fun b => .ret (a ++ b)
/-- `dest` for the elements of an array pattern, with the elements of the value that are left. -/
def destI (ns : List String) : List (String × V) → Items V → List V → Rd V (List (String × V))
  | _, .nil, _ => .ret []
  | acc, .hole r, vs => destI ns acc r vs.tail
  | acc, .rest p, vs => dest ns acc p (O.arr vs)
  | acc, .cons p d r, vs => (orDefault O (d.map (within O ns (acc.lookup ·))) (vs.headD O.undef)).bind fun w =>
    (dest ns acc p w).bind fun a => (destI ns (acc ++ a) r vs.tail).bind fun b => .ret (a ++ b)
end

/-- The value of the name `x` of the pattern `p`, where the name `""` is the value to destructure. -/
def select (p : Pat V) (x : String) : Rd V V :=
  .read "" fun v => (dest O p.names [] p v).bind fun l => .ret ((l.lookup x).getD O.undef)

/-- The bindings of the names of a pattern (sec-let-directive-runtime): each is a derived that destructures
    the current value of `src`, evaluated in the scope `senv`; the default values are evaluated in the scope
    `env`. -/
def binds (p : Pat V) (src : Rd V V) (senv env : Env V) : Env V :=
  p.names.map fun x => (x, .thunk true (select O p x) (("", .thunk true src senv) :: env))

end patterns

/-! ## Templates -/

/-- An attribute value (sec-attributes-syntax): text, a name, or another expression. -/
inductive AV (V : Type) where
  | text (s : String)
  | name (x : String)
  | expr (e : Rd V V)

/-- An attribute or a spread attribute (sec-attributes-syntax). -/
inductive Attr (V : Type) where
  | named (n : String) (v : AV V)
  | spread (e : Rd V V)

/-- A directive `let:n={p}` (sec-let-directive): the slot prop name and the pattern. `let:n` has the pattern
    that is the name `n`. -/
abbrev Let (V : Type) := String × Pat V

/-- A node of a template after ClassifyElement (sec-classifyelement) and the removal of comments: `slot` is a
    slot element (sec-slot-element), `frag` a `svelte:fragment` (sec-legacy-svelte-fragment), `comp c` a
    component element that renders the component number `c`, `snippet` a snippet block, and `render x opt
    args` the render tag `{@render x(args)}`, or `{@render x?.(args)}` with `opt`. `acts` are the
    assignments of the click handler of a regular element. -/
inductive Nd (V : Type) where
  | text (s : String)
  | expr (e : Rd V V)
  | el (tag : String) (attrs : List (Attr V)) (lets : List (Let V)) (acts : List (String × Rd V V))
      (kids : List (Nd V))
  | comp (c : Nat) (attrs : List (Attr V)) (lets : List (Let V)) (kids : List (Nd V))
  | slot (attrs : List (Attr V)) (lets : List (Let V)) (kids : List (Nd V))
  | frag (attrs : List (Attr V)) (lets : List (Let V)) (kids : List (Nd V))
  | ifb (test : Rd V V) (cons alt : List (Nd V))
  | each (coll : Rd V V) (ctx : String) (body : List (Nd V))
  | snippet (name : String) (params : List (Pat V)) (body : List (Nd V))
  | render (x : String) (opt : Bool) (args : List (Rd V V))

/-- A component: whether it is in runes mode (sec-component-mode), the names of its props, the variables of
    its script with their initial values, and its template. -/
structure Comp (V : Type) where
  runes : Bool
  props : List String
  state : List (String × Rd V V)
  tmpl : List (Nd V)

section templates
variable {V : Type}

/-- Whether a start tag has an attribute with the name `x`. -/
def hasAttr (x : String) : List (Attr V) → Bool
  | [] => false
  | .named n _ :: r => n == x || hasAttr x r
  | .spread _ :: r => hasAttr x r

/-- The text of the attribute with the name `x`, if its value is text. -/
def textAttr (x : String) : List (Attr V) → Option String
  | [] => none
  | .named n v :: r => if n = x then (match v with | .text s => some s | _ => none) else textAttr x r
  | .spread _ :: r => textAttr x r

/-! ## The slots of a component element (sec-slot-attribute, sec-legacy-slots-interop) -/

/-- The slot name of a slot element: the text of its `name` attribute, or `default`
    (sec-slot-element). -/
def slotName (attrs : List (Attr V)) : String := (textAttr "name" attrs).getD "default"

/-- The slot that a direct child of a component element belongs to: the text of the `slot` attribute of an
    element, component, `svelte:fragment` or slot element, and `default` for every other node; none for a
    snippet block. -/
def slotOf : Nd V → Option String
  | .el _ attrs _ _ _ | .comp _ attrs _ _ | .slot attrs _ _ | .frag attrs _ _ =>
    some ((textAttr "slot" attrs).getD "default")
  | .snippet _ _ _ => none
  | _ => some "default"

/-- White space text (sec-slot-attribute). -/
def blank (s : String) : Bool := s.toList.all Lower.isWs

/-- Whether a node that is not a `svelte:fragment` is something else than white space text. -/
def solid : Nd V → Bool
  | .text s => !blank s
  | _ => true

/-- Whether a node renders at least one node (sec-slot-attribute): the content of a `svelte:fragment` is
    put in its place. -/
def renders : Nd V → Bool
  | .frag _ _ kids => kids.any solid
  | nd => solid nd

/-- The content of the slot `n` among the children of a component element, in source order. -/
def content (n : String) (kids : List (Nd V)) : List (Nd V) := kids.filter (fun k => slotOf k == some n)

/-- Whether the content of the slot `n` renders at least one node. -/
def present (n : String) (kids : List (Nd V)) : Bool := (content n kids).any renders

/-- The snippet block with the name `x` among the children of a component element: its parameters and its
    body. -/
def snipNamed (x : String) : List (Nd V) → Option (List (Pat V) × List (Nd V))
  | [] => none
  | .snippet y ps b :: r => if y = x then some (ps, b) else snipNamed x r
  | _ :: r => snipNamed x r

/-- The name of the snippet block that fills the slot `n` (sec-legacy-slots-interop): `children` for the
    slot `default`. No snippet block is named `default`, a reserved word. -/
def snipName (n : String) : String := if n = "default" then "children" else n

/-- The snippet block that fills the slot `n`. None fills a slot named `children`: the one with this name fills
    the default slot. -/
def snipFor (n : String) (kids : List (Nd V)) : Option (List (Pat V) × List (Nd V)) :=
  if n = "children" then none else snipNamed (snipName n) kids

/-- The names of the slots that a child of a component element can fill. -/
def slotKey : Nd V → String
  | .snippet x _ _ => if x = "children" then "default" else x
  | k => (slotOf k).getD "default"

/-- Whether the parent uses `let:` directives for the default slot (legacy.let.children-invalid): on the
    component element, or on a `svelte:fragment` of its default slot. -/
def usesLet (lets : List (Let V)) (kids : List (Nd V)) : Bool :=
  !lets.isEmpty || (content "default" kids).any fun | .frag _ l _ => !l.isEmpty | _ => false

end templates

/-! ## Scopes -/

mutual
/-- What a name of a scope is bound to: a value; a snippet with its parameters, its body and the scope that it
    closes over (sec-snippet-values), with what the component instance of that scope has received; or the
    function that throws `invalid_default_snippet` (snippet.props.invalid-default). -/
inductive Bd (V : Type) where
  | val (b : Bnd V)
  | snip (ps : List (Pat V)) (body : List (Nd V)) (env : List (String × Bd V)) (up : Up V)
  | invalid
/-- What the parent passes to a component instance: nothing (`none`, a root), or the children of the
    component element with the `let:` directives for its default slot, the scope in which they are written,
    and what the parent itself has received. The slot map of the props object is `Up.fill`. -/
inductive Up (V : Type) where
  | none
  | some (lets : List (Let V)) (kids : List (Nd V)) (env : List (String × Bd V)) (up : Up V)
end

/-- A scope, innermost binding first (sec-resolvebinding). -/
abbrev Sco (V : Type) := List (String × Bd V)

/-- What an expression reads: the value of a snippet is a function, of which only this is modelled. -/
def Bd.value {V : Type} : Bd V → Bnd V
  | .val b => b
  | .snip _ _ _ _ | .invalid => .snip 0

/-- The scope in which the expressions of a scope are evaluated. -/
def vals {V : Type} (env : Sco V) : Env V := env.map fun b => (b.1, b.2.value)

/-- Bindings of values. -/
def ofVals {V : Type} (env : Env V) : Sco V := env.map fun b => (b.1, .val b.2)

/-- The scope of a fragment: its bindings; the slot props (the attributes of the slot element, with the
    scope that they are evaluated in) when it is the content of a slot; and what the component instance
    to which the fragment belongs has received. -/
structure Sc (V : Type) where
  env : Sco V
  sp : Option (List (Attr V) × Env V)
  up : Up V

/-- What fills a slot (sec-slot-element-runtime): content of the parent, with the `let:` directives that apply
    to it, its scope and what the parent has received; or a snippet block. -/
inductive Fill (V : Type) where
  | content (lets : List (Let V)) (nodes : List (Nd V)) (env : Sco V) (up : Up V)
  | snip (ps : List (Pat V)) (body : List (Nd V)) (env : Sco V) (up : Up V)

/-- What a component instance keeps: the state cells of its script, and whether its `children` prop was truthy
    when it was initialized (sec-legacy-dollar-slots: `$$slots` is computed once). -/
structure Own where
  cells : List Nat
  kid : Bool

section scopes
variable {V : Type} (O : Ops V)

/-- The value of an attribute (sec-evaluateattributevalue). -/
def avRd : AV V → Rd V V
  | .text s => .ret (O.ofText s)
  | .name x => .read x .ret
  | .expr e => e

/-- The property `p` of an object made of attributes and spread attributes, of which the last one that has
    it wins; the attributes are given in reverse order. -/
def propOf (p : String) : List (Attr V) → Rd V V
  | [] => .ret O.undef
  | .named n v :: r => if n = p then avRd O v else propOf p r
  | .spread e :: r => e.bind fun v => match (O.entries v).lookup p with
    | some w => .ret w
    | none => propOf p r

/-- All properties of such an object, in the order in which a read finds them. -/
def entriesOf : List (Attr V) → Rd V (List (String × V))
  | [] => .ret []
  | .named n v :: r => (avRd O v).bind fun w => (entriesOf r).bind fun l => .ret ((n, w) :: l)
  | .spread e :: r => e.bind fun w => (entriesOf r).bind fun l => .ret (O.entries w ++ l)

/-- The attributes that define slot props: those with a name other than `name` and `slot`. -/
def isSlotProp : Attr V → Bool
  | .named n _ => n != "name" && n != "slot"
  | .spread _ => false

/-- A spread attribute. -/
def isSpread : Attr V → Bool
  | .named _ _ => false
  | .spread _ => true

/-- The definitions of the slot props of a slot element (sec-renderslotelement step 3), in reverse order: the
    attributes other than `name` and `slot`, and then the spread attributes. -/
def slotDefs (attrs : List (Attr V)) : List (Attr V) :=
  (attrs.filter isSlotProp ++ attrs.filter isSpread).reverse

/-- The slot prop `p` of a slot element with the attributes `attrs`. -/
def slotProp (attrs : List (Attr V)) (p : String) : Rd V V := propOf O p (slotDefs attrs)

/-- The slot props object of a slot element, as a value: the argument of a snippet that fills the slot
    (sec-renderslotelement step 5.b). -/
def slotObj (attrs : List (Attr V)) : Rd V V := (entriesOf O (slotDefs attrs)).bind fun l => .ret (O.obj l)

/-- The bindings of `let:` directives (sec-let-directive-runtime), in the scope `env`: each destructures the
    current value of its slot prop, which is evaluated in the scope of the slot element. -/
def bindLets (sp : Option (List (Attr V) × Env V)) (env : Env V) : List (Let V) → Env V
  | [] => []
  | (n, p) :: r => (match sp with
    | some (attrs, senv) => binds O p (slotProp O attrs n) senv env
    | none => binds O p (.ret O.undef) [] env) ++ bindLets sp env r

/-- The bindings of the parameters of a snippet (sec-rendersnippet step 3): the arguments are evaluated in the
    scope `tag` of the render tag or slot element; a parameter without an argument has the argument
    `undefined`. -/
def bindParams (tag env : Env V) : List (Pat V) → List (Rd V V) → Env V
  | [], _ => []
  | p :: ps, args => binds O p (args.headD (.ret O.undef)) tag env ++ bindParams tag env ps args.tail

/-- The scope of an element with the directives `lets`: they apply to its own attributes and to its
    content (sec-let-directive-scoping). -/
def Sc.enter (sc : Sc V) (lets : List (Let V)) : Sc V :=
  ⟨ofVals (bindLets O sc.sp (vals sc.env) lets) ++ sc.env, none, sc.up⟩

/-- The slot map of an instance (sec-slot-element-runtime, sec-legacy-slots-interop): the slot `n` is filled by
    its content, if this renders a node, with the `let:` directives of the component element, which apply to
    the default slot only; or by a snippet block. The attributes of the component element do not occur. -/
def Up.fill (n : String) : Up V → Option (Fill V)
  | .none => Option.none
  | .some lets kids env up =>
    if present n kids then Option.some (.content (if n = "default" then lets else []) (content n kids) env up)
    else (snipFor n kids).map fun s => .snip s.1 s.2 env up

/-- The names of the slots that the slot map has (a name can occur more than once). -/
def Up.keys : Up V → List String
  | .none => []
  | .some lets kids env up =>
    (kids.map slotKey).filter fun n => (Up.fill n (.some lets kids env up)).isSome

/-- The value of `$$slots` (sec-legacy-dollar-slots): `default` if the `children` prop was truthy, and the
    names of the slot map. -/
def slotsObj (kid : Bool) (up : Up V) : V :=
  O.obj ((if kid then ["default"] else []) ++ up.keys |>.map (·, O.yes))

/-- The scope of the item `i` of an each block (sec-each-block). -/
def itemSc (sc : Sc V) (coll : Rd V V) (ctx : String) (i : Nat) : Sc V :=
  ⟨(ctx, .val (.thunk true (Pkg10TemplateTags06.nth O.toOps coll i) (vals sc.env))) :: sc.env, none, sc.up⟩

/-- The name that the last attribute with the name `p` passes, if its value is a name and no spread attribute
    follows it; the attributes are given in reverse order. -/
def passed (p : String) : List (Attr V) → Option String
  | .named n v :: r => if n = p then (match v with | .name x => some x | _ => none) else passed p r
  | _ => none

/-- The prop `p` that the attributes of a component element give (sec-component-props): a snippet, or a
    `children` prop that throws, when its value is a name that is bound to one; otherwise a read of the
    attribute in the scope of the parent. -/
def attrBd (attrs : List (Attr V)) (env : Sco V) (p : String) : Bd V :=
  match (passed p attrs.reverse).bind fun x => List.lookup x env with
  | some (.snip ps b e u) => .snip ps b e u
  | some .invalid => .invalid
  | _ => .val (.thunk false (propOf O p attrs.reverse) (vals env))

/-- The prop `p` of a component (sec-component-props): the snippet block with this name among the children;
    for `children`, unless there is an attribute with this name, the default slot content as a snippet
    (sec-component-children), or, with `let:` directives, the function that throws
    (legacy.let.children-invalid); otherwise what the attributes give. `lets` are the directives of the
    component element. -/
def propBd (attrs : List (Attr V)) (lets : List (Let V)) (kids : List (Nd V)) (env : Sco V) (up : Up V)
    (p : String) : Bd V :=
  match snipNamed p kids with
  | some (ps, b) => .snip ps b env up
  | none =>
    if p = "children" ∧ hasAttr "children" attrs = false ∧ present "default" kids = true then
      if usesLet lets kids then .invalid else .snip [] (content "default" kids) env up
    else attrBd O attrs env p

/-- The variables of a script, whose state cells are `own`, in the scope `env` of the props. -/
def stateEnv : Sco V → List (String × Rd V V) → List Nat → Sco V
  | env, (x, _) :: r, c :: cs => stateEnv ((x, .val (.cell c)) :: env) r cs
  | env, _, _ => env

/-- The scope of the attributes and of the children of a component element, and the directives that apply to
    its default slot: with a `slot` attribute the directives apply to the element itself
    (sec-let-directive-scoping). -/
def compSc (sc : Sc V) (attrs : List (Attr V)) (lets : List (Let V)) : Sc V × List (Let V) :=
  if (textAttr "slot" attrs).isSome then (sc.enter O lets, []) else (sc.enter O [], lets)

/-- What the instance of a component element receives. -/
def received (sc : Sc V) (attrs : List (Attr V)) (lets : List (Let V)) (kids : List (Nd V)) : Up V :=
  .some (compSc O sc attrs lets).2 kids (compSc O sc attrs lets).1.env sc.up

/-- The scope of the script of a component instance: its props, and `$$slots`. -/
def baseEnv (C : Comp V) (kid : Bool) (sc : Sc V) (attrs : List (Attr V)) (lets : List (Let V))
    (kids : List (Nd V)) : Sco V :=
  C.props.map (fun p => (p, propBd O attrs lets kids (compSc O sc attrs lets).1.env sc.up p)) ++
    [("$$slots", .val (.thunk true (.ret (slotsObj O kid (received O sc attrs lets kids))) []))]

/-- The snippet blocks of a template: each closes over the scope of the script. -/
def snipBds (env : Sco V) (up : Up V) : List (Nd V) → Sco V
  | [] => []
  | .snippet x ps b :: r => (x, .snip ps b env up) :: snipBds env up r
  | _ :: r => snipBds env up r

/-- The scope of the script of an instance after it has run. -/
def scriptEnv (C : Comp V) (own : Own) (sc : Sc V) (attrs : List (Attr V)) (lets : List (Let V))
    (kids : List (Nd V)) : Sco V := stateEnv (baseEnv O C own.kid sc attrs lets kids) C.state own.cells

/-- The scope of the template of a component instance (sec-instantiatecomponent). -/
def childSc (C : Comp V) (own : Own) (sc : Sc V) (attrs : List (Attr V)) (lets : List (Let V))
    (kids : List (Nd V)) : Sc V :=
  ⟨snipBds (scriptEnv O C own sc attrs lets kids) (received O sc attrs lets kids) C.tmpl ++
    scriptEnv O C own sc attrs lets kids, none, received O sc attrs lets kids⟩

/-- The scope of the content of a slot, whose component element has the directives `lets` for it and is in a
    scope with the bindings `env` and the received content `up`, rendered by a slot element with the
    attributes `attrs` in the scope `senv`. -/
def contentSc (lets : List (Let V)) (env : Sco V) (up : Up V) (attrs : List (Attr V)) (senv : Env V) : Sc V :=
  ⟨ofVals (bindLets O (some (attrs, senv)) (vals env) lets) ++ env, some (attrs, senv), up⟩

/-- The scope of the body of a snippet (sec-rendersnippet), rendered with the arguments `args` in the scope
    `tag`. -/
def snipSc (ps : List (Pat V)) (env : Sco V) (up : Up V) (args : List (Rd V V)) (tag : Env V) : Sc V :=
  ⟨ofVals (bindParams O tag (vals env) ps args) ++ env, none, up⟩

end scopes

/-! ## Instances -/

/-- The head of an instance: a text node, an element with its attributes, its scope and its click handler, the
    branch `key` of a block, a component, a slot element that renders content or its fallback, a render tag,
    or a `svelte:fragment`. A snippet block renders nothing. -/
inductive Hd (V : Type) where
  | text (s : String)
  | el (tag : String) (attrs : List (String × String)) (env : Env V) (acts : List (String × Rd V V))
  | blk (key : Nat)
  | comp
  | slot (filled : Bool)
  | render
  | frag
  | snippet

/-- An instance of a node: `node id hd own parts` has the identity `id`, what it keeps (`own`), and the
    instances `parts` of the fragments below it, each of which is `fr kids`. -/
inductive In (V : Type) where
  | node (id : Nat) (hd : Hd V) (own : Own) (parts : List (In V))
  | fr (kids : List (In V))

/-- The branch of a block. -/
def Hd.key {V : Type} : Hd V → Option Nat
  | .blk k => some k
  | _ => none

/-- The state of the client: the values of the state cells, and the next identity. -/
structure St (V : Type) where
  cells : List V
  next : Nat

section
variable {V : Type} (O : Ops V) (P : List (Comp V))

/-- The attributes of a regular element (sec-attribute-runtime-client): each attribute with the text of its
    value; one with a nullish value is not rendered. A spread attribute is outside the model. -/
def evAttrs (σ : List V) (env : Env V) : List (Attr V) → R V (List (String × String))
  | [] => .ok []
  | .named n v :: r => do
    let w ← lift (eval O.toOps σ env (avRd O v))
    let r ← evAttrs σ env r
    pure (if O.nullish w then r else (n, O.text w) :: r)
  | .spread _ :: _ => .error (.model "spread attribute of a regular element")

/-- What a node consists of: its head, and the fragments below it, each in its scope. `own` is what the
    instance keeps, for a component. The case of a slot element is RenderSlotElement (sec-renderslotelement)
    steps 4 to 7: a snippet gets the slot props object as its only argument. The case of a render tag is
    RenderRenderTag (sec-renderrendertag) for a callee that is a name. -/
def resolve (σ : List V) (own : Own) (sc : Sc V) : Nd V → R V (Hd V × List (Sc V × List (Nd V)))
  | .text s => .ok (.text s, [])
  | .expr e => do
    let v ← lift (eval O.toOps σ (vals sc.env) e)
    pure (.text (O.text v), [])
  | .el tag attrs lets acts kids => do
    let as ← evAttrs O σ (vals (sc.enter O lets).env) attrs
    pure (.el tag as (vals (sc.enter O lets).env) acts, [(sc.enter O lets, kids)])
  | .ifb t c a => do
    let v ← lift (eval O.toOps σ (vals sc.env) t)
    pure (.blk (if O.truthy v then 1 else 0), [(sc.enter O [], if O.truthy v then c else a)])
  | .each coll ctx body => do
    let v ← lift (eval O.toOps σ (vals sc.env) coll)
    pure (.blk 0, (List.range (O.list v).length).map fun i => (itemSc O sc coll ctx i, body))
  | .comp c attrs lets kids => match P[c]? with
    | some C =>
      if own.cells.length = C.state.length then .ok (.comp, [(childSc O C own sc attrs lets kids, C.tmpl)])
      else .error (.model "instance mismatch")
    | none => .error (.model "unknown component")
  | .slot attrs lets kids => match sc.up.fill (slotName attrs) with
    | some (.content l ns env up) =>
      .ok (.slot true, [(contentSc O l env up attrs (vals (sc.enter O lets).env), ns)])
    | some (.snip ps b env up) =>
      .ok (.slot true, [(snipSc O ps env up [slotObj O attrs] (vals (sc.enter O lets).env), b)])
    | none => .ok (.slot false, [(sc.enter O lets, kids)])
  | .frag _ lets kids => .ok (.frag, [(sc.enter O lets, kids)])
  | .snippet _ _ _ => .ok (.snippet, [])
  | .render x opt args => match List.lookup x sc.env with
    | some (.snip ps b env up) => .ok (.render, [(snipSc O ps env up args (vals sc.env), b)])
    | some .invalid => .error (.js O.invalidDefault)
    | _ => do
      let v ← lift (eval O.toOps σ (vals sc.env) (.read x .ret))
      if opt && O.nullish v then pure (.render, []) else .error (.js O.notSnippet)

/-- The variables of a script in the scope `env`, in order: the values of the new state cells. -/
def initState : Env V → List (String × Rd V V) → List V → R V (List V)
  | _, [], σ => .ok σ
  | env, (x, e) :: r, σ => do
    let v ← lift (eval O.toOps σ env e)
    initState ((x, .cell σ.length) :: env) r (σ ++ [v])

/-- Whether the `children` prop of a component element has a truthy value now (sec-legacy-dollar-slots). -/
def kidOf (σ : List V) (sc : Sc V) : Nd V → Bool
  | .comp _ attrs lets kids =>
    match (eval O.toOps σ [("children", (propBd O attrs lets kids (compSc O sc attrs lets).1.env sc.up
      "children").value)] (.read "children" .ret)).2 with
    | .ok v => O.truthy v
    | .error _ => false
  | _ => false

/-- The script that the instantiation of a node runs, with the scope of the props. -/
def scriptOf (kid : Bool) (sc : Sc V) : Nd V → Env V × List (String × Rd V V)
  | .comp c attrs lets kids => match P[c]? with
    | some C => (vals (baseEnv O C kid sc attrs lets kids), C.state)
    | none => ([], [])
  | _ => ([], [])

/-! ## Instantiation, flushes and the server -/

/-- What a new instance keeps. -/
def ownOf (σ : List V) (sc : Sc V) (nd : Nd V) : Own :=
  ⟨List.range' σ.length (scriptOf O P (kidOf O σ sc nd) sc nd).2.length, kidOf O σ sc nd⟩

/-- The state cells after the script of a new instance has run. -/
def runScript (σ : List V) (sc : Sc V) (nd : Nd V) : R V (List V) :=
  initState O (scriptOf O P (kidOf O σ sc nd) sc nd).1 (scriptOf O P (kidOf O σ sc nd) sc nd).2 σ

mutual
/-- Instantiate the nodes of a fragment, in order (sec-instantiatefragment). -/
def mL : Nat → Sc V → List (Nd V) → St V → R V (List (In V) × St V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, _, [], st => .ok ([], st)
  | n + 1, sc, nd :: ns, st => do
    let (x, st) ← mN n sc nd st
    let (xs, st) ← mL n sc ns st
    pure (x :: xs, st)
/-- Instantiate a node: run the script of a component, and instantiate the fragments below the node. -/
def mN : Nat → Sc V → Nd V → St V → R V (In V × St V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, sc, nd, st => do
    let σ ← runScript O P st.cells sc nd
    let (hd, parts) ← resolve O P σ (ownOf O P st.cells sc nd) sc nd
    let (ps, st') ← mPs n parts ⟨σ, st.next + 1⟩
    pure (.node st.next hd (ownOf O P st.cells sc nd) ps, st')
/-- Instantiate fragments, each in its scope. -/
def mPs : Nat → List (Sc V × List (Nd V)) → St V → R V (List (In V) × St V)
  | 0, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, [], st => .ok ([], st)
  | n + 1, (sc, ns) :: ps, st => do
    let (ks, st) ← mL n sc ns st
    let (xs, st) ← mPs n ps st
    pure (.fr ks :: xs, st)
end

mutual
/-- Update the instances of a fragment in a flush (sec-flush). -/
def uL : Nat → Sc V → List (Nd V) → List (In V) → St V → R V (List (In V) × St V)
  | 0, _, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, sc, nd :: ns, x :: xs, st => do
    let (x, st) ← uN n sc nd x st
    let (xs, st) ← uL n sc ns xs st
    pure (x :: xs, st)
  | _ + 1, _, [], [], st => .ok ([], st)
  | _ + 1, _, _, _, _ => .error (.model "instance mismatch")
/-- Update an instance: it keeps its identity and what it keeps, and the instances of the fragments below it,
    unless it is a block whose branch changes (sec-updatebranchslot). -/
def uN : Nat → Sc V → Nd V → In V → St V → R V (In V × St V)
  | n + 1, sc, nd, .node id hd own ps, st => do
    let (hd', parts) ← resolve O P st.cells own sc nd
    let (ps', st') ← if hd'.key = hd.key then uPs n parts ps st else mPs O P n parts st
    pure (.node id hd' own ps', st')
  | _, _, _, _, _ => .error (.model "instance mismatch")
/-- Update the instances of fragments: the ones at the same position are kept, new ones are created and the
    others destroyed (each.unkeyed.positional). -/
def uPs : Nat → List (Sc V × List (Nd V)) → List (In V) → St V → R V (List (In V) × St V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, [], _, st => .ok ([], st)
  | n + 1, p :: ps, [], st => mPs O P n (p :: ps) st
  | n + 1, (sc, ns) :: ps, .fr ks :: xs, st => do
    let (ks, st) ← uL n sc ns ks st
    let (xs, st) ← uPs n ps xs st
    pure (.fr ks :: xs, st)
  | _ + 1, _, _, _ => .error (.model "instance mismatch")
end

/-- The HTML of an instance and of the server output (sec-ssr). -/
inductive Ht where
  | text (s : String)
  | el (tag : String) (attrs : List (String × String)) (kids : List Ht)

/-- The HTML of an instance with the head `hd`, where `ks` is the HTML of the fragments below it: only
    elements and text nodes are nodes of the document. -/
def Hd.html : Hd V → List Ht → List Ht
  | .text s, _ => [.text s]
  | .el tag attrs _ _, ks => [.el tag attrs ks]
  | _, ks => ks

mutual
/-- The server output of a fragment (sec-ssr), with the state cells after it. The server creates no nodes; it
    runs the scripts and evaluates the template once. -/
def sL : Nat → Sc V → List (Nd V) → List V → R V (List Ht × List V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, _, [], σ => .ok ([], σ)
  | n + 1, sc, nd :: ns, σ => do
    let (a, σ) ← sN n sc nd σ
    let (b, σ) ← sL n sc ns σ
    pure (a ++ b, σ)
/-- The server output of a node. -/
def sN : Nat → Sc V → Nd V → List V → R V (List Ht × List V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, sc, nd, σ => do
    let σ' ← runScript O P σ sc nd
    let (hd, parts) ← resolve O P σ' (ownOf O P σ sc nd) sc nd
    let (ks, σ'') ← sPs n parts σ'
    pure (hd.html ks, σ'')
/-- The server output of fragments, each in its scope. -/
def sPs : Nat → List (Sc V × List (Nd V)) → List V → R V (List Ht × List V)
  | 0, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, [], σ => .ok ([], σ)
  | n + 1, (sc, ns) :: ps, σ => do
    let (a, σ) ← sL n sc ns σ
    let (b, σ) ← sPs n ps σ
    pure (a ++ b, σ)
end

end

section
variable {V : Type}

mutual
/-- The document that an instance shows. -/
def view : In V → List Ht
  | .node _ hd _ ps => hd.html (viewL ps)
  | .fr ks => viewL ks
/-- `view` for a list. -/
def viewL : List (In V) → List Ht
  | [] => []
  | x :: xs => view x ++ viewL xs
end

mutual
/-- The state cells of the component instances in an instance. -/
def owned : In V → List Nat
  | .node _ _ own ps => own.cells ++ ownedL ps
  | .fr ks => ownedL ks
/-- `owned` for a list. -/
def ownedL : List (In V) → List Nat
  | [] => []
  | x :: xs => owned x ++ ownedL xs
end

/-! ## Runs -/

/-- Assign values to state cells, outside a flush (sec-set). -/
def St.write (st : St V) (ws : List (Nat × V)) : St V :=
  { st with cells := ws.foldl (fun σ (n, v) => σ.set n v) st.cells }

/-- The scope outside of all components. -/
def Sc.top : Sc V := ⟨[], none, .none⟩

/-- The template of the root: the component number 0 with the attributes `attrs`, which are the props that
    `mount` gets. -/
def root (attrs : List (Attr V)) : List (Nd V) := [.comp 0 attrs [] []]

/-- The states that a run of the program `P` reaches: the mount, and then steps that each assign any values
    to any state cells and flush (sec-term-mount, sec-term-flush). The assignments can be those of any
    event handler. -/
inductive Reach (O : Ops V) (P : List (Comp V)) (attrs : List (Attr V)) : List (In V) → St V → Prop
  | mount {n : Nat} {xs : List (In V)} {st : St V} :
      mL O P n Sc.top (root attrs) ⟨[], 0⟩ = .ok (xs, st) → Reach O P attrs xs st
  | flush {n : Nat} {xs xs' : List (In V)} {st st' : St V} (ws : List (Nat × V)) :
      Reach O P attrs xs st → uL O P n Sc.top (root attrs) xs (st.write ws) = .ok (xs', st') →
      Reach O P attrs xs' st'

end

end SvelteRender.Pkg91AnnexBLegacy12
