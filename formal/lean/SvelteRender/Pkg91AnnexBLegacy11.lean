/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-11: slot elements and slot content at run time
  (sec-legacy-slots).

  The model extends the snippets of `SvelteRender/Pkg10TemplateTags06.lean` to components: it uses its
  expressions (`Rd`), scopes (`Env`, `Bnd`) and evaluation (`eval`), and adds

  * `Src`, the template of a component as it is parsed, where slot elements, `svelte:fragment` and regular
    elements are all `el`; and `Nd`, the template after ClassifyElement and the removal of comments
    (`classify`);
  * `Sc`, the scope of a fragment: its bindings, what the component instance that the fragment belongs to
    has received as content (`Up`), and the slot props that a direct child of a component element can
    receive with `let:` directives;
  * `Up.fill`, the slot map: which children of the component element are the content of a slot, and whether
    the slot is present (sec-slot-attribute);
  * `resolve`, what a node of a template consists of: its head, and the fragments below it, each in its
    scope. RenderSlotElement (sec-renderslotelement) is its case for `Nd.slot`;
  * `mL`, `mN`, `mPs`: instantiation; `uL`, `uN`, `uPs`: a flush; `sL`, `sN`, `sPs`: the server.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Lower
import SvelteRender.Pkg10TemplateTags06Scopes

namespace SvelteRender.Pkg91AnnexBLegacy11

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env eval lift envCells bndCells)

/-! ## Templates -/

/-- What the model needs of JavaScript values: what `Pkg10TemplateTags06.Ops` has, the value of a text
    attribute, and the property `n` of a value if it is an object that has it (`n in v`, for the
    properties of a spread attribute). -/
structure Ops (V : Type) extends Pkg10TemplateTags06.Ops V where
  ofText : String → V
  prop? : V → String → Option V

/-- An attribute value (sec-attributes-syntax): text, or an expression. -/
inductive AV (V : Type) where
  | text (s : String)
  | expr (e : Rd V V)

/-- An attribute or a spread attribute (sec-attributes-syntax). -/
inductive Attr (V : Type) where
  | named (n : String) (v : AV V)
  | spread (e : Rd V V)

/-- A directive `let:p={x}` (sec-let-directive): the slot prop name `p` and the local name `x`. -/
abbrev Let := String × String

/-- A node of a parsed template. `el` is any element that is not a component: a regular element, a `slot`
    element or a `svelte:fragment`; `acts` are the assignments of its click handler. `comp c` is a
    component element (a component, `svelte:component` or `svelte:self`) that renders the component
    number `c` of the program. -/
inductive Src (V : Type) where
  | text (s : String)
  | expr (e : Rd V V)
  | comment (s : String)
  | el (tag : String) (attrs : List (Attr V)) (lets : List Let) (acts : List (String × Rd V V))
      (kids : List (Src V))
  | comp (c : Nat) (attrs : List (Attr V)) (lets : List Let) (kids : List (Src V))
  | ifb (test : Rd V V) (cons alt : List (Src V))
  | each (coll : Rd V V) (ctx : String) (body : List (Src V))

/-- A node of a classified template: `slot` is a slot element (sec-slot-element) and `frag` a
    `svelte:fragment` (sec-legacy-svelte-fragment). -/
inductive Nd (V : Type) where
  | text (s : String)
  | expr (e : Rd V V)
  | comment (s : String)
  | el (tag : String) (attrs : List (Attr V)) (lets : List Let) (acts : List (String × Rd V V))
      (kids : List (Nd V))
  | comp (c : Nat) (attrs : List (Attr V)) (lets : List Let) (kids : List (Nd V))
  | slot (attrs : List (Attr V)) (lets : List Let) (kids : List (Nd V))
  | frag (attrs : List (Attr V)) (lets : List Let) (kids : List (Nd V))
  | ifb (test : Rd V V) (cons alt : List (Nd V))
  | each (coll : Rd V V) (ctx : String) (body : List (Nd V))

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
  | .named n v :: r => if n = x then (match v with | .text s => some s | .expr _ => none) else textAttr x r
  | .spread _ :: r => textAttr x r

mutual
/-- ClassifyElement (sec-classifyelement) for a fragment, and the removal of comments: a comment is a node
    only with the option `preserveComments` (options.preserve-comments); `slot` is a slot element unless
    it is inside a regular element with an attribute `shadowrootmode` (`sh`, legacy.slot.shadowroot). -/
def classify (preserve : Bool) : Bool → List (Src V) → List (Nd V)
  | _, [] => []
  | sh, x :: xs => classifyN preserve sh x ++ classify preserve sh xs
/-- `classify` for one node. -/
def classifyN (preserve : Bool) : Bool → Src V → List (Nd V)
  | _, .text s => [.text s]
  | _, .expr e => [.expr e]
  | _, .comment s => if preserve then [.comment s] else []
  | sh, .el tag attrs lets acts kids =>
    if tag = "svelte:fragment" then [.frag attrs lets (classify preserve sh kids)]
    else if tag = "slot" ∧ sh = false then [.slot attrs lets (classify preserve sh kids)]
    else [.el tag attrs lets acts (classify preserve (sh || hasAttr "shadowrootmode" attrs) kids)]
  | sh, .comp c attrs lets kids => [.comp c attrs lets (classify preserve sh kids)]
  | sh, .ifb t c a => [.ifb t (classify preserve sh c) (classify preserve sh a)]
  | sh, .each coll ctx b => [.each coll ctx (classify preserve sh b)]
end

/-- A component: whether it is in runes mode (sec-component-mode), the names of its props, the variables of
    its script with their initial values, and its template. -/
structure Comp (V : Type) where
  runes : Bool
  props : List String
  state : List (String × Rd V V)
  tmpl : List (Nd V)

/-! ## The slots of a component element (sec-slot-attribute) -/

/-- The slot name of a slot element: the text of its `name` attribute, or `default`
    (sec-slot-element). -/
def slotName (attrs : List (Attr V)) : String := (textAttr "name" attrs).getD "default"

/-- The slot that a direct child of a component element belongs to: the text of the `slot` attribute of an
    element, component, `svelte:fragment` or slot element, and `default` for every other node. -/
def slotOf : Nd V → String
  | .el _ attrs _ _ _ | .comp _ attrs _ _ | .slot attrs _ _ | .frag attrs _ _ =>
    (textAttr "slot" attrs).getD "default"
  | _ => "default"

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
def content (n : String) (kids : List (Nd V)) : List (Nd V) := kids.filter (fun k => slotOf k == n)

/-- Whether the slot `n` is present in the slot map: its content renders at least one node. -/
def present (n : String) (kids : List (Nd V)) : Bool := (content n kids).any renders

end templates

/-! ## Scopes -/

/-- What the parent passes to a component instance: nothing (`none`, a root), or the children of the
    component element with its `let:` directives, the bindings of the scope in which they are written, and
    what the parent itself has received (the slot elements among them render that). The slot map of the
    props object is `Up.fill`. -/
inductive Up (V : Type) where
  | none
  | some (lets : List Let) (kids : List (Nd V)) (env : Env V) (up : Up V)

/-- The scope of a fragment: its bindings; the slot props (the attributes of the slot element, with the
    scope that they are evaluated in) when it is the content of a slot; and what the component instance
    to which the fragment belongs has received. -/
structure Sc (V : Type) where
  env : Env V
  sp : Option (List (Attr V) × Env V)
  up : Up V

section scopes
variable {V : Type} (O : Ops V)

/-- The value of an attribute (sec-evaluateattributevalue). -/
def avRd : AV V → Rd V V
  | .text s => .ret (O.ofText s)
  | .expr e => e

/-- The property `p` of an object made of attributes and spread attributes, of which the last one that has
    it wins; the attributes are given in reverse order. -/
def propOf (p : String) : List (Attr V) → Rd V V
  | [] => .ret O.undef
  | .named n v :: r => if n = p then avRd O v else propOf p r
  | .spread e :: r => e.bind fun v => match O.prop? v p with
    | some w => .ret w
    | none => propOf p r

/-- The attributes that define slot props: those with a name other than `name` and `slot`. -/
def isSlotProp : Attr V → Bool
  | .named n _ => n != "name" && n != "slot"
  | .spread _ => false

/-- A spread attribute. -/
def isSpread : Attr V → Bool
  | .named _ _ => false
  | .spread _ => true

/-- The slot prop `p` of a slot element with the attributes `attrs` (RenderSlotElement step 3): the
    attributes other than `name` and `slot`, and then the properties of the spread attributes. -/
def slotProp (attrs : List (Attr V)) (p : String) : Rd V V :=
  propOf O p (attrs.filter isSlotProp ++ attrs.filter isSpread).reverse

/-- The bindings of `let:` directives (sec-let-directive-runtime): each is a derived that reads the current
    value of its slot prop in the scope of the slot element. -/
def bindLets (sp : Option (List (Attr V) × Env V)) (lets : List Let) : Env V :=
  lets.map fun (p, x) => (x, match sp with
    | some (attrs, env) => .thunk true (slotProp O attrs p) env
    | none => .thunk true (.ret O.undef) [])

/-- The scope of an element with the directives `lets`: they apply to its own attributes and to its
    content (sec-let-directive-scoping). -/
def Sc.enter (sc : Sc V) (lets : List Let) : Sc V := ⟨bindLets O sc.sp lets ++ sc.env, none, sc.up⟩

/-- The slot map of an instance (sec-slot-element-runtime): the slot `n`, if it is present, with its nodes,
    the `let:` directives of the component element, which apply to the default slot only, and the scope of
    the parent. -/
def Up.fill (n : String) : Up V → Option (List Let × List (Nd V) × Env V × Up V)
  | .none => Option.none
  | .some lets kids env up =>
    if present n kids then Option.some (if n = "default" then lets else [], content n kids, env, up) else Option.none

/-- The scope of the item `i` of an each block (sec-each-block). -/
def itemSc (sc : Sc V) (coll : Rd V V) (ctx : String) (i : Nat) : Sc V :=
  ⟨(ctx, .thunk true (Pkg10TemplateTags06.nth O.toOps coll i) sc.env) :: sc.env, none, sc.up⟩

/-- The props of a component as bindings (sec-component-props): each reads the attribute in the scope of
    the parent. An attribute named `slot` is a prop like any other (legacy.slot.attribute-component). -/
def propEnv (props : List String) (attrs : List (Attr V)) (env : Env V) : Env V :=
  props.map fun p => (p, .thunk false (propOf O p attrs.reverse) env)

/-- The variables of a script, whose state cells are `own`, in the scope `env` of the props. -/
def stateEnv : Env V → List (String × Rd V V) → List Nat → Env V
  | env, (x, _) :: r, c :: cs => stateEnv ((x, .cell c) :: env) r cs
  | env, _, _ => env

/-- The scope of the attributes and of the children of a component element, and the directives that apply to
    its default slot: with a `slot` attribute the directives apply to the element itself
    (sec-let-directive-scoping). -/
def compSc (sc : Sc V) (attrs : List (Attr V)) (lets : List Let) : Sc V × List Let :=
  if (textAttr "slot" attrs).isSome then (sc.enter O lets, []) else (sc.enter O [], lets)

/-- The scope of the template of a component instance (sec-instantiatecomponent). -/
def childSc (C : Comp V) (own : List Nat) (sc : Sc V) (attrs : List (Attr V)) (lets : List Let)
    (kids : List (Nd V)) : Sc V :=
  ⟨stateEnv (propEnv O C.props attrs (compSc O sc attrs lets).1.env) C.state own, none,
    .some (compSc O sc attrs lets).2 kids (compSc O sc attrs lets).1.env sc.up⟩

/-- The scope of the content of a slot, whose component element has the directives `lets` for it and is in a
    scope with the bindings `env` and the received content `up`, rendered by a slot element with the
    attributes `attrs` in the scope `senv`. -/
def contentSc (lets : List Let) (env : Env V) (up : Up V) (attrs : List (Attr V)) (senv : Env V) : Sc V :=
  ⟨bindLets O (some (attrs, senv)) lets ++ env, some (attrs, senv), up⟩

end scopes

/-! ## Instances -/

/-- The head of an instance: a text node, a comment, an element with its attributes, its scope and its
    click handler, the branch `key` of a block, a component, a slot element that renders content or its
    fallback, or a `svelte:fragment`. -/
inductive Hd (V : Type) where
  | text (s : String)
  | comment (s : String)
  | el (tag : String) (attrs : List (String × String)) (env : Env V) (acts : List (String × Rd V V))
  | blk (key : Nat)
  | comp
  | slot (filled : Bool)
  | frag

/-- An instance of a node: `node id hd own parts` has the identity `id`, the state cells `own` that its
    script created (for a component), and the instances `parts` of the fragments below it, each of which is
    `fr kids`. -/
inductive In (V : Type) where
  | node (id : Nat) (hd : Hd V) (own : List Nat) (parts : List (In V))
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

/-- What a node consists of: its head, and the fragments below it, each in its scope. `own` are the state
    cells of the script, for a component. The case of a slot element is RenderSlotElement
    (sec-renderslotelement) steps 4, 6 and 7. -/
def resolve (σ : List V) (own : List Nat) (sc : Sc V) : Nd V → R V (Hd V × List (Sc V × List (Nd V)))
  | .text s => .ok (.text s, [])
  | .comment s => .ok (.comment s, [])
  | .expr e => do
    let v ← lift (eval O.toOps σ sc.env e)
    pure (.text (O.text v), [])
  | .el tag attrs lets acts kids => do
    let as ← evAttrs O σ (sc.enter O lets).env attrs
    pure (.el tag as (sc.enter O lets).env acts, [(sc.enter O lets, kids)])
  | .ifb t c a => do
    let v ← lift (eval O.toOps σ sc.env t)
    pure (.blk (if O.truthy v then 1 else 0), [(sc.enter O [], if O.truthy v then c else a)])
  | .each coll ctx body => do
    let v ← lift (eval O.toOps σ sc.env coll)
    pure (.blk 0, (List.range (O.list v).length).map fun i => (itemSc O sc coll ctx i, body))
  | .comp c attrs lets kids => match P[c]? with
    | some C =>
      if own.length = C.state.length then .ok (.comp, [(childSc O C own sc attrs lets kids, C.tmpl)])
      else .error (.model "instance mismatch")
    | none => .error (.model "unknown component")
  | .slot attrs lets kids => match sc.up.fill (slotName attrs) with
    | some (l, ns, env, up) => .ok (.slot true, [(contentSc O l env up attrs (sc.enter O lets).env, ns)])
    | none => .ok (.slot false, [(sc.enter O lets, kids)])
  | .frag _ lets kids => .ok (.frag, [(sc.enter O lets, kids)])

/-- The variables of a script in the scope `env`, in order: the values of the new state cells. -/
def initState : Env V → List (String × Rd V V) → List V → R V (List V)
  | _, [], σ => .ok σ
  | env, (x, e) :: r, σ => do
    let v ← lift (eval O.toOps σ env e)
    initState ((x, .cell σ.length) :: env) r (σ ++ [v])

/-- The script that the instantiation of a node runs, with the scope of the props. -/
def scriptOf (sc : Sc V) : Nd V → Env V × List (String × Rd V V)
  | .comp c attrs lets _ => match P[c]? with
    | some C => (propEnv O C.props attrs (compSc O sc attrs lets).1.env, C.state)
    | none => ([], [])
  | _ => ([], [])

/-! ## Instantiation, flushes and the server -/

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
    let σ ← initState O (scriptOf O P sc nd).1 (scriptOf O P sc nd).2 st.cells
    let own := List.range' st.cells.length (scriptOf O P sc nd).2.length
    let (hd, parts) ← resolve O P σ own sc nd
    let (ps, st') ← mPs n parts ⟨σ, st.next + 1⟩
    pure (.node st.next hd own ps, st')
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
/-- Update an instance: it keeps its identity and its state cells, and the instances of the fragments below
    it, unless it is a block whose branch changes (sec-updatebranchslot). -/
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
  | comment (s : String)
  | el (tag : String) (attrs : List (String × String)) (kids : List Ht)

/-- The HTML of an instance with the head `hd`, where `ks` is the HTML of the fragments below it: only
    elements, text nodes and comments are nodes of the document. -/
def Hd.html : Hd V → List Ht → List Ht
  | .text s, _ => [.text s]
  | .comment s, _ => [.comment s]
  | .el tag attrs _ _, ks => [.el tag attrs ks]
  | _, ks => ks

mutual
/-- The server output of a fragment (legacy.slot.server), with the state cells after it. The server creates
    no nodes; it runs the scripts and evaluates the template once. -/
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
    let σ' ← initState O (scriptOf O P sc nd).1 (scriptOf O P sc nd).2 σ
    let (hd, parts) ← resolve O P σ' (List.range' σ.length (scriptOf O P sc nd).2.length) sc nd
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
/-- The identities of an instance and of the instances below it, in the order of creation. -/
def ids : In V → List Nat
  | .node id _ _ ps => id :: idsL ps
  | .fr ks => idsL ks
/-- `ids` for a list. -/
def idsL : List (In V) → List Nat
  | [] => []
  | x :: xs => ids x ++ idsL xs
end

mutual
/-- The state cells of the component instances in an instance. -/
def owned : In V → List Nat
  | .node _ _ own ps => own ++ ownedL ps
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

end SvelteRender.Pkg91AnnexBLegacy11
