/-
  Annex D.1, package 15-components-04 (sec-annex-d-lean-pkg-15-components-04): the props object of a
  component element, created from the abstract syntax of the element (CreateComponentProps), and its
  internal methods, as programs over the machine of the state extension (`StateExt`).

  JavaScript enters through the oracle `Host`: the evaluation of an expression of the element is an
  operation of the runtime (`M`), which may read state, write state, create proxies, run user code
  and throw. The values that a spread attribute gives are any values of the model: objects outside
  the runtime with accessors, ordinary objects, state proxies, null and undefined.

  A static layer of n definitions is represented by n layers of one definition (`Entry.prop`): the
  internal methods consult definitions and spread layers in one order, so no operation distinguishes
  the two.

  Clause references: sec-component-props-layers, sec-createcomponentprops, sec-attributepropdefinition,
  sec-component-custom-properties, sec-bindingaccessors, component.props.order, component.props.spread,
  component.props.names, component.props.attribute-value, component.props.quoted-single-expression,
  component.props.custom-properties, component.bind.export, component.mount.props.
-/
import SvelteReactivity.Rows46FinReach
import SvelteReactivity.Rows46GapTop
import SvelteCore.Template

namespace SvelteReactivity.Pkg15Components04

open SvelteReactivity SvelteReactivity.StateExt
open SvelteCore (Js AttrValue Attribute AttrItem Chunk Directive DirectiveKind Quote)

variable {P : Type} [DecidableEq P]

/-! ### The host -/

/-- What the parent component gives for the JavaScript of a component element (oracles, never axioms):
  * `ev e`: Evaluate of the expression `e` in the scope of the element;
  * `once e`: the implementation evaluates `e` when the props object is created, and not when the
    prop is read (the choice that Annex E leaves open for an expression that does not depend on
    reactive state, sec-attributepropdefinition);
  * `str`, `tt`, `isNull`: the String values, true, and null among the primitives;
  * `toStr v`: ToString(v), which may call user code and throw;
  * `bget`, `bset`: the getter and the setter of BindingAccessors (sec-bindingaccessors);
  * `att e`: the new attachment key of an attach tag (sec-attach-component). -/
structure Host (P : Type) where
  ev : Js → M P (XJ P)
  once : Js → Bool
  str : String → P
  tt : P
  isNull : P → Bool
  toStr : XJ P → M P String
  bget : Js → M P (XJ P)
  bset : Js → XJ P → M P Unit
  att : Js → Nat

/-- Null or undefined (sec-attributepropdefinition). -/
def Host.nullish (I : Host P) : XJ P → Bool
  | .undef => true
  | .prim p => I.isNull p
  | _ => false

/-! ### Attributes -/

/-- The property key of a prop name (sec-component-props-layers): a canonical array index is the key
  that the String `ToString(n)` is, any other name is itself. No other change is made to the name. -/
def keyOf (s : String) : PKey :=
  match s.toNat? with
  | some n => if toString n = s then .idx n else .str s
  | none => .str s

/-- The property key of a name as a String (`PKey`) (sec-component-props-layers). -/
def nameOf : PKey → String
  | .idx n => toString n
  | .str s => s
  | .sym _ => ""

/-- A custom property attribute: its name starts with `--` (step 2.a of sec-createcomponentprops,
  sec-component-custom-properties). -/
def isCustom (name : String) : Bool :=
  match name.toList with
  | '-' :: '-' :: _ => true
  | _ => false

/-- What one chunk contributes to a concatenation (sec-attributepropdefinition): the decoded text; the
  empty String for null and undefined; ToString of any other value. -/
def chunkStr (I : Host P) : Chunk → M P String
  | .text _ data _ => M.pure data
  | .expression e _ => M.bind (I.ev e) (fun v => if I.nullish v then M.pure "" else I.toStr v)

/-- The concatenation of the chunks, in order (sec-attributepropdefinition). -/
def concat (I : Host P) : List Chunk → M P String
  | [] => M.pure ""
  | c :: cs => M.bind (chunkStr I c) (fun s => M.bind (concat I cs) (fun t => M.pure (s ++ t)))

/-- The value of an attribute (sec-attributepropdefinition, component.props.attribute-value). -/
def attrVal (I : Host P) : AttrValue → M P (XJ P)
  | .boolean => M.pure (.prim I.tt)
  | .expression e _ _ => I.ev e
  | .chunks _ [.expression e _] => I.ev e
  | .chunks _ cs => M.bind (concat I cs) (fun s => M.pure (.prim (I.str s)))

/-- Whether every expression of an attribute value is evaluated once (`Host.once`) (sec-component-props-layers). -/
def attrOnce (I : Host P) (v : AttrValue) : Bool :=
  v.chunkList.all (fun c => match c with | .text _ _ _ => true | .expression e _ => I.once e)

/-! ### Layers -/

/-- A prop definition (sec-component-props-layers): a getter, optionally with a setter. -/
structure PDef (P : Type) where
  get : M P (XJ P)
  set : Option (XJ P → M P Unit)

/-- A layer of the props object (sec-component-props-layers): one definition of a static layer, or a
  spread layer with the operation that gives its object each time it is consulted. -/
inductive Entry (P : Type) where
  | prop (k : PKey) (d : PDef P)
  | spread (obj : M P (XJ P))

/-- The property of one layer, if it has the key: the lookup of [[Get]] (sec-component-props-layers).
  A spread layer evaluates its object once, asks for the key as the operator `in` does, and reads the
  property only if it is there. A value that is not an object has no key. -/
def lookup (E : Env P) : Entry P → PKey → M P (Option (XJ P))
  | .prop k' d, k => if k' = k then M.bind d.get (fun v => M.pure (some v)) else M.pure none
  | .spread o, k => M.bind o (fun v => M.bind (vHas E v k) (fun b =>
      if b then M.bind (vGet E v k) (fun x => M.pure (some x)) else M.pure none))

/-- [[Get]] over the layers in the order in which it consults them: the last layer first (sec-component-props-layers). -/
def getR (E : Env P) : List (Entry P) → PKey → M P (XJ P)
  | [], _ => M.pure .undef
  | l :: ls, k => M.bind (lookup E l k) (fun r => match r with
      | some v => M.pure v
      | none => getR E ls k)

/-- [[Get]] of the props object (sec-component-props-layers, component.props.order). -/
def propsGet (E : Env P) (L : List (Entry P)) (k : PKey) : M P (XJ P) := getR E L.reverse k

/-- Whether a layer has a key (sec-component-props-layers). -/
def hasE (E : Env P) : Entry P → PKey → M P Bool
  | .prop k' _, k => M.pure (decide (k' = k))
  | .spread o, k => M.bind o (fun v => vHas E v k)

/-- [[HasProperty]] of the props object (sec-component-props-layers). -/
def propsHas (E : Env P) : List (Entry P) → PKey → M P Bool
  | [], _ => M.pure false
  | l :: ls, k => M.bind (hasE E l k) (fun b => if b then M.pure true else propsHas E ls k)

/-- The String keys of a layer that `Object.keys` lists: the key of a definition, or the own enumerable
  String-keyed properties of the object of a spread layer (EnumerableOwnProperties) (sec-component-props-layers). -/
def keysE (E : Env P) : Entry P → M P (List PKey)
  | .prop k _ => M.pure (if k.isStr then [k] else [])
  | .spread o => M.bind o (fun v => vKeys E v)

/-- The keys of all layers, from the first to the last, with repetitions (sec-component-props-layers). -/
def keysAll (E : Env P) : List (Entry P) → M P (List PKey)
  | [] => M.pure []
  | l :: ls => M.bind (keysE E l) (fun a => M.bind (keysAll E ls) (fun b => M.pure (a ++ b)))

/-- Adds the keys that a list does not have yet (the loop of [[OwnPropertyKeys]],
  sec-component-props-layers). -/
def addNew : List PKey → List PKey → List PKey
  | acc, [] => acc
  | acc, k :: ks => addNew (if k ∈ acc then acc else acc ++ [k]) ks

/-- `Object.keys` of the props object (sec-component-props-layers, component.props.order). -/
def propsKeys (E : Env P) (L : List (Entry P)) : M P (List PKey) :=
  M.bind (keysAll E L) (fun ks => M.pure (addNew [] ks))

/-- [[Set]] over the layers, the last layer first: the first setter that the key has is called; a
  layer without a setter for the key is passed over (sec-component-props-layers). -/
def setR (E : Env P) : List (Entry P) → PKey → XJ P → M P Bool
  | [], _, _ => M.pure false
  | .prop k' d :: ls, k, v =>
    match decide (k' = k), d.set with
    | true, some f => M.bind (f v) (fun _ => M.pure true)
    | _, _ => setR E ls k v
  | .spread o :: ls, k, v => M.bind o (fun x => M.bind (vGop E x k) (fun d => match d with
      | some (.acc _ (some f) _ _) => M.bind (E.fns f x [v]) (fun _ => M.pure true)
      | _ => setR E ls k v))

/-- [[Set]] of the props object (sec-component-props-layers). -/
def propsSet (E : Env P) (L : List (Entry P)) (k : PKey) (v : XJ P) : M P Bool := setR E L.reverse k v

/-! ### CreateComponentProps -/

/-- What a layer does with an expression when the props object is created: an expression that is
  evaluated once is evaluated now, and the layer keeps its value; any other expression is not
  evaluated, and the layer keeps the expression (sec-component-props-layers,
  sec-attributepropdefinition, Annex E). -/
def defer (once : Bool) (m : M P (XJ P)) : M P (M P (XJ P)) :=
  if once then M.bind m (fun v => M.pure (M.pure v)) else M.pure m

/-- Step 2 of CreateComponentProps for one item of the start tag (sec-createcomponentprops). -/
def itemEntry (I : Host P) : AttrItem → M P (List (Entry P))
  | .attribute a =>
    if isCustom a.name then M.pure []
    else M.bind (defer (attrOnce I a.value) (attrVal I a.value)) (fun g => M.pure [.prop (keyOf a.name) ⟨g, none⟩])
  | .spread e _ => M.bind (defer (I.once e) (I.ev e)) (fun o => M.pure [.spread o])
  | .attach e _ => M.bind (defer (I.once e) (I.ev e)) (fun g => M.pure [.prop (.sym (I.att e)) ⟨g, none⟩])
  | .directive _ => M.pure []

/-- Step 2 of CreateComponentProps, in source order (sec-component-props-layers). -/
def itemEntries (I : Host P) : List AttrItem → M P (List (Entry P))
  | [] => M.pure []
  | a :: as => M.bind (itemEntry I a) (fun x => M.bind (itemEntries I as) (fun y => M.pure (x ++ y)))

/-- The expression of a `bind:` directive: its value, or the identifier of the shorthand
  (sec-bind-directive-syntax). -/
def bindExpr (d : Directive) : Js :=
  match d.value.bind AttrValue.singleExpression? with
  | some e => e
  | none => ⟨.expression, d.nameSpan, d.name⟩

/-- Whether an item is a `bind:` directive that passes a prop (step 2.d of sec-createcomponentprops). -/
def bindEntry (I : Host P) : AttrItem → Option (Entry P)
  | .directive d => if d.kind = .bind ∧ d.name ≠ "this" then
      some (.prop (keyOf d.name) ⟨I.bget (bindExpr d), some (I.bset (bindExpr d))⟩) else none
  | _ => none

/-- CreateComponentProps (sec-createcomponentprops): the attributes, spread attributes and attach tags
  in source order (step 2), then the bindings (step 3), then the definitions `content` that the
  snippet blocks and the content of the element give (steps 4 and 5, package 15-components-05). -/
def createProps (I : Host P) (items : List AttrItem) (content : List (Entry P)) : M P (List (Entry P)) :=
  M.bind (itemEntries I items) (fun L => M.pure (L ++ items.filterMap (bindEntry I) ++ content))

/-- The props object, with the interface of `CreateRestProps` (`PropsObj`) (sec-component-props-layers). -/
def objOf (E : Env P) (L : List (Entry P)) : PropsObj P := ⟨propsGet E L, propsHas E L, propsKeys E L⟩

/-! ### Custom properties -/

/-- The custom property attributes of an element, in source order (step 2.a of sec-createcomponentprops,
  sec-component-custom-properties). -/
def customAttrs (items : List AttrItem) : List Attribute :=
  items.filterMap (fun i => match i with
    | .attribute a => if isCustom a.name then some a else none
    | _ => none)

/-- The declarations of the wrapper element (sec-component-custom-properties-client): for each custom
  property attribute, in order, its name and its value as a String, unless the value is null,
  undefined or the empty String. -/
def wrapperDecls (I : Host P) : List Attribute → M P (List (String × String))
  | [] => M.pure []
  | a :: as => M.bind (attrVal I a.value) (fun v =>
      M.bind (if I.nullish v then M.pure "" else I.toStr v) (fun s =>
        M.bind (wrapperDecls I as) (fun r => M.pure (if s = "" then r else (a.name, s) :: r))))

/-! ### mount -/

/-- The props object of the root instance (step 1 of sec-mount, component.mount.props): the value of the
  `props` option itself, or a new empty object. -/
def mountObj (props : Option (XJ P)) : M P (XJ P) :=
  match props with
  | some v => M.pure v
  | none => allocObj (.ord false [] 0)

/-- The internal methods of an object used as a props object (sec-mount). -/
def objProps (E : Env P) (v : XJ P) : PropsObj P := ⟨vGet E v, vHas E v, vKeys E v⟩

/-! ### The instance -/

/-- The access of a runes mode child to its props object through `let { ... } = $props()` without a rest
  property: Get and Set of the props that the pattern declares, and nothing else (sec-props-runtime). -/
structure Access (P : Type) where
  get : PKey → M P (XJ P)
  set : PKey → XJ P → M P Bool

/-- The access that the declared names give (sec-props-runtime). A name that the pattern does not declare
  is no binding of the child, so there is no operation for it. -/
def access (E : Env P) (declared : List PKey) (L : List (Entry P)) : Access P where
  get k := if k ∈ declared then propsGet E L k else M.throw .typeError
  set k v := if k ∈ declared then propsSet E L k v else M.throw .typeError

/-- A runes mode child (sec-instantiatecomponent): the props that its `$props()` pattern declares, and its
  instance script with its effects, which sees the props object through `Access` and gives the
  instance exports. -/
structure Child (P : Type) where
  declared : List PKey
  script : Access P → M P (List (PKey × XJ P))

/-- InstantiateComponentElement for a static component element (steps 1 and 2 of
  sec-instantiatecomponentelement), with the exports that the script gives. -/
def instantiate (E : Env P) (I : Host P) (C : Child P) (items : List AttrItem) (content : List (Entry P)) :
    M P (List (PKey × XJ P)) :=
  M.bind (createProps I items content) (fun L => C.script (access E C.declared L))

end SvelteReactivity.Pkg15Components04
