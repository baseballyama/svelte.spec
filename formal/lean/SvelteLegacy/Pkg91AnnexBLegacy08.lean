/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-08): the declaration forms of props
  (sec-legacy-props-declarations), the exports of a component and their bindings, the objects
  `$$props` and `$$restProps` (sec-legacy-dollar-props), and accessors (sec-legacy-accessors).

  A program (`Prog`) is a legacy parent with state bindings and one child component, whose instance
  script is a list of declarations (`Item`). The classification `declaredProps` and `exportsOf` is
  computed from the script, and everything else from the classification: which property of the props
  object a prop reads, which keys `$$restProps` leaves out, which properties the instance exports
  object has, and which bindings of the parent receive an export.

  The props object is computed from the attributes of the component element by CreateComponentProps
  (sec-createcomponentprops, `Prog.propsObject`). A prop is created by CreateLegacyProp
  (`createLegacyProp` and `propGet` of SvelteLegacy.Props); the two views are the `ViewState` of
  SvelteLegacy.Props with the exclusions of the component. A flush runs the readers (template
  expressions and reactive statements, which log the values that they read) for which something that
  they read has changed since their last run.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Props

namespace SvelteLegacy.Pkg91AnnexBLegacy08

open SvelteCore

/-! ## Values -/

mutual
/-- The values of the model: primitive values, functions and classes (by name; also the snippets and
    maps that represent content and listeners), objects and arrays. Values are immutable: the
    mutation of an object that is a prop is modelled in SvelteLegacy.Pkg91AnnexBLegacy07. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | fn (name : String)
  | obj (fs : Fields)
  | arr (xs : Vals)
deriving Repr, DecidableEq
/-- The own enumerable properties of an object, in order. -/
inductive Fields where
  | nil
  | cons (k : String) (v : Val) (fs : Fields)
deriving Repr, DecidableEq
/-- The elements of an array. -/
inductive Vals where
  | nil
  | cons (v : Val) (xs : Vals)
deriving Repr, DecidableEq
end

instance : Inhabited Val := ⟨.undef⟩

def Fields.toList : Fields → List (String × Val)
  | .nil => []
  | .cons k v fs => (k, v) :: fs.toList

def Fields.ofList : List (String × Val) → Fields
  | [] => .nil
  | (k, v) :: l => .cons k v (ofList l)

def Vals.toList : Vals → List Val
  | .nil => []
  | .cons v xs => v :: xs.toList

def Vals.ofList : List Val → Vals
  | [] => .nil
  | v :: l => .cons v (ofList l)

/-- ECMA-262 Type of a value. -/
def valTypeOf : Val → JsType
  | .undef => .undefined
  | .null => .null
  | .bool _ => .boolean
  | .num _ => .number
  | .str _ => .string
  | _ => .object

/-- The runtime oracle of the values of the model. CreateLegacyProp and the views
    (SvelteLegacy.Props) use only `undefined` and `typeOf`; every operation that would run JavaScript
    throws. -/
def O : JsOracle Val Unit where
  undefined := .undef
  null := .null
  ofBool := .bool
  ofString := .str
  ofNat n := .num n
  ofHost _ := .undef
  toHost? _ := none
  intrinsic _ := .undef
  typeOf := valTypeOf
  toBoolean v := decide (v ≠ .undef)
  isStrictlyEqual a b := decide (a = b)
  sameValue a b := decide (a = b)
  sameValueZero a b := decide (a = b)
  isCallable _ _ := false
  isArray _ _ := false
  evaluate _ _ := throwThe Val .undef
  execute _ _ := throwThe Val .undef
  instantiate _ _ := throwThe Val .undef
  bindPattern _ _ _ := throwThe Val .undef
  bindParameters _ _ _ := throwThe Val .undef
  call _ _ _ _ := throwThe Val .undef
  get _ _ _ := throwThe Val .undef
  set _ _ _ _ := throwThe Val .undef
  toStr _ _ := throwThe Val .undef
  listFromArrayLike _ _ := throwThe Val .undef
  ownEntries _ _ := throwThe Val .undef

theorem isUndefined_iff (v : Val) : isUndefined O v = true ↔ v = .undef := by
  cases v <;> simp [isUndefined, O, valTypeOf]

theorem isUndefined_false (v : Val) : isUndefined O v = false ↔ v ≠ .undef := by
  cases v <;> simp [isUndefined, O, valTypeOf]

/-- The own enumerable string-keyed properties of a value (ECMA-262 EnumerableOwnProperties); none for
    a primitive value. -/
def Val.entries : Val → List (String × Val)
  | .obj fs => fs.toList
  | .arr xs => xs.toList.zipIdx.map fun p => (toString p.2, p.1)
  | _ => []

/-- The value of the own property `k`, or undefined. -/
def Val.field (v : Val) (k : String) : Val := (v.entries.lookup k).getD .undef

/-! ## JSON

  A value is `null` (undefined), a Boolean, a number, a string, `{"arr": [...]}`, `{"obj": [[k, v], ...]}`,
  `{"fn": name}` or `"null"` in `{"lit": "null"}`; a pattern is a string (an identifier), `{"dflt": [p, v]}`,
  `{"obj": [[k, p], ...], "rest": x}` or `{"arr": [p or null, ...], "rest": x}`. The readers stop at the
  depth `jsonDepth`. -/

def jsonDepth : Nat := 64

mutual
def Val.toJson : Val → Lean.Json
  | .undef => .null
  | .null => Lean.Json.mkObj [("lit", "null")]
  | .bool b => .bool b
  | .num n => Lean.toJson n
  | .str s => .str s
  | .fn n => Lean.Json.mkObj [("fn", n)]
  | .obj fs => Lean.Json.mkObj [("obj", .arr fs.toJson.toArray)]
  | .arr xs => Lean.Json.mkObj [("arr", .arr xs.toJson.toArray)]
def Fields.toJson : Fields → List Lean.Json
  | .nil => []
  | .cons k v fs => .arr #[.str k, v.toJson] :: fs.toJson
def Vals.toJson : Vals → List Lean.Json
  | .nil => []
  | .cons v xs => v.toJson :: xs.toJson
end

instance : Lean.ToJson Val := ⟨Val.toJson⟩

/-- A list of pairs `[key, item]`. -/
def pairsOf {α : Type} (f : Lean.Json → Except String α) (j : Lean.Json) : Except String (List (String × α)) := do
  (← j.getArr?).toList.mapM fun p => do pure (← (← p.getArrVal? 0).getStr?, ← f (← p.getArrVal? 1))

def Val.read : Nat → Lean.Json → Except String Val
  | 0, _ => throw "value too deep"
  | _ + 1, .null => pure .undef
  | _ + 1, .bool b => pure (.bool b)
  | _ + 1, .str s => pure (.str s)
  | _ + 1, .num n => do pure (.num (← (Lean.Json.num n).getInt?))
  | n + 1, j =>
    match j.getObjVal? "obj", j.getObjVal? "arr", j.getObjVal? "fn" with
    | .ok l, _, _ => do pure (.obj (.ofList (← pairsOf (Val.read n) l)))
    | _, .ok l, _ => do pure (.arr (.ofList (← (← l.getArr?).toList.mapM (Val.read n))))
    | _, _, .ok f => do pure (.fn (← f.getStr?))
    | _, _, _ => pure .null

instance : Lean.FromJson Val := ⟨Val.read jsonDepth⟩

/-! ## Binding patterns (ECMA-262 BindingPattern) -/

mutual
/-- A binding pattern: an identifier, a pattern with an initializer (`p = v`), an object pattern with
    an optional rest identifier, an array pattern with holes and an optional rest identifier. The
    values of initializers and the property keys are constants. -/
inductive Pat where
  | id (x : String)
  | dflt (p : Pat) (v : Val)
  | obj (ps : PatFields) (rest : Option String)
  | arr (ps : PatElems) (rest : Option String)
deriving Repr
inductive PatFields where
  | nil
  | cons (key : String) (p : Pat) (ps : PatFields)
deriving Repr
inductive PatElems where
  | nil
  | hole (ps : PatElems)
  | cons (p : Pat) (ps : PatElems)
deriving Repr
end

def PatFields.ofList : List (String × Pat) → PatFields
  | [] => .nil
  | (k, p) :: l => .cons k p (ofList l)

def PatElems.ofList : List (Option Pat) → PatElems
  | [] => .nil
  | none :: l => .hole (ofList l)
  | some p :: l => .cons p (ofList l)

def Pat.read : Nat → Lean.Json → Except String Pat
  | 0, _ => throw "pattern too deep"
  | _ + 1, .str s => pure (.id s)
  | n + 1, j => do
    let rest := (j.getObjValAs? String "rest").toOption
    match j.getObjVal? "obj", j.getObjVal? "arr", j.getObjVal? "dflt" with
    | .ok l, _, _ => pure (.obj (.ofList (← pairsOf (Pat.read n) l)) rest)
    | _, .ok l, _ => pure (.arr (.ofList (← (← l.getArr?).toList.mapM fun e =>
        if e.isNull then pure none else some <$> Pat.read n e)) rest)
    | _, _, .ok d => pure (.dflt (← Pat.read n (← d.getArrVal? 0)) (← Lean.fromJson? (← d.getArrVal? 1)))
    | _, _, _ => throw "bad pattern"

instance : Lean.FromJson Pat := ⟨Pat.read jsonDepth⟩

mutual
/-- ECMA-262 BoundNames: the identifiers of the pattern (its leaves, sec-legacy-props-declarations
    step 1), in order. -/
def Pat.names : Pat → List String
  | .id x => [x]
  | .dflt p _ => p.names
  | .obj ps r => ps.names ++ r.toList
  | .arr ps r => ps.names ++ r.toList
def PatFields.names : PatFields → List String
  | .nil => []
  | .cons _ p ps => p.names ++ ps.names
def PatElems.names : PatElems → List String
  | .nil => []
  | .hole ps => ps.names
  | .cons p ps => p.names ++ ps.names
end

def PatFields.keys : PatFields → List String
  | .nil => []
  | .cons k _ ps => k :: ps.keys

/-- The fields of an object pattern. -/
def PatFields.toList : PatFields → List (String × Pat)
  | .nil => []
  | .cons k p ps => (k, p) :: ps.toList

/-- The elements of an array pattern (`none` for a hole). -/
def PatElems.toList : PatElems → List (Option Pat)
  | .nil => []
  | .hole ps => none :: ps.toList
  | .cons p ps => some p :: ps.toList

def PatElems.length : PatElems → Nat
  | .nil => 0
  | .hole ps => ps.length + 1
  | .cons _ ps => ps.length + 1

mutual
/-- ECMA-262 BindingInitialization of a pattern with a value: the value of each identifier. `none` if
    it throws (an object pattern with undefined or null, an array pattern with a value that is not
    an array; other iterables are not modelled). -/
def Pat.bind : Pat → Val → Option (List (String × Val))
  | .id x, v => some [(x, v)]
  | .dflt p d, v => p.bind (if v = .undef then d else v)
  | .obj ps r, v =>
    if v = .undef ∨ v = .null then none
    else (ps.bind v).map (· ++ r.toList.map fun x =>
      (x, .obj (.ofList (v.entries.filter fun e => !ps.keys.contains e.1))))
  | .arr ps r, v => match v with
    | .arr xs => (ps.bind xs.toList).map (· ++ r.toList.map fun x =>
        (x, .arr (.ofList (xs.toList.drop ps.length))))
    | _ => none
def PatFields.bind : PatFields → Val → Option (List (String × Val))
  | .nil, _ => some []
  | .cons k p ps, v => match p.bind (v.field k), ps.bind v with
    | some a, some b => some (a ++ b)
    | _, _ => none
def PatElems.bind : PatElems → List Val → Option (List (String × Val))
  | .nil, _ => some []
  | .hole ps, vs => ps.bind vs.tail
  | .cons p ps, vs => match p.bind (vs.headD .undef), ps.bind vs.tail with
    | some a, some b => some (a ++ b)
    | _, _ => none
end

/-! ## The instance script -/

/-- A declaration of the instance script, as far as props and exports need it
    (sec-legacy-props-declarations). Initializers are constants.

    * `vars kind exported ds`: a `var`, `let` or `const` declaration, after `export` or not;
    * `func`, `cls`: a function or class declaration, after `export` or not;
    * `imp x v`: an import of the binding `x`, whose value is `v`;
    * `specs l`: `export { local as name, ... }` without a `from` clause;
    * `reexport l`: `export { a as b } from '...'`;
    * `propsRune l`: `let { name: local = fallback, ... } = $props()`, in runes mode. -/
inductive Item where
  | vars (kind : VarKind) (exported : Bool) (ds : List (Pat × Option Val))
  | func (name : String) (exported : Bool)
  | cls (name : String) (exported : Bool)
  | imp (name : String) (v : Val)
  | specs (l : List (String × String))
  | reexport (l : List (String × String))
  | propsRune (l : List (String × String × Option Val))
deriving Repr, Lean.FromJson

/-- How a binding of the instance scope is declared. -/
inductive DeclKind where
  | variable (k : VarKind)
  | function
  | class
  | import
  | rune
deriving Repr, DecidableEq

/-- A binding of the instance scope: its name, how it is declared, and the value that its declaration
    gives it; `none` for a variable declared without an initializer. -/
structure Binding where
  name : String
  kind : DeclKind
  init : Option Val
deriving Repr, DecidableEq

/-- The value that a declarator gives to the identifier `x` of its pattern (undefined if
    BindingInitialization throws; `Item.ok` excludes that case). -/
def declValue (p : Pat) (v : Val) (x : String) : Val := (((p.bind v).getD []).lookup x).getD .undef

/-- The initializer that a declarator gives to the identifier `x` of its pattern: none if the
    declarator has none. -/
def declInit (d : Pat × Option Val) (x : String) : Option Val := d.2.map fun v => declValue d.1 v x

/-- The bindings that an item declares. -/
def Item.bindings : Item → List Binding
  | .vars k _ ds => ds.flatMap fun d => d.1.names.map fun x => ⟨x, .variable k, declInit d x⟩
  | .func x _ => [⟨x, .function, some (.fn x)⟩]
  | .cls x _ => [⟨x, .class, some (.fn x)⟩]
  | .imp x v => [⟨x, .import, some v⟩]
  | .specs _ => []
  | .reexport _ => []
  | .propsRune l => l.map fun p => ⟨p.2.1, .rune, p.2.2⟩

abbrev Script := List Item

/-- The bindings of the instance scope. -/
def bindingsOf (s : Script) : List Binding := s.flatMap Item.bindings

/-- The declaration of a name. -/
def lookupBinding (s : Script) (x : String) : Option Binding := (bindingsOf s).find? (·.name == x)

/-- Whether the local binding of a specifier is declared by a `let` or `var` variable declaration
    (sec-legacy-props-declarations step 2). -/
def isLetVar (s : Script) (x : String) : Bool :=
  (bindingsOf s).any fun b => b.name == x && (b.kind == .variable .let_ || b.kind == .variable .var_)

/-- The initializer of the declaration of `x`. -/
def fallbackOf (s : Script) (x : String) : Option Val := (lookupBinding s x).bind (·.init)

/-- A declared prop: the local binding and the prop name. -/
structure PropDecl where
  localName : String
  prop : String
deriving Repr, DecidableEq

/-- The declared props of a legacy component, from one item (sec-legacy-props-declarations steps 1
    and 2). -/
def Item.props (s : Script) : Item → List PropDecl
  | .vars k true ds => if k = .const_ then [] else ds.flatMap fun d => d.1.names.map fun x => ⟨x, x⟩
  | .specs l => (l.filter fun p => isLetVar s p.1).map fun p => ⟨p.1, p.2⟩
  | _ => []

/-- The exports of a legacy component, from one item, as pairs of the local binding and the exported
    name (sec-legacy-props-declarations step 3). -/
def Item.exports (s : Script) : Item → List (String × String)
  | .vars .const_ true ds => ds.flatMap fun d => d.1.names.map fun x => (x, x)
  | .func x true => [(x, x)]
  | .cls x true => [(x, x)]
  | .specs l => l.filter fun p => !isLetVar s p.1
  | _ => []

/-- The declared props in runes mode: those of `$props()` (sec-props-rune). -/
def Item.runesProps : Item → List PropDecl
  | .propsRune l => l.map fun p => ⟨p.2.1, p.1⟩
  | _ => []

/-- The exports in runes mode (InstanceExports, sec-instanceexports): every specifier is an export
    (legacy.props.runes-invalid). -/
def Item.runesExports : Item → List (String × String)
  | .vars .const_ true ds => ds.flatMap fun d => d.1.names.map fun x => (x, x)
  | .func x true => [(x, x)]
  | .cls x true => [(x, x)]
  | .specs l => l
  | _ => []

/-! ## Components and programs -/

/-- What a reader of the child reads: a binding of the script by its local name; a property of a view,
    the list of the own keys of a view, and whether a view has a key. `rest` is false for `$$props` and
    true for `$$restProps`. -/
inductive Read where
  | name (x : String)
  | view (rest : Bool) (k : String)
  | keys (rest : Bool)
  | has (rest : Bool) (k : String)
deriving Repr, DecidableEq, Lean.FromJson

/-- A reader: a template expression (`tmpl`) or a reactive statement that logs what it reads. -/
structure Reader where
  tmpl : Bool
  reads : List Read
deriving Repr, Lean.FromJson

/-- The value that an assignment computes from the old value of its target: `= v`, `+= n` (or an update
    expression), `= target ?? v`. -/
inductive Upd where
  | const (v : Val)
  | plus (n : Int)
  | orElse (v : Val)
deriving Repr, Lean.FromJson

def Upd.eval : Upd → Val → Val
  | .const v, _ => v
  | .plus n, .num m => .num (m + n)
  | .plus _, v => v
  | .orElse d, v => if v = .undef ∨ v = .null then d else v

/-- A reactive statement that assigns the property `k` of a view: `$: $$restProps.k = ...`. -/
structure Writer where
  rest : Bool
  k : String
  u : Upd
deriving Repr, Lean.FromJson

/-- The child component: its mode; whether it is a custom element component; whether the compile option
    `compatibility.componentApi` is 4; the `accessors` compile option and the `accessors` attribute of
    `svelte:options`; its instance script; at most one reactive statement that writes a view, before the
    readers; the readers, in tree order. -/
structure Comp where
  runes : Bool
  custom : Bool := false
  api4 : Bool := false
  option : Bool
  attr : Option Bool
  script : Script
  writer : Option Writer
  readers : List Reader
deriving Repr, Lean.FromJson

/-- A value of an attribute: a constant, or a state binding of the parent. -/
inductive Src where
  | lit (v : Val)
  | var (x : Nat)
deriving Repr, DecidableEq, Lean.FromJson

def Src.val (vars : Nat → Val) : Src → Val
  | .lit v => v
  | .var x => vars x

/-- An attribute of the component element: `k={src}`, `{...src}`, `bind:k={x}`, or `on:event`. -/
inductive Attr where
  | attr (k : String) (src : Src)
  | spread (src : Src)
  | bind (k : String) (x : Nat)
  | on (event : String)
deriving Repr, DecidableEq, Lean.FromJson

/-- The name of a `bind:` directive. -/
def Attr.boundKey : Attr → Option String
  | .bind k _ => some k
  | _ => none

/-- A program: the child, the attributes of the component element, whether the element has content for
    the default slot, the initial values of the bindings of the parent, and the bindings that the
    template of the parent reads after the child. -/
structure Prog where
  comp : Comp
  attrs : List Attr
  content : Bool
  env : Nat → Val
  watch : List Nat

/-- The implementation-reserved keys and `children` (sec-legacy-dollar-props, sec-props-conventions),
    as svelte 5.59.2 names them. -/
def reserved : List String := ["children", "$$slots", "$$events", "$$legacy"]

/-- The definition of `k` with value `v` added to the properties `l` (sec-createcomponentprops): the
    key keeps the position of its first occurrence, and the last value wins (component.props.order). -/
def put : List (String × Val) → String → Val → List (String × Val)
  | [], k, v => [(k, v)]
  | (k', v') :: l, k, v => if k' = k then (k, v) :: l else (k', v') :: put l k v

def putAll (l : List (String × Val)) (es : List (String × Val)) : List (String × Val) :=
  es.foldl (fun l e => put l e.1 e.2) l

namespace Prog
variable (P : Prog)

/-- The declared props of the child. -/
def props : List PropDecl :=
  if P.comp.runes then P.comp.script.flatMap Item.runesProps
  else P.comp.script.flatMap (Item.props P.comp.script)

/-- The exports of the child: pairs of a local binding and an exported name. -/
def exports : List (String × String) :=
  if P.comp.runes then P.comp.script.flatMap Item.runesExports
  else P.comp.script.flatMap (Item.exports P.comp.script)

/-- The prop name of a local binding that is a declared prop. -/
def propOf (x : String) : Option String := (P.props.find? (·.localName == x)).map (·.prop)

/-- Whether the child has accessors (sec-legacy-accessors): a custom element component always, and any
    component with `compatibility.componentApi: 4`; another component in legacy mode by the attribute, or
    by the compile option without the attribute. -/
def hasAccessors : Bool := P.comp.custom || P.comp.api4 || (!P.comp.runes && P.comp.attr.getD P.comp.option)

/-- Steps 2.b and 2.c of CreateComponentProps: what an attribute or a spread attribute adds. -/
def attrEntries (vars : Nat → Val) : Attr → List (String × Val)
  | .attr k src => [(k, src.val vars)]
  | .spread src => (src.val vars).entries
  | _ => []

/-- Step 3 of CreateComponentProps: what a `bind:` directive adds. -/
def bindEntries (vars : Nat → Val) : Attr → List (String × Val)
  | .bind k x => [(k, vars x)]
  | _ => []

/-- The properties that represent the content, the listeners and the bindings of the element. -/
def reservedEntries : List (String × Val) :=
  (if P.content then [("children", .fn "content"), ("$$slots", .fn "slots")] else []) ++
    (if P.attrs.any fun | .on _ => true | _ => false then [("$$events", .fn "events")] else []) ++
    (if P.attrs.any fun | .bind _ _ => true | _ => false then [("$$legacy", .bool true)] else [])

/-- The props object of the element (sec-createcomponentprops), as the list of its own properties with
    their current values. -/
def propsObject (vars : Nat → Val) : List (String × Val) :=
  putAll [] (P.attrs.flatMap (attrEntries vars) ++ P.attrs.flatMap (bindEntries vars) ++ P.reservedEntries)

/-- The own keys of the props object. -/
def propKeys (vars : Nat → Val) : List String := (P.propsObject vars).map (·.1)

/-- Get(props, k). -/
def passed (vars : Nat → Val) (k : String) : Val := ((P.propsObject vars).lookup k).getD .undef

/-- The binding of the parent that the setter of the props object for `k` writes: the element has
    `bind:k={x}`. -/
def setterOf (k : String) : Option Nat :=
  P.attrs.findSome? fun | .bind k' x => if k' = k then some x else none | _ => none

/-- The keys that a view leaves out (sec-legacy-dollar-props): the reserved ones, and for `$$restProps`
    also the prop names of the declared props and the exported names. -/
def excluded (rest : Bool) (k : String) : Bool :=
  reserved.contains k ||
    (rest && ((P.props.map (·.prop)).contains k || (P.exports.map (·.2)).contains k))

end Prog

/-! ## States -/

/-- A declared prop: `fallbackValue` of CreateLegacyProp, and the value that the component assigned
    since the parent passed its last value, for a prop that is not bound. -/
structure PropSt where
  fb : Val
  over : Option Val

/-- A view: its overrides and deleted keys, and the number of its invalidations. -/
structure VSt where
  st : ViewState Val
  ver : Nat

/-- What a reader depends on when it reads a prop or an export (its value), or anything of a view (the
    number of invalidations of the view: a view is reactive as a whole). -/
inductive Dep where
  | v (v : Val)
  | ver (n : Nat)
deriving DecidableEq

/-- A child instance: the props by local name, the views, the version of the view that the writing
    statement saw last, and, for each reader that has run, the dependency and the value of every
    expression at its last run. -/
structure Inst where
  props : String → PropSt
  views : Bool → VSt
  wlast : Option Nat
  last : Nat → Option (Read → Dep × Val)

/-- The events: a run of reader `i` of the child or of the reader of binding `x` of the parent, with the
    values that it logs, and the values that an event handler logs. -/
inductive Ev where
  | run (i : Nat) (vs : List Val)
  | prun (x : Nat) (v : Val)
  | out (vs : List Val)
deriving Repr, Lean.ToJson

/-- The state: the bindings of the parent, the child instance (none after it is destroyed), the
    values that the template of the parent shows, and the log. -/
structure St where
  vars : Nat → Val
  inst : Option Inst
  plast : Nat → Option Val
  log : List Ev

section
variable (P : Prog)

/-- Step 4 of CreateLegacyProp and the local assignment: the value of the prop with the local name `x`
    and the prop name `n`. -/
def propVal (vars : Nat → Val) (i : Inst) (x n : String) : Val :=
  let p := i.props x
  match p.over with
  | some v => v
  | none => (propGet O p.fb (P.passed vars n)).1

/-- The value of a binding of the script that is not a prop: the one that its declaration gives it. -/
def declared (x : String) : Val := (fallbackOf P.comp.script x).getD .undef

/-- The value that the component reads from its binding `x`. -/
def nameVal (vars : Nat → Val) (i : Inst) (x : String) : Val :=
  match P.propOf x with
  | some n => propVal P vars i x n
  | none => declared P x

/-- The own keys of a view. -/
def vkeys (vars : Nat → Val) (i : Inst) (rest : Bool) : List String :=
  viewKeys (P.excluded rest) (P.propKeys vars) (i.views rest).st

/-- Reading the property `k` of a view. -/
def vget (vars : Nat → Val) (i : Inst) (rest : Bool) (k : String) : Val :=
  if P.excluded rest k then .undef else viewGet O (P.passed vars) (i.views rest).st k

/-- The value of an expression of a reader. -/
def readVal (vars : Nat → Val) (i : Inst) : Read → Val
  | .name x => nameVal P vars i x
  | .view r k => vget P vars i r k
  | .keys r => .arr (.ofList ((vkeys P vars i r).map .str))
  | .has r k => .bool ((vkeys P vars i r).contains k)

/-- What the expression depends on. -/
def readDep (vars : Nat → Val) (i : Inst) : Read → Dep
  | .name x => .v (nameVal P vars i x)
  | .view r _ | .keys r | .has r _ => .ver (i.views r).ver

/-! ## Changes of the bindings of the parent -/

/-- The keys whose definition in the props object differs between two states of the parent. -/
def changedKeys (old new : Nat → Val) : List String :=
  (P.propKeys old ++ P.propKeys new).filter fun k =>
    (P.propsObject old).lookup k ≠ (P.propsObject new).lookup k

/-- The parent passes new values: a local assignment ends for every prop with a new value
    (legacy.props.local-assignment). A view that contains a key with a new value, or whose keys have
    another order, is invalidated, and the overrides of these keys end (`viewStep`, legacy.props.dollar-props-write). -/
def deliver (old new : Nat → Val) (i : Inst) : Inst :=
  { i with
    props := fun x =>
      let p := i.props x
      match P.propOf x with
      | some n => if P.passed old n = P.passed new n then p else { p with over := none }
      | none => p
    views := fun r =>
      let v := i.views r
      let ks := (changedKeys P old new).filter fun k => !P.excluded r k && !v.st.deleted.contains k
      if ks = [] ∧ viewKeys (P.excluded r) (P.propKeys old) v.st = viewKeys (P.excluded r) (P.propKeys new) v.st
      then v
      else ⟨ks.foldl (fun s k => (viewStep (P.passed new, s) (.parent k (P.passed new k))).2) v.st, v.ver + 1⟩ }

def upd {α : Type} (f : Nat → α) (x : Nat) (v : α) : Nat → α := fun y => if y = x then v else f y

/-- An assignment to the binding `x` of the parent. -/
def setVar (st : St) (x : Nat) (v : Val) : St :=
  let vars := upd st.vars x v
  { st with vars := vars, inst := st.inst.map (deliver P st.vars vars) }

/-! ## Writes of the child -/

/-- An assignment to the prop with the local name `x` and the prop name `n`: the setter of the props
    object if the parent bound the prop (legacy.props.bind), otherwise a local value. -/
def assignProp (st : St) (x n : String) (v : Val) : St :=
  match P.setterOf n with
  | some y => setVar P st y v
  | none => { st with inst := st.inst.map fun i =>
      { i with props := fun z => if z = x then { i.props z with over := some v } else i.props z } }

def setView (i : Inst) (rest : Bool) (v : VSt) : Inst :=
  { i with views := fun r => if r = rest then v else i.views r }

/-- An assignment to the property `k` of a view (legacy.props.dollar-props-write): a local override in
    that view, which is invalidated. -/
def viewSet (vars : Nat → Val) (i : Inst) (rest : Bool) (k : String) (u : Upd) : Inst :=
  let v := i.views rest
  setView i rest ⟨(viewStep (P.passed vars, v.st) (.write k (u.eval (vget P vars i rest k)))).2, v.ver + 1⟩

/-- `delete view.k` (legacy.props.rest-props-delete): nothing for a key that the view leaves out or that
    has been deleted; otherwise the key is deleted and the view is invalidated. -/
def viewDelete (vars : Nat → Val) (i : Inst) (rest : Bool) (k : String) : Inst :=
  let v := i.views rest
  if P.excluded rest k || v.st.deleted.contains k then i
  else setView i rest ⟨(viewStep (P.passed vars, v.st) (.delete k)).2, v.ver + 1⟩

/-! ## Flushes -/

/-- The reactive statement that writes a view runs if the view was invalidated since its last run; its
    own assignment does not make it run again. -/
def runWriter (vars : Nat → Val) (i : Inst) : Inst :=
  match P.comp.writer with
  | none => i
  | some w =>
    if i.wlast = some (i.views w.rest).ver then i
    else
      let i' := viewSet P vars i w.rest w.k w.u
      { i' with wlast := some (i'.views w.rest).ver }

/-- Whether a reader must run: it has not run yet, or something that it reads has changed. -/
def stale (vars : Nat → Val) (i : Inst) (n : Nat) (r : Reader) : Bool :=
  match i.last n with
  | none => true
  | some f => r.reads.any fun rd => (f rd).1 ≠ readDep P vars i rd

/-- A step of a flush: reader `n` runs if it must. -/
def visit (vars : Nat → Val) (s : Inst × List Ev) (e : Reader × Nat) : Inst × List Ev :=
  if stale P vars s.1 e.2 e.1 then
    ({ s.1 with last := upd s.1.last e.2 (some fun rd => (readDep P vars s.1 rd, readVal P vars s.1 rd)) },
      s.2 ++ [.run e.2 (e.1.reads.map (readVal P vars s.1))])
  else s

/-- Step 5 of CreateLegacyProp: at the end of a flush a prop whose passed value is not undefined loses
    its default value. In runes mode the default value stays (sec-props-rune). -/
def clearFallbacks (vars : Nat → Val) (i : Inst) : Inst :=
  { i with props := fun x =>
      let p := i.props x
      match P.propOf x with
      | some n => if !P.comp.runes && !isUndefined O (P.passed vars n) then { p with fb := .undef } else p
      | none => p }

/-- The readers of the child, with their numbers. -/
def readers : List (Reader × Nat) := P.comp.readers.zipIdx

/-- A flush of the child: the writing statement, the readers in tree order, step 5 of
    CreateLegacyProp. -/
def flushInst (vars : Nat → Val) (i : Inst) : Inst × List Ev :=
  let r := (readers P).foldl (visit P vars) (runWriter P vars i, [])
  (clearFallbacks P vars r.1, r.2)

/-- The reader of binding `x` in the template of the parent, after the child. -/
def visitParent (st : St) (x : Nat) : St :=
  if st.plast x = some (st.vars x) then st
  else { st with plast := upd st.plast x (some (st.vars x)), log := st.log ++ [.prun x (st.vars x)] }

/-- A flush (sec-flush). -/
def flush (st : St) : St :=
  let st := match st.inst with
    | none => st
    | some i => let r := flushInst P st.vars i; { st with inst := some r.1, log := st.log ++ r.2 }
  P.watch.foldl visitParent st

/-! ## Creation and destruction of the child -/

/-- The creation of one declared prop: CreateLegacyProp (`createLegacyProp`), which may write the
    default value to the binding of the parent. In runes mode the default value is kept. -/
def createProp (s : (Nat → Val) × (String → PropSt)) (d : PropDecl) : (Nat → Val) × (String → PropSt) :=
  let fb := fallbackOf P.comp.script d.localName
  let r := createLegacyProp O (P.passed s.1 d.prop) fb (P.setterOf d.prop).isSome
  let vars := match P.setterOf d.prop with
    | some x => r.setterCalls.foldl (fun f w => upd f x w) s.1
    | none => s.1
  let fbv := if P.comp.runes then fb.getD .undef else r.fallbackValue
  (vars, fun y => if y = d.localName then ⟨fbv, none⟩ else s.2 y)

/-- The bindings of the parent that `bind:` directives for exports write, with the local binding of the
    export (legacy.props.exports-bind). -/
def exportBinds : List (String × Nat) :=
  if P.comp.runes then []
  else P.exports.filterMap fun e => (P.setterOf e.2).map fun x => (e.1, x)

/-- The state of a new instance after its script and before its readers have run. -/
def newInst (vars : Nat → Val) : (Nat → Val) × Inst :=
  let r := P.props.foldl (createProp P) (vars, fun _ => ⟨.undef, none⟩)
  (r.1, { props := r.2, views := fun _ => ⟨⟨[], []⟩, 0⟩, wlast := none, last := fun _ => none })

/-- The creation of the child: its props, the first run of its statements and template expressions, and
    then the assignment of its exports to the bindings of the parent. -/
def create (st : St) : St :=
  let r := newInst P st.vars
  let q := (readers P).foldl (visit P r.1) (runWriter P r.1 r.2, [])
  (exportBinds P).foldl (fun s e => setVar P s e.2 (nameVal P r.1 r.2 e.1))
    { st with vars := r.1, inst := some q.1, log := st.log ++ q.2 }

/-- The destruction of the child: null is assigned to every binding of the parent that received an export
    (legacy.props.exports-bind.destroy). -/
def destroy (st : St) : St :=
  (exportBinds P).foldl (fun s e => setVar P s e.2 .null) { st with inst := none }

/-! ## The instance exports object -/

/-- A property of the instance exports object: an export, which reads the local binding, or an accessor
    of a declared prop. -/
inductive Field where
  | exp (x : String)
  | acc (x n : String)
deriving DecidableEq, Repr

/-- The instance exports object (sec-component-instance-exports): the exports, and with accessors one
    accessor property for each declared prop, named by its prop name. With `compatibility.componentApi: 4`
    the instance also has the methods `$set` and `$on` (legacy.api.v4.set, legacy.api.v4.on), which are
    not listed. -/
def exportsObject : List (String × Field) :=
  (P.exports.map fun e => (e.2, .exp e.1)) ++
    (if P.hasAccessors then P.props.map fun d => (d.prop, .acc d.localName d.prop) else [])

/-- The value of the property `n` of the instance. -/
def instGet (vars : Nat → Val) (i : Inst) (n : String) : Val :=
  match (exportsObject P).lookup n with
  | some (.exp x) => nameVal P vars i x
  | some (.acc x n) => propVal P vars i x n
  | none => .undef

/-- `instance.n = v`: the setter of an accessor sets the prop and then performs Flush
    (legacy.accessors.option). Without an accessor the props and the DOM do not change (what an
    assignment to an export does is implementation-defined). -/
def instSet (st : St) (n : String) (v : Val) : St :=
  match (exportsObject P).lookup n with
  | some (.acc x n) => flush P (assignProp P st x n v)
  | _ => st

/-! ## Executions -/

/-- What event handlers do. `write`: the parent assigns its binding `x`; `assign`: the child assigns its
    prop with the local name `x`; `vset`, `vdel`: the child assigns or deletes a property of a view;
    `iget`, `ihas`, `iset`: the parent reads, tests or assigns a property of the instance; `dom`: a read
    of the text that the template expressions of the child show; `toggle`: the parent destroys the child,
    or creates it again, and a flush. -/
inductive Op where
  | write (x : Nat) (v : Val)
  | assign (x : String) (v : Val)
  | vset (rest : Bool) (k : String) (u : Upd)
  | vdel (rest : Bool) (k : String)
  | iget (n : String)
  | ihas (n : String)
  | iset (n : String) (v : Val)
  | dom
  | toggle
  | flush
deriving Repr, Lean.FromJson

def out (st : St) (vs : List Val) : St := { st with log := st.log ++ [.out vs] }

/-- What reader `n` of the child shows: the values of its last run. -/
def shown (i : Inst) (e : Reader × Nat) : List Val :=
  match i.last e.2 with
  | some f => e.1.reads.map fun rd => (f rd).2
  | none => []

/-- One operation. Operations of the child or on the instance do nothing while there is no child. -/
def step (st : St) : Op → St
  | .write x v => setVar P st x v
  | .assign x v => match st.inst, P.propOf x with
    | some _, some n => assignProp P st x n v
    | _, _ => st
  | .vset r k u => { st with inst := st.inst.map fun i => viewSet P st.vars i r k u }
  | .vdel r k => { st with inst := st.inst.map fun i => viewDelete P st.vars i r k }
  | .iget n => match st.inst with
    | some i => out st [instGet P st.vars i n]
    | none => st
  | .ihas n => out st [.bool (st.inst.isSome && ((exportsObject P).map (·.1)).contains n)]
  | .iset n v => if st.inst.isSome then instSet P st n v else st
  | .dom => match st.inst with
    | some i => out st (((readers P).filter (·.1.tmpl)).flatMap (shown i))
    | none => st
  | .toggle => flush P (if st.inst.isSome then destroy P st else create P st)
  | .flush => flush P st

/-- The state before `mount`. -/
def start : St := { vars := P.env, inst := none, plast := fun _ => none, log := [] }

/-- `mount` followed by a flush. -/
def mount : St := flush P (create P (start P))

/-- A sequence of operations. -/
def steps (st : St) (ops : List Op) : St := ops.foldl (step P) st

/-- A whole execution: `mount`, then the operations. -/
def exec (ops : List Op) : St := steps P (mount P) ops

end

/-! ## Well-formed programs -/

/-- Whether every declarator gives a value to its identifiers (BindingInitialization does not throw). -/
def Item.ok : Item → Bool
  | .vars _ _ ds => ds.all fun d => match d.2 with
    | some v => (d.1.bind v).isSome
    | none => true
  | _ => true

/-- The conditions on a program: no declaration throws; the bindings of the instance scope have
    different names, and so have the exported names (early errors of ECMA-262); no local binding is
    declared as two props (`export let a; export { a as b }` is not modelled: what it means is not
    specified); an element has at most one `bind:` directive for a name (component.attr.duplicate), and
    none for a reserved name (`bind:children`). -/
structure Prog.WF (P : Prog) : Prop where
  inits : ∀ it ∈ P.comp.script, it.ok = true
  bindings : ((bindingsOf P.comp.script).map (·.name)).Nodup
  locals : (P.props.map (·.localName)).Nodup
  names : (P.props.map (·.prop) ++ P.exports.map (·.2)).Nodup
  binds : (P.attrs.filterMap Attr.boundKey).Nodup
  bindNames : ∀ k ∈ P.attrs.filterMap Attr.boundKey, k ∉ reserved

instance (P : Prog) : Decidable P.WF :=
  decidable_of_iff
    ((∀ it ∈ P.comp.script, it.ok = true) ∧ ((bindingsOf P.comp.script).map (·.name)).Nodup ∧
      (P.props.map (·.localName)).Nodup ∧ (P.props.map (·.prop) ++ P.exports.map (·.2)).Nodup ∧
      (P.attrs.filterMap Attr.boundKey).Nodup ∧ ∀ k ∈ P.attrs.filterMap Attr.boundKey, k ∉ reserved)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

end SvelteLegacy.Pkg91AnnexBLegacy08
