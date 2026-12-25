/-
  Annex D.12 (SvelteElements), package "19-custom-elements-01": the evaluation of client modules
  (sec-custom-element-compilation-client). A program is a sequence of modules: components with
  their module script, the import declarations of their instance script and their custom element
  configuration, and plain JavaScript modules that register classes themselves. The evaluation of
  a module runs its script and then DefineComponentElement (sec-definecomponentelement), which
  evaluates the `shadow` and `extend` expressions in the scope of the module, creates the class C
  (sec-createcustomelementclass), calls `extend`, and defines the tag in the registry that all
  modules share.

  `Full/Class.lean` has DefineComponentElement as a function on one registry, with a number for
  the class and a function on numbers for `extend`. Here the classes are records in the order in
  which they are created, with the class they extend; expressions are JavaScript, which enters as
  the oracle `ModOracle`; and an exception ends a module but not the program.
  `Pkg19CustomElements01Proofs.lean` proves that both agree (`define_full`).
  See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteCore.Oracle
import SvelteElements.ExtExtend

namespace SvelteElements.Pkg19CustomElements01

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

/-! ## Classes -/

/-- What a class extends ([ECMA-262 ClassHeritage](https://tc39.es/ecma262/#prod-ClassHeritage)):
    nothing, `HTMLElement`, or the class with a number. -/
inductive Base where
  | object
  | html
  | cls (k : Nat)
deriving DecidableEq, Repr

/-- The class C that CreateCustomElementClass creates (sec-createcustomelementclass): the module
    of its component, what it extends (step 1), the component as its accessors and callbacks see
    it (steps 2 to 4), its export names (step 5) and shadowInit, the value that its constructor
    gives to `attachShadow` (step 1.c; none: the empty shadowInit of `shadow: "none"`). -/
structure CompClass (V W : Type) where
  owner : String
  base : Base
  comp : Comp W
  exports : List String
  shadow : Option V

/-- A class made by user code, for example by `extend` (ce.class.extend): what it extends, its
    instance fields with their values, and its prototype and static members, each identified by a
    number. -/
structure UserClass (W : Type) where
  base : Base
  fields : List (String × W)
  proto : List (String × Nat)
  statics : List (String × Nat)

/-- A class of the program. -/
inductive ClassRec (V W : Type) where
  | comp (c : CompClass V W)
  | user (u : UserClass W)

/-! ## The JavaScript oracle -/

/-- The result of running JavaScript code: the state of the program, the classes that the code
    created, in order, and its completion (sec-algorithm-completions). -/
structure JsRes (V W S : Type) where
  st : S
  classes : List (UserClass W)
  res : Except V V

/-- Where the nodes of an instance can be (sec-host-connected step 10): the element itself, the
    shadow root that DOM attached to it, or another node, which an `attachShadow` of the class
    returned by `extend` can return (the NOTE of sec-createcustomelementclass). -/
inductive Place where
  | element
  | shadow
  | other
deriving DecidableEq, Repr

/-- What an `attachShadow` defined by user code returns: what its call of `super.attachShadow`
    returned, null, or another node. -/
inductive Returned where
  | super
  | null
  | other
deriving DecidableEq, Repr

/-- What an `attachShadow` defined by user code does for one call: the value with which it calls
    `super.attachShadow`, if it does, and what it returns. -/
structure Override (V : Type) where
  superInit : Option V
  returns : Returned

/-- JavaScript as the evaluation of modules needs it, for values `V` (`W`: the values of props
    and fields), expressions `E` and program states `S` (the variables, the heap and what the code
    has output). It is a parameter: the theorems hold for every such oracle.

* `evaluate resolve n s e`: run the expression or statement `e` in state `s`. A free name of `e`
  is resolved by `resolve`, to the location of a binding or, when that is none, to the global
  object (sec-identifier-resolution); `n` is the number of the next class.
* `call n s f x`: Call(f, undefined, « x »).
* `ofClass`, `toClass`: the constructor of a class as a value, and back (none: not a constructor).
* `openInit`: the value `{ mode: "open" }` (sec-definecomponentelement step 3).
* `shadowMode v`: the mode of the [ShadowRootInit](https://dom.spec.whatwg.org/#dictdef-shadowrootinit)
  that Web IDL reads from `v`; none when the conversion throws a TypeError.
* `toBoolean v`: ToBoolean, for the value of `extend` (sec-createcustomelementclass step 6).
* `attach i v`: what the `attachShadow` member `i` of a user class does when called with `v`. -/
structure ModOracle (V W E S : Type) where
  evaluate : (String → Option SvelteCore.Loc) → Nat → S → E → JsRes V W S
  call : Nat → S → V → V → JsRes V W S
  ofClass : Nat → V
  toClass : V → Option Nat
  toClass_ofClass : ∀ n, toClass (ofClass n) = some n
  openInit : V
  shadowMode : V → Option ShadowMode
  openInit_mode : shadowMode openInit = some .open
  toBoolean : V → Bool
  attach : Nat → V → Override V

/-! ## Modules -/

/-- A top-level item of a script (`SvelteCore.TopLevelItem`, reduced to what the evaluation of a
    module needs): an import declaration with its pairs (imported name, local name); a declaration
    of names with the code that initializes them; another statement; and two statements that
    register a class from user code, `customElements.define(name, class extends HTMLElement {})`
    and `customElements.define(name, X.element)`, where `X` is the component of the module `src`
    (ce.compile.no-define). -/
inductive Item (E : Type) where
  | imports (src : String) (specs : List (String × String))
  | decl (names : List String) (code : E)
  | stmt (code : E)
  | defineClass (name : String)
  | defineElement (name src : String)

/-- The names that an item declares without importing them (ECMA-262 BoundNames). -/
def Item.declared {E : Type} : Item E → List String
  | .decl names _ => names
  | _ => []

/-- The bindings that an import declaration introduces: local name, module and imported name
    (scope.import-hoisting). -/
def Item.imported {E : Type} : Item E → List (String × (String × String))
  | .imports src specs => specs.map fun (x, l) => (l, (src, x))
  | _ => []

/-- The `shadow` property of the configuration (sec-readcustomelementoption step 11): absent,
    `"open"`, `"none"` or an object literal. -/
inductive ShadowExpr (E : Type) where
  | absent
  | openStr
  | none
  | obj (e : E)

/-- The custom element configuration (sec-readcustomelementoption): [[Tag]] (a non-empty String;
    the empty String is implementation-defined, Annex E), [[Props]], [[Shadow]], [[Extend]]. -/
structure Config (E : Type) where
  tag : Option String := none
  props : List ConfigProp := []
  shadow : ShadowExpr E := .absent
  extend : Option E := none

/-- The `customElement` attribute of `svelte:options` (sec-svelte-options-custom-element). -/
inductive CeAttr (E : Type) where
  | absent
  | null
  | tag (t : String)
  | obj (c : Config E)

/-- The configuration of a component, none when it is not a custom element component
    (sec-custom-element-compilation-static): it is one when the `customElement` compile option
    is true or the attribute has a value that is not null. -/
def configOf {E : Type} (option : Bool) : CeAttr E → Option (Config E)
  | .tag t => some { tag := some t }
  | .obj c => some c
  | .absent | .null => if option then some {} else none

/-- A client module: its specifier, the `hmr` and `customElement` compile options, the
    `customElement` attribute, the items of its module script (of a plain JavaScript module: all
    its items; an exportable snippet, a binding of the module scope by snippet.export.module-visible,
    is a declaration in front of them) and of its instance script, and what the static analysis says about the component
    (declared props with fallback values, Boolean literal bindings, export names,
    sec-custom-element-compilation-static). -/
structure Mod (W E : Type) where
  id : String
  hmr : Bool := false
  option : Bool := false
  attr : CeAttr E := .absent
  script : List (Item E) := []
  inst : List (Item E) := []
  declared : List String := []
  fallback : String → Option W := fun _ => none
  boolBinding : String → Bool := fun _ => false
  exports : List String := []

/-- The configuration of the component of a module. -/
def Mod.config {W E : Type} (m : Mod W E) : Option (Config E) := configOf m.option m.attr

/-- The component as its class sees it (PropsDefinition, sec-props-definition). -/
def Mod.comp {W E : Type} (m : Mod W E) (cfg : Config E) : Comp W :=
  { defs := propsDefinition cfg.props m.declared m.boolBinding, declared := m.declared,
    fallback := m.fallback }

/-! ## The state of a program -/

/-- An exception that the evaluation of a module throws: one thrown by user code, a TypeError
    (a value that is not a constructor), or the NotSupportedError of `customElements.define`
    (ce.compile.define-twice). -/
inductive Exn (V : Type) where
  | user (v : V)
  | typeError
  | notSupported

/-- The two expressions of a configuration. -/
inductive Which where
  | shadow
  | extend
deriving DecidableEq, Repr

/-- The names visible to the code of a module, with the locations of their bindings. -/
abbrev Scope := List (String × SvelteCore.Loc)

/-- An event of an evaluation: a statement of the script of a module runs; a configuration
    expression is evaluated, in a scope; `extend` is called with the class `c`. -/
inductive Ev where
  | item (m : String)
  | config (m : String) (which : Which) (scope : Scope)
  | callExtend (m : String) (c : Nat)
deriving DecidableEq, Repr

/-- The state that all modules share: the state of the JavaScript program, its classes in the
    order of their creation, the global `customElements` registry (tag, class), the next location,
    the locations of the bindings that evaluated modules export (module, name), the `element`
    property of the component of each module (absent: undefined), and the events. -/
structure World (V W S : Type) where
  st : S
  classes : List (ClassRec V W) := []
  registry : List (String × Nat) := []
  nextLoc : Nat := 0
  table : List ((String × String) × SvelteCore.Loc) := []
  elements : List (String × V) := []
  trace : List Ev := []

/-- The outcome of the evaluation of a module: the exception it throws, if any, and the `element`
    property of the component it exports (none: undefined). -/
structure Outcome (V : Type) where
  threw : Option (Exn V)
  element : Option V

variable {V W E S : Type}

/-! ## The scope of a module -/

/-- The names that the module script declares, in order. -/
def Mod.own (m : Mod W E) : List String := m.script.flatMap Item.declared

/-- The bindings imported by both scripts (import declarations are module-level in both,
    ce.compile.config-scope). -/
def Mod.imported (m : Mod W E) : List (String × (String × String)) :=
  m.script.flatMap Item.imported ++ m.inst.flatMap Item.imported

/-- The locations of new bindings, from `n`. -/
def allocate : Nat → List String → Scope
  | _, [] => []
  | n, x :: xs => (x, n) :: allocate (n + 1) xs

/-- The scope of a module: a new location for each name that the module script declares, and for
    each import the location of the binding that the imported module exports (ECMA-262 import
    bindings are the bindings of the other module). -/
def scopeOf (w : World V W S) (m : Mod W E) : Scope :=
  allocate w.nextLoc m.own ++
    m.imported.filterMap fun (l, k) => (w.table.lookup k).map fun loc => (l, loc)

/-- How the code of a module resolves a free name (none: a global reference). -/
def resolveIn (sc : Scope) (n : String) : Option SvelteCore.Loc := getAttr n sc

/-- The instantiation of a module: its own bindings exist and can be imported by later modules. -/
def enter (w : World V W S) (m : Mod W E) : World V W S :=
  { w with nextLoc := w.nextLoc + m.own.length,
           table := (allocate w.nextLoc m.own).map (fun (x, l) => ((m.id, x), l)) ++ w.table }

/-! ## Evaluation -/

/-- Record an event. -/
def emit (w : World V W S) (e : Ev) : World V W S := { w with trace := w.trace ++ [e] }

/-- Take the result of JavaScript code into the state of the program. -/
def absorb (w : World V W S) (r : JsRes V W S) : World V W S × Except (Exn V) V :=
  ({ w with st := r.st, classes := w.classes ++ r.classes.map .user },
    match r.res with | .ok v => .ok v | .error e => .error (.user e))

/-- The class of the program whose constructor a value is, if any. -/
def classOf (O : ModOracle V W E S) (w : World V W S) (v : V) : Option Nat :=
  (O.toClass v).filter (· < w.classes.length)

/-- `customElements.define(name, v)` for a valid name
    ([HTML](https://html.spec.whatwg.org/multipage/custom-elements.html#dom-customelementregistry-define)
    steps 1, 3 and 4): a TypeError when `v` is not a constructor, a NotSupportedError when the
    name is defined or the constructor is registered already; otherwise the name maps to it. -/
def define (O : ModOracle V W E S) (w : World V W S) (name : String) (v : V) :
    World V W S × Except (Exn V) Unit :=
  match classOf O w v with
  | none => (w, .error .typeError)
  | some k =>
    if (getAttr name w.registry).isSome then (w, .error .notSupported)
    else if w.registry.any (·.2 == k) then (w, .error .notSupported)
    else ({ w with registry := (name, k) :: w.registry }, .ok ())

/-- One item of the script of the module `m`. -/
def evalItem (O : ModOracle V W E S) (sc : Scope) (m : String) (w : World V W S) :
    Item E → World V W S × Except (Exn V) Unit
  | .imports _ _ => (w, .ok ())
  | .decl _ e | .stmt e =>
    let r := absorb (emit w (.item m)) (O.evaluate (resolveIn sc) w.classes.length w.st e)
    (r.1, match r.2 with | .ok _ => .ok () | .error x => .error x)
  | .defineClass name =>
    let w1 := { w with classes := w.classes ++ [.user ⟨.html, [], [], []⟩] }
    define O w1 name (O.ofClass w.classes.length)
  | .defineElement name src =>
    match getAttr src w.elements with
    | none => (w, .error .typeError)
    | some v => define O w name v

/-- The items of a script, in order, until one throws. -/
def evalItems (O : ModOracle V W E S) (sc : Scope) (m : String) :
    World V W S → List (Item E) → World V W S × Except (Exn V) Unit
  | w, [] => (w, .ok ())
  | w, it :: its =>
    match evalItem O sc m w it with
    | (w1, .error e) => (w1, .error e)
    | (w1, .ok _) => evalItems O sc m w1 its

/-- shadowInit (sec-definecomponentelement steps 3 to 5): `{ mode: "open" }`, empty for `"none"`,
    or the value of the object literal, evaluated in the scope of the module. -/
def evalShadow (O : ModOracle V W E S) (sc : Scope) (m : String) (w : World V W S) :
    ShadowExpr E → World V W S × Except (Exn V) (Option V)
  | .absent | .openStr => (w, .ok (some O.openInit))
  | .none => (w, .ok none)
  | .obj e =>
    let r := absorb (emit w (.config m .shadow sc))
      (O.evaluate (resolveIn sc) w.classes.length w.st e)
    (r.1, match r.2 with | .ok v => .ok (some v) | .error x => .error x)

/-- Step 6 of DefineComponentElement (sec-definecomponentelement): the value of `extend`, if any,
    evaluated in the scope of the module. A value that is falsy by ToBoolean counts as absent
    (sec-createcustomelementclass step 6). -/
def evalExtend (O : ModOracle V W E S) (sc : Scope) (m : String) (w : World V W S) :
    Option E → World V W S × Except (Exn V) (Option V)
  | none => (w, .ok none)
  | some e =>
    let r := absorb (emit w (.config m .extend sc))
      (O.evaluate (resolveIn sc) w.classes.length w.st e)
    (r.1, match r.2 with
      | .ok v => .ok (if O.toBoolean v then some v else none)
      | .error x => .error x)

/-- CreateCustomElementClass (sec-createcustomelementclass): the class C, whose number is that of
    the next class, and step 6, the call of `extend` with C. The result is the value of
    `component.element` (step 7). -/
def createClass (O : ModOracle V W E S) (w : World V W S) (m : Mod W E) (cfg : Config E)
    (shadow : Option V) (extend : Option V) : World V W S × Except (Exn V) V :=
  let c := w.classes.length
  let w1 := { w with classes := w.classes ++
    [.comp { owner := m.id, base := .html, comp := m.comp cfg, exports := m.exports, shadow }] }
  match extend with
  | none => (w1, .ok (O.ofClass c))
  | some f => absorb (emit w1 (.callExtend m.id c)) (O.call (c + 1) w1.st f (O.ofClass c))

/-- Whether step 2 of DefineComponentElement returns (ce.compile.define-hmr): `hmr` is true and
    the tag is defined. -/
def skips (hmr : Bool) (tag : Option String) (reg : List (String × Nat)) : Bool :=
  hmr && (match tag with | some t => (getAttr t reg).isSome | none => false)

/-- DefineComponentElement (sec-definecomponentelement). -/
def defineCE (O : ModOracle V W E S) (sc : Scope) (w : World V W S) (m : Mod W E)
    (cfg : Config E) : World V W S × Outcome V :=
  if skips m.hmr cfg.tag w.registry then (w, ⟨none, none⟩)
  else
    match evalShadow O sc m.id w cfg.shadow with
    | (w1, .error x) => (w1, ⟨some x, none⟩)
    | (w1, .ok sv) =>
      match evalExtend O sc m.id w1 cfg.extend with
      | (w2, .error x) => (w2, ⟨some x, none⟩)
      | (w2, .ok ext) =>
        match createClass O w2 m cfg sv ext with
        | (w3, .error x) => (w3, ⟨some x, none⟩)
        | (w3, .ok v) =>
          let w4 := { w3 with elements := setAttr m.id v w3.elements }
          match cfg.tag with
          | none => (w4, ⟨none, some v⟩)
          | some t =>
            match define O w4 t v with
            | (w5, .error x) => (w5, ⟨some x, some v⟩)
            | (w5, .ok _) => (w5, ⟨none, some v⟩)

/-- The evaluation of a client module (sec-custom-element-compilation-client): its script, then,
    for a custom element component, DefineComponentElement. -/
def evalMod (O : ModOracle V W E S) (w : World V W S) (m : Mod W E) : World V W S × Outcome V :=
  match evalItems O (scopeOf w m) m.id (enter w m) m.script with
  | (w1, .error x) => (w1, ⟨some x, none⟩)
  | (w1, .ok _) =>
    match m.config with
    | none => (w1, ⟨none, none⟩)
    | some cfg => defineCE O (scopeOf w m) w1 m cfg

/-- A program: the modules in the order of their evaluation, each loaded by a dynamic import, so
    that a module that throws does not stop the others. -/
def run (O : ModOracle V W E S) : World V W S → List (Mod W E) → World V W S × List (Outcome V)
  | w, [] => (w, [])
  | w, m :: ms =>
    let r := evalMod O w m
    let rs := run O r.1 ms
    (rs.1, r.2 :: rs.2)

/-! ## The class of an element -/

/-- The user classes from the class `k` to the class C of a component, most derived first, the
    number of that class C and its record; none when `k` does not derive from one. A class is
    created after the class it extends, so the number of classes bounds the chain. -/
def hostChain (cs : List (ClassRec V W)) : Nat → Nat → Option (List (UserClass W) × Nat × CompClass V W)
  | 0, _ => none
  | f + 1, k =>
    match cs[k]? with
    | none => none
    | some (.comp c) => some ([], k, c)
    | some (.user u) =>
      match u.base with
      | .cls p => (hostChain cs f p).map fun (us, r) => (u :: us, r)
      | _ => none

/-- Whether the prototype chain of the class `k` contains `HTMLElement.prototype`
    (ce.compile.element). -/
def inheritsHTML (cs : List (ClassRec V W)) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, k =>
    match cs[k]? with
    | none => false
    | some r =>
      match (match r with | .comp c => c.base | .user u => u.base) with
      | .object => false
      | .html => true
      | .cls p => inheritsHTML cs f p

/-- `hostChain` with a sufficient bound. -/
def World.host (w : World V W S) (k : Nat) : Option (List (UserClass W) × Nat × CompClass V W) :=
  hostChain w.classes (w.classes.length + 1) k

end SvelteElements.Pkg19CustomElements01
