/-
  Annex D.6 (SvelteRender), package 01-source-text-05: a program of component modules, Svelte
  modules and JavaScript modules (sec-component-interface, sec-svelte-modules-runtime,
  sec-component-structure-runtime).

  * `Module`, `Item`: a module is the list of the top-level statements of its script (for a component:
    of its module script) and, for a component, its instance script and the expressions of its template.
  * `record`: the export entries of the module that the compiler produces (ECMA-262, 16.2.1.7): those
    of the script, and, for a component, the default export, which is the component.
    `resolve`, `exportedNames`: ResolveExport and GetExportedNames of ECMA-262.
  * `scopeBnd`: what a name denotes in a scope: a binding of the instance script, of the module script,
    or an import, which is the binding that ResolveExport finds in the other module.
  * `instanceExports`: InstanceExports (sec-instanceexports).
  * `evalE`: an expression as a program that reads signals (Get, sec-get) and plain variables; the
    read of a property of an instance exports object, of a module namespace object or of a state proxy
    is the read of the binding or of the source behind it.
  * `graph`: the deriveds and the effects of a program on the machine of Annex D.1. Every binding
    (scope, position in the script) has a source of its own.

  Simplifications (sec-annex-d-render-pkg-01-source-text-05): the expressions are literals, names,
  property reads, `+` and `===`; numbers are integers; a function has assignments and outputs as its body and
  does not call functions; the function of a derived is an expression that reads constants and signals
  declared before it; no statement throws; a read before the initialization gives undefined.

  Requirements: source.interface.*, source.module-script.once, source.instance-script.per-instance,
  source.module.evaluation, source.module.state-sharing.
-/
import SvelteRender.Pkg15Components03Reads

namespace SvelteRender.Pkg01SourceText05

open SvelteReactivity (Sig Graph Kind)
open SvelteRender.Pkg15Components03 (RP)

/-! ## Values -/

/-- A scope that a script has when it is evaluated (sec-component-structure-runtime): that of module
    `m`, evaluated once, or that of component instance `i`. -/
inductive Scope where
  | mod (m : Nat)
  | inst (i : Nat)
deriving DecidableEq, Repr

/-- A value: undefined and primitives; `fn s f`, the function `f` declared in the scope `s` (so each
    instance has its own, source.interface.instance-export-functions); `comp m`, the component that is
    the default export of module `m` (source.interface.default-export); `exp i`, the instance exports
    object of instance `i` (sec-component-instance-exports); `ns m`, the namespace object of module
    `m`; `obj`, an ordinary object with its identity; `prx`, a state proxy with its identity and the
    number of the source of each property (sec-createstateproxy). -/
inductive Val where
  | undef
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | fn (s : Scope) (f : String)
  | comp (m : Nat)
  | exp (i : Nat)
  | ns (m : Nat)
  | obj (id : Nat) (props : List (String × Val))
  | prx (id : Nat) (props : List (String × Nat))
deriving Repr

instance : Inhabited Val := ⟨.undef⟩

mutual
/-- Decidable equality of values: objects by identity and content, and an identity has one content
    (reactivity.equality.object-identity). -/
def Val.decEq : (a b : Val) → Decidable (a = b)
  | .undef, b => by cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
  | .bool x, b => by
    cases b <;> first
      | exact decidable_of_iff (x = _) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
      | exact isFalse (by intro h; cases h)
  | .int x, b => by
    cases b <;> first
      | exact decidable_of_iff (x = _) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
      | exact isFalse (by intro h; cases h)
  | .str x, b => by
    cases b <;> first
      | exact decidable_of_iff (x = _) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
      | exact isFalse (by intro h; cases h)
  | .fn s f, b => by
    cases b <;> first
      | exact decidable_of_iff (s = _ ∧ f = _) ⟨fun h => by rw [h.1, h.2], fun h => by cases h; exact ⟨rfl, rfl⟩⟩
      | exact isFalse (by intro h; cases h)
  | .comp x, b => by
    cases b <;> first
      | exact decidable_of_iff (x = _) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
      | exact isFalse (by intro h; cases h)
  | .exp x, b => by
    cases b <;> first
      | exact decidable_of_iff (x = _) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
      | exact isFalse (by intro h; cases h)
  | .ns x, b => by
    cases b <;> first
      | exact decidable_of_iff (x = _) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
      | exact isFalse (by intro h; cases h)
  | .prx i ps, b => by
    cases b <;> first
      | exact decidable_of_iff (i = _ ∧ ps = _) ⟨fun h => by rw [h.1, h.2], fun h => by cases h; exact ⟨rfl, rfl⟩⟩
      | exact isFalse (by intro h; cases h)
  | .obj i ps, b => match b with
    | .obj j qs =>
      if hi : i = j then match Val.decProps ps qs with
        | isTrue h => isTrue (hi ▸ h ▸ rfl)
        | isFalse h => isFalse (fun e => h (by cases e; rfl))
      else isFalse (fun e => hi (by cases e; rfl))
    | .undef | .bool _ | .int _ | .str _ | .fn _ _ | .comp _ | .exp _ | .ns _ | .prx _ _ =>
      isFalse (by intro h; cases h)
/-- Decidable equality of the properties of an object. -/
def Val.decProps : (a b : List (String × Val)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | (k, x) :: xs, (l, y) :: ys =>
    if hk : k = l then match Val.decEq x y, Val.decProps xs ys with
      | isTrue h, isTrue h' => isTrue (hk ▸ h ▸ h' ▸ rfl)
      | isFalse h, _ => isFalse (fun e => h (by cases e; rfl))
      | _, isFalse h => isFalse (fun e => h (by cases e; rfl))
    else isFalse (fun e => hk (by cases e; rfl))
end

instance : DecidableEq Val := Val.decEq

/-! ## Scripts -/

/-- An expression of a script or of a template: a literal, a name, a property read `e.k`, a sum, or
    a comparison with `===` (ECMAScript, not formalized further). -/
inductive Expr where
  | undef
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | var (x : String)
  | mem (e : Expr) (k : String)
  | add (a b : Expr)
  | eq (a b : Expr)
deriving Repr, Inhabited

/-- What is assigned: an expression, or an object literal, which creates a new object. -/
inductive Init where
  | e (x : Expr)
  | obj (props : List (String × Init))
deriving Repr, Inhabited

/-- A statement of a function body: an output (`console.log`), `x = v`, or `o.k = v`. -/
inductive Act where
  | log (e : Expr)
  | set (x : String) (v : Init)
  | setMem (o : Expr) (k : String) (v : Init)
deriving Repr, Inhabited

/-- A statement of a script or of an event handler: a statement of a function body, or a call, whose
    result may be assigned to a variable. -/
inductive Stmt where
  | act (a : Act)
  | call (dst : Option String) (f : Expr) (args : List Init)
deriving Repr, Inhabited

/-- How a variable is created: without a rune, by `$state`, `$state.raw` or `$derived` (sec-state,
    sec-derived). -/
inductive Rune where
  | none
  | state
  | raw
  | derived
deriving Repr, DecidableEq, Inhabited

/-- What a name of a script is bound to: a variable (`const` or `let`) or a function declaration. -/
inductive DK where
  | var (const : Bool) (r : Rune)
  | fn
deriving Repr, DecidableEq, Inhabited

/-- A top-level statement of a script (sec-component-structure, sec-svelte-modules):
    * `decl`, `func`: a declaration, after `export` or not;
    * `exportList`: `export { l as n, ... }`; `exportFrom`: `export { i as n, ... } from m`;
      `exportStar`: `export * from m`; `exportStarAs`: `export * as n from m`;
      `exportDefault`: `export default v` (source.module.default-export);
    * `importNamed`: `import { i as l, ... } from m` (a default import has `i` = `default`);
      `importNs`: `import * as x from m`;
    * `stmt`: any other statement; `effect e`: `$effect(() => { console.log(e) })` in an instance script,
      and `$effect.root(() => { $effect(() => { console.log(e) }) })` in the script of a module, where
      `$effect` alone has no parent (sec-effect-root, sec-validateeffectcreation). -/
inductive Item where
  | decl (const : Bool) (r : Rune) (x : String) (v : Init) (exported : Bool)
  | func (f : String) (params : List String) (body : List Act) (ret : Expr) (exported : Bool)
  | exportList (specs : List (String × String))
  | exportFrom (m : Nat) (specs : List (String × String))
  | exportStar (m : Nat)
  | exportStarAs (m : Nat) (n : String)
  | exportDefault (v : Init)
  | importNamed (m : Nat) (specs : List (String × String))
  | importNs (m : Nat) (x : String)
  | stmt (s : Stmt)
  | effect (e : Expr)
deriving Repr, Inhabited

/-- What a component has besides its module script: the instance script and the expressions of the text
    of its template, each with a render effect (sec-text). -/
structure Comp where
  items : List Item := []
  texts : List Expr := []
deriving Repr, Inhabited

/-- A module: its script (for a component the module script, empty if there is none) and, for a
    component module, the component (sec-component-interface). -/
structure Module where
  items : List Item := []
  comp : Option Comp := none
deriving Repr, Inhabited

/-- A program: its modules; `server` tells the target for which the components are compiled
    (sec-compile-options). -/
structure Program where
  mods : List Module
  server : Bool := false
deriving Repr, Inhabited

/-- A program with the components of the instances that a run creates, in the order in which they are
    created: the machine of Annex D.1 has a fixed table of effects, so their number is fixed first. -/
structure Run where
  p : Program
  insts : List Nat := []
deriving Repr, Inhabited

/-! ## Declarations -/

/-- The name that a statement declares, with what it is bound to. The value of `export default v` is
    bound to `*default*` (ECMA-262, 16.2.3). -/
def Item.declares : Item → Option (String × DK)
  | .decl c r x _ _ => some (x, .var c r)
  | .func f _ _ _ _ => some (f, .fn)
  | .exportDefault _ => some ("*default*", .var true .none)
  | _ => none

/-- The declaration of `x` among the statements `its`, the first of which has position `k`. -/
def locate (x : String) : List Item → Nat → Option (Nat × DK)
  | [], _ => none
  | it :: its, k => match it.declares with
    | some (y, d) => if y = x then some (k, d) else locate x its (k + 1)
    | none => locate x its (k + 1)

namespace Program
variable (P : Program)

/-- The script of module `m`; for a component the module script (sec-component-structure). -/
def items (m : Nat) : List Item := match P.mods[m]? with
  | some M => M.items
  | none => []

/-- The component of module `m`, if it is a component module. -/
def comp (m : Nat) : Option Comp := match P.mods[m]? with
  | some M => M.comp
  | none => none

/-- The instance script of the component of module `m`. -/
def instItems (m : Nat) : List Item := match P.comp m with
  | some c => c.items
  | none => []

/-- The statements that hold the imports of module `m`: an import declaration of the instance script is
    a declaration of the module scope (scope.import-hoisting). -/
def allItems (m : Nat) : List Item := P.items m ++ P.instItems m

end Program

/-- The import of `x` in one statement: the module, and the name imported from it (`none` for a
    namespace import). -/
def Item.importOf (x : String) : Item → Option (Nat × Option String)
  | .importNamed m specs => match specs.find? (fun s => s.2 == x) with
    | some s => some (m, some s.1)
    | none => none
  | .importNs m y => if y = x then some (m, none) else none
  | _ => none

/-- The import of `x` in a script. -/
def importIn (its : List Item) (x : String) : Option (Nat × Option String) :=
  its.findSome? (·.importOf x)

/-- The module that a statement requests (ECMA-262, [[RequestedModules]]). -/
def Item.request : Item → Option Nat
  | .exportFrom m _ | .exportStar m | .exportStarAs m _ | .importNamed m _ | .importNs m _ => some m
  | _ => none

/-! ## The exports of a module (ECMA-262, 16.2.1.7) -/

/-- What an exported name, an import or a name of a scope is bound to: the variable or function `x` of
    a scope, the component of module `m`, or the namespace object of module `m`. -/
inductive Bnd where
  | var (s : Scope) (x : String)
  | comp (m : Nat)
  | ns (m : Nat)
deriving DecidableEq, Repr

/-- An export entry of a module: `bnd`, a name with its binding; `ind n m i`, a name that is the export
    `i` of module `m`; `star m`, `export *` of module `m`. -/
inductive Entry where
  | bnd (n : String) (b : Bnd)
  | ind (n : String) (m : Nat) (i : String)
  | star (m : Nat)
deriving DecidableEq, Repr

/-- An export of the name `l` of the script `its` of module `m`: that of its binding, or, if `l` is an
    import, that of the imported name (ECMA-262, step 10 of ParseModule). -/
def localEntry (all : List Item) (m : Nat) (l n : String) : Entry := match importIn all l with
  | some (m', some i) => .ind n m' i
  | some (m', none) => .bnd n (.ns m')
  | none => .bnd n (.var (.mod m) l)

/-- The export entries of one statement (ECMA-262, ExportEntries). -/
def Item.entries (all : List Item) (m : Nat) : Item → List Entry
  | .decl _ _ x _ true => [.bnd x (.var (.mod m) x)]
  | .func f _ _ _ true => [.bnd f (.var (.mod m) f)]
  | .exportList specs => specs.map (fun s => localEntry all m s.1 s.2)
  | .exportFrom m' specs => specs.map (fun s => .ind s.2 m' s.1)
  | .exportStar m' => [.star m']
  | .exportStarAs m' n => [.bnd n (.ns m')]
  | .exportDefault _ => [.bnd "default" (.var (.mod m) "*default*")]
  | _ => []

/-- The export entries of the JavaScript module that the compiler produces for module `m`
    (sec-component-module-exports): those of its script, and, for a component, the default export. -/
def record (P : Program) (m : Nat) : List Entry :=
  (P.items m).flatMap (Item.entries (P.allItems m) m) ++
    (match P.comp m with | some _ => [Entry.bnd "default" (.comp m)] | none => [])

/-- The result of ResolveExport. -/
inductive Res where
  | found (b : Bnd)
  | ambiguous
  | notFound
deriving DecidableEq, Repr

/-- The entry that exports `x` by its name, if there is one. -/
def direct (x : String) : List Entry → Option (Bnd ⊕ (Nat × String))
  | [] => none
  | .bnd n b :: es => if n = x then some (.inl b) else direct x es
  | .ind n m i :: es => if n = x then some (.inr (m, i)) else direct x es
  | .star _ :: es => direct x es

/-- The modules of the `export *` entries. -/
def stars : List Entry → List Nat
  | [] => []
  | .star m :: es => m :: stars es
  | _ :: es => stars es

/-- One step of the loop over the `export *` entries (step 9 of ResolveExport): two different bindings
    make the name ambiguous. -/
def joinStar : Res → Res → Res
  | .ambiguous, _ => .ambiguous
  | r, .notFound => r
  | .notFound, r => r
  | .found _, .ambiguous => .ambiguous
  | .found a, .found b => if a = b then .found a else .ambiguous

/-- ResolveExport (ECMA-262, 16.2.1.7.2.2). The first argument bounds the length of a chain of
    re-exports; the algorithm of ECMA-262 ends a circular chain with its *resolveSet*, here the bound
    ends it. -/
def resolve (P : Program) : Nat → Nat → String → Res
  | 0, _, _ => .notFound
  | n + 1, m, x => match direct x (record P m) with
    | some (.inl b) => .found b
    | some (.inr (m', i)) => resolve P n m' i
    | none => if x = "default" then .notFound
      else ((stars (record P m)).map (fun m' => resolve P n m' x)).foldl joinStar .notFound

/-- The name of an entry that is no `export *`. -/
def Entry.name : Entry → Option String
  | .bnd n _ | .ind n _ _ => some n
  | .star _ => none

/-- Append the names that are neither `default` nor in the list (step 7 of GetExportedNames). -/
def addNames (l ns : List String) : List String :=
  ns.foldl (fun l n => if n = "default" ∨ n ∈ l then l else l ++ [n]) l

/-- GetExportedNames (ECMA-262, 16.2.1.7.2.1), with the same bound. -/
def exportedNames (P : Program) : Nat → Nat → List String
  | 0, _ => []
  | n + 1, m => ((stars (record P m)).map (exportedNames P n)).foldl addNames
      ((record P m).filterMap Entry.name)

/-- The bound that a run uses: the number of pairs of a module and a name that a chain of re-exports
    can visit without a repetition. -/
def Program.depth (P : Program) : Nat :=
  P.mods.length * (1 + (P.mods.map (fun M => ((M.items.map (fun it => match it with
    | .exportFrom _ specs | .exportList specs => specs.length
    | _ => 0)).sum))).sum) + 1

/-- A property of the namespace object of module `m`: a name that the module exports and that
    resolves to one binding (ECMA-262, 16.2.1.10 GetModuleNamespace). -/
def nsBnd (P : Program) (m : Nat) (x : String) : Option Bnd :=
  if x ∈ exportedNames P P.depth m then match resolve P P.depth m x with
    | .found b => some b
    | _ => none
  else none

/-- `Object.keys` of the namespace object of module `m`, up to the order. -/
def nsKeys (P : Program) (m : Nat) : List String :=
  (exportedNames P P.depth m).filter (fun x => (nsBnd P m x).isSome)

/-! ## Names -/

/-- What the name `x` denotes in the module scope of module `m` (sec-scoping): a declaration of the
    script, or an import, which denotes the binding that the other module exports. -/
def modBnd (P : Program) (m : Nat) (x : String) : Option Bnd :=
  match locate x (P.items m) 0 with
  | some _ => some (.var (.mod m) x)
  | none => match importIn (P.allItems m) x with
    | some (m', some i) => match resolve P P.depth m' i with
      | .found b => some b
      | _ => none
    | some (m', none) => some (.ns m')
    | none => none

namespace Run
variable (R : Run)

/-- The component module of instance `i`. -/
def modOf (i : Nat) : Nat := R.insts.getD i R.p.mods.length

/-- The statements whose declarations a scope has (sec-scope-tree). -/
def items : Scope → List Item
  | .mod m => R.p.items m
  | .inst i => R.p.instItems (R.modOf i)

/-- What the name `x` denotes in a scope (source.module-script.scope): the instance scope is inside
    the module scope of its component. -/
def bnd : Scope → String → Option Bnd
  | .mod m, x => modBnd R.p m x
  | .inst i, x => match locate x (R.items (.inst i)) 0 with
    | some _ => some (.var (.inst i) x)
    | none => modBnd R.p (R.modOf i) x

end Run

/-- InstanceExports (sec-instanceexports) of an instance script, for one statement: the exported name,
    the local name, and whether an export specifier exports it. `export let` is an error in runes mode,
    `export var` and an export with a `from` clause are implementation-defined
    (source.export.instance-var, source.export.instance-reexport): they contribute nothing here. -/
def Item.instExports : Item → List (String × String × Bool)
  | .decl true _ x _ true => [(x, x, false)]
  | .func f _ _ _ true => [(f, f, false)]
  | .exportList specs => specs.map (fun s => (s.2, s.1, true))
  | _ => []

/-- InstanceExports (sec-instanceexports) of the component of module `m`. -/
def instanceExports (P : Program) (m : Nat) : List (String × String × Bool) :=
  (P.instItems m).flatMap Item.instExports

/-- The binding behind the property `n` of the instance exports object of instance `i`, and whether an
    export specifier exports it (sec-component-instance-exports). -/
def Run.exportBnd (R : Run) (i : Nat) (n : String) : Option (Bnd × Bool) :=
  match (instanceExports R.p (R.modOf i)).lookup n with
  | some (l, sp) => (R.bnd (.inst i) l).map (·, sp)
  | none => none

/-- The variable that the local name `l` of an export specifier of instance `i` declares: one of the
    instance script or of the module script. An import is not such a variable, although a read of it gives
    the value of the variable of another module. -/
def Run.ownBnd (R : Run) (i : Nat) (l : String) : Option Bnd :=
  match locate l (R.items (.inst i)) 0 with
  | some _ => some (.var (.inst i) l)
  | none => match locate l (R.p.items (R.modOf i)) 0 with
    | some _ => some (.var (.mod (R.modOf i)) l)
    | none => none

/-! ## Expressions -/

/-- The number of positions reserved for a scope: more than any script has statements. -/
def Program.width (P : Program) : Nat :=
  1 + (P.mods.map (fun M => M.items.length + (match M.comp with | some c => c.items.length | none => 0))).sum

/-- The number of a scope. -/
def Scope.code : Scope → Nat
  | .mod m => 2 * m
  | .inst i => 2 * i + 1

/-- The source of the variable declared at position `k` of the script of a scope. Every module scope and
    every instance scope has its own (source.module-script.once, source.instance-script.per-instance). -/
def Run.cell (R : Run) (s : Scope) (k : Nat) : Nat := 2 * (s.code * R.p.width + k)

/-- The source with the number `n` of a property of a state proxy (sec-createpropertysource). -/
def propCell (n : Nat) : Nat := 2 * n + 1

/-- The derived declared at position `k` of the script of a scope: those of the modules come before
    those of the instances, which can read them. -/
def Run.der (R : Run) : Scope → Nat → Nat
  | .mod m, k => m * R.p.width + k
  | .inst i, k => (R.p.mods.length + i) * R.p.width + k

/-- The read of a binding (source.interface.instance-export-value): Get of the signal of a state or a
    derived; the variable itself if it has no rune; a function, a component and a namespace object are
    constant. -/
def Run.read (R : Run) : Bnd → RP Val Val
  | .comp m => .pure (.comp m)
  | .ns m => .pure (.ns m)
  | .var s x => match locate x (R.items s) 0 with
    | some (_, .fn) => .pure (.fn s x)
    | some (k, .var _ .derived) => .read (.der (R.der s k)) .pure
    | some (k, .var _ .none) => .plain (R.cell s k) .pure
    | some (k, .var _ _) => .read (.src (R.cell s k)) .pure
    | none => .pure .undef

/-- The read of the property `k` of a value: of a state proxy, Get of the source of the property
    (sec-stateproxyget); of a namespace object, the read of the exported binding; of an instance
    exports object, the read of the binding behind the property (source.interface.instance-export-value). -/
def Run.readMem (R : Run) (k : String) : Val → RP Val Val
  | .obj _ ps => .pure ((ps.lookup k).getD .undef)
  | .prx _ ps => match ps.lookup k with
    | some c => .read (.src (propCell c)) .pure
    | none => .pure .undef
  | .ns m => match nsBnd R.p m k with
    | some b => R.read b
    | none => .pure .undef
  | .exp i => match R.exportBnd i k with
    | some (b, _) => R.read b
    | none => .pure .undef
  | _ => .pure .undef

/-- ToString of a value of the model, for the concatenation of strings and for outputs. -/
def Val.toStr : Val → String
  | .undef => "undefined"
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .str s => s
  | .fn _ _ => "[function]"
  | .comp _ => "[function]"
  | _ => "[object Object]"

/-- The operator `+`. -/
def Val.plus : Val → Val → Val
  | .int a, .int b => .int (a + b)
  | a, b => .str (a.toStr ++ b.toStr)

/-- An expression in a scope, with the parameters `loc` of the function that contains it. -/
def Run.evalE (R : Run) (s : Scope) (loc : List (String × Val)) : Expr → RP Val Val
  | .undef => .pure .undef
  | .bool b => .pure (.bool b)
  | .int n => .pure (.int n)
  | .str x => .pure (.str x)
  | .var x => match loc.lookup x with
    | some v => .pure v
    | none => match R.bnd s x with
      | some b => R.read b
      | none => .pure .undef
  | .mem e k => (R.evalE s loc e).bind (R.readMem k)
  | .add a b => (R.evalE s loc a).bind (fun x => (R.evalE s loc b).bind (fun y => .pure (x.plus y)))
  | .eq a b => (R.evalE s loc a).bind (fun x => (R.evalE s loc b).bind (fun y => .pure (.bool (decide (x = y)))))

/-! ## The graph of the program -/

/-- The function of a derived (sec-createderived): its reads are Gets; a derived reads deriveds with a
    smaller number, and the variables without a rune that it reads are constants. -/
def toProg (n : Nat) : RP Val Val → SvelteReactivity.Prog Val
  | .pure v => .pure v
  | .read (.der j) k => if j < n then .read (.der j) (fun v => toProg n (k v)) else .pure .undef
  | .read (.src i) k => .read (.src i) (fun v => toProg n (k v))
  | .plain i k => .read (.src i) (fun v => toProg n (k v))

/-- The function of derived `d`: the argument of `$derived` at its position. -/
def Run.derFn (R : Run) (d : Nat) : SvelteReactivity.Prog Val :=
  let c := d / R.p.width
  let s := if c < R.p.mods.length then Scope.mod c else .inst (c - R.p.mods.length)
  match (R.items s)[d % R.p.width]? with
  | some (.decl _ .derived _ (.e x) _) => toProg d (R.evalE s [] x)
  | _ => .pure .undef

/-- The effects of an instance of a component: a render effect for each text of the template
    (sec-text), and the effects that its script creates (sec-createusereffect). -/
def Comp.effects (c : Comp) : List (Kind × Expr) :=
  c.texts.map (Kind.render, ·) ++
    c.items.filterMap (fun it => match it with | .effect e => some (Kind.user, e) | _ => none)

/-- The effects that the script of a module creates in effect roots (sec-effect-root). -/
def modEffects (its : List Item) : List (Kind × Expr) :=
  its.filterMap (fun it => match it with | .effect e => some (Kind.user, e) | _ => none)

/-- The scope whose effects have the numbers of the block `i`: the instance `i`, or, after the instances
    of the run, a module. -/
def Run.owner (R : Run) (i : Nat) : Scope :=
  if i < R.insts.length then .inst i else .mod (i - R.insts.length)

/-- The effects of a scope: of an instance (`Comp.effects`) or of the script of a module. -/
def Run.scopeEffects (R : Run) : Scope → List (Kind × Expr)
  | .inst i => match R.p.comp (R.modOf i) with
    | some c => c.effects
    | none => []
  | .mod m => modEffects (R.p.items m)

/-- The effects of the block `i`. -/
def Run.effects (R : Run) (i : Nat) : List (Kind × Expr) := R.scopeEffects (R.owner i)

/-- The number of effects of a module: those of its script and those of an instance of its component. -/
def Module.effects (M : Module) : Nat :=
  (modEffects M.items).length + (match M.comp with | some c => c.effects.length | none => 0)

/-- The number of effects reserved for a block: at least that of every instance and of every module. -/
def Program.span (P : Program) : Nat := 1 + (P.mods.map Module.effects).sum

/-- The program of effect `e`: the `e % span`-th effect of the block `e / span`. -/
def Run.prog (R : Run) (e : Nat) : RP Val Val := match (R.effects (e / R.p.span))[e % R.p.span]? with
  | some (_, x) => R.evalE (R.owner (e / R.p.span)) [] x
  | none => .pure .undef

/-- The graph of the machine of Annex D.1 for a run. An effect only reads: it outputs the value of its
    expression. -/
def Run.graph (R : Run) : Graph Val where
  fn := R.derFn
  eff e := (R.prog e).toEff (fun _ => true)
  nEff := (R.insts.length + R.p.mods.length) * R.p.span
  kind e := match (R.effects (e / R.p.span))[e % R.p.span]? with
    | some (k, _) => k
    | none => .user

end SvelteRender.Pkg01SourceText05
