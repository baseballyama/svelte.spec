/-
  Annex D.6 (SvelteRender), package 00-front-21: a Svelte module, its evaluation, and its compilation
  (conformance.compiler.module, sec-svelte-modules).

  `Rec` is the Source Text Module Record of ECMA-262 16.2.1.6: the requested modules, the import entries, the
  indirect and the star exports, the local exports, and the code. `Mod.record` reads it from the items of a module, and
  `evMod` is the linking and evaluation of a module (ECMA-262 16.2.1.6.4, 16.2.1.6.5). `Mod.compile` accepts or
  rejects the module with the rules of package 00-front-14, and gives the record of the output. A `.svelte.ts` module is in
  Pkg00Front21Types.lean.
-/
import SvelteRender.Pkg00Front21Theorems
import SvelteRender.Pkg00Front21Static
import SvelteStatic.Pkg00Front14Source

namespace SvelteRender.Pkg00Front21

open SvelteCore (Span JsLiteral Ident VarKind Rune)
open SvelteStatic.Es (Es Key FnKind MethodKind)
open SvelteStatic.Unified (UDiag SideTable)
open SvelteStatic.Pkg00Front14 (Imported Stm Source TSource Outcome Acceptable)

/-- A Svelte module: its items with whole syntax trees, its span, the facts of the parser that the static rules read
  (`SideTable`), the spans of the nodes to which a `svelte-ignore state_snapshot_uncloneable` comment applies, and the
  import attributes (`with { type: 'json' }`) of the items that have some, by the span of the item; `quiet` is `ignored` for `svelte-ignore
  await_reactivity_loss`. -/
structure Mod where
  stms : List (Stm J)
  span : Span
  side : SideTable := {}
  ignored : List Span := []
  attrs : List (Span × List (String × String)) := []
  quiet : List Span := []
deriving Inhabited

/-- An item with another kind of trees. -/
def mapStm {α β : Type} (f : α → β) : Stm α → Stm β
  | .plain a => .plain (f a)
  | .importDecl s i sp => .importDecl s i sp
  | .exported a => .exported (f a)
  | .exportList l sp => .exportList l sp
  | .exportFrom s l sp => .exportFrom s l sp
  | .exportStar s a sp => .exportStar s a sp
  | .exportDefault a => .exportDefault (f a)

/-- The module that the static rules read. -/
def Mod.source (m : Mod) : Source := ⟨m.stms.map (mapStm toEs), m.span, m.side⟩

/-- A module record (ECMA-262 16.2.1.6): `imports` are local names with the module and the import; `indirect` are
  exported names with the module and the import; `stars` the modules of `export *`; `exports` are the exported names with an
  expression for the current value; `extra` are names of the code that no declaration of it declares (`*default*`). -/
structure Rec where
  requests : List Request
  imports : List (String × Request × Imported)
  indirect : List (String × Request × Imported)
  stars : List Request
  exports : List (String × J)
  extra : List String
  body : List J
deriving Inhabited

/-- The local name of a default export, and its code (ECMA-262 16.2.3): a declaration keeps its name; the value of an
  expression is that of the binding `*default*`. A declaration without a name has the name `""` here. -/
def defaultOf : J → String × J
  | .func fi ps b sp => if fi.kind = .declaration then (fi.id.elim "" (·.name), .func fi ps b sp)
      else ("*default*", .expr (.init "*default*" (.func fi ps b sp)) sp)
  | .cls true i inf s ms sp => (i.elim "" (·.name), .cls true i inf s ms sp)
  | e => ("*default*", .expr (.init "*default*" e) noSpan)

/-- The export of the local name `x` as `n`. -/
def localExport (x n : String) : String × J := (n, .ident x noSpan)

/-- What an item adds to the record; `at_` gives the import attributes of the item with a span. -/
def recOf (at_ : Span → List (String × String)) : Stm J → Rec
  | .plain a => ⟨[], [], [], [], [], [], [a]⟩
  | .importDecl s specs sp => ⟨[⟨s, at_ sp⟩], specs.map fun p => (p.2.name, ⟨s, at_ sp⟩, p.1), [], [], [], [], []⟩
  | .exported a => ⟨[], [], [], [], (varOf a ++ lexOf a).map fun x => localExport x x, [], [a]⟩
  | .exportList l _ => ⟨[], [], [], [], l.map fun p => localExport p.1.name p.2.1, [], []⟩
  | .exportFrom s l sp => ⟨[⟨s, at_ sp⟩], [], l.map fun p => (p.2, ⟨s, at_ sp⟩, .name p.1 false), [], [], [], []⟩
  | .exportStar s none sp => ⟨[⟨s, at_ sp⟩], [], [], [⟨s, at_ sp⟩], [], [], []⟩
  | .exportStar s (some n) sp => ⟨[⟨s, at_ sp⟩], [], [(n, ⟨s, at_ sp⟩, .namespace_)], [], [], [], []⟩
  | .exportDefault a => ⟨[], [], [], [], [localExport (defaultOf a).1 "default"],
      if (lexOf a).isEmpty then [(defaultOf a).1] else [], [(defaultOf a).2]⟩

/-- The records of the items together. -/
def Rec.append (a b : Rec) : Rec :=
  ⟨a.requests ++ b.requests, a.imports ++ b.imports, a.indirect ++ b.indirect, a.stars ++ b.stars,
    a.exports ++ b.exports, a.extra ++ b.extra, a.body ++ b.body⟩

/-- **The module record of a module** (ECMA-262 16.2.1.7.1 ParseModule). -/
def Mod.record (m : Mod) : Rec := (m.stms.map (recOf fun sp => (m.attrs.lookup sp).getD [])).foldr Rec.append ⟨[], [], [], [], [], [], []⟩

section
variable {V : Type} [Dom V]

/-- The operations `f x` for the elements of a list, in order. -/
def each {α : Type} (f : α → M V Unit) : List α → M V Unit
  | [] => pure ()
  | x :: xs => do
    f x
    each f xs

/-- The import bindings (ECMA-262 9.1.1.5.5 CreateImportBinding). -/
def enterImports : List (String × Request × Imported) → M V (List (String × V))
  | [] => pure []
  | (x, m, i) :: xs => do
    let c ← op (.importCell m i) []
    pure ((x, c) :: (← enterImports xs))

/-- **The linking and the evaluation of a module** (ECMA-262 16.2.1.6): the requested modules are loaded, the imported
  names are the bindings of the other modules, the bindings of the code are made and its functions created, every
  exported name gets the function that reads its current value; when all modules are linked, the code is evaluated. An
  import of a state variable reads it, too: the function is evaluated by the rules of `κ`. -/
def evMod (κ : Info) (n : Nat) (r : Rec) : Tr V := runM do
  each (fun m => do let _ ← op (.request m) []; pure ()) r.requests
  let is ← enterImports r.imports
  each (fun p => do let _ ← op (.reexport p.2.1 p.2.2 p.1) []; pure ()) r.indirect
  each (fun m => do let _ ← op (.reexportAll m) []; pure ()) r.stars
  let t ← op (.newCell "this") []
  let _ ← op .initCell [t, Dom.undef]
  let ρ : Env V := { vars := is, this := t, fn := Dom.undef, nt := Dom.undef, home := Dom.undef }
  let ρ := ρ.adds (← enter .newVar (varL r.body))
  let ρ := ρ.adds (← enter .newCell (r.extra ++ lexL r.body))
  hoist κ n r.body ρ
  each (fun p => do
    let f ← arrowFn thunkInfo (fun ρ => do (← ev κ n .norm p.2 ρ).get) ρ
    let _ ← op (.export p.1) [f]
    pure ()) r.exports
  let _ ← op .linked []
  evL κ n r.body ρ
  pure Dom.undef

end

/-! ## The compilation -/

/-- The compilation of a module record: its code, and the expressions of its exports. -/
def compRec (κ : Info) (r : Rec) : Rec :=
  { r with exports := r.exports.map fun p => (p.1, comp κ .norm p.2), body := compL κ .norm r.body }

/-- The output of a compilation: the module is rejected with the codes of its errors, or it is accepted, with the
  record of its output and its warnings. -/
inductive Output where
  | rejected (codes : List (String × Option Span))
  | accepted (code : Rec) (warnings : List UDiag)
deriving Inhabited

/-- The answers of the static semantics for the module `m`. -/
def Mod.info (m : Mod) (o : Opts) : Info := infoOf m.source.syntax.roots m.ignored m.quiet o

/-- The options that change the output of a module: `dev`, `generate: 'server'` and `experimental.async`. -/
def optsOf (co : SvelteStatic.OptValue) : Opts where
  dev := match co.get "dev" with | .bool b => b | _ => false
  server := match co.get "generate" with | .string "server" => true | _ => false
  async := SvelteStatic.Pkg00Front14.asyncOn co

/-- **The compilation of a Svelte module** (conformance.compiler.module): the options are validated and the module is
  checked by the function of package 00-front-14; an accepted module is compiled. `f` is the filename as the static rules
  read it. -/
def Mod.compile (m : Mod) (co : SvelteStatic.OptValue) (f : List String) : Output :=
  match m.source.compile co f with
  | .rejected cs => .rejected cs
  | .accepted _ ds => .accepted (compRec (m.info (optsOf co)) m.record) ds

/-! ## The theorems -/

section
variable {V : Type} [Dom V]

omit [Dom V] in
theorem each_congr {α β : Type} (f : α → M V Unit) (g : β → M V Unit) (h : β → α) (hf : ∀ x, f (h x) = g x) :
    ∀ xs : List β, each f (xs.map h) = each g xs
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, each, hf, each_congr f g h hf xs]

/-- The output of the compilation of a module record behaves as the record does by the rules of this document. -/
theorem evMod_compRec (κ : Info) (n : Nat) (r : Rec) : evMod (V := V) .js n (compRec κ r) = evMod κ n r := by
  have hn : ∀ (e : J) (ρ : Env V), ev .js n .norm (comp κ .norm e) ρ = ev κ n .norm e ρ :=
    fun e => ev_comp κ n e .norm rfl
  have he : ∀ ρ : Env V, each (fun p : String × J => do
      let f ← arrowFn thunkInfo (fun ρ => do (← ev .js n .norm p.2 ρ).get) ρ
      let _ ← op (.export p.1) [f]
      pure ()) (r.exports.map fun p => (p.1, comp κ .norm p.2)) = each (fun p => do
      let f ← arrowFn thunkInfo (fun ρ => do (← ev κ n .norm p.2 ρ).get) ρ
      let _ ← op (.export p.1) [f]
      pure ()) r.exports := fun ρ => each_congr _ _ _ (fun p => by simp only [hn]) _
  simp only [evMod, compRec, varL_comp, lexL_comp, hoist_comp, evL_comp, he]

/-- **[conformance.compiler.module]** for a Svelte module of the whole of ECMAScript (`.svelte.js`).

  * It is accepted if and only if no rule that conformance.compiler.reject requires applies to it (`Acceptable`: the options
    have no fault, every exported local name is declared, no rule of `EarlyError`).
  * The output of an accepted module, evaluated as ECMAScript with calls of the runtime (`Info.js`), has the semantics that
    this document defines for the module (`Mod.info`, `evMod`): the same behavior, as a tree of operations, for every type
    of values, every engine and runtime, and every bound of the loops. -/
theorem module_compiles (m : Mod) (co : SvelteStatic.OptValue) (f : List String) :
    ((∃ r ds, m.compile co f = .accepted r ds) ↔ Acceptable m.source co) ∧
      ∀ r ds, m.compile co f = .accepted r ds → ∀ (V : Type) [Dom V] (n : Nat),
        evMod (V := V) .js n r = evMod (m.info (optsOf co)) n m.record := by
  constructor
  · rw [← SvelteStatic.Pkg00Front14.compile_accepted (f := f)]
    unfold Mod.compile
    cases m.source.compile co f <;> simp
  · intro r ds h V _ n
    unfold Mod.compile at h
    split at h
    · cases h
    · cases h; exact evMod_compRec _ n _

end

end SvelteRender.Pkg00Front21
