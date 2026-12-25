/-
  Annex D.5 (SvelteStatic), package 03-scoping-04: the subcommand `check-stores` of `svelte-model`
  (sec-annex-d-core-executable): what every reference of a component whose name starts with `$`
  denotes, and the diagnostics of a component or of a Svelte module.

  Input: one object, or an array of objects.

  * A component: the fields of the input of `check-ext` (`component`, `syntax`, `static`, `options`,
    and `es`, the groups of ECMAScript syntax trees). Output: `mode`; `diagnostics`, the diagnostics
    of `storeCheck`; `references`, the references whose name starts with `$`, with their spans, places
    and `meaning` (`store` with the store name and the span of its declaration, null for the global
    reference; `rune`; `binding`; `global`); and `hypotheses`: `apart` (`refsApart`, which gives the
    hypothesis `Alone` of the theorems) and `initsOk` (the initializers of the declarations of the
    scripts are in the table).
  * A module: `{"module": ...}`, the input of `check-module-unified`. Output: `diagnostics`, those of
    `moduleCheck`, and `hypotheses`: `apart` (`onlyNameAt` for every reference).
-/
import SvelteStatic.Pkg03Scoping04Trees
import SvelteStatic.UnifiedCommand
import SvelteStatic.Pkg01SourceText01Command

namespace SvelteStatic.Pkg03Scoping04

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText01

/-- The JSON form of what a reference denotes. -/
def Meaning.toJson : Meaning → Lean.Json
  | .binding b => .mkObj [("kind", "binding"), ("name", .str b.name), ("at", Lean.toJson b.span)]
  | .store s d => .mkObj [("kind", "store"), ("name", .str s),
      ("at", match d with | some b => Lean.toJson b.span | none => .null)]
  | .rune n => .mkObj [("kind", "rune"), ("name", .str n)]
  | .global n => .mkObj [("kind", "global"), ("name", .str n)]

/-- The place of a reference in the output. -/
def placeName : Place → String
  | .moduleScript => "module"
  | .instanceScript => "instance"
  | .template => "template"

/-- The output of `check-stores` for a component. -/
def runStoresComponent (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let gs : List PlacedGroup ← fieldD j "es" []
  let (t, s, o, c) := (i.«syntax», i.«static», i.options, i.component)
  let c' := scopeComponent gs c
  let (syn, st) := (uSyn gs t, storeSt gs t s)
  let refs := ((slotRefs syn st c').filter (·.name.startsWith "$")).map fun r =>
    Lean.Json.mkObj [("name", .str r.name), ("span", Lean.toJson r.ref.span),
      ("place", .str (placeName r.occ.place)), ("meaning", (meaning syn st o c' r).toJson)]
  return .mkObj
    [("mode", Lean.toJson ((storeCtx gs t s o c).mode)),
     ("diagnostics", .arr ((storeCheck gs t s o c).map Diagnostic.toJson).toArray),
     ("references", .arr refs.toArray),
     ("hypotheses", .mkObj [("apart", Lean.toJson (refsApart (storeCtx gs t s o c))),
       ("initsOk", Lean.toJson (initsOk gs t c))])]

/-- The output of `check-stores` for one input. -/
def runStoresOne (j : Lean.Json) : Except String Lean.Json :=
  match j.getObjVal? "module" with
  | .ok v => do
    let m : ModuleInput ← Lean.fromJson? v
    return .mkObj [("diagnostics", .arr ((moduleCheck m).map UDiag.toJson).toArray),
      ("hypotheses", .mkObj [("apart", Lean.toJson ((refs (analyze m.roots)).all fun r =>
        onlyNameAt m r.name r.sp))])]
  | .error _ => runStoresComponent j

/-- The subcommand `check-stores` (sec-annex-d-core-executable). -/
def checkStoresCommand : Command where
  name := "check-stores"
  summary := "what every dollar reference of a component denotes (a store subscription and its " ++
    "store, a rune, a binding or a global), and the diagnostics of the component or of a Svelte " ++
    "module (input: the fields of check-ext, or {\"module\": the input of check-module-unified}; " ++
    "or an array of them)"
  run := runEach runStoresOne

/-- The subcommands of `svelte-model` that this package provides. -/
def commands : List Command := [checkStoresCommand]

end SvelteStatic.Pkg03Scoping04
