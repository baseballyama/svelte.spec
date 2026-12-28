/-
  Annex D.6 (SvelteRender), package 00-front-21: the subcommand `pkg-00-front-21` of `svelte-model`: the compilation of the
  Svelte modules of a program from their whole syntax trees, and its run.

  Input: `{"modules": [{"name", "stms", "span", "side", "ignored", "attrs", "quiet", "typed", "ts"}], "compileOptions", "ops", "bound"}`, or an array
  of such objects. `stms` are items with trees of `J`; for a `.svelte.ts` module, `typed` are the items with trees of `TJ`, from which
  the command takes the types (`TMod.strip`), and `ts` are those of another converter, with trees of `Ts`, whose erasure must
  agree with the result. `ops` are calls of functions that
  the entry, the first module, exports, and flushes.

  Output: `{"rejected", "codes"}`; or `{"steps", "keys", "warnings", "same"}`: the output of the program after its start and after
  each operation, the names of the exports of the entry, and the runtime warnings. What runs is the output of `Mod.compile` as plain
  ECMAScript (`Info.js`). `same` says whether the run of the source by the rules of this document gives the same, as
  `module_compiles` proves for the behaviors.
-/
import SvelteRender.Pkg00Front21Host
import SvelteRender.Pkg00Front21Types
import SvelteCore.Command

namespace SvelteRender.Pkg00Front21.Cmd

open Lean
open SvelteCore (Span)
open SvelteStatic (OptValue)
open SvelteStatic.Es (Es)
open SvelteStatic.Pkg00Front14 (Stm TStm TSource)

deriving instance FromJson for RtOp
deriving instance FromJson for J
deriving instance FromJson for TJ
deriving instance FromJson for TItem

/-- A module of the input. -/
structure File where
  name : String
  /-- The module without types; none if it has TypeScript syntax that is not erasable. -/
  mod : Option Mod
  ts : Option TSource

def field {α : Type} [FromJson α] (j : Json) (k : String) (d : α) : Except String α :=
  match j.getObjVal? k with
  | .ok Json.null | .error _ => pure d
  | .ok v => fromJson? v

def fileOf (j : Json) : Except String File := do
  let name : String ← fromJson? (← j.getObjVal? "name")
  let span : Span ← fromJson? (← j.getObjVal? "span")
  let ignored : List Span ← field j "ignored" []
  let attrs : List (Span × List (String × String)) ← field j "attrs" []
  let quiet : List Span ← field j "quiet" []
  let side ← match j.getObjVal? "side" with
    | .ok Json.null | .error _ => pure {}
    | .ok v => SvelteStatic.Unified.SideTable.ofJson v
  let ts : Option (List TStm) ← field j "ts" none
  let typed : Option (List TItem) ← field j "typed" none
  match typed with
  | none => return ⟨name, some ⟨← fromJson? (← j.getObjVal? "stms"), span, side, ignored, attrs, quiet⟩, none⟩
  | some l =>
    let t : TMod := ⟨l, span, side, ignored, attrs, quiet⟩
    return ⟨name, t.strip, ts.map fun l => ⟨l, span, side⟩⟩

/-- The module without the erasable TypeScript syntax, if both converters agree on it. -/
def File.erased (f : File) : Option Mod :=
  match f.mod, f.ts with
  | m, none => m
  | none, _ => none
  | some m, some t => match t.erase with
    | some s => if (toJson s.stms).compress == (toJson m.source.stms).compress then some m else none
    | none => none

/-- Compile and run one program. -/
def runOne (j : Json) : Except String Json := do
  let files ← (← (← j.getObjVal? "modules").getArr?).toList.mapM fileOf
  let co : OptValue ← field j "compileOptions" (.object [])
  let ops : List Host.TestOp ← field j "ops" []
  let bound : Nat ← field j "bound" 200
  if let some f := files.find? fun f => f.erased.isNone then
    return Json.mkObj [("unerased", toJson f.name),
      ("model", toJson ((f.ts.bind (·.erase)).map (·.stms))), ("tree", toJson (f.mod.map (·.source.stms)))]
  let files := files.filterMap fun f => f.erased.map fun m => (f.name, m)
  let mut code : List Host.Module := []
  for (name, m) in files do
    match m.compile co [] with
    | .rejected cs => return Json.mkObj [("rejected", toJson name), ("codes", toJson (cs.map (·.1)))]
    | .accepted r _ => code := code ++ [{ name, code := r, info := Info.js }]
  let source : List Host.Module := files.map fun (name, m) => { name, code := m.record, info := m.info (optsOf co) }
  let out ← Host.runProgram code bound (optsOf co).server ops
  let same := match Host.runProgram source bound (optsOf co).server ops with
    | .ok o => o == out
    | .error _ => false
  return Json.mkObj [("steps", toJson out.1), ("keys", toJson out.2.1), ("warnings", toJson out.2.2), ("same", toJson same)]

/-- The subcommand `pkg-00-front-21` (sec-annex-d-core-executable). -/
def command : SvelteCore.Command where
  name := "pkg-00-front-21"
  summary := "the compilation of Svelte modules from their whole ECMAScript syntax trees and the run of the output " ++
    "(input: {modules, compileOptions, ops, bound} or an array)"
  run := fun j => match j with
    | .arr xs => return .arr (← xs.mapM fun x => match runOne x with
      | .ok r => pure r
      | .error e => pure (Json.mkObj [("error", toJson e)]))
    | _ => runOne j

end SvelteRender.Pkg00Front21.Cmd
