/-
  Annex D.10 (SvelteStdlib), work package 00-front-10: the subcommand `runtime-exports` of
  `svelte-model` (sec-annex-d-core-executable). It runs `namespaceOf` and `typeofExport` of
  Pkg00Front10.lean, which the theorems are about, on the reference runtime.

  Input: { "conditions": [string, ...], "types": [[specifier, name], ...], "names": [specifier, ...] }
  Output: { "types": [string | null, ...], "names": [[string, ...] | null, ...] }
    `types` is `typeof` of each export and `names` the names of each namespace, in no particular
    order; null: the package has no such module.
  With { "graph": true } the output is the module graph, with { "exports": true } the conditional
  exports of the package, both in the form of tools/lean-packages/lib/runtime-graph.js; with
  { "table": true } it is the table of the clause, [[module, [name, ...], profile], ...], and with
  { "modules": true } the other public modules, [[specifier, [[name, type], ...]], ...].
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteStdlib.Pkg00Front10

namespace SvelteStdlib
namespace Pkg00Front10
namespace Cmd

open Lean

/-- The JSON form of a kind (sec-annex-d-core-executable). -/
def kindJ : Kind → Json
  | .fn => "fn"
  | .cls => "cls"
  | .obj => "obj"
  | .host x => .str ("host:" ++ x)
  | .val => "val"

/-- The JSON form of an export entry (sec-annex-d-core-executable). -/
def declJ : Decl → Json
  | .loc n l k => .arr #["loc", n, l, kindJ k]
  | .from_ n m i => .arr #["from", n, m, i]
  | .star m => .arr #["star", m]

/-- A list as a JSON array (sec-annex-d-core-executable). -/
def arr {α : Type} (f : α → Json) (l : List α) : Json := .arr (l.map f).toArray

/-- The subcommand `runtime-exports` (sec-conformance-runtime-exports). -/
def exportsCmd (j : Json) : Except String Json := do
  let has (k : String) : Bool := match j.getObjVal? k with
    | .ok (.bool true) => true
    | _ => false
  if has "graph" then return arr (fun (m, ds) => .arr #[.str m, arr declJ ds]) reference.graph
  if has "exports" then
    return arr (fun (s, es) => .arr #[.str s, arr (fun (c, t) => .arr #[.str c, .str t]) es]) reference.exports_
  if has "table" then return arr (fun r => .arr #[.str r.spec, arr .str r.names, .str r.profile.name]) table
  if has "modules" then
    return arr (fun (s, xs) => .arr #[.str s, arr (fun (x, t) => .arr #[.str x, .str t]) xs]) otherModules
  let cs ← j.getObjValAs? (List String) "conditions"
  let types ← j.getObjValAs? (List (List String)) "types"
  let names ← j.getObjValAs? (List String) "names"
  let ts ← types.mapM fun
    | [s, x] => pure (((typeofExport reference cs s x).map Json.str).getD .null)
    | _ => throw "types: expected [specifier, name]"
  return Json.mkObj [("types", .arr ts.toArray),
    ("names", arr (fun s => ((namespaceOf reference cs s).map (arr (Json.str ·.1))).getD .null) names)]

end Cmd

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "runtime-exports",
     summary := "the names and types of the exports of the public modules under a list of export conditions (sec-conformance-runtime-exports)",
     run := Cmd.exportsCmd }]

end Pkg00Front10
end SvelteStdlib
