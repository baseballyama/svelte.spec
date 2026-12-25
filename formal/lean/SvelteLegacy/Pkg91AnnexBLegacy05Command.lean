/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-05): the subcommand `legacy-each-item` of
  `svelte-model` (sec-annex-d-core-executable). It runs `Cfg.mount` and `Cfg.step` with the
  classification of the specification (`specCfg`), on which the theorems of
  `Pkg91AnnexBLegacy05Proofs` are stated.

  Input: { "comp": Comp, "steps": [[k, value], ...] }: the component, and for each step the number
  of the control in document order and the value typed if it is an input.
  Output: { "error": code } when OrderReactiveStatements reports a cycle, and otherwise
  { "state": [name, ...], "sets": [[binding, ...], ...], "html": the initial markup,
    "phases": [{ "ok", "logs", "shown", "changed" }, ...] }
  with one phase for the instantiation and one for each step: whether nothing threw, the runs of
  the statements `$: console.log(i, e)` as [i, value], the values of the texts and inputs in
  document order, and the instance bindings that were invalidated. `sets` lists
  EachCollectionBindings of every each block of the template.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteLegacy.Pkg91AnnexBLegacy05

namespace SvelteLegacy.Pkg91AnnexBLegacy05

open Lean (Json FromJson ToJson toJson)

deriving instance FromJson for Val
deriving instance FromJson for Expr
deriving instance FromJson for Acc
deriving instance FromJson for DKind
deriving instance FromJson for Decl
deriving instance FromJson for Stmt
deriving instance FromJson for Rhs
deriving instance FromJson for Op
deriving instance FromJson for Tpl
deriving instance FromJson for Comp

/-- The input of `legacy-each-item`. -/
structure Input where
  comp : Comp
  steps : List (Nat × Val)
deriving FromJson

/-- A value as JSON. -/
def Val.json : Val → Json
  | .undef => Json.null
  | .num n => toJson n
  | .str s => Json.str s
  | .fn k => Json.mkObj [("fn", toJson k)]
  | .ref r => Json.mkObj [("ref", toJson r)]

/-- The text that a value renders as (sec-stringifytextvalue; objects do not occur in the
    generated tests). -/
def Val.text : Val → String
  | .undef => ""
  | .num n => toString n
  | .str s => s
  | .fn _ => "[function]"
  | .ref _ => "[object Object]"

/-- The markup of a DOM. -/
def html : Tpl → Dom → String
  | .text _ nx, .leaf v nd => "<i>" ++ (v.getD .undef).text ++ "</i>" ++ html nx nd
  | .button _ nx, .btn nd => "<button>x</button>" ++ html nx nd
  | .input _ _ nx, .leaf v nd => "<input value=\"" ++ (v.getD .undef).text ++ "\">" ++ html nx nd
  | .each _ _ _ b nx, .each _ its nd =>
    String.join (its.map fun x => html b x.2) ++ html nx nd
  | _, _ => ""

/-- The runs of the logging statements of a trace segment. -/
def Cfg.logs (g : Cfg) (h : Heap) (seg : List (RStmt × (String → VV))) : List Json :=
  seg.filterMap fun (r, env) => match g.c.stmts[r.id]? with
    | some (.log e) => some (Json.arr #[toJson r.id, ((evalT (g.rho env) h [] e).getD .undef).json])
    | _ => none

/-- A binding as JSON. -/
def Bind.json : Bind → Json
  | .inst n => Json.str n
  | .ctx p n => Json.arr #[toJson p, Json.str n]

/-- The names of the instance bindings. -/
def Comp.names (c : Comp) : List String :=
  dedup (c.decls.map (·.name) ++ c.lhs)

/-- One phase of the output. -/
def Cfg.phase (g : Cfg) (m0 : Option MState) (m : MState) : Json :=
  let n0 := (m0.map (·.rs.trace.length)).getD 0
  let env0 := (m0.map (·.rs.env)).getD m.rs.env
  Json.mkObj [
    ("ok", toJson m.ok),
    ("logs", Json.arr (g.logs m.heap (m.rs.trace.drop n0)).toArray),
    ("shown", Json.arr ((leaves g.c.tpl [0] [] m.dom).map
      fun x => ((x.2.2.getD .undef).json)).toArray),
    ("changed", toJson (g.c.names.filter (changed env0 m.rs.env)))]

/-- `svelte-model legacy-each-item`. -/
def runLegacyEachItem (j : Json) : Except String Json := do
  let inp ← (FromJson.fromJson? j : Except String Input)
  let c := inp.comp
  match orderReactiveStatements c.rstmts with
  | .error e => pure (Json.mkObj [("error", Json.str e)])
  | .ok _ =>
    let g := specCfg c
    let m0 := g.mount
    let (_, phases) := inp.steps.foldl (fun (acc : MState × List Json) s =>
      let m := g.step acc.1 s.1 s.2
      (m, acc.2 ++ [g.phase (some acc.1) m])) (m0, [g.phase none m0])
    pure <| Json.mkObj [
      ("state", toJson (c.names.filter (isLegacyState c))),
      ("sets", Json.arr (c.blocks.map fun (f, outer) =>
        Json.arr ((c.eachCollectionBindings f outer).map Bind.json).toArray).toArray),
      ("html", Json.str (html c.tpl m0.dom)),
      ("phases", Json.arr phases.toArray)]

/-- The subcommand `legacy-each-item`. -/
def legacyEachItem : SvelteCore.Command :=
  { name := "legacy-each-item",
    summary := "assignment, mutation and bind: of each block items in a legacy component (sec-legacy-each-item-assignment)",
    run := runLegacyEachItem }

end SvelteLegacy.Pkg91AnnexBLegacy05
