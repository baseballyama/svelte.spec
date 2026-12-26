/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-08): the subcommand `legacy-prop-forms` of
  `svelte-model` (sec-annex-d-core-executable). It runs `mount` and `step` of `Pkg91AnnexBLegacy08`, on
  which the theorems are stated (`runSegs_state`).

  Input: a list of { "comp", "attrs", "content", "env", "watch", "ops" }.
  Output: a list of { "wf", "props", "exports", "accessors", "segments" }: whether the program is
  well-formed (`Prog.WF`), the classification of its script, and the events of `mount` and of each
  operation.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteLegacy.Pkg91AnnexBLegacy08

namespace SvelteLegacy.Pkg91AnnexBLegacy08

open Lean (Json FromJson ToJson toJson)

/-- An execution: the last state and the events of each operation. -/
def runSegs (P : Prog) : St → List Op → St × List (List Ev)
  | st, [] => (st, [])
  | st, op :: ops =>
    let st' := step P st op
    let r := runSegs P st' ops
    (r.1, st'.log.drop st.log.length :: r.2)

/-- The command runs the machine on which the theorems are stated. -/
theorem runSegs_state (P : Prog) : ∀ (ops : List Op) (st : St), (runSegs P st ops).1 = steps P st ops
  | [], _ => rfl
  | op :: ops, st => runSegs_state P ops (step P st op)

/-- An input of the command. `env` are the initial values of the bindings of the parent. -/
structure Input where
  comp : Comp
  attrs : List Attr
  content : Bool
  env : List Val
  watch : List Nat
  ops : List Op
deriving FromJson

def Input.prog (i : Input) : Prog :=
  { comp := i.comp, attrs := i.attrs, content := i.content, env := fun x => (i.env[x]?).getD .undef,
    watch := i.watch }

def Input.run (i : Input) : Json :=
  let P := i.prog
  let m := mount P
  Json.mkObj
    [("wf", toJson (decide P.WF)),
     ("props", toJson (P.props.map fun d => (d.localName, d.prop))),
     ("exports", toJson P.exports),
     ("accessors", toJson P.hasAccessors),
     ("segments", toJson (m.log :: (runSegs P m i.ops).2))]

/-- The subcommand `legacy-prop-forms`. -/
def legacyPropForms : SvelteCore.Command :=
  { name := "legacy-prop-forms",
    summary := "prop declaration forms, exports and their bindings, $$props and $$restProps, accessors (sec-legacy-props-declarations, sec-legacy-dollar-props, sec-legacy-accessors)",
    run := fun j => do
      let is ← (FromJson.fromJson? j : Except String (List Input))
      pure (Json.arr (is.map Input.run).toArray) }

end SvelteLegacy.Pkg91AnnexBLegacy08
