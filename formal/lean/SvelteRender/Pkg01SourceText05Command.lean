/-
  Annex D.6 (SvelteRender), package 01-source-text-05: the subcommand `component-modules` of
  `svelte-model` (sec-annex-d-core-executable): a run of a program of component modules, Svelte modules
  and JavaScript modules.

  Input: `{"p": Program, "insts": [module of each instance], "host": module, "ops": [Op]}`, in the
  JSON form that Lean derives for the types of `Pkg01SourceText05.lean` and
  `Pkg01SourceText05Machine.lean`.
  Output: `{"steps": [{"trace", "shown"}], "keys": [names], "exports": [names]}`: after the start and
  after each operation, the events since the last step (`["item", scope, k]`, `["log", v]`,
  `["out", instance, effect, v]`, `["modout", module, effect, v]`) and the last output of the effects of every instance; the names of the
  namespace object of every module; the names of the instance exports of every module.
  A run that creates another list of instances than `insts` is an error.
-/
import SvelteRender.Pkg01SourceText05Machine
import SvelteCore.Command

namespace SvelteRender.Pkg01SourceText05.Cmd

open Lean SvelteRender.Pkg01SourceText05

deriving instance FromJson for Scope
deriving instance FromJson for Expr
deriving instance FromJson for Init
deriving instance FromJson for Act
deriving instance FromJson for Stmt
deriving instance FromJson for Rune
deriving instance FromJson for Item
deriving instance FromJson for Comp
deriving instance FromJson for Module
deriving instance FromJson for Program
deriving instance FromJson for Op

/-- The input of `component-modules` (sec-annex-d-core-executable). -/
structure Input where
  p : Program
  insts : List Nat
  host : Nat
  ops : List Op
deriving FromJson

/-- An event of the trace (sec-annex-d-core-executable). -/
def trJson (R : Run) : Tr → Json
  | .item (.mod m) k => toJson [Json.str "item", toJson m, Json.str "module", toJson k]
  | .item (.inst i) k => toJson [Json.str "item", toJson (R.modOf i), Json.str "instance", toJson k]
  | .log v => toJson [Json.str "log", toJson v.toStr]
  | .out e v => match R.owner (e / R.p.span) with
    | .inst i => toJson [Json.str "out", toJson i, toJson (e % R.p.span), toJson v.toStr]
    | .mod m => toJson [Json.str "modout", toJson m, toJson (e % R.p.span), toJson v.toStr]

/-- The worlds of a run after the start and after each operation, in order
    (sec-annex-d-core-executable). -/
def worlds (R : Run) : World → List Op → List World
  | w, [] => [w]
  | w, op :: ops => w :: worlds R (perform R w op) ops

/-- The last world of the command is the world that the theorems are about. -/
theorem worlds_last (R : Run) : ∀ (ops : List Op) (w : World),
    (worlds R w ops).getLast? = some (ops.foldl (perform R) w)
  | [], _ => rfl
  | op :: ops, w => by
    have h := worlds_last R ops (perform R w op)
    unfold worlds
    cases hs : worlds R (perform R w op) ops with
    | nil => rw [hs] at h; cases h
    | cons a l => rw [List.getLast?_cons_cons, ← hs]; exact h

/-- The output of the command (sec-annex-d-core-executable). -/
def output (R : Run) (ws : List World) : Json :=
  let step := fun (x : Nat × World) => Json.mkObj [
    ("trace", toJson ((x.2.tr.drop x.1).map (trJson R))),
    ("shown", toJson ((List.range x.2.cnt).map (fun i => (List.range (R.effects i).length).map (fun j =>
      match x.2.shown (i * R.p.span + j) with | some v => Json.str v.toStr | none => Json.null))))]
  Json.mkObj [
    ("steps", toJson (((0 :: ws.map (·.tr.length)).zip ws).map step)),
    ("keys", toJson ((List.range R.p.mods.length).map (nsKeys R.p))),
    ("exports", toJson ((List.range R.p.mods.length).map (fun m => (instanceExports R.p m).map (·.1))))]

/-- Run the command (sec-annex-d-core-executable). -/
def runModules (j : Json) : Except String Json := do
  let one (j : Json) : Except String Json := do
    let i : Input ← fromJson? j
    let R : Run := ⟨i.p, i.insts⟩
    let ws := worlds R (start R i.host) i.ops
    match ws.getLast? with
    | some w => if w.cnt ≠ i.insts.length then throw s!"{w.cnt} instances were created" else pure (output R ws)
    | none => throw "no world"
  match j with
  | .arr xs => return .arr (← xs.mapM one)
  | _ => one j

/-- The subcommand `component-modules` (sec-annex-d-core-executable). -/
def modulesCommand : SvelteCore.Command where
  name := "component-modules"
  summary := "a run of component modules, Svelte modules and JavaScript modules: evaluation, exports, " ++
    "instances and their exports (input: {p, insts, host, ops} or an array)"
  run := runModules

end SvelteRender.Pkg01SourceText05.Cmd
