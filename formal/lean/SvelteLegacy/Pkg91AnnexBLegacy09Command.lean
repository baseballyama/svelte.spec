/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-09): the subcommands `legacy-on-listeners` and
  `legacy-on-components` of `svelte-model` (sec-annex-d-core-executable). The first runs `step` of `Pkg91AnnexBLegacy09`, on which the
  theorems are stated (`runSegs_state`).

  Input: a list of { "runes", "isState", "fns", "units", "vars", "ops" }. An operation is
  {"create": {"u"}}, {"destroy": {"i"}}, {"assign": {"x", "v"}},
  {"listen": {"t", "type", "capture", "passive", "u"}} or
  {"fire": {"type", "target", "bubbles", "cancelable", "trusted", "value"}}, where `value` is the value of
  the bound property of the target.
  Output: for each program a list with, for each operation, the observations (`log`) and the listeners
  that it added (`added`: target, type, capture, passive).

  `legacy-on-components` runs `Component.Chain.run`. Input: a list of { "runes", "isState", "fns", "vars",
  "comp", "el", "ops" }, each a list with one item for each component, variable or function. Output: the calls of
  each operation.

  The choices of the implementation are those of svelte 5.59.2, and the default of the `passive` option is
  the one of jsdom, which has no passive defaults; the generated tests do not depend on them.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteLegacy.Pkg91AnnexBLegacy09
import SvelteLegacy.Pkg91AnnexBLegacy09Component

namespace SvelteLegacy.Pkg91AnnexBLegacy09

open Lean (Json FromJson ToJson toJson)

/-- An operation of the input; `Event.prop` is given as the value of the target. -/
inductive OpIn where
  | create (u : Nat)
  | destroy (i : Nat)
  | assign (x : Nat) (v : Val)
  | listen (t : Tgt) (type : String) (capture : Bool) (passive : Option Bool) (u : Nat)
  | fire (type : String) (target : Tgt) (bubbles cancelable trusted : Bool) (value : Val)
deriving FromJson

def OpIn.op : OpIn → Op
  | .create u => .create u
  | .destroy i => .destroy i
  | .assign x v => .assign x v
  | .listen t ty c p u => .listen t ty c p u
  | .fire ty t b c tr v => .fire ⟨ty, t, b, c, tr, fun y => if y = t then v else .undef⟩

/-- An execution: the last state, and for each operation its observations and the listeners after it. -/
def runSegs (P : Prog) : St → List Op → St × List (List Obs × List Lis)
  | st, [] => (st, [])
  | st, o :: ops =>
    let st' := step P st o
    let r := runSegs P st' ops
    (r.1, (st'.log.drop st.log.length, st'.lis.drop st.lis.length) :: r.2)

/-- The command runs the machine on which the theorems are stated. -/
theorem runSegs_state (P : Prog) : ∀ (ops : List Op) (st : St), (runSegs P st ops).1 = steps P st ops
  | [], _ => rfl
  | o :: ops, st => runSegs_state P ops (step P st o)

structure Input where
  runes : Bool
  isState : List Bool
  fns : List (List Stmt)
  units : List Unt
  vars : List Val
  ops : List OpIn
deriving FromJson

def Input.prog (i : Input) : Prog :=
  { runes := i.runes, isState := fun x => (i.isState[x]?).getD false, fns := fun u => (i.fns[u]?).getD [],
    units := i.units, impl := ⟨false, false, fun _ _ => false⟩ }

def Lis.json (l : Lis) : Json := toJson (l.tgt, l.type, l.capture, l.passive)

def Input.run (i : Input) : Json :=
  let segs := (runSegs i.prog (St.init fun x => (i.vars[x]?).getD .undef) (i.ops.map OpIn.op)).2
  Json.arr (segs.map fun s => Json.mkObj
    [("log", toJson s.1), ("added", Json.arr (s.2.map Lis.json).toArray)]).toArray

/-- The subcommand `legacy-on-listeners`. -/
def legacyOnListeners : SvelteCore.Command :=
  { name := "legacy-on-listeners",
    summary := "the listeners of on: directives and bindings of elements and special elements, and the calls of dispatches (sec-on-directive-element)",
    run := fun j => do
      let is ← (FromJson.fromJson? j : Except String (List Input))
      pure (Json.arr (is.map Input.run).toArray) }

namespace Component

structure Input where
  runes : List Bool
  isState : List Bool
  fns : List (List (Nat × Val))
  vars : List Val
  comp : List (List CDir)
  el : List (List CDir)
  ops : List COp
deriving FromJson

def Input.chain (i : Input) : Chain :=
  { runes := fun k => (i.runes[k]?).getD false, isState := fun x => (i.isState[x]?).getD false
    inModule := fun _ => false, rereads := false, fns := fun u => (i.fns[u]?).getD []
    vars0 := fun x => (i.vars[x]?).getD .undef, comp := fun k => (i.comp[k]?).getD []
    el := fun k => (i.el[k]?).getD [] }

/-- The calls of each operation. -/
def segs (C : Chain) : CSt → List COp → CSt × List (List CObs)
  | st, [] => (st, [])
  | st, o :: ops =>
    let st' := cstep C C.value st o
    let r := segs C st' ops
    (r.1, st'.log.drop st.log.length :: r.2)

/-- The command runs the machine on which the theorems are stated. -/
theorem segs_state (C : Chain) : ∀ (ops : List COp) (st : CSt),
    (segs C st ops).1 = ops.foldl (cstep C C.value) st
  | [], _ => rfl
  | o :: ops, st => segs_state C ops (cstep C C.value st o)

end Component

/-- The subcommand `legacy-on-components`. -/
def legacyOnComponents : SvelteCore.Command :=
  { name := "legacy-on-components",
    summary := "the calls of on: directives of component elements and of forwarding directives, for components in either mode (sec-component-events)",
    run := fun j => do
      let is ← (FromJson.fromJson? j : Except String (List Component.Input))
      pure (toJson (is.map fun i => (Component.segs i.chain ⟨i.chain.vars0, [], []⟩ i.ops).2)) }

end SvelteLegacy.Pkg91AnnexBLegacy09
