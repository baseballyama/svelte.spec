/-
  Annex D (SvelteRender), package 05-derived-effects-01: the subcommand
  `pkg-05-derived-effects-01-exports` of `svelte-model` (sec-annex-d-core-executable), which runs
  `readExport` (`Pkg05DerivedEffects01Exports.lean`) with integer values.

  Input: { "body": [TopLevelItem], "env": [[name, sig]...], "src": [v...],
  "der": [{"base": v, "reads": [sig...]}...], "ops": [O...] }. `body` are the statements of the
  instance script; `env` gives the signal of each variable ({"s": i} or {"d": j}); derived `j` is
  `base` plus the sum of its reads. An operation O is {"set": [i, v]} (a write of source `i`),
  {"assign": [j, v]} (`d = v`) or {"read": name} (a read of the property of the instance exports
  object). Output: {"names": the property names, "reads": the values read, in order}.
-/
import SvelteRender.Pkg05DerivedEffects01Exports
import SvelteCore.Command

namespace SvelteRender.Pkg05DerivedEffects01

open Lean SvelteCore SvelteReactivity SvelteReactivity.XM

/-- A signal of the input (sec-annex-d-core-executable). -/
def parseSignal (j : Json) : Sig :=
  match j.getObjValAs? Nat "s" with
  | .ok i => .src i
  | .error _ => .der ((j.getObjValAs? Nat "d").toOption.getD 0)

/-- The function of a derived (sec-createderived): `acc` plus the sum of its reads. -/
def sumOf : List Sig → Int → Prog Int
  | [], acc => .pure acc
  | s :: rest, acc => .read s (fun v => sumOf rest (acc + v))

/-- An operation of the input. (sec-annex-d-core-executable) -/
inductive ExportOp where
  | set (i : Nat) (v : Int)
  | assign (d : Nat) (v : Int)
  | read (n : String)

/-- One operation from the state `st`; a read appends its value (sec-component-instance-exports). -/
def stepOp (g : XGraph Int Unit Unit) (obj : List (String × Sig)) :
    ExportOp → DS Int Unit Unit × List (Option Int) → DS Int Unit Unit × List (Option Int)
  | .set i v, (st, out) => (setS g i v st, out)
  | .assign d v, (st, out) => (XM.assign g d v st, out)
  | .read n, (st, out) => match readExport g obj n st with
    | some (st', .ok v) => (st', out ++ [some v])
    | some (st', .error _) => (st', out ++ [none])
    | none => (st, out ++ [none])

/-- Every state of a run of the command is a state of the machine, so `export_value` applies to
    every read (derived.export.instance-specifier). -/
theorem stepOp_reach {g : XGraph Int Unit Unit} {obj : List (String × Sig)} {o : ExportOp}
    {st : DS Int Unit Unit} {out : List (Option Int)} (h : DReach g st) :
    DReach g (stepOp g obj o (st, out)).1 := by
  cases o with
  | set i v => exact .set i v h
  | assign d v => exact .assign d v h
  | read n =>
    simp only [stepOp, readExport]
    cases obj.find? (fun e => e.1 == n) with
    | none => exact h
    | some e =>
      have hg : DReach g (XM.get g e.2 st).1 := .get e.2 h
      simp only [Option.map_some]
      split
      · rename_i heq; simp only [Option.some.injEq] at heq; rw [heq] at hg; exact hg
      · rename_i heq; simp only [Option.some.injEq] at heq; rw [heq] at hg; exact hg
      · exact h

/-- The operations in order. (sec-annex-d-core-executable) -/
def runOps (g : XGraph Int Unit Unit) (obj : List (String × Sig)) (ops : List ExportOp)
    (vals : Nat → Int) : DS Int Unit Unit × List (Option Int) :=
  ops.foldl (fun x o => stepOp g obj o x) (DS.init vals, [])

/-- The states of a run of the command are reachable (derived.export.instance-specifier). -/
theorem runOps_reach (g : XGraph Int Unit Unit) (obj : List (String × Sig)) (ops : List ExportOp)
    (vals : Nat → Int) : DReach g (runOps g obj ops vals).1 := by
  unfold runOps
  have : ∀ (ops : List ExportOp) (x : DS Int Unit Unit × List (Option Int)), DReach g x.1 →
      DReach g (ops.foldl (fun x o => stepOp g obj o x) x).1 := by
    intro ops
    induction ops with
    | nil => exact fun _ h => h
    | cons o ops ih => exact fun x h => ih _ (stepOp_reach h)
  exact this ops _ (.init vals)

/-- An operation of the input. (sec-annex-d-core-executable) -/
def parseOp (j : Json) : Except String ExportOp := do
  let pair (a : Json) : Except String (Nat × Int) := do
    return (← (← a.getArrVal? 0).getNat?, ← (← a.getArrVal? 1).getInt?)
  if let .ok a := j.getObjVal? "set" then let (i, v) ← pair a; return .set i v
  else if let .ok a := j.getObjVal? "assign" then let (i, v) ← pair a; return .assign i v
  else return .read (← j.getObjValAs? String "read")

/-- The graph of the input: a graph of the base machine (`ofBase`), whose deriveds are sums. -/
def graphOf (ders : List (Int × List Sig)) : XGraph Int Unit Unit :=
  ofBase { fn := fun j => let (b, rs) := ders.getD j (0, []); sumOf rs b, eff := fun _ => .done,
           nEff := 0, parent := fun _ => none, kind := fun _ => .user, teardown := fun _ _ => none }
    (fun a b => decide (a = b)) () (fun _ => false)

/-- The output of the command for one input. (sec-annex-d-core-executable) -/
def runExports (j : Json) : Except String Json := do
  let body : List TopLevelItem ← j.getObjValAs? _ "body"
  let env ← (← (← j.getObjVal? "env").getArr?).toList.mapM (fun e => do
    return ((← (← e.getArrVal? 0).getStr?), parseSignal (← e.getArrVal? 1)))
  let src ← (← (← j.getObjVal? "src").getArr?).toList.mapM (·.getInt?)
  let der ← (← (← j.getObjVal? "der").getArr?).toList.mapM (fun d => do
    return ((← d.getObjValAs? Int "base"),
      (← (← d.getObjVal? "reads").getArr?).toList.map parseSignal))
  let ops ← (← (← j.getObjVal? "ops").getArr?).toList.mapM parseOp
  let obj := exportsObject body (fun n => env.lookup n)
  let out := (runOps (graphOf der) obj ops (fun i => src.getD i 0)).2
  return Json.mkObj [("names", toJson (obj.map (·.1))),
    ("reads", Json.arr (out.map (fun | some v => toJson v | none => Json.null)).toArray)]

/-- The subcommand `pkg-05-derived-effects-01-exports`. (sec-annex-d-core-executable) -/
def exportsCommand : SvelteCore.Command where
  name := "pkg-05-derived-effects-01-exports"
  summary := "reads of the instance exports of a component whose exports are states and deriveds " ++
    "(input: {body, env, src, der, ops})"
  run := runExports

/-! ## Satisfiability -/

section Examples

/-- `let a = $state(1); let d = $derived(a); export { d as e }`: the hypotheses of `export_value` and
    `export_current` hold (derived.export.instance-specifier). -/
def exBody : List TopLevelItem :=
  [.exportNamed [⟨"d", "e", false, ⟨0, 0⟩⟩] none ⟨.statement, ⟨0, 0⟩, ""⟩]
/-- The signals of the example. -/
def exEnv (n : String) : Option Sig := if n = "d" then some (.der 0) else none

example : HasSpecifier exBody "d" "e" := ⟨_, _, .head _, _, .head _, rfl, rfl, rfl⟩
example : ((exportsObject exBody exEnv).map (·.1)).Nodup := by decide
example : (graphOf [(0, [.src 0])]).Acyclic := by
  refine ofBase_acyclic (fun d => ?_) _ _ _
  cases d with
  | zero => exact ⟨fun _ h => (nomatch h), fun _ => trivial⟩
  | succ d => trivial
example : (runOps (graphOf [(0, [.src 0])]) (exportsObject exBody exEnv)
    [.read "e", .set 0 5, .read "e", .assign 0 9, .read "e"] (fun _ => 1)).2 =
      [some 1, some 5, some 9] := by decide +kernel

end Examples

end SvelteRender.Pkg05DerivedEffects01
