/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-10): the subcommand `legacy-component-events` of
  `svelte-model` (sec-annex-d-core-executable). It runs `exec`, the machine of the theorems.

  Input: a list of { "insts", "els", "body", "vars", "server", "cmds" }, where the instances, elements,
  functions and variables are numbered by their positions. Output: a list of { "segments" }, the entries that each
  command logs, or { "fuel": true } if the program does not end.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteLegacy.Pkg91AnnexBLegacy10Forward

namespace SvelteLegacy.Pkg91AnnexBLegacy10

open Lean (Json FromJson ToJson toJson)

deriving instance FromJson, ToJson for Val, Opts, HExp, Dir, Cmd, Inst, El, Err, This, Key, Ev, Call, Res, Entry

/-- An input of the command. -/
structure Input where
  insts : List Inst
  els : List El
  body : List (List Cmd)
  vars : List (Option Nat)
  server : Bool
  cmds : List Cmd
deriving FromJson

/-- The program of an input. -/
def Input.prog (i : Input) : Prog :=
  { insts := fun k => (i.insts[k]?).getD {}, els := fun e => (i.els[e]?).getD { inst := 0 },
    body := fun f => (i.body[f]?).getD [], vars := fun x => (i.vars[x]?).getD none, server := i.server }

/-- The commands of a program, one after the other: the last state and what each command logs. -/
def segments (P : Prog) (n : Nat) : List Cmd → St → R × List (List Entry)
  | [], st => ((.ok, st), [])
  | c :: cs, st =>
    match step P n st c with
    | (.ok, st') =>
      let q := segments P n cs st'
      (q.1, st'.log.drop st.log.length :: q.2)
    | r => (r, [])

/-- The command runs the machine of the theorems. -/
theorem segments_exec (P : Prog) (n : Nat) : ∀ (cs : List Cmd) (st : St),
    (segments P n cs st).1 = each (fun c st => step P n st c) cs st
  | [], _ => rfl
  | c :: cs, st => by
    simp only [segments, each, andThen]
    generalize step P n st c = r
    obtain ⟨o, st'⟩ := r
    cases o with
    | ok => exact segments_exec P n cs st'
    | _ => rfl

def Input.run (i : Input) : Json :=
  let r := segments i.prog 200 i.cmds i.prog.start
  if r.1.1 = .ok then Json.mkObj [("segments", toJson r.2)] else Json.mkObj [("fuel", true)]

/-- The subcommand `legacy-component-events`. -/
def legacyComponentEvents : SvelteCore.Command :=
  { name := "legacy-component-events",
    summary := "component events: on: directives of component elements, forwarding, createEventDispatcher, $on, events, createBubbler, handlers (sec-component-events, sec-createeventdispatcher)",
    run := fun j => do
      let is ← (FromJson.fromJson? j : Except String (List Input))
      pure (Json.arr (is.map Input.run).toArray) }

end SvelteLegacy.Pkg91AnnexBLegacy10
