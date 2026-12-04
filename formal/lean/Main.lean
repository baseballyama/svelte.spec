/-
  Annex D.3: `svelte-model`, the command-line front end of the Lean models of the language
  (sec-annex-d-core-executable).

    svelte-model <command>     read one JSON value on stdin, write one JSON value on stdout
    svelte-model commands      list the commands as JSON

  Exit status: 0 on success; 1 if the input is not JSON or the command reports an error (output
  `{"error": message}`); 2 for an unknown command or wrong usage; 3 for a planned command that no
  library provides yet.
-/
import SvelteCore
import SvelteSyntax
import SvelteStatic
import SvelteRender
import SvelteSSR
import SvelteAsync
import SvelteStyle
import SvelteStdlib
import SvelteLegacy
import SvelteElements
import SvelteReactivity.ValuesCommand
import SvelteReactivity.StateExtCommand
import SvelteReactivity.MachineCommand
import SvelteReactivity.MachineUnifyCommand
import SvelteReactivity.MachineSimCommand
import SvelteReactivity.Rows0507ViewCommand
import SvelteReactivity.Rows0507OnceCommand
import SvelteStatic.AxiomsRowsRuntime
import SvelteStatic.RowsRuntimeLink

open SvelteCore

/-- The commands of all libraries, in the order of `SvelteCore.plannedCommands`
    (sec-annex-d-core-executable). -/
def commands : List Command :=
  SvelteSyntax.commands ++ SvelteStatic.commands ++ SvelteRender.commands ++ SvelteSSR.commands ++
    SvelteAsync.commands ++ SvelteStyle.commands ++ SvelteStdlib.commands ++ SvelteLegacy.commands ++
    SvelteElements.commands ++ SvelteReactivity.Values.Cmd.commands ++
    SvelteReactivity.StateExt.Cmd.commands ++ SvelteReactivity.XM.Cmd.commands ++
    SvelteReactivity.XM.UnifyCmd.commands ++
    SvelteReactivity.XSim.Cmd.commands ++
    SvelteReactivity.TView.Cmd.commands ++
    SvelteReactivity.Once.Cmd.commands ++
    [SvelteStatic.RowsRuntime.runtimeCatalogueCommand]

/-- The JSON error object of the front end (sec-annex-d-core-executable). -/
def errorJson (msg : String) : Lean.Json :=
  Lean.Json.mkObj [("error", Lean.Json.str msg)]

/-- The JSON list of the commands: each implemented command with its summary, and each planned
    command with the library expected to provide it (sec-annex-d-core-executable). -/
def commandList : Lean.Json :=
  Lean.Json.arr <| List.toArray <|
    commands.map (fun c => Lean.Json.mkObj
      [("name", Lean.Json.str c.name), ("summary", Lean.Json.str c.summary),
       ("implemented", Lean.Json.bool true)]) ++
    (plannedCommands.filter (fun (n, _) => !(commands.any (·.name == n)))).map (fun (n, lib) =>
      Lean.Json.mkObj [("name", Lean.Json.str n), ("library", Lean.Json.str lib),
        ("implemented", Lean.Json.bool false)])

def usage : String :=
  "usage: svelte-model <command> < input.json\n       svelte-model commands"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["commands"] =>
    IO.println commandList.compress
    return 0
  | [name] =>
    match commands.find? (·.name == name) with
    | some c =>
      let input ← (← IO.getStdin).readToEnd
      match Lean.Json.parse input with
      | .error e =>
        IO.println (errorJson s!"invalid JSON input: {e}").compress
        return 1
      | .ok j =>
        match c.run j with
        | .ok out =>
          IO.println out.compress
          return 0
        | .error e =>
          IO.println (errorJson e).compress
          return 1
    | none =>
      match plannedCommands.lookup name with
      | some lib =>
        IO.println (errorJson s!"command '{name}' is not implemented yet ({lib})").compress
        return 3
      | none =>
        IO.eprintln usage
        return 2
  | _ =>
    IO.eprintln usage
    return 2
