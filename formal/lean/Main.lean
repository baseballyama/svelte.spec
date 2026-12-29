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
import SvelteReactivity.Pkg05DerivedEffects06Command
import SvelteStatic.AxiomsRowsRuntime
import SvelteStatic.RowsRuntimeLink
import SvelteReactivity.Pkg01SourceText02LabelsCommand
import SvelteStatic.Pkg04State01Command
import SvelteStatic.Pkg04State01AxiomsRuntime
import SvelteReactivity.Pkg07Reactivity01Command
import SvelteReactivity.Pkg05DerivedEffects02Command
import SvelteReactivity.Pkg05DerivedEffects03Command
import SvelteStatic.Pkg06Props03Command
import SvelteReactivity.Pkg07Reactivity02Command
import SvelteReactivity.Pkg07Reactivity11Command
import SvelteReactivity.Pkg07Reactivity03Command
import SvelteReactivity.Pkg01SourceText04Command
import SvelteReactivity.Pkg05DerivedEffects04Command
import SvelteReactivity.Pkg06Props04Command
import SvelteReactivity.Pkg07Reactivity04Command
import SvelteReactivity.Pkg15Components04Command
import SvelteStatic.Pkg91AnnexBLegacy03Command
import SvelteStatic.Pkg91AnnexBLegacy03Examples
import SvelteStatic.Pkg91AnnexBLegacy03Axioms
import SvelteReactivity.Pkg04State05Command
import SvelteReactivity.Pkg05DerivedEffects05Command
import SvelteReactivity.Pkg06Props05Command
import SvelteReactivity.Pkg07Reactivity05Command
import SvelteReactivity.Pkg04State06Command
import SvelteReactivity.Pkg05DerivedEffects07Command
import SvelteReactivity.Pkg06Props06Command
import SvelteReactivity.Pkg07Reactivity06Command
import SvelteReactivity.Pkg14ElementDirectives06Command
import SvelteStatic.Pkg00Front08Catalogue
import SvelteStatic.Pkg00Front08CatalogueAxioms
import SvelteStatic.Pkg03Scoping07Command
import SvelteReactivity.Pkg04State07Command
import SvelteRender.Pkg06Props07Command
import SvelteReactivity.Pkg07Reactivity07Command
import SvelteStatic.Pkg00Front09Command
import SvelteStatic.Pkg00Front09Axioms
import SvelteStatic.Pkg00Front17Command
import SvelteStatic.Pkg00Front17Axioms
import SvelteReactivity.Pkg04State08Command
import SvelteReactivity.Pkg06Props08Command
import SvelteReactivity.Pkg07Reactivity08Command
import SvelteElements.Pkg00Front10Behaviour
import SvelteElements.Pkg00Front10BehaviourAxioms
import SvelteElements.Pkg00Front13Command
import SvelteElements.Pkg00Front13Axioms
import SvelteReactivity.Pkg04State09Command
import SvelteReactivity.Pkg06Props09Command
import SvelteReactivity.Pkg07Reactivity09Command
import SvelteReactivity.Pkg07Reactivity12Command
import SvelteReactivity.Pkg07Reactivity13Command
import SvelteReactivity.Pkg07Reactivity14Command
import SvelteReactivity.Pkg04State10Command
import SvelteReactivity.Pkg00Front30Command
import SvelteReactivity.Pkg00Front35Command
import SvelteSSR.Pkg06Props10Command
import SvelteSSR.Pkg00Front28Command
import SvelteSSR.Pkg00Front31Command
import SvelteSSR.Pkg00Front34Command
import SvelteSSR.Pkg00Front37Command
import SvelteReactivity.Pkg04State11Command
import SvelteReactivity.Pkg04State13Command
import SvelteReactivity.Pkg10TemplateTags14Command
import SvelteReactivity.Pkg21StdlibMotion14Command
import SvelteStatic.Pkg08Async12Axioms
import SvelteStatic.Pkg08Async12Exe
import SvelteElements.Pkg00Front18Command
import SvelteElements.Pkg00Front18Axioms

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
    SvelteReactivity.Pkg05DerivedEffects06.Cmd.commands ++
    SvelteReactivity.Pkg01SourceText02.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity01.Cmd.commands ++
    SvelteReactivity.Pkg05DerivedEffects02.Cmd.commands ++
    SvelteReactivity.Pkg05DerivedEffects03.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity02.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity11.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity03.Cmd.commands ++
    SvelteReactivity.Pkg01SourceText04.Cmd.commands ++
    SvelteReactivity.Pkg05DerivedEffects04.Cmd.commands ++
    SvelteReactivity.Pkg06Props04.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity04.Cmd.commands ++
    SvelteReactivity.Pkg04State05.Cmd.commands ++
    SvelteReactivity.Pkg05DerivedEffects05.Cmd.commands ++
    SvelteReactivity.Pkg06Props05.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity05.Cmd.commands ++
    SvelteReactivity.Pkg04State06.Cmd.commands ++
    SvelteReactivity.Pkg05DerivedEffects07.Cmd.commands ++
    SvelteReactivity.Pkg06Props06.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity06.Cmd.commands ++
    SvelteReactivity.Pkg14ElementDirectives06.Cmd.commands ++
    SvelteReactivity.Pkg04State07.Cmd.commands ++
    SvelteReactivity.Pkg04State08.Cmd.commands ++
    SvelteReactivity.Pkg06Props08.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity07.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity08.Cmd.commands ++
    SvelteRender.Pkg06Props07.Cmd.commands ++
    SvelteRender.Pkg02Markup08.Cmd.commands ++
    SvelteSSR.Pkg02Markup08.Cmd.commands ++
    SvelteReactivity.Pkg04State09.Cmd.commands ++
    SvelteReactivity.Pkg06Props09.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity09.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity12.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity13.Cmd.commands ++
    SvelteReactivity.Pkg07Reactivity14.Cmd.commands ++
    [SvelteSSR.Pkg02Markup09.Cmd.attributes, SvelteSSR.Pkg02Markup10.Cmd.spread, SvelteSSR.Pkg02Markup11.Cmd.attributes,
      SvelteSSR.Pkg02Markup14.Cmd.formSsr] ++
    SvelteSSR.Pkg02Markup12.Cmd.commands ++
    SvelteRender.Pkg02Markup13.Cmd.commands ++
    SvelteReactivity.Pkg04State10.Cmd.commands ++
    SvelteReactivity.Pkg00Front30.Cmd.commands ++
    SvelteReactivity.Pkg00Front35.Cmd.commands ++
    SvelteReactivity.Pkg04State11.Cmd.commands ++
    SvelteReactivity.Pkg04State13.Cmd.commands ++
    SvelteReactivity.Pkg10TemplateTags14.Cmd.commands ++
    SvelteReactivity.Pkg21StdlibMotion14.Cmd.commands ++
    SvelteRender.Pkg21StdlibMotion14.Cmd.commands ++
    SvelteSSR.Pkg06Props10.Cmd.commands ++
    SvelteReactivity.Pkg15Components04.Cmd.commands ++
    SvelteStatic.Pkg04State01.Cmd.commands ++
    SvelteStatic.Pkg04State02.commands ++
    SvelteStatic.Pkg04State03.commands ++
    SvelteStatic.Pkg04State04.commands ++
    SvelteStatic.Pkg05DerivedEffects01.commands ++
    [SvelteStatic.Pkg16SpecialElements01.checkRootOnlyCommand,
      SvelteStatic.Pkg91AnnexBLegacy01.letSlotsCommand,
      SvelteStatic.Pkg91AnnexBLegacy01.checkLetsCommand,
      SvelteStatic.Pkg91AnnexBLegacy02.checkSlotsCommand,
      SvelteStatic.Pkg12Events06.checkEventsCommand,
      SvelteStatic.Pkg06Props02.checkRuneCallsCommand,
      SvelteStatic.Pkg10TemplateTags03.checkTemplateTagsCommand] ++
    SvelteStatic.Pkg91AnnexBLegacy03.commands ++
    SvelteStatic.Pkg06Props03.commands ++
    SvelteStatic.Pkg03Scoping07.commands ++
    SvelteStatic.Pkg03Scoping09.commands ++
    SvelteStatic.Pkg08Async12.Cmd.commands ++
    SvelteStdlib.Pkg20StdlibReactivity01.commands ++
    SvelteStdlib.Pkg20StdlibReactivity02.commands ++
    SvelteStdlib.Pkg20StdlibReactivity03.commands ++
    SvelteStdlib.Pkg20StdlibReactivity04.commands ++
    SvelteStdlib.Pkg03Scoping05.commands ++
    SvelteStdlib.Pkg03Scoping06.commands ++
    SvelteStdlib.Pkg20StdlibReactivity05.commands ++
    SvelteStdlib.Pkg20StdlibReactivity06.commands ++
    SvelteStdlib.Pkg20StdlibReactivity07.commands ++
    SvelteStdlib.Pkg20StdlibReactivity08.commands ++
    SvelteStdlib.Pkg20StdlibReactivity09.commands ++
    SvelteStdlib.Pkg20StdlibReactivity10.commands ++
    SvelteStdlib.Pkg21StdlibMotion01.commands ++
    SvelteStdlib.Pkg21StdlibMotion02.commands ++
    SvelteStdlib.Pkg21StdlibMotion07.commands ++
    SvelteStdlib.Pkg21StdlibMotion08.commands ++
    SvelteStdlib.Pkg21StdlibMotion09.commands ++
    SvelteStdlib.Pkg21StdlibMotion10.commands ++
    SvelteStdlib.Pkg21StdlibMotion11.commands ++
    SvelteStdlib.Pkg21StdlibMotion12.commands ++
    SvelteStdlib.Pkg21StdlibMotion15.commands ++
    SvelteStdlib.Pkg00Front10.commands ++
    [SvelteStatic.RowsRuntime.runtimeCatalogueCommand] ++
    [SvelteStatic.Pkg00Front08.codesCommand] ++
    [SvelteStatic.Pkg00Front09.reportsCommand] ++
    [SvelteStatic.Pkg00Front17.throwsCommand] ++
    [SvelteElements.Pkg00Front13.command] ++
    SvelteElements.Pkg00Front18.Cmd.commands ++
    [SvelteSSR.Pkg18SsrHydration06.Cmd.hydrateApi,
      SvelteElements.Pkg18SsrHydration06Doc.Cmd.mountDocument] ++
    [SvelteSSR.Pkg18SsrHydration01.Cmd.renderApi, SvelteSSR.Pkg18SsrHydration02.Cmd.ssrRun,
      SvelteSSR.Pkg18SsrHydration03.Cmd.hydratable, SvelteSSR.Pkg11Bindings04.Cmd.ssrBindings,
      SvelteSSR.Pkg18SsrHydration04.Cmd.hydrateFail, SvelteSSR.Pkg18SsrHydration05.Cmd.hydrateRepair,
      SvelteSSR.Pkg92AnnexCDiagnostics05.compileRunCommand,
      SvelteSSR.Pkg05DerivedEffects09.Cmd.ssrDeriveds, SvelteSSR.Pkg08Async09.Cmd.command,
      SvelteSSR.Pkg09ControlFlow08.Cmd.ssrBlocks, SvelteSSR.Pkg12Events07.Cmd.eventsServer,
      SvelteSSR.Pkg16SpecialElements07.Cmd.headHydrate, SvelteSSR.Pkg19CustomElements08.Cmd.instances,
      SvelteSSR.Pkg08Async10.Cmd.command, SvelteSSR.Pkg00Front11.Cmd.command, SvelteSSR.Pkg00Front11.Cmd.coreCommand, SvelteSSR.Pkg00Front19.Cmd.command, SvelteSSR.Pkg00Front22.Cmd.command, SvelteSSR.Pkg00Front23.Cmd.command, SvelteSSR.Pkg00Front24.Cmd.command, SvelteSSR.Pkg00Front25.Cmd.command, SvelteSSR.Pkg00Front26.Cmd.command, SvelteSSR.Pkg00Front27.Cmd.command, SvelteSSR.Pkg00Front28.Cmd.command, SvelteSSR.Pkg00Front31.Cmd.joined, SvelteSSR.Pkg00Front31.Cmd.hydrated, SvelteSSR.Pkg00Front34.Cmd.command, SvelteSSR.Pkg00Front37.Cmd.command,
      SvelteSSR.Pkg04State12.Cmd.command, SvelteSSR.Pkg07Reactivity10.Cmd.command, SvelteSSR.Pkg10TemplateTags10.Cmd.command,
      SvelteSSR.Pkg10TemplateTags13.Cmd.command,
      SvelteSSR.Pkg14ElementDirectives10.Cmd.serverCommand, SvelteSSR.Pkg14ElementDirectives10.Cmd.hydrateCommand,
      SvelteSSR.Pkg15Components11.Cmd.command,
      SvelteSSR.Pkg16SpecialElements10.Cmd.server, SvelteSSR.Pkg16SpecialElements10.Cmd.hydrateCommand,
      SvelteSSR.Pkg91AnnexBLegacy15.Cmd.command, SvelteSSR.Pkg02Markup15.Cmd.markup, SvelteSSR.Pkg02Markup15.Cmd.flags,
      SvelteSSR.Pkg02Markup15.Cmd.placement, SvelteSSR.Pkg00Front15.Cmd.ssrProfile] ++
    SvelteSSR.Pkg16SpecialElements14.Cmd.commands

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
