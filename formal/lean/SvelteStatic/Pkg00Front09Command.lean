/-
  Annex D.5 (SvelteStatic), work package 00-front-09: the command `runtime-reports`.

  It runs the scenarios of `Pkg00Front09Scenarios.lean` in both modes and carries out their reports as
  the host sees them (`Report.perform`); then it reads the codes from the arguments of `console.warn`
  alone. For the runtime errors of Annex C it does the same with the thrown objects of each side.
-/
import SvelteStatic.Pkg00Front09Scenarios
import SvelteCore.Command

namespace SvelteStatic.Pkg00Front09

open Lean (Json toJson)

/-- The scenarios of the command: those of `scenarios`, and the event handler (`case_handler`). -/
def allScenarios : List (String × (Bool → List String)) := ("handler", handler) :: scenarios

/-- What a program reads from the calls of `console.warn` of a scenario. -/
def observed (dev : Bool) (t : List String) : List (Option String) :=
  t.map fun c => codeOfWarning (warnArgs dev ("message of " ++ c) c)

/-- What a program reads from the thrown object of a runtime error, for each side. -/
def thrown (dev : Bool) (c : String) : List (Option String) :=
  [Side.client, .shared, .server].map fun s => codeOfError (errorObject s dev ("message of " ++ c) c)

/-- The command `runtime-reports`. -/
def reportsCommand : SvelteCore.Command where
  name := "runtime-reports"
  summary := "the runtime warnings of a scenario for each code of Annex C, in development and in production mode, as they are read " ++
    "from the arguments of console.warn; the runtime errors, read from the thrown objects (sec-diagnostic-codes)"
  run _ := pure (Json.mkObj
    [("scenarios", Json.arr (allScenarios.map fun (n, f) =>
        Json.mkObj [("name", toJson n), ("dev", toJson (observed true (f true))), ("prod", toJson (observed false (f false)))]).toArray),
     ("errors", Json.arr (errorCodes.map fun (c : String) =>
        Json.mkObj [("code", toJson c), ("dev", toJson (thrown true c)), ("prod", toJson (thrown false c))]).toArray),
     ("warningCodes", toJson warningCodes), ("devOnly", toJson devOnly)])

end SvelteStatic.Pkg00Front09
