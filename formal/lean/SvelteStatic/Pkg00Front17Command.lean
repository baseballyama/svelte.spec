/-
  Annex D.5 (SvelteStatic), work package 00-front-17: the command `runtime-throws`.

  It runs one operation for each requirement that asks for a runtime error (`found`), makes the thrown object of each side and
  mode, and reads the code from the object alone; and it runs the scenarios of `Pkg00Front17Quiet.lean` in both modes and reads the
  codes from the arguments of `console.warn`. The input is not used.
-/
import SvelteStatic.Pkg00Front17FoundC
import SvelteStatic.Pkg00Front17Quiet
import SvelteStatic.Pkg00Front09Command

namespace SvelteStatic.Pkg00Front17

open Lean (Json toJson)
open SvelteStatic.Pkg00Front09 (observed thrown)

/-- How an error reaches the program, as the generated tests name it. -/
def Way.name : Way → String
  | .thrown => "thrown"
  | .reported => "reported"

/-- What a program reads from the error objects of an operation: the code for the client, the shared and the server runtime. -/
def seen (dev : Bool) (f : Found) : List (Option String) := (f.got.map (thrown dev)).getD []

/-- The command prints the code that the requirement names, for every requirement, side and mode
    (conformance.runtime.error-code). -/
theorem seen_code (dev : Bool) : ∀ f ∈ found, seen dev f = [some f.code, some f.code, some f.code] := fun f hf => by
  have key : ∀ p ∈ clauses ++ stepClauses, SvelteStatic.Pkg00Front08.codeForm p.2 = true := by decide +kernel
  have hc : SvelteStatic.Pkg00Front08.codeForm f.code = true := by
    rcases found_clauses _ (List.mem_map_of_mem hf) with h | h
    · exact key _ h
    · rw [show f.code = "effect_orphan" from congrArg Prod.snd h]; decide +kernel
  unfold seen
  rw [found_got f hf, Option.map_some, Option.getD_some]
  simp only [thrown, List.map_cons, List.map_nil]
  repeat rw [SvelteStatic.Pkg00Front09.code_of_error _ _ _ hc]

/-- The command `runtime-throws`. -/
def throwsCommand : SvelteCore.Command where
  name := "runtime-throws"
  summary := "for each requirement that asks for a runtime error, the code that a program reads from the error of an operation; " ++
    "and the runtime warnings of operations with and without svelte-ignore comments (sec-conformance)"
  run _ := pure (Json.mkObj
    [("errors", Json.arr (found.map fun f => Json.mkObj
        [("req", toJson f.req), ("way", toJson f.way.name), ("dev", toJson (seen true f)), ("prod", toJson (seen false f))]).toArray),
     ("clauses", toJson (clauses.map fun p => [p.1, p.2])), ("mentions", toJson (mentions.map fun p => [p.1, p.2])),
     ("stepClauses", toJson (stepClauses.map fun p => [p.1, p.2])), ("steps", toJson (algorithmSteps.map fun p => [p.1, p.2.1])),
     ("warnings", Json.arr (Pkg00Front17Quiet.scenarios.map fun (n, f) =>
        Json.mkObj [("name", toJson n), ("dev", toJson (observed true (f true))), ("prod", toJson (observed false (f false)))]).toArray)])

end SvelteStatic.Pkg00Front17
