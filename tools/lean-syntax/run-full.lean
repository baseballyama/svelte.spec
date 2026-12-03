/-
  Runner of the subcommand `ast-full` of `svelte-model` (formal/lean/SvelteSyntax,
  SyntaxFullCommand.lean), for use while the executable cannot be built (for example while another
  library of the project does not compile):
    lake env lean --run ../../tools/lean-syntax/run-full.lean < input.json   (from formal/lean)
  Same input and output as `svelte-model ast-full`.
-/
import SvelteSyntax

def main (_args : List String) : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Lean.Json.parse input with
  | .error e =>
    IO.println (Lean.Json.mkObj [("error", Lean.Json.str s!"invalid JSON input: {e}")]).compress
    return 1
  | .ok j =>
    match SvelteSyntax.Full.astFullCommand.run j with
    | .ok o => IO.println o.compress; return 0
    | .error e => IO.println (Lean.Json.mkObj [("error", Lean.Json.str e)]).compress; return 1
