/-
  Runner of the subcommands `ast` and `parse` of `svelte-model` (formal/lean/SvelteSyntax), for
  use while the executable cannot be built (for example while another library of the project
  does not compile):
    lake env lean --run ../../tools/lean-syntax/run.lean ast < input.json   (from formal/lean)
  Same input and output as `svelte-model ast` and `svelte-model parse`.
-/
import SvelteSyntax

def main (args : List String) : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  let cmd := match args with
    | ["parse"] => SvelteSyntax.parseCommand
    | _ => SvelteSyntax.RowsAst.astCommand
  match Lean.Json.parse input with
  | .error e =>
    IO.println (Lean.Json.mkObj [("error", Lean.Json.str s!"invalid JSON input: {e}")]).compress
    return 1
  | .ok j =>
    match cmd.run j with
    | .ok o => IO.println o.compress; return 0
    | .error e => IO.println (Lean.Json.mkObj [("error", Lean.Json.str e)]).compress; return 1
