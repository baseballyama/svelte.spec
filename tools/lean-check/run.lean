/-
  Fallback runner of the subcommand `check` of `svelte-model` (formal/lean/SvelteStatic), used by
  tools/lean-check-diff.js when the executable cannot be built:
    lake env lean --run ../../tools/lean-check/run.lean < input.json   (from formal/lean)
  Same input and output as `svelte-model check`.
-/
import SvelteStatic

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Lean.Json.parse input with
  | .error e =>
    IO.println (Lean.Json.mkObj [("error", Lean.Json.str s!"invalid JSON input: {e}")]).compress
    return 1
  | .ok j =>
    match SvelteStatic.checkCommand.run j with
    | .ok o => IO.println o.compress; return 0
    | .error e => IO.println (Lean.Json.mkObj [("error", Lean.Json.str e)]).compress; return 1
