/-
  Fallback front end for `svelte-model async-row08-handle` (sec-annex-d-async-row08-handle), used by
  `tools/gen-lean-async-row08-handle-tests.js`:
  `cd formal/lean && lake env lean --run ../../tools/lean-async-row08-handle-run.lean < input.json`.
-/
import SvelteAsync.Row08HandleExe

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Lean.Json.parse input with
  | .error e => IO.println s!"invalid JSON input: {e}"; return 1
  | .ok j =>
    match SvelteAsync.Full.Row08.runRow08HandleMany j with
    | .ok out => IO.println out.compress; return 0
    | .error e => IO.println (Lean.Json.mkObj [("error", Lean.Json.str e)]).compress; return 1
