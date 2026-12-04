/-
  Fallback front end for `svelte-model async-row08b` (sec-annex-d-async-row08-nest,
  sec-annex-d-async-row08-destroy), used by `tools/gen-lean-async-row08b-tests.js`:
  `cd formal/lean && lake env lean --run ../../tools/lean-async-row08b-run.lean < input.json`.
-/
import SvelteAsync.Row08bExe

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Lean.Json.parse input with
  | .error e => IO.println s!"invalid JSON input: {e}"; return 1
  | .ok j =>
    match SvelteAsync.Full.Row08.runRow08bMany j with
    | .ok out => IO.println out.compress; return 0
    | .error e => IO.println (Lean.Json.mkObj [("error", Lean.Json.str e)]).compress; return 1
