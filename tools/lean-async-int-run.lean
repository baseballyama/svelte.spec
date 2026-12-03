/-
  Fallback front end for `svelte-model async-int` (sec-annex-d-async-int-executable), used by
  `tools/gen-lean-async-int-tests.js` when the `svelte-model` executable is not built:
  `cd formal/lean && lake env lean --run ../../tools/lean-async-int-run.lean < input.json`.
-/
import SvelteAsync.IntExe

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Lean.Json.parse input with
  | .error e => IO.println s!"invalid JSON input: {e}"; return 1
  | .ok j =>
    match SvelteAsync.Full.Conn.runIntMany j with
    | .ok out => IO.println out.compress; return 0
    | .error e => IO.println (Lean.Json.mkObj [("error", Lean.Json.str e)]).compress; return 1
