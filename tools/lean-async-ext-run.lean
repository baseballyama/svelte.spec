/-
  Fallback front end for `svelte-model async-ext` and `svelte-model async-eager`
  (sec-annex-d-async-ext-executable), used by `tools/gen-lean-async-ext-tests.js` when the
  `svelte-model` executable is not built:
  `cd formal/lean && lake env lean --run ../../tools/lean-async-ext-run.lean <command> < input.json`.
-/
import SvelteAsync.ExtExe

def main (args : List String) : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Lean.Json.parse input with
  | .error e => IO.println s!"invalid JSON input: {e}"; return 1
  | .ok j =>
    let res := match args with
      | ["async-eager"] => SvelteAsync.runEagerMany j
      | ["async-signal"] => SvelteAsync.Full.runSignal j
      | _ => SvelteAsync.Full.runExtMany j
    match res with
    | .ok out => IO.println out.compress; return 0
    | .error e => IO.println (Lean.Json.mkObj [("error", Lean.Json.str e)]).compress; return 1
