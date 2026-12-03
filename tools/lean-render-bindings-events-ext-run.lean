/-
  Front end of the executable of the extended models of bindings and events of `SvelteRender`
  (sec-annex-d-render-bindings-events-ext), used by
  `tools/gen-lean-render-bindings-events-ext-tests.js` when `svelte-model` is older than the model
  files: `cd formal/lean && lake env lean --run ../../tools/lean-render-bindings-events-ext-run.lean < input.json`.
  The input is a JSON array of inputs (`SvelteRender.BindEventsExt.Cmd.run`); the output is the
  array of the outputs, or `{"error": message}`.
-/
import SvelteRender.BindEventsExtCommand

def main (_args : List String) : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Lean.Json.parse input with
  | .error e => IO.println s!"invalid JSON input: {e}"; return 1
  | .ok j =>
    match SvelteRender.BindEventsExt.Cmd.bindEventsExtCommand.run j with
    | .ok o => IO.println o.compress; return 0
    | .error e => IO.println (Lean.Json.mkObj [("error", Lean.Json.str e)]).compress; return 1
