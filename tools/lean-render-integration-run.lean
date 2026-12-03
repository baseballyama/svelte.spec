/-
  Front end of the executable of the render integration models of `SvelteRender`
  (sec-annex-d-render-integration), used by `tools/gen-lean-render-integration-tests.js`:
  `cd formal/lean && lake env lean --run ../../tools/lean-render-integration-run.lean < input.json`.
  The input is a JSON array of inputs (`SvelteRender.Integ.Cmd.run`); the output is the array of
  the outputs, or `{"error": message}`.
-/
import SvelteRender.IntegCommand

def main (_args : List String) : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Lean.Json.parse input with
  | .error e => IO.println s!"invalid JSON input: {e}"; return 1
  | .ok j =>
    let out : Except String Lean.Json := match j with
      | .arr xs => (xs.toList.mapM SvelteRender.Integ.Cmd.run).map (fun l => Lean.Json.arr l.toArray)
      | j => SvelteRender.Integ.Cmd.run j
    match out with
    | .ok o => IO.println o.compress; return 0
    | .error e => IO.println (Lean.Json.mkObj [("error", Lean.Json.str e)]).compress; return 1
