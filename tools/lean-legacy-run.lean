/-
  Fallback front end for `svelte-model legacy-reactive` and `svelte-model legacy-on`
  (sec-annex-d-legacy-executable), used by `tools/gen-lean-legacy-tests.js` when the
  `svelte-model` executable is not built:
  `cd formal/lean && lake env lean --run ../../tools/lean-legacy-run.lean <command> < input.json`.
  The input may also be a JSON array of inputs; the output is then the array of the outputs.
-/
import SvelteLegacy

def runOne (name : String) (j : Lean.Json) : Except String Lean.Json :=
  match SvelteLegacy.commands.find? (·.name == name) with
  | some c => c.run j
  | none => .error s!"unknown command {name}"

def main (args : List String) : IO UInt32 := do
  let name := args.headD "legacy-reactive"
  let input ← (← IO.getStdin).readToEnd
  match Lean.Json.parse input with
  | .error e => IO.println s!"invalid JSON input: {e}"; return 1
  | .ok j =>
    let out : Except String Lean.Json := match j with
      | .arr xs => (xs.toList.mapM (runOne name)).map (fun l => Lean.Json.arr l.toArray)
      | j => runOne name j
    match out with
    | .ok o => IO.println o.compress; return 0
    | .error e => IO.println (Lean.Json.mkObj [("error", Lean.Json.str e)]).compress; return 1
