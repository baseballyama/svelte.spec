/-
  Runs the subcommands of the library SvelteStdlib (`store`, `map`, `date`, `easing`, `tween`,
  `spring`; sec-annex-d-stdlib-executable) without the executable
  `svelte-model`, with the interpreter (used by tools/gen-lean-stdlib-tests.js when the
  executable is not built):

    cd formal/lean && lake env lean --run ../../tools/stdlib-model.lean <command> < input.json
-/
import SvelteStdlib

def main (args : List String) : IO UInt32 := do
  match args with
  | [name] =>
    match SvelteStdlib.commands.find? (·.name == name) with
    | none => IO.eprintln s!"unknown command {name}"; return 2
    | some c =>
      let input ← (← IO.getStdin).readToEnd
      match Lean.Json.parse input with
      | .error e => IO.println (Lean.Json.mkObj [("error", Lean.Json.str e)]).compress; return 1
      | .ok j =>
        -- an array of inputs gives the array of outputs
        let one := fun (j : Lean.Json) => match c.run j with
          | .ok out => out
          | .error e => Lean.Json.mkObj [("error", Lean.Json.str e)]
        match j with
        | .arr js => IO.println (Lean.Json.arr (js.map one)).compress; return 0
        | _ => IO.println (one j).compress; return 0
  | _ => IO.eprintln "usage: stdlib-model <command> < input.json"; return 2
