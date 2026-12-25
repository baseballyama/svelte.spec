/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-02: the subcommand `motion-library` of
  `svelte-model` (sec-annex-d-core-executable). It runs `run` of Pkg21StdlibMotion02.lean, the
  function that the theorems are about, after the evaluation of `svelte/motion`.

  Input: { "variant": "client" | "server", "reduce": bool, "fifo": bool, "ops": [op, ...] };
    `reduce` is the `matches` value that the host gives to every list created by the evaluation of
    `svelte/motion`, and `fifo` the order of the queued tasks (`World`).
    op    ["new", query, fallback | null, m] | ["cur", i] | ["host", i, b] | ["change", i] |
          ["effect", body] | ["destroy", e] | ["derived", body] | ["readDer", d] | ["state", b] |
          ["set", x, b] | ["flush"] | ["isMediaQuery", i] | ["listeners", i] | ["calls"] |
          ["names", spec] | ["typeof", spec, name]
    body  bool | ["cur", i, body, body] | ["untrack", i, body, body] | ["st", x, body, body] |
          ["der", d, body, body] (not in the body of a derived)
  Output: { "reducedMotion": i | null, "log": [[out, [entry, ...]], ...] }
    out   null | { "val": bool | null } | bool | number | string | [string, ...]
    entry ["run" | "eval", index, [value, ...], returned]; the values are those of the reads, in order
  With the input { "graph": true } the output is the module graph, in the form of
  tools/lean-packages/lib/module-graph.js. With the input { "entries": true } it is
  [[specifier, client module, server module], ...] (`entry`).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteStdlib.Pkg21StdlibMotion02

namespace SvelteStdlib
namespace Pkg21StdlibMotion02
namespace Cmd

open Lean

def declJ : Decl → Json
  | .fn n => .arr #["fn", n]
  | .cls n none => .arr #["cls", n, .null]
  | .cls n (some (m, s)) => .arr #["cls", n, .arr #[m, s]]
  | .new_ n f c as => .arr #["new", n, f, c, .arr (as.map Json.str).toArray]
  | .val n => .arr #["val", n]
  | .from_ n m i => .arr #["from", n, m, i]
  | .star m => .arr #["star", m]

def graphJ : Json := .arr (graph.map fun (m, ds) => Json.arr #[m, .arr (ds.map declJ).toArray]).toArray

def bodyOf (ders : Bool) : Nat → Json → Except String Body
  | 0, _ => throw "body too deep"
  | n + 1, j => match j with
    | .bool b => return .ret b
    | .arr #[.str k, i, t, f] => do
      let i ← i.getNat?
      let t ← bodyOf ders n t
      let f ← bodyOf ders n f
      match k with
      | "cur" => return .cur i true t f
      | "untrack" => return .cur i false t f
      | "st" => return .st i t f
      | "der" => if ders then return .der i t f else throw "a derived that reads a derived is not modelled"
      | _ => throw s!"unknown read {k}"
    | _ => throw s!"bad body {j.compress}"

def opOf (j : Json) : Except String Op := do
  let .arr a := j | throw s!"bad operation {j.compress}"
  match a.toList with
  | [.str "new", .str q, .null, .bool m] => return .new q none m
  | [.str "new", .str q, .bool fb, .bool m] => return .new q (some fb) m
  | [.str "cur", i] => return .cur (← i.getNat?)
  | [.str "host", i, .bool b] => return .host (← i.getNat?) b
  | [.str "change", i] => return .change (← i.getNat?)
  | [.str "effect", b] => return .effect (← bodyOf true 64 b)
  | [.str "destroy", e] => return .destroy (← e.getNat?)
  | [.str "derived", b] => return .derived (← bodyOf false 64 b)
  | [.str "readDer", d] => return .readDer (← d.getNat?)
  | [.str "state", .bool b] => return .state b
  | [.str "set", x, .bool b] => return .set (← x.getNat?) b
  | [.str "flush"] => return .flush
  | [.str "isMediaQuery", i] => return .isMediaQuery (← i.getNat?)
  | [.str "listeners", i] => return .listeners (← i.getNat?)
  | [.str "calls"] => return .calls
  | [.str "names", .str s] => return .names s
  | [.str "typeof", .str s, .str n] => return .typeof s n
  | _ => throw s!"bad operation {j.compress}"

def valJ : Val → Json
  | none => .null
  | some b => .bool b

def outJ : Out → Json
  | .none => .null
  | .val v => Json.mkObj [("val", valJ v)]
  | .bool b => .bool b
  | .num n => .num (n : JsonNumber)
  | .strs l => .arr (l.map Json.str).toArray
  | .str s => .str s

def entryJ : Entry → Json
  | .run e r b => .arr #["run", .num (e : JsonNumber), .arr (r.map (valJ ·.2)).toArray, .bool b]
  | .eval d r b => .arr #["eval", .num (d : JsonNumber), .arr (r.map (valJ ·.2)).toArray, .bool b]

/-- The subcommand `motion-library` (sec-annex-d-stdlib-executable). -/
def libraryCmd (j : Json) : Except String Json := do
  if let .ok (.bool true) := j.getObjVal? "graph" then return graphJ
  if let .ok (.bool true) := j.getObjVal? "entries" then
    return .arr (specifiers.map fun s => Json.arr #[.str s, .str (entry .client s), .str (entry .server s)]).toArray
  let v ← match ← j.getObjValAs? String "variant" with
    | "client" => pure Variant.client
    | "server" => pure Variant.server
    | s => throw s!"unknown variant {s}"
  let m ← j.getObjValAs? Bool "reduce"
  let ops ← (← j.getObjValAs? (Array Json) "ops").toList.mapM opOf
  let w := World.init v (fun _ => m) (← j.getObjValAs? Bool "fifo")
  let log := (run w ops).2.map fun (o, es) => Json.arr #[outJ o, .arr (es.map entryJ).toArray]
  return Json.mkObj [("reducedMotion", match reducedMotion w with
      | some i => .num (i : JsonNumber)
      | none => .null), ("log", .arr log.toArray)]

end Cmd

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "motion-library",
     summary := "programs over prefersReducedMotion and other MediaQuery objects, read in effects and deriveds, with a host that changes media query lists; the exports of the modules of svelte/motion and its neighbours",
     run := Cmd.libraryCmd }]

end Pkg21StdlibMotion02
end SvelteStdlib
