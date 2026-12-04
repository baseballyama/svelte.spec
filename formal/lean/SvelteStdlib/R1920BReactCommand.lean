/-
  Annex D.10 (SvelteStdlib), area "r1920b-react": the subcommand `stdlib-react` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-stdlib-r1920b-react). It runs `mrun` of
  `R1920BReactMachine.lean`: the heap of URL objects of sec-annex-d-stdlib-el-int with the concrete
  oracle of `R20Command.lean` (URLs `https://a.test/?<query>` with ASCII letters and digits; the
  executable only), whose reactions are effects of the machine of Annex D.1 and whose flushes are
  flushes of that machine.

  Input: { "objs": [obj, ...], "rxs": [[read, ...], ...], "ops": [op, ...] } with
    obj  { "op": "url", "href": s }  new SvelteURL(s): objects i (the URL) and i + 1 (its searchParams)
         { "op": "params", "init": [[n, v], ...] }  new SvelteURLSearchParams(init): object i
    read { "i": k, "r": c }  c a component name (the getter of SvelteURL.prototype on object k) or
         "params" (a reading method of the searchParams object k)
    op   { "op": "append" | "setp", "i": k, "n": n, "v": v }, { "op": "delete", "i": k, "n": n },
         { "op": "search", "i": k, "v": v }, { "op": "flush" }
  The objects are created first, then the machine flushes (the first runs of the reactions), then
  the operations run. Output: { "flushes": [[[e, v1, ...], ...], ...] }: for each flush, the
  reactions that ran, in order, each with the value that its run read for each of its reads (a
  string; a searchParams list serialized).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteStdlib.R20Command
import SvelteStdlib.R1920BReactMachine

namespace SvelteStdlib.R1920BReactCmd

open Lean FullURL ELIntURL R1920BReact R1920BReactM SvelteStdlib.FullCmd

/-- A read of a reaction (sec-svelteurl-getters, sec-svelteurlsearchparams-reading). -/
def parseRead (o : Json) : Except String RRead := do
  let k ← nfield o "i"
  let r ← match ← o.getObjValAs? String "r" with
    | "params" => pure FullURL.Read.params
    | "protocol" => pure (.comp .protocol)
    | "username" => pure (.comp .username)
    | "password" => pure (.comp .password)
    | "hostname" => pure (.comp .hostname)
    | "port" => pure (.comp .port)
    | "pathname" => pure (.comp .pathname)
    | "hash" => pure (.comp .hash)
    | "search" => pure (.comp .search)
    | other => throw s!"unknown read {other}"
  return ⟨k, r⟩

/-- A constructor call (sec-svelteurl-constructor, sec-svelteurlsearchparams-constructor). -/
def parseObj (o : Json) : Except String HOp := do
  match ← o.getObjValAs? String "op" with
  | "url" => return .newURL (.str (← o.getObjValAs? String "href")) none
  | "params" => return .newParams (← R20Cmd.pairs (← o.getObjVal? "init"))
  | other => throw s!"unknown object {other}"

/-- An operation (sec-svelteurl-setters, sec-svelteurlsearchparams-writing, sec-flush). -/
def parseOp (o : Json) : Except String MOp := do
  let s (k : String) : Except String String := o.getObjValAs? String k
  match ← s "op" with
  | "append" => return .heap (.pmethod (← nfield o "i") (.append (← s "n") (← s "v")))
  | "setp" => return .heap (.pmethod (← nfield o "i") (.set (← s "n") (← s "v")))
  | "delete" => return .heap (.pmethod (← nfield o "i") (.delete (← s "n") none))
  | "search" => return .heap (.set (← nfield o "i") (.comp .search) (← s "v"))
  | "flush" => return .flush 1000
  | other => throw s!"unknown op {other}"

/-- The value a run read, as the test sees it (sec-svelteurl-getters step 3; the serialization of
    the list for a reading method of `searchParams`). -/
def uvJ : UV → Json
  | .none => Json.null
  | .str s => Json.str s
  | .par _ L => Json.str (R20Cmd.ser L)

/-- The source of a read of a component or of a `searchParams` list. -/
def srcOf : FullURL.Read → FullURL.Src
  | .comp c => .comp c
  | _ => .params

def run (j : Json) : Except String Json := do
  let objs ← (← arr j "objs").mapM parseObj
  let rxs ← (← arr j "rxs").mapM fun r => do
    match r with
    | .arr a => a.toList.mapM parseRead
    | _ => throw "bad reaction"
  let ops ← (← arr j "ops").mapM parseOp
  let prog : List MOp := objs.map MOp.heap ++ [MOp.flush 1000] ++ ops
  let step := mstep R20Cmd.oracle R20Cmd.parser ([] : PList) rxs
  let mut s : MS PList := MS.init rxs
  let mut out : Array Json := #[]
  for o in prog do
    let before := s.m.log.length
    s := step s o
    match o with
    | .flush _ =>
      let ran := s.m.log.drop before
      let entry := ran.map fun (e : Nat) =>
        Json.arr (#[Json.num (e : JsonNumber)] ++ ((rxs.getD e []).map fun x =>
          uvJ ((SvelteReactivity.lookup (s.m.effDeps e) (.src (enc x.k (srcOf x.r)))).getD .none)).toArray)
      out := out.push (Json.arr entry.toArray)
    | _ => pure ()
  return Json.mkObj [("flushes", Json.arr out)]

/-- The subcommand `stdlib-react` (sec-annex-d-stdlib-r1920b-react). -/
def stdlibReact : SvelteCore.Command :=
  { name := "stdlib-react",
    summary := "the model of SvelteStdlib/R1920BReactMachine.lean: reactions that read SvelteURL and searchParams objects as effects of the reactivity machine, and the values each run reads",
    run := run }

end SvelteStdlib.R1920BReactCmd
