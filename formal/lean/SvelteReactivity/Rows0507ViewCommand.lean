/-
  Annex D.1, the teardown view of a flush with several batches (sec-annex-d-lean-rows-05-07): the
  command `svelte-model teardown-view` (sec-annex-d-core-executable). It runs a program of
  top-level user effects in the base machine (`Lifecycle.lean`) and prints, after each
  `flushSync()`, the values that the last call of the teardown of each effect in that flush read
  (the values of `traversal_view` and `commit_view`), and the values of the sources.

  Input: `{ "src": [int], "eff": [{ "fn": [I], "td": [I] }], "ops": [O] }`. An item `I` of the
  function of an effect is `{"r": i}` (Get of source `i`, sec-get) or `{"w": [i, v]}` (Set of
  source `i` to `v`, sec-set), with an optional condition `"if": [k, c]` (made only when the value
  read by the `k`-th read is `c`); an item of a teardown is `{"r": i}` (a read through the teardown
  view, sec-teardownvalue) or `{"w": [i, v]}` (a write, with TeardownWrite, sec-teardownwrite). An
  operation `O` is `{"set": [i, v]}` (sec-set) or `{"flush": true}` (`flushSync()`, sec-flush). The
  effects are the top-level `user` effects `0 .. n - 1`, in tree order, created at the start
  (`init`). The values that a teardown reads are observed through probe sources (`probe`) that only
  the teardown writes and that nothing reads; before each flush the command sets them to -1.
-/
import SvelteReactivity.Rows0507View
import SvelteReactivity.MachineCommand

namespace SvelteReactivity.TView.Cmd

open Lean SvelteReactivity SvelteReactivity.XM.Cmd

/-- An item of the function of an effect or of a teardown. -/
inductive Item where
  | r (i : Nat)
  | w (i : Nat) (v : Int) (cond : Option (Nat × Int))

/-- The probe source that holds the value of the `k`-th read of the teardown of effect `e`. -/
def probe (e k : Nat) : Nat := 1000 + 100 * e + k

/-- The function of an effect (sec-createeffect): its reads (sec-get) and its conditional writes
  (sec-set); `env` holds the values read so far. -/
def mkFn : List Item → List Int → Eff Int
  | [], _ => .done
  | .r i :: rest, env => .read (.src i) (fun v => mkFn rest (env ++ [v]))
  | .w i v c :: rest, env =>
    let go := match c with
      | none => true
      | some (k, x) => env.getD k 0 == x
    if go then .write i v (mkFn rest env) else mkFn rest env

/-- The teardown of effect `e` (sec-runteardown): each read goes to its probe. -/
def mkTd (e : Nat) : List Item → Nat → Eff Int
  | [], _ => .done
  | .r i :: rest, k => .read (.src i) (fun v => .write (probe e k) v (mkTd e rest (k + 1)))
  | .w i v _ :: rest, k => .write i v (mkTd e rest k)

/-- The number of reads of a teardown. -/
def nReads (l : List Item) : Nat := (l.filter (fun x => match x with | .r _ => true | _ => false)).length

def parseItem (j : Json) : Item :=
  match j.getObjValAs? Nat "r" with
  | .ok i => .r i
  | .error _ =>
    let a := j.getObjValD "w"
    let c := match j.getObjVal? "if" with
      | .ok cj => some ((idx cj 0).getNat?.toOption.getD 0, (idx cj 1).getInt?.toOption.getD 0)
      | .error _ => none
    .w ((idx a 0).getNat?.toOption.getD 0) ((idx a 1).getInt?.toOption.getD 0) c

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let effs := (arr (j.getObjValD "eff")).toArray
  let fns := effs.map (fun e => (arr (e.getObjValD "fn")).map parseItem)
  let tds := effs.map (fun e => (arr (e.getObjValD "td")).map parseItem)
  let limit := (j.getObjValAs? Nat "limit").toOption.getD 1000
  let g : Graph Int :=
    { fn := fun _ => .pure 0,
      eff := fun e => mkFn (fns.getD e []) [],
      nEff := effs.size,
      teardown := fun e _ => if (tds.getD e []).isEmpty then none else some (mkTd e (tds.getD e []) 0) }
  let probes := (List.range effs.size).flatMap (fun e => (List.range (nReads (tds.getD e []))).map (probe e))
  let reset := fun (st : St Int) => probes.foldl (fun a p => SvelteReactivity.set g a p (-1)) st
  let st0 := SvelteReactivity.init g (fun i => if i < 1000 then src.getD i 0 else -1)
  let step := fun (acc : List Json × Bool × St Int) (p : Json × Nat) =>
    let (out, ok, st) := acc
    let (o, k) := p
    if let .ok a := o.getObjVal? "set" then
      let i := (idx a 0).getNat?.toOption.getD 0
      let v := (idx a 1).getInt?.toOption.getD 0
      (out, ok, SvelteReactivity.set g st i v)
    else
      match SvelteReactivity.flush g limit (reset st) with
      | .ok st' =>
        let tdj := (List.range effs.size).map (fun e =>
          Json.arr ((List.range (nReads (tds.getD e []))).map (fun r => Json.num (st'.src.val (probe e r)))).toArray)
        (out ++ [Json.mkObj [("op", Json.num k), ("td", Json.arr tdj.toArray),
          ("src", Json.arr ((List.range src.length).map (fun i => Json.num (st'.src.val i))).toArray),
          ("runs", Json.arr ((st'.log.drop st.log.length).map (fun e => toJson e)).toArray)]], ok, st')
      | .depthExceeded st' => (out ++ [Json.mkObj [("op", Json.num k), ("error", Json.str "depth")]], false, st')
      | .error st' => (out ++ [Json.mkObj [("op", Json.num k), ("error", Json.str "error")]], false, st')
  let (out, ok, _) := (arr (j.getObjValD "ops")).zipIdx.foldl step ([], true, st0)
  return Json.mkObj [("ok", Json.bool ok), ("flushes", Json.arr out.toArray)]

/-- The command of the teardown view (`svelte-model teardown-view`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "teardown-view",
     summary := "run a program of top-level user effects with teardowns in the base reactivity machine and print, after each flushSync(), what the last call of each teardown read through the teardown view (Annex D.1)",
     run := run }]

end SvelteReactivity.TView.Cmd
