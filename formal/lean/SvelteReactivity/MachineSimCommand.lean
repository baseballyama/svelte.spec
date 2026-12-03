/-
  Annex D.1, the effects of the extended machine and of the base machine at the end of each flush
  (sec-annex-d-lean-machine-sim): the command `svelte-model machine-sim`
  (sec-annex-d-core-executable). It reads a program of the fragment of `sim_flush` (top-level effects
  whose functions only read, deriveds and effects with conditional reads), runs the same operations
  in the base machine (`Lifecycle.lean`) and in the extended machine (`MachineEffects.lean`, through
  the translation `ofBaseM`), and prints, after each `flushSync()`, what the last run of each live
  effect read in each machine, the effects that the flush ran in each (the base machine in its
  order, `sim_flush_runs`), and whether the two agree, as `sim_flush` says they do (the same
  effects run is checked by execution only: `sim_flush_runs` proves at most one run of each, and
  only of live effects, not that the two machines run the same ones).

  Input: `{ "src": [int], "der": [{ "reads": [R], "ret": E }], "eff": [{ "reads": [R] }],
  "ops": [O] }`, where a read `R` is a signal (`{"s": i}` or `{"d": j}`) with an optional condition
  `"ifz": k` (read only when the value at position `k` of the values read so far is 0) or `"ifnz": k`
  (only when it is not 0); a read that is skipped contributes the value 0. `E` is an expression of
  `svelte-model machine` over those values. An operation `O` is `{"mount": true}` (create the next
  effect of the numbering from outside any reaction, sec-createeffect), `{"set": [i, v]}` (sec-set),
  `{"get": sig}` (sec-get), `{"flush": true}` (`flushSync()`, sec-flush) or `{"destroy": e}`
  (sec-destroyeffect).
-/
import SvelteReactivity.MachineSim
import SvelteReactivity.MachineCommand

namespace SvelteReactivity.XSim.Cmd

open Lean SvelteReactivity SvelteReactivity.XM SvelteReactivity.XM.Cmd SvelteReactivity.XSim

/-- A read of the function of a derived or an effect, with its condition (sec-get,
  sec-reactivity-dynamic-dependencies). -/
structure RI where
  sig : Sig
  cond : Option (Bool × Nat)

/-- Whether a read with this condition is made (sec-reactivity-dynamic-dependencies). -/
def condOk (c : Option (Bool × Nat)) (env : List Int) : Bool :=
  match c with
  | none => true
  | some (z, k) => if z then env.getD k 0 == 0 else env.getD k 0 != 0

/-- The function of a derived (sec-createderived). -/
def mkProg (ret : Ex) : List RI → List Int → Prog Int
  | [], env => .pure (ret.eval env)
  | r :: rs, env =>
    if condOk r.cond env then .read r.sig (fun v => mkProg ret rs (env ++ [v])) else mkProg ret rs (env ++ [0])

/-- The function of an effect, which only reads (`BRO`, sec-createeffect). -/
def mkEff : List RI → List Int → Eff Int
  | [], _ => .done
  | r :: rs, env =>
    if condOk r.cond env then .read r.sig (fun v => mkEff rs (env ++ [v])) else mkEff rs (env ++ [0])

/-- A read of the input (sec-get). -/
def parseRI (j : Json) : RI :=
  { sig := parseSig j,
    cond := match j.getObjValAs? Nat "ifz", j.getObjValAs? Nat "ifnz" with
      | .ok k, _ => some (true, k)
      | _, .ok k => some (false, k)
      | _, _ => none }

/-- A signal as JSON (sec-reactivity-signals). -/
def sigJson : Sig → Json
  | .src i => Json.mkObj [("s", Json.num i)]
  | .der j => Json.mkObj [("d", Json.num j)]

/-- The dependencies of the last run of an effect of the base machine (sec-commitdependencies). -/
def depsB (b : St Int) (e : Nat) : Json :=
  Json.arr ((b.effDeps e).map (fun d => Json.arr #[sigJson d.sig, Json.num d.val])).toArray

/-- The dependencies of the last run of an effect of the extended machine (sec-commitdependencies). -/
def depsX (x : MS Int Unit Unit) (e : Nat) : Json :=
  match x.effs e with
  | some r => Json.arr (r.deps.filterMap (fun d => match d.val with
      | .ok v => some (Json.arr #[sigJson d.sig, Json.num v])
      | .error _ => none)).toArray
  | none => Json.null

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let ders := (arr (j.getObjValD "der")).toArray
  let effs := (arr (j.getObjValD "eff")).toArray
  let limit := (j.getObjValAs? Nat "limit").toOption.getD 1000
  let fuel := (j.getObjValAs? Nat "fuel").toOption.getD 200000
  let bg : Graph Int :=
    { fn := fun d => if h : d < ders.size then
          mkProg (parseEx (ders[d].getObjValD "ret")) ((arr (ders[d].getObjValD "reads")).map parseRI) []
        else .pure 0,
      eff := fun e => if h : e < effs.size then mkEff ((arr (effs[e].getObjValD "reads")).map parseRI) [] else .done,
      nEff := effs.size }
  let g : MG Int Unit Unit := ofBaseM bg (fun a b => decide (a = b)) () (fun _ => true) limit
  let b0 : St Int := SvelteReactivity.init bg (fun i => src.getD i 0)
  let x0 : MS Int Unit Unit := MS.init (fun i => src.getD i 0)
  let step := fun (acc : List Json × Bool × St Int × MS Int Unit Unit) (p : Json × Nat) =>
    let (out, ok, b, x) := acc
    let (o, k) := p
    if let .ok a := o.getObjVal? "set" then
      let i := (idx a 0).getNat?.toOption.getD 0
      let v := (idx a 1).getInt?.toOption.getD 0
      (out, ok, SvelteReactivity.set bg b i v, (TopOp.set i v).run g x)
    else if let .ok sj := o.getObjVal? "get" then
      let s := parseSig sj
      let (ds, bv) := SvelteReactivity.get bg b.src s b.ds
      let xv := (readE g false s x).2
      let agree := match xv with | .ok v => v == bv | .error _ => false
      (out ++ [Json.mkObj [("op", Json.num k), ("get", Json.num bv),
          ("devals", Json.arr ((List.range ders.size).map (fun j => toJson (ds.runs j - b.ds.runs j))).toArray),
          ("agree", Json.bool agree)]],
        ok && agree, { b with ds := ds }, (TopOp.get s).run g x)
    else if let .ok e := o.getObjValAs? Nat "destroy" then
      let okx := decide (e < x.next) && !(go g fuel (.destroyE e) x).exc
      (out, ok && okx, destroyTop bg e b, (TopOp.destroy e fuel).run g x)
    else if (o.getObjVal? "mount").isOk then
      let okx := decide (x.next < bg.nEff) && !(go g fuel (.spawn x.next) x).exc
      (out, ok && okx, b, (TopOp.mount x.next fuel).run g x)
    else
      let okx := !(go g fuel .flush x).exc
      let x' := (TopOp.flush fuel).run g x
      match SvelteReactivity.flush bg limit b with
      | .ok b' =>
        let live := (List.range x'.next).filter (fun e => x'.live e)
        -- the runs of the flush: in the base machine the entries it adds to `log`, in the extended
        -- machine the runs it starts (`sim_flush_runs`); they must be the same effects
        let bruns := b'.log.drop b.log.length
        let xruns := (x'.ev.drop x.ev.length).filterMap (fun ev => match ev with
          | .start e _ => some e
          | _ => none)
        let agree := live.all (fun e => (depsB b' e).compress == (depsX x' e).compress) &&
          (List.range x'.next).all (fun e => x'.live e == b'.live e) &&
          bruns.mergeSort == xruns.mergeSort && decide bruns.Nodup
        (out ++ [Json.mkObj [("op", Json.num k), ("live", Json.arr (live.map (fun e => toJson e)).toArray),
          ("base", Json.arr (live.map (depsB b')).toArray), ("ext", Json.arr (live.map (depsX x')).toArray),
          ("runs", Json.arr (bruns.map (fun e => toJson e)).toArray),
          ("extRuns", Json.arr (xruns.map (fun e => toJson e)).toArray),
          ("devals", Json.arr ((List.range ders.size).map (fun j => toJson (b'.ds.runs j - b.ds.runs j))).toArray),
          ("agree", Json.bool agree)]], ok && okx && agree, b', x')
      | _ => (out ++ [Json.mkObj [("op", Json.num k), ("error", Json.str "base flush did not complete")]], false, b, x')
  let (out, ok, _, _) := (arr (j.getObjValD "ops")).zipIdx.foldl step ([], true, b0, x0)
  return Json.mkObj [("ok", Json.bool ok), ("flushes", Json.arr out.toArray)]

/-- The command of the agreement of the two machines (`svelte-model machine-sim`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "machine-sim",
     summary := "run a program of top-level effects that only read in the base and the extended reactivity machines and print, after each flushSync(), the effects it ran and what each live effect last read (Annex D.1)",
     run := run }]

end SvelteReactivity.XSim.Cmd
