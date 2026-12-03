/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-unify): the command
  `svelte-model machine-server` (sec-annex-d-core-executable), which runs the machine of
  `MachineEffects.lean` with `server` set (sec-effects-runtime-server) on a program in the input format
  of `svelte-model machine` (`MachineCommand.lean`). Its output has the same format: on the server,
  the theorems of `MachineUnifyServer.lean` say that the log has no event of an effect, and that
  `flushSync()` changes nothing.
-/
import SvelteReactivity.MachineCommand

namespace SvelteReactivity.XM.UnifyCmd

open Lean SvelteReactivity SvelteReactivity.XM.Cmd

/-- The command (sec-annex-d-core-executable): the program of `svelte-model machine`, run by the
  server build of the runtime (sec-effects-runtime-server). -/
def runServer (j : Json) : Except String Json := do
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let ders := (arr (j.getObjValD "der")).toArray
  let effs := (arr (j.getObjValD "eff")).toArray
  let limit := (j.getObjValAs? Nat "limit").toOption.getD 1000
  let fuel := (j.getObjValAs? Nat "fuel").toOption.getD 200000
  let x : XGraph Int Nat Unit :=
    { fn := fun d => if h : d < ders.size then parseDer ders[d] else .ret 0,
      strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true,
      listenD := fun d _ => if h : d < ders.size then parseWrites (ders[d].getObjValD "listen") else [] }
  let g : MG Int Nat Unit :=
    { x := x,
      kind := fun t => if h : t < effs.size then (parseEff effs[t]).1 else .user,
      prog := fun t => if h : t < effs.size then (parseEff effs[t]).2 else .done none,
      listenE := fun t _ => if h : t < effs.size then parseWrites (effs[t].getObjValD "listen") else [],
      limit := limit,
      server := true }
  let st0 : MS Int Nat Unit := MS.init (fun i => src.getD i 0)
  let (log, st) := (arr (j.getObjValD "ops")).zipIdx.foldl (fun (acc : List Json × MS Int Nat Unit) (o, k) =>
    let (log, st) := acc
    let n := st.ev.length
    let (op, getv) : TopOp Int × Option Sig :=
      if let .ok a := o.getObjVal? "set" then
        (.set (((idx a 0)).getNat?.toOption.getD 0) (((idx a 1)).getInt?.toOption.getD 0), none)
      else if let .ok a := o.getObjVal? "assign" then
        (.assign (((idx a 0)).getNat?.toOption.getD 0) (((idx a 1)).getInt?.toOption.getD 0), none)
      else if let .ok s := o.getObjVal? "get" then (.get (parseSig s), some (parseSig s))
      else if let .ok t := o.getObjValAs? Nat "mount" then (.mount t fuel, none)
      else if let .ok e := o.getObjValAs? Nat "destroy" then (.destroy e fuel, none)
      else (.flush fuel, none)
    let pre := match getv with
      | some s => some (readE g false s st).2
      | none => none
    let st' := op.run g st
    let evs := (st'.ev.drop n).filterMap evJson
    let evs := match pre with
      | some (.ok v) => evs ++ [Json.arr #[Json.str "get", .num v]]
      | some (.error _) => evs ++ [Json.arr #[Json.str "get", .num (-1 : Int)]]
      | none => evs
    (log ++ evs.map (fun e => Json.arr (#[.num k] ++ (e.getArr?.toOption.getD #[]))), st')) ([], st0)
  return Json.mkObj [("log", Json.arr log.toArray),
    ("src", Json.arr ((List.range src.length).map (fun i => Json.num (st.d.sval i))).toArray),
    ("events", Json.num st.ev.length)]

/-- The command of the server machine (`svelte-model machine-server`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "machine-server",
     summary := "run the extended reactivity machine of the server build (no effect runs, writes schedule nothing) on a program (Annex D.1)",
     run := runServer }]

end SvelteReactivity.XM.UnifyCmd
