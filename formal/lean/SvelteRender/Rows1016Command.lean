/-
  Annex D.6 (SvelteRender), rows 10, 14, 15 and 16: the subcommand `render-update` of
  `svelte-model` (sec-annex-d-core-executable, sec-annex-d-render-rows-1016).

  Input (JSON):
    { "tree": <T>,                          -- the root component, as for `render-components`
      "init": {"0": 0, "1": null, ...},     -- the initial values of the sources (the slot keys)
      "phases": [[[s, v], ...], ...],       -- each phase: writes of sources (v: key or null),
                                            -- in order, then flushSync()
      "context": [["a", 1], ...] | null,    -- the `context` option of mount
      "caller": [[["a", 1], ...] | null, ...] } -- the context maps of the caller of mount
  Output: { "phases": [the mount and its flush, each phase, unmount], "dom": [the instances in the
  document after each, in document order (`instPaths` for the values of the sources), and [] after
  unmount] }, events as in `render-components`.

  The events are those that the update machine logs (`mountM`, `setM`, `flushM`, `unmountM`). The
  command also runs the instance tree driven by the same operations (`treeOp`) and refuses an
  input on which the two disagree; `machine_updates` proves that they never do.
-/
import SvelteRender.Rows1016Machine
import SvelteRender.ComponentsCommand

namespace SvelteRender.Upd.Cmd

open Lean SvelteRender.Comp SvelteRender.Comp.Cmd

/-- A write of a phase: the source and the key (sec-set). -/
def parseWrite (j : Json) : Except String (Nat × Option Nat) := do
  let a ← j.getArr?
  let s ← (a[0]?.getD Json.null).getNat?
  match a[1]?.getD Json.null with
  | .null => pure (s, none)
  | v => pure (s, some (← v.getNat?))

/-- The operations of a run: the writes of each phase (sec-set), then `flushSync()` (sec-flush),
    and at the end `unmount` (sec-unmount) (sec-annex-d-render-rows-1016). -/
def opsOf (phases : List (List (Nat × Option Nat))) : List (List Op) :=
  phases.map (fun ws => ws.map (fun w => Op.set w.1 w.2) ++ [Op.flush]) ++ [[Op.unmount]]

/-- Runs the phases on the machine and on the instance tree: the events of each phase and the
    values of the sources after it (sec-annex-d-render-rows-1016). -/
def runPhases (t : Tmpl String Int) (caller : List (Option (CMap String Int))) (opt : Option (CMap String Int))
    (src : Nat → Option Nat) (phases : List (List Op)) :
    List (List (Ev String Int)) × List (List (Ev String Int)) × List (Nat → Option Nat) :=
  let st0 := flushM (mountM src caller opt t)
  let ts0 := treeOp .flush (treeMount src caller opt t)
  let rec go (st : MS String Int) (ts : TS String Int) :
      List (List Op) → List (List (Ev String Int)) × List (List (Ev String Int)) × List (Nat → Option Nat)
    | [] => ([], [], [])
    | os :: more =>
      let st' := os.foldl (fun a o => o.run a) st
      let ts' := os.foldl (fun a o => treeOp o a) ts
      let r := go st' ts' more
      (st'.log.drop st.log.length :: r.1, ts'.log.drop ts.log.length :: r.2.1, st'.src :: r.2.2)
  let r := go st0 ts0 phases
  (st0.log :: r.1, ts0.log :: r.2.1, src :: r.2.2)

/-- The command (sec-annex-d-render-rows-1016). -/
def runUpdate (j : Json) : Except String Json := do
  let t ← parseTmpl 64 (← j.getObjVal? "tree")
  let init ← parseKeys (← j.getObjVal? "init")
  let phs ← (← j.getObjVal? "phases").getArr?
  let phases ← phs.toList.mapM fun p => do (← p.getArr?).toList.mapM parseWrite
  let opt ← match j.getObjVal? "context" with
    | .ok .null | .error _ => pure none
    | .ok c => some <$> parseMap c
  let caller ← match j.getObjVal? "caller" with
    | .ok .null | .error _ => pure []
    | .ok c => do
      (← c.getArr?).toList.mapM fun m => match m with
        | .null => pure none
        | _ => some <$> parseMap m
  let r := runPhases t caller opt (keysFn init) (opsOf phases)
  let mj := r.1.map evsJson
  let tj := r.2.1.map evsJson
  if (Json.arr mj.toArray).compress != (Json.arr tj.toArray).compress then
    throw "the update machine and the instance tree disagree"
  let srcs := r.2.2
  -- the keys after each phase but the last (unmount), then the empty document
  let dom := (srcs.take (srcs.length - 1)).map (fun σ => instPaths σ [] t) ++ [[]]
  return Json.mkObj [("phases", Json.arr mj.toArray),
    ("dom", Json.arr (dom.toArray.map (fun l => Json.arr (l.toArray.map pathJson))))]

/-- The subcommand `render-update` (sec-annex-d-core-executable). -/
def updateCommand : SvelteCore.Command :=
  { name := "render-update"
    summary := "the update machine: writes, flushes and unmount of an instance tree with a dynamic effect tree"
    run := runUpdate }

end SvelteRender.Upd.Cmd
