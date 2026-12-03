/-
  Annex D.6 (SvelteRender), the instance tree on the reactivity machine: the subcommand
  `render-link` of `svelte-model` (sec-annex-d-core-executable, sec-annex-d-render-link).

  Input and output: those of `render-components` (`SvelteRender/ComponentsCommand.lean`). The
  phases differ in where their events come from:
  * the mount phase: the events of the instance scripts (`mount`), then the callbacks that the
    reactivity machine of Annex D.1 runs when it flushes the effect tree of the mount
    (`machine_mount`);
  * the steps: those of the instance tree (`step`); their callbacks are a sublist of the machine's
    runs for a mount of the new tree (`step_runs_machine`), and their teardowns are checked against
    those that DestroyEffect of the branch effects of the switched slots runs, one after the other,
    on the machine mounted and flushed for the keys before the step (`machine_branch`,
    `machine_destroys`);
  * the last phase: the removal of the DOM, then the teardowns that DestroyEffect of the root effect
    runs on the machine mounted and flushed for the keys of the last step (`machine_unmount`, and
    `unmount_spec`, which gives the same teardowns for every state of a run).
  The command refuses an input on which the machine and the instance tree disagree (the theorems say
  that they never do). In mode `head` the content of `document.head` and the title are computed
  with `render` and the tiny oracle (`SvelteRender/Tiny.lean`) from the translation `compBody` of the
  head template (`headL`, `lastTitleT`), and the command refuses an input on which they differ from
  the head model of `render-components` (`render_head` and `render_title` prove that they never do).
-/
import SvelteRender.LinkMachineMain
import SvelteRender.ComponentsCommand
import SvelteRender.LinkHead
import SvelteRender.Tiny

namespace SvelteRender.Link.Cmd

open Lean SvelteRender.Comp SvelteRender.Comp.Cmd

/-- The flushed machine of the mount of `t` for the keys `σ` (`machine_mount`, sec-flush). -/
def machineOf (t : Tmpl String Int) (caller : List (Option (CMap String Int)))
    (opt : Option (CMap String Int)) (σ : Nat → Option Nat) :
    Except String (List Row × SvelteReactivity.St Int) :=
  let rs := rows (Comp.mount σ caller opt t).2
  match SvelteReactivity.flush (graphOf rs : SvelteReactivity.Graph Int) 2
      (SvelteReactivity.init (graphOf rs) (fun _ => 0)) with
  | .ok st => .ok (rs, st)
  | _ => .error "the machine did not complete the flush"

/-- The name of the component of the head model at `p` (component.name.capitalized). -/
def hName (p : Path) : String := "H" ++ "_".intercalate (p.map toString)

mutual
/-- The components of the translation of a head template (`HOK`, sec-instantiatecomponent). -/
def hComps : Path → HNode → List (String × CompDef)
  | p, .comp body => (hName p, ⟨[], compBody hName p body⟩) :: hCompsL p 0 body
  | _, .head _ => []
  | p, .node cs => hCompsL p 0 cs

/-- `hComps` of the nodes of a fragment from position `i`. (sec-instantiatecomponent) -/
def hCompsL : Path → Nat → List HNode → List (String × CompDef)
  | _, _, [] => []
  | p, i, n :: ns => hComps (p ++ [i]) n ++ hCompsL p (i + 1) ns
end

/-- The item of head content of an element of `headL` (sec-svelte-head-title). -/
def itemOf {W : Type} : Tree W → Option HItem
  | .elem _ "title" _ [.text s] => some (.title s)
  | .elem _ "meta" _ [.text s] => some (.other s)
  | _ => none

/-- Mode `head`: the head content and the title in the DOM of `render` (`render_head`,
    `render_title`), checked against the head model (svelte-head.client.insert). -/
def runHead (j : Json) : Except String Json := do
  let h ← parseHNode 64 (← j.getObjVal? "head")
  match h with
  | .comp _ => pure ()
  | _ => throw "the head template is not a component"
  let P : Prog := { snippets := [], comps := hComps [] h }
  let ts ← match render P Tiny.ctx 70 [] [.comp (hName []) [] []] with
    | .ok ts => pure ts
    | .error _ => throw "render failed on the translation of the head template"
  let items ← (headL ts).mapM fun x => match itemOf x with
    | some i => pure i
    | none => throw "an element of the head content that is not an item"
  let out := Json.mkObj [("items", Json.arr (items.toArray.map hitemJson)),
    ("title", match lastTitleT (headL ts) with | some s => Json.str s | none => Json.null)]
  let ref ← runComponents j
  if out.compress != ref.compress then throw "render and the head model disagree"
  return out

mutual
/-- The branch effects, numbered as in `rows` from `b`, of the slots that a step to `σ'` switches,
    outermost only, in tree order (sec-updatebranchslot step 4, sec-traverseeffecttree). -/
def swE (σ' : Nat → Option Nat) (b : Nat) : Comp.Eff String Int → List Nat
  | .user .. => []
  | .slot s _ _ _ key br => if σ' s = key then swL σ' (b + 2) br else [b + 1]

/-- `swE` of a list of effects numbered from `b`. (sec-traverseeffecttree) -/
def swL (σ' : Nat → Option Nat) (b : Nat) : List (Comp.Eff String Int) → List Nat
  | [] => []
  | e :: es => swE σ' b e ++ swL σ' (b + sizeE e) es
end

/-- The teardowns of a step from the keys `σ` to `σ'` on the machine: DestroyEffect of the branch
    effects of the switched slots, one after the other, in the state after the first flush of the
    mount for `σ` (`machine_destroys`, sec-updatebranchslot step 4). -/
def stepTds (t : Tmpl String Int) (caller : List (Option (CMap String Int)))
    (opt : Option (CMap String Int)) (σ σ' : Nat → Option Nat) : Except String (List (Ev String Int)) := do
  let (rs, st) ← machineOf t caller opt σ
  let qs := swL σ' 1 (Comp.mount σ caller opt t).2
  let st' := qs.foldl (fun a q => SvelteReactivity.destroyTop (graphOf rs : SvelteReactivity.Graph Int) q a) st
  return (st'.ev.drop st.ev.length).filterMap (tdOfEv rs)

/-- The teardown events of a phase (sec-runteardown). -/
def tdsIn (es : List (Ev String Int)) : List (Ev String Int) :=
  es.filter fun e => match e with
    | .teardown .. => true
    | _ => false

/-- The phases of a run with the mount and the unmount on the machine (sec-annex-d-render-link). -/
def runLink (j : Json) : Except String Json := do
  let mode := (j.getObjValAs? String "mode").toOption.getD "tree"
  if mode == "head" then runHead j
  else
    let t ← parseTmpl 64 (← j.getObjVal? "tree")
    let steps ← (← j.getObjVal? "steps").getArr?
    let ks ← steps.toList.mapM parseKeys
    let opt ← match j.getObjVal? "context" with
      | .ok .null | .error _ => pure none
      | .ok c => some <$> parseMap c
    let caller ← match j.getObjVal? "caller" with
      | .ok .null | .error _ => pure []
      | .ok c => do
        (← c.getArr?).toList.mapM fun m => match m with
          | .null => pure none
          | _ => some <$> parseMap m
    let σs := ks.map keysFn
    let σ0 ← match σs.head? with
      | some σ => pure σ
      | none => throw "no steps"
    let σl := σs.getLast?.getD σ0
    let tree := runSteps t caller opt σs
    -- the mount on the machine
    let (rs, st) ← machineOf t caller opt σ0
    let runs : List (Ev String Int) := st.ev.filterMap (runOf rs)
    let mountPhase := (Comp.mount σ0 caller opt t).1 ++ runs
    -- the unmount on the machine, for the keys of the last step
    let (rs', st') ← machineOf t caller opt σl
    let st'' := SvelteReactivity.destroyTop (graphOf rs' : SvelteReactivity.Graph Int) 0 st'
    let tds : List (Ev String Int) := (st''.ev.drop st'.ev.length).filterMap (tdOfEv rs')
    let lastPhase := Ev.removed [] :: tds
    let middle := (tree.drop 1).dropLast
    -- the teardowns of each step on the machine
    let pairs := (σs.zip (σs.drop 1)).zip middle
    for ((σa, σb), ph) in pairs do
      let tds ← stepTds t caller opt σa σb
      if (evsJson tds).compress != (evsJson (tdsIn ph)).compress then
        throw "the machine and the instance tree disagree on the teardowns of a step"
    let phases := mountPhase :: middle ++ [lastPhase]
    if (Json.arr (phases.toArray.map evsJson)).compress !=
        (Json.arr (tree.toArray.map evsJson)).compress then
      throw "the machine and the instance tree disagree"
    let dom := σs.map (fun σ => instPaths σ [] t) ++ [[]]
    return Json.mkObj [("phases", Json.arr (phases.toArray.map evsJson)),
      ("dom", Json.arr (dom.toArray.map (fun l => Json.arr (l.toArray.map pathJson))))]

/-- The subcommand `render-link` (sec-annex-d-core-executable). -/
def linkCommand : SvelteCore.Command :=
  { name := "render-link"
    summary := "components on the reactivity machine: callbacks of the mount and teardowns of unmount"
    run := runLink }

end SvelteRender.Link.Cmd
