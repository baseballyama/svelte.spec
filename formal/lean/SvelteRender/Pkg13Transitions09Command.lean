/-
  Annex D.6 (SvelteRender), package 13-transitions-09: the subcommand `transition-outros` of
  `svelte-model` (sec-annex-d-core-executable). It runs `mount` and the operations of the input with the
  functions of `Pkg13Transitions09.lean` and returns, for each, the transitions that start, what the
  teardown functions read, and the elements in the document with their `inert` property and the positions
  of their transitions.
-/
import SvelteCore.Command
import SvelteRender.Pkg13Transitions09

namespace SvelteRender.Pkg13Transitions09

open Lean (Json toJson)
open MotionU (Val)

namespace Cmd

/-- An optional member of an object. -/
def opt {α : Type} (j : Json) (key : String) (dflt : α) (f : Json → Except String α) : Except String α :=
  match j.getObjVal? key with
  | .ok v => f v
  | .error _ => .ok dflt

/-- A list. -/
def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

/-- A directive (sec-transition-directive-static-semantics) with the duration of its configuration. -/
def dirOf (j : Json) : Except String Dir := do
  return { isIn := ← opt j "in" false (·.getBool?), isOut := ← opt j "out" false (·.getBool?),
           global := ← opt j "global" false (·.getBool?), fnVar := 0, parVar := none,
           dur := ← opt j "dur" 0 (·.getNat?) }

/-- What a teardown function reads: a variable or, for a list of variables, a derived. -/
def rdOf (j : Json) : Except String (Option Rd) := do
  match j with
  | .arr _ => return some (.der (← list (·.getNat?) j))
  | _ => return some (.src (← j.getNat?))

/-- The kind of a construct (sec-transition-scopes). -/
def kindOf (j : Json) : Except String Kind := do
  let els ← opt j "else" false (·.getBool?)
  match ← (← j.getObjVal? "blk").getStr? with
  | "if" => return .ifb (← opt j "clauses" 1 (·.getNat?)) els
  | "key" => return .keyb
  | "await" => return .awaitb
  | "each" => return .each els
  | "render" => return .render
  | "comp" => return .comp
  | "dyn" => return .dyn
  | s => .error s!"unknown construct {s}"

/-- The number of the body for a key: that of the `{:else}` of an if or each block is the first one, and an
    each block has a body for each key. -/
def bodyNo : Kind → Val → Nat
  | .keyb, _ | .dyn, _ => 0
  | _, key => key.headD 0

/-- A list of template nodes. -/
def tmplOf : Nat → List Json → Except String T
  | _, [] => .ok .nil
  | 0, _ => .error "the template is too deep"
  | n + 1, j :: rest => do
    let next ← tmplOf n rest
    if let .ok i := j.getObjVal? "el" then
      return .el (← i.getNat?) (← opt j "dirs" [] (list dirOf)) (← opt j "inert" false (·.getBool?))
        (← opt j "td" none rdOf) (← opt j "kids" .nil (fun k => do tmplOf n (← k.getArr?).toList)) next
    let k ← kindOf j
    let bodies ← (← (← j.getObjVal? "bodies").getArr?).toList.mapM
      (fun b => do tmplOf n (← b.getArr?).toList)
    return .slot k (← (← j.getObjVal? "x").getNat?) (fun key => bodies.getD (bodyNo k key) .nil) next

/-- A write `[variable, value]`. -/
def write (j : Json) : Except String (Nat × Val) := do
  match (← j.getArr?).toList with
  | [v, x] => return (← v.getNat?, ← list (·.getNat?) x)
  | _ => .error "expected [variable, value]"

/-- The label of an element: its id and the keys of the items around it. -/
def label (r : Rec) : String := ".".intercalate ((s!"e{r.id}") :: r.path.map toString)

/-- Every element with its record, its `inert` property and its managers. -/
def recs : N → List (Nat × Rec × Bool × List Mgr)
  | .nil => []
  | .el e r i ms a b => (e, r, i, ms) :: (recs a ++ recs b)
  | .slot _ us n => recs us ++ recs n
  | .unit _ _ _ a n => recs a ++ recs n

/-- The report of an operation; `rs` are the records of the elements of all states. An intro that a flush
    starts in content that it then destroys is left out: the run is aborted before it begins
    (sec-runtransition step 2.b), so it has no event. This does not hold for a run with the duration 0, nor
    for one that an outro reverses in the same flush: the content is then destroyed because this outro has
    finished. `old` are the numbers of the elements before the operation: `kept` are the elements that were
    not created by it. -/
def report (rs : List (Nat × Rec × Bool × List Mgr)) (old : List Nat) (W : World) : Json :=
  let name := fun e => match rs.lookup e with | some r => label r.1 | none => "?"
  let zero := fun e i => (rs.lookup e).any (fun r => (r.2.2[i]?).any (·.d.dur == 0))
  let gone := W.evs.filterMap (fun | .gone e => some e | _ => none)
  let out := fun e i => W.evs.any (fun | .outro e' i' _ => e' == e && i' == i | _ => false)
  Json.mkObj [
    ("starts", toJson (W.evs.filterMap fun
      | .intro e i _ => if gone.contains e && !zero e i && !out e i then none else some s!"intro {name e}#{i}"
      | .outro e i _ => some s!"outro {name e}#{i}"
      | _ => none)),
    ("teardowns", toJson (W.evs.filterMap fun
      | .teardown e v => some s!"{name e} {v}"
      | _ => none)),
    ("present", toJson ((recs W.tree).map (fun x => label x.2.1))),
    ("kept", toJson (((recs W.tree).filter (old.contains ·.1)).map (fun x => label x.2.1))),
    ("inert", toJson (((recs W.tree).filter (·.2.2.1)).map (fun x => label x.2.1))),
    ("pos", toJson ((recs W.tree).flatMap (fun x =>
      x.2.2.2.zipIdx.map (fun m => s!"{label x.2.1}#{m.2} {m.1.pos W.now}"))))]

/-- One operation: `{flush: [[variable, value], …]}` or `{frame: milliseconds}`. -/
def opOf (j : Json) : Except String Op := do
  if let .ok w := j.getObjVal? "flush" then return .flush (← list write w)
  return .frame (← (← j.getObjVal? "frame").getNat?)

/-- The mount and the operations of one input. -/
def runOne (j : Json) : Except String Json := do
  let P ← tmplOf 1000 (← (← j.getObjVal? "prog").getArr?).toList
  let env ← opt j "env" [] (list write)
  let mut W := start P env (← opt j "intro" true (·.getBool?))
  let mut rs := recs W.tree
  let mut out := #[report rs [] W]
  for o in (← (← j.getObjVal? "ops").getArr?) do
    let old := els W.tree
    W := step W (← opOf o)
    rs := rs ++ recs W.tree
    out := out.push (report rs old W)
  return Json.mkObj [("ops", Json.arr out)]

end Cmd

/-- The subcommand `transition-outros` (sec-annex-d-core-executable). -/
def outrosCommand : SvelteCore.Command where
  name := "transition-outros"
  summary := "which outros of a template play, what waits for them, and what selecting content again " ++
    "does (input: {prog, env, intro, ops} or an array)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match Cmd.runOne x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => Cmd.runOne j

end SvelteRender.Pkg13Transitions09
