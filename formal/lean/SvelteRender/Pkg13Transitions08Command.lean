/-
  Annex D.6 (SvelteRender), package 13-transitions-08: the subcommand `transition-intros` of
  `svelte-model` (sec-annex-d-core-executable). It runs `mount` or `hydrate` and the operations of the
  input with the functions of `Pkg13Transitions08.lean` and returns, for each, the transitions that
  start and the elements in the document.
-/
import SvelteCore.Command
import SvelteRender.Pkg13Transitions08

namespace SvelteRender.Pkg13Transitions08

open Lean (Json toJson)
open MotionU (Val UDir)

namespace Cmd

/-- An optional member of an object. -/
def opt {α : Type} (j : Json) (key : String) (dflt : α) (f : Json → Except String α) : Except String α :=
  match j.getObjVal? key with
  | .ok v => f v
  | .error _ => .ok dflt

/-- A list. -/
def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

/-- A directive (sec-transition-directive-static-semantics). -/
def dirOf (j : Json) : Except String UDir := do
  return ⟨← opt j "in" false (·.getBool?), ← opt j "out" false (·.getBool?),
    ← opt j "global" false (·.getBool?), 0, none⟩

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
  | "later" => return .later
  | "wait" => return .wait
  | s => .error s!"unknown construct {s}"

/-- The number of the body for a key: an if block has its `{:else}` first, an each block last. -/
def bodyNo : Kind → Val → Nat
  | .keyb, _ | .dyn, _ => 0
  | .each _, key => if key.isEmpty then 1 else 0
  | _, key => key.headD 0

/-- A list of template nodes. -/
def tmplOf : Nat → List Json → Except String T
  | _, [] => .ok .nil
  | 0, _ => .error "the template is too deep"
  | n + 1, j :: rest => do
    let next ← tmplOf n rest
    if let .ok i := j.getObjVal? "el" then
      return .el (← i.getNat?) (← opt j "dirs" [] (list dirOf))
        (← opt j "kids" .nil (fun k => do tmplOf n (← k.getArr?).toList)) next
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

/-- Every element with its record. -/
def recs : N → List (Nat × Rec)
  | .nil => []
  | .el e r _ a b => (e, r) :: (recs a ++ recs b)
  | .slot _ _ us n => recs us ++ recs n
  | .unit _ _ a n => recs a ++ recs n

/-- The outros that have not finished. -/
def todos : N → List (Nat × Nat)
  | .nil => []
  | .el _ _ _ a b => todos a ++ todos b
  | .slot _ _ us n => todos us ++ todos n
  | .unit _ st a n => (match st with | .leaving ts => ts | _ => []) ++ (todos a ++ todos n)

/-- The report of an operation: the starts of transitions and the elements in the document. `rs` are the
    records of the elements of the states before. -/
def report (rs : List (Nat × Rec)) (h : List Ev) (W : World) : Json :=
  let name := fun e => match rs.lookup e with | some r => label r | none => "?"
  Json.mkObj [
    ("starts", toJson (h.filterMap fun
      | .intro e _ => some s!"intro {name e}"
      | .outro e _ => some s!"outro {name e}"
      | _ => none)),
    ("present", toJson ((doc none W.tree).map (fun x => label x.2.1)))]

/-- One operation. `ends` is a list of template ids (all outros without it). -/
def opStep (P : T) (W : World) (j : Json) : Except String World := do
  if let .ok w := j.getObjVal? "flush" then return flush P W (← list write w)
  if let .ok w := j.getObjVal? "ends" then
    let xs := todos W.tree
    match w with
    | .arr ids =>
      let ids ← ids.toList.mapM (·.getNat?)
      let rs := recs W.tree
      return ends W (xs.filter (fun x => (rs.lookup x.1).any (fun r => ids.contains r.id)))
    | _ => return ends W xs
  .error "unknown operation"

/-- The mount and the operations of one input. -/
def runOne (j : Json) : Except String Json := do
  let P ← tmplOf 1000 (← (← j.getObjVal? "prog").getArr?).toList
  let env ← opt j "env" [] (list write)
  let intro ← opt j "intro" none (fun b => return some (← b.getBool?))
  let W0 := if ← opt j "hydrate" false (·.getBool?) then hydrate P env intro else mount P env intro
  let mut rs := recs W0.tree
  let mut out := #[report rs W0.S.hist W0]
  let mut W := W0
  for o in (← (← j.getObjVal? "ops").getArr?) do
    let W' ← opStep P W o
    rs := rs ++ recs W'.tree
    out := out.push (report rs (W'.S.hist.drop W.S.hist.length) W')
    W := W'
  return Json.mkObj [("ops", Json.arr out)]

end Cmd

/-- The subcommand `transition-intros` (sec-annex-d-core-executable). -/
def introsCommand : SvelteCore.Command where
  name := "transition-intros"
  summary := "which transitions of a template start after mount or hydrate and after updates " ++
    "(input: {prog, env, hydrate, intro, ops} or an array)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match Cmd.runOne x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => Cmd.runOne j

end SvelteRender.Pkg13Transitions08
