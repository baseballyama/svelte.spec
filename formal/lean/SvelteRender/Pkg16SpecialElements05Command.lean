/-
  Annex D.6 (SvelteRender): the subcommand `window-bindings` of `svelte-model` (sec-annex-d-core-executable):
  a page with bindings of `svelte:window` and `svelte:document` on the reactivity machine
  (`SvelteRender/Pkg16SpecialElements05.lean`, `Pkg16SpecialElements05Page.lean`).

  Input (JSON): { "bindings": [[name, variable], ...], "texts": [variable, ...], "copies": [[from, to], ...],
  "firsts": [[from, to], ...] (the effects `cps` and `fs` of `Page`),
  "variables": [<value>, ...], "props": { name: <value>, ... }, "server": [string, ...] or null,
  "steps": [<step>, ...] }. A <value> is null, a Boolean, a number, a string, { "undefined": true } or
  { "node": n }. With `server`, the page is hydrated and these are the texts that the server
  rendered. A <step> is ["assign", variable, <value>], ["change", property, <value>], ["move", x, y],
  ["fire", "window" or "document", type, whether relatedTarget is null], ["wait", milliseconds],
  ["flush"], ["destroy"] or ["create"] (the component instance).

  Output: { "steps": [{ "variables": [<value>, ...], "texts": [string, ...], "props": { name: <value>, ... },
  "calls": [[x, y], ...], "alive": bool }, ...] }: the state after the first flush (the entry 0) and after each step,
  with the calls of `scrollTo` in the step. An error if the page is not well formed (`Page.ok`), a step has a scroll position in
  `change`, or a flush does not complete.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteCore.Command
import SvelteRender.Pkg16SpecialElements05Page

namespace SvelteRender.Pkg16SpecialElements05.Cmd

open Lean SvelteReactivity

/-- The bindings of the tables of sec-createwindowbinding and sec-createdocumentbinding. -/
def allProps : List HProp := [.innerWidth, .innerHeight, .outerWidth, .outerHeight, .devicePixelRatio, .online,
  .activeElement, .fullscreenElement, .pointerLockElement, .visibilityState, .scrollX, .scrollY]

def propOf (j : Json) : Except String HProp := do
  let n ← j.getStr?
  match allProps.find? (fun p => p.name == n) with
  | some p => return p
  | none => throw s!"unknown property {n}"

/-- A value from its JSON form. -/
def valOf (j : Json) : Except String Val :=
  match j with
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .str s => .ok (.str s)
  | .num _ => do return .num (← j.getInt?)
  | _ => match j.getObjVal? "node" with
    | .ok n => do return .node (← n.getNat?)
    | .error _ => match j.getObjVal? "undefined" with
      | .ok _ => .ok .undef
      | .error _ => .error s!"unknown value {j.compress}"

/-- The JSON form of a value. -/
def jsonOf : Val → Json
  | .undef => Json.mkObj [("undefined", true)]
  | .null => .null
  | .bool b => .bool b
  | .num n => toJson n
  | .str s => .str s
  | .node n => Json.mkObj [("node", toJson n)]

/-- The parts of a JSON array. -/
def parts (j : Json) : Except String (List Json) := do return (← j.getArr?).toList

/-- A step from its JSON form; a time is relative to the current one. -/
def stepOf (now : Nat) (j : Json) : Except String Step := do
  match ← parts j with
  | [.str "assign", i, v] => return .assign (← i.getNat?) (← valOf v)
  | [.str "change", p, v] =>
    let p ← propOf p
    if p.isScroll then throw "a scroll position changes by move" else return .change p (← valOf v)
  | [.str "move", x, y] => return .move (← valOf x) (← valOf y)
  | [.str "fire", .str t, .str e, .bool r] =>
    return .fire (← match t with
      | "window" => .ok .window
      | "document" => .ok .document
      | _ => .error s!"unknown target {t}") ⟨e, r⟩
  | [.str "wait", n] => return .advance (now + (← n.getNat?))
  | [.str "flush"] => return .flush 50
  | [.str "destroy"] => return .destroy 0
  | [.str "create"] => return .create 0
  | _ => throw s!"unknown step {j.compress}"

/-- What a page shows. -/
def shown (P : Page) (vars : Nat) (old st : St W) : Json :=
  let new := (hst st).drop (hst old).length
  Json.mkObj [
    ("variables", Json.arr ((List.range vars).map fun i => jsonOf (vr st i).v).toArray),
    ("texts", Json.arr ((List.range P.txs.length).map fun j => jsonOf (cel st (.txt j)).v).toArray),
    ("props", Json.mkObj (allProps.map fun p => (p.name, jsonOf (cel st (.prop p)).v))),
    ("calls", Json.arr (new.filterMap fun
      | .call _ _ x y => some (Json.arr #[jsonOf x, jsonOf y])
      | _ => none).toArray),
    ("alive", (!st.dead 0 : Bool))]

/-- Runs a step of the program with `step`; a flush that does not complete is an error. -/
def runStep (P : Page) (s : Step) (st : St W) : Except String (St W) :=
  match s with
  | .flush n => match flush P.app.graph n st with
    | .ok _ => .ok (step P.app st s)
    | _ => .error "the flush does not complete"
  | _ => .ok (step P.app st s)

/-- What the command runs is what the theorems speak about. -/
theorem runStep_step (P : Page) (s : Step) (st st' : St W) (h : runStep P s st = .ok st') : st' = step P.app st s := by
  unfold runStep at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

/-- `window-bindings` (sec-annex-d-core-executable). -/
def windowBindingsCommand : SvelteCore.Command where
  name := "window-bindings"
  summary := "the bindings of svelte:window and svelte:document of a page, with its flushes and its events"
  run j := do
    let list (k : String) := do parts (← j.getObjVal? k)
    let P : Page := {
      bs := ← (← list "bindings").mapM fun b => do match ← parts b with
        | [p, x] => return (← propOf p, ← x.getNat?)
        | _ => throw "a binding is a name and a variable"
      txs := ← (← list "texts").mapM (·.getNat?)
      cps := ← (← list "copies").mapM fun c => do match ← parts c with
        | [x, y] => return (← x.getNat?, ← y.getNat?)
        | _ => throw "a copy is two variables"
      fs := ← (← list "firsts").mapM fun c => do match ← parts c with
        | [x, y] => return (← x.getNat?, ← y.getNat?)
        | _ => throw "a record is two variables" }
    if !P.ok then throw "two bindings have the same variable"
    let vars ← (← list "variables").mapM valOf
    let pj ← j.getObjVal? "props"
    let props ← allProps.mapM fun p => match pj.getObjVal? p.name with
      | .ok v => do return (p, ← valOf v)
      | .error _ => .ok (p, Val.undef)
    let prop (p : HProp) : Val := ((props.find? (fun q => q.1 = p)).map (·.2)).getD .undef
    let var (i : Nat) : Val := vars[i]?.getD .undef
    let vals ← match ← j.getObjVal? "server" with
      | .null => pure (mountVals prop 0 var)
      | t => do
        let ts ← (← parts t).mapM (·.getStr?)
        pure (hydrateVals prop 0 var (fun i => ts[i]?.getD ""))
    let st0 := init P.app.graph vals
    let st1 ← runStep P (.flush 50) st0
    let r ← (← list "steps").foldlM (fun (r : St W × List Json) s => do
      let st ← runStep P (← stepOf (clock r.1) s) r.1
      return (st, r.2 ++ [shown P vars.length r.1 st])) (st1, [shown P vars.length st0 st1])
    return Json.mkObj [("steps", Json.arr r.2.toArray)]

end SvelteRender.Pkg16SpecialElements05.Cmd
