/-
  Annex D.6 (SvelteRender), work package 13-transitions-04: the subcommand `transition-context` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: `{"prog": [Node], "ders": [[x]], "intro": bool, "env": [[x, [n]]], "ops": [Op]}` (or an array of
  such objects), with

  * Node: `{"el": {id, dyn?, bind?, dirs?, attrs?, natives?}, "kids"}`, `{"blk": "if" | "key" | "each" |
    "dyn", "x", "kids"}`, `{"bnd": able, "kids"}`, `{"comp": [Code], "kids"}`, `{"txt": Code}`;
  * directive: `{in, out, global?, ref?, params?, fn?, delay?, dur?}`, each evaluation
    `{code?, throws?: true | x}`; attribute: `[name, handler]`; native listener:
    `[type, capture, handler]`; handler: `{id, code?}`;
  * Code: a list of `["read", x]`, `["der", d]`, `["bread", b]`, `["track"]`, `["owner"]` (a call of
    `$effect`);
  * Op: `{"flush": [[x, [n]]]}`, `{"settle": true}` (ends the animations in progress, the oldest first,
    until there is none), `{"listen": [target, type, capture, handler]}` with the target `"document"` or the
    id of an element (its first instance).

  Output: for the mount and each operation, the actions of user code (`code`), the calls of
  handlers of each dispatch (`events`), the exceptions and who handled them (`errors`), and after it the
  ids of the elements (`present`), of the failed boundaries (`failed`), and `halted`.
-/
import SvelteRender.Pkg13Transitions04
import SvelteCore.Command

namespace SvelteRender.Pkg13Transitions04

open Lean

namespace Cmd

/-- An optional field. -/
def opt {α : Type} (j : Json) (k : String) (dflt : α) (f : Json → Except String α) : Except String α :=
  match j.getObjVal? k with
  | .ok v => if v.isNull then .ok dflt else f v
  | .error _ => .ok dflt

def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

def at_ (j : Json) (n : Nat) : Except String Json := do
  match (← j.getArr?)[n]? with
  | some v => .ok v
  | none => .error "missing array element"

def actOf (j : Json) : Except String Act := do
  match ← (← at_ j 0).getStr? with
  | "read" => return .read (.src (← (← at_ j 1).getNat?))
  | "der" => return .read (.der (← (← at_ j 1).getNat?))
  | "bread" => return .bread (← (← at_ j 1).getNat?)
  | "track" => return .track
  | "owner" => return .owner
  | s => .error s!"unknown action {s}"

def partOf (j : Json) : Except String Part := do
  let thr ← opt j "throws" Thr.never (fun v => match v with
    | .bool b => .ok (if b then .always else .never)
    | v => do return .ifv (← v.getNat?))
  return { code := ← opt j "code" [] (list actOf), thr }

def dirOf (j : Json) : Except String Dir := do
  return { isIn := ← opt j "in" false (·.getBool?), isOut := ← opt j "out" false (·.getBool?),
           global := ← opt j "global" false (·.getBool?), ref := ← opt j "ref" {} partOf,
           params := ← opt j "params" none (fun v => some <$> partOf v), fn := ← opt j "fn" {} partOf,
           delay := ← opt j "delay" 0 (·.getNat?), dur := ← opt j "dur" 0 (·.getNat?) }

def hdOf (j : Json) : Except String HD := do
  return { id := ← (← j.getObjVal? "id").getNat?, code := ← opt j "code" [] (list actOf) }

def elOf (j : Json) : Except String El := do
  return { id := ← (← j.getObjVal? "id").getNat?, dyn := ← opt j "dyn" false (·.getBool?),
           bind := ← opt j "bind" none (fun v => some <$> v.getNat?),
           dirs := ← opt j "dirs" [] (list dirOf),
           attrs := ← opt j "attrs" [] (list (fun a => do return (← (← at_ a 0).getStr?, ← hdOf (← at_ a 1)))),
           natives := ← opt j "natives" [] (list (fun a => do
             return (← (← at_ a 0).getStr?, ← (← at_ a 1).getBool?, ← hdOf (← at_ a 2)))) }

/-- A fragment from the list of its nodes. -/
def tmplOf : Nat → List Json → Except String Tmpl
  | 0, _ => .error "the template is too deep"
  | _, [] => .ok .nil
  | n + 1, j :: js => do
    let rest ← tmplOf n js
    let kids := opt j "kids" Tmpl.nil (fun v => do tmplOf n (← v.getArr?).toList)
    if let .ok d := j.getObjVal? "el" then return .el (← elOf d) (← kids) rest
    if let .ok k := j.getObjVal? "blk" then
      let k ← match ← k.getStr? with
        | "if" => pure Kind.iff
        | "key" => pure Kind.key
        | "each" => pure Kind.each
        | "dyn" => pure Kind.dyn
        | s => .error s!"unknown block {s}"
      return .blk k (← (← j.getObjVal? "x").getNat?) (← kids) rest
    if let .ok a := j.getObjVal? "bnd" then return .bnd (← a.getBool?) (← kids) rest
    if let .ok cs := j.getObjVal? "comp" then return .comp (← list (list actOf) cs) (← kids) rest
    if let .ok c := j.getObjVal? "txt" then return .txt (← list actOf c) rest
    .error "unknown node"

def valOf (j : Json) : Except String (Nat × Val) := do
  return (← (← at_ j 0).getNat?, ← list (·.getNat?) (← at_ j 1))

/-- Whether a run has an animation in progress. -/
def pending (x : Run) : Bool := !x.aborted && x.phase != .fin

/-- Ends the animations in progress, the oldest first, and again until there is none: the delays of the
    runs, then their durations. -/
def settle (C : Ctx) : Nat → St → St
  | 0, S => S
  | n + 1, S =>
    let rs := (List.range S.runs.length).filter (fun r => (S.runs[r]?.map pending).getD false)
    if rs.isEmpty then S else settle C n (rs.foldl (fun S r => step C S (.fire r)) S)

/-- The id of the element of a node of the event path. -/
def nodeId (S : St) (x : Nat) : Json :=
  if x = 0 then "document" else if x = 1 then "window" else
  match S.els[x - 2]? with
  | some e => toJson e.d.id
  | none => Json.null

def obsJ (S : St) : Obs → List Json
  | .read (.src x) v => ["read", toJson x, toJson v]
  | .read (.der d) v => ["der", toJson d, toJson v]
  | .bread b v => ["bread", toJson b, match v with | some i => nodeId S (nodeOf i) | none => Json.null]
  | .track t => ["track", toJson t]
  | .owner t => ["owner", toJson t]

def siteJ (S : St) : Site → List Json
  | .trans _ i p => ["trans", nodeId S (nodeOf i), toJson p]
  | .handler h x => ["handler", toJson h, nodeId S x]
  | .eff _ => ["effect"]

/-- The observations of a part of the history. -/
def report (S : St) (h : List Ev) : Json :=
  let code := h.filterMap (fun
    | .code s _ _ _ o => some (Json.arr (siteJ S s ++ obsJ S o).toArray)
    | _ => none)
  let events := h.flatMap (fun
    | .disp r _ _ i _ calls => calls.map (fun c => Json.arr #[toJson r.type, nodeId S (nodeOf i),
        toJson c.1.id, nodeId S c.2, toJson r.custom, toJson r.bubbles, toJson r.cancelable,
        toJson r.composed, toJson r.detail])
    | _ => [])
  let errors := h.filterMap (fun
    | .raise (.target i) _ => some (Json.arr #["intro", nodeId S (nodeOf i)])
    | .raise (.block _) _ => some (Json.arr #["block"])
    | .fail b => some (Json.arr #["fail", toJson b])
    | .uncaught => some (Json.arr #["uncaught"])
    | _ => none)
  Json.mkObj [("code", Json.arr code.toArray), ("events", Json.arr events.toArray),
    ("errors", Json.arr errors.toArray), ("present", toJson (S.tree.els.map (fun i => nodeId S (nodeOf i)))),
    ("failed", toJson S.tree.failed), ("halted", toJson S.halted)]

/-- One operation of the input. -/
def opStep (C : Ctx) (S : St) (j : Json) : Except String St := do
  if let .ok w := j.getObjVal? "flush" then return step C S (.flush (← list valOf w))
  if let .ok _ := j.getObjVal? "settle" then return settle C 10000 S
  if let .ok l := j.getObjVal? "listen" then
    let x ← match ← at_ l 0 with
      | .str "document" => pure 0
      | v => do
        let id ← v.getNat?
        match S.tree.els.find? (fun i => (S.els[i]?.map (·.d.id)) == some id) with
        | some i => pure (nodeOf i)
        | none => .error s!"no element {id}"
    return step C S (.listen x (← (← at_ l 1).getStr?) (← (← at_ l 2).getBool?) (← hdOf (← at_ l 3)))
  .error "unknown operation"

/-- The mount and the operations of one input. -/
def runOne (j : Json) : Except String Json := do
  let C : Ctx := { prog := ← tmplOf 1000 (← (← j.getObjVal? "prog").getArr?).toList,
                   ders := ← opt j "ders" [] (list (list (·.getNat?))),
                   intro := ← opt j "intro" true (·.getBool?) }
  let S := mount C (← opt j "env" [] (list valOf))
  let mut out := #[report S S.hist]
  let mut cur := S
  for o in (← (← j.getObjVal? "ops").getArr?) do
    let S ← opStep C cur o
    out := out.push (report S (S.hist.drop cur.hist.length))
    cur := S
  return Json.mkObj [("ops", Json.arr out)]

end Cmd

/-- The subcommand `transition-context` (sec-annex-d-core-executable). -/
def contextCommand : SvelteCore.Command where
  name := "transition-context"
  summary := "the context, order, events and exceptions of transitions of a template " ++
    "(input: {prog, ders, intro, env, ops} or an array)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match Cmd.runOne x with
        | .ok o => pure o
        | .error e => pure (Json.mkObj [("error", Json.str e)]))
      return Json.arr outs.toArray
    | _ => Cmd.runOne j

end SvelteRender.Pkg13Transitions04
