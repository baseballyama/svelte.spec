/-
  Annex D.6 (SvelteRender), work package 11-bindings-08: the subcommand `bind-this`.

  Input: `init`, the values of places at the start (`[object, key, value]`); `raw`, the objects that are not reactive;
  `script` and `tpl`, the page's component; `ctl`, the values of the blocks (`sel`: a number or null, `lists`); `watch`, the
  places to report; and `steps`: `{"writes": [...], "ctl": {...}}` or `"unmount"`. A template is a list of `{"bind": dir}`,
  `{"comp": script, "kids": [...]}`, `{"sel": v, "kids": [...]}` and `{"each": v, "keyed": bool, "kids": [...]}`.
  Output: after the first render and each step, the elements of the page in order, the watched values and the log. The states
  are those of `mount`, `Page.step` and `Page.unmount`, which the theorems of `Pkg11Bindings08Reqs.lean` are about.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteRender.Pkg11Bindings08

namespace SvelteRender.Pkg11Bindings08.Cmd

open Lean

/-- A property key: a string or a number. -/
def keyOf (j : Json) : Except String Key :=
  match j with
  | .str s => .ok (.s s)
  | _ => .n <$> j.getNat?

/-- A value of the program: null, `{"undef": true}`, `{"obj": n}` or a number. -/
def valOf (j : Json) : Except String Val := do
  if j.isNull then return .null
  if let .ok n := j.getObjValAs? Nat "obj" then return .obj n
  if let .ok _ := j.getObjVal? "undef" then return .undef
  return .prim (← j.getNat?)

/-- A place with a value. -/
def writeOf (j : Json) : Except String (Cell × Val) := do
  let .ok [o, k, v] := fromJson? (α := List Json) j | throw s!"not a write: {j.compress}"
  return ((← o.getNat?, ← keyOf k), ← valOf v)

/-- A step of a member chain: a key or `{"part": i}`. -/
def stepOf (j : Json) : Except String Step := do
  if let .ok i := j.getObjValAs? Nat "part" then return .part i
  return .lit (← keyOf j)

/-- A member chain `{"deep": bool, "root": n, "init": [...], "last": step}`. -/
def chainOf (j : Json) : Except String Acc := do
  return chainAcc (← j.getObjValAs? Bool "deep") (← j.getObjValAs? Nat "root") (← (← j.getObjValAs? (List Json) "init").mapM stepOf)
    (← stepOf (← j.getObjVal? "last"))

/-- The accessors of a directive: a member chain, or `{"get": chain or null, "set": chain or null}`: a getter that returns
    `undefined`, a setter that assigns nothing. -/
def accOf (j : Json) : Except String Acc := do
  match j.getObjVal? "get", j.getObjVal? "set" with
  | .ok g, .ok s =>
    let get ← if g.isNull then pure (fun _ _ => Val.undef) else (·.get) <$> chainOf g
    let set ← if s.isNull then pure (fun _ _ _ => some []) else (·.set) <$> chainOf s
    return ⟨get, set⟩
  | _, _ => chainOf j

/-- A directive. -/
def dirOf (j : Json) : Except String Dir := do
  return ⟨← accOf (← j.getObjVal? "acc"), ← j.getObjValAs? Bool "inst", ← j.getObjValAs? Nat "up",
    ← j.getObjValAs? (List (Nat × Bool)) "refs", (j.getObjValAs? String "tag").toOption⟩

/-- A logged read of a place. -/
def lookOf (j : Json) : Except String Look := do
  let a ← chainOf (← j.getObjVal? "read")
  return ⟨← j.getObjValAs? String "label", fun rd => a.get rd []⟩

/-- The script of a component. -/
def scriptOf (j : Json) : Except String Script := do
  let looks (k : String) : Except String (List Look) := do (← j.getObjValAs? (List Json) k).mapM lookOf
  let opt (e : Json) (k : String) : Except String (Option Look) :=
    match e.getObjVal? k with
    | .ok l => some <$> lookOf l
    | .error _ => .ok none
  return ⟨← looks "init", ← looks "pre", ← (← j.getObjValAs? (List Json) "effs").mapM (fun e => return ⟨← opt e "run", ← opt e "tear"⟩)⟩

/-- A template. -/
partial def tmOf : List Json → Except String Tm
  | [] => return .nil
  | j :: js => do
    let rest ← tmOf js
    if let .ok d := j.getObjVal? "bind" then return .bind (← dirOf d) rest
    let kids ← tmOf (← j.getObjValAs? (List Json) "kids")
    if let .ok s := j.getObjVal? "comp" then return .comp (← scriptOf s) kids rest
    if let .ok v := j.getObjValAs? Nat "sel" then return .block (.sel v) kids rest
    return .block (.each (← j.getObjValAs? Nat "each") (← j.getObjValAs? Bool "keyed")) kids rest

/-- The values of the blocks. -/
def ctlOf (j : Json) : Except String Ctl := do
  let sel ← j.getObjValAs? (List (Option Nat)) "sel"
  let lists ← j.getObjValAs? (List (List Nat)) "lists"
  return ⟨fun v => (sel[v]?).join, fun v => lists.getD v []⟩

/-- A value in the output; a proxy is shown as its target. -/
def valJ : Val → Json
  | .undef => .str "undefined"
  | .null => .str "null"
  | .ref t | .proxy t => .mkObj [("el", toJson t.id)]
  | .obj n => .mkObj [("obj", toJson n)]
  | .prim n => toJson n

/-- The name of a phase. -/
def phJ : Ph → String
  | .script => "script"
  | .pre => "pre"
  | .effect => "effect"
  | .tear => "tear"

/-- An event; the calls of bindings without a tag are not observable. -/
def evJ : Ev → Option Json
  | .read ph l v => some (.arr #[phJ ph, l, valJ v])
  | .call b v => b.dir.tag.map (fun t => .arr #["call", t, valJ v])

/-- The elements of the content, in order. -/
def elements : Live → List Nat
  | .nil => []
  | .bind b r => (if b.tgt.inst then [] else [b.tgt.id]) ++ elements r
  | .comp _ _ k r | .block _ _ k r | .node _ _ _ k r => elements k ++ elements r

/-- The report of a state; `skip` events were reported before. -/
def stateJ (watch : List Cell) (l : Live) (skip : Nat) (w : World) : Json :=
  .mkObj [("els", toJson (elements l)), ("cells", toJson (watch.map (fun x => valJ (w.cur x)))),
    ("log", toJson ((w.log.drop skip).filterMap evJ)), ("thrown", toJson w.thrown)]

/-- The run of an input. -/
def runPage (j : Json) : Except String Json := do
  let init ← (← j.getObjValAs? (List Json) "init").mapM writeOf
  let rawObjs ← j.getObjValAs? (List Nat) "raw"
  let raw : Cell → Bool := fun x => rawObjs.contains x.1
  let watch ← (← j.getObjValAs? (List (Nat × Json)) "watch").mapM (fun (o, k) => return (o, ← keyOf k))
  let c ← ctlOf (← j.getObjVal? "ctl")
  let p0 := mount raw (← scriptOf (← j.getObjVal? "script")) (← tmOf (← j.getObjValAs? (List Json) "tpl")) c (puts (fun _ => .undef) init)
  let mut p := p0
  let mut out := #[stateJ watch p.live 0 p.w]
  for s in ← j.getObjValAs? (List Json) "steps" do
    let skip := p.w.log.length
    if let .str "unmount" := s then
      let w := p.unmount raw
      p := ⟨.nil, p.n, w⟩
    else
      p := p.step raw (← (← s.getObjValAs? (List Json) "writes").mapM writeOf) (← ctlOf (← s.getObjVal? "ctl"))
    out := out.push (stateJ watch p.live skip p.w)
  return .mkObj [("states", .arr out)]

/-- The subcommand `bind-this` (sec-annex-d-render-pkg-11-08). -/
def command : SvelteCore.Command where
  name := "bind-this"
  summary := "run a page of components, blocks and each items with bind:this directives"
  run := runPage

end SvelteRender.Pkg11Bindings08.Cmd
