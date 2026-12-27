/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: the subcommand `motion-reactive` of `svelte-model`
  (sec-annex-d-core-executable). It runs `act` and `srv`, the machines of the theorems, with the programs `springSet`, `tweenSet`, `springAssign`,
  `tweenAssign`, `springOfP`, `tweenOfP`, `tagFn` and `frameP` that the theorems are about.

  Input: { "acts": [act, ...], "tags": [effect, ...], "cells": [cell, ...] }, or { "server": [stmt, ...] }, or a list of these. Cells, deriveds
  and effects are named by their numbers in creation order; the cell 0 is the clock. A `Spring` has the cells current, target, plain slots,
  stiffness, damping, precision, and a `Tween` the cells current, target, plain slots; the object is named by its first cell.
    act    ["code", [stmt, ...]], ["flush"], ["frame", now, [object, ...]], ["destroy", effect]
    object ["S", cell] or ["T", cell]
    stmt   ["state", v], ["spring", v, o], ["tween", v, o], ["springOf", read, o], ["tweenOf", read, o], ["derived", [stmt, ...]],
           ["effect", "user" | "pre", [stmt, ...]], ["tag", [cell, ...], "runes" | "legacy"] (a template expression over
           sources, in runes mode or in an unmarked legacy component), ["show", [read, ...]] (the same over
           any signals), ["set", object, v, o], ["assign", object, property, v], ["write", cell, v], ["read", read],
           ["say", [read, ...]], ["untracked", stmt] (a `set` or `assign` inside `untrack`), ["tagIf", cell, [cell, ...], [cell, ...],
           "runes" | "legacy"] (a template expression that reads the first cells if the value of `cell` is truthy, and the others if not),
           ["try", [stmt, ...]] (says "unsafe", "threw" or "ok"), ["return", [read, ...]]
    read   ["c", cell], ["d", derived], or ["s"], the last `state` of the same function
  with the values v and the options of `spring-class` and `tween-class`. Output: for every act { "threw": null | "unsafe" | "threw",
  "says": [v, ...], "texts": [v, ...], "cells": [v, ...] }: what was said during the act, the texts of the tags and the values of the cells after
  it; for the server { "value": v } or { "threw": ... }.
-/
import SvelteStdlib.Pkg21StdlibMotion09Command
import SvelteStdlib.Pkg21StdlibMotion12Of
import SvelteStdlib.Pkg21StdlibMotion12Server
import SvelteStdlib.Pkg21StdlibMotion12Expr

namespace SvelteStdlib
namespace Pkg21StdlibMotion12
namespace Command

open Lean SvelteReactivity.Pkg07Reactivity09
open SvelteReactivity (Sig)
open Pkg21StdlibMotion01 (Dbl parseD)
open Pkg21StdlibMotion09 (parseVal parseProps)

/-- The host of the tests: Strings to Numbers by a table, and the clock in the cell 0. (sec-frame-tasks) -/
def host : Host := ⟨Pkg21StdlibMotion07.tableJs, 0⟩

/-- The object whose first cell is `b`. (sec-spring-constructor, sec-tween-constructor) -/
def springAtCell (b : Nat) : SRef := ⟨⟨b, b + 1, b + 2⟩, b + 3, b + 4, b + 5⟩
def tweenAtCell (b : Nat) : TRef := ⟨b, b + 1, b + 2⟩

/-- `try { p } catch (x) { ... }`: goes on with the completion of `p`. -/
def attempt : Prog MV → (Except (Err MV) MV → Prog MV) → Prog MV
  | .ret v, f => f (.ok v)
  | .throw x, f => f (.error x)
  | .read u s k, f => .read u s fun r => attempt (k r) f
  | .write u i v k, f => .write u i v fun r => attempt (k r) f
  | .mkSrc v k, f => .mkSrc v fun i => attempt (k i) f
  | .mkDer fn k, f => .mkDer fn fun d => attempt (k d) f
  | .mkEff kind fn k, f => .mkEff kind fn fun r => attempt (k r) f
  | .say v p, f => .say v (attempt p f)

/-- What a completion is called in the output. (sec-checkmutation) -/
def errName : Err MV → String
  | .unsafeMutation => "unsafe"
  | .user _ => "threw"
  | .overflow => "overflow"
  | _ => "other"

/-- A list of values as one value. -/
def listOf (vs : List MV) : MV := .js (.arr 0 (vs.map MV.val))

/-- An object. (sec-annex-d-core-executable) -/
def parseObj (j : Json) : Except String Obj := do
  match (← j.getArr?).toList with
  | [.str "S", b] => return .spring (springAtCell (← b.getNat?))
  | [.str "T", b] => return .tween (tweenAtCell (← b.getNat?))
  | _ => .error s!"no object: {j.compress}"

/-- A signal that is read. (sec-annex-d-core-executable) -/
def parseRead (last : Nat) (j : Json) : Except String Sig := do
  match (← j.getArr?).toList with
  | [.str "c", i] => return .src (← i.getNat?)
  | [.str "d", i] => return .der (← i.getNat?)
  | [.str "s"] => return .src last
  | _ => .error s!"no signal: {j.compress}"

/-- Reads signals with Get, in order; `readAll` for sources. (sec-get) -/
def readSigs : List Sig → (List MV → Prog MV) → Prog MV
  | [], f => f []
  | s :: ss, f => .read false s (orThrow fun v => readSigs ss fun vs => f (v :: vs))

/-- The expression that reads the cells and has the list of their values. (sec-annex-d-core-executable) -/
def cellsExpr : List Nat → List MV → Expr
  | [], vs => .value (listOf vs)
  | i :: is, vs => .read i fun v => cellsExpr is (vs ++ [v])

/-- The options of a `Spring`. (sec-annex-d-core-executable) -/
def parseArg (j : Json) : Except String Pkg21StdlibMotion07.Arg := Pkg21StdlibMotion07.parseArg (if j.isNull then none else some j)

/-- A write to an object, inside `untrack` if `u`. (sec-annex-d-core-executable) -/
def parseWrite (u : Bool) (s : List Json) : Except String (Option (Prog MV)) := do
  match s with
  | [.str "set", x, v, o] =>
    match ← parseObj x with
    | .spring S => return some (springSet host u S (← parseVal v) (← parseArg o))
    | .tween T => return some (tweenSet host u T (← parseVal v) (← parseProps o))
  | [.str "assign", x, .str a, v] =>
    match ← parseObj x with
    | .spring S => return some (springAssign host u S (← Pkg21StdlibMotion07.parseSlot a) (← parseVal v))
    | .tween T => return some (tweenAssign host u T (← Pkg21StdlibMotion09.parseSlot a) (← parseVal v))
  | _ => return none

/-- Statements; `last` is the cell of the last `state` before them. (sec-annex-d-core-executable) -/
partial def parseStmts (last : Nat) : List Json → Except String (Prog MV)
  | [] => return .ret undef
  | j :: js => do
    match (← j.getArr?).toList with
    | [.str "return", rs] =>
      let ss ← (← rs.getArr?).toList.mapM (parseRead last)
      return match ss with
        | [s] => readSigs [s] fun vs => .ret (vs.headD undef)
        | ss => readSigs ss fun vs => .ret (listOf vs)
    | s =>
      let rest ← parseStmts last js
      match s with
      | [.str "state", v] =>
        -- `rest` shows that the statements parse with every cell
        return .mkSrc (.js (← parseVal v)) fun i => ((parseStmts i js).toOption.getD rest)
      | [.str "spring", v, o] => return newSpring (← parseVal v) (← parseArg o) fun _ => rest
      | [.str "tween", v, o] => return newTween (← parseVal v) (← parseProps o) fun _ => rest
      | [.str "springOf", r, o] =>
        let r ← parseRead last r
        return springOfP host (readSigs [r] fun vs => .ret (vs.headD undef)) (← parseArg o) fun _ => rest
      | [.str "tweenOf", r, o] =>
        let r ← parseRead last r
        return tweenOfP host (readSigs [r] fun vs => .ret (vs.headD undef)) (← parseProps o) fun _ => rest
      | [.str "derived", b] => return .mkDer (← parseStmts last (← b.getArr?).toList) fun _ => rest
      | [.str "effect", .str k, b] =>
        return .mkEff (if k == "user" then .user else .pre) (← parseStmts last (← b.getArr?).toList) fun r => match r with | .ok _ => rest | .error x => .throw x
      | [.str "tag", cs, .str m] =>
        return .mkEff .render (tagFn (if m == "runes" then .runes else .legacy false) (← (← cs.getArr?).toList.mapM (·.getNat?)) listOf) fun r => match r with | .ok _ => rest | .error x => .throw x
      | [.str "show", rs] =>
        let ss ← (← rs.getArr?).toList.mapM (parseRead last)
        return .mkEff .render (readSigs ss fun vs => .say (listOf vs) (.ret undef)) fun r => match r with | .ok _ => rest | .error x => .throw x
      | [.str "tagIf", i, xs, ys, .str m] =>
        let xs ← (← xs.getArr?).toList.mapM (·.getNat?)
        let ys ← (← ys.getArr?).toList.mapM (·.getNat?)
        return .mkEff .render (exprFn (if m == "runes" then .runes else .legacy false) (.read (← i.getNat?) fun v => cellsExpr (if cfg.truthy v then xs else ys) []))
          fun r => match r with | .ok _ => rest | .error x => .throw x
      | [.str "untracked", w] =>
        match ← parseWrite true (← w.getArr?).toList with
        | some p => return p.bind fun _ => rest
        | none => .error s!"no write: {w.compress}"
      | [.str "say", rs] => return readSigs (← (← rs.getArr?).toList.mapM (parseRead last)) fun vs => .say (listOf vs) rest
      | [.str "write", i, v] => return asg false (← i.getNat?) (.js (← parseVal v)) rest
      | [.str "read", r] => return readSigs [← parseRead last r] fun _ => rest
      | [.str "try", b] =>
        return attempt (← parseStmts last (← b.getArr?).toList) fun r =>
          .say (.js (.str (match r with | .ok _ => "ok" | .error x => errName x))) rest
      | s =>
        match ← parseWrite false s with
        | some p => return p.bind fun _ => rest
        | none => .error s!"no statement: {j.compress}"

/-- The amount of free resources of the host that the command gives to each act. -/
def fuel : Nat := 5000

/-- An act. (sec-annex-d-core-executable) -/
def parseAct (j : Json) : Except String Act := do
  match (← j.getArr?).toList with
  | [.str "code", b] => return .code (← parseStmts 0 (← b.getArr?).toList)
  | [.str "flush"] => return .flush
  | [.str "frame", t, os] => return .frame (← parseD t) (← (← os.getArr?).toList.mapM parseObj)
  | [.str "destroy", e] => return .destroy (← e.getNat?)
  | _ => .error s!"no act: {j.compress}"

/-- The function `f`, whose first values are in an array. The machine changes functions, whose calls would otherwise become slow. -/
def look {α : Type} (f : Nat → α) (xs : Array α) (i : Nat) : α := if h : i < xs.size then xs[i] else f i

theorem look_eq {α : Type} (n : Nat) (f : Nat → α) : look f (Array.ofFn fun i : Fin n => f i) = f := by
  funext i; unfold look; split
  · simp
  · rfl

/-- The same state, with its records computed. -/
def tabbed (st : St MV) : St MV :=
  let a := Array.ofFn fun i : Fin st.ns => st.sval i
  let b := Array.ofFn fun i : Fin st.ns => st.sver i
  let c := Array.ofFn fun i : Fin st.nd => st.ders i
  let d := Array.ofFn fun i : Fin st.ne => st.effs i
  { st with sval := look st.sval a, sver := look st.sver b, ders := look st.ders c, effs := look st.effs d }

/-- The command goes on with the state that the machine has reached. -/
theorem tabbed_eq (st : St MV) : tabbed st = st := by unfold tabbed; simp only [look_eq]

/-- The exception that ended an act, if any. -/
def threwJson : List (Ev MV) → Json
  | [] => .null
  | .out (some x) :: _ => errName x
  | _ :: es => threwJson es

/-- The entries after the acts. (sec-annex-d-core-executable) -/
def entries (tags cells : List Nat) (st : St MV) : List Act → List Json
  | [] => []
  | x :: xs =>
    let st' := tabbed (act host fuel st x)
    let new := st'.log.drop st.log.length
    Json.mkObj [("threw", threwJson new),
      ("says", .arr (new.filterMap fun e => match e with | .say v => some v.val.json | _ => none).toArray),
      ("texts", .arr (tags.map fun c => match textOf c st'.log with | some v => v.val.json | none => .null).toArray),
      ("cells", .arr (cells.map fun i => (st'.sval i).val.json).toArray)] :: entries tags cells st' xs

/-- The clock is the first cell. -/
def start (code : Prog MV) : Prog MV := .mkSrc (.js (.num (.zero false))) fun _ => code

/-- The subcommand `motion-reactive` for one program. (sec-annex-d-core-executable) -/
def run (j : Json) : Except String Json := do
  match j.getObjVal? "server" with
  | .ok b =>
    let p ← parseStmts 0 (← b.getArr?).toList
    return match (srv fuel (start p) { m := init cfg }).2 with
      | .ok v => Json.mkObj [("value", v.val.json)]
      | .error x => Json.mkObj [("threw", errName x)]
  | .error _ =>
    let acts ← (← j.getObjValAs? (List Json) "acts").mapM parseAct
    let nats := fun k => (j.getObjValAs? (List Nat) k)
    return .arr ((entries (← nats "tags") (← nats "cells") (init cfg) (.code (start (.ret undef)) :: acts)).drop 1).toArray

end Command

/-- The subcommand of `svelte-model` of this work package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "motion-reactive", summary := "Spring and Tween objects in the reactivity machine: template expressions, deriveds that write them, Spring.of and Tween.of, and server rendering",
     run := fun j => match j with
       | .arr js => return .arr (← js.mapM Command.run)
       | j => Command.run j }]

end Pkg21StdlibMotion12
end SvelteStdlib
