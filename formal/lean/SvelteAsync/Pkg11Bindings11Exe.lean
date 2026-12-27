/-
  Annex D.9 (SvelteAsync), work package 11-bindings-11: the command `bindings-focus` of `svelte-model`.

    { "sources": [n...], "expr": e, "x": i, "host": "text" | "number" | "select", "options": [n...], "add": k, "el": E, "inputs": [I...] }

  The component shows `{await e}` for the expression `e` over the sources (the expressions of `async-full`; the promise is fulfilled with its request) and an element bound
  to source `x`. An option value or a text is a number: the text input has the text `s<n>` for `n`, the number input any text, the `select` the index of its selected
  option or null. `add`: the setter of a function binding assigns `n + k`. An input I is {"task": [{"user": E} | {"own": true} | {"prog": [i, n]}...]}, {"resolve": n} (every
  pending run with the request `n`), {"tick": true} or {"focus": b}. The output has, at the start and after each input, the element (`el`), the shown value (`shown`)
  and the runs of the binding effect that the input caused (`runs`: the value, and whether the element was kept).
-/
import SvelteAsync.Pkg11Bindings11Thm
import SvelteAsync.FullExe

namespace SvelteAsync.Full.Pkg11Bindings11

open SvelteCore
open Lean (Json)

/-- The text of a text input for a value. -/
def showText (n : Int) : String := s!"s{n}"

/-- The value for a text. -/
def readText (s : String) : Int := ((s.drop 1).toString.toInt?).getD 0

/-- ToNumber of the text of a number input. -/
def readNum (s : String) : Int := s.toInt?.getD 0

/-- The settlement of every pending run with the request `q`, with `q`. -/
def resolveAll {E : Type} (C : Cfg E Int) (s : X E Int) (q : Int) : X E Int :=
  (((livePending s.st).filter (fun r => r.req == q)).map (fun r => (In.resolve r.rid q : In E Int))).foldl (stepX C) s

def actOf {E : Type} (elOf : Json → E) (j : Json) : Except String (Act E Int) :=
  match j.getObjVal? "user", j.getObjVal? "own", j.getObjVal? "prog" with
  | .ok e, _, _ => .ok (.user (elOf e))
  | _, .ok _, _ => .ok .own
  | _, _, .ok (.arr #[i, v]) => do return .prog (← i.getNat?) (← v.getInt?)
  | _, _, _ => .error s!"invalid act {j.compress}"

def applyI {E : Type} (C : Cfg E Int) (elOf : Json → E) (s : X E Int) (j : Json) : Except String (X E Int) :=
  match j.getObjVal? "task", j.getObjVal? "resolve", j.getObjVal? "tick", j.getObjVal? "focus" with
  | .ok (.arr acts), _, _, _ => do return stepX C s (.task (← acts.toList.mapM (actOf elOf)))
  | _, .ok q, _, _ => do return resolveAll C s (← q.getInt?)
  | _, _, .ok _, _ => .ok (stepX C s .tick)
  | _, _, _, .ok (.bool b) => .ok (stepX C s (.focus b))
  | _, _, _, _ => .error s!"invalid input {j.compress}"

def obs {E : Type} (elJ : E → Json) (n : Nat) (s : X E Int) : Json :=
  Json.mkObj [("el", elJ s.el), ("shown", match s.st.shown 0 with | some c => int c.val | none => .null),
    ("runs", .arr ((s.runs.drop n).map (fun r => Json.arr #[int r.1, .bool r.2])).toArray)]

def runWith {E : Type} (C : Cfg E Int) (elOf : Json → E) (elJ : E → Json) (el : E) (inputs : List Json) : Except String Json := do
  let mut s := startX C el
  let mut out := [obs elJ 0 s]
  for i in inputs do
    let s' ← applyI C elOf s i
    out := out ++ [obs elJ s.runs.length s']
    s := s'
  return .arr out.toArray

/-- `svelte-model bindings-focus`. -/
def runFocus (j : Json) : Except String Json := do
  let ints (k : String) : Except String (List Int) := do
    match j.getObjValD k with
    | .null => return []
    | v => (← v.getArr?).toList.mapM (·.getInt?)
  let init ← ints "sources"
  let opts ← ints "options"
  let e ← FExpr.ofJson 64 (j.getObjValD "expr")
  let x ← (j.getObjValD "x").getNat?
  let k := (j.getObjValD "add").getInt?.toOption.getD 0
  let A : App Int := { g := { fn := fun _ => .pure 0, eff := fun _ => .done, nEff := 0 }, init := fun i => init.getD i 0, nA := 1, req := fun _ => e.prog .pure, tmpl := [.aexp 0] }
  let inputs := ((j.getObjValD "inputs").getArr?.toOption.getD #[]).toList
  let strE (j : Json) : String := j.getStr?.toOption.getD ""
  match (j.getObjValD "host").getStr?.toOption.getD "" with
  | "text" => runWith ⟨A, x, textInput readText showText, (· + k)⟩ strE Json.str (strE (j.getObjValD "el")) inputs
  | "number" => runWith ⟨A, x, numberInput readNum toString, (· + k)⟩ strE Json.str (strE (j.getObjValD "el")) inputs
  | "select" =>
    let elJ : Option Nat → Json := fun e => (e.map nat).getD .null
    runWith ⟨A, x, selectOne opts (opts.headD 0), (· + k)⟩ (fun j => j.getNat?.toOption) elJ ((j.getObjValD "el").getNat?.toOption) inputs
  | h => .error s!"invalid host {h}"

/-- The subcommand of this file (sec-annex-d-core-executable). -/
def commands : List Command :=
  [{ name := "bindings-focus",
     summary := "run an async component with an element bound with bind:value, over tasks, settlements, ticks and changes of the focus, and show the element (Annex D.9, package 11-bindings-11)",
     run := runFocus }]

end SvelteAsync.Full.Pkg11Bindings11
