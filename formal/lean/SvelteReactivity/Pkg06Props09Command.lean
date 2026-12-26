/-
  Annex D.1, package 06-props-09: the subcommand `pkg-06-props-09` of `svelte-model`
  (sec-annex-d-core-executable). It runs a component with `$inspect` and traced functions, and its event handlers,
  on the definitions of `Pkg06Props09.lean`, in one of the four modes. Expressions, callbacks and the printed values
  are those of the subcommand `pkg-06-props-08`.

  Input (JSON):
    { "dev": bool, "server": bool,
      "cbs": [<cb>...],            the callbacks, as in `pkg-06-props-08`
      "module": [<stmt>...]?,      the top level of a module, which runs before the component is created
      "script": [<stmt>...],       the instance script; a flush and the microtasks follow it
      "handlers": [[<stmt>...]...] }  the event handlers (not on the server), each followed by a flush and the
                                   microtasks
    <stmt> ::= {"state": [name, <expr>]} | {"set": [name, <expr>]} | {"say": [<expr>...]} | {"flush": true}
             | {"inspect": [<expr>...], "with": <pick>?, "show": string?, "stops": [name...]?}
                                   `stops`: at "update" the last step of the callback destroys these roots; it holds
                                   for every `inspect` with the same `with`
             | {"call": [<stmt>...], "trace": [<stmt>...]?, "async": bool?, "show": string?}   a call of a function
                                   with this body; `trace`: its first statement is `$inspect.trace(...)`
             | {"return": <expr>} | {"throw": code} | {"await": true} | {"later": [<stmt>...]}
             | {"untracked": [<stmt>...]} | {"root": [<stmt>...], "as": name} | {"child": [<stmt>...]}
             | {"stop": name} | {"unowned": [<stmt>...]} | {"try": [<stmt>...]}
             | {"effect": [<stmt>...], "teardown": [<stmt>...]?}
  Output: {"log": [...]}, as `pkg-06-props-08`, with `["expr"]` for each evaluation of a callback expression.
-/
import SvelteReactivity.Pkg06Props09
import SvelteReactivity.Pkg06Props08Command

namespace SvelteReactivity.Pkg06Props09.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.Cmd
open SvelteReactivity.Pkg06Props08 (Ev)
open SvelteReactivity.Pkg06Props08.Cmd (fld strOf natOf srcVar bindVar ev env exprBase cloneAt errCode showV line)

instance : Inhabited (Pg XP) := ⟨.done (.ok .undef)⟩

/-- What the program refers to by number (sec-annex-d-core-executable): the callback expressions, and the functions
  of effects and the teardown functions. -/
structure Tab where
  picks : List Json
  bodies : List Json

/-- The rest of a program: what follows a statement that completed, an exception, and `return`. -/
abbrev Rest := Except Err (XJ XP) → Pg XP

/-- A list of statements as a program (sec-annex-d-core-executable). `fin` receives the completion of the function
  that contains them; `k` is what follows the list. A promise is the value undefined. -/
partial def stmts (E : Env XP) (t : Tab) (fin : Rest) : List Json → Pg XP → Pg XP
  | [], k => k
  | s :: ss, k =>
    let next : Pg XP := stmts E t fin ss k
    let thenDo (f : XJ XP → Pg XP) : Rest := fun r => match r with
      | .ok v => f v
      | .error e => fin (.error e)
    let nextR : Rest := thenDo (fun _ => next)
    let value (e : Json) (f : XJ XP → Pg XP) : Pg XP := .op (ev E e) (thenDo f)
    let unit (m : M XP Unit) : Pg XP := .op m (fun r => match r with | .ok _ => next | .error e => fin (.error e))
    let fn (b : Json) : Pg XP := stmts E t .done (arrOf b) (.done (.ok .undef))
    let shown : Rest := thenDo (fun v => match fld s "show" with
      | some l => .say [.prim (.str (strOf l)), v] next
      | none => next)
    if let some p := fld s "state" then
      match arrOf p with
      | [x, e] => value e (fun v => unit (M.bind (stateVar E false v) (fun n => bindVar (strOf x) n)))
      | _ => next
    else if let some p := fld s "set" then
      match arrOf p with
      | [x, e] => value e (fun v => unit (fun h => setVar E (srcVar h (strOf x)) false v h))
      | _ => next
    else if let some es := fld s "say" then
      .op ((arrOf es).mapM (ev E)) (fun r => match r with | .ok vs => .say vs next | .error e => fin (.error e))
    else if (fld s "flush").isSome then .flush nextR
    else if let some es := fld s "inspect" then
      .inspect
        { thunk := (arrOf es).mapM (ev E)
          inspector := match fld s "with" with
            | some w => exprBase + t.picks.findIdx (fun p => p == w)
            | none => exprBase - 1
          withType := (fld s "with").isSome
          fnOf := fun v => match v with | .prim (.int n) => some n.toNat | _ => none
          tInit := .str "init"
          tUpdate := .str "update" } shown
    else if let some b := fld s "call" then
      let body : Pg XP :=
        if (fld s "async").isSome then
          -- the promise is settled by the last microtask; the program prints its value or its exception
          let settle : Rest := fun r => .later (match r with
            | .ok v => .say [.prim (.str "fulfilled"), v] (.done (.ok .undef))
            | .error e => .say [.prim (.str "rejected"), .prim (.str (errCode e))] (.done (.ok .undef))) (.done (.ok .undef))
          stmts E t settle (arrOf b) (settle (.ok .undef))
        else fn b
      match fld s "trace" with
      | some l => .traced body (fn l) shown
      | none => .call body shown
    else if let some e := fld s "return" then value e (fun v => fin (.ok v))
    else if let some e := fld s "throw" then fin (.error (.rt (strOf e)))
    else if (fld s "await").isSome then .later next (.done (.ok .undef))
    else if let some b := fld s "later" then .later (fn b) next
    else if let some b := fld s "untracked" then .untracked (fn b) nextR
    else if let some b := fld s "root" then
      .scope true (fn b) (fun r => match r with
        | .ok n => unit (bindVar (strOf ((fld s "as").getD .null)) n)
        | .error e => fin (.error e))
    else if let some b := fld s "child" then
      .scope false (fn b) (fun r => match r with | .ok _ => next | .error e => fin (.error e))
    else if let some x := fld s "stop" then
      .op M.getH (fun r => match r with
        | .ok h => .destroy (srcVar h (strOf x)) nextR
        | .error e => fin (.error e))
    else if let some b := fld s "unowned" then .unowned (fn b) shown
    else if let some b := fld s "try" then
      let caught : Rest := fun r => match r with
        | .ok _ => next
        | .error e => .say [.prim (.str "@error"), .prim (.str (errCode e))] next
      .call (fn b) caught
    else if (fld s "effect").isSome then .effect (t.bodies.findIdx (fun b => b == s)) nextR
    else next

/-- All the statements of a list, at every depth (sec-annex-d-core-executable). -/
partial def allStmts (l : List Json) : List Json :=
  l.flatMap (fun s => s :: ["call", "trace", "later", "untracked", "root", "child", "unowned", "try", "effect", "teardown"].flatMap
    (fun k => allStmts (arrOf ((fld s k).getD .null))))

/-- The microtasks, those that they queue included, at most `n` (sec-annex-d-core-executable). -/
def drain (E : U XP) : Nat → S XP → S XP
  | 0, s => s
  | n + 1, s => if s.micro.isEmpty then s else drain E n (task E 64 .micro s)

/-- The subcommand `pkg-06-props-09` (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let lst (k : String) : List Json := arrOf ((fld j k).getD (.arr #[]))
  let flag (k : String) : Bool := (fld j k) == some (.bool true)
  let cbs := (lst "cbs").map arrOf
  let script := lst "script"
  let handlers := (lst "handlers").map arrOf
  let all := allStmts (lst "module" ++ script ++ handlers.flatten)
  let picks := all.filterMap (fun s => fld s "with")
  let bodies := all.filter (fun s => (fld s "effect").isSome)
  let G := env [] [] cbs picks
  let t : Tab := ⟨picks, bodies⟩
  let fn (b : Json) : Pg XP := stmts G t .done (arrOf b) (.done (.ok .undef))
  let nb := bodies.length
  let E : U XP :=
    { C := ⟨G, cloneAt, 64, fun _ _ => []⟩
      mode := ⟨flag "dev", flag "server"⟩
      B := fun b => if b < nb then fn ((fld (bodies.getD b .null) "effect").getD .null)
        else fn ((fld (bodies.getD (b - nb) .null) "teardown").getD .null)
      T := fun b => if (fld (bodies.getD b .null) "teardown").isSome then some (nb + b) else none
      K := fun f initial h =>
        if initial || f < exprBase then []
        else match all.find? (fun s => (fld s "stops").isSome && fld s "with" == picks[f - exprBase]?) with
          | some s => (arrOf ((fld s "stops").getD .null)).map (fun x => srcVar h (strOf x))
          | none => [] }
  let settled (s : S XP) : S XP := drain E 100 (task E 64 .flush s)
  let s0 : S XP := task E 64 (.code (fn (.arr (lst "module").toArray))) (S.init ⟨[], [], 1, none, 0, false, [], [], [], []⟩ (fun _ => .unset))
  let s1 := settled (task E 64 (.code (.scope (!E.mode.server) (fn (.arr script.toArray)) (fun _ => .done (.ok .undef)))) s0)
  let s2 := if E.mode.server then s1 else handlers.foldl (fun s h => settled (task E 64 (.code (fn (.arr h.toArray))) s)) s1
  let withs := s2.w.insps.map (fun x => x.I.withType)
  let shown := s2.w.trace.filter (fun e => match e with | .call i _ _ _ => withs.getD i true | _ => true)
  let print (e : Ev XP) : List Json := match e with | .cbExpr _ => [.arr #[.str "expr"]] | e => line [] cbs [] e
  pure (Json.mkObj [("log", .arr ((shown.flatMap print).toArray))])

/-- The commands of package 06-props-09 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-06-props-09",
     summary := "run a component with $inspect and traced functions in development or production, on the client or the server (Annex D.1, package 06-props-09)",
     run := run }]

end SvelteReactivity.Pkg06Props09.Cmd
