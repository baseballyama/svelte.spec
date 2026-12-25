/-
  Annex D.1, package 07-reactivity-03: the command `svelte-model pkg-07-reactivity-03`
  (sec-annex-d-core-executable), which runs the definitions of the theorems of the package on a program
  given as JSON. The field "mode" chooses the machine.

  "tree": the machine `goO` (`Pkg07Reactivity03Machine.lean`), with integer values.
    { "src": [v...], "der": [{ "reads": [R...], "ret": E, "body": [t...]? }...], "eff": [T...], "ops": [O...] }
  Signals, expressions E, reads R of deriveds, statements and operations are those of
  `svelte-model machine`. "body" lists the templates of the effects that every evaluation of the derived
  creates; the derived has no owner, so they are root effects. An effect template T is
  { "kind": "user" | "pre" | "root", "body": [S...], "ret": V?, "listen": [[i, v]...]? }; the returned value V is
  "undefined" (the default), "null", "symbol", a boolean, a number, { "str": s }, { "bigint": n },
  { "obj": name } (an object that is not callable) or { "fn": [[i, E]...] } (a function that makes the
  writes).
  Output: { "log": [[op, event...]...] } with the events ["run", e], ["td", e], ["abort", e], ["get", v] and
  ["error"].

  "paused": the base machine with the flush of `Pkg05DerivedEffects06Flush.lean` and PauseEffect,
  ResumeEffect and DestroyEffect (`pause`, `resume`, `destroyTop`).
    { "src": [v...], "der": [{ "reads": [sig...] }...], "eff": [{ "parent": p, "kind": K, "reads": [sig...] }...], "ops": [O...] }
  Effect 0 is a root effect; those of "eff" are numbered from 1 in tree order; K is "user", "pre", "branch"
  or "root". Every user and pre effect returns a teardown. An operation O is {"set": [i, v]}, {"flush": true},
  {"pause": e}, {"resume": e} or {"destroy": e}. Output: the events ["run", e] and ["td", e] of each operation.
-/
import SvelteReactivity.Pkg07Reactivity03Roots
import SvelteReactivity.Pkg07Reactivity03Inert
import SvelteReactivity.Pkg05DerivedEffects06Command

namespace SvelteReactivity.Pkg07Reactivity03.Cmd

open Lean SvelteReactivity SvelteReactivity.XM SvelteReactivity.XM.Cmd

/-- The value that the function of an effect returns (step 8 of sec-runeffect). -/
def parseRet (env : List Int) (j : Json) : Rv Int :=
  if let .ok a := j.getObjVal? "fn" then .fn ((arr a).map (fun p => ((idx p 0).getNat?.toOption.getD 0, (parseEx (idx p 1)).eval env)))
  else if let .ok s := j.getObjValAs? String "str" then .str s
  else if let .ok n := j.getObjValAs? Int "bigint" then .bigint n
  else if (j.getObjVal? "obj").isOk then .obj
  else match j with
    | .str "null" => .null
    | .str "symbol" => .symbol
    | .bool b => .bool b
    | .num _ => .num (j.getInt?.toOption.getD 0)
    | _ => .undef

/-- The function of an effect (sec-createeffect): its statements, then the returned value. -/
def opProg (ret : Json) : List XM.Cmd.St → List Int → OP Int Nat
  | [], env => .ret (parseRet env ret)
  | .read s :: rest, env => .read s (fun r => opProg ret rest (env ++ [match r with | .ok v => v | .error _ => -1]))
  | .readU s :: rest, env => .readU s (fun r => opProg ret rest (env ++ [match r with | .ok v => v | .error _ => -1]))
  | .write i e :: rest, env => .write i (e.eval env) (opProg ret rest env)
  | .assign d e :: rest, env => .assign d (e.eval env) (opProg ret rest env)
  | .spawn t :: rest, env => .spawn t (opProg ret rest env)
  | .flush :: rest, env => .flush (opProg ret rest env)
  | .signal :: rest, env => .signal (opProg ret rest env)
  | .tracking :: rest, env => .tracking (fun b => opProg ret rest (env ++ [if b then 1 else 0]))
  | .throw :: _, _ => .throw

/-- The graph of a program of the mode "tree" (sec-annex-d-core-executable). -/
def treeGraph (j : Json) : OG Int Nat Unit :=
  let ders := (arr (j.getObjValD "der")).toArray
  let effs := (arr (j.getObjValD "eff")).toArray
  let at' := fun (t : Nat) => effs.getD t Json.null
  { x := { fn := fun d => if h : d < ders.size then parseDer ders[d] else .ret 0,
           strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true },
    kind := fun t => (parseEff (at' t)).1,
    prog := fun t => opProg ((at' t).getObjValD "ret") ((arr ((at' t).getObjValD "body")).map parseSt) [],
    listenE := fun t _ => parseWrites ((at' t).getObjValD "listen"),
    limit := 1000,
    body := fun d _ => (arr ((ders.getD d Json.null).getObjValD "body")).map (fun t => t.getNat?.toOption.getD 0) }

/-- The graphs of the command use IsCallable (step 8.a of sec-runeffect). -/
theorem treeGraph_std (j : Json) : (treeGraph j).Std := fun _ => rfl

/-- The mode "tree" (sec-annex-d-core-executable). -/
def runTree (j : Json) : Json :=
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let g := treeGraph j
  let fuel := 100000
  let step := fun (acc : List Json × OS Int Nat Unit) (p : Json × Nat) =>
    let (out, st) := acc
    let (o, k) := p
    let (op, getv, exc) : TopOp Int × Option Sig × Bool :=
      if let .ok a := o.getObjVal? "set" then (.set ((idx a 0).getNat?.toOption.getD 0) ((idx a 1).getInt?.toOption.getD 0), none, false)
      else if let .ok a := o.getObjVal? "assign" then (.assign ((idx a 0).getNat?.toOption.getD 0) ((idx a 1).getInt?.toOption.getD 0), none, false)
      else if let .ok s := o.getObjVal? "get" then (.get (parseSig s), some (parseSig s), false)
      else if let .ok t := o.getObjValAs? Nat "mount" then (.mount t fuel, none, (goO g fuel (.spawn (topEff st.m) t) st).m.exc)
      else if let .ok e := o.getObjValAs? Nat "destroy" then (.destroy e fuel, none, (goO g fuel (.destroyE e) st).m.exc)
      else (.flush fuel, none, (goO g fuel .flush st).m.exc)
    let st' := runOp g fuel op st
    let evs := (st'.m.ev.drop st.m.ev.length).filterMap evJson
    let evs := match getv with
      | some s => evs ++ [Json.arr #[Json.str "get", match (readE g.mg false s st.m).2 with | .ok v => toJson v | .error _ => toJson (-1 : Int)]]
      | none => evs
    let evs := if exc then evs ++ [Json.arr #[Json.str "error"]] else evs
    (out ++ evs.map (fun e => Json.arr (#[toJson k] ++ (e.getArr?.toOption.getD #[]))), st')
  let (out, _) := (arr (j.getObjValD "ops")).zipIdx.foldl step ([], OS.init (fun i => src.getD i 0))
  Json.mkObj [("log", Json.arr out.toArray)]

/-- The graph of a program of the mode "paused" (sec-annex-d-core-executable). -/
def pausedGraph (j : Json) : Graph Int :=
  let effs := (arr (j.getObjValD "eff")).toArray
  let ders := (arr (j.getObjValD "der")).toArray
  let at' := fun (e : Nat) => effs.getD (e - 1) Json.null
  let kind : Nat → Kind := fun e => if e = 0 then .root else
      match ((at' e).getObjValAs? String "kind").toOption.getD "user" with
      | "pre" => .pre
      | "branch" => .branch
      | "root" => .root
      | _ => .user
  { fn := fun k => Pkg05DerivedEffects06.Cmd.mkDer ((arr ((ders.getD k Json.null).getObjValD "reads")).map parseSig) 0,
    eff := fun e => if e = 0 then .done else
      Pkg05DerivedEffects06.Cmd.mkEff ((arr ((at' e).getObjValD "reads")).map (fun s => Json.mkObj [("read", s)])) [],
    nEff := effs.size + 1,
    parent := fun e => if e = 0 then none else some (((at' e).getObjValAs? Nat "parent").toOption.getD 0),
    kind := kind,
    teardown := fun e _ => if kind e = .user ∨ kind e = .pre then some .done else none }

/-- The mode "paused" (sec-annex-d-core-executable). -/
def runPaused (j : Json) : Json :=
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let g := pausedGraph j
  let step := fun (acc : List Json × SvelteReactivity.St Int) (p : Json × Nat) =>
    let (out, st) := acc
    let (o, k) := p
    let st' : SvelteReactivity.St Int :=
      if let .ok a := o.getObjVal? "set" then SvelteReactivity.set g st ((idx a 0).getNat?.toOption.getD 0) ((idx a 1).getInt?.toOption.getD 0)
      else if let .ok e := o.getObjValAs? Nat "pause" then pause g e st
      else if let .ok e := o.getObjValAs? Nat "resume" then resume g e st
      else if let .ok e := o.getObjValAs? Nat "destroy" then destroyTop g e st
      else (Pkg05DerivedEffects06.flush g (fun _ => []) 1000 100 st).state
    let evs := (st'.ev.drop st.ev.length).filterMap (fun x => match x with
      | .run e _ => if g.kind e = .user ∨ g.kind e = .pre then some (Json.arr #[toJson k, Json.str "run", toJson e]) else none
      | .teardown e _ => some (Json.arr #[toJson k, Json.str "td", toJson e])
      | _ => none)
    (out ++ evs, st')
  let (out, _) := (arr (j.getObjValD "ops")).zipIdx.foldl step ([], SvelteReactivity.init g (fun i => src.getD i 0))
  Json.mkObj [("log", Json.arr out.toArray)]

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json :=
  match (j.getObjValAs? String "mode").toOption.getD "tree" with
  | "tree" => .ok (runTree j)
  | "paused" => .ok (runPaused j)
  | m => .error s!"unknown mode {m}"

/-- The command of the package 07-reactivity-03 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-07-reactivity-03",
     summary := "run a program of nested effects with returned values, abort signals and roots created in effects and deriveds, or of paused effects (Annex D.1, package 07-reactivity-03)",
     run := run }]

end SvelteReactivity.Pkg07Reactivity03.Cmd
