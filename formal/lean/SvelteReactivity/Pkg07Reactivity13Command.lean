/-
  Annex D.1, package 07-reactivity-13: the command `svelte-model pkg-07-reactivity-13` (sec-annex-d-core-executable),
  which runs the machine of `Pkg07Reactivity13Machine.lean` on a program given as JSON, with integer values.

  Input: { "src": [v...], "der": [{ "reads": [{"t": sig} | {"u": sig}...], "ret": E, "make": t? }...], "eff": [T...], "ops": [O...] }.
  Signals and expressions E are those of `svelte-model machine`; {"v": 0} is the number of the run, and the values read
  follow. A template T is { "kind": "user" | "pre" | "root" | "branch" | "block", "body": [S...], "first": [S...]?,
  "td": [[i, E]...]? }, where "first" replaces "body" in the first run.
  A derived with "make" creates a root effect of template `t` in every evaluation with a value other than 0;
  no effect owns the derived. A program must be such that IsDirty does these evaluations, not a read (`G.evals`).
  A statement S is {"read": sig}, {"readU": sig}, {"write": [i, E]}, {"assign": [d, E]}, {"spawn": t}, {"flush": true},
  {"log": [n, E]} (logs the number `n` and the value), {"throw": true}, {"when": [E, [S...]]} (if E is not 0), or, for a
  block, {"if": [E, t, outro]}: the content is a branch of template `t`, created, resumed, paused (if `outro`) or destroyed.
  An operation O is {"set": [i, v]}, {"assign": [d, v]}, {"flush": true}, {"mount": t}, {"destroy": t} (the effects of
  template `t`) or {"end": true} (the outros end: the paused subtrees are destroyed).
  Output: { "log": [[op, event...]...] } with the events ["run", t], ["td", t] (effects of the kinds user, pre and root, by
  template), ["log", n, v] and ["error"].
-/
import SvelteReactivity.Pkg07Reactivity13Machine
import SvelteReactivity.MachineCommand

namespace SvelteReactivity.Pkg07Reactivity13.Cmd

open Lean SvelteReactivity
open SvelteReactivity.XM.Cmd (arr idx parseEx parseSig parseDer)

/-- A pair [number, x] of a program. -/
def fstN (j : Json) : Nat := (idx j 0).getNat?.toOption.getD 0

/-- The function of a run (sec-createeffect): the statements, then the teardown; `fuel` bounds their number. -/
def prog (td : Option Json) : Nat → List Json → List Int → P Int Nat
  | 0, _, _ => .throw
  | _ + 1, [], env => .ret (td.map (fun a => (arr a).map (fun p => (fstN p, (parseEx (idx p 1)).eval env))))
  | n + 1, s :: rest, env =>
    let val := fun (r : Except Nat Int) => match r with
      | .ok v => v
      | .error _ => -1
    if let .ok x := s.getObjVal? "read" then .read (parseSig x) (fun r => prog td n rest (env ++ [val r]))
    else if let .ok x := s.getObjVal? "readU" then .readU (parseSig x) (fun r => prog td n rest (env ++ [val r]))
    else if let .ok a := s.getObjVal? "write" then .write (fstN a) ((parseEx (idx a 1)).eval env) (prog td n rest env)
    else if let .ok a := s.getObjVal? "assign" then .assign (fstN a) ((parseEx (idx a 1)).eval env) (prog td n rest env)
    else if let .ok t := s.getObjValAs? Nat "spawn" then .spawn t (fun _ => prog td n rest env)
    else if (s.getObjVal? "flush").isOk then .flush (prog td n rest env)
    else if let .ok a := s.getObjVal? "log" then
      .out (Int.ofNat (fstN a)) (.out ((parseEx (idx a 1)).eval env) (prog td n rest env))
    else if let .ok a := s.getObjVal? "when" then
      prog td n (if (parseEx (idx a 0)).eval env = 0 then rest else arr (idx a 1) ++ rest) env
    else if let .ok a := s.getObjVal? "if" then
      let t := (idx a 1).getNat?.toOption.getD 0
      let on := decide ((parseEx (idx a 0)).eval env ≠ 0)
      let outro := (idx a 2).getBool?.toOption.getD false
      .kids (fun ks => match ks, on with
        | [], true => .spawn t (fun _ => prog td n rest env)
        | [], false => prog td n rest env
        | b :: _, true => .resume b (prog td n rest env)
        | b :: _, false => if outro then .pause b (prog td n rest env) else .destroy b (prog td n rest env))
    else .throw

/-- The root effects that deriveds create while the next IsDirty of the state evaluates them: that of the next child in the
  traversal, or of the next user effect. `make j` is the template for derived `j`, `n` the number of deriveds. -/
def made (g : G Int Nat Unit) (n : Nat) (make : Nat → Option Nat) (st : TS Int Nat Unit) : List (Option Nat × Nat) :=
  let next : Option Nat := match st.frames with
    | [] => none
    | f :: _ => if st.coll then
        match f.todo with
        | (p, seen) :: _ => (((st.effs p).elim [] (·.kids)).find? (fun c => !seen.contains c)).filter (fun c => !(st.effs c).any (·.k = .user))
        | [] => none
      else f.effs.head?
  match next.bind st.effs with
  | none => []
  | some r =>
    if r.dead || r.inert || r.k.br || decide (r.st ≠ .maybe) then [] else
    let d := (XM.checkDepsE g.mg r.deps st.d).2
    (List.range n).filterMap (fun j => if st.d.runs j < d.runs j then
      match d.cur (.der j) with
      | .ok v => if v = 0 then none else (make j).map (fun t => (none, t))
      | .error _ => none
      else none)

/-- The graph of a program, with `evals` from `made`. -/
def graph (j : Json) : G Int Nat Unit :=
  let ders := (arr (j.getObjValD "der")).toArray
  let effs := (arr (j.getObjValD "eff")).toArray
  let at' := fun (t : Nat) => effs.getD t Json.null
  let g : G Int Nat Unit := {
    x := { fn := fun d => if h : d < ders.size then parseDer ders[d] else .ret 0,
           strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true },
    kind := fun t => match ((at' t).getObjValAs? String "kind").toOption.getD "" with
      | "root" => .root
      | "branch" => .branch
      | "block" => .block
      | "pre" => .sync
      | _ => .user,
    prog := fun t n =>
      let body := match n, (at' t).getObjVal? "first" with
        | 0, .ok b => b
        | _, _ => (at' t).getObjValD "body"
      prog ((at' t).getObjVal? "td").toOption 1000 (arr body) [(n : Int)],
    limit := 1000 }
  let make := fun (j : Nat) => ((ders.getD j Json.null).getObjValAs? Nat "make").toOption
  { g with evals := made g ders.size make }

/-- The events of an operation, as JSON; two `log` events in a row are the number and the value of one statement. -/
def events (g : G Int Nat Unit) (st : TS Int Nat Unit) : List (Ev Int) → List (List Json)
  | [] => []
  | .log a :: .log b :: l => [Json.str "log", toJson a, toJson b] :: events g st l
  | .start e :: l => shown "run" e ++ events g st l
  | .teardown e :: l => shown "td" e ++ events g st l
  | _ :: l => events g st l
where
  shown (s : String) (e : Nat) : List (List Json) :=
    match st.effs e with
    | some r => if r.k = .block ∨ r.k = .branch then [] else [[Json.str s, toJson r.t]]
    | none => []

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json :=
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let g := graph j
  let fuel := 100000
  let stp := fun (acc : List Json × TS Int Nat Unit) (p : Json × Nat) =>
    let (out, st) := acc
    let (o, k) := p
    let live := (List.range st.next).filter st.live
    let ops : List (Op Int) :=
      if let .ok a := o.getObjVal? "set" then [.set (fstN a) ((idx a 1).getInt?.toOption.getD 0)]
      else if let .ok a := o.getObjVal? "assign" then [.assign (fstN a) ((idx a 1).getInt?.toOption.getD 0)]
      else if let .ok t := o.getObjValAs? Nat "mount" then [.mount t]
      else if let .ok t := o.getObjValAs? Nat "destroy" then (live.filter (fun e => (st.effs e).any (·.t = t))).map .destroy
      else if (o.getObjVal? "end").isOk then (live.filter (fun e => (st.effs e).any (·.own))).map .destroy
      else [.flush]
    let (st', exc) := ops.foldl (fun (s : TS Int Nat Unit × Bool) o => (step g fuel o s.1, s.2 || (opGo g fuel o s.1).exc)) (st, false)
    let evs := events g st' (st'.ev.drop st.ev.length) ++ if exc then [[Json.str "error"]] else []
    (out ++ evs.map (fun e => Json.arr (toJson k :: e).toArray), st')
  let (out, _) := (arr (j.getObjValD "ops")).zipIdx.foldl stp ([], TS.init (fun i => src.getD i 0))
  .ok (Json.mkObj [("log", Json.arr out.toArray)])

/-- The command of the package 07-reactivity-13 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-07-reactivity-13",
     summary := "run a program of nested effects, root effects and blocks with outros on the algorithms of batches, statuses and traversals (Annex D.1, package 07-reactivity-13)",
     run := run }]

end SvelteReactivity.Pkg07Reactivity13.Cmd
