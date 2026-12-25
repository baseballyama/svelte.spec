/-
  Annex D.1, package 07-reactivity-04: the command `svelte-model pkg-07-reactivity-04`
  (sec-annex-d-core-executable), which runs the machine of the theorems (`goB`,
  `Pkg07Reactivity04Machine.lean`) on a program given as JSON, with integer values and the round limit 1000.

    { "src": [v...], "der": [{ "reads": [R...], "ret": E, "throwIfZero": k? }...], "eff": [T...], "ops": [O...] }

  Signals, expressions E and reads R of deriveds are those of `svelte-model machine`. An effect template T is
  { "kind": "user" | "pre" | "root" | "branch" | "boundary", "body": [S...], "td": [[i, E]...]?, "tdThrow": n?,
    "tdThrowIf": k?, "onerror": { "write": [[i, v]...]?, "throw": n? }?, "failed": t?, "quiet": true? }:
  "td" is the teardown (its writes), which throws error n after them ("tdThrow"; with "tdThrowIf", only if the
  k-th value read is not 0); "onerror" and "failed" are the properties of a boundary; the runs of a quiet
  template are not in the output. A statement S is {"read": sig}, {"readU": sig} (the function throws what the
  read throws), {"write": [i, E]}, {"readAt": E} and {"writeAt": [E, E]} (the source with the number that E gives), {"assign": [d, E]}, {"throw": n}, {"throwIf": [E, n]} (if E is not 0),
  {"stopIf": E} (the function returns at once, without a teardown, if E is not 0), {"spawn": t}, {"destroy": e},
  {"flush": true}; with "catch": true, the last three catch the exception that the operation throws, which is
  logged. An operation O is {"set": [i, v]}, {"get": sig}, {"flush": "sync" | "tick" | "micro"}, {"mount": t}
  or {"destroy": e}.

  Output: { "log": [[op, event...]...], "counts": {...} } with the events ["run", e], ["td", e],
  ["onerror", b, x], ["get", v], and what the operation gives to its caller if it is an exception:
  ["throws", x], ["rejects", x], ["uncaught", x]; x is the number of a user exception or "depth". "rounds" is the
  number of rounds of each operation. A program that runs out of fuel gives an error.
-/
import SvelteReactivity.Pkg07Reactivity04Machine
import SvelteReactivity.MachineCommand

namespace SvelteReactivity.Pkg07Reactivity04.Cmd

open Lean SvelteReactivity SvelteReactivity.XM SvelteReactivity.XM.Cmd

/-- A statement of the function of an effect (sec-reactivity-effect-records). -/
inductive S where
  | read (s : Sig)
  | readU (s : Sig)
  | write (i : Nat) (e : Ex)
  | readAt (i : Ex)
  | writeAt (i e : Ex)
  | assign (d : Nat) (e : Ex)
  | throwIf (c : Ex) (n : Nat)
  | stopIf (c : Ex)
  | spawn (t : Nat) (catches : Bool)
  | destroy (e : Nat) (catches : Bool)
  | flush (catches : Bool)

/-- The writes of a teardown with the values that the run read. -/
def evalWrites (ws : List (Nat × Ex)) (env : List Int) : List (Nat × Int) := ws.map (fun p => (p.1, p.2.eval env))

/-- What a teardown throws (step 5 of sec-runteardown): `n`, if the condition holds. -/
def tdErr (n : Option Nat) (cond : Option Nat) (env : List Int) : Option Nat :=
  match cond with
  | some k => if env.getD k 0 = 0 then none else n
  | none => n

/-- The function of an effect: its statements, then its teardown (sec-runeffect). -/
def prog (td : Option (List (Nat × Ex))) (tx : Option Nat) (tc : Option Nat) : List S → List Int → BP Int Nat
  | [], env => .ret (td.map (fun ws => evalWrites ws env)) (tdErr tx tc env)
  | .read s :: rest, env => .read s (fun r => match r with
    | .ok v => prog td tx tc rest (env ++ [v])
    | .error x => .throw (.user x))
  | .readU s :: rest, env => .readU s (fun r => match r with
    | .ok v => prog td tx tc rest (env ++ [v])
    | .error x => .throw (.user x))
  | .write i e :: rest, env => .write i (e.eval env) (prog td tx tc rest env)
  | .readAt i :: rest, env => .read (.src (i.eval env).toNat) (fun r => match r with
    | .ok v => prog td tx tc rest (env ++ [v])
    | .error x => .throw (.user x))
  | .writeAt i e :: rest, env => .write (i.eval env).toNat (e.eval env) (prog td tx tc rest env)
  | .assign d e :: rest, env => .assign d (e.eval env) (prog td tx tc rest env)
  | .throwIf c n :: rest, env => if c.eval env = 0 then prog td tx tc rest env else .throw (.user n)
  | .stopIf c :: rest, env => if c.eval env = 0 then prog td tx tc rest env else .ret none none
  | .spawn t b :: rest, env => .spawn t (fun r => match r with
    | .ok _ => prog td tx tc rest env
    | .error x => if b then prog td tx tc rest env else .throw x)
  | .destroy e b :: rest, env => .destroy e (fun r => match r with
    | none => prog td tx tc rest env
    | some x => if b then prog td tx tc rest env else .throw x)
  | .flush b :: rest, env => .flush (fun r => match r with
    | none => prog td tx tc rest env
    | some x => if b then prog td tx tc rest env else .throw x)

/-- A natural number field. -/
def natF (j : Json) (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption

/-- A statement. -/
def parseS (j : Json) : S :=
  let c := (j.getObjVal? "catch").isOk
  let p := fun (a : Json) => ((idx a 0).getNat?.toOption.getD 0, parseEx (idx a 1))
  if let .ok s := j.getObjVal? "read" then .read (parseSig s)
  else if let .ok s := j.getObjVal? "readU" then .readU (parseSig s)
  else if let .ok a := j.getObjVal? "write" then .write (p a).1 (p a).2
  else if let .ok e := j.getObjVal? "readAt" then .readAt (parseEx e)
  else if let .ok a := j.getObjVal? "writeAt" then .writeAt (parseEx (idx a 0)) (parseEx (idx a 1))
  else if let .ok a := j.getObjVal? "assign" then .assign (p a).1 (p a).2
  else if let some n := natF j "throw" then .throwIf (.lit 1) n
  else if let .ok a := j.getObjVal? "throwIf" then .throwIf (parseEx (idx a 0)) ((idx a 1).getNat?.toOption.getD 0)
  else if let .ok a := j.getObjVal? "stopIf" then .stopIf (parseEx a)
  else if let some t := natF j "spawn" then .spawn t c
  else if let some e := natF j "destroy" then .destroy e c
  else .flush c

/-- [[Kind]] of a template (sec-reactivity-effect-kinds). -/
def parseKind (j : Json) : BKind :=
  match (j.getObjValAs? String "kind").toOption with
  | some "pre" => .sync
  | some "root" => .root
  | some "branch" => .branch
  | some "boundary" => .boundary
  | _ => .user

/-- The graph of a program (sec-annex-d-core-executable). The hard limit is larger than any test needs. -/
def graph (j : Json) : BG Int Nat Unit :=
  let ders := (arr (j.getObjValD "der")).toArray
  let effs := (arr (j.getObjValD "eff")).toArray
  let at' := fun (t : Nat) => effs.getD t Json.null
  let progs := effs.map (fun t =>
    prog ((t.getObjVal? "td").toOption.map (fun a => (arr a).map (fun p => ((idx p 0).getNat?.toOption.getD 0, parseEx (idx p 1)))))
      (natF t "tdThrow") (natF t "tdThrowIf") ((arr (t.getObjValD "body")).map parseS) [])
  { x := { fn := fun d => if h : d < ders.size then parseDer ders[d] else .ret 0,
           strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true },
    kind := fun t => parseKind (at' t),
    prog := fun t => progs.getD t (.ret none none),
    handler := fun t =>
      { onerror := ((at' t).getObjVal? "onerror").toOption.map (fun h => fun _ =>
          (parseWrites (h.getObjValD "write"), (natF h "throw").map Err.user)),
        failed := natF (at' t) "failed" },
    limit := 1000,
    hard := 2000 }

/-- The round limit of the executable is at least 1000 (req batch.depth-limit). -/
theorem graph_limit (j : Json) : (graph j).limit = 1000 := rfl

/-- An exception. -/
def errJson : Err Nat → Json
  | .user n => toJson n
  | .depth => Json.str "depth"

/-- An operation (sec-annex-d-core-executable). -/
def parseOp (o : Json) : Op Int :=
  if let .ok a := o.getObjVal? "set" then .set ((idx a 0).getNat?.toOption.getD 0) ((idx a 1).getInt?.toOption.getD 0)
  else if let .ok s := o.getObjVal? "get" then .get (parseSig s)
  else if let some t := natF o "mount" then .mount t
  else if let some e := natF o "destroy" then .destroy e
  else .flush (match (o.getObjValAs? String "flush").toOption with
    | some "tick" => .tick
    | some "micro" => .micro
    | _ => .sync)

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let effs := (arr (j.getObjValD "eff")).toArray
  let g := graph j
  let quiet := fun (st : MS Int Nat Unit) (e : Nat) => match st.effs e with
    | some r => ((effs.getD r.t Json.null).getObjVal? "quiet").isOk
    | none => false
  let mut st : BS Int Nat Unit := BS.init (fun i => src.getD i 0)
  let mut out : List Json := []
  let mut rounds : List Json := []
  let mut k := 0
  for o in arr (j.getObjValD "ops") do
    match runOp g 1000000 (parseOp o) st with
    | none => throw "out of fuel"
    | some (s, ob) =>
      let new := s.log.drop st.log.length
      let evs := new.filterMap (fun e => match e with
        | .run e => if quiet s.m e then none else some #[Json.str "run", toJson e]
        | .td e => some #[Json.str "td", toJson e]
        | .onerror b x => some #[Json.str "onerror", toJson b, errJson x]
        | _ => none)
      let last : List (Array Json) := match ob with
        | .returned => []
        | .value (.ok v) => [#[Json.str "get", toJson v]]
        | .value (.error x) => [#[Json.str "throws", toJson x]]
        | .throws x => [#[Json.str "throws", errJson x]]
        | .rejects x => [#[Json.str "rejects", errJson x]]
        | .uncaught x => [#[Json.str "uncaught", errJson x]]
      out := out ++ (evs ++ last).map (fun a => Json.arr (#[toJson k] ++ a))
      rounds := rounds ++ [toJson (new.count .round)]
      st := s
      k := k + 1
  return Json.mkObj [("log", Json.arr out.toArray), ("rounds", Json.arr rounds.toArray)]

/-- The command of the package 07-reactivity-04 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-07-reactivity-04",
     summary := "run a program of effects whose functions and teardowns throw, with error boundaries, effect roots, nested flushes and the round limit (Annex D.1, package 07-reactivity-04)",
     run := run }]

end SvelteReactivity.Pkg07Reactivity04.Cmd
