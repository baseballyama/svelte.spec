/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-ext): the command `svelte-model machine`
  (sec-annex-d-core-executable), which runs the machine of `MachineEffects.lean` on a program given
  as JSON, with integer values.

  Input:
    { "src": [v, ...],                         initial values of the sources
      "der": [{ "reads": [R, ...], "ret": E, "throwIfZero": k?, "listen": [[i, v], ...]? }, ...],
      "eff": [{ "kind": "user" | "pre" | "root", "body": [S, ...], "teardown": [[i, E], ...]?,
                "listen": [[i, v], ...]? }, ...],
      "ops": [O, ...], "limit": n?, "fuel": n? }
  where a signal is {"s": i} or {"d": j}; a read R of a derived is {"t": sig} (tracked),
  {"u": sig} (inside `untrack`) or {"signal": true} (`getAbortSignal()`, whose listener makes the
  writes of "listen"); an expression E is an integer, {"v": k} (the k-th value read so far),
  {"add": [E, E]} or {"min": [E, E]}; a statement S of an effect is {"read": sig}, {"readU": sig}
  (a read of a derived that throws gives -1), {"write": [i, E]}, {"assign": [d, E]},
  {"spawn": t}, {"flush": true}, {"signal": true}, {"tracking": true} (`$effect.tracking()`, whose
  result, 1 or 0, is the next value read), {"throw": true} (the function throws); an operation O
  is {"set": [i, v]},
  {"assign": [d, v]}, {"get": sig}, {"flush": true}, {"mount": t}, {"destroy": e} (with
  "disconnect": [d, ...], the deriveds that the destruction disconnects, sec-reactivity-connection).
  A derived throws (error 1) when the value `k` it read is 0, and propagates the error of a derived it
  reads.

  Output: { "log": [[op, event...], ...], "src": [...], "held": [...] } where the events are
  ["run", e] (a run of effect e starts), ["td", e] (its teardown is called), ["abort", e] (the
  signal of a run of effect e is aborted), ["dabort", d] (the same for derived d), ["get", v] (the
  result of a Get operation, -1 for an error), ["deval", d] (one evaluation of the function of
  derived d during the operation), ["error"] (an exception ended the operation).
-/
import SvelteReactivity.MachineEffects
import SvelteCore.Command

namespace SvelteReactivity.XM.Cmd

open Lean SvelteReactivity

/-- Expressions over the values read so far. -/
inductive Ex where
  | lit (n : Int)
  | var (k : Nat)
  | add (a b : Ex)
  | min (a b : Ex)

def Ex.eval (env : List Int) : Ex → Int
  | .lit n => n
  | .var k => env.getD k 0
  | .add a b => a.eval env + b.eval env
  | .min a b => Min.min (a.eval env) (b.eval env)

def arr (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList

def idx (j : Json) (i : Nat) : Json := (arr j).getD i Json.null

/-- An expression, read to a depth of `n`. -/
def parseExN : Nat → Json → Ex
  | 0, _ => .lit 0
  | n + 1, j =>
    match j.getInt? with
    | .ok k => .lit k
    | .error _ =>
      if let .ok k := j.getObjValAs? Nat "v" then .var k
      else if let .ok a := j.getObjVal? "add" then .add (parseExN n ((idx a 0))) (parseExN n ((idx a 1)))
      else if let .ok a := j.getObjVal? "min" then .min (parseExN n ((idx a 0))) (parseExN n ((idx a 1)))
      else .lit 0

def parseEx (j : Json) : Ex := parseExN 32 j

def parseSig (j : Json) : Sig :=
  match j.getObjValAs? Nat "s" with
  | .ok i => .src i
  | .error _ => .der ((j.getObjValAs? Nat "d").toOption.getD 0)

/-- A read of the program of a derived. -/
inductive DR where
  | t (s : Sig)
  | u (s : Sig)
  | signal

/-- The program of a derived: its reads in order, then the result, or error 1 if the value read
  at `tz` is 0; the error of a derived it reads is propagated. -/
def derProg : List DR → List Int → Ex → Option Nat → XProg Int Nat
  | [], env, ret, tz =>
    match tz with
    | some k => if env.getD k 0 = 0 then .throw 1 else .ret (ret.eval env)
    | none => .ret (ret.eval env)
  | .t s :: rest, env, ret, tz => .read s (fun r => match r with
    | .ok v => derProg rest (env ++ [v]) ret tz
    | .error x => .throw x)
  | .u s :: rest, env, ret, tz => .readU s (fun r => match r with
    | .ok v => derProg rest (env ++ [v]) ret tz
    | .error x => .throw x)
  | .signal :: rest, env, ret, tz => .signal (derProg rest env ret tz)

/-- A statement of an effect. -/
inductive St where
  | read (s : Sig)
  | readU (s : Sig)
  | write (i : Nat) (e : Ex)
  | assign (d : Nat) (e : Ex)
  | spawn (t : Nat)
  | flush
  | signal
  | tracking
  | throw

/-- The function of an effect: its statements, then the teardown, whose writes are evaluated with
  the values read by the run. -/
def effProg (td : Option (List (Nat × Ex))) : List St → List Int → EP Int Nat
  | [], env => .done (td.map (fun l => l.map (fun p => (p.1, p.2.eval env))))
  | .read s :: rest, env => .read s (fun r => effProg td rest (env ++ [match r with | .ok v => v | .error _ => -1]))
  | .readU s :: rest, env => .readU s (fun r => effProg td rest (env ++ [match r with | .ok v => v | .error _ => -1]))
  | .write i e :: rest, env => .write i (e.eval env) (effProg td rest env)
  | .assign d e :: rest, env => .assign d (e.eval env) (effProg td rest env)
  | .spawn t :: rest, env => .spawn t (effProg td rest env)
  | .flush :: rest, env => .flush (effProg td rest env)
  | .signal :: rest, env => .signal (effProg td rest env)
  | .tracking :: rest, env => .tracking (fun b => effProg td rest (env ++ [if b then 1 else 0]))
  | .throw :: _, _ => .throw


def parseWrites (j : Json) : List (Nat × Int) :=
  (arr j).map (fun p => (((idx p 0)).getNat?.toOption.getD 0, ((idx p 1)).getInt?.toOption.getD 0))

def parseDer (j : Json) : XProg Int Nat :=
  let reads := (arr (j.getObjValD "reads")).map (fun r =>
    if let .ok s := r.getObjVal? "t" then DR.t (parseSig s)
    else if let .ok s := r.getObjVal? "u" then DR.u (parseSig s)
    else DR.signal)
  derProg reads [] (parseEx (j.getObjValD "ret")) (j.getObjValAs? Nat "throwIfZero").toOption

def parseSt (j : Json) : St :=
  if let .ok s := j.getObjVal? "read" then .read (parseSig s)
  else if let .ok s := j.getObjVal? "readU" then .readU (parseSig s)
  else if let .ok a := j.getObjVal? "write" then .write (((idx a 0)).getNat?.toOption.getD 0) (parseEx ((idx a 1)))
  else if let .ok a := j.getObjVal? "assign" then .assign (((idx a 0)).getNat?.toOption.getD 0) (parseEx ((idx a 1)))
  else if let .ok t := j.getObjValAs? Nat "spawn" then .spawn t
  else if (j.getObjVal? "flush").isOk then .flush
  else if (j.getObjVal? "tracking").isOk then .tracking
  else if (j.getObjVal? "throw").isOk then .throw
  else .signal

def parseEff (j : Json) : EKind × EP Int Nat :=
  let kind := match j.getObjValAs? String "kind" with
    | .ok "root" => EKind.root
    | .ok "pre" => EKind.sync
    | _ => EKind.user
  let td : Option (List (Nat × Ex)) := match j.getObjVal? "teardown" with
    | .ok a => some ((arr a).map (fun p => (((idx p 0)).getNat?.toOption.getD 0, parseEx ((idx p 1)))))
    | .error _ => none
  (kind, effProg td ((arr (j.getObjValD "body")).map parseSt) [])

def evJson : MEv Unit → Option Json
  | .start e _ => some (Json.arr #[Json.str "run", .num e])
  | .teardown e => some (Json.arr #[Json.str "td", .num e])
  | .abort a => match a.who with
    | .eff e => some (Json.arr #[Json.str "abort", .num e])
    | .der d => some (Json.arr #[Json.str "dabort", .num d])
  | _ => none

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let ders := (arr (j.getObjValD "der")).toArray
  let effs := (arr (j.getObjValD "eff")).toArray
  let limit := (j.getObjValAs? Nat "limit").toOption.getD 1000
  let fuel := (j.getObjValAs? Nat "fuel").toOption.getD 200000
  let x : XGraph Int Nat Unit :=
    { fn := fun d => if h : d < ders.size then parseDer ders[d] else .ret 0,
      strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true,
      listenD := fun d _ => if h : d < ders.size then parseWrites (ders[d].getObjValD "listen") else [] }
  let g : MG Int Nat Unit :=
    { x := x,
      kind := fun t => if h : t < effs.size then (parseEff effs[t]).1 else .user,
      prog := fun t => if h : t < effs.size then (parseEff effs[t]).2 else .done none,
      listenE := fun t _ => if h : t < effs.size then parseWrites (effs[t].getObjValD "listen") else [],
      limit := limit }
  let st0 : MS Int Nat Unit := MS.init (fun i => src.getD i 0)
  let (log, st) := (arr (j.getObjValD "ops")).zipIdx.foldl (fun (acc : List Json × MS Int Nat Unit) (o, k) =>
    let (log, st) := acc
    let n := st.ev.length
    let na := st.d.aborts.length
    let (op, getv) : TopOp Int × Option Sig :=
      if let .ok a := o.getObjVal? "set" then
        (.set (((idx a 0)).getNat?.toOption.getD 0) (((idx a 1)).getInt?.toOption.getD 0), none)
      else if let .ok a := o.getObjVal? "assign" then
        (.assign (((idx a 0)).getNat?.toOption.getD 0) (((idx a 1)).getInt?.toOption.getD 0), none)
      else if let .ok s := o.getObjVal? "get" then (.get (parseSig s), some (parseSig s))
      else if let .ok t := o.getObjValAs? Nat "mount" then (.mount t fuel, none)
      else if let .ok e := o.getObjValAs? Nat "destroy" then (.destroy e fuel, none)
      else (.flush fuel, none)
    let pre := match getv with
      | some s => some (readE g false s st).2
      | none => none
    let exc := match op with
      | .flush f => (go g f .flush st).exc
      | .mount t f => (go g f (.spawn t) st).exc
      | .destroy e f => (go g f (.destroyE e) st).exc
      | _ => false
    let st' := op.run g st
    -- the deriveds that the destruction disconnects (their last reaction was removed), given by
    -- the program, since the machine does not compute connection
    let st' := (arr (o.getObjValD "disconnect")).foldl (fun (st : MS Int Nat Unit) k =>
      (TopOp.disconnect (k.getNat?.toOption.getD 0) : TopOp Int).run g st) st'
    let evs := ((st'.ev.drop n).filterMap evJson) ++
      ((st'.d.aborts.drop na).filterMap (fun a => match a.who with
        | .der d => some (Json.arr #[Json.str "dabort", .num d])
        | .eff _ => none))
    -- the evaluations of the functions of deriveds during the operation
    let evs := evs ++ ((List.range ders.size).flatMap (fun d =>
      List.replicate (st'.d.runs d - st.d.runs d) (Json.arr #[Json.str "deval", .num d])))
    let evs := match pre with
      | some (.ok v) => evs ++ [Json.arr #[Json.str "get", .num v]]
      | some (.error _) => evs ++ [Json.arr #[Json.str "get", .num (-1 : Int)]]
      | none => evs
    let evs := if exc then evs ++ [Json.arr #[Json.str "error"]] else evs
    (log ++ evs.map (fun e => Json.arr (#[.num k] ++ (e.getArr?.toOption.getD #[]))), st')) ([], st0)
  return Json.mkObj [("log", Json.arr log.toArray),
    ("src", Json.arr ((List.range src.length).map (fun i => Json.num (st.d.sval i))).toArray),
    ("held", Json.arr (st.held.map (fun (e : Nat) => Json.num (e : Int))).toArray)]

/-- The command of the extended machine (`svelte-model machine`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "machine",
     summary := "run the extended reactivity machine (effects, writable deriveds, untrack, exceptions, abort signals, nested flushes) on a program (Annex D.1)",
     run := run }]

end SvelteReactivity.XM.Cmd
