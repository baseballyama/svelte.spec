/-
  Annex D.9 (SvelteAsync), work package 08-async-04: the command `pkg-08-async-04` of `svelte-model`.

  It reads a list of components with inputs, and runs `wrun`'s step function `wstep`
  (`Pkg08Async04Waterfall.lean`) over the values `Int`. The code of an async signal is a list of
  statements that add to a sum: a read of a source, a derived or an async derived (`rd`), an await of a promise (`aw`, whose number is also the
  value it settles with), a call of an async function whose result is awaited (`call`), a call whose
  promise is kept (`start`) and awaited later (`wait`) or never, the results of several calls together
  (`all`), a call of `getAbortSignal()` (`sig`), a use of the component context (`use`), a `for await`
  statement (`loop`, with the code of each call of `next`), and `try` with `catch` (`try`). An input
  `resolve` or `reject` settles the promise `aw n` in every thread that waits for it. After each input,
  called functions that have ended resume the threads that wait for them, as the jobs of ECMA-262 do.
-/
import SvelteAsync.Pkg08Async04Waterfall

namespace SvelteAsync.Full.Pkg08Async04

open SvelteReactivity (Sig Graph Prog)
open SvelteCore
open Lean (Json toJson)

/-- A statement of the code of an evaluation (sec-async-dependency-tracking). -/
inductive Stm where
  | rd (s : Key) (h : How)
  | aw (m : AwK) (n : Int)
  | call (b : List Stm) (m : AwK)
  | start (b : List Stm)
  | wait (i : Nat) (m : AwK)
  | all (bs : List (List Stm)) (m : AwK)
  | sig
  | use (u : Use)
  | loop (m : AwK) (steps : List (List Stm)) (body : List Stm)
  | tryc (b c : List Stm)

/-- The result of `next` that ends a loop. -/
def loopEnd : Int := -1000000

/-- What follows a statement: the numbers of the kept calls, and the sum. -/
abbrev Cont := List Nat → Int → EP Int

/-- What follows an error. -/
abbrev Handler := List Nat → Int → String → EP Int

/-- Go on with the sum, or handle the error. -/
def Cont.with (k : Cont) (er : Handler) (hs : List Nat) (a : Int) : Except String Int → EP Int
  | .ok v => k hs (a + v)
  | .error c => er hs a c

/-- `await Promise.all(...)`: await the calls `js`, and add their results. -/
def joinAll (m : AwK) (er : String → EP Int) (k : Int → EP Int) : List Nat → Int → EP Int
  | [], a => k a
  | j :: js, a => .join j m (fun r => match r with
    | .ok v => joinAll m er k js (a + v)
    | .error c => er c)

/-- Call the functions `ps`, one after the other. -/
def spawnAll (k : List Nat → EP Int) : List (EP Int) → List Nat → EP Int
  | [], js => k js
  | p :: ps, js => .spawn p (fun j => spawnAll k ps (js ++ [j]))

mutual
/-- The program of a list of statements that adds to the sum `a` and continues with it. -/
def code : List Stm → Cont → Handler → List Nat → Int → EP Int
  | [], k, _, hs, a => k hs a
  | s :: l, k, er, hs, a => codeS s (fun hs' a' => code l k er hs' a') er hs a

/-- The program of one statement. -/
def codeS : Stm → Cont → Handler → List Nat → Int → EP Int
  | .rd s h, k, _, hs, a => .read s h (fun v => k hs (a + v))
  | .aw m n, k, er, hs, a => .await m n (k.with er hs a)
  | .call b m, k, er, hs, a => .spawn (code b (fun _ => .ret) (fun _ _ => .throw) [] 0) (fun j => .join j m (k.with er hs a))
  | .start b, k, _, hs, a => .spawn (code b (fun _ => .ret) (fun _ _ => .throw) [] 0) (fun j => k (hs ++ [j]) a)
  | .wait i m, k, er, hs, a => .join ((hs[i]?).getD 0) m (k.with er hs a)
  | .all bs m, k, er, hs, a => spawnAll (fun js => joinAll m (er hs a) (k hs) js a) (codeL bs) []
  | .sig, k, er, hs, a => .getSig (fun r => match r with
    | .ok _ => k hs a
    | .error c => er hs a c)
  | .use u, k, er, hs, a => .use u (fun r => match r with
    | .ok _ => k hs a
    | .error c => er hs a c)
  | .loop m steps body, k, er, hs, a =>
    let ss := codeL steps
    forAwait m (fun i (_ : Int) => (ss[i]?).getD (.ret loopEnd)) (fun v => decide (v = loopEnd))
      (fun v s go => code body (fun _ => go) er hs (s + v)) (k hs) (ss.length + 1) 0 a
  | .tryc b c, k, er, hs, a => code b k (fun hs' a' _ => code c k er hs' a') hs a

/-- The programs of the calls of `next`, or of the functions of `all`. -/
def codeL : List (List Stm) → List (EP Int)
  | [] => []
  | b :: l => code b (fun _ => .ret) (fun _ _ => .throw) [] 0 :: codeL l
end

/-- The program of an async function, or of an expression. -/
def codeF (b : List Stm) : EP Int := code b (fun _ => .ret) (fun _ _ => .throw) [] 0

/-! ## Input -/

def parseKind (j : Json) : Except String AwK :=
  match j.getObjValAs? String "kind" with
  | .ok "watched" => .ok .watched
  | .ok "ignored" => .ok .ignored
  | .ok "foreign" => .ok .foreign
  | .ok k => .error s!"unknown kind {k}"
  | .error _ => .ok .watched

def parseSig (j : Json) : Except String Sig :=
  match j.getObjValAs? Nat "src", j.getObjValAs? Nat "der" with
  | .ok i, _ => .ok (.src i)
  | _, .ok i => .ok (.der i)
  | _, _ => .error "expected src or der"

/-- A source, a derived or an async signal. -/
def parseKey (j : Json) : Except String Key :=
  match j.getObjValAs? Nat "asy" with
  | .ok k => .ok (.asy k)
  | .error _ => return .sig (← parseSig j)

/-- Read statements, up to a depth of nesting. -/
def parseStms : Nat → Json → Except String (List Stm)
  | 0, _ => .error "code nested too deeply"
  | n + 1, j => do
    (← j.getArr?).toList.mapM fun s => do
      if let .ok r := s.getObjVal? "rd" then
        let h ← match s.getObjValAs? String "how" with
          | .ok "untracked" => pure How.untracked
          | .ok "flushing" => pure How.flushing
          | .ok h => throw s!"unknown read {h}"
          | .error _ => pure How.plain
        return .rd (← parseKey r) h
      if let .ok a := s.getObjValAs? Int "aw" then return .aw (← parseKind s) a
      if let .ok b := s.getObjVal? "call" then return .call (← parseStms n b) (← parseKind s)
      if let .ok b := s.getObjVal? "start" then return .start (← parseStms n b)
      if let .ok i := s.getObjValAs? Nat "wait" then return .wait i (← parseKind s)
      if let .ok l := s.getObjVal? "all" then return .all (← (← l.getArr?).toList.mapM (parseStms n)) (← parseKind s)
      if let .ok b := s.getObjVal? "try" then return .tryc (← parseStms n b) (← parseStms n (← s.getObjVal? "catch"))
      if let .ok _ := s.getObjVal? "sig" then return .sig
      if let .ok u := s.getObjValAs? String "use" then
        return .use (← if u = "effect" then pure Use.effect else if u = "context" then pure Use.context else throw s!"unknown use {u}")
      if let .ok l := s.getObjVal? "loop" then
        return .loop (← parseKind s) (← (← l.getArr?).toList.mapM (parseStms n)) (← parseStms n (← s.getObjVal? "body"))
      throw s!"unknown statement {s.compress}"

/-- The sum of signals, as a derived (`Prog`) and as a template expression (`KProg`). -/
def sumProg : List Sig → Int → Prog Int
  | [], a => .pure a
  | s :: l, a => .read s (fun v => sumProg l (a + v))

def sumTag : List Key → Int → KProg Int
  | [], a => .pure a
  | s :: l, a => .read s (fun v => sumTag l (a + v))

/-- A component of the tests: which async signals are async deriveds of the script is given by `der`. -/
structure Input where
  cmp : Cmp Int
  der : List Bool
  inputs : List Json

def parseInput (j : Json) : Except String Input := do
  let sources ← j.getObjValAs? (List Int) "sources"
  let deriveds ← (← j.getObjValAs? (List (List Json)) "deriveds").mapM (·.mapM parseSig)
  let asyncs ← (← j.getObjValAs? (List Json) "asyncs").mapM (parseStms 20)
  let tags ← (← j.getObjValAs? (List (List Json)) "tags").mapM (·.mapM parseKey)
  let ps := asyncs.map codeF
  let ds := deriveds.map (fun d => sumProg d 0)
  let der := (j.getObjValAs? (List Bool) "der").toOption.getD []
  return {
    cmp := { g := { fn := fun i => (ds[i]?).getD (.pure 0), eff := fun _ => .done, nEff := 0 }, init := fun i => (sources[i]?).getD 0, n := ps.length
             prog := fun i => (ps[i]?).getD (.ret 0), tags := tags.map (fun t => sumTag t 0)
             after := fun i => if (der[i]?).getD false then i else (der.filter id).length
             dev := (j.getObjValAs? Bool "dev").toOption.getD false }
    der
    inputs := ← j.getObjValAs? (List Json) "inputs" }

/-! ## Running -/

/-- The threads of all evaluations that have stopped at code for which `f` gives a result. -/
def threads {A : Type} (S : St Int) (f : E Int → EP Int → Option A) : List (Nat × Nat × A) :=
  (List.range S.evs.length).flatMap (fun e => match S.evs[e]? with
    | some (_, x) => (List.range x.ths.length).filterMap (fun i => ((x.code i).bind (f x)).map (e, i, ·))
    | none => [])

/-- The promise that a thread waits for. -/
def waitsFor (_ : E Int) : EP Int → Option Int
  | .await _ n _ => some n
  | _ => none

/-- The promises that threads wait for. -/
def pending (S : St Int) : List Int := ((threads S waitsFor).map (·.2.2)).eraseDups

/-- The first thread that waits for a call that has ended. -/
def returned (S : St Int) : Option (Nat × Nat × Unit) :=
  (threads S (fun x q => match q with
    | .join j _ _ => ((x.code j).bind EP.res).map (fun _ => ())
    | _ => none)).head?

/-- Resume the threads that wait for calls that have ended, at most `n` times. -/
def drain (i : Input) : Nat → WSt Int → WSt Int
  | 0, W => W
  | n + 1, W => match returned W.st with
    | some (e, t, _) => drain i n (wstep i.cmp (fun j => (i.der[j]?).getD false) W (.op (.resume e t (.ok 0))))
    | none => W

def runInput (i : Input) (W : WSt Int) (j : Json) : Except String (WSt Int) := do
  let op := wstep i.cmp (fun j => (i.der[j]?).getD false)
  let writes := fun (k : String) => do
    (← j.getObjValAs? (List (List Int)) k).mapM fun
      | [s, v] => pure (s.toNat, v)
      | _ => throw "expected [source, value]"
  let W' ← match j with
    | .str "timer" => pure (op W .timer)
    | .str "discard" => match W.st.bs.find? (·.fork) with
      | some b => pure (op W (.op (.discard (b.ids.headD 0))))
      | none => throw "no fork"
    | _ =>
      if let .ok _ := j.getObjVal? "update" then return op W (.op (.update (← writes "update")))
      else if let .ok _ := j.getObjVal? "fork" then return op W (.op (.fork (← writes "fork")))
      else if let .ok n := j.getObjValAs? Nat "peek" then return op W (.peek n)
      else if let .ok n := j.getObjValAs? Int "resolve" then
        return ((threads W.st waitsFor).filter (·.2.2 = n)).foldl (fun W t => op W (.op (.resume t.1 t.2.1 (.ok n)))) W
      else if let .ok n := j.getObjValAs? Int "reject" then
        return ((threads W.st waitsFor).filter (·.2.2 = n)).foldl (fun W t => op W (.op (.resume t.1 t.2.1 (.error s!"rejected {n}")))) W
      else throw s!"unknown input {j.compress}"
  return W'

/-- What a test can see: the content, and since the last output the evaluations that started, the
  warnings and the created effects. `free` marks a read for which a warning is implementation-defined. -/
def output (i : Input) (W0 W : WSt Int) : Json :=
  let sum := fun (S : St Int) (f : E Int → Nat) => (S.evs.map (fun p => f p.2)).sum
  Json.mkObj [
    ("dom", match dom i.cmp W.st with
      | none => .null
      | some (.error e) => Json.mkObj [("error", .str e)]
      | some (.ok l) => toJson l),
    ("started", toJson ((W.st.evs.drop W0.st.evs.length).map (·.1))),
    ("pending", toJson (pending W.st)),
    ("loss", toJson (sum W.st (·.warns) - sum W0.st (·.warns))),
    ("waterfall", toJson (W.warned.take (W.warned.length - W0.warned.length)).reverse),
    ("effects", toJson (sum W.st (·.effs) - sum W0.st (·.effs))),
    ("free", .bool (W.st.evs.any (·.2.free)))]

def runTest (j : Json) : Except String Json := do
  let i ← parseInput j
  let W0 : WSt Int := { st := { mounted i.cmp with evs := [] } }
  let m := drain i 1000 { st := mounted i.cmp }
  let mut W := m
  let mut out := #[output i W0 m]
  for x in i.inputs do
    let W' := drain i 1000 (← runInput i W x)
    out := out.push (output i W W')
    W := W'
  return .arr out

/-- The command (sec-annex-d-core-executable). -/
def pkg08Async04Commands : List Command :=
  [{ name := "pkg-08-async-04"
     summary := "evaluations with suspension points: dependencies, context, warnings (JSON list of components with inputs)"
     run := fun j => do return .arr (← (← j.getArr?).mapM runTest) }]

end SvelteAsync.Full.Pkg08Async04
