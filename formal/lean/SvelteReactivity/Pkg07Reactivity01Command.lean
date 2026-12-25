/-
  Annex D.1, package 07-reactivity-01: the command `svelte-model pkg-07-reactivity-01`
  (sec-annex-d-core-executable), which runs the host of `Pkg07Reactivity01Host.lean` on a program given
  as JSON. The theorems of the package are about the functions `task`, `microtask` and `frame` that it
  runs.

  Input:
    { "src": [...], "der": [...], "eff": [...], "limit": n?, "fuel": n?   as for `machine`,
      "async": true?                                experimental async mode (step 1 of sec-tick),
      "tasks": [[H, ...], ...] }
  Each task is a list of statements H, run in order: {"log": J}, {"set": [i, v]}, {"assign": [d, v]},
  {"get": sig} (logs the value, -1 for an error), {"mount": t}, {"destroy": e},
  {"flushSync": [J?]} (the argument, absent for []), {"flushSyncFn": [H, ...]}, {"micro": [H, ...]}
  (`queueMicrotask`), {"tick": name} and {"settled": name} (the promise is not awaited; when it
  settles, the name and the outcome are logged), {"await": "resolved" | "tick" | "settled"} (the rest
  of the statements run when the promise settles), {"throw": name}, {"return": J}. `flushSync` logs its
  outcome. J is a JSON value, or {"undefined": true}.

  After each task, microtasks run until the queue is empty; then, in async mode, a frame runs, and so on
  until no promise waits for one.

  Output: { "log": [[entry, ...], ...] }, one list for each task. An entry is ["run", e], ["td", e],
  ["abort", e], ["dabort", d], ["log", J], ["get", v], ["flushSync", outcome], ["promise", name, outcome] or
  ["uncaught", name]; an outcome is ["ok", J] or ["error", name].
-/
import SvelteReactivity.MachineCommand
import SvelteReactivity.Pkg07Reactivity01Host

namespace SvelteReactivity.Pkg07Reactivity01.Cmd

open Lean SvelteReactivity SvelteReactivity.XM SvelteReactivity.XM.Cmd SvelteReactivity.Pkg07Reactivity01

/-- The JavaScript values of the programs. -/
inductive JV where
  | undef
  | val (j : Json)
  | err (name : String)
  | entry (l : List Json)
  deriving Inhabited

/-- ToBoolean. -/
def JV.truthy : JV → Bool
  | .undef => false
  | .val .null => false
  | .val (.bool b) => b
  | .val (.num n) => decide (n.mantissa ≠ 0)
  | .val (.str s) => decide (s ≠ "")
  | _ => true

def JV.json : JV → Json
  | .undef => Json.mkObj [("undefined", true)]
  | .val j => j
  | .err n => Json.arr #["error", .str n]
  | .entry l => Json.arr l.toArray

def outcome : Except JV JV → Json
  | .ok v => Json.arr #["ok", v.json]
  | .error (.err n) => Json.arr #["error", .str n]
  | .error v => Json.arr #["error", v.json]

def parseJ (j : Json) : JV := if (j.getObjVal? "undefined").isOk then .undef else .val j

def logE (l : List Json) (next : HP Int Nat JV) : HP Int Nat JV := .log (.entry l) next

def nat (j : Json) : Nat := j.getNat?.toOption.getD 0
def int (j : Json) : Int := j.getInt?.toOption.getD 0

/-- The program of a list of statements, read to a depth of `n`. -/
def build : Nat → List Json → HP Int Nat JV
  | 0, _ => .throw (.err "program too long")
  | _ + 1, [] => .ret .undef
  | n + 1, s :: rest =>
    let next := build n rest
    let watch (name : Json) (p : Nat) : HP Int Nat JV :=
      .then_ p (fun r => logE ["promise", name, outcome r] (.ret .undef)) next
    if let .ok j := s.getObjVal? "log" then logE ["log", (parseJ j).json] next
    else if let .ok a := s.getObjVal? "set" then .set (nat (idx a 0)) (int (idx a 1)) next
    else if let .ok a := s.getObjVal? "assign" then .assign (nat (idx a 0)) (int (idx a 1)) next
    else if let .ok g := s.getObjVal? "get" then
      .get (parseSig g) (fun r => logE ["get", .num (match r with | .ok v => v | .error _ => (-1 : Int))] next)
    else if let .ok t := s.getObjVal? "mount" then .mount (nat t) (fun _ => next)
    else if let .ok e := s.getObjVal? "destroy" then .destroy (nat e) next
    else if let .ok a := s.getObjVal? "flushSync" then
      .flushSync ((arr a).head?.map parseJ) (fun r => logE ["flushSync", outcome r] next)
    else if let .ok f := s.getObjVal? "flushSyncFn" then
      .flushSyncFn (build n (arr f)) (fun r => logE ["flushSync", outcome r] next)
    else if let .ok f := s.getObjVal? "micro" then .micro (build n (arr f)) next
    else if let .ok name := s.getObjVal? "tick" then .tick (watch name)
    else if let .ok name := s.getObjVal? "settled" then .settled (watch name)
    else if let .ok (.str w) := s.getObjVal? "await" then
      let wait (p : Nat) : HP Int Nat JV :=
        .then_ p (fun r => match r with | .ok _ => next | .error x => .throw x) (.ret .undef)
      if w = "tick" then .tick wait else if w = "settled" then .settled wait else .resolved .undef wait
    else if let .ok (.str x) := s.getObjVal? "throw" then .throw (.err x)
    else if let .ok j := s.getObjVal? "return" then .ret (parseJ j)
    else next

/-- Microtasks run until the queue is empty. -/
def drain {V X R J : Type} [Inhabited V] [DecidableEq V] (c : Cfg V X R J) : Nat → W V X R J → W V X R J
  | 0, w => w
  | n + 1, w => if w.q.isEmpty then w else drain c n (microtask c w)

/-- What happens after a task: the microtasks, and the frames of async mode. -/
def rest {V X R J : Type} [Inhabited V] [DecidableEq V] (c : Cfg V X R J) : Nat → W V X R J → W V X R J
  | 0, w => w
  | n + 1, w =>
    let w := drain c 100000 w
    if w.timers.isEmpty then w else rest c n (frame c 0 w)

/-- `drain` and `rest` only run microtasks and frames, so the theorems about `Reach` apply to the states
  of the command (req batch.microtask-order). -/
theorem drain_reach {V X R J : Type} [Inhabited V] [DecidableEq V] (c : Cfg V X R J) (n : Nat) :
    ∀ {w : W V X R J}, Reach c w → Reach c (drain c n w) := by
  induction n with
  | zero => intro w h; exact h
  | succ n ih => intro w h; unfold drain; split; exact h; exact ih (.microtask h)

theorem rest_reach {V X R J : Type} [Inhabited V] [DecidableEq V] (c : Cfg V X R J) (n : Nat) :
    ∀ {w : W V X R J}, Reach c w → Reach c (rest c n w) := by
  induction n with
  | zero => intro w h; exact h
  | succ n ih =>
    intro w h; unfold rest; dsimp only
    split
    · exact drain_reach c _ h
    · exact ih (.frame 0 (drain_reach c _ h))

def entryJson : Ev Unit JV → Option Json
  | .m e => evJson e
  | .out v => some v.json
  | .uncaught (.err n) => some (Json.arr #["uncaught", .str n])
  | .uncaught v => some (Json.arr #["uncaught", v.json])
  | .lost _ => none

/-- The command. -/
def run (j : Json) : Except String Json := do
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let ders := (arr (j.getObjValD "der")).toArray
  let effs := (arr (j.getObjValD "eff")).toArray
  let x : XGraph Int Nat Unit :=
    { fn := fun d => if h : d < ders.size then parseDer ders[d] else .ret 0,
      strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true,
      listenD := fun d _ => if h : d < ders.size then parseWrites (ders[d].getObjValD "listen") else [] }
  let g : MG Int Nat Unit :=
    { x := x,
      kind := fun t => if h : t < effs.size then (parseEff effs[t]).1 else .user,
      prog := fun t => if h : t < effs.size then (parseEff effs[t]).2 else .done none,
      listenE := fun t _ => if h : t < effs.size then parseWrites (effs[t].getObjValD "listen") else [],
      limit := (j.getObjValAs? Nat "limit").toOption.getD 1000 }
  let c : Cfg Int Nat Unit JV :=
    { g := g, undef := .undef, truthy := JV.truthy, truthy_undef := rfl, typeErr := .err "TypeError", flushErr := .err "flush",
      fuel := (j.getObjValAs? Nat "fuel").toOption.getD 200000, async := (j.getObjValAs? Bool "async").toOption.getD false }
  let w0 : W Int Nat Unit JV := W.init (fun i => src.getD i 0)
  let (log, _) := (arr (j.getObjValD "tasks")).foldl (fun (acc : List Json × W Int Nat Unit JV) t =>
    let w := acc.2
    let w' := rest c 1000 (task c (build 1000 (arr t)) w)
    (acc.1 ++ [Json.arr ((w'.log.drop w.log.length).filterMap entryJson).toArray], w')) ([], w0)
  return Json.mkObj [("log", Json.arr log.toArray)]

def commands : List SvelteCore.Command :=
  [{ name := "pkg-07-reactivity-01",
     summary := "run programs that write state, call flushSync, tick and settled, and queue microtasks, on the extended reactivity machine with a microtask queue (Annex D.1)",
     run := run }]

end SvelteReactivity.Pkg07Reactivity01.Cmd
