/-
  Annex D.6 (SvelteRender), work package 09-control-flow-09: the subcommand `await-block` of
  `svelte-model` (sec-annex-d-core-executable): the machine of an await block, run on a schedule.

  Input (JSON), an object or an array of them:
    { "fragment": <SvelteCore.Fragment>,          -- a template with an await block
      "hosts": [<host>, ...],                     -- the thenables; `#i` is the thenable number i
      "vars": [[name, <value>], ...],             -- the state of the component
      "hydrate": false,                           -- whether the component is hydrated
      "steps": [[<operation>, ...], ...] }        -- the first step starts with the mount

  A value is the text of an expression of the tiny oracle, or `#i`. A host is "promise" (a native
  promise), { "acts": [["fulfil" | "reject" | "throw", <value>], ...] } (what its method `then`
  does while it is called), or { "getter": <value> } (reading the property `then` throws the value).
  An operation is ["set", [[name, <value>], ...]], ["flush"],
  ["settle", i, "fulfil" | "reject", <value>] (every callback that `then` of the thenable i received
  is called, in order), ["promise", i, "fulfil" | "reject", <value>], ["tick"] (the microtasks run),
  or ["unmount"].

  Output: { "steps": [{ "html": <canonical DOM of the component>,
                        "log": [["ran"], ["then", i], ["enter", branch], ["handled", text],
                                ["thrown", text], ...] }, ...] }
  or { "error": ... } for an input outside the model. `log` has the events of the step (`Ev`).
-/
import SvelteRender.Pkg09ControlFlow09Place
import SvelteRender.Command

namespace SvelteRender.Pkg09ControlFlow09.Cmd

open SvelteCore SvelteRender SvelteRender.Tiny SvelteRender.Cmd Lean

set_option autoImplicit false

/-- What the property `then` of a host object is. -/
inductive Host where
  | acts (l : List (Act TV))
  | promise
  | getter (e : TV)

/-- The thenables of the tiny values: the host objects; the property `then` of another object is an
    ordinary property, which is callable only if it is an intrinsic function. -/
def tinyThens (hosts : List Host) : Thens TV :=
  { getThen := fun v => match v with
      | .host i => match hosts[i]? with
        | some (.getter e) => .error (.js e)
        | _ => .ok (.intr "then")
      | v => match getProp v "then" with
        | .ok t => .ok t
        | .error e => .error (.js e)
    callable := fun v => match v with
      | .intr _ => true
      | _ => false
    acts := fun v => match v with
      | .host i => match hosts[i]? with
        | some (.acts l) => l
        | _ => []
      | _ => []
    promise := fun v => match v with
      | .host i => match hosts[i]? with
        | some .promise => some i
        | _ => none
      | _ => none }

/-- A value of the input. -/
def value (j : Json) : Except String TV := do
  let s ← j.getStr?
  if s.startsWith "#" then
    match (s.drop 1).toNat? with
    | some i => pure (.host i)
    | none => throw s!"host {s}"
  else match (ctx.eval [] (mkJs s) : R TV TV) with
    | .ok v => pure v
    | .error _ => throw s!"value {s}"

/-- The names and values of a write, or of the initial state. -/
def bindings (j : Json) : Except String (List (String × TV)) := do
  (← j.getArr?).toList.mapM fun x => do
    match (← x.getArr?).toList with
    | [n, v] => return (← n.getStr?, ← value v)
    | _ => throw "binding"

/-- A settlement of the input. -/
def outcome (k : Json) (v : Json) : Except String (Outcome TV) := do
  match (← k.getStr?) with
  | "fulfil" => return .fulfilled (← value v)
  | "reject" => return .rejected (← value v)
  | s => throw s!"outcome {s}"

/-- A host of the input. -/
def host (j : Json) : Except String Host :=
  match j with
  | .str "promise" => pure .promise
  | j => match j.getObjVal? "getter" with
    | .ok e => return .getter (← value e)
    | .error _ => do
      let l ← (← j.getObjVal? "acts").getArr?
      return .acts (← l.toList.mapM fun a => do
        match (← a.getArr?).toList with
        | [k, v] => match k with
          | .str "throw" => return .throws (← value v)
          | _ => return .settle (← outcome k v)
        | _ => throw "act")

/-- The identifiers of an expression. -/
def names (e : Js) : List String :=
  (e.text.splitToList (fun c => !(isIdPart c))).filter (· ≠ "")

/-- The operations of the machine for an operation of the input, in a state. A write says whether a
    variable of the expression of the block has changed; a settlement of a thenable calls the
    callbacks of every run that gave it, in order. -/
def opsOf (S : Sys TV) (s : St TV) (j : Json) : Except String (List (Op TV)) := do
  match (← j.getArr?).toList with
  | [.str "set", l] =>
    let new ← bindings l
    let old (n : String) : TV := match s.sc.lookup n with
      | some (.val v) => v
      | _ => .undef
    let ch := new.filter fun (n, v) => !(strictEq (old n) v)
    if ch.isEmpty then return []
    return [.write (ch.map (fun (n, v) => (n, Bind.val v)) ++ s.sc.filter (fun x => !(ch.any (·.1 == x.1))))
      (ch.any fun x => (names S.B.e).contains x.1)]
  | [.str "flush"] => return [.flush]
  | [.str "unmount"] => return [.unmount]
  | [.str "settle", i, k, v] =>
    let i ← i.getNat?
    let o ← outcome k v
    return (calls s.log).filterMap fun
      | (r, .host i') => if i' = i then some (.settle r o) else none
      | _ => none
  | [.str "promise", i, k, v] => return [.promise (← i.getNat?) (← outcome k v)]
  | _ => throw "operation"

/-- The microtasks run until there is none. -/
def drain (S : Sys TV) : Nat → St TV → Except String (St TV)
  | 0, _ => throw "microtasks do not end"
  | n + 1, s => if s.jobs.isEmpty then pure s else drain S n (exec S s [.job])

/-- One operation of the input. -/
def perform (S : Sys TV) (s : St TV) (j : Json) : Except String (St TV) :=
  match j with
  | .arr #[.str "tick"] => drain S 1000 s
  | j => do return exec S s (← opsOf S s j)

/-- The text of an exception. -/
def exnText (v : TV) : Json := Json.str (toStr v)

/-- An event as JSON (sec-annex-d-render-executable). -/
def evJson : Ev TV → Json
  | .ran _ _ => Json.arr #["ran"]
  | .callThen _ v => Json.arr #["then", match v with | .host i => toJson i | _ => Json.null]
  | .enter _ b => Json.arr #["enter", toJson b]
  | .handled e => Json.arr #["handled", exnText e]
  | .thrown e => Json.arr #["thrown", exnText e]

/-- What a step shows: the DOM and the events since `n`. -/
def stepJson (S : Sys TV) (s : St TV) (n : Nat) : Except String Json := do
  if let some m := s.fault then throw s!"model: {m}"
  match dom S s with
  | .error _ => throw "the constructs around the block throw"
  | .ok ts =>
    let ts := Tree.stripL ts
    unless rawOkL ts do throw "markup outside the model"
    return Json.mkObj [("html", Json.str (canon ts)),
      ("log", Json.arr ((s.log.drop n).map evJson).toArray)]

/-- The steps of a schedule, each with what it shows. -/
def runSteps (S : Sys TV) : List (List Json) → St TV → Nat → Except String (List Json)
  | [], _, _ => pure []
  | ops :: rest, s, n => do
    let s ← ops.foldlM (perform S) s
    return (← stepJson S s n) :: (← runSteps S rest s s.log.length)

/-- The component of the input: the block that `locate` finds, whose clauses must be `plain`
    (`calm_of_plain`), so that the hypothesis `Calm` of the theorems holds. -/
def sysOf (fragment : Fragment) (hosts : List Host) : Except String (Sys TV) := do
  let low : Lower.LM (List RNode) := Unify.lowerComponent [] Tiny.renderCall fragment
  let (body, st) ← low.run {}
  match locate body with
  | none => throw "no await block"
  | some (fs, B) =>
    unless plainL B.pend && plainL B.thenBody && plainL B.catchBody do throw "clauses outside the model"
    return { P := { snippets := st.snippets, comps := [] }, C := ctx, T := tinyThens hosts, fuel := 64,
             B := B, frames := fs }

/-- The block and the constructs around it are the template of the input, and the hypothesis `Calm`
    of the theorems holds for every component that the command accepts. -/
theorem sysOf_calm {f : Fragment} {hosts : List Host} {S : Sys TV} (h : sysOf f hosts = .ok S) :
    Calm S ∧ S.fuel = 64 := by
  unfold sysOf at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hp
        cases h
        simp only [Bool.and_eq_true] at hp
        exact ⟨calm_of_plain _ (fun st => by cases st <;> simp [Block.body, hp]), rfl⟩
      · cases h

/-- `svelte-model await-block` on one input. -/
def run (j : Json) : Except String Json := do
  let fragment : Fragment ← fromJson? (← j.getObjVal? "fragment")
  let hosts ← (← (← j.getObjVal? "hosts").getArr?).toList.mapM host
  let vars ← bindings (← j.getObjVal? "vars")
  let hyd := match j.getObjVal? "hydrate" with
    | .ok (.bool b) => b
    | _ => false
  let steps : List (List Json) ← fromJson? (← j.getObjVal? "steps")
  let S ← sysOf fragment hosts
  let s := start S hyd [] (vars.map fun (n, v) => (n, Bind.val v))
  return Json.mkObj [("steps", Json.arr (← runSteps S steps s 0).toArray)]

/-- One input object, or an array of them; an error is an object with `error`. -/
def runBatch (j : Json) : Except String Json :=
  let one (j : Json) : Json := match run j with
    | .ok r => r
    | .error e => Json.mkObj [("error", Json.str e)]
  match j with
  | .arr items => pure (Json.arr (items.map one))
  | j => run j

/-- The command `await-block` (sec-annex-d-core-executable). -/
def command : SvelteCore.Command :=
  { name := "await-block"
    summary := "the machine of an await block: settlements, flushes, microtasks and destruction"
    run := runBatch }

end SvelteRender.Pkg09ControlFlow09.Cmd
