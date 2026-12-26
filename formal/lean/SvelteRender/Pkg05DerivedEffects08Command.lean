/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: the subcommand `effect-tree` of `svelte-model`
  (sec-annex-d-core-executable).

  Input: `{"vals": [n], "flags": [n], "script": [stmt], "body": [node], "steps": [step], "hydrate": bool}`.
  An expression is a number, `{"v": i}` (value `i`), `{"f": i}` (condition `i`), `{"add": [e, e]}` or
  `{"cond": [e, e, e]}`. A statement is `{"say": l, "e": e}`, `{"write": i, "e": e}`,
  `{"eff": l, "pre": bool, "fn": [stmt]}`, `{"root": [stmt]}` or `{"call": [stmt]}`; a node is `{"text": e}`,
  `{"script": [stmt], "body": [node]}` or `{"if": f, "a": [node], "b": [node]}`. A step is `"unmount"` or a
  list of writes `["v" | "f", i, n]`, made by one event handler and followed by `flushSync()`.
  Output: the events of the initialization, those of the first flush by round, those of each step by round,
  and the texts of the document after each flush.
-/
import SvelteRender.Pkg05DerivedEffects08
import SvelteCore

namespace SvelteRender.Pkg05DerivedEffects08.Cmd

open Lean (Json)
open SvelteRender.Pkg05DerivedEffects08

/-- An expression from JSON. -/
partial def exp (j : Json) : Except String Exp :=
  match j.getNat? with
  | .ok n => .ok (.lit n)
  | .error _ =>
    match j.getObjVal? "v", j.getObjVal? "f", j.getObjVal? "add", j.getObjVal? "cond" with
    | .ok i, _, _, _ => return .get (.val (← i.getNat?))
    | _, .ok i, _, _ => return .get (.flag (← i.getNat?))
    | _, _, .ok (.arr #[a, b]), _ => return .add (← exp a) (← exp b)
    | _, _, _, .ok (.arr #[c, a, b]) => return .cond (← exp c) (← exp a) (← exp b)
    | _, _, _, _ => .error s!"unknown expression {j.compress}"

/-- A statement from JSON; `w` says whether the code is part of the function of a user effect, which alone
    may write. -/
partial def stmt (w : Bool) (j : Json) : Except String Stmt := do
  let list (w : Bool) (k : Json) : Except String (List Stmt) := do (← k.getArr?).toList.mapM (stmt w)
  if let .ok l := j.getObjVal? "say" then return .say (← l.getNat?) (← exp (← j.getObjVal? "e"))
  if let .ok i := j.getObjVal? "write" then
    if !w then .error "only the function of a $effect may write"
    return .write (← i.getNat?) (← exp (← j.getObjVal? "e"))
  if let .ok l := j.getObjVal? "eff" then
    let pre ← (← j.getObjVal? "pre").getBool?
    return .eff pre (← l.getNat?) (← list (!pre) (← j.getObjVal? "fn"))
  if let .ok fn := j.getObjVal? "root" then return .root (← list w fn)
  if let .ok fn := j.getObjVal? "call" then return .call (← list w fn)
  .error s!"unknown statement {j.compress}"

/-- The statements of a list from JSON. -/
def stmts (j : Json) : Except String (List Stmt) := do (← j.getArr?).toList.mapM (stmt false)

/-- A template node from JSON. -/
partial def tm (j : Json) : Except String Tm := do
  let list (k : Json) : Except String (List Tm) := do (← k.getArr?).toList.mapM tm
  if let .ok e := j.getObjVal? "text" then return .text (← exp e)
  if let .ok s := j.getObjVal? "script" then return .comp (← stmts s) (← list (← j.getObjVal? "body"))
  if let .ok f := j.getObjVal? "if" then
    return .ifb (← f.getNat?) (← list (← j.getObjVal? "a")) (← list (← j.getObjVal? "b"))
  .error s!"unknown node {j.compress}"

/-- The name of an instance in the log. -/
def name (p : Path) : String := if p.isEmpty then "r" else ".".intercalate (p.map toString)

/-- An event as a line of the log. -/
def line : Ev → String
  | .pre t l => s!"pre {name t.p} {l}"
  | .user t l d => s!"user {name t.p} {l} [{",".intercalate (d.map toString)}]"
  | .say t l v => s!"say {name t.p} {l} {v}"
  | .stop t l => s!"stop {name t.p} {l}"
  | .text p v => s!"text {name p} {v}"

/-- The lines of events. -/
def lines (es : List Ev) : Json := .arr (es.map fun e => Json.str (line e)).toArray

/-- The bound on the batches of a flush. -/
def bound : Nat := 100

/-- The writes and the operation of a step from JSON. -/
def step (j : Json) : Except String (List Op) := do
  if j == .str "unmount" then return [.unmount]
  let ws ← (← j.getArr?).toList.mapM fun w => do
    match w with
    | .arr #[k, i, n] =>
      let i ← i.getNat?
      return Op.write (if k == .str "f" then .flag i else .val i) (← n.getNat?)
    | _ => throw s!"unknown write {w.compress}"
  return ws ++ [.flush bound]

/-- The operations of a step: the rounds, the events of a destruction, and the state. -/
def runs (ops : List Op) (st : St) : List Round × List Ev × St :=
  ops.foldl (fun (rs, es, st) o => let x := o.run st; (rs ++ x.1, es ++ x.2.1, x.2.2)) ([], [], st)

/-- The subcommand `effect-tree` (sec-annex-d-core-executable). -/
def command : SvelteCore.Command where
  name := "effect-tree"
  summary := "client: $effect, $effect.pre and $effect.root in the scripts of component trees, template " ++
    "updates and if blocks (input: {vals, flags, script, body, steps, hydrate})"
  run j := do
    let nums (k : String) : Except String (List Nat) := do
      (← (← j.getObjVal? k).getArr?).toList.mapM (·.getNat?)
    let vals ← nums "vals"
    let flags ← nums "flags"
    let S : Store := ⟨fun | .val i => vals.getD i 0 | .flag i => flags.getD i 0, fun _ => 0⟩
    let script ← stmts (← j.getObjVal? "script")
    let body ← (← (← j.getObjVal? "body").getArr?).toList.mapM tm
    let hyd := match j.getObjVal? "hydrate" with | .ok (.bool b) => b | _ => false
    let steps ← (← (← j.getObjVal? "steps").getArr?).toList.mapM step
    let x := start hyd S script body
    let (st, out) := ([Op.flush bound] :: steps).foldl (fun (st, out) ops =>
      let r := runs ops st
      (r.2.2, out ++ [Json.mkObj
        [("rounds", .arr (r.1.map fun a => Json.mkObj [("trav", lines a.trav), ("user", lines a.user)]).toArray),
         ("stopped", lines r.2.1),
         ("doc", Lean.toJson r.2.2.doc)]])) (x.2, ([] : List Json))
    let _ := st
    return .mkObj [("init", lines x.1), ("phases", .arr out.toArray)]

end SvelteRender.Pkg05DerivedEffects08.Cmd
