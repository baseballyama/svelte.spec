/-
  Annex D.9 (SvelteAsync): the subcommand `pkg-16-special-elements-12` of `svelte-model`
  (sec-annex-d-core-executable): `Page.step` and `Page.flush` of `SvelteAsync/Pkg16SpecialElements12.lean`, with
  Strings as values and exceptions, and a list of Strings, the variables of the program, as state.

  Input (JSON): { "template": [<node>, ...], "env": [String, ...], "transform"?: { x: <result>, ... }, "ops": [<op>, ...] }.
  * A <node> is ["lit", String], ["err"], ["text", <fn>], ["pre", <fn>], ["effect", <fn>], ["el", tag, [<node>, ...]],
    ["if", i, String, String | null, [<node>, ...]]: whether variable i has the first value; it throws "if!" if it has the
    second; or ["bnd", <onerror>, <failed>, [[<node>, ...], ...], [<node>, ...]]: the snippets that <failed> can be, and the content.
  * An <fn> is [label, i, String | null]: it reads variable i, throws "label!" if it has the value given, and otherwise returns
    "label:value".
  * An <onerror> is "null", "falsy", "junk", { "name": String, "set"?: [[i, String], ...], "unmount"?: true, "throw"?: String },
    or ["?", i, String, <onerror>, <onerror>]: whether variable i has that value. A <failed> is "falsy", "junk", the number of a
    snippet, or such a choice.
  * A <result> of `transformError` for the exception x is { "set"?: ..., "val": String }, { "throw": String } or { "wait": true };
    an exception without an entry is returned.
  * An <op> is ["write", [[i, String], ...]], ["flush"], ["micro"]: the microtasks run; ["settle", k, "ok" | "error", String]: the k-th
    pending thenable; ["reset", k]: the k-th reset function that the program received; ["fork", [[i, String], ...]], ["commit", i],
    ["discard", i] or ["unmount"].

  Output: { "steps": [{ "log": [...], "dom": [...], "queued": n, "pending": n }, ...] }: the observable events and the document after
  the mount and after each operation, and the numbers of queued boundary tasks and of pending thenables.
-/
import SvelteAsync.Pkg16SpecialElements12

namespace SvelteAsync.Pkg16SpecialElements12.Exe

open Lean (Json toJson)

/-- The state of a program: its variables. -/
abbrev Vars := List String

/-- The value of a variable. -/
def var (i : Nat) (env : Vars) : String := env.getD i ""

abbrev Tpl := T Vars String String

/-- A list of assignments. -/
def setsOf (j : Json) : Except String (Vars → Vars) := do
  let l ← (← j.getArr?).toList.mapM fun a => do return ((← (← a.getArrVal? 0).getNat?), (← (← a.getArrVal? 1).getStr?))
  return fun env => l.foldl (fun e p => e.set p.1 p.2) env

/-- The optional member "set" of an object. -/
def setOf (j : Json) : Except String (Vars → Vars) :=
  match j.getObjVal? "set" with
  | .ok s => setsOf s
  | .error _ => return id

/-- A choice by the value of a variable. -/
partial def choice {α : Type} (leaf : Json → Except String α) (j : Json) : Except String (Vars → α) := do
  match j with
  | .arr #[.str "?", i, .str v, a, b] =>
    let i ← i.getNat?
    let a ← choice leaf a
    let b ← choice leaf b
    return fun env => if var i env = v then a env else b env
  | _ =>
    let x ← leaf j
    return fun _ => x

/-- An <onerror>. -/
def handler (j : Json) : Except String (HV Vars String) := do
  match j with
  | .str "null" => return .nullish
  | .str "falsy" => return .falsy
  | .str "junk" => return .junk
  | _ =>
    let name ← j.getObjValAs? String "name"
    let u ← setOf j
    return .fn name fun _ env => (u env, (j.getObjVal? "unmount").isOk, (j.getObjValAs? String "throw").toOption)

/-- A <failed>. -/
def failedOf (j : Json) : Except String PV := do
  match j with
  | .str "falsy" => return .falsy
  | .str "junk" => return .junk
  | _ => return .snip (← j.getNat?)

/-- An <fn>. -/
def fnOf (j : Json) : Except String (Fn Vars String String) := do
  let label ← (← j.getArrVal? 0).getStr?
  let i ← (← j.getArrVal? 1).getNat?
  let boom := (← j.getArrVal? 2).getStr?.toOption
  return ⟨var i, fun v => if boom = some v then .error (label ++ "!") else .ok (label ++ ":" ++ v)⟩

mutual
/-- A <node> before other nodes. -/
partial def nodeOf (nx : Tpl) (j : Json) : Except String Tpl := do
  match j with
  | .arr #[.str "lit", .str s] => return .lit s nx
  | .arr #[.str "err"] => return .err nx
  | .arr #[.str "text", f] => return .text (← fnOf f) nx
  | .arr #[.str "pre", f] => return .eff true (← fnOf f) nx
  | .arr #[.str "effect", f] => return .eff false (← fnOf f) nx
  | .arr #[.str "el", .str t, k] => return .elem t (← nodesOf k) nx
  | .arr #[.str "if", i, .str v, boom, k] =>
    let i ← i.getNat?
    let boom := boom.getStr?.toOption
    return .ife (fun env => if boom = some (var i env) then .error "if!" else .ok (var i env == v)) (← nodesOf k) nx
  | .arr #[.str "bnd", h, f, .arr sn, k] =>
    let h ← choice handler h
    let f ← choice failedOf f
    let sn ← sn.toList.mapM nodesOf
    return .bnd ⟨h, f⟩ (fun k => sn.getD k .nil) (← nodesOf k) nx
  | _ => throw s!"node {j.compress}"
/-- Nodes. -/
partial def nodesOf (j : Json) : Except String Tpl := do
  (← j.getArr?).toList.foldrM (fun j nx => nodeOf nx j) .nil
end

/-- The option `transformError`. -/
def transformOf (j : Json) : Except String (String → Vars → Vars × TR String) := do
  let rules ← (← j.getObj?).toList.mapM fun (x, r) => do
    let u ← setOf r
    let res : TR String :=
      match r.getObjVal? "val", r.getObjVal? "throw" with
      | .ok (.str v), _ => .val v
      | _, .ok (.str y) => .throw y
      | _, _ => .wait
    return (x, u, res)
  return fun x env => match rules.lookup x with | some (u, r) => (u env, r) | none => (env, .val x)

/-! ## Operations -/

abbrev Pg := Page Vars String String

/-- The reset functions that the program received, in this order. -/
def seen (p : Pg) : List Nat :=
  (p.st.log.filterMap fun | .onerror _ _ _ _ r _ => some r | .shown _ _ a _ => some a.2 | _ => none).eraseDups

/-- The bound for the steps of a flush. -/
def fuel : Nat := 1000

/-- A flush that has to end, or to end with an exception. -/
def flushed (cfg : Cfg Vars String) (sync : Bool) (p : Pg) : Except String Pg :=
  let r := p.flush cfg sync fuel
  if r.2 || p.threw r.1 then .ok r.1 else throw "the flush does not end"

/-- An <op>. -/
def opOf (cfg : Cfg Vars String) (p : Pg) (j : Json) : Except String Pg := do
  match j with
  | .arr #[.str "write", a] => return p.step cfg (.write (← setsOf a))
  | .arr #[.str "flush"] => flushed cfg true p
  | .arr #[.str "micro"] => flushed cfg false p
  | .arr #[.str "settle", k, .str how, .str v] =>
    match p.waiting[← k.getNat?]? with
    | some t => return p.step cfg (.settle t.n (if how = "ok" then .ok v else .error v))
    | none => throw "no such thenable"
  | .arr #[.str "reset", k] =>
    match (seen p)[← k.getNat?]? with
    | some r => return p.step cfg (.reset r)
    | none => throw "no such reset function"
  | .arr #[.str "fork", a] => return p.step cfg (.fork (← setsOf a))
  | .arr #[.str "commit", i] => return p.step cfg (.commit (← i.getNat?))
  | .arr #[.str "discard", i] => return p.step cfg (.discard (← i.getNat?))
  | .arr #[.str "unmount"] => return p.step cfg .unmount
  | _ => throw s!"operation {j.compress}"

/-! ## Output -/

/-- The number of a reset function for the program. -/
def resetNo (sn : List Nat) (r : Nat) : Json := toJson (sn.idxOf r)

/-- The nodes of a document. -/
partial def domJson (sn : List Nat) (l : List (DN String String)) : Json :=
  .arr <| l.toArray.map fun
    | .lit _ s => .str s
    | .val _ v => .str v
    | .err _ a => Json.mkObj [("err", .str a.1), ("reset", resetNo sn a.2)]
    | .elem i t k => Json.mkObj [("id", toJson i), ("tag", .str t), ("kids", domJson sn k)]

/-- An observable event. -/
def evJson (sn : List Nat) : Ev String String → Option Json
  | .ran _ v _ => some (.arr #[.str "ran", .str v])
  | .td _ v => some (.arr #[.str "cleanup", .str v])
  | .trans _ x => some (.arr #[.str "transform", .str x])
  | .onerror _ _ h v r d => some (.arr #[.str "onerror", .str h, .str v, resetNo sn r, domJson sn d])
  | .escaped y => some (.arr #[.str "threw", .str y])
  | _ => none

/-- What happened since `k` events, and the document. -/
def snap (sn : List Nat) (k : Nat) (p : Pg) : Json :=
  Json.mkObj [("log", .arr ((p.st.log.drop k).filterMap (evJson sn)).toArray), ("dom", domJson sn p.root.dom),
    ("queued", toJson p.st.queue.length), ("pending", toJson p.waiting.length)]

/-- The subcommand. -/
def command : SvelteCore.Command where
  name := "pkg-16-special-elements-12"
  summary := "boundary tasks of svelte:boundary: onerror, failed, transformError, timing, forks"
  run j := do
    let t ← nodesOf (← j.getObjVal? "template")
    let env ← j.getObjValAs? (List String) "env"
    let tf ← match j.getObjVal? "transform" with
      | .ok t => transformOf t
      | .error _ => pure noTransform
    let cfg : Cfg Vars String := ⟨tf, "TypeError"⟩
    let ops ← (← j.getObjVal? "ops").getArr?
    let p0 : Pg := mount env t
    let ps ← ops.toList.foldlM (fun (l : List Pg) o => do
      let p ← opOf cfg (l.headD p0) o
      return p :: l) [p0]
    let sn := seen (ps.headD p0)
    let go := ps.reverse.foldl (fun (q : Nat × List Json) p => (p.st.log.length, snap sn q.1 p :: q.2)) (0, [])
    return Json.mkObj [("steps", .arr go.2.reverse.toArray)]

end SvelteAsync.Pkg16SpecialElements12.Exe
