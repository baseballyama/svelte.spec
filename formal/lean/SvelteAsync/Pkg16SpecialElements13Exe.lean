/-
  Annex D.9 (SvelteAsync): the subcommand `pkg-16-special-elements-13` of `svelte-model`
  (sec-annex-d-core-executable): `Pg.step` and `Pg.flush` of `SvelteAsync/Pkg16SpecialElements13.lean`, with
  Strings as values and exceptions, and a list of Strings as state: the variables of the program, 0 to 4, and the places 5 to 8 in which
  its functions keep reset functions, by their numbers.

  Input (JSON): { "template", "env", "transform"?, as for `pkg-16-special-elements-12` with an <onerror> that has a name only;
  "bodies": { name: [<instruction>, ...] }: the functions that `onerror` can be; "tears"?: { label: [<instruction>, ...] }: what the
  teardown function of the effect with this label does; "server"?: [[k, String], ...]: hydrate, where the server rendered the failed snippet
  of the k-th boundary, in tree order, with the value given, k ascending; "ops": [<op>, ...] }.
  * An <instruction> is ["save", i]: keep the reset function that `onerror` received in place i; ["set", [[i, String], ...]];
    ["reset", i, "catch" | "pass"]: call the reset function in place i, if there is one, and catch what it throws, or not; ["unmount"]; or
    ["throw", String]. In a teardown function there are only "set" and "reset" with "catch".
  * An <op> is ["write", [[i, String], ...]], ["flush"], ["micro"], ["settle", k, "ok" | "error", String], ["unmount"], or ["reset", k]:
    the k-th reset function that the program received.

  Output: { "steps": [{ "log": [...], "dom": [...], "queued": n, "pending": n, "resets": n }, ...] }. The log has the events of
  `pkg-16-special-elements-12`, and ["call", k, "returned" | "warned" | "threw", String] for a call of a reset function;
  a fifth item `true` says that a teardown function made the call and that it created content.
-/
import SvelteAsync.Pkg16SpecialElements13
import SvelteAsync.Pkg16SpecialElements12Exe

namespace SvelteAsync.Pkg16SpecialElements13.Exe

open Lean (Json toJson)
open Pkg16SpecialElements12 (T F St Args Ev Cfg noTransform)
open Pkg16SpecialElements12.Exe (Vars var setsOf nodesOf transformOf domJson evJson)

abbrev Page := Pg Vars String String

/-- An instruction of a function. -/
inductive Ins where
  | save (i : Nat)
  | set (u : Vars → Vars)
  | reset (i : Nat) (pass : Bool)
  | unmount
  | throw (y : String)

/-- An <instruction>. -/
def insOf (j : Json) : Except String Ins := do
  match j with
  | .arr #[.str "save", i] => return .save (← i.getNat?)
  | .arr #[.str "set", a] => return .set (← setsOf a)
  | .arr #[.str "reset", i, .str how] => return .reset (← i.getNat?) (how == "pass")
  | .arr #[.str "unmount"] => return .unmount
  | .arr #[.str "throw", .str y] => return .throw y
  | _ => throw s!"instruction {j.compress}"

/-- The body of a function that received reset function `r`; `a` says whether it can unmount and throw. -/
def bodyOf {α : Type} (a : Option α) (r : Nat) : List Ins → Prog α Vars String
  | [] => .ret
  | .save i :: l => .get fun env => .set (env.set i (toString r)) (bodyOf a r l)
  | .set u :: l => .get fun env => .set (u env) (bodyOf a r l)
  | .reset i pass :: l => .get fun env =>
    match (var i env).toNat? with
    | none => bodyOf a r l
    | some n => .reset n fun e =>
      match pass, e, a with
      | true, some y, some a => .throw a y
      | _, _, _ => bodyOf a r l
  | .unmount :: l => match a with | some a => .unmount a (bodyOf (some a) r l) | none => bodyOf none r l
  | .throw y :: l => match a with | some a => .throw a y | none => bodyOf none r l

/-- The functions of an object, by their names. -/
def bodies (j : Json) (key : String) : Except String (List (String × List Ins)) :=
  match j.getObjVal? key with
  | .ok o => do (← o.getObj?).toList.mapM fun (n, l) => do return (n, ← (← l.getArr?).toList.mapM insOf)
  | .error _ => return []

/-- The bound for the numbers of teardown functions and of steps of a flush. -/
def fuel : Nat := 1000

/-- Where the server rendered a failed snippet: the numbers of the boundaries that hydration gives to them. -/
def server (env : Vars) (t : T Vars String String) (l : List (Nat × String)) : Nat → Option String :=
  let known := l.foldl (fun (known : List (Nat × String)) q =>
    match (hydrate (known.lookup ·) env t).pg.root.bids[q.1]? with
    | some b => known ++ [(b, q.2)]
    | none => known) []
  (known.lookup ·)

/-- The reset functions that the program received, in this order. -/
def seen (first : List Nat) (P : Page) : List Nat :=
  (first ++ P.pg.st.log.filterMap fun | .onerror _ _ _ _ r _ => some r | .shown _ _ a _ => some a.2 | _ => none).eraseDups

/-- An <op>. -/
def opOf (cfg : Prg Vars String String) (first : List Nat) (P : Page) (j : Json) : Except String Page := do
  let step (s : Stp Vars String) : Page := (P.step cfg s).drain cfg fuel
  let flushed (sync : Bool) : Except String Page :=
    let r := P.flush cfg sync fuel
    if r.2 || P.threw r.1 then .ok r.1 else throw "the flush does not end"
  match j with
  | .arr #[.str "write", a] => return step (.base (.write (← setsOf a)))
  | .arr #[.str "flush"] => flushed true
  | .arr #[.str "micro"] => flushed false
  | .arr #[.str "settle", k, .str how, .str v] =>
    match P.pg.waiting[← k.getNat?]? with
    | some t => return step (.settle t.n (if how = "ok" then .ok v else .error v))
    | none => throw "no such thenable"
  | .arr #[.str "reset", k] =>
    match (seen first P)[← k.getNat?]? with
    | some r => return step (.call r)
    | none => throw "no such reset function"
  | .arr #[.str "unmount"] => return step (.base .unmount)
  | _ => throw s!"operation {j.compress}"

/-- What a call of a reset function is for the program. -/
def callJson (sn : List Nat) (c : Call String) : Json :=
  let k := toJson (sn.idxOf c.r)
  match c.out with
  | .ignored => .arr #[.str "call", k, .str "returned", .str ""]
  | .created none => .arr #[.str "call", k, .str "returned", .str "", .bool c.td]
  | .warned => .arr #[.str "call", k, .str "warned", .str ""]
  | .threw => .arr #[.str "call", k, .str "threw", .str "svelte_boundary_reset_onerror"]
  | .created (some y) => .arr #[.str "call", k, .str "threw", .str y]

/-- What happened from `P` to `Q`, and the document. -/
def snap (sn : List Nat) (P Q : Option Page) (R : Page) : Json :=
  let k := (P.map (·.pg.st.log.length)).getD 0
  let calls := (R.calls.drop ((Q.map (·.calls.length)).getD 0)).mergeSort fun a b => a.pos < b.pos || a.pos == b.pos && (a.td || !b.td)
  -- the exception that left the call of a reset function is part of the call
  let own := calls.filterMap fun c => match c.out with | .created (some _) => some (c.pos - 1) | _ => none
  let log := R.pg.st.log.toArray
  let items := (List.range (log.size + 1 - k)).flatMap fun i =>
    ((calls.filter fun c => c.pos == k + i).map (callJson sn)) ++
      (if own.contains (k + i) then [] else ((log[k + i]?).bind (evJson sn)).toList)
  Json.mkObj [("log", .arr items.toArray), ("dom", domJson sn R.pg.root.dom), ("queued", toJson (R.pg.st.queue.length + R.hyds.length)),
    ("pending", toJson R.pg.waiting.length)]

/-- The subcommand. -/
def command : SvelteCore.Command where
  name := "pkg-16-special-elements-13"
  summary := "the reset function of svelte:boundary: second calls, calls in onerror and in teardown functions, hydrated failed boundaries"
  run j := do
    let t ← nodesOf (← j.getObjVal? "template")
    let env ← j.getObjValAs? (List String) "env"
    let tf ← match j.getObjVal? "transform" with
      | .ok t => transformOf t
      | .error _ => pure noTransform
    let fns ← bodies j "bodies"
    let tears ← bodies j "tears"
    let cfg : Prg Vars String String :=
      { tf := tf, te := "TypeError", re := "svelte_boundary_reset_onerror",
        body := fun h _ r => bodyOf (some ()) r ((fns.lookup h).getD []),
        tear := fun v => bodyOf none 0 ((tears.lookup ((v.splitOn ":").headD "")).getD []) }
    let ops ← (← j.getObjVal? "ops").getArr?
    let P0 ← match j.getObjVal? "server" with
      | .ok l => do
        let l ← (← l.getArr?).toList.mapM fun a => do return ((← (← a.getArrVal? 0).getNat?), (← (← a.getArrVal? 1).getStr?))
        pure (hydrate (server env t l) env t)
      | .error _ => pure (mount env t)
    let first := P0.hyds.map (·.2.2)
    let Ps ← ops.toList.foldlM (fun (l : List Page) o => do
      let P ← opOf cfg first (l.headD P0) o
      return P :: l) [P0]
    let sn := seen first (Ps.headD P0)
    let go := Ps.reverse.foldl (fun (q : Option Page × List Json) P =>
      (some P, (snap sn q.1 q.1 P).setObjVal! "resets" (toJson (seen first P).length) :: q.2)) (none, [])
    return Json.mkObj [("steps", .arr go.2.reverse.toArray)]

end SvelteAsync.Pkg16SpecialElements13.Exe
