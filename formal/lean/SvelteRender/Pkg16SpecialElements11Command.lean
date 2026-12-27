/-
  Annex D.6 (SvelteRender): the subcommand `boundary` of `svelte-model` (sec-annex-d-core-executable):
  `run` and `srvL` of `SvelteRender/Pkg16SpecialElements11.lean`, with Strings as values and exceptions.

  Input (JSON): { "template": [<node>, ...], "env": [String, ...], "ops": [<op>, ...], "async"?: bool,
  "server"?: bool, "transform"?: String | null }.
  * A <node> is ["lit", String], ["err"], ["text", <fn>], ["wait"], ["el", tag, <fn> | null, [<node>, ...]],
    ["if", <fn>, [<node>, ...], [<node>, ...]], ["comp", [[kind, <fn>], ...], [<node>, ...]] with the kinds derived,
    run, pre, effect and later, ["snip", name, [<node>, ...]], or
    ["bnd", { "onerror"?, "failed"?, "pending"?: <property> }, [<snip>, ...], [<node>, ...]].
  * A <fn> is { "label": String, "reads": [["s", i] | ["d", n], ...], "boom"?: [k, String, x] | [x], "is"?: String }: it
    reads the signals in order, throws x if the k-th value is that String (or after the reads), and returns
    "label:v0,v1,...", or, with "is", "1" or "" (whether the last value is that String).
  * A <property> is "null", "falsy", "junk", { "fn": name } or [i, String, <property>, <property>]: whether source i has
    that value.
  * An <op> is ["set", [String, ...]], ["click", k] or ["timer", k]: the k-th element with an event handler, or the
    k-th callback of a timer, in tree order.

  Output: { "steps": [{ "out": String, "x": String | null, "log": [String, ...], "events": [String, ...], "dom": [...] }, ...] }
  after the mount and after each operation; with "server", { "nodes": [...] } or { "threw": String }.
-/
import SvelteRender.Pkg16SpecialElements11

namespace SvelteRender.Pkg16SpecialElements11.Cmd

open Lean (Json toJson fromJson?)

instance : Vals String := ⟨"", inferInstance⟩

/-! ## Input -/

/-- A signal. -/
def sigOf : Json → Except String Sig
  | .arr #[.str "s", n] => return .src (← n.getNat?)
  | .arr #[.str "d", n] => return .der (← n.getNat?)
  | j => throw s!"signal {j.compress}"

/-- When a function throws: at the k-th value, or after the reads. -/
inductive Boom where
  | never
  | at (k : Nat) (v x : String)
  | always (x : String)

/-- The function that an <fn> describes. -/
def fnGo (label : String) (boom : Boom) (is : Option String) : List Sig → Nat → List String → Ex String String
  | [], _, vs =>
    match boom, is with
    | .always x, _ => .throw x
    | _, some t => .ret (if vs.getLast? = some t then "1" else "")
    | _, none => .ret (label ++ ":" ++ ",".intercalate vs)
  | g :: gs, k, vs => .read g fun v =>
    match boom with
    | .at i w x => if i = k ∧ v = w then .throw x else fnGo label boom is gs (k + 1) (vs ++ [v])
    | _ => fnGo label boom is gs (k + 1) (vs ++ [v])

/-- An <fn>. -/
def fnOf (j : Json) : Except String (Ex String String) := do
  let label ← j.getObjValAs? String "label"
  let reads ← (← j.getObjValAs? (List Json) "reads").mapM sigOf
  let boom ← match j.getObjVal? "boom" with
    | .ok (.arr #[k, .str v, .str x]) => pure (Boom.at (← k.getNat?) v x)
    | .ok (.arr #[.str x]) => pure (Boom.always x)
    | .ok .null | .error _ => pure Boom.never
    | .ok b => throw s!"boom {b.compress}"
  let is := (j.getObjValAs? String "is").toOption
  return fnGo label boom is reads 0 []

/-- A <property>. -/
partial def propOf : Json → Except String (Env String → PV)
  | .str "null" => return fun _ => .nullish
  | .str "falsy" => return fun _ => .falsy
  | .str "junk" => return fun _ => .junk
  | .arr #[i, .str v, a, b] => do
    let i ← i.getNat?
    let a ← propOf a
    let b ← propOf b
    return fun env => if env i = v then a env else b env
  | j => do
    let n ← j.getObjValAs? String "fn"
    return fun _ => .fn n

/-- A statement of a script. -/
def declOf : Json → Except String (Decl String String)
  | .arr #[.str k, f] => do
    let e ← fnOf f
    match k with
    | "derived" => return .derived e
    | "run" => return .run e
    | "pre" => return .pre e
    | "effect" => return .effect e
    | "later" => return .later e
    | _ => throw s!"statement {k}"
  | j => throw s!"statement {j.compress}"

/-- A <node>. -/
partial def nodeOf (j : Json) : Except String (Tm String String) := do
  let list (j : Json) : Except String (List (Tm String String)) := do (← j.getArr?).toList.mapM nodeOf
  match j with
  | .arr #[.str "lit", .str s] => return .lit s
  | .arr #[.str "err"] => return .err
  | .arr #[.str "wait"] => return .wait
  | .arr #[.str "text", f] => return .text (← fnOf f)
  | .arr #[.str "el", .str t, .null, cs] => return .elem t none (← list cs)
  | .arr #[.str "el", .str t, f, cs] => return .elem t (some (← fnOf f)) (← list cs)
  | .arr #[.str "if", f, a, b] => return .ife (← fnOf f) (← list a) (← list b)
  | .arr #[.str "comp", ds, cs] => return .comp (← (← ds.getArr?).toList.mapM declOf) (← list cs)
  | .arr #[.str "snip", .str n, cs] => return .snip n (← list cs)
  | .arr #[.str "bnd", as, o, cs] => do
    let attr (n : String) : Except String (Option (Env String → PV)) :=
      match as.getObjVal? n with
      | .ok p => some <$> propOf p
      | .error _ => pure none
    return .bnd ⟨← attr "onerror", ← attr "failed", ← attr "pending"⟩ (← list o) (← list cs)
  | j => throw s!"node {j.compress}"

/-- The values of the sources. -/
def envOf (j : Json) : Except String (Env String) := do
  let l : List String ← fromJson? j
  return fun i => l.getD i ""

mutual
/-- The code outside the rendering process that an instance has, in tree order: event handlers and callbacks. -/
def codesN : Inst String String → List Code
  | .elem id _ on ks => (if on.isSome then [.node id] else []) ++ codesL ks
  | .ife _ _ _ _ _ _ ks => codesL ks
  | .comp its ks => its.filterMap (fun | .later id _ => some (.timer id) | _ => none) ++ codesL ks
  | .bnd _ _ _ main alt => codesL main ++ codesL alt
  | _ => []
def codesL : List (Inst String String) → List Code
  | [] => []
  | i :: is => codesN i ++ codesL is
end

/-- An <op>, on a page. -/
def opOf (p : Page String String) : Json → Except String (Op String)
  | .arr #[.str "set", e] => return .set (← envOf e)
  | .arr #[.str "click", k] => do
    let k ← k.getNat?
    match ((codesL p.kids).filter fun | .node _ => true | _ => false)[k]? with
    | some c => return .code c
    | none => throw s!"no handler {k}"
  | .arr #[.str "timer", k] => do
    let k ← k.getNat?
    match ((codesL p.kids).filter fun | .timer _ => true | _ => false)[k]? with
    | some c => return .code c
    | none => throw s!"no timer {k}"
  | j => throw s!"operation {j.compress}"

/-! ## Output -/

/-- What user code logs. -/
def logOf : Ev String String → Option String
  | .ran v => some s!"ran {v}"
  | .onerror _ f x => some s!"{f} {x}"
  | _ => none

/-- The other events, for a reader. -/
def eventOf : Ev String String → Option String
  | .threw k x bs => some s!"threw {(repr k).pretty} {x} {bs.map (·.id)}"
  | .unhandled x bs => some s!"unhandled {x} {bs.map (·.id)}"
  | .took b x => some s!"took {b} {x}"
  | .pend b => some s!"pending {b}"
  | _ => none

partial def dnJson : DN → Json
  | .text _ s => .str s
  | .elem id t ks => Json.mkObj [("id", id), ("tag", t), ("kids", .arr (ks.map dnJson).toArray)]

partial def snJson : SN → Json
  | .text s => .str s
  | .elem t ks => Json.mkObj [("tag", t), ("kids", .arr (ks.map snJson).toArray)]

def outJson : Out String → Json × Json
  | .ok => ("ok", .null)
  | .mountThrew x => ("mount", x)
  | .flushThrew x => ("flush", x)
  | .reported x => ("reported", x)
  | .stuck => ("stuck", .null)

/-- A page after an operation; `seen` events were there before. -/
def pageJson (seen : Nat) (p : Page String String) : Json :=
  let o := (p.outs.head?.map outJson).getD (.null, .null)
  let l := p.st.log.drop seen
  Json.mkObj [("out", o.1), ("x", o.2), ("log", toJson (l.filterMap logOf)), ("events", toJson (l.filterMap eventOf)),
    ("dom", .arr ((domL id id p.kids).map dnJson).toArray)]

/-- The output for one input. -/
def exec (j : Json) : Except String Json := do
  let ts ← (← j.getObjValAs? (List Json) "template").mapM nodeOf
  let env ← envOf (← j.getObjVal? "env")
  let flag (k : String) := (j.getObjValAs? Bool k).toOption.getD false
  let cfg : Cfg String String := ⟨flag "async", (· ≠ ""), "TypeError"⟩
  let cs := lowerL ts
  if flag "server" then
    let tf := (j.getObjValAs? String "transform").toOption.map fun t => fun x => t ++ x
    match srvL cfg env id id tf cs [] none with
    | .ok l => return Json.mkObj [("nodes", .arr (l.map snJson).toArray)]
    | .error x => return Json.mkObj [("threw", x)]
  let mut p := mount cfg env 100 cs
  let mut out := #[pageJson 0 p]
  for o in (← j.getObjValAs? (List Json) "ops") do
    let seen := p.st.log.length
    if p.over then throw "the run has ended"
    p := p.step cfg 100 (← opOf p o)
    out := out.push (pageJson seen p)
  return Json.mkObj [("steps", .arr out)]

/-- The subcommand `boundary`. -/
def command : SvelteCore.Command where
  name := "boundary"
  summary := "<svelte:boundary>: content, properties and which boundary takes an exception, on the client and the server " ++
    "(input: {template, env, ops, async?, server?, transform?} or a list of them)"
  run j := match j with
    | .arr xs => do return .arr (← xs.mapM exec)
    | _ => exec j

end SvelteRender.Pkg16SpecialElements11.Cmd
