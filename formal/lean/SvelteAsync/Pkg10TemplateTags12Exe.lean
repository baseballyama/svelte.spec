/-
  Annex D.9 (SvelteAsync), package 10-template-tags-12: the subcommand `declaration-tags-async` of `svelte-model`, which
  runs the machine of `Pkg10TemplateTags12.lean` (`step`, `drain`) on fragments whose values are strings.

  Input: `{decls, src, inputs}`. A declarator is `["plain", e]` or `["derived", e]`; an expression is a string (a literal),
  `["sig", i]`, `["var", x]`, `["ctx", key]` (`getContext(key)`, with `-` for `undefined`), `["await", e]` (`await load(e)`)
  or `["+", e, ...]` (the concatenation, from left to right). An input is `{"create": {key: value}}` (an instance with these
  contexts), `{"settle": [q, v]}`, `{"write": [i, v]}` or `{"destroy": i}`. After each input, everything that can go on goes
  on. Output, for each input: the calls of `load` and `getContext`; and for every instance its texts if it has initialized
  all its bindings and no derived of it is suspended, `"pending"` if not, or null if it is destroyed.
-/
import SvelteCore.Command
import SvelteAsync.Pkg10TemplateTags12

namespace SvelteAsync.Pkg10TemplateTags12.Cmd
open Lean (Json)

/-- The expressions of the input. -/
inductive Ex where
  | lit (s : String)
  | sig (i : Nat)
  | var (x : Nat)
  | ctx (key : Nat)
  | await (e : Ex)
  | cat (a b : Ex)

/-- The code that evaluates an expression and continues with its value. -/
def Ex.code : Ex → (String → Ini String) → Ini String
  | .lit s, k => k s
  | .sig i, k => .sig i k
  | .var x, k => .var x k
  | .ctx key, k => .ctx key fun r => k (r.getD "-")
  | .await e, k => e.code fun q => .await q k
  | .cat a b, k => a.code fun u => b.code fun v => k (u ++ v)

def Ex.ofJson : Nat → Json → Except String Ex
  | 0, _ => throw "too deep"
  | n + 1, j => match j with
    | .str s => return .lit s
    | .arr #[.str "sig", i] => return .sig (← i.getNat?)
    | .arr #[.str "var", i] => return .var (← i.getNat?)
    | .arr #[.str "ctx", i] => return .ctx (← i.getNat?)
    | .arr #[.str "await", e] => return .await (← ofJson n e)
    | .arr a => match a.toList with
      | .str "+" :: e :: es => do
        let e ← ofJson n e
        let es ← es.mapM (ofJson n)
        return es.foldl .cat e
      | _ => throw s!"invalid expression {j.compress}"
    | _ => throw s!"invalid expression {j.compress}"

def declOf : Json → Except String (Decl String)
  | .arr #[.str "plain", e] => return .plain ((← Ex.ofJson 50 e).code .ret)
  | .arr #[.str "derived", e] => return .derived ((← Ex.ofJson 50 e).code .ret)
  | j => throw s!"invalid declarator {j.compress}"

def evOf (ds : List (Decl String)) (j : Json) : Except String (Ev String) := do
  match j.getObjVal? "create", j.getObjVal? "settle", j.getObjVal? "write", j.getObjVal? "destroy" with
  | .ok m, _, _, _ => return .create ds fun k => ((m.getObjVal? (toString k)).bind (·.getStr?)).toOption
  | _, .ok (.arr #[q, v]), _, _ => return .settle (← q.getStr?) (← v.getStr?)
  | _, _, .ok (.arr #[i, v]), _ => return .write (← i.getNat?) (← v.getStr?)
  | _, _, _, .ok i => return .destroy (← i.getNat?)
  | _, _, _, _ => throw s!"invalid input {j.compress}"

/-- What user code can observe of an entry of the log. -/
def entJ : Who × Act String → Option Json
  | (_, .ctx key r) => some (.str s!"ctx {key} {r.getD "-"}")
  | (_, .start q) => some (.str s!"load {q}")
  | _ => none

/-- Whether a derived of the instance `i` has no result yet. -/
def busy (w : W String) (i : Nat) : Bool := (List.range w.nd).any fun j => match w.ders j with
  | some D => D.inst == i && !(D.stage matches .done _)
  | none => false

def instJ (w : W String) (i : Nat) : Json := match w.insts i with
  | none => .null
  | some I =>
    if !I.alive then .null
    else if I.binds.length == I.decls.length && !busy w i then .arr (I.dom.map .str).toArray
    else match I.cur with
      | .fail _ => .str "error"
      | _ => .str "pending"

def runProg (j : Json) : Except String Json := do
  let src ← (← (j.getObjValD "src").getArr?).mapM (·.getStr?)
  let ds ← (← (j.getObjValD "decls").getArr?).toList.mapM declOf
  let evs ← (← (j.getObjValD "inputs").getArr?).toList.mapM (evOf ds)
  let (_, out) := evs.foldl (fun (p : W String × List Json) e =>
    let w := drain 400 (step p.1 e)
    (w, p.2 ++ [Json.mkObj [("log", .arr ((w.log.drop p.1.log.length).filterMap entJ).toArray),
      ("insts", .arr ((List.range w.ni).map (instJ w)).toArray), ("quiet", .bool w.next.isNone)]]))
    (init (fun i => src.getD i ""), [])
  return .arr out.toArray

def runMany : Json → Except String Json
  | .arr xs => return .arr (← xs.mapM runProg)
  | j => runProg j

/-- The commands of the package. -/
def commands : List SvelteCore.Command :=
  [{ name := "declaration-tags-async",
     summary := "declaration tags whose initializers contain await: their evaluations, contexts and texts (sec-annex-d-async)",
     run := runMany }]

end SvelteAsync.Pkg10TemplateTags12.Cmd
