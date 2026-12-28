/-
  Annex D.7 (SvelteSSR), work package 00-front-26: the command `whole-errors` of `svelte-model`
  (conformance.runtime.client, conformance.profile.hydration).

  Input: { "app": app, "ops": [op, ...] } in the JSON form that Lean derives from `AppY` and `OpE`. Output:
  * "server": { "html": HTML } or { "threw": value } if `render` throws;
  * "client" and "hydrate": for `mount` (or `hydrate` on the output of `render`) and then each operation the side effects ("log"),
    the HTML of the target ("html"), and "halt" if the operation ended with an exception that no boundary handled ({ "threw": value })
    or at the bound ("depth"); there is no "hydrate" if `render` throws;
-/
import SvelteSSR.Pkg00Front22Command
import SvelteSSR.Pkg00Front26

namespace SvelteSSR.Pkg00Front26.Cmd

open Lean SvelteSSR SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front11.Cmd SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front19.Cmd SvelteSSR.Pkg00Front22

deriving instance FromJson for Yx

/-- The field `fuel` can be left out. -/
instance : FromJson AppY where
  fromJson? j := do pure ⟨← j.getObjValAs? _ "props", ← j.getObjValAs? _ "script", ← j.getObjValAs? _ "body",
    (j.getObjValAs? Nat "fuel").toOption.getD 0⟩

deriving instance FromJson for OpE

/-- The outcome of an operation. -/
def halt : Option Halt → List (String × Json)
  | none => []
  | some (.threw v) => [("halt", Json.mkObj [("threw", val v)])]
  | some .depth => [("halt", .str "depth")]

/-- The steps of a run. -/
def steps (t : List (List Ev × List (DNode Unit) × Option Halt)) : Json :=
  .arr (t.map fun s => Json.mkObj ([("log", Json.arr (s.1.map SvelteSSR.Pkg00Front11.Cmd.ev).toArray), ("html", .str (String.ofList (serList (stripList s.2.1))))]
    ++ halt s.2.2)).toArray

/-- A component from the state after `mount` or `hydrate`. -/
def play (w : W) (ops : List OpE) : Json :=
  let r := runE ops w
  steps ((visible w.evs, w.dom, w.halt) :: if w.halt.isSome then [] else r.2)

/-- The number of the warnings of calls of `reset()` that do nothing (svelte-boundary.reset). -/
def noops : List OpE → W → Nat
  | [], _ => 0
  | o :: os, w =>
    let w1 := o.run { w with evs := [] }
    (w1.evs.filter fun | .log none l _ => l = noopL | _ => false).length + noops os w1

/-- A variable in the check: the number of boundaries around its declaration if it is a derived that can throw, and whether it is a
    reset function. -/
structure Var where
  risk : Option Nat := none
  rst : Bool := false
deriving Inhabited

mutual
/-- The variables of an expression, and whether it has a `throw` of its own. -/
def vars : Exp → List Nat × Bool
  | .lit _ => ([], false)
  | .var i => ([i], false)
  | .add a b | .cat a b | .eq a b => ((vars a).1 ++ (vars b).1, (vars a).2 || (vars b).2)
  | .cond c a b => ((vars c).1 ++ (vars a).1 ++ (vars b).1, (vars c).2 || (vars a).2 || (vars b).2)
  | .un .throw e => ((vars e).1, true)
  | .un _ e => vars e
end

/-- Whether an expression can throw. -/
def can (r : List Var) (e : Exp) : Bool := (vars e).2 || (vars e).1.any fun i => ((r[i]?).getD {}).risk.isSome

/-- Whether no derived that can throw is read in a boundary that is not around its declaration, and no reset function is read. The
    machine gives an exception to the boundary around the reader, and the reference to the one around the declaration
    (svelte-boundary.catch.update-outside-derived). -/
def okE (r : List Var) (d : Nat) (e : Exp) : Bool := (vars e).1.all fun i => match r[i]? with
  | some x => !x.rst && x.risk.all (d ≤ ·)
  | none => true

/-- `okE` for a function; `h`: it is a handler, which can call a reset function but not throw. -/
def okF (r : List Var) (d : Nat) (h : Bool) (fn : List Act) : Bool := fn.all fun
  | .log _ e => okE r d e && !(h && can r e)
  | .set x e => okE r d e && !(h && can r e) && (h || !((r[x]?).getD {}).rst)

/-- `okE` for a script, with the scope after it. -/
def okS (d : Nat) : List Var → List Stmt → Bool × List Var
  | r, [] => (true, r)
  | r, s :: ss =>
    let (b, r') := match s with
      | .state e => (okE r d e, r ++ [{}])
      | .derived e => (okE r d e, r ++ [{ risk := if can r e then some d else none }])
      | .log _ e => (okE r d e, r)
      | .eff _ _ fn _ => (okF r d false fn, r)
    let q := okS d r' ss
    (b && q.1, q.2)

mutual
/-- `okE` for a node in `d` boundaries; `args`: some argument of a snippet can throw. -/
partial def okN (args : Bool) (r : List Var) (d : Nat) : Yx → Bool
  | .text e | .html _ e => okE r d e
  | .el _ as click hooks kids => as.all (fun a => (atExps a).all (okE r d)) && click.all (fun h => okF r d true h.fn) &&
      hooks.all (fun h => okF r d false h.fn) && okL args r d kids
  | .dyn _ e as click hooks kids =>
    let r' := r ++ [{}]
    okE r d e && as.all (fun a => (atExps a).all (okE r' d)) && click.all (fun h => okF r' d true h.fn) &&
      hooks.all (fun h => okF r' d false h.fn) && okL args r' d kids
  | .ifb e a b => okE r d e && okL args r d a && okL args r d b
  | .each _ e body | .key e body => okE r d e && okL args (r ++ [{}]) d body
  | .const e rest => okE r d e && okL args (r ++ [{ risk := if can r e then some d else none }]) d rest
  | .snippet n body rest | .srec n body rest =>
    okL args (r ++ List.replicate n { risk := if args then some (d + 1) else none }) (d + 1) body && okL args r d rest
  | .render _ es => es.all (okE r d)
  | .comp props script body =>
    let q := okS d (r ++ props.map fun p => { risk := if can r p.1 then some d else none }) script
    props.all (fun p => okE r d p.1) && q.1 && okL args q.2 d body
  | .await e pend tn ct _ => okE r d e && okL args r d pend && okL args (r ++ [{}]) d tn && okL args (r ++ [{}]) d ct
  | .boundary kids on _ failed _ pending =>
    okL args r (d + 1) kids && okF (r ++ [{}]) d false (on.getD []) && okL args (r ++ [{}, { rst := true }]) (d + 1) failed && okL args r (d + 1) pending

/-- `okN` for a list. -/
partial def okL (args : Bool) (r : List Var) (d : Nat) (ns : List Yx) : Bool := ns.all (okN args r d)
end

/-- Run a component. -/
def run (j : Json) : Except String Json := do
  let a ← j.getObjVal? "app"
  let p ← fromJson? (α := AppY) a
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List OpE)
  let thr := (a.compress.splitOn "throw").length > 1
  let r := okS 0 (p.props.map fun _ => {}) p.script
  unless r.1 && okL thr r.2 0 p.body do
    throw "not covered: a derived that throws is read in another boundary, a handler throws, or an effect calls reset()"
  let M := SvelteSSR.Cmd.modelMarkers
  let c := play (mountE false thr p) ops
  if (runE ops (mountE false thr p)).1.miss then throw "not covered: a user effect writes what an await block depends on"
  match renderE M thr p with
  | .error v => pure <| Json.mkObj [("server", Json.mkObj [("threw", val v)]), ("client", c), ("noops", noops ops (mountE false thr p))]
  | .ok body =>
    unless decide (Pkg00Front22.ReadBack M (p.lower true thr)) do throw "not covered: the HTML parser changes the server output"
    match hydrateE M thr p (parseHtml body) (SvelteSSR.Pkg00Front23.splitHeads (M.opening .head) (parseHtml (SvelteSSR.Pkg00Front22.renderHead M (p.lower true thr).lower))) with
    | none => throw "hydration does not match the server output"
    | some h =>
      if (runE ops h).1.miss then throw "not covered: a user effect writes what an await block depends on"
      pure <| Json.mkObj
        [("server", Json.mkObj [("html", .str (String.ofList (serList (stripList (parseHtml (L := Unit) body)))))]),
         ("client", c), ("noops", noops ops (mountE false thr p)), ("hydrate", play h ops), ("hydrateNoops", noops ops h)]

/-- The command. -/
def command : SvelteCore.Command :=
  ⟨"whole-errors", "a whole component with await blocks, expressions that throw and error boundaries: mount, hydration, promises and microtasks", run⟩

end SvelteSSR.Pkg00Front26.Cmd
