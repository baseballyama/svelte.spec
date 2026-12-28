/-
  Annex D.12 (SvelteElements), package "00-front-20": the subcommand `pkg-00-front-20` of `svelte-model`
  (sec-annex-d-core-executable): from the source text of a component to what it does at run time
  (conformance.profile.legacy).

  Input: that of `compile-verdict` without Svelte modules, with the numbers of the buttons that are
  clicked: {namedReferences, namedReferencesTwo, items: [{note, selfClosing, facts, clicks}]}.
  Output: for each item {accepted, code?, codes, mode, ready, run}: the outcome of `Source.compile`,
  the mode of the component, whether the input of mode determination is complete (`Ready`), and `run`,
  null when `program` answers none, otherwise one phase {ok, texts, tags, logs} for `mount` and one for
  each click: the values of the expression tags and of the tags of `svelte:element` in document order,
  and the values that `$: console.log(e)` logged. It runs `program`, `Cfg.mount` and `Cfg.step`, on which
  the theorems are stated.
-/
import SvelteElements.Pkg00Front12Command
import SvelteElements.Pkg00Front20
import SvelteLegacy.Pkg91AnnexBLegacy05Command

namespace SvelteElements.Pkg00Front20

open Lean (Json toJson)
open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Es
open SvelteElements.Pkg00Front12 (Source Outcome sourceFor readFacts verdict)
open SvelteSyntax (NamedRefs)
open SvelteSyntax.Pkg00Front04 (NoteItem nodesOf)
open SvelteLegacy.Pkg91AnnexBLegacy04

/-- The source that an item describes, as in `compile-verdict`. -/
def readSource (refs : NamedRefs) (j : Json) : Except String Source := do
  let n : NoteItem ← Lean.fromJson? (← j.getObjVal? "note")
  let facts ← match j.getObjVal? "facts" with
    | .ok .null | .error _ => throw "no facts"
    | .ok v => readFacts v
  let slash : List Nat ← fieldD j "selfClosing" []
  let input := SvelteSyntax.stringToCps n.item.source
  let S := SvelteStatic.sourceOf input
  if let some msg := n.item.externals.findSome? (SvelteSyntax.entryError S) then throw msg
  return sourceFor input n.item.ts refs n.item.parser.parser n.item.parserTs.parser
    (SvelteSyntax.tableExt S n.item.externals) (SvelteSyntax.tableExt S (n.item.externalsTs.getD n.item.externals))
    (nodesOf n.typed) slash.contains facts

/-- The values of the expression tags (`false`) and of the tags of `svelte:element` (`true`) of a DOM in
    document order. -/
def shown : Tpl → Dom → List (Bool × Option SvelteLegacy.Pkg91AnnexBLegacy05.Val)
  | .text _ nx, .leaf l nd => (false, l.v) :: shown nx nd
  | .elem _ nx, .leaf l nd => (true, l.v) :: shown nx nd
  | .button _ nx, .btn nd => shown nx nd
  | .select _ _ b nx, .sel bd nd => shown b bd ++ shown nx nd
  | .each _ _ b nx, .each _ its nd => its.flatMap (fun x => shown b x.2) ++ shown nx nd
  | _, _ => []

/-- One phase of the output: the state `m` after the first `n0` runs of reactive statements. -/
def phase (g : Cfg) (n0 : Nat) (m : MState) : Json :=
  let vals (tag : Bool) := ((shown g.c.tpl m.dom).filter (·.1 == tag)).map fun x => (x.2.getD .undef).text
  Json.mkObj [("ok", toJson m.ok), ("texts", toJson (vals false)), ("tags", toJson (vals true)),
    ("logs", Json.arr ((m.rs.trace.drop n0).filterMap fun (r, env) => match g.c.stmts[r.id]? with
      | some (.log e) => some ((g.eval ⟨env, m.heap⟩ [] e).1.getD .undef).json
      | _ => none).toArray)]

/-- The phases of a program: `mount` and a click on each of the buttons `clicks`. -/
def phases (g : Cfg) (clicks : List Nat) : List Json :=
  (clicks.foldl (fun (acc : MState × List Json) i =>
    let m := g.step acc.1 (.click i)
    (m, acc.2 ++ [phase g acc.1.rs.trace.length m])) (g.mount, [phase g 0 g.mount])).2

/-- The output for one item. -/
def runItem (refs : NamedRefs) (j : Json) : Except String Json := do
  let s ← readSource refs j
  let clicks : List Nat ← fieldD j "clicks" []
  let o ← verdict s
  let some c := s.component | throw "the grammar does not match the source text"
  let mode := (s.facts.u.ctx c).mode
  return Json.mkObj ([("accepted", toJson (o == .accepted)), ("codes", toJson s.codes),
    ("mode", if mode == .legacy then "legacy" else "runes"),
    ("ready", toJson (SvelteStatic.Pkg01SourceText01.modeInputOk s.facts.u.groups s.facts.u.syntax s.facts.u.static c)),
    ("run", match program s with
      | some g => Json.arr (phases g clicks).toArray
      | none => Json.null)] ++
    match o with
    | .rejected k => [("code", toJson k)]
    | .accepted => [])

/-- The subcommand `pkg-00-front-20`. -/
def command : SvelteCore.Command where
  name := "pkg-00-front-20"
  summary := "from the source text of a legacy component to its run (conformance.profile.legacy; " ++
    "input {namedReferences, namedReferencesTwo, items: [{note, selfClosing, facts, clicks}]})"
  run j := do
    let one : Option (List (String × Nat)) ← fieldD j "namedReferences" none
    let two : Option (List (String × Nat × Nat)) ← fieldD j "namedReferencesTwo" none
    let refs := SvelteSyntax.refsOf one two
    let items : Array Json ← Lean.fromJson? (← j.getObjVal? "items")
    return Json.arr (items.map fun i => match runItem refs i with
      | .ok o => o
      | .error e => Json.mkObj [("error", toJson e)])

end SvelteElements.Pkg00Front20
