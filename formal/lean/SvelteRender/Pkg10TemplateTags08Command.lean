/-
  Annex D.6 (SvelteRender), package 10-template-tags-08: the subcommand `snippet-values` of `svelte-model`
  (sec-annex-d-core-executable): the DOM, the effects, the exceptions and the server output of components
  that work with snippets as values.

  Input: an object, or an array of objects, `{"components": [Comp, ...], "dev": bool, "clicks": [n, ...]}`. The
  first component is mounted. Each is `{"name", "component", "syntax", "static", "options", "reactive",
  "values"}`: its name, its abstract syntax and the answers of the JavaScript oracles as for `check`; the
  positions of the names that declaration tags declare with a rune (`nonReactive`); and the values of the
  names that the script imports from modules, as expressions.

  `compOf` translates the scripts: declarations with `$state`, `$derived`, `$props` or without a rune, `export
  let`, export specifiers, function declarations, assignments, and reactive statements `$: x = e`. It
  refuses everything else.

  Output: `server`, the HTML of the server output; and `steps`: for the mount and for each click `html`,
  `ids` and `log` as for `snippet-instances`. An exception gives `{"error": string, "code": bool}`, where
  `code` says that the string is a runtime error code, and ends the steps.
-/
import SvelteRender.Pkg10TemplateTags08Program

namespace SvelteRender.Pkg10TemplateTags08.Cmd

open Lean (Json FromJson toJson fromJson?)
open SvelteCore SvelteRender.Tiny SvelteRender.Pkg10TemplateTags06
open SvelteRender.Pkg10TemplateTags06.Cmd (ops elements assignments htmlL evText)

set_option autoImplicit false

/-- A component of the input. -/
structure CompInput where
  name : String
  component : Component
  «syntax» : SvelteCore.SyntaxTable
  «static» : SvelteStatic.StaticTable
  options : SvelteStatic.CheckOptions := {}
  reactive : List Span := []
  values : List (String × String) := []
deriving FromJson

/-- The input of `snippet-values`. -/
structure Input where
  components : List CompInput
  dev : Bool := true
  clicks : List Nat := []
deriving FromJson

/-- What the instance script contributes to a component. -/
structure Parts where
  props : List (String × TP) := []
  decls : List (Nd TV) := []
  exports : List (String × String) := []

/-- Two parts, one after the other. -/
def Parts.append (a b : Parts) : Parts := ⟨a.props ++ b.props, a.decls ++ b.decls, a.exports ++ b.exports⟩

/-- A declarator of the instance script. -/
def declarator (c : Cfg) (exported : Bool) (d : Declarator) : Except String Parts := do
  let some p := parsePattern d.pattern.text | throw s!"unsupported pattern: {d.pattern.text}"
  let e ← match d.init with
    | some js => (parse js.text).map some
    | none => pure none
  match p, e with
  | .obj kvs, some (.call (.var "$props") []) => pure { props := kvs }
  | .id x, e =>
    if exported then pure { props := [(x, match e with | some e => .dflt (.id x) e | none => .id x)] }
    else match e with
      | some (.call (.var "$state") es) => pure { decls := [.state x (evalS c (es.headD (.lit .undef)))] }
      | some (.call (.var "$derived") [e]) => pure { decls := [.const x (evalS c e)] }
      | some e => pure { decls := [.state x (evalS c e)] }
      | none => pure { decls := [.state x (.ret .undef)] }
  | _, _ => throw s!"unsupported declaration: {d.pattern.text}"

/-- An assignment `x = e`: the later nodes see the new value. -/
def assigned (c : Cfg) (s : String) : Except String (String × Rd TV TV) := do
  match tokens (if s.endsWith ";" then (s.dropEnd 1).toString else s) with
  | some (.ident x :: .punct "=" :: r) => match parseToks (fuelOf s) r with
    | some (e, []) => pure (x, evalS c e)
    | _ => throw s!"unsupported statement: {s}"
  | _ => throw s!"unsupported statement: {s}"

/-- A statement of the instance script. -/
def item (c : Cfg) (values : List (String × String)) : TopLevelItem → Except String Parts
  | .variableDecl _ ds exported _ => do
    pure ((← ds.mapM (declarator c exported)).foldl Parts.append {})
  | .functionDecl x _ _ false _ => pure { decls := [.const x.name (.ret (.intr ("function " ++ x.name)))] }
  | .classDecl x false _ => pure { decls := [.const x.name (.ret (.intr ("class " ++ x.name)))] }
  | .importDecl source specs _ _ =>
    if source.endsWith ".svelte" then pure {}
    else do
      let names := specs.filterMap fun | .named _ x _ => some x.name | _ => none
      let ds ← (names.filter fun x => x != "attempt" && x != "probe").mapM fun x => match values.lookup x with
        | some v => do pure (Nd.const x (evalS c (← parse v)))
        | none => throw s!"the import {x} has no value"
      pure { decls := ds }
  | .exportNamed specs none _ => pure { exports := specs.map fun s => (s.exported, s.localName) }
  | .labeled "$" body _ => do let (x, e) ← assigned c body.text; pure { decls := [.const x e] }
  | .statement code => do let (x, e) ← assigned c code.text; pure { decls := [.const x e] }
  | _ => throw "unsupported statement"

/-- A component of the model. -/
def compOf (c : Cfg) (i : CompInput) : Except String Comp := do
  let x := SvelteStatic.mkCtx i.«syntax».toJsSyntax i.«static».toJsStatic i.options i.component
  if (SvelteStatic.moduleScript i.component).isSome then throw "unsupported module script"
  let ps := (← x.instItems.mapM (item c i.values)).foldl Parts.append {}
  pure ⟨i.name, ps.props, ps.decls, ps.exports, i.component.fragment, Static.answer x (i.reactive.contains ·)⟩

/-- An exception. -/
def errJson : Err TV → Json
  | .js (.obj [("code", .str c)]) => Json.mkObj [("error", Json.str c), ("code", true)]
  | .js e => Json.mkObj [("error", Json.str (if e == implDefined then "implementation-defined" else toStr e)), ("code", false)]
  | .model s => Json.mkObj [("error", Json.str s!"model: {s}"), ("code", false)]

/-- What a step shows. -/
def shows (x : In TV) (st : St TV) (old : Nat) : Json := Json.mkObj [("html", Json.str (htmlL (view x))),
  ("ids", toJson ((elements x).map (·.1))), ("log", toJson ((st.log.drop old).map evText))]

/-- Mount the first component (`mF`, `settle`); for each click assign (`St.write`), flush (`uF`) and settle;
    and the server output (`sF`). -/
def runOne (j : Json) : Except String Json := do
  let inp : Input ← fromJson? j
  let client : Cfg := ⟨.client, inp.dev⟩
  let server : Cfg := ⟨.server, inp.dev⟩
  let comps ← inp.components.mapM (compOf client)
  let scomps ← inp.components.mapM (compOf server)
  let h ← initial client comps
  let hs ← initial server scomps
  let env := baseEnv comps
  let ns := root comps
  let specs := comps.map (·.exports)
  let fuel := 2000
  let out := match sF ops fuel env ns hs with
    | .ok (o, _) => Json.str (htmlL o)
    | .error e => errJson e
  let first := match mF ops fuel env ns { h with next := 0, log := [] } with
    | .ok (x, st) => settle specs fuel ns 20 [] x st
    | .error e => .error e
  match first with
  | .error e => return Json.mkObj [("server", out), ("steps", Json.arr #[errJson e])]
  | .ok (x0, st0, b0) =>
    let mut x := x0
    let mut st := st0
    let mut b := b0
    let mut steps := #[shows x st 0]
    for n in inp.clicks do
      let some (_, _, env, acts) := ((elements x).filter (·.2.1 == "button"))[n]? | throw s!"there is no button {n}"
      let ws ← assignments env acts st.cells
      let next := match uF ops fuel ns x (st.write ws) with
        | .ok (x, st) => settle specs fuel ns 20 b x st
        | .error e => .error e
      match next with
      | .ok (x', st', b') =>
        steps := steps.push (shows x' st' st.log.length)
        x := x'
        st := st'
        b := b'
      | .error e =>
        steps := steps.push (errJson e)
        break
    return Json.mkObj [("server", out), ("steps", Json.arr steps)]

/-- The subcommand `snippet-values`. (sec-annex-d-core-executable) -/
def command : SvelteCore.Command where
  name := "snippet-values"
  summary := "the DOM, effects, exceptions and server output of components that use snippets as values " ++
    "(input: {components, dev, clicks}, or an array of them)"
  run := SvelteStatic.Es.runEach runOne

end SvelteRender.Pkg10TemplateTags08.Cmd
