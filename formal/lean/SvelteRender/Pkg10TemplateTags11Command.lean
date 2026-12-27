/-
  Annex D.6 (SvelteRender), package 10-template-tags-11: the subcommand `const-tags` of `svelte-model`
  (sec-annex-d-core-executable): the DOM of a component with const tags, and the runs of their initializers, on the
  client after assignments and on the server.

  Input: an object, or an array of objects, `{"fragment": [Node], "state": [[name, expression], ...],
  "components": {name: [snippet, ...]}, "legacy": bool, "dev": bool, "steps": [[[name, expression], ...], ...]}`:
  the template; the state variables with their initial values; for each component, the snippets that its template
  renders, in order; the mode; and for each step the assignments, each evaluated after the ones before it.

  `node` translates text, expression tags, regular elements without attributes, if blocks, each blocks without a key,
  const tags, component elements, boundaries, and the snippet blocks of the last two; it refuses everything else. An
  initializer `log('l', e)` is the initializer `e` of a const tag with the label `l`.

  Output: `client`, a list with `{"html", "log"}` for the mount (`upF`) and for each step (`write`, `upF`), and
  `server`, the same for the server. `log` has the labels of the initializers that ran, in order. A step that throws
  has `error` instead of `html` and is the last one. A value that the specification leaves open
  (const.forward-reference-runes.lazy) is shown as `%unspecified%`.

  If the template is one boundary whose content has declaration tags, its instances are those of `upB`. The declarators
  are `p = $state(e)`, `p = $derived(e)` and `p = e`, with a pattern `p`; the declarators of a tag are items in their order.

  `transformError`: the server renders with this option. A label is logged when the initializer runs, also when it then
  throws in the pattern; so a labelled initializer must not throw itself.
-/
import SvelteRender.Pkg10TemplateTags11Decl
import SvelteRender.Pkg09ControlFlow06Command
import SvelteStatic.EsCodesCommand

namespace SvelteRender.Pkg10TemplateTags11.Cmd

open Lean SvelteCore SvelteRender.Tiny
open SvelteRender.Pkg09ControlFlow06 (Val Pat parsePat toText)

set_option autoImplicit false

/-- Parse an expression (sec-annex-d-render-tiny). -/
def expr (s : String) : Except String TE := match parseExpr s with
  | some e => .ok e
  | none => .error s!"unsupported expression: {s}"

/-- Parse a binding pattern. -/
def pattern (s : String) : Except String Pat := match parsePat s with
  | some p => .ok p
  | none => .error s!"unsupported pattern: {s}"

/-- The const tag with the pattern `p` and the initializer `i`. -/
def tagOf (p i : String) : Except String Tag := do
  let p ← pattern p
  match ← expr i with
  | .call (.var "log") [.lit (.str l), e] => pure ⟨some l, p, e⟩
  | e => pure ⟨none, p, e⟩

mutual
/-- Translate a node of the abstract syntax; `comps` are the snippets that each component renders. -/
def node (comps : List (String × List String)) : Nat → Node → Except String (List Nd)
  | 0, _ => .error "the template is too deep"
  | n + 1, nd => match nd with
    | .text t => .ok [.text (.lit (.str t.data))]
    | .comment _ => .ok []
    | .expressionTag t => do pure [.text (← expr t.expr.text)]
    | .constTag t => do pure [.const (← tagOf t.pattern.text t.init.text)]
    | .element e => do
      if !e.attributes.isEmpty then .error s!"unsupported attributes of {e.name}"
      match e.form with
      | .regular => pure [.el e.name (← frag comps n e.children)]
      | .component => match comps.lookup e.name with
        | some uses => pure [.comp uses (← frag comps n e.children)]
        | none => .error s!"unknown component: {e.name}"
      | .special .boundary => pure [.boundary (← frag comps n e.children)]
      | _ => .error s!"unsupported element: {e.name}"
    | .ifBlock b => branches comps n b.branches b.alternate
    | .eachBlock b => do
      match b.context, b.key, b.fallback with
      | some c, none, none =>
        pure [.each (← expr b.expression.text) (← pattern c.text) (b.index.map (·.name)) (← frag comps n b.body)]
      | _, _, _ => .error "unsupported each block"
    | .snippetBlock b => do
      if b.parameters.text.trimAscii.isEmpty then pure [.snippet b.name.name (← frag comps n b.body)]
      else .error s!"unsupported parameters: {b.parameters.text}"
    | _ => .error "unsupported node"
/-- Translate a fragment. -/
def frag (comps : List (String × List String)) : Nat → List Node → Except String (List Nd)
  | 0, _ => .error "the template is too deep"
  | _ + 1, [] => .ok []
  | n + 1, nd :: ns => do pure ((← node comps n nd) ++ (← frag comps n ns))
/-- Translate an if block: `{:else if}` is an if block in the else fragment (sec-if-block-syntax). -/
def branches (comps : List (String × List String)) : Nat → List IfBranch → Option (List Node) →
    Except String (List Nd)
  | 0, _, _ => .error "the template is too deep"
  | _ + 1, [], none => .ok []
  | n + 1, [], some alt => frag comps n alt
  | n + 1, ⟨test, body, _⟩ :: bs, alt => do
    pure [.ifb (← expr test.text) (← frag comps n body) (← branches comps n bs alt)]
end

/-- The input of `const-tags`. -/
structure Input where
  fragment : Fragment
  state : List (String × String) := []
  components : Json := Json.mkObj []
  legacy : Bool := false
  dev : Bool := false
  transformError : Bool := false
  steps : List (List (String × String)) := []
deriving FromJson

/-- An exception as text: the name of an error object. -/
def errOf : Val → String
  | .err n => n
  | v => toText v

/-- The scope of the state variables: number `n` is the one with this position. -/
def rootEnv (names : List String) : Scope := names.zipIdx.map fun e => (e.1, .sig e.2)

/-- The initial values of the state variables, each evaluated in the scope of the earlier ones. -/
def initial (C : Cfg) (env : Scope) : List (String × String) → List Val → Except String (List Val)
  | [], σ => .ok σ
  | (_, e) :: r, σ => do
    match (evalS C env (← expr e) (start σ)).1 with
    | .ok v => initial C env r (σ ++ [v])
    | .error v => .error (errOf v)

/-- The assignments of a step, in order (`write`). -/
def assign (C : Cfg) (names : List String) (env : Scope) : List (String × String) → Store → Except String Store
  | [], s => .ok s
  | (x, e) :: r, s => do
    match names.findIdx? (· == x), (evalS C env (← expr e) s).1 with
    | some n, .ok v => assign C names env r (write C n v s)
    | none, _ => .error s!"{x} is not a state variable"
    | _, .error v => .error (errOf v)

/-- What a step shows: `old` is the length of the log before it. -/
def shows (r : Res In) (old : Nat) : Json :=
  let log := ("log", toJson ((r.2.log.drop old).filterMap (·.2)))
  match r.1 with
  | .ok i => Json.mkObj [("html", Json.str (view i)), log]
  | .error e => Json.mkObj [("error", Json.str (errOf e)), log]

/-- The steps after the mount, up to the first one that throws. -/
def steps (C : Cfg) (ns : List Nd) (names : List String) (env : Scope) : List (List (String × String)) →
    Res In → Except String (List Json)
  | [], _ => .ok []
  | as :: r, (.ok i, s) => do
    let s ← assign C names env as s
    let res := upF C ns env (some i) s
    pure (shows res s.log.length :: (← steps C ns names env r res))
  | _, (.error _, _) => .ok []

/-- Translate a declarator `p = e`, where `=` is the first one after a pattern; `k` is the number of its first state
    variable. -/
def declarator (k : Nat) (text : String) : Except String Item :=
  let parts := text.splitOn " = "
  match (List.range parts.length).findSome? fun i =>
      if i = 0 then none else (parsePat (" = ".intercalate (parts.take i))).map fun p => (p, " = ".intercalate (parts.drop i)) with
  | some (p, e) => do
    let arg (rune : String) := ((e.drop (rune.length + 1)).dropEnd 1).toString
    if e.startsWith "$state(" then pure (.state ⟨none, p, ← expr (arg "$state")⟩ k)
    else if e.startsWith "$derived(" then pure (.tag ⟨none, p, ← expr (arg "$derived")⟩)
    else pure (.value ⟨none, p, ← expr e⟩)
  | none => .error s!"unsupported declaration: {text}"

/-- Translate a declaration tag; `k` is the number of its first state variable. The result has the next number. -/
def declaration (k : Nat) (text : String) : Except String (List Item × Nat) := do
  let text := if text.startsWith "const " then text.drop 6 else if text.startsWith "let " then text.drop 4 else text.drop 0
  (declarators text.toString).foldlM (fun (l, k) t => do
    let it ← declarator k t
    pure (l ++ [it], k + it.nums.length)) ([], k)
where
  /-- Split at the commas outside brackets and strings. -/
  declarators (s : String) : List String :=
    let r := s.toList.foldl (fun (st : List String × String × Nat × Option Char) c =>
      let (l, cur, depth, quote) := st
      match quote with
      | some q => (l, cur.push c, depth, if c == q then none else some q)
      | none =>
        if c == ',' && depth == 0 then (l ++ [cur], "", 0, none)
        else (l, cur.push c, if "([{".contains c then depth + 1 else if ")]}".contains c then depth - 1 else depth,
          if c == '\'' || c == '"' then some c else none)) ([], "", 0, none)
    (r.1 ++ [r.2.1]).map fun t => t.trimAscii.toString

/-- The const tags and declaration tags of the content of a boundary, and its number of state variables. -/
def itemsOf : Nat → List Node → Except String (List Item × Nat)
  | k, [] => .ok ([], k)
  | k, .declarationTag t :: ns => do
    let (its, k) ← declaration k t.declaration.text
    let (r, k') ← itemsOf k ns
    pure (its ++ r, k')
  | k, .constTag t :: ns => do
    let (r, k') ← itemsOf k ns
    pure (.tag (← tagOf t.pattern.text t.init.text) :: r, k')
  | k, _ :: ns => itemsOf k ns

/-- What a step of a boundary shows. -/
def showsB (r : Res BIn) (old : Nat) : Json :=
  shows (r.1.map (fun i => .text (viewB i)), r.2) old

/-- `steps` for a boundary with declaration tags. -/
def stepsB (C : Cfg) (items : List Item) (kids : List Nd) (names : List String) (env : Scope) :
    List (List (String × String)) → Res BIn → Except String (List Json)
  | [], _ => .ok []
  | as :: r, (.ok i, s) => do
    let s ← assign C names env as s
    let res := upB C items kids env (some i) s
    pure (showsB res s.log.length :: (← stepsB C items kids names env r res))
  | _, (.error _, _) => .ok []

/-- Whether a node is a declaration tag. -/
def isDecl : Node → Bool
  | .declarationTag _ => true
  | _ => false

/-- The content of the boundary, if the template is a boundary with declaration tags. -/
def declBoundary : Fragment → Option (List Node)
  | [.element e] => match e.form with
    | .special .boundary => if e.children.any isDecl then some e.children else none
    | _ => none
  | _ => none

/-- Run one input. -/
def runOne (j : Json) : Except String Json := do
  let inp : Input ← fromJson? j
  let comps ← (← inp.components.getObj?).toList.mapM fun (k, v) => do
    pure (k, ← (fromJson? v : Except String (List String)))
  let names := inp.state.map (·.1)
  let env := rootEnv names
  let cfg (server : Bool) : Cfg := ⟨server, inp.dev, inp.legacy, fun _ => .str "%unspecified%", fun _ _ => none, inp.transformError⟩
  let σ ← initial (cfg false) env inp.state []
  if let some content := declBoundary inp.fragment then
    let (items, n) ← itemsOf σ.length content
    let kids ← frag comps 400 (content.filter fun nd => !isDecl nd)
    let s := start (σ ++ List.replicate (n - σ.length) .undef)
    let mounted := upB (cfg false) items kids env none s
    let client := showsB mounted 0 :: (← stepsB (cfg false) items kids names env inp.steps mounted)
    return Json.mkObj [("client", Json.arr client.toArray), ("server", showsB (upB (cfg true) items kids env none s) 0)]
  let ns ← frag comps 400 inp.fragment
  let mounted := upF (cfg false) ns env none (start σ)
  let client := shows mounted 0 :: (← steps (cfg false) ns names env inp.steps mounted)
  return Json.mkObj [("client", Json.arr client.toArray), ("server", shows (upF (cfg true) ns env none (start σ)) 0)]

/-- The subcommand `const-tags`. (sec-annex-d-core-executable) -/
def command : SvelteCore.Command where
  name := "const-tags"
  summary := "the DOM of a component with const tags and the runs of their initializers, on the client and on the " ++
    "server (input: {fragment, state, components, legacy, dev, steps}, or an array of them)"
  run := SvelteStatic.Es.runEach runOne

end SvelteRender.Pkg10TemplateTags11.Cmd
