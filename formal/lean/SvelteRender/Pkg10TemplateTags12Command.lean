/-
  Annex D.6 (SvelteRender), package 10-template-tags-12: the subcommand `declaration-tags` of `svelte-model`
  (sec-annex-d-core-executable): the HTML of a component with declaration tags and const tags, and the runs of their
  initializers, on the client and on the server.

  Input: an object, or an array of objects, `{"fragment": [Node], "state": [[name, expression], ...], "legacy": bool,
  "dev": bool, "clicks": [n, ...]}`: the template; the state variables of the instance script with their initial
  values; the mode; and the clicks after the mount, each the position of a button of the document.

  `node` translates text, expression tags, regular elements, buttons with an `onclick` handler that only assigns, const
  tags, declaration tags, if blocks and each blocks without key; it refuses everything else. `log('l', e)` as the
  initializer, or as the argument of its rune, gives the declarator the label `l`.

  Output: `client`, for the mount and for each click `{"html", "log"}`, or `{"error": name}`, which ends the steps; and
  `server`, the same for the server output.
-/
import SvelteRender.Pkg10TemplateTags12
import SvelteRender.Pkg09ControlFlow06Command
import SvelteStatic.EsCodesCommand

namespace SvelteRender.Pkg10TemplateTags12.Cmd

open Lean SvelteCore SvelteRender.Tiny
open SvelteRender.Pkg09ControlFlow06 (Val Pat toText)

set_option autoImplicit false

/-- Parse an expression (sec-annex-d-render-tiny). -/
def expr (s : String) : Except String TE := match parseExpr s with
  | some e => .ok e
  | none => .error s!"unsupported expression: {s}"

/-- The tokens of a text; `;` is the identifier token `;`. -/
def toks (s : String) : Except String (List Tok) := do
  let ps ← (s.splitOn ";").mapM fun p => match tokenize (p.length + 1) p.toList with
    | some t => .ok t
    | none => .error s!"unsupported: {s}"
  pure (List.flatten (ps.intersperse [Tok.ident ";"]))

/-- Write `$derived.by(() => e)` as `$derived(e)`: both declare a derived of `e` (sec-derived). -/
def noBy : List Tok → List Tok
  | .ident "$derived" :: .punct "." :: .ident "by" :: .punct "(" :: .punct "(" :: .punct ")" :: .punct "=>" :: ts =>
    .ident "$derived" :: .punct "(" :: noBy ts
  | t :: ts => t :: noBy ts
  | [] => []

/-- The label of an initializer `log('l', e)`. -/
def labelled : TE → Option String × TE
  | .call (.var "log") [.lit (.str l), e] => (some l, e)
  | e => (none, e)

/-- The declarator of a pattern with an initializer (sec-evaluatedeclarationtag step 1). -/
def dclOf (p : Pat) (e : TE) : Dcl :=
  let mk (k : Kind) (e : TE) : Dcl := ⟨k, (labelled e).1, p, (labelled e).2⟩
  match e with
  | .call (.var "$state") [e] | .call (.mem (.var "$state") "raw" false) [e] => mk .state e
  | .call (.var "$state") [] | .call (.mem (.var "$state") "raw" false) [] => mk .state (.lit .undef)
  | .call (.var "$derived") [e] => mk .derived e
  | e => mk .plain e

/-- The declarators of a declaration, up to its end (sec-declaration-tag-syntax). -/
def dcls (fuel : Nat) : Nat → List Tok → Except String (List Dcl)
  | 0, _ => .error "unsupported declaration"
  | n + 1, ts => match Pkg09ControlFlow06.pPat fuel ts with
    | some (p, ts) => do
      let d := match p with
        | .dflt p e => dclOf p e
        | p => ⟨.plain, none, p, .lit .undef⟩
      match ts with
      | [] | [.ident ";"] => pure [d]
      | .punct "," :: ts => pure (d :: (← dcls fuel n ts))
      | _ => .error "unsupported declaration"
    | none => .error "unsupported declaration"

/-- The declarators of a declaration tag. -/
def declaration (s : String) : Except String (List Dcl) := do
  match noBy (← toks s) with
  | .ident "let" :: ts | .ident "const" :: ts => dcls (fuelOf s) (ts.length + 1) ts
  | _ => .error s!"unsupported declaration: {s}"

/-- The assignments of a handler `() => { x = e; y = e; }`. -/
def assigns (fuel : Nat) : Nat → List Tok → Except String (List (String × TE))
  | 0, _ => .error "unsupported handler"
  | _ + 1, [] | _ + 1, [.punct "}"] => .ok []
  | n + 1, .ident x :: .punct "=" :: ts => match pExpr fuel ts with
    | some (e, ts) => do
      let ts := match ts with | .ident ";" :: r => r | r => r
      pure ((x, e) :: (← assigns fuel n ts))
    | none => .error "unsupported handler"
  | _ + 1, _ => .error "unsupported handler"

/-- The assignments of the attribute `onclick`. -/
def handler (s : String) : Except String (List (String × TE)) := do
  match ← toks s with
  | .punct "(" :: .punct ")" :: .punct "=>" :: .punct "{" :: r => assigns (fuelOf s) (r.length + 1) r
  | _ => .error s!"unsupported handler: {s}"

mutual
/-- Translate a node of the abstract syntax. -/
def node : Nat → Node → Except String (List Nd)
  | 0, _ => .error "the template is too deep"
  | n + 1, nd => match nd with
    | .text t => .ok [.text (.lit (.str t.data))]
    | .comment _ => .ok []
    | .expressionTag t => do pure [.text (← expr t.expr.text)]
    | .constTag t => do
      let some p := Pkg09ControlFlow06.parsePat t.pattern.text | throw s!"unsupported pattern: {t.pattern.text}"
      let e ← expr t.init.text
      pure [.tag (.const (labelled e).1 p (labelled e).2)]
    | .declarationTag t => do pure [.tag (.decl (← declaration t.declaration.text))]
    | .element e => match e.form, e.name, e.attributes, e.children with
      | .regular, "button", [.attribute a], [.text t] => match a.name, a.value.singleExpression? with
        | "onclick", some js => do pure [.btn t.data (← handler js.text)]
        | n, _ => .error s!"unsupported attribute: {n}"
      | .regular, x, [], kids => do pure [.el x (← nodes n kids)]
      | _, x, _, _ => .error s!"unsupported element: {x}"
    | .ifBlock b => branches n b.branches b.alternate
    | .eachBlock b => do
      let some c := b.context | throw "unsupported each block"
      let some p := Pkg09ControlFlow06.parsePat c.text | throw s!"unsupported pattern: {c.text}"
      if b.key.isSome || b.fallback.isSome then throw "unsupported each block"
      pure [.each (← expr b.expression.text) p (b.index.map (·.name)) (← nodes n b.body)]
    | _ => .error "unsupported node"
/-- Translate the nodes of a fragment. -/
def nodes : Nat → List Node → Except String (List Nd)
  | 0, _ => .error "the template is too deep"
  | _ + 1, [] => .ok []
  | n + 1, nd :: ns => do pure ((← node n nd) ++ (← nodes n ns))
/-- Translate an if block: `{:else if}` is an if block in the else fragment (sec-if-block-syntax). -/
def branches : Nat → List IfBranch → Option (List Node) → Except String (List Nd)
  | 0, _, _ => .error "the template is too deep"
  | _ + 1, [], none => .ok []
  | n + 1, [], some alt => nodes n alt
  | n + 1, ⟨test, body, _⟩ :: bs, alt => do
    pure [.ifb (← expr test.text) (← nodes n body) (← branches n bs alt)]
end

/-- The input of `declaration-tags`. -/
structure Input where
  fragment : Fragment
  state : List (String × String) := []
  legacy : Bool := false
  dev : Bool := false
  clicks : List Nat := []
deriving FromJson

/-- The state variables of the instance script, in order. -/
def script : List (String × String) → Vals → Except String Vals
  | [], σ => .ok σ
  | (x, s) :: r, σ => do
    match (runP (look (get 1 []) (scriptScope σ)) (exprP (← expr s)) (start σ)).1 with
    | .ok v => script r (σ ++ [(x, v.1)])
    | .error _ => .error s!"unsupported initial value: {s}"

/-- An exception as text: the name of an error object. -/
def errOf : Val → String
  | .err n => n
  | v => toText v

/-- What a step shows: the HTML, and the labels of the initializers that ran. -/
def shows (ns : List Nd) (old : Nat) : Except Val In × Store → Json
  | (.ok (.frag _ xs), s) => Json.mkObj [("html", Json.str (htmlL ns xs)), ("log", toJson ((s.log.drop old).filterMap (·.2)))]
  | (.ok _, _) => Json.null
  | (.error e, _) => Json.mkObj [("error", Json.str (errOf e))]

/-- The steps after the mount: `click` for each number of `ks`. -/
def steps (C : Cfg) (ns : List Nd) (env : Scope) : List Nat → In → Store → List Json
  | [], _, _ => []
  | k :: ks, x, s =>
    let r := click C ns env k x s
    shows ns s.log.length r :: (match r with
      | (.ok x, s) => steps C ns env ks x s
      | _ => [])

/-- How deep derived values can nest. -/
def depth : Nat := 200

/-- Mount the component (`upF`), then click the buttons (`click`); and the server output. -/
def runOne (j : Json) : Except String Json := do
  let inp : Input ← fromJson? j
  let ns ← nodes 400 inp.fragment
  let σ ← script inp.state []
  let C : Cfg := ⟨inp.legacy, inp.dev, depth⟩
  let r := upF C ns (scriptScope σ) none (start σ)
  let later := match r with
    | (.ok x, s) => steps C ns (scriptScope σ) inp.clicks x s
    | _ => []
  let srv := upF ⟨inp.legacy, true, depth⟩ ns (scriptScope σ) none (start σ)
  pure (Json.mkObj [("client", Json.arr (shows ns 0 r :: later).toArray), ("server", shows ns 0 srv)])

/-- The subcommand `declaration-tags`. (sec-annex-d-core-executable) -/
def command : SvelteCore.Command where
  name := "declaration-tags"
  summary := "the HTML and the runs of initializers of a component with declaration tags and const tags " ++
    "(input: {fragment, state, legacy, dev, clicks}, or an array of them)"
  run := SvelteStatic.Es.runEach runOne

end SvelteRender.Pkg10TemplateTags12.Cmd
