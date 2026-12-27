/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-12: the subcommand `slot-lets` of `svelte-model`
  (sec-annex-d-core-executable): the document and the server output of components with `let:` directives,
  `$$slots`, and slots filled by snippets.

  Input: an object, or an array of objects, `{"comps": [Component, ...], "clicks": [n, ...]}`. A component is
  `{"runes": false, "props": [name, ...], "state": [[name, expression], ...], "fragment": [Node, ...],
  "uses": [[name, number], ...]}`: the names of its props, the state variables of its script with their
  initial values (expressions of the tiny language), its template, and the numbers of the components that its
  component names denote. The component 0 is the root. Each click is the position of a button in the document
  at that time.

  `frag` translates a template: text, expression tags, regular elements, slot elements, `svelte:fragment`,
  components, `svelte:component this={Name}`, `svelte:self`, if blocks, unkeyed each blocks, snippet blocks at
  the top of a template or as children of a component element, render tags whose callee is a name, text
  attributes, attributes that are one expression, spread attributes, `let:` directives with any pattern without
  computed keys, whose default values do not read names of the other directives of the element, and click handlers
  that only assign. Comments are dropped,
  as without `preserveComments`. It refuses everything else.

  Output: `server`, the HTML of the server output, or `{"error": string}`; and `steps`: for the mount and for
  each click the HTML of the document, or `{"error": string}`, which ends the steps.
-/
import SvelteRender.Pkg91AnnexBLegacy12
import SvelteRender.Pkg10TemplateTags06Command

namespace SvelteRender.Pkg91AnnexBLegacy12.Cmd

open Lean SvelteCore SvelteRender.Tiny
open Pkg10TemplateTags06 (Rd)
open Pkg10TemplateTags06.Cmd (rdText rdOf handler identOf assignments errText isOptional)

/-- The own properties of an array: its elements by index, and `length`. -/
def arrEntries (xs : List TV) : List (String × TV) :=
  (List.range xs.length).zip xs |>.map (fun (i, v) => (toString i, v)) |>.append [("length", .num xs.length)]

/-- The values of the tiny language as values of the model. -/
def ops : Ops TV where
  toOps := Pkg10TemplateTags06.Cmd.ops
  ofText := .str
  entries v := match v with | .obj kvs => kvs | .arr xs => arrEntries xs | _ => []
  obj := .obj
  isUndef v := match v with | .undef => true | _ => false
  iter v := match v with | .arr xs => some xs | .str s => some (strChars s) | _ => none
  arr := .arr
  yes := .bool true
  typeError := .str "TypeError: cannot destructure"
  invalidDefault := .str "invalid_default_snippet"

/-- `ops` satisfies the hypothesis of the theorems. -/
theorem ops_lawful : ops.Lawful := ⟨fun _ => rfl, rfl, rfl, fun _ => rfl⟩

/-! ## Patterns -/

/-- The names in the tokens of an expression that was parsed: those of `ts` before `rest`. -/
def idents (ts rest : List Tok) : List String :=
  (ts.take (ts.length - rest.length)).filterMap fun | .ident x => some x | _ => none

/-- The default value after a part of a pattern, with the names that it uses. -/
def pDefault (fuel : Nat) : List Tok → Option (Option (Rd TV TV) × List String × List Tok)
  | .punct "=" :: ts => match pExpr fuel ts with
    | some (e, r) => some (some (rdOf fuel e), idents ts r, r)
    | none => none
  | ts => some (none, [], ts)

mutual
/-- Parse a binding pattern, with the names that its default values use. -/
def pPat : Nat → List Tok → Option (Pat TV × List String × List Tok)
  | _ + 1, .ident x :: ts => some (.id x, [], ts)
  | n + 1, .punct "{" :: ts => do
    let (ps, rest, us, ts) ← pProps n ts
    pure (.obj ps rest, us, ts)
  | n + 1, .punct "[" :: ts => do
    let (ps, us, ts) ← pItems n ts
    pure (.arr ps, us, ts)
  | _, _ => none
/-- Parse the properties of an object pattern after `{`. -/
def pProps : Nat → List Tok → Option (Props TV × Option String × List String × List Tok)
  | 0, _ => none
  | _ + 1, .punct "}" :: ts => some (.nil, none, [], ts)
  | _ + 1, .punct "..." :: .ident x :: .punct "}" :: ts => some (.nil, some x, [], ts)
  | n + 1, .ident k :: ts => do
    let (p, us, ts) ← match ts with
      | .punct ":" :: ts => pPat n ts
      | ts => pure (.id k, [], ts)
    let (d, vs, ts) ← pDefault (n + 1) ts
    let (r, rest, ws, ts) ← match ts with
      | .punct "," :: ts => pProps n ts
      | .punct "}" :: ts => pure (.nil, none, [], ts)
      | _ => none
    pure (.cons k p d r, rest, us ++ vs ++ ws, ts)
  | n + 1, .str k :: .punct ":" :: ts => do
    let (p, us, ts) ← pPat n ts
    let (d, vs, ts) ← pDefault (n + 1) ts
    let (r, rest, ws, ts) ← match ts with
      | .punct "," :: ts => pProps n ts
      | .punct "}" :: ts => pure (.nil, none, [], ts)
      | _ => none
    pure (.cons k p d r, rest, us ++ vs ++ ws, ts)
  | _, _ => none
/-- Parse the elements of an array pattern after `[`. -/
def pItems : Nat → List Tok → Option (Items TV × List String × List Tok)
  | 0, _ => none
  | _ + 1, .punct "]" :: ts => some (.nil, [], ts)
  | n + 1, .punct "," :: ts => do
    let (r, us, ts) ← pItems n ts
    pure (.hole r, us, ts)
  | n + 1, .punct "..." :: ts => do
    let (p, us, ts) ← pPat n ts
    match ts with
    | .punct "]" :: ts => pure (.rest p, us, ts)
    | _ => none
  | n + 1, ts => do
    let (p, us, ts) ← pPat n ts
    let (d, vs, ts) ← pDefault (n + 1) ts
    let (r, ws, ts) ← match ts with
      | .punct "," :: ts => pItems n ts
      | .punct "]" :: ts => pure (.nil, [], ts)
      | _ => none
    pure (.cons p d r, us ++ vs ++ ws, ts)
end

/-- Parse patterns separated by commas. A default value that uses a name of another one of the patterns is not
    modelled. -/
def patterns (s : String) : Except String (List (Pat TV)) := do
  let some ts := tokenize (s.length + 1) s.toList | throw s!"unsupported pattern: {s}"
  let rec go : Nat → List Tok → Option (List (Pat TV × List String))
    | 0, _ => none
    | _ + 1, [] => some []
    | n + 1, ts => do
      let (p, vs, ts) ← pPat (fuelOf s) ts
      let ts ← match ts with
        | [] => pure []
        | .punct "," :: ts => pure ts
        | _ => none
      pure ((p, vs) :: (← go n ts))
  let some ps := go (ts.length + 1) ts | throw s!"unsupported pattern: {s}"
  let names := ps.flatMap (·.1.names)
  if ps.any fun (p, us) => us.any fun x => names.contains x && !p.names.contains x then
    throw s!"a default value uses a name of another pattern: {s}"
  if names.eraseDups.length != names.length then throw s!"a name occurs twice: {s}"
  pure (ps.map (·.1))

/-- Parse one pattern. -/
def pattern (s : String) : Except String (Pat TV) := do
  match ← patterns s with
  | [p] => pure p
  | _ => throw s!"unsupported pattern: {s}"

/-! ## The translation of a template -/

/-- An attribute value: a text, a name, or another expression. -/
def value : AttrValue → Except String (AV TV)
  | .boolean => .ok (.expr (.ret (.bool true)))
  | v => match v.singleExpression? with
    | some js => match parseExpr js.text with
      | some (.var x) => .ok (.name x)
      | _ => do pure (.expr (← rdText js.text))
    | none => match v.chunkList with
      | [] => .ok (.text "")
      | [.text _ d _] => .ok (.text d)
      | _ => .error "unsupported attribute value"

/-- The attributes, the `let:` directives and the click handler of a start tag. -/
def startTag : List AttrItem → Except String (List (Attr TV) × List (Let TV) × List (String × Rd TV TV))
  | [] => .ok ([], [], [])
  | .attribute a :: r => do
    let (as, ls, h) ← startTag r
    match a.name, a.value.singleExpression? with
    | "onclick", some js => pure (as, ls, (← handler js.text) ++ h)
    | n, _ => pure (.named n (← value a.value) :: as, ls, h)
  | .spread js _ :: r => do
    let (as, ls, h) ← startTag r
    pure (.spread (← rdText js.text) :: as, ls, h)
  | .directive d :: r => do
    let (as, ls, h) ← startTag r
    match d.kind, d.value.bind (·.singleExpression?) with
    | .let_, some js => pure (as, (d.name, ← pattern js.text) :: ls, h)
    | .let_, none => pure (as, (d.name, .id d.name) :: ls, h)
    | _, _ => .error "unsupported directive"
  | .attach _ _ :: _ => .error "unsupported attachment"

/-- `startTag`, unless a default value uses a name of another directive. -/
def tagOf (items : List AttrItem) : Except String (List (Attr TV) × List (Let TV) × List (String × Rd TV TV)) := do
  let texts := items.filterMap fun
    | .directive d => match d.kind, d.value.bind (·.singleExpression?) with
      | .let_, some js => some js.text
      | _, _ => none
    | _ => none
  let bare := items.filterMap fun
    | .directive d => match d.kind, d.value with
      | .let_, none => some d.name
      | _, _ => none
    | _ => none
  let _ ← if texts.any (fun t => t.contains '=') then patterns (", ".intercalate (texts ++ bare)) else pure []
  startTag items

/-- The place of a fragment: `snips`, whether snippet blocks are modelled there (at the top of a template and
    among the children of a component element). -/
abbrev Place := Bool

mutual
/-- Translate a node of the abstract syntax, where `uses` are the numbers of the components. -/
def node (uses : List (String × Nat)) : Nat → Place → Node → Except String (List (Nd TV))
  | 0, _, _ => .error "the template is too deep"
  | n + 1, snips, nd => match nd with
    | .text t => .ok [.text t.data]
    | .comment _ => .ok []
    | .expressionTag t => do pure [.expr (← rdText t.expr.text)]
    | .element e => do
      let comp (name : String) (items : List AttrItem) : Except String (List (Nd TV)) := do
        let some c := uses.lookup name | .error s!"unknown component: {name}"
        let (as, ls, _) ← tagOf items
        pure [.comp c as ls (← frag uses n true e.children)]
      match e.form with
      | .component | .special .self => comp e.name e.attributes
      | .special .component =>
        let (this, items) := e.attributes.partition fun | .attribute a => a.name == "this" | _ => false
        match this with
        | [.attribute a] => match a.value.singleExpression? with
          | some js => comp js.text items
          | none => .error "unsupported svelte:component"
        | _ => .error "unsupported svelte:component"
      | .regular | .special .fragment =>
        let (as, ls, h) ← tagOf e.attributes
        let kids ← frag uses n false e.children
        pure [if e.name == "slot" then .slot as ls kids
          else if e.name == "svelte:fragment" then .frag as ls kids else .el e.name as ls h kids]
      | _ => .error s!"unsupported element: {e.name}"
    | .ifBlock b => branches uses n b.branches b.alternate
    | .eachBlock b => do
      let coll ← rdText b.expression.text
      match b.context, b.key, b.fallback, b.index with
      | some c, none, none, none => pure [.each coll (← identOf c.text) (← frag uses n false b.body)]
      | _, _, _, _ => .error "unsupported each block"
    | .snippetBlock b => do
      if !snips then .error "unsupported place of a snippet block"
      pure [.snippet b.name.name (← patterns b.parameters.text) (← frag uses n false b.body)]
    | .renderTag t => do
      let s := t.expr.text
      match parseExpr s with
      | some (.call (.var x) args) =>
        pure [.render x (isOptional 0 ((tokenize (s.length + 1) s.toList).getD []).reverse)
          (args.map (rdOf (fuelOf s)))]
      | _ => .error s!"unsupported render tag: {s}"
    | _ => .error "unsupported node"
/-- Translate a fragment. -/
def frag (uses : List (String × Nat)) : Nat → Place → List Node → Except String (List (Nd TV))
  | 0, _, _ => .error "the template is too deep"
  | _ + 1, _, [] => .ok []
  | n + 1, pl, nd :: ns => do pure ((← node uses n pl nd) ++ (← frag uses n pl ns))
/-- Translate an if block: `{:else if}` is an if block in the else fragment (sec-if-block-syntax). -/
def branches (uses : List (String × Nat)) : Nat → List IfBranch → Option (List Node) → Except String (List (Nd TV))
  | 0, _, _ => .error "the template is too deep"
  | _ + 1, [], none => .ok []
  | n + 1, [], some alt => frag uses n false alt
  | n + 1, ⟨test, body, _⟩ :: bs, alt => do
    pure [.ifb (← rdText test.text) (← frag uses n false body) (← branches uses n bs alt)]
end

/-- A component of the input. -/
structure CompIn where
  runes : Bool := false
  props : List String := []
  state : List (String × String) := []
  fragment : Fragment
  uses : List (String × Nat) := []
deriving FromJson

/-- The input of `slot-lets`. -/
structure Input where
  comps : List CompIn
  clicks : List Nat := []
deriving FromJson

/-- The bound of the recursion. -/
def fuel : Nat := 400

/-- Translate a component. -/
def compile (c : CompIn) : Except String (Comp TV) := do
  let state ← c.state.mapM (fun (x, s) => do pure (x, ← rdText s))
  pure ⟨c.runes, c.props, state, ← frag c.uses fuel true c.fragment⟩

mutual
/-- HTML serialization, for texts without `<`, `&` and `"`. -/
def html : Ht → String
  | .text s => s
  | .el tag as k => s!"<{tag}{String.join (as.map fun (n, v) => s!" {n}=\"{v}\"")}>{htmlL k}</{tag}>"
/-- `html` for a list. -/
def htmlL : List Ht → String
  | [] => ""
  | x :: xs => html x ++ htmlL xs
end

mutual
/-- The buttons of an instance in document order: the scope of the start tag, and the handler. -/
def buttons : In TV → List (Pkg10TemplateTags06.Env TV × List (String × Rd TV TV))
  | .node _ (.el tag _ env acts) _ ps => (if tag == "button" then [(env, acts)] else []) ++ buttonsL ps
  | .node _ _ _ ps => buttonsL ps
  | .fr ks => buttonsL ks
/-- `buttons` for a list. -/
def buttonsL : List (In TV) → List (Pkg10TemplateTags06.Env TV × List (String × Rd TV TV))
  | [] => []
  | x :: xs => buttons x ++ buttonsL xs
end

/-- An exception as output. -/
def errOut (e : Err TV) : Json := Json.mkObj [("error", Json.str (errText e))]

/-- Mount the program (`mL`), and for each click assign (`St.write`) and flush (`uL`); and the server output
    (`sL`). -/
def runOne (j : Json) : Except String Json := do
  let inp : Input ← fromJson? j
  let P ← inp.comps.mapM compile
  let server := match sL ops P fuel Sc.top (root []) [] with
    | .ok (o, _) => Json.str (htmlL o)
    | .error e => errOut e
  match mL ops P fuel Sc.top (root []) ⟨[], 0⟩ with
  | .error e => return Json.mkObj [("server", server), ("steps", Json.arr #[errOut e])]
  | .ok (xs0, st0) =>
    let mut xs := xs0
    let mut st := st0
    let mut out := #[Json.str (htmlL (viewL xs))]
    for c in inp.clicks do
      let some (env, acts) := (buttonsL xs)[c]? | throw s!"there is no button {c}"
      let ws ← assignments env acts st.cells
      match uL ops P fuel Sc.top (root []) xs (st.write ws) with
      | .ok (xs', st') =>
        out := out.push (Json.str (htmlL (viewL xs')))
        xs := xs'
        st := st'
      | .error e =>
        out := out.push (errOut e)
        break
    return Json.mkObj [("server", server), ("steps", Json.arr out)]

/-- The subcommand `slot-lets`. (sec-annex-d-core-executable) -/
def command : SvelteCore.Command where
  name := "slot-lets"
  summary := "the document and the server output of components with let: directives, $$slots and slots " ++
    "filled by snippets (input: {comps, clicks}, or an array of them)"
  run := SvelteStatic.Es.runEach runOne

end SvelteRender.Pkg91AnnexBLegacy12.Cmd
