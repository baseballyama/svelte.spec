/-
  Annex D.6 (SvelteRender), package 10-template-tags-06: the subcommand `snippet-instances` of
  `svelte-model` (sec-annex-d-core-executable): the DOM, the effects and the server output of a
  component with snippet blocks and render tags, with the state of the instances.

  Input: an object, or an array of objects, `{"fragment": [Node], "state": [[name, expression], ...],
  "clicks": [n, ...]}`: the template, the `$state` variables of the instance script with their initial
  values (expressions of the tiny language), and the clicks after the mount: each is the position of a
  button of the document at that time.

  `compile` translates the template: text, expression tags, regular elements with `onclick` handlers that
  only assign, and with `{@attach probe(e)}`; if blocks, unkeyed each blocks, render tags with any callee,
  snippet blocks, const tags with any pattern, and `{let x = $state(e)}`; it refuses everything else.

  Output: `server`, the HTML of the server output; and `steps`: for the mount and for each click, `html`;
  `ids`, the identities of the elements in document order; and `log`, the runs (`+v`) and the teardowns
  (`-v`) of the attachments in the step. An exception gives `{"error": string}` and ends the steps.
-/
import SvelteRender.Command
import SvelteRender.Pkg10TemplateTags06State
import SvelteRender.Pkg15Components03Command
import SvelteStatic.EsCodesCommand

namespace SvelteRender.Pkg10TemplateTags06.Cmd

open Lean SvelteCore SvelteRender.Tiny

/-! ## Expressions of the tiny language -/

/-- Catch an exception of an expression (sec-algorithm-runtime-semantics). -/
def catchRd {α : Type} : Rd TV α → (TV → Rd TV α) → Rd TV α
  | .ret a, _ => .ret a
  | .err e, h => h e
  | .read x k, h => .read x (fun v => catchRd (k v) h)

instance : MonadExceptOf TV (Rd TV) where
  throw := .err
  tryCatch := catchRd

/-- The host of the expressions: every name is read in the scope (sec-resolvebinding). -/
def host : JsHost (Rd TV) TV Unit where
  resolve _ := none
  read _ := .ret .undef
  write _ _ := .ret ()
  readGlobal n := .read n .ret
  writeGlobal _ _ := .ret ()
  hostGet _ _ := .ret .undef
  hostSet _ _ _ := .ret ()
  hostCall _ _ _ := .ret .undef
  getHeap := .ret ()
  setHeap _ := .ret ()

/-- The values of the tiny language as values of the model; a snippet is a host object. -/
def ops : Ops TV where
  undef := .undef
  unbound x := .str s!"ReferenceError: {x} is not defined"
  notSnippet := .str "TypeError: not a snippet"
  truthy := toBoolean
  nullish v := match v with | .undef | .null => true | _ => false
  text v := match v with | .undef | .null => "" | v => toStr v
  list v := match v with | .arr xs => xs | .str s => strChars s | _ => []
  snip? v := match v with | .host n => some n | _ => none
  ofSnip := .host
  index i := .num i

/-- The names of `ops` for snippets satisfy the hypothesis of the theorems. -/
theorem ops_lawful : ops.Lawful := fun _ => rfl

/-- An expression as the reads and the completion of its evaluation (`Tiny.evalT`). -/
def rdOf (fuel : Nat) (e : TE) : Rd TV TV := evalT host fuel e

/-- Parse an expression (sec-annex-d-render-tiny). -/
def rdText (s : String) : Except String (Rd TV TV) := match parseExpr s with
  | some e => .ok (rdOf (fuelOf s) e)
  | none => .error s!"unsupported expression: {s}"

mutual
/-- BoundNames of a pattern (ECMA-262). -/
def namesP : TP → List String
  | .id x => [x]
  | .arr ps => namesPs ps
  | .obj kvs => namesKV kvs
  | .dflt p _ => namesP p
/-- `namesP` for a list. -/
def namesPs : List TP → List String
  | [] => []
  | p :: ps => namesP p ++ namesPs ps
/-- `namesP` for the properties of an object pattern. -/
def namesKV : List (String × TP) → List String
  | [] => []
  | (_, p) :: kvs => namesP p ++ namesKV kvs
end

/-- The part of the value `v` that the pattern gives to the name `x`: BindingInitialization of the
    pattern (`Tiny.bindP`) and the value of the name. -/
def select (fuel : Nat) (p : TP) (x : String) (v : Rd TV TV) : Rd TV TV := do
  let v ← v
  let kvs ← bindP host fuel p v
  pure ((kvs.lookup x).getD .undef)

/-- A parameter: an identifier takes its argument, and a name of a pattern its part of the argument. -/
def paramOf (fuel : Nat) : TP → Param TV
  | .id x => ident x
  | p => (namesP p).map (fun x => (x, select fuel p x (.read "" .ret)))

/-! ## The translation of a template -/

/-- The number of the call before the last `)` of the reversed tokens: whether the outermost call is
    optional, `f?.(...)`. -/
def isOptional : Nat → List Tok → Bool
  | _, [] => false
  | d, .punct ")" :: ts => isOptional (d + 1) ts
  | d, .punct "(" :: ts => if d == 1 then ts.head? == some (.punct "?.") else isOptional (d - 1) ts
  | d, _ :: ts => isOptional d ts

/-- The assignments of a handler `() => { x = e; y += e; }` (sec-event-attributes). -/
def assigns (fuel : Nat) : Nat → List Tok → Except String (List (String × Rd TV TV))
  | 0, _ => .error "unsupported handler"
  | _ + 1, [] | _ + 1, [.punct "}"] => .ok []
  | n + 1, ts => do
    let (x, e, rest) ← match ts with
      | .ident x :: .punct "=" :: r => match pExpr fuel r with
        | some (e, r) => pure (x, e, r)
        | none => .error "unsupported handler"
      | .ident x :: .punct "+" :: .punct "=" :: r => match pExpr fuel r with
        | some (e, r) => pure (x, TE.bin "+" (.var x) e, r)
        | none => .error "unsupported handler"
      | _ => .error "unsupported handler"
    let rest := match rest with | .ident ";" :: r => r | r => r
    pure ((x, rdOf fuel e) :: (← assigns fuel n rest))

/-- The assignments of the value of an attribute `onclick` (sec-event-attributes). The tiny language has
    no `;`: it is a token of its own here. -/
def handler (s : String) : Except String (List (String × Rd TV TV)) := do
  let parts := s.splitOn ";"
  let toks ← parts.mapM (fun p => match tokenize (p.length + 1) p.toList with
    | some t => .ok t
    | none => .error s!"unsupported handler: {s}")
  match List.flatten (toks.intersperse [Tok.ident ";"]) with
  | .punct "(" :: .punct ")" :: .punct "=>" :: .punct "{" :: r => assigns (fuelOf s) (r.length + 1) r
  | .punct "(" :: .punct ")" :: .punct "=>" :: r => assigns (fuelOf s) (r.length + 1) r
  | _ => .error s!"unsupported handler: {s}"

/-- The attachment and the assignments of the start tag of an element. -/
def startTag : List AttrItem → Except String (Option (Rd TV TV) × List (String × Rd TV TV))
  | [] => .ok (none, [])
  | .attach js _ :: r => do
    let (_, h) ← startTag r
    match parseExpr js.text with
    | some (.call (.var "probe") [e]) => pure (some (rdOf (fuelOf js.text) e), h)
    | _ => .error s!"unsupported attachment: {js.text}"
  | .attribute a :: r => do
    let (p, h) ← startTag r
    match a.name, a.value.singleExpression? with
    | "onclick", some js => pure (p, (← handler js.text) ++ h)
    | n, _ => .error s!"unsupported attribute: {n}"
  | _ => .error "unsupported start tag"

/-- A text that is an identifier. -/
def identOf (s : String) : Except String String := match tokenize (s.length + 1) s.toList with
  | some [.ident x] => .ok x
  | _ => .error s!"unsupported pattern: {s}"

mutual
/-- Translate a node of the abstract syntax. -/
def node : Nat → Node → Except String (List (Nd TV))
  | 0, _ => .error "the template is too deep"
  | n + 1, nd => match nd with
    | .text t => .ok [.text (.ret (.str t.data))]
    | .comment _ => .ok []
    | .expressionTag t => do pure [.text (← rdText t.expr.text)]
    | .element e => do
      match e.form with
      | .regular =>
        let (att, acts) ← startTag e.attributes
        pure [.el e.name att acts (← frag n e.children)]
      | _ => .error s!"unsupported element: {e.name}"
    | .ifBlock b => branches n b.branches b.alternate
    | .eachBlock b => do
      let coll ← rdText b.expression.text
      match b.context, b.key, b.fallback with
      | some c, none, none =>
        pure [.each coll (← identOf c.text) (b.index.map (·.name)) (← frag n b.body)]
      | _, _, _ => .error "unsupported each block"
    | .renderTag t => do
      let s := t.expr.text
      match parseExpr s with
      | some (.call f args) =>
        pure [.render (rdOf (fuelOf s) f) (isOptional 0 ((tokenize (s.length + 1) s.toList).getD []).reverse)
          (args.map (rdOf (fuelOf s)))]
      | _ => .error s!"unsupported render tag: {s}"
    | .snippetBlock b => do
      match parseParams b.parameters.text with
      | some ps => pure [.snippet b.name.name (ps.map (paramOf (fuelOf b.parameters.text))) (← frag n b.body)]
      | none => .error s!"unsupported parameters: {b.parameters.text}"
    | .constTag t => do
      let e ← rdText t.init.text
      match parsePattern t.pattern.text with
      | some (.id x) => pure [.const x e]
      | some p => pure ((namesP p).map (fun x => .const x (select (fuelOf t.pattern.text) p x e)))
      | none => .error s!"unsupported pattern: {t.pattern.text}"
    | .declarationTag t => do
      let s := t.declaration.text
      match tokenize (s.length + 1) s.toList with
      | some (.ident "let" :: .ident x :: .punct "=" :: r) => match pExpr (fuelOf s) r with
        | some (.call (.var "$state") [e], []) => pure [.state x (rdOf (fuelOf s) e)]
        | _ => .error s!"unsupported declaration: {s}"
      | _ => .error s!"unsupported declaration: {s}"
    | _ => .error "unsupported node"
/-- Translate a fragment. -/
def frag : Nat → List Node → Except String (List (Nd TV))
  | 0, _ => .error "the template is too deep"
  | _ + 1, [] => .ok []
  | n + 1, nd :: ns => do pure ((← node n nd) ++ (← frag n ns))
/-- Translate an if block: `{:else if}` is an if block in the else fragment (sec-if-block-syntax). -/
def branches : Nat → List IfBranch → Option (List Node) → Except String (List (Nd TV))
  | 0, _, _ => .error "the template is too deep"
  | _ + 1, [], none => .ok []
  | n + 1, [], some alt => frag n alt
  | n + 1, ⟨test, body, _⟩ :: bs, alt => do
    pure [.ifb (← rdText test.text) (← frag n body) (← branches n bs alt)]
end

/-! ## Runs -/

mutual
/-- HTML serialization, for texts without `<` and `&`. -/
def html : Ht → String
  | .text s => s
  | .el tag k => s!"<{tag}>{htmlL k}</{tag}>"
/-- `html` for a list. -/
def htmlL : List Ht → String
  | [] => ""
  | x :: xs => html x ++ htmlL xs
end

mutual
/-- The elements of an instance in document order: identity, tag, scope of the start tag, handler. -/
def elements : In TV → List (Nat × String × Env TV × List (String × Rd TV TV))
  | .el id tag _ env acts k => (id, tag, env, acts) :: elements k
  | .blk _ ks | .fr _ _ ks => elementsL ks
  | .text _ _ | .none => []
/-- `elements` for a list. -/
def elementsL : List (In TV) → List (Nat × String × Env TV × List (String × Rd TV TV))
  | [] => []
  | x :: xs => elements x ++ elementsL xs
end

/-- The assignments of a click: each value is evaluated after the assignments before it
    (sec-event-dispatch). -/
def assignments (env : Env TV) : List (String × Rd TV TV) → List TV → Except String (List (Nat × TV))
  | [], _ => .ok []
  | (x, e) :: as, σ => match env.lookup x, (eval ops σ env e).2 with
    | some (.cell n), .ok v => do pure ((n, v) :: (← assignments env as (σ.set n v)))
    | _, .ok _ => .error s!"{x} is not a state variable"
    | _, .error v => .error (toStr v)

/-- The runs and teardowns in the log. -/
def evText : Ev TV → String
  | .run _ v => "+" ++ ops.text v
  | .stop _ v => "-" ++ ops.text v

/-- An exception as text. -/
def errText : Err TV → String
  | .js v => toStr v
  | .model s => s!"model: {s}"

/-- The input of `snippet-instances`. -/
structure Input where
  fragment : Fragment
  state : List (String × String) := []
  clicks : List Nat := []
deriving FromJson

/-- The bound of the recursion. -/
def fuel : Nat := 400

/-- The `$state` variables of the instance script, in order. -/
def roots : List (String × String) → Env TV → List TV → Except String (Env TV × List TV)
  | [], env, σ => .ok (env, σ)
  | (x, s) :: r, env, σ => do
    match (eval ops σ env (← rdText s)).2 with
    | .ok v => roots r ((x, .cell σ.length) :: env) (σ ++ [v])
    | .error v => .error (toStr v)

/-- What a step shows. -/
def shows (x : In TV) (st : St TV) (old : Nat) : Json := Json.mkObj [("html", Json.str (htmlL (view x))),
  ("ids", toJson ((elements x).map (·.1))), ("log", toJson ((st.log.drop old).map evText))]

/-- Instantiate the component (`mF`), and for each click assign (`St.write`) and flush (`uF`); and the
    server output (`sF`). -/
def runOne (j : Json) : Except String Json := do
  let inp : Input ← fromJson? j
  let ns ← frag fuel inp.fragment
  let (env, σ) ← roots inp.state [] []
  let h0 : Hp TV := ⟨σ, []⟩
  let server := match sF ops fuel env ns h0 with
    | .ok (o, _) => Json.str (htmlL o)
    | .error e => Json.mkObj [("error", Json.str (errText e))]
  match mF ops fuel env ns { h0 with next := 0, log := [] } with
  | .error e => return Json.mkObj [("server", server), ("steps", Json.arr #[Json.mkObj [("error", Json.str (errText e))]])]
  | .ok (x0, st0) =>
    let mut x := x0
    let mut st := st0
    let mut out := #[shows x st 0]
    for c in inp.clicks do
      let some (_, _, env, acts) := ((elements x).filter (·.2.1 == "button"))[c]?
        | throw s!"there is no button {c}"
      let ws ← assignments env acts st.cells
      match uF ops fuel ns x (st.write ws) with
      | .ok (x', st') =>
        out := out.push (shows x' st' st.log.length)
        x := x'
        st := st'
      | .error e =>
        out := out.push (Json.mkObj [("error", Json.str (errText e))])
        break
    return Json.mkObj [("server", server), ("steps", Json.arr out)]

/-- The subcommand `snippet-instances`. (sec-annex-d-core-executable) -/
def command : SvelteCore.Command where
  name := "snippet-instances"
  summary := "the DOM, effects and server output of rendered snippets with their own state " ++
    "(input: {fragment, state, clicks}, or an array of them)"
  run := SvelteStatic.Es.runEach runOne

end SvelteRender.Pkg10TemplateTags06.Cmd
