/-
  Annex D.6 (SvelteRender), package 10-template-tags-09: the subcommand `snippet-params` of `svelte-model`
  (sec-annex-d-core-executable): the DOM, the effects, the exceptions and the server output of a component whose
  snippets have parameters with default values and binding patterns.

  Input: an object, or an array of objects, `{"fragment": [Node], "values": [[name, value], ...],
  "state": [[name, expression], ...], "dev": bool, "clicks": [n, ...]}`: the template; variables of the instance
  script that are not reactive, with values in the form of the subcommand `patterns`; the `$state` variables with
  their initial values; the mode; and the clicks after the mount, each the position of a button of the document.

  `compile` translates text, expression tags, regular elements with `onclick` handlers that only assign and with
  `{@attach probe(e)}`, if blocks, snippet blocks and render tags; it refuses everything else.

  Output: `server`, the HTML of the server output or `{"error": name}`; and `steps`: for the mount and for each click
  `html`, `ids` (the identities of the elements in document order) and `log` (the runs `+v` and teardowns `-v` of the
  attachments), or `{"error": name}`, which ends the steps. A value that the specification leaves open
  (snippet.params.defaults-tdz.lazy) is shown as `%unspecified%`.
-/
import SvelteRender.Pkg10TemplateTags09Reqs
import SvelteRender.Pkg09ControlFlow06Command
import SvelteRender.Pkg10TemplateTags06Command

namespace SvelteRender.Pkg10TemplateTags09.Cmd

open Lean SvelteCore SvelteRender.Tiny
open SvelteRender.Pkg09ControlFlow06 (Val Pat Elems Late askQ evalE toText referenceError)
open SvelteRender.Pkg10TemplateTags06 (Rd Nd In St Hp Ht Ev Bnd eval envLook mF uF sF view St.write)
open SvelteRender.Pkg10TemplateTags06.Cmd (htmlL)

set_option autoImplicit false

/-- An expression of the template: every name is read in the scope. -/
def rdOf (e : TE) : Rd Val Val := toRd .strict (evalE (fun x => askQ (.glob x)) e)

/-- Parse an expression (sec-annex-d-render-tiny). -/
def rdText (s : String) : Except String (Rd Val Val) := match parseExpr s with
  | some e => .ok (rdOf e)
  | none => .error s!"unsupported expression: {s}"

/-- The parameters of a list without rest parameter (snippet.rest-parameter) and elisions. -/
def listOf : Elems → Option (List Pat)
  | .nil => some []
  | .cons p es => (listOf es).map (p :: ·)
  | _ => none

/-- Parse the parameters of a snippet block (sec-snippet-block-syntax). Their names are pairwise different. -/
def params (s : String) : Except String { ps : List Pat // (boundNames ps).Nodup ∧ "" ∉ boundNames ps } := do
  let some ts := tokenize (s.length + 1) s.toList | throw s!"unsupported parameters: {s}"
  let some (es, []) := Pkg09ControlFlow06.pElems (fuelOf s) (ts ++ [.punct "]"]) | throw s!"unsupported parameters: {s}"
  let some ps := listOf es | throw s!"unsupported parameters: {s}"
  if h : (boundNames ps).Nodup ∧ "" ∉ boundNames ps then pure ⟨ps, h⟩ else throw s!"duplicate parameters: {s}"

/-- The assignments of a handler `() => { x = e; y += e; }` (sec-event-attributes). -/
def assigns (fuel : Nat) : Nat → List Tok → Except String (List (String × Rd Val Val))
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
    pure ((x, rdOf e) :: (← assigns fuel n rest))

/-- The assignments of the value of an attribute `onclick` (sec-event-attributes). -/
def handler (s : String) : Except String (List (String × Rd Val Val)) := do
  let toks ← (s.splitOn ";").mapM (fun p => match tokenize (p.length + 1) p.toList with
    | some t => .ok t
    | none => .error s!"unsupported handler: {s}")
  match List.flatten (toks.intersperse [Tok.ident ";"]) with
  | .punct "(" :: .punct ")" :: .punct "=>" :: .punct "{" :: r => assigns (fuelOf s) (r.length + 1) r
  | _ => .error s!"unsupported handler: {s}"

/-- The attachment and the assignments of the start tag of an element. -/
def startTag : List AttrItem → Except String (Option (Rd Val Val) × List (String × Rd Val Val))
  | [] => .ok (none, [])
  | .attach js _ :: r => do
    let (_, h) ← startTag r
    match parseExpr js.text with
    | some (.call (.var "probe") [e]) => pure (some (rdOf e), h)
    | _ => .error s!"unsupported attachment: {js.text}"
  | .attribute a :: r => do
    let (p, h) ← startTag r
    match a.name, a.value.singleExpression? with
    | "onclick", some js => pure (p, (← handler js.text) ++ h)
    | n, _ => .error s!"unsupported attribute: {n}"
  | _ => .error "unsupported start tag"

mutual
/-- Translate a node of the abstract syntax; `l` is what a name gives that is not initialized. -/
def node (l : Late) : Nat → Node → Except String (List (Nd Val))
  | 0, _ => .error "the template is too deep"
  | n + 1, nd => match nd with
    | .text t => .ok [.text (.ret (.str t.data))]
    | .comment _ => .ok []
    | .expressionTag t => do pure [.text (← rdText t.expr.text)]
    | .element e => do
      match e.form with
      | .regular =>
        let (att, acts) ← startTag e.attributes
        pure [.el e.name att acts (← frag l n e.children)]
      | _ => .error s!"unsupported element: {e.name}"
    | .ifBlock b => branches l n b.branches b.alternate
    | .renderTag t => do
      match parseExpr t.expr.text with
      | some (.call f args) => pure [.render (rdOf f) false (args.map rdOf)]
      | _ => .error s!"unsupported render tag: {t.expr.text}"
    | .snippetBlock b => do
      let ps ← params b.parameters.text
      let body ← frag l n b.body
      pure [.snippet b.name.name (paramsOf l ps.1) body]
    | _ => .error "unsupported node"
/-- Translate a fragment. -/
def frag (l : Late) : Nat → List Node → Except String (List (Nd Val))
  | 0, _ => .error "the template is too deep"
  | _ + 1, [] => .ok []
  | n + 1, nd :: ns => do pure ((← node l n nd) ++ (← frag l n ns))
/-- Translate an if block: `{:else if}` is an if block in the else fragment (sec-if-block-syntax). -/
def branches (l : Late) : Nat → List IfBranch → Option (List Node) → Except String (List (Nd Val))
  | 0, _, _ => .error "the template is too deep"
  | _ + 1, [], none => .ok []
  | n + 1, [], some alt => frag l n alt
  | n + 1, ⟨test, body, _⟩ :: bs, alt => do
    pure [.ifb (← rdText test.text) (← frag l n body) (← branches l n bs alt)]
end

/-- The snippets that the executable runs are those of the theorems: a snippet block of the source text is a snippet
    with the parameters `paramsOf l ps` of the patterns `ps` of its text, whose names are pairwise different and not
    empty (the hypotheses of `default_applies`, `formals_bound`, `tdz_later`, `nullish_param`). -/
theorem snippet_node {l : Late} {n : Nat} {b : SnippetBlock} {xs : List (Nd Val)}
    (h : node l n (.snippetBlock b) = .ok xs) : ∃ ps body, (boundNames ps).Nodup ∧ "" ∉ boundNames ps ∧
      xs = [.snippet b.name.name (paramsOf l ps) body] := by
  cases n with
  | zero => simp only [node] at h; cases h
  | succ n =>
    simp only [node] at h
    cases h1 : params b.parameters.text with
    | error e => rw [h1] at h; cases h
    | ok ps =>
      cases h2 : frag l n b.body with
      | error e => rw [h1, h2] at h; cases h
      | ok body => rw [h1, h2] at h; cases h; exact ⟨ps.1, body, ps.2.1, ps.2.2, rfl⟩

/-! ## Runs -/

mutual
/-- The elements of an instance in document order: identity, tag, scope of the start tag, handler. -/
def elements : In Val → List (Nat × String × Pkg10TemplateTags06.Env Val × List (String × Rd Val Val))
  | .el id tag _ env acts k => (id, tag, env, acts) :: elements k
  | .blk _ ks | .fr _ _ ks => elementsL ks
  | .text _ _ | .none => []
/-- `elements` for a list. -/
def elementsL : List (In Val) → List (Nat × String × Pkg10TemplateTags06.Env Val × List (String × Rd Val Val))
  | [] => []
  | x :: xs => elements x ++ elementsL xs
end

/-- An exception as text: the name of an error object. -/
def errOf : Val → String
  | .err n => n
  | v => toText v

/-- The assignments of a click: each value is evaluated after the assignments before it (sec-event-dispatch). -/
def assignments (env : Pkg10TemplateTags06.Env Val) : List (String × Rd Val Val) → List Val →
    Except String (List (Nat × Val))
  | [], _ => .ok []
  | (x, e) :: as, σ => match env.lookup x, (eval ops σ env e).2 with
    | some (.cell n), .ok v => do pure ((n, v) :: (← assignments env as (σ.set n v)))
    | _, .ok _ => .error s!"{x} is not a state variable"
    | _, .error v => .error (errOf v)

/-- The runs and teardowns in the log. -/
def evText : Ev Val → String
  | .run _ v => "+" ++ ops.text v
  | .stop _ v => "-" ++ ops.text v

/-- An exception of the rendering. -/
def errJson : Err Val → Json
  | .js v => Json.mkObj [("error", Json.str (errOf v))]
  | .model s => Json.mkObj [("error", Json.str s!"model: {s}")]

/-- The input of `snippet-params`. -/
structure Input where
  fragment : Fragment
  values : List (String × Json) := []
  state : List (String × String) := []
  dev : Bool := false
  clicks : List Nat := []
deriving FromJson

/-- The bound of the recursion. -/
def fuel : Nat := 400

/-- The `$state` variables of the instance script, in order. -/
def roots : List (String × String) → Pkg10TemplateTags06.Env Val → List Val →
    Except String (Pkg10TemplateTags06.Env Val × List Val)
  | [], env, σ => .ok (env, σ)
  | (x, s) :: r, env, σ => do
    match (eval ops σ env (← rdText s)).2 with
    | .ok v => roots r ((x, .cell σ.length) :: env) (σ ++ [v])
    | .error v => .error (errOf v)

/-- What a step shows. -/
def shows (x : In Val) (st : St Val) (old : Nat) : Json := Json.mkObj [("html", Json.str (htmlL (view x))),
  ("ids", toJson ((elements x).map (·.1))), ("log", toJson ((st.log.drop old).map evText))]

/-- Instantiate the component (`mF`), and for each click assign (`St.write`) and flush (`uF`); and the server output
    (`sF`). -/
def runOne (j : Json) : Except String Json := do
  let inp : Input ← fromJson? j
  let unspecified : String → Val := fun _ => .str "%unspecified%"
  let ns ← frag (lateOf .client inp.dev unspecified) fuel inp.fragment
  let sns ← frag (lateOf .server inp.dev unspecified) fuel inp.fragment
  let vals ← inp.values.mapM (fun (x, v) => do
    pure (x, Bnd.thunk true (.ret (← Pkg09ControlFlow06.Cmd.valueOf 32 v)) []))
  let (env, σ) ← roots inp.state vals []
  let h0 : Hp Val := ⟨σ, []⟩
  let server := match sF ops fuel env sns h0 with
    | .ok (o, _) => Json.str (htmlL o)
    | .error e => errJson e
  match mF ops fuel env ns { h0 with next := 0, log := [] } with
  | .error e => return Json.mkObj [("server", server), ("steps", Json.arr #[errJson e])]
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
        out := out.push (errJson e)
        break
    return Json.mkObj [("server", server), ("steps", Json.arr out)]

/-- The subcommand `snippet-params`. (sec-annex-d-core-executable) -/
def command : SvelteCore.Command where
  name := "snippet-params"
  summary := "the DOM, effects, exceptions and server output of snippets whose parameters have default values and " ++
    "binding patterns (input: {fragment, values, state, dev, clicks}, or an array of them)"
  run := SvelteStatic.Es.runEach runOne

end SvelteRender.Pkg10TemplateTags09.Cmd
