/-
  Annex D.7 (SvelteSSR), package 10-template-tags-10: the subcommand `raw-snippets` of `svelte-model`
  (sec-annex-d-core-executable): the DOM, the calls and the server output of a component that renders snippets
  created with `createRawSnippet`.

  Input: an object, or an array of objects,
  `{"dev": bool, "state": [[name, expression], ...], "raws": [raw, ...], "fragment": [Node], "clicks": [n, ...]}`:
  the `$state` variables of the instance script, its raw snippets, the template, and the clicks after the mount
  (positions of buttons in the document at that time). A raw snippet is
  `{"name", "params": [name, ...], "init": [name, e]?, "html": e, "setup": {"say", "text"?, "stop"?,
  "effects": [{"say", "text"?, "stop"?}, ...]}?}`: `e` are expressions of the tiny language in which `p()` calls the
  getter `p` and `p` alone is the function, or `undefined` without an argument; `init` is a value that the function
  computes when it is called.

  `frag` translates the template: text, expression tags, regular elements with `onclick` handlers that only
  assign, if blocks, unkeyed each blocks, render tags with any callee, and snippet blocks at the top level.

  Output: `server`: `html` and `log`; `client` and `hydrate`: `warns`, the number of the warnings
  `invalid_raw_snippet_render` in the whole run, and `steps`, for the mount or the hydration of the server output
  and for each click: `html`, `ids`, the identities of the elements in document order (for a raw snippet that of
  its element), and `log`; and `unmount`: the log of the unmount after them (`unmountC`). An exception ends the steps with `{"error": string}`.
-/
import SvelteRender.Pkg10TemplateTags06Command
import SvelteSSR.Pkg10TemplateTags10Hydrate

namespace SvelteSSR.Pkg10TemplateTags10.Cmd

open Lean SvelteCore SvelteRender.Tiny
open SvelteRender (R Err)
open SvelteRender.Pkg10TemplateTags06 (Rd Env Bnd Ops eval)
open SvelteRender.Pkg10TemplateTags06.Cmd (ops host rdOf rdText isOptional identOf startTag paramOf fuel errText
  assignments)

/-! ## Raw snippets -/

/-- `p()` for a name `p` is one name: the call of a getter. -/
def joinCalls : List Tok → List Tok
  | .ident p :: .punct "(" :: .punct ")" :: ts => .ident (p ++ "()") :: joinCalls ts
  | t :: ts => t :: joinCalls ts
  | [] => []

/-- An expression of the code of a raw snippet. -/
def codeOf (s : String) : Except String (Nat × TE) := match tokenize (s.length + 1) s.toList with
  | some ts => match pExpr (fuelOf s) (joinCalls ts) with
    | some (e, []) => .ok (fuelOf s, e)
    | _ => .error s!"unsupported expression: {s}"
  | none => .error s!"unsupported expression: {s}"

/-- The names in the code of a raw snippet (snippet.raw.getters): `p` is the getter of the parameter `p`, a function,
    or `undefined` when there is no argument, and `p()` calls it; `init` is a local constant; every other name is that
    of the script. -/
def rawHost (ps : List String) (gs : List (Rd TV TV)) (init : Option (String × TV)) : JsHost (Rd TV) TV Unit :=
  { host with readGlobal := fun n =>
      match init with
      | some (x, v) => if x == n then .ret v else look n
      | none => look n }
where
  /-- A parameter, the call of one, or a name of the script. -/
  look (n : String) : Rd TV TV := match ps.findIdx? (· == n), ps.findIdx? (fun p => p ++ "()" == n) with
    | some i, _ => if i < gs.length then .ret (.host 1000000) else .ret .undef
    | _, some i => match gs[i]? with
      | some g => g
      | none => .err (.str "TypeError: not a function")
    | none, none => .read n .ret

/-- The effect of an input: `say`, `text`, `stop`. -/
structure EffIn where
  say : String
  text : Option String
  stop : Option String
deriving FromJson

/-- The `setup` of an input. -/
structure SetupIn where
  say : String
  text : Option String
  stop : Option String
  effects : List EffIn
deriving FromJson

/-- A raw snippet of the input. -/
structure RawDef where
  name : String
  params : List String
  init : Option (String × String)
  html : String
  setup : Option SetupIn
deriving FromJson

/-- `element.textContent = s` (DOM). -/
def setText (s : String) : Hn → Hn
  | .element ns n as ls _ => .element ns n as ls [.text s.toList]
  | x => x

/-- An optional assignment of `textContent`. -/
def editOf : Option TV → Hn → Hn
  | some v => setText (toStr v)
  | none => id

/-- The function given to `createRawSnippet`. -/
def rawOf (d : RawDef) : Except String (RawFn TV) := do
  let opt : Option String → Except String (Option (Nat × TE)) := fun o => o.mapM codeOf
  let init ← d.init.mapM fun (x, e) => do pure (x, ← codeOf e)
  let html ← codeOf d.html
  let setup ← d.setup.mapM fun s => do
    let effs ← s.effects.mapM fun e => do pure (← codeOf e.say, ← opt e.text, ← opt e.stop)
    pure (← codeOf s.say, ← opt s.text, ← opt s.stop, effs)
  pure fun gs => do
    let v ← init.mapM fun (x, n, e) => do pure (x, ← evalT (rawHost d.params gs none) n e)
    let ev : Nat × TE → Rd TV TV := fun (n, e) => evalT (rawHost d.params gs v) n e
    pure {
      render := do pure (toStr (← ev html)).toList
      setup := setup.map fun (say, text, stop, effs) _ => do
        let say ← ev say
        let text ← text.mapM ev
        let stop ← stop.mapM ev
        pure { say, edit := editOf text, stop, effs := effs.map fun (say, text, stop) => do
          let say ← ev say
          let text ← text.mapM ev
          let stop ← stop.mapM ev
          pure { say, edit := editOf text, stop } } }

/-! ## The template -/

mutual
/-- Translate a node of the abstract syntax. -/
def node : Nat → Node → Except String (List (Nd TV))
  | 0, _ => .error "the template is too deep"
  | n + 1, nd => match nd with
    | .text t => .ok [.text (.ret (.str t.data))]
    | .comment _ => .ok []
    | .expressionTag t => do pure [.text (← rdText t.expr.text)]
    | .element e => do
      match e.form, ← startTag e.attributes with
      | .regular, (none, acts) => pure [.el e.name acts (← frag n e.children)]
      | _, _ => .error s!"unsupported element: {e.name}"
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

/-- The snippet blocks at the top level. -/
def blocks : List Node → Except String (List (String × Def TV (Nd TV)))
  | [] => .ok []
  | .snippetBlock b :: ns => do
    match parseParams b.parameters.text with
    | some ps =>
      let d : Def TV (Nd TV) := .block (ps.map (paramOf (fuelOf b.parameters.text))) (← frag fuel b.body)
      pure ((b.name.name, d) :: (← blocks ns))
    | none => .error s!"unsupported parameters: {b.parameters.text}"
  | _ :: ns => blocks ns

/-! ## Runs -/

mutual
/-- The elements of an instance in document order: identity, tag, scope of the start tag, handler. -/
def elements : In TV → List (Nat × String × Env TV × List (String × Rd TV TV))
  | .el id tag env acts ks => (id, tag, env, acts) :: elementsL ks
  | .blk _ ks | .fr _ ks | .tag _ _ ks => elementsL ks
  | .raw r => match r.node with
    | some (.element _ n _ _ _) => [(r.b.el, String.ofList n, [], [])]
    | _ => []
  | .text _ _ => []
/-- `elements` for a list. -/
def elementsL : List (In TV) → List (Nat × String × Env TV × List (String × Rd TV TV))
  | [] => []
  | x :: xs => elements x ++ elementsL xs
end

mutual
/-- The number of elements in a DOM node. -/
def count : Hn → Nat
  | .element _ _ _ _ ks => 1 + countL ks
  | _ => 0
/-- `count` for a list. -/
def countL : List Hn → Nat
  | [] => 0
  | x :: xs => count x + countL xs
end

mutual
/-- The identities of the elements of the server-rendered DOM, in document order; those inside the HTML of a raw
    snippet have none. -/
def served : Sv → List (Option Nat)
  | .text _ => []
  | .el id _ ks => some id :: servedL ks
  | .grp ks => servedL ks
  | .raw id ns => match ns with
    | .element _ _ _ _ ks :: rest => some id :: List.replicate (countL ks + countL rest) none
    | ns => List.replicate (countL ns) none
/-- `served` for a list. -/
def servedL : List Sv → List (Option Nat)
  | [] => []
  | x :: xs => served x ++ servedL xs
end

/-- The HTML of DOM nodes. -/
def html (l : List Hn) : String := String.ofList (serList l)

/-- What the code of a raw snippet logs. For `setup`: the element, whether a node follows it, and its position among
    the elements that were in the document before the mount, or -1. -/
def evText (srv : List (Option Nat)) : Ev TV → List String
  | .call _ n => [s!"call {n}"]
  | .render _ => ["render"]
  | .setup _ e v =>
    let at_ : Int := match srv.findIdx? (· == some e.el) with | some i => i | none => -1
    [s!"setup {html e.node.toList} {e.next.isSome} {at_} {toStr v}"]
  | .stop _ v => [s!"stop {toStr v}"]
  | .run _ _ v => [s!"run {toStr v}"]
  | .halt _ _ v => [s!"halt {toStr v}"]
  | .warn _ | .insert _ _ | .adopt _ _ => []

/-- The input of `raw-snippets`. -/
structure Input where
  dev : Bool
  state : List (String × String)
  raws : List RawDef
  fragment : Fragment
  clicks : List Nat
deriving FromJson

/-- What a step shows. -/
def shows (srv : List (Option Nat)) (xs : List (In TV)) (st : St TV) (old : Nat) : Json := Json.mkObj [
  ("html", Json.str (html (viewL xs))), ("ids", toJson ((elementsL xs).map (·.1))),
  ("log", toJson ((st.log.drop old).flatMap (evText srv)))]

/-- Mount or hydrate the component (`mountC`), and for each click assign and flush (`flushC`). -/
def runMode (P : Prog TV) (ns : List (Nd TV)) (σ0 : List TV) (ds : Option (List Sv)) (next : Nat)
    (clicks : List Nat) : Except String Json := do
  let srv := servedL (ds.getD [])
  let out := fun (st : St TV) (steps : Array Json) => Json.mkObj [
    ("warns", toJson (st.log.filter fun e => match e with | .warn _ => true | _ => false).length),
    ("steps", Json.arr steps)]
  match mountC ops σ0 P fuel ns ds ⟨next, []⟩ with
  | .error e => return out ⟨0, []⟩ #[Json.mkObj [("error", Json.str (errText e))]]
  | .ok (x0, st0) =>
    let mut σ := σ0
    let mut xs := x0
    let mut st := st0
    let mut steps := #[shows srv xs st 0]
    for c in clicks do
      let some (_, _, env, acts) := ((elementsL xs).filter (·.2.1 == "button"))[c]?
        | throw s!"there is no button {c}"
      let ws ← assignments env acts σ
      σ := ws.foldl (fun σ (n, v) => σ.set n v) σ
      match flushC ops σ P fuel ns xs st with
      | .ok (xs', st') =>
        steps := steps.push (shows srv xs' st' st.log.length)
        xs := xs'
        st := st'
      | .error e =>
        steps := steps.push (Json.mkObj [("error", Json.str (errText e))])
        break
    return (out st steps).setObjVal! "unmount" (toJson ((((unmountC xs st).log).drop st.log.length).flatMap (evText srv)))

/-- Run one component in the three modes. -/
def runOne (j : Json) : Except String Json := do
  let inp : Input ← fromJson? j
  let raws ← inp.raws.mapM fun d => do
    let r : Def TV (Nd TV) := .raw (← rawOf d)
    pure (d.name, r)
  let defs := raws ++ (← blocks inp.fragment)
  let ns ← frag fuel (inp.fragment.filter fun n => match n with | .snippetBlock _ => false | _ => true)
  let snips : Env TV := defs.zipIdx.map fun ((x, _), i) => (x, .snip i)
  let (root, σ) ← SvelteRender.Pkg10TemplateTags06.Cmd.roots inp.state snips []
  let P : Prog TV := ⟨inp.dev, defs.map (·.2), root⟩
  let client ← runMode P ns σ none 0 inp.clicks
  match sL ops σ P fuel root ns with
  | .error e => return Json.mkObj [("server", Json.mkObj [("error", Json.str (errText e))]), ("client", client)]
  | .ok (hs, l) =>
    let (ds, next) := numberL 0 hs
    let server := Json.mkObj [("html", Json.str (html (markupL hs))), ("log", toJson (l.flatMap (evText [])))]
    return Json.mkObj [("server", server), ("client", client),
      ("hydrate", ← runMode P ns σ (some ds) next inp.clicks)]

/-- The subcommand `raw-snippets`. (sec-annex-d-core-executable) -/
def command : SvelteCore.Command where
  name := "raw-snippets"
  summary := "the DOM, the calls and the server output of snippets created with createRawSnippet " ++
    "(input: {dev, state, raws, fragment, clicks}, or an array of them)"
  run := SvelteStatic.Es.runEach runOne

end SvelteSSR.Pkg10TemplateTags10.Cmd
