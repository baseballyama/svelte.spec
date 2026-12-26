/-
  Annex D.8 (SvelteStyle), work package 17-styling-10: the subcommand `css-inject` of `svelte-model`
  (sec-annex-d-style-executable). It compiles components with their options from the text of their style sheets (`compile`), runs
  operations on a page with several documents and shadow trees (`run`, `serve`), and says after each operation which
  `style` elements each node has and which properties each element instance gets (`stylesIn`, `propsFor`). These are the definitions that the
  theorems of `SvelteStyle/Pkg17Styling10*.lean` are about.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling10History
import SvelteStyle.Pkg17Styling05Command

namespace SvelteStyle.Pkg17Styling10

open SvelteStyle SvelteCore SvelteSyntax SvelteStyle.Pkg17Styling01 SvelteStyle.Pkg17Styling05
open Lean (Json ToJson FromJson toJson fromJson?)

/-- A component (sec-annex-d-style-executable): its compile options, the content of its style element, and its template. -/
structure CompIn where
  filename : Option String := none
  cssHash : Option String := none
  injected : Bool := false
  customElement : Bool := false
  content : String
  template : List SvelteStyle.Node := []
deriving FromJson

/-- A node of the page before the operations (sec-annex-d-style-executable). -/
structure NodeIn where
  kind : String
  tag : String := "div"
  parent : Option Nat := none
  doc : Nat := 0
  host : Nat := 0
deriving FromJson

/-- The server-rendered part of the page (sec-annex-d-style-executable), for `serve`. -/
structure ServeIn where
  doc : Nat
  head : Nat
  target : Nat
  comp : Nat
  body : List Out
  content : List String := []
deriving FromJson

/-- The input of `css-inject` (sec-annex-d-style-executable). With `external`, the application adds the CSS that the compiler returned for all
    components to the document 0. -/
structure InjectIn where
  components : List CompIn
  nodes : List NodeIn := []
  external : Bool := false
  server : Option ServeIn := none
  ops : List Op := []
deriving FromJson

/-- The component with its style sheet read from the source text; none for a syntax error. -/
def CompIn.comp? (i : CompIn) : Option Comp :=
  let source := SvelteSyntax.Pkg17Styling01.styleSource (stringToCps i.content)
  let C : Build.Ctx := { S := source.toArray, ts := false, refs := {}, topLevel := fun _ => [] }
  (Full.constructFull C SvelteSyntax.Pkg17Styling01.noExt).bind (·.styles.head?) |>.map fun s =>
    { filename := i.filename, cssHash := i.cssHash, injected := i.injected, customElement := i.customElement, css := i.content,
      sheet := ofSheet s.sheet, template := i.template }

/-- The node of the page. -/
def NodeIn.node (i : NodeIn) : DN :=
  { kind := match i.kind with
      | "doc" => .doc
      | "head" => .head
      | "frag" => .frag
      | "shadow" => .shadow i.host
      | _ => .el i.tag [] none
    parent := i.parent, doc := i.doc }

/-- The state of the page (sec-annex-d-style-executable): for each node with style elements, the numbers of the components whose style sheet each
    of them holds; for each element instance its node, its component, its element of the template, the root of its tree, and the
    properties that it gets. -/
def snapshot (cs : List Compiled) (ext : Nat → List Content) (s : St) : Json :=
  let ns := s.nodes
  let styles := (List.range ns.length).filterMap fun u =>
    match stylesIn ns u with
    | [] => none
    | l => some (Json.arr #[toJson u, toJson (l.map fun x => (List.range cs.length).filter fun c => cs[c]?.any fun k => k.content == x)])
  let elements := (List.range ns.length).filterMap fun i =>
    match (infoOf ns i).src with
    | none => none
    | some w =>
      let r := rootOf ns i
      some (Json.mkObj [("node", toJson i), ("comp", toJson w.comp), ("elem", toJson w.elem), ("root", toJson r),
        ("props", toJson (propsFor cs Opq.none (sheetsOf ns ext r) (treeOf ns ns.length r) w).eraseDups)])
  Json.mkObj [("styles", Json.arr styles.toArray), ("elements", Json.arr elements.toArray), ("pending", toJson s.pend.length)]

/-- Whether a state is a page (`Good`) for which the operation is `Op.ok` (sec-annex-d-style-executable). -/
def goodB (s : St) (op : Op) : Bool :=
  ((List.range s.nodes.length).all fun i => s.nodes[rootOf s.nodes i]?.any fun d => d.parent.isNone) &&
  (s.nodes.all fun d => match d.kind with
    | .shadow _ => d.parent.isNone
    | _ => true) &&
  (s.pend.all fun q => q.anchor < s.nodes.length) &&
  match op with
  | .mount t _ _ | .hydrate t _ _ => t < s.nodes.length
  | .move _ p => p < s.nodes.length
  | _ => true

/-- `css-inject` for one page (sec-annex-d-style-executable). -/
def injectRun (inp : InjectIn) : Except String Json := do
  let comps ← inp.components.mapM fun i => match i.comp? with
    | some k => pure k
    | none => throw "a style sheet has a syntax error"
  let cs := comps.map compile
  let s0 : St := { nodes := inp.nodes.map NodeIn.node }
  let s0 := match inp.server with
    | none => s0
    | some v => serve cs s0 v.doc v.head v.target v.comp v.body v.content
  let ext : Nat → List Content := fun r => if inp.external && r == 0 then cs.filterMap Compiled.returned else []
  let states := inp.ops.foldl (fun (acc : List St) op => match acc with
    | s :: _ => step cs s op :: acc
    | [] => acc) [s0]
  pure (Json.mkObj [
    ("components", toJson (cs.map fun k => Json.mkObj [("scope", toJson k.content.scope),
      ("effective", toJson (k.content.rules.map fun R => listText k.content.scope R.sel)),
      ("keyframes", toJson k.content.keyframes), ("animations", toJson k.content.animations), ("returned", toJson k.returned.isSome)])),
    ("free", toJson (s0.nodes.all fun d => movable d || d.owner.isNone)),
    ("valid", toJson ((states.reverse.zip inp.ops).all fun (s, op) => goodB s op)),
    ("states", Json.arr (states.reverse.map (snapshot cs ext)).toArray)])

/-- The subcommand `css-inject`: an array of `InjectIn`, the outputs of `injectRun` (sec-annex-d-style-executable). -/
def injectCommand : SvelteCore.Command where
  name := "css-inject"
  summary := "style elements that components with their compile options add to documents, shadow trees and other trees, and the rules that apply (sec-css-output, css.scope.per-component, css.keyframes.per-component); input [{components, nodes, external, server, ops}]"
  run j := do
    let xs ← j.getArr?
    let outs ← xs.mapM fun x => do injectRun (← (fromJson? x : Except String InjectIn))
    pure (Json.arr outs)

end SvelteStyle.Pkg17Styling10
