/-
  Annex D.8 (SvelteStyle), package "17-styling-11": the subcommand `css-custom-properties` of `svelte-model`
  (tools/lean-packages/17-styling-11.js).

  Input: the components of a program, the first of them the one that is mounted, each with its name, the props
  it declares and its namespace; the values of the state for each step; and the custom properties to compute
  (`watch`), each with
  a fallback for `var()`. The positions in the components are disjoint. Output: the props that the component elements at the top
  level of the first component pass, the HTML text of the server output, and for each step the tree in the DOM, with
  the inline style of each wrapper after its effect and, for each element, the computed values of `watch` and what
  `var()` stands for.

  The configuration is `tinyX` of package 22-custom-renderers-04 with DOM components (`cmd_dom`).
-/
import SvelteElements.Pkg17Styling11Reqs

namespace SvelteElements.Pkg17Styling11.Cmd

open Lean SvelteCore SvelteRender SvelteElements
open SvelteRender.Tiny (TV)
open SvelteElements.Pkg22CustomRenderers03 SvelteElements.Pkg22CustomRenderers04
open SvelteElements.Pkg22CustomRenderers03.Cmd (scOf valJson jsonVal runT)
open SvelteElements.Pkg22CustomRenderers04.Cmd (Src Choice tinyX nsOf)

/-- A component under the name of its `svelte:self` elements (sec-legacy-svelte-self). -/
def asSelf (s : Src) : Src := { s with name := selfName s.name }

/-- The configuration (css.custom-property.wrapper): the components of the DOM, each also under the name of its
    `svelte:self` (`selfName`). -/
def cfgOf (srcs : List Src) : CfgX TV :=
  tinyX (srcs ++ srcs.map asSelf)
    { bareTrue := false, keepStyle := true, svgName := "g", svgDisplay := false }

/-- A component of the input as the DOM renders it, with its `svelte:self` elements as component elements
    (`selfL`). Its style sheet is left out: scoping classes belong to other packages. -/
def mkSrc (name : String) (props : List (String × Option String)) (ns : Ns) (stop : Nat) (c : Component) : Src :=
  { name, props, rd := .dom, ns, stop, component := { c with fragment := selfL name 1000 c.fragment, styles := [] } }

/-- The program of the command is one of the theorems (`DomProg`) when its components are made by `mkSrc`
    (css.custom-property.wrapper). -/
theorem cmd_dom {srcs : List Src} (h : ∀ s ∈ srcs, s.rd = .dom) : DomProg (cfgOf srcs) := by
  have h' : ∀ s ∈ srcs ++ srcs.map asSelf, s.rd = .dom := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact h s hs
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; exact h t ht
  have key : ∀ p : Src → Bool, ((((srcs ++ srcs.map asSelf).find? p).map
      Src.own).getD Pkg22CustomRenderers04.Cmd.noOwn).rd = .dom := by
    intro p
    cases hq : (srcs ++ srcs.map asSelf).find? p with
    | none => rfl
    | some s => exact h' s (List.mem_of_find?_eq_some hq)
  exact ⟨fun m => key _, fun i => key _, rfl, rfl⟩

/-- The custom properties of the inline style of an element, which is the only declaration of custom properties in the
    programs of the command (css.custom-property.inherit): the last declaration of the name. -/
def inlineD (x : CfgX TV) (m : String) : Cascade TV := fun _ _ _ items =>
  match (items.lookup "style").bind x.base.C.string? with
  | some s => ((Pkg14ElementDirectives04.declarations x.sty.css (some s) []).reverse.find? (·.1 == m)).map (·.2.1)
  | none => none

/-! ## The state of the effects -/

/-- What the effect of a wrapper keeps (css.custom-property.dynamic): the values of its last run, and the inline
    style. -/
abbrev Eff := Option (List (String × Option String)) × List (String × String)

/-- The inline styles of the wrappers by their variables (css.custom-property.dynamic). -/
abbrev Styles := List (Nat × Eff)

mutual
/-- The styles of the wrappers of a node and of the mounted node `t` after an update (css.custom-property.dynamic): the
    effect of a wrapper that was there runs on its style (`effect`), a new wrapper starts with `initStyle`. -/
def styT (old : Styles) : NT TV → T TV Nat → Styles
  | .elem _ _ _ _ cs, .elem _ _ _ _ ds => styL old cs ds
  | .wrapper _ ns vs cs, .elem _ y _ _ ds =>
    let o := (old.lookup y).getD (none, initStyle ns)
    (y, some vs, effect o.1 vs o.2) :: styL old cs ds
  | _, _ => []
/-- `styT` for lists (css.custom-property.dynamic). -/
def styL (old : Styles) : List (NT TV) → List (T TV Nat) → Styles
  | t :: ts, d :: ds => styT old t d ++ styL old ts ds
  | _, _ => []
end

/-! ## JSON -/

/-- The name of a namespace (sec-namespaces). -/
def nsName : Ns → String
  | .html => "html"
  | .svg => "svg"
  | .mathml => "mathml"

mutual
/-- A node of the DOM as JSON (css.custom-property.wrapper), without markers: a text, or an element with its variable,
    namespace, name, attributes and children; for a wrapper `style` is its inline style. -/
def nodeJ (x : CfgX TV) (st : Styles) : NT TV → T TV Nat → List Json
  | .text _ s, _ => [.str s]
  | .comment _ m d, _ => if m then [] else [Json.mkObj [("c", .str d)]]
  | .elem _ ns n as cs, .elem _ y _ _ ds =>
    [Json.mkObj [("el", .str (if ns == .html then n.toLower else n)), ("x", toJson y), ("ns", .str (nsName ns)),
      ("attrs", .arr ((as.filterMap (srvItem x ns)).map fun p =>
        Json.arr #[.str (String.ofList p.1), .str (String.ofList p.2)]).toArray),
      ("kids", .arr (nodesJ x st cs ds).toArray)]]
  | .wrapper _ ns _ cs, .elem _ y _ _ ds =>
    [Json.mkObj [("el", .str (wrapTag ns)), ("x", toJson y), ("ns", .str (nsName ns)),
      ("style", toJson ((st.lookup y).getD (none, [])).2),
      ("kids", .arr (nodesJ x st cs ds).toArray)]]
  | _, _ => ["mismatch"]
/-- `nodeJ` for lists (css.custom-property.wrapper). -/
def nodesJ (x : CfgX TV) (st : Styles) : List (NT TV) → List (T TV Nat) → List Json
  | t :: ts, d :: ds => nodeJ x st t d ++ nodesJ x st ts ds
  | _, _ => []
end

/-- An error of the evaluation as text. -/
def errText : Err TV → String
  | .model m => m
  | .js v => s!"exception {(valJson v).compress}"

/-- The run (css.custom-property.dynamic): one update for each step, the first from nothing (the mount), under the node
    0. The calls run on the store, as in `wrapper_update`. -/
def steps (x : CfgX TV) (o : Own) (root : List Node) (watch : List (String × String)) :
    List (List (String × TV)) → SvelteElements.Store Nat TV → Styles → List (T TV Nat) → Nat → Except String (List Json)
  | [], _, _, _, _ => .ok []
  | s :: ss, st, sty, lay, len =>
    match evFragN x 200 o (rootP o root (scOf s)) with
    | .error e => .error (errText e)
    | .ok ts =>
      let u := updL x.base 0 lay (domL x ts) len
      match runT u.calls st len with
      | none => .error "invalid calls"
      | some (st', _) => do
        let sty := styL sty ts u.lay
        let rest ← steps x o root watch ss st' sty u.lay u.len
        return Json.mkObj [("tree", .arr (nodesJ x sty ts u.lay).toArray),
          ("computed", .arr (watch.map fun (m, fb) => Json.arr ((compL (inlineD x m) m none [] 0 ts).map fun p =>
            Json.arr #[.str p.2.1, toJson p.2.2, .str (varOf p.2.2 fb)]).toArray).toArray)] :: rest

/-- The props that the component elements of a fragment pass, by name (css.custom-property.not-prop). -/
def propsJ (x : CfgX TV) (sc : EScope TV) (root : List Node) : List Json := root.flatMap fun nd => match nd with
  | .element e => if isComp e then match Pkg22CustomRenderers03.compProps x.base sc (e.attributes.filter (isProp e)) with
      | .ok vs => [toJson (vs.map (·.1))]
      | .error _ => ["error"]
    else []
  | _ => []

/-- One run of the command. -/
def runOne (j : Json) : Except String Json := do
  let cs ← j.getObjValAs? (List Json) "comps"
  let srcs ← cs.mapM fun k => do
    let c : Component ← k.getObjValAs? Component "component"
    return mkSrc (← k.getObjValAs? String "name") (← k.getObjValAs? _ "props") (nsOf (← k.getObjValAs? String "namespace"))
      (← k.getObjValAs? Nat "stop") c
  let watch ← j.getObjValAs? (List (String × String)) "watch"
  let ss ← j.getObjValAs? (List (List (String × Json))) "steps"
  let ss ← ss.mapM fun s => s.mapM fun (k, v) => do return (k, ← jsonVal v)
  match srcs, ss with
  | m :: _, s :: _ =>
    let x := cfgOf srcs
    let root := m.component.fragment
    let out ← steps x m.own root watch ss (Store.empty.alloc 0 .fragment) [] [] 1
    let html ← match evFragN x 200 m.own (rootP m.own root (scOf s)) with
      | .ok ts => .ok (String.ofList (srvHtml x ts))
      | .error e => .error (errText e)
    return Json.mkObj [("props", .arr (propsJ x (scOf s) root).toArray), ("html", .str html), ("steps", .arr out.toArray)]
  | _, _ => .error "no component or no step"

/-- The subcommand `css-custom-properties` (sec-component-custom-properties). -/
def command : SvelteCore.Command where
  name := "css-custom-properties"
  summary := "component custom properties: the wrapper elements of a program, their inline styles in updates, inherited values and the server output (SvelteElements/Pkg17Styling11*.lean), sec-component-custom-properties"
  run := SvelteSSR.Cmd.batch runOne

end SvelteElements.Pkg17Styling11.Cmd
