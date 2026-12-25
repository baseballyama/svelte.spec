/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-04": the subcommand
  `elements-pkg-22-custom-renderers-04` of `svelte-model`
  (tools/lean-packages/22-custom-renderers-04.js).

  Input: the components of a program, the first of them the one that is mounted, each with its name, the
  props it declares, its renderer and its namespace; the renderer that the mount uses; the values that
  Annex E leaves open; and the values of the state for each step. The positions in the components are
  disjoint, so that a position tells the component that it is in. Output for each step: the calls of
  `updL` that observe the requirements, with their renderers (`rcL`), and the tree of the store.

  The configuration is `tinyX`; its scoping classes are those of the style sheet analysis (`scopeOf`).
-/
import SvelteElements.Pkg22CustomRenderers04
import SvelteElements.Pkg22CustomRenderers03Command

namespace SvelteElements.Pkg22CustomRenderers04.Cmd

open Lean SvelteCore SvelteRender SvelteElements
open SvelteRender.Tiny (TV TE)
open SvelteElements.Pkg22CustomRenderers03
open SvelteElements.Pkg22CustomRenderers03.Cmd (tiny scOf valJson jsonVal runT entries)

/-! ## The configuration -/

/-- The form of an expression of the tiny language (sec-possibleattributevalues). The first argument bounds
    the depth. -/
def formOf : Nat → TE → SvelteStyle.GExpr
  | 0, _ => .other
  | _ + 1, .lit v => match v with
    | .arr _ | .obj _ => .other
    | v => .lit (Tiny.toStr v)
  | n + 1, .cond _ a b => .cond (formOf n a) (formOf n b)
  | n + 1, .bin "&&" a b => .and_ (formOf n a) (formOf n b)
  | n + 1, .bin "||" a b => .or_ (formOf n a) (formOf n b)
  | n + 1, .bin "??" a b => .or_ (formOf n a) (formOf n b)
  | n + 1, .arr es => .arr (es.map (formOf n))
  | _ + 1, .obj kvs => .obj (some (kvs.map (·.1)))
  | _, _ => .other

/-- The form of an expression of a template. -/
def gform (j : Js) : SvelteStyle.GExpr := match Tiny.parseExpr j.text with
  | some e => formOf 100 e
  | none => .other

/-- The tokenizer of the command; every property and value is accepted, because the renderer gets the
    String and nothing parses it. -/
def css : SvelteRender.Pkg14ElementDirectives04.Css := ⟨Integ.CssTok.tok, fun _ => true, fun _ _ => true⟩

/-- The values that ApplySpreadAttributes reads (sec-applyspreadattributes). -/
def so : Unify.Spread.SO TV where
  sameValue := Tiny.strictEq
  nullish := Tiny.ctx.nullish
  isUndef v := match v with
    | .undef => true
    | _ => false
  isFn v := match v with
    | .host _ => true
    | _ => false
  isStr v := match v with
    | .str _ => true
    | _ => false
  truthy := Tiny.ctx.truthy
  null := .null
  undef := .undef
  empty := .str ""
  false_ := .bool false
  classValue := id

/-- An element that is not special for ApplySpreadAttributes. -/
def ek : Unify.Spread.EK := ⟨false, false, false, fun _ => false, id⟩

/-- A component of the input. -/
structure Src where
  name : String
  props : List (String × Option String)
  rd : Rd
  ns : Ns
  component : Component
  /-- the end of its positions -/
  stop : Nat

/-- The component as its nodes see it. The scoping class of the component `C` is written `(scope C)`: its
    name is implementation-defined (Annex E). -/
def Src.own (s : Src) : Own := ⟨s.rd, s.ns, scopeOf gform 1000 ("(scope-" ++ s.name ++ ")") s.component⟩

/-- A component that does not exist. -/
def noOwn : Own := ⟨.dom, .html, fun _ => none⟩

/-- The implementation choices of a run. -/
structure Choice where
  bareTrue : Bool
  keepStyle : Bool
  svgName : String
  svgDisplay : Bool

/-- The configuration of the command. -/
def tinyX (srcs : List Src) (c : Choice) : CfgX TV where
  base := tiny (srcs.map fun s => (s.name, { body := s.component.fragment, props := s.props.map fun (p, d) =>
    (p, d.map fun t => { kind := .expression, span := ⟨0, 0⟩, text := t }) })) false c.bareTrue
  comp n := ((srcs.find? (·.name == n)).map Src.own).getD noOwn
  snip i := ((srcs.find? (i < ·.stop)).map Src.own).getD noOwn
  nameOf v := match v with
    | .host i => (srcs[i]?).map (·.name)
    | _ => none
  cls := ⟨so, ek, entries⟩
  sty := ⟨so, ek, entries, css⟩
  keepStyle := c.keepStyle
  svgName := c.svgName
  svgDisplay := c.svgDisplay

/-! ## JSON -/

/-- A renderer: null for the DOM, `[id, [embed, host]]` for a custom renderer. -/
def rdOf : Json → Except String Rd
  | .null => .ok .dom
  | j => do
    let (i, e, h) : Nat × Bool × Bool ← fromJson? j
    return .custom i e h

/-- The name of a renderer in the output. -/
def rdJson : Rd → Json
  | .dom => "dom"
  | .custom i _ _ => toJson i

/-- A node of the store as JSON: a text; `{"el", "r", "x", "attrs", "kids"}` for an element in content of
    the renderer `r`; `{"cross", "host", "x", "kids"}` for a crossing. Markers are left out. -/
partial def nodeJson (st : Store Nat TV) (marks : List Nat) (r : Rd) (x : Nat) : List Json :=
  match st x with
  | none => ["missing"]
  | some n => match n.kind with
    | .text s => [.str s]
    | .comment d => if marks.contains x then [] else [Json.mkObj [("c", .str d)]]
    | .element s as => match crossOf s with
      | some g => [Json.mkObj [("cross", rdJson g), ("host", rdJson r), ("x", toJson x),
          ("kids", .arr (n.children.flatMap (nodeJson st marks g)).toArray)]]
      | none => [Json.mkObj [("el", .str (unEl s)), ("r", rdJson r), ("x", toJson x),
          ("attrs", .arr (as.map fun (k, v) => .arr #[.str k, valJson v]).toArray),
          ("kids", .arr (n.children.flatMap (nodeJson st marks r)).toArray)]]
    | .fragment => n.children.flatMap (nodeJson st marks r)

/-- The calls that are observed, each with its renderer: `["el", r, name]`, `["cross", r, guest]`,
    `["set", r, x, key, value]`, `["rem", r, x, key]`. -/
def callJson (r : Rd) : Call TV → List Json
  | .create false (.element n) => match crossOf n with
    | some g => [.arr #["cross", rdJson r, rdJson g]]
    | none => [.arr #["el", rdJson r, .str (unEl n)]]
  | .setAttr x k v => [.arr #["set", rdJson r, toJson x, .str k, valJson v]]
  | .remAttr x k => [.arr #["rem", rdJson r, toJson x, .str k]]
  | _ => []

/-- The run: one update for each step, the first from nothing (the mount), under the node 0 of the renderer
    `r`; as `steps` of package 03. -/
def steps (x : CfgX TV) (r : Rd) (o : Own) (root : List Node) :
    List (List (String × TV)) → Store Nat TV → List Nat → List (T TV Nat) → Nat → Except String (List Json)
  | [], _, _, _, _ => .ok []
  | s :: ss, st, marks, lay, len =>
    match evRootX x 200 r o root (scOf s) with
    | .error (.model m) => .error m
    | .error (.js v) => .error s!"exception {(valJson v).compress}"
    | .ok ts =>
      let u := updL x.base 0 lay ts len
      match runT u.calls st len with
      | none => .error "invalid calls"
      | some (st', _) => do
        let marks := marks ++ Pkg22CustomRenderers03.Cmd.marksOf len u.calls
        let rest ← steps x r o root ss st' marks u.lay u.len
        return Json.mkObj [("calls", .arr ((rcL x r 0 lay ts len).flatMap fun c => callJson c.1 c.2).toArray),
          ("tree", .arr (nodeJson st' marks r 0).toArray)] :: rest

/-- The namespace of an input. -/
def nsOf : String → Ns
  | "svg" => .svg
  | "mathml" => .mathml
  | _ => .html

/-- One run of the command. -/
def runOne (j : Json) : Except String Json := do
  let cs ← j.getObjValAs? (List Json) "comps"
  let srcs ← cs.mapM fun k => do
    let c : Component ← k.getObjValAs? Component "component"
    return ({ name := ← k.getObjValAs? String "name", props := ← k.getObjValAs? _ "props",
              rd := ← rdOf (← k.getObjVal? "renderer"), ns := nsOf (← k.getObjValAs? String "namespace"),
              component := c, stop := ← k.getObjValAs? Nat "stop" } : Src)
  let r ← rdOf (← j.getObjVal? "mount")
  let c : Choice := { bareTrue := ← j.getObjValAs? Bool "bareTrue", keepStyle := ← j.getObjValAs? Bool "keepStyle",
                      svgName := ← j.getObjValAs? String "svgName", svgDisplay := ← j.getObjValAs? Bool "svgDisplay" }
  let ss ← j.getObjValAs? (List (List (String × Json))) "steps"
  let ss ← ss.mapM fun s => s.mapM fun (k, v) => do return (k, ← jsonVal v)
  match srcs with
  | [] => .error "no component"
  | m :: _ =>
    let out ← steps (tinyX srcs c) r m.own m.component.fragment ss (Store.empty.alloc 0 .fragment) [] [] 1
    return Json.arr out.toArray

/-- The subcommand `elements-pkg-22-custom-renderers-04` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-22-custom-renderers-04"
  summary := "class, style, spread and custom property attributes of custom renderer components, with scoping classes and crossings: the calls and the tree of a mount and its updates (SvelteElements/Pkg22CustomRenderers04*.lean), sec-annex-d-elements"
  run := SvelteSSR.Cmd.batch runOne

end SvelteElements.Pkg22CustomRenderers04.Cmd
