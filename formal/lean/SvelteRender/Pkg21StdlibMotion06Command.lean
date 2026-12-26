/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: the subcommand `library-directives` of
  `svelte-model` (sec-annex-d-core-executable). It runs `mount`, `flush` and `frame`, the machine that the
  theorems are about, and prints the document and `styleOf` after each step.

  Input: { "blocks": [{ "dirs": [{ "in": bool, "out": bool, "fn": name | { "pair": i, "receive": bool }, "params": [index, ...] }, ...],
      "flip": null | [index, ...], "style": { property: value } }, ...],
    "objects": [[[name, V], ...], ...], "pairs": [[[name, V], ...], ...], "zoom": N, "reuse": bool,
    "mount": [[key, ...], ...], "steps": [{ "flush": [[key, ...], ...] } | { "frame": ms }, ...] }
    N, V      as in `transition-config`; `params` and `flip` give for each key the index of a parameters object
    functions of the user, V = { "fn": i }: 0: x => x, 1: x => 1 - x, 2: x => x * 2, 3: () => 7,
              4: (node, params, intro) => ({ duration: 96, css: intro ? 6 : 5 }), 5: (t) => `opacity: ${t}`,
              6: (t) => `opacity: ${t * 0.5}`, 7: (node, params) => ({ duration: 0, css: 5 })
    layout    the shown item at index i of a block with `flip`: left 0, top 16 * i, width 64 * 2 ** i, height 16; any other
              item with the key k of the block b: left 64 * b, top 16 * k, width 32 * (b + 1), height 16; the client size is
              that of the rectangle
  Output: for the mount and each step, for each block: { "shown": [key, ...], "items": [{ "key", "leaving", "style": [[property, value], ...] }] }
    with the items in the order of the document, and "exact": whether every run that plays is at a keyframe,
    and "overlap": whether two runs set one property of an element.
-/
import SvelteRender.Pkg21StdlibMotion05Command
import SvelteRender.Pkg21StdlibMotion06

namespace SvelteRender
namespace Pkg21StdlibMotion06
namespace Cmd

open Lean
open SvelteStdlib.Pkg21StdlibMotion01 (Dbl parseD)
open Pkg21StdlibMotion03 (Val Js getP)
open Pkg21StdlibMotion05 (Obj Page Prp)
open Pkg21StdlibMotion03.Cmd (execJs parseProps)

/-- The identity of the first parameters object: smaller ones are functions, and configurations that the
    user's functions return. (sec-transition-crossfade) -/
def objBase : Nat := 100

/-- The computable instance of `Js` with the functions of the tests. (sec-stdlib-motion-conventions) -/
def js : Js := { execJs with
  isFn := fun i => i < 90
  call := fun i args => match i, args with
    | 3, _ => .num (.num 7)
    | 4, [_, _, .bool intro] => .obj (if intro then 91 else 90)
    | 5, .num t :: _ => .str ("opacity: " ++ execJs.toStr t)
    | 6, .num t :: _ => .str ("opacity: " ++ execJs.toStr (t.mul (.num (1/2))))
    | 7, _ => .obj 92
    | _, _ => execJs.call i args }

/-- An object with these own properties. (lib.transition.crossfade.params) -/
def objOf (l : List (String × Val)) : Obj := [l.map fun p => ⟨p.1, p.2, true⟩]

/-- The objects: the configurations of the user's functions, and the parameters objects of the input.
    (sec-transition-configuration) -/
def objects (l : List (List (String × Val))) (i : Nat) : Obj :=
  match i with
  | 90 => objOf [("duration", .num (.num 96)), ("css", .obj 5)]
  | 91 => objOf [("duration", .num (.num 96)), ("css", .obj 6)]
  | 92 => objOf [("duration", .num (.zero false)), ("css", .obj 5)]
  | i => if i < objBase then [] else objOf (l.getD (i - objBase) [])

/-- A rational number as a Number. (sec-stdlib-motion-conventions) -/
def dbl (q : Rat) : Dbl := SvelteStdlib.Pkg21StdlibMotion01.toDbl false q

/-- The block, the item and, if it is shown, the index of an element. (sec-each-block) -/
def locate (S : St) (n node : Nat) : Option (Nat × Item × Option Nat) :=
  (List.range n).findSome? fun b =>
    match (S.blocks b).shown.findIdx? (·.node = node) with
    | some i => (S.blocks b).shown[i]?.map fun it => (b, it, some i)
    | none => ((S.blocks b).leaving.find? (·.node = node)).map fun it => (b, it, none)

/-- The rectangle of an element in the layout of the tests. (sec-applyanimation) -/
def rectOf (flips : List Bool) (S : St) (node : Nat) (p : String) : Dbl :=
  let (l, t, w) : Rat × Rat × Rat := match locate S flips.length node with
    | some (b, it, i) => match flips.getD b false, i with
      | true, some i => (0, 16 * i, 64 * 2 ^ i)
      | _, _ => (64 * b, 16 * it.key, 32 * (b + 1))
    | none => (0, 0, 0)
  match p with
  | "left" => dbl l
  | "right" => dbl (l + w)
  | "top" => dbl t
  | "bottom" => dbl (t + 16)
  | "width" => dbl w
  | "height" => dbl 16
  | _ => .nan

/-- The page of the tests. (sec-stdlib-motion-conventions) -/
def page (flips : List Bool) (styles : List (String → String)) (zoom : Dbl) (S : St) : Page where
  world := {
    style := fun n p => match locate S flips.length n with
      | some (b, _, _) => match styles[b]? with | some f => f p | none => ""
      | none => ""
    rect := rectOf flips S
    length := fun _ => .num 200 }
  client := fun n p => rectOf flips S n (if p = "clientWidth" then "width" else "height")
  currentZoom := fun _ => some (.num zoom)
  parent := fun _ => none
  depth := fun _ => 0
  up := by intro n p h; cases h

/-- The number of keyframes of the reference less 1: ⌈d / (1000 / 60)⌉ - 1. (sec-transitionkeyframes, NOTE) -/
def kfOf (d : Dbl) : Nat := (d.val * 60 / 1000).ceil.toNat - 1

/-- A function of the input. (sec-transition-directive-use) -/
def parseFn (j : Json) : Except String TFn := do
  match j with
  | .str "fade" => return .lib .fade
  | .str "blur" => return .lib .blur
  | .str "fly" => return .lib .fly
  | .str "slide" => return .lib .slide
  | .str "scale" => return .lib .scale
  | .str "draw" => return .lib .draw
  | j => return .cross (← j.getObjValAs? Nat "pair") (← j.getObjValAs? Bool "receive")

/-- The parameters object for each key. (transition.fn.arguments) -/
def parOf (l : List Nat) (k : Nat) : Nat := match l[k]? with | some i => objBase + i | none => 0

/-- A block of the input. (sec-each-block) -/
def parseBlock (j : Json) : Except String BlockT := do
  let dirs ← (← j.getObjValAs? (List Json) "dirs").mapM fun d => do
    let isIn ← d.getObjValAs? Bool "in"
    let isOut ← d.getObjValAs? Bool "out"
    let fn ← parseFn (← d.getObjVal? "fn")
    return Dir.mk isIn isOut fn (parOf (← d.getObjValAs? (List Nat) "params"))
  let anim ← match j.getObjValAs? (List Nat) "flip" with | .ok l => pure (some (parOf l)) | .error _ => pure none
  return ⟨dirs, anim⟩

/-- The context of the input. (sec-annex-d-core-executable) -/
def parseCtx (j : Json) : Except String Ctx := do
  let bj ← j.getObjValAs? (List Json) "blocks"
  let blocks ← bj.mapM parseBlock
  let styles ← bj.mapM fun b => Pkg21StdlibMotion03.Cmd.styleOf b "style"
  let objs ← (← j.getObjValAs? (List Json) "objects").mapM parseProps
  let pairs ← (← j.getObjValAs? (List Json) "pairs").mapM parseProps
  let zoom ← parseD (← j.getObjVal? "zoom")
  let reuse ← j.getObjValAs? Bool "reuse"
  return {
    J := js, H := objects objs, pairs := fun i => Pkg21StdlibMotion05.crossfade (objOf (pairs.getD i []))
    n := blocks.length, blocks := fun b => blocks.getD b ⟨[], none⟩
    page := page (blocks.map (·.anim.isSome)) styles zoom
    kf := kfOf, mix := fun a b x => if x < 1/2 then a else b, reuse }

/-- Whether a run that plays is at a keyframe. (sec-transitionkeyframes) -/
def exact (S : St) : Bool :=
  S.runs.all fun x => match x.aborted, x.phase with
    | none, .play tm => (((S.now - tm.start) / tm.dur.val) * ((x.frames.length - 1 : Nat) : Rat)).den == 1
    | _, _ => true

/-- Whether two runs apply styles to one property of an element; what the fake animations of the test harness do then
    is not the effect stack of Web Animations. (transition.run.css) -/
def overlap (C : Ctx) (S : St) : Bool :=
  let l := (S.runs.zipIdx.flatMap fun (x, i) => (runStyle C S x).map fun d => (i, x.node, d.1)).eraseDups
  let m := l.map (·.2)
  m.eraseDups.length != m.length

/-- The observations after a step. (sec-annex-d-core-executable) -/
def observe (C : Ctx) (S : St) : Json :=
  Json.mkObj [("exact", exact S), ("overlap", overlap C S), ("blocks", .arr ((List.range C.n).map fun b =>
    let B := S.blocks b
    Json.mkObj [("shown", toJson (B.shown.map (·.key))), ("items", .arr (B.dom.filterMap fun n =>
      (B.items.find? (·.node = n)).map fun it =>
        let props := (S.runs.flatMap fun x => if x.node = n then (runStyle C S x).map (·.1) else []).eraseDups
        Json.mkObj [("key", it.key), ("leaving", it.out.isSome),
          ("style", .arr (props.filterMap fun p => (styleOf C S n p).map fun v => toJson [p, v]).toArray)]).toArray)]).toArray)]

/-- The keys of each block. (sec-each-block) -/
def parseWant (j : Json) : Except String (Nat → List Nat) := do
  let l ← (fromJson? j : Except String (List (List Nat)))
  unless l.all (fun ks => ks.eraseDups.length = ks.length) do throw "duplicate keys"
  return fun b => l.getD b []

/-- One scenario. (sec-annex-d-core-executable) -/
def one (j : Json) : Except String Json := do
  let C ← parseCtx j
  let S0 := mount C (← parseWant (← j.getObjVal? "mount"))
  let mut S := S0
  let mut out := #[observe C S]
  for s in ← j.getObjValAs? (List Json) "steps" do
    match s.getObjVal? "flush" with
    | .ok w => S := flush C S (← parseWant w)
    | .error _ =>
      let T : Rat := (← s.getObjValAs? Nat "frame")
      if T < S.now then throw "the clock goes back"
      S := frame C S T
    out := out.push (observe C S)
  return .arr out

/-- The subcommand `library-directives`, for one scenario or a batch. (sec-annex-d-core-executable) -/
def command : SvelteCore.Command :=
  { name := "library-directives",
    summary := "blocks whose elements have transitions of svelte/transition, crossfade and animate:flip: the document and the styles after each flush and frame",
    run := fun j => match j.getObjValAs? (List Json) "batch" with
      | .ok l => do return .arr (← l.mapM one).toArray
      | .error _ => one j }

end Cmd
end Pkg21StdlibMotion06
end SvelteRender
