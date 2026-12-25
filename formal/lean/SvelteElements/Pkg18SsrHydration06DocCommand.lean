/-
  Annex D.12 (SvelteElements), package 18-ssr-hydration-06: the subcommand `mount-document` of
  `svelte-model` (api.mount.other-document). It mounts a fragment of the core language of
  SvelteRender, with one state variable `s`, into the target of `host d`, in the document `d`, with an
  implementation that creates its nodes in the document 0, and runs updates (`docRun`).

  Input: { "doc": d, "s": text, "template": [node, ...], "steps": [step, ...] } with

    node = { "text": [part, ...] } with part = text | { "e": expr }
         | { "el": tag, "attrs": [[name, part], ...], "click": bool, "kids": [node, ...] }
         | { "if": expr, "then": [node, ...], "else": [node, ...] }
         | { "each": expr, "as": name, "by": expr, "body": [node, ...], "else": [node, ...] }
         | { "key": expr, "body": [node, ...] }
    step = { "set": text } | { "click": id }

  A `click` step dispatches the event `click` at the element with the attribute `id`. Each handler
  that runs (`dispatch`) appends the attribute `id` of its element to `s`.

  Output: { "steps": [{ "s": text, "hits": [id, ...], "nodes": tree, "docs": [d, ...],
  "outside": [d, ...] }, ...] }, the first entry for the mount: the state, the elements whose handlers
  ran, the children of the target, the documents of the nodes below the target (without
  repetitions), and those of the target and of its parent.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteRender.Tiny
import SvelteElements.Pkg18SsrHydration06Doc

namespace SvelteElements.Pkg18SsrHydration06Doc.Cmd

open Lean SvelteCore SvelteRender SvelteElements SvelteElements.Ext SvelteElements.Ext.Blk
open SvelteElements.Pkg18SsrHydration06Doc

/-- An expression. -/
def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }

/-- The member `k`, when it is there. -/
def opt {α : Type} [FromJson α] (j : Json) (k : String) : Option α := (j.getObjValAs? α k).toOption

/-- A part of a text or of an attribute value. -/
def part (j : Json) : Except String (String ⊕ Js) :=
  match j with
  | .str s => .ok (.inl s)
  | _ => do pure (.inr (js (← j.getObjValAs? String "e")))

/-- A node of the template. -/
partial def node (j : Json) : Except String RNode := do
  let list (k : String) : Except String (List RNode) := ((opt (α := List Json) j k).getD []).mapM node
  match opt (α := List Json) j "text", opt (α := String) j "el", opt (α := String) j "if",
    opt (α := String) j "each", opt (α := String) j "key" with
  | some ps, _, _, _, _ => do
    let ps ← ps.mapM part
    pure (.text (ps.map fun | .inl s => .text s | .inr e => .expr e))
  | _, some tag, _, _, _ => do
    let as ← ((opt (α := List (String × Json)) j "attrs").getD []).mapM fun (k, v) => do
      match ← part v with
      | .inl s => pure (RAttr.attr k (.text s))
      | .inr e => pure (RAttr.attr k (.expr e))
    let ev := if (opt (α := Bool) j "click").getD false then [RAttr.event "click" (js "H('h', false)")] else []
    pure (.element .html tag (as ++ ev) (← list "kids"))
  | _, _, some c, _, _ => do pure (.ifb (js c) (← list "then") (← list "else"))
  | _, _, _, some c, _ => do
    let as ← j.getObjValAs? String "as"
    pure (.each (js c) (some { kind := .pattern, span := ⟨0, 0⟩, text := as }) none
      ((opt (α := String) j "by").map js) (← list "body") (← list "else"))
  | _, _, _, _, some e => do pure (.key (js e) (← list "body"))
  | _, _, _, _, _ => .error "unknown node"

/-- A tree of the store as JSON. -/
partial def treeJ : ATree String → Json
  | .text s => .str s
  | .comment _ => .null
  | .frag cs => Json.arr (cs.map treeJ).toArray
  | .elem n as cs => Json.mkObj [("el", .str n),
      ("attrs", Json.arr (as.map fun (k, v) => Json.arr #[.str k, .str v]).toArray),
      ("kids", Json.arr (cs.map treeJ).toArray)]

/-- The nodes below `n`, in document order. -/
partial def below (st : Store Nat String) (n : Nat) : List Nat :=
  match st n with
  | some r => r.children.flatMap fun c => c :: below st c
  | none => []

/-- The attribute `id` of a node. -/
def idOf (st : Store Nat String) (n : Nat) : Option String :=
  match st n with
  | some { kind := .element _ as, .. } => as.lookup "id"
  | _ => none

/-- The subcommand's function: the mount and the steps, each run from the start with `docRun`. -/
def run (j : Json) : Except String Json := do
  let d ← j.getObjValAs? Nat "doc"
  let s0 ← j.getObjValAs? String "s"
  let ns ← (← j.getObjValAs? (List Json) "template").mapM node
  let steps ← j.getObjValAs? (List Json) "steps"
  let P : SvelteRender.Prog := { snippets := [], comps := [] }
  let scOf (s : String) : Scope Tiny.TV := [("s", .val (.str s))]
  let first ← match SvelteRender.mount P Tiny.ctx 0 64 [] (scOf s0) ns with
    | .ok is => pure is
    | _ => .error "mount"
  let runTo (ups : List (List (SvelteRender.Inst Tiny.TV))) : Except String DSt :=
    let r := docRun (fun _ => 0) (host d) 1 (iOfInstL first) (ups.map iOfInstL)
    if r.stop.isNone then pure r.st else .error "the program did not complete"
  let entry (s : String) (hits : List String) (x : DSt) : Json :=
    Json.mkObj [("s", .str s), ("hits", toJson hits),
      ("nodes", match x.st.toStore.view 200 1 with
        | some (.elem _ _ cs) => Json.arr (cs.map treeJ).toArray
        | _ => .null),
      ("docs", toJson ((below x.st.toStore 1).map x.docs).eraseDups),
      ("outside", toJson [x.docs 1, x.docs 0])]
  let mut s := s0
  let mut cur := first
  let mut ups : List (List (SvelteRender.Inst Tiny.TV)) := []
  let mut x ← runTo []
  let mut out := [entry s [] x]
  for step in steps do
    let hits ← match opt (α := String) step "set", opt (α := String) step "click" with
      | some _, _ => pure []
      | _, some i => do
        match (below x.st.toStore 1).find? (fun n => idOf x.st.toStore n == some i) with
        | some n => pure ((dispatch x 1 n "click").filterMap fun h => idOf x.st.toStore h.1)
        | none => .error s!"no element {i}"
      | _, _ => .error "unknown step"
    s := (opt (α := String) step "set").getD (s ++ String.join hits)
    match SvelteRender.update P Tiny.ctx (ups.length + 1) 64 [] (scOf s) ns cur with
    | .ok is => cur := is
    | _ => .error "update"
    ups := ups ++ [cur]
    x ← runTo ups
    out := out ++ [entry s hits x]
  pure (Json.mkObj [("steps", Json.arr out.toArray)])

/-- `mount-document` (api.mount.other-document). -/
def mountDocument : SvelteCore.Command :=
  { name := "mount-document",
    summary := "mount a fragment into a target in another document, with updates and events (sec-mount)",
    run := run }

end SvelteElements.Pkg18SsrHydration06Doc.Cmd
