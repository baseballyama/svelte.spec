/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-04: the subcommand `hydrate-fail` of
  `svelte-model` (sec-mount, sec-hydrate, sec-hydration-mismatch). It runs `mount` or `hydrate` of
  `Pkg18SsrHydration04.lean`, then the waiting content, the flush, events and assignments.

  Input: { "dev": bool, "method": "mount" | "hydrate", "intro": null | bool, "recover": null | bool,
           "template": [node, ...], "other": null | [node, ...], "cells": [[name, text], ...],
           "pre": [tree, ...], "post": [tree, ...], "target": "output" | "wrapped" | "none",
           "trailing": [tree, ...], "insert": null | { "after": tag, "node": tree }, "anchor": bool,
           "sets": [[name, text], ...] }

    node = { "text": ex } | { "html": val } | { "el": tag, "in"?: "local" | "global", "kids": [node, ...] }
         | { "on": target, "h": label } (a click) | { "eff": label } | { "say": text }
         | { "throws": text, "at": [n, ...] } | { "misuse": code, "at": [n, ...] }
         | { "each": [[node, ...], ...], "dupAt": [n, ...] } | { "if": [[node, ...], ...], "sel": val }
         | { "comp": [node, ...] } | { "bound": [node, ...], "failed": text } | { "wait": [node, ...] }
    ex   = val | { "cell": name }
    val  = { "server": v, "client"?: [v, ...] }: the value on the server, and at each instantiation of the
           root by the call (the last one is also that of later ones; default: as on the server)
    tree = text | { "el": tag, "kids"?: [tree, ...] } | { "comment": true }

  `n` counts the instantiations of the root by the call, from 0. For `hydrate`, the target holds
  `pre`, the server output of `template` ("output"; "wrapped": in a `div`; "none": nothing), with
  `trailing` before its end marker and with `insert` after the first element with the tag, and `post`;
  for `mount`, `pre` and `post`, the component being inserted before `post` when `anchor` is true.
  `other` is a component that is mounted elsewhere before.

  Output: { "error"?: { "user": text } | { "code": code }, "warnings": [code, ...], "log": [text, ...],
    "sync": [tree, ...], "dom": [tree, ...], "old": bool, "events": [label, ...], "ran": [label, ...],
    "intros": [tag, ...], "after": [{ "dom": [tree, ...], "evals": n }, ...],
    "unmounted"?: { "dom": [tree, ...], "events": [label, ...] } }: the children of the target after the call
  ("sync") and after the waiting content settled ("dom"), without markers and empty texts; whether an
  old child of the target is still one ("old"); the handlers that a click on a child of the body
  runs; what the flush runs; after each assignment, the children and the number of text effects that
  ran; the children and the handlers after the returned instance was destroyed.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Pkg18SsrHydration04Server

namespace SvelteSSR.Pkg18SsrHydration04.Cmd

open Lean SvelteSSR.Pkg18SsrHydration04

/-- The member `k`, when it is there. -/
def opt {α : Type} [FromJson α] (j : Json) (k : String) : Option α := (j.getObjValAs? α k).toOption

/-- The member `k` as JSON, when it is there and not null. -/
def member (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption.filter (!·.isNull)

/-- A value: on the server (`none`), or at an instantiation of the root. -/
def valOf {α : Type} [FromJson α] (at_ : Option Nat) (j : Json) : Except String α := do
  let s : α ← j.getObjValAs? α "server"
  match at_, opt (α := List α) j "client" with
  | some n, some l => pure ((l[n]?).getD (l.getLast?.getD s))
  | _, _ => pure s

/-- Whether something happens at an instantiation. -/
def happens (at_ : Option Nat) (j : Json) (k : String) : Bool :=
  match at_ with
  | some n => ((opt (α := List Nat) j k).getD []).contains n
  | none => false

/-- The nodes of a template at an instantiation. -/
partial def tms (at_ : Option Nat) (js : List Json) : Except String (List Tm) := do
  pure (← js.mapM (tm at_)).flatten
where
  /-- A node, which may be absent at an instantiation. -/
  tm (at_ : Option Nat) (j : Json) : Except String (List Tm) := do
    let kids (k : String) : Except String (List Tm) := do tms at_ (← j.getObjValAs? (List Json) k)
    if let some e := member j "text" then
      match opt (α := String) e "cell" with
      | some c => pure [.text (.cell c)]
      | none => pure [.text (.lit (← valOf at_ e))]
    else if let some e := member j "html" then pure [.html (← valOf at_ e)]
    else if let some tag := opt (α := String) j "el" then
      pure [.el tag ((opt (α := String) j "in").map (· == "global")) (← kids "kids")]
    else if let some g := opt (α := String) j "on" then do
      let g ← match g with
        | "window" => pure Glob.window
        | "document" => pure Glob.document
        | "body" => pure Glob.body
        | _ => .error s!"unknown target {g}"
      pure [.on g "click" (← j.getObjValAs? String "h")]
    else if let some h := opt (α := String) j "eff" then pure [.eff h]
    else if let some s := opt (α := String) j "say" then pure [.say s]
    else if let some v := opt (α := String) j "throws" then
      pure (if happens at_ j "at" then [.throws (.user v)] else [])
    else if let some c := opt (α := String) j "misuse" then
      pure (if happens at_ j "at" then [.throws (.svelte c)] else [])
    else if let some items := opt (α := List (List Json)) j "each" then do
      let items' ← items.mapM (tms at_)
      let ks := (List.range items.length).map toString
      pure [.block 0 (items'.flatten ++ [.keys (if happens at_ j "dupAt" then ks.map (fun _ => "0") else ks)])]
    else if let some bs := opt (α := List (List Json)) j "if" then do
      let sel : Nat ← valOf at_ (← j.getObjVal? "sel")
      pure [.block sel (← tms at_ ((bs[sel]?).getD []))]
    else if (member j "comp").isSome then pure [.comp (← kids "comp")]
    else if (member j "bound").isSome then pure [.bound (← kids "bound") (← j.getObjValAs? String "failed")]
    else if let some js := opt (α := List Json) j "wait" then
      -- the content is rendered again in the next instantiation, whose number it does not change
      pure [.wait (← tms at_ js) (← tms (at_.map (· + 1)) js)]
    else .error s!"unknown node {j.compress}"

/-- A tree given by the test. -/
partial def htOf (j : Json) : Except String HT :=
  match j with
  | .str s => .ok (.text s)
  | _ => match opt (α := String) j "el" with
    | some tag => do pure (.el tag (← ((opt (α := List Json) j "kids").getD []).mapM htOf))
    | none => .ok .other

/-- Insert a tree after the first element with a tag. -/
partial def insertAfter (tag : String) (x : HT) : List HT → List HT × Bool
  | [] => ([], false)
  | .el t ks :: r =>
    if t == tag then (.el t ks :: x :: r, true)
    else
      let (ks', d) := insertAfter tag x ks
      if d then (.el t ks' :: r, true)
      else let (r', d) := insertAfter tag x r; (.el t ks :: r', d)
  | t :: r => let (r', d) := insertAfter tag x r; (t :: r', d)

/-- The shown trees, without markers and empty texts. -/
partial def domJ (ts : List DT) : Json :=
  Json.arr (ts.filterMap fun
    | .text _ s => if s == "" then none else some (.str s)
    | .el _ tag ks => some (Json.mkObj [("el", .str tag), ("kids", domJ ks)])
    | _ => none).toArray

/-- An error. -/
def errJ : Exc → Json
  | .user v => Json.mkObj [("user", .str v)]
  | .svelte c => Json.mkObj [("code", .str c)]

/-- The handlers that a click on a child of the body runs, in the order of its propagation. -/
def click (st : St) : List String :=
  dispatch .body "click" st ++ dispatch .document "click" st ++ dispatch .window "click" st

/-- The subcommand's function. -/
def run (j : Json) : Except String Json := do
  let js (k : String) : List Json := (opt (α := List Json) j k).getD []
  let dev := (opt j "dev").getD false
  let cells := (opt (α := List (String × String)) j "cells").getD []
  let val : String → String := fun c => (cells.lookup c).getD ""
  let mut st : St := ({ cells := val } : St).target "aside"
  if let some o := opt (α := List Json) j "other" then
    let (s, r) := mount ⟨true, dev⟩ 0 none (← tms (some 0) o) st
    if r.toOption.isNone then .error "the other component throws"
    st := { (flush s).1 with log := [], warns := [] }
  let p := st.len
  let t := js "template"
  let hts (k : String) : Except String (List HT) := (js k).mapM htOf
  let method ← j.getObjValAs? String "method"
  let output : List HT ← if method == "mount" then pure [] else do
    let c := serveL val (← tms none t)
    let c ← match member j "insert" with
      | some i => do
        let (c, d) := insertAfter (← i.getObjValAs? String "after") (← htOf (← i.getObjVal? "node")) c
        if d then pure c else .error "no element to insert after"
      | none => pure c
    let c := .start 0 :: c ++ (← hts "trailing") ++ [.stop]
    match ← j.getObjValAs? String "target" with
    | "output" => pure c
    | "wrapped" => pure [.el "div" c]
    | "none" => pure []
    | x => .error s!"unknown target {x}"
  st := loadL p ((← hts "pre") ++ output) (st.target "div")
  let anchor := if method == "mount" && (opt j "anchor").getD false then some st.len else none
  st := loadL p (← hts "post") st
  let old := st.kids p
  let first ← tms (some 0) t
  let again ← tms (some 1) t
  let (s1, r) := match method with
    | "mount" => mount ⟨(opt j "intro").getD true, dev⟩ p anchor first st
    | _ => hydrate dev (opt j "intro") (opt j "recover") p first
        (if (findStart (children st p)).isNone then first else again) st
  let s2 := settleAll 50 s1
  let (s3, q) := flush s2
  let mut s := s3
  let mut after : List Json := []
  for (c, v) in (opt (α := List (String × String)) j "sets").getD [] do
    s := assign c v s
    after := after ++ [Json.mkObj [("dom", domJ (children s p)), ("evals", toJson (evals c s))]]
  pure (Json.mkObj ([
    ("warnings", toJson s2.warns), ("log", toJson s2.log), ("sync", domJ (children s1 p)),
    ("dom", domJ (children s2 p)), ("old", .bool ((s2.kids p).any old.contains)),
    ("events", toJson (click s3)),
    ("ran", toJson (q.filterMap fun | .user h => some h | .intro _ => none)),
    ("intros", toJson (q.filterMap introOf)), ("after", Json.arr after.toArray)] ++
    match r with
    | .error e => [("error", errJ e)]
    | .ok r =>
      let u := s.destroy r
      [("unmounted", Json.mkObj [("dom", domJ (children u p)), ("events", toJson (click u))])]))

/-- `hydrate-fail` (sec-mount, sec-hydrate). -/
def hydrateFail : SvelteCore.Command :=
  { name := "hydrate-fail",
    summary := "failed mounts, failed hydration and the recovery, on a node store with effects (sec-mount, sec-hydrate)",
    run := run }

end SvelteSSR.Pkg18SsrHydration04.Cmd
