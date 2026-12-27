/-
  Annex D.6 (SvelteRender), package 21-stdlib-motion-14: the command
  `svelte-model pkg-21-stdlib-motion-14-keys` (sec-annex-d-core-executable), which runs `runKeys` and the
  page model with `keyWorld`, the definitions of the theorems about `createAttachmentKey`.

  Input: an array of `{"calls": [Call], "tmpl": Tmpl, "vars": [[name, text]], "ops": [Op]}`. A `Call` is `["key"]`
  (`createAttachmentKey()`), `["symbol", description | null]` or `["for", key]`; `tmpl`, `vars` and `ops` are those of
  the command `component-attachments`, where the property `@res<n>` (one digit) of a spread object stands for a property
  whose key is the result of the call `n`.

  Output, for each input: the `typeof` of the results, for each result the number of the first equal one, and
  the steps of the page, with the calls and the attributes of the elements.
-/
import SvelteRender.Pkg21StdlibMotion14
import SvelteRender.Pkg14ElementDirectives08Command

namespace SvelteRender.Pkg21StdlibMotion14.Cmd

open SvelteCore Lean SvelteRender.Tiny
open SvelteRender.Pkg14ElementDirectives08
open SvelteRender.Pkg14ElementDirectives05 (valueOf showErr)

/-- The property key that a name of a spread object stands for. -/
def nameKey (res : List JV) (s : String) : JV :=
  match s.toList with
  | ['@', 'r', 'e', 's', c] => res.getD (c.toNat - '0'.toNat) .undef
  | _ => .str s

/-- The own properties of a value that is spread. -/
def props (res : List JV) : TV → List (JV × TV)
  | .obj kvs => kvs.map (fun q => (nameKey res q.1, q.2))
  | _ => []

/-- The page model of an input: the calls have been made in a new realm. -/
def worldOf (calls : List Op) : World TV Nat :=
  let r := runKeys ⟨[], []⟩ calls
  keyWorld (world false) r.2 (props r.1)

/-- A call of the input. -/
def callOf (j : Json) : Except String Op := do
  match ← (← nth j 0).getStr? with
  | "key" => pure .createKey
  | "symbol" => match ← nth j 1 with
    | .null => pure (.symbol none)
    | d => pure (.symbol (some (← d.getStr?)))
  | "for" => pure (.symbolFor (← (← nth j 1).getStr?))
  | k => throw s!"call {k}"

/-- The output for one input. -/
def runOne (j : Json) : Except String Json := do
  let calls ← (← (← j.getObjVal? "calls").getArr?).toList.mapM callOf
  let res := (runKeys ⟨[], []⟩ calls).1
  let W := worldOf calls
  let T ← tmplOf (← j.getObjVal? "tmpl")
  let vars : List (String × String) ← fromJson? (← j.getObjVal? "vars")
  let sc : Scope TV ← vars.mapM (fun (n, t) => do pure (n, Bind.val (← valueOf t)))
  let as ← (← (← j.getObjVal? "ops").getArr?).toList.mapM actOf
  let page := fun k => run W false .runes T sc 0 calls.length (as.take k)
  let steps := (List.range (as.length + 1)).map (fun k =>
    let (p, outs) := page k
    let before := match k with
      | 0 => 0
      | k + 1 => (page k).1.log.length
    let throws := match outs.getLast? with
      | some (some (.js v)) => Json.str (showErr v)
      | some (some (.model m)) => Json.str m
      | _ => Json.null
    Json.mkObj [("calls", Json.arr ((p.log.drop before).flatMap showEntry).toArray), ("throws", throws),
      ("hosts", Json.arr (if p.phase == .shown then ((p.hosts.zip p.tmpl.hosts).zipIdx.map (showHost W p)).toArray else #[]))])
  pure (Json.mkObj [("typeof", toJson (res.map JV.typeOf)), ("first", toJson (res.map (fun v => res.idxOf v))),
    ("steps", Json.arr steps.toArray)])

/-- The command of the attachment keys (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-21-stdlib-motion-14-keys"
     summary := "the results of createAttachmentKey, Symbol and Symbol.for, and elements that spread objects with them as keys (Annex D.6, package 21-stdlib-motion-14)"
     run := fun j => do pure (.arr (← (← j.getArr?).mapM runOne)) }]

end SvelteRender.Pkg21StdlibMotion14.Cmd
