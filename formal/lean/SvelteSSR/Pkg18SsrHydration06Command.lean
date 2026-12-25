/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-06: the subcommand `hydrate-api` of
  `svelte-model` (api.hydrate.returns, api.hydrate.options, api.misuse.new,
  api.misuse.legacy-methods). It runs `mountApp` or `hydrate` of `Pkg18SsrHydration06.lean` with
  Strings as values, then `settle` and assignments of exports.

  Input: { "root": comp, "props": {name: text}, "context": null | {key: text},
           "transform": null | "value" | "fulfilled", "method": "mount" | "hydrate" | "new",
           "recover": null | bool, "damage": bool, "sets": [[object, export, text], ...] }

    comp = { "dev": bool, "api4": bool, "exports": [[name, ex], ...], "script": [stm, ...], "body": [node, ...] }
    ex   = { "lit": text } | { "prop": name } | { "st": name } | { "ctx": key }
    stm  = { "setContext": key, "value": ex } | { "throws": [attempt, ...], "error": text }
         | { "new": { "dev": bool, "api4": bool } }
    node = { "text": ex } | { "el": tag, "kids": [node, ...] }
         | { "comp": comp, "props": [[name, ex], ...], "this": name }
         | { "boundary": [node, ...], "onerror": bool, "failed": null | [f, ...] }
    f    = { "text": text } | "error" | { "el": tag, "kids": [f, ...] }

  `new` is `new C(options)` outside any component (`construct`). For `hydrate`, the target holds the server output of the root (`server`, at an attempt that no
  `throws` names, without the `new` statements, with the props and the context), with one more element at its end when `damage` is
  true (hydrate.mismatch.trailing). `transform` puts `T:` before the text of an error. `object` is "return", or the name of a
  variable of `bind:this`.

  Output: { "error": { "user": text } | { "code": code }, "warnings": [code, ...] } or
  { "warnings": [...], "recovered": bool, "events": [event, ...], "objects": [object, ...],
    "dom": [tree, ...], "after": [{ "dom": tree, "read": text }, ...] }: the steps of the boundary tasks,
  the DOM after them, the returned object and the variables of `bind:this` with the value of their exports
  and the result of calling `$set`, `$on` and `$destroy`, and, after each assignment, the DOM and
  the value read back.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Pkg18SsrHydration06Audit

namespace SvelteSSR.Pkg18SsrHydration06.Cmd

open Lean SvelteSSR.Pkg18SsrHydration06
open SvelteRender.Comp (TF OnErr BEv)

/-- The member `k`, when it is there. -/
def opt {α : Type} [FromJson α] (j : Json) (k : String) : Option α := (j.getObjValAs? α k).toOption

/-- The member `k` as JSON, when it is there and not null. -/
def member (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption.filter (!·.isNull)

/-- An expression. -/
def ex (j : Json) : Except String (Ex String) :=
  match opt (α := String) j "lit", opt (α := String) j "prop", opt (α := String) j "st", opt (α := String) j "ctx" with
  | some v, _, _, _ => .ok (.lit v)
  | _, some n, _, _ => .ok (.prop n)
  | _, _, some n, _ => .ok (.st n)
  | _, _, _, some k => .ok (.ctx k)
  | _, _, _, _ => .error "unknown expression"

/-- The compile options. -/
def fl (j : Json) : Fl := ⟨(opt j "dev").getD false, (opt j "api4").getD false⟩

/-- A statement of a script. -/
def stm (j : Json) : Except String (Stm String) :=
  match opt (α := String) j "setContext", opt (α := List Nat) j "throws", member j "new" with
  | some k, _, _ => do pure (.setCtx k (← ex (← j.getObjVal? "value")))
  | _, some at_, _ => do pure (.throws at_ (← j.getObjValAs? String "error"))
  | _, _, some c => pure (.construct (fl c))
  | _, _, _ => .error "unknown statement"

/-- A node of a `failed` snippet. -/
partial def ft (j : Json) : Except String Ft :=
  match j with
  | .str _ => .ok .err
  | _ => match opt (α := String) j "text", opt (α := String) j "el" with
    | some t, _ => .ok (.text t)
    | _, some tag => do pure (.el tag (← ((opt (α := List Json) j "kids").getD []).mapM ft))
    | _, _ => .error "unknown node of a failed snippet"

/-- Pairs of a name and an expression. -/
def exs (j : Json) (k : String) : Except String (List (String × Ex String)) :=
  ((opt (α := List (String × Json)) j k).getD []).mapM fun p => do pure (p.1, ← ex p.2)

/-- The exports and the script of a component. -/
def compOf (j : Json) : Except String (Fl × List (String × Ex String) × List (Stm String)) := do
  pure (fl j, ← exs j "exports", ← ((opt (α := List Json) j "script").getD []).mapM stm)

/-- A node of a template. -/
partial def tm (j : Json) : Except String (Tm String) :=
  match member j "text", opt (α := String) j "el", member j "comp",
    opt (α := List Json) j "boundary" with
  | some e, _, _, _ => do pure (.text (← ex e))
  | _, some tag, _, _ => do pure (.el tag (← ((opt (α := List Json) j "kids").getD []).mapM tm))
  | _, _, some c, _ => do
    let (f, es, ss) ← compOf c
    pure (.comp f (← exs j "props") es ss (← ((opt (α := List Json) c "body").getD []).mapM tm) (opt j "this"))
  | _, _, _, some b => do
    let failed ← match opt (α := List Json) j "failed" with
      | some fs => some <$> fs.mapM ft
      | none => pure none
    pure (.boundary (if (opt j "onerror").getD false then .returns else .absent) failed (← b.mapM tm))
  | _, _, _, _ => .error "unknown node"

/-- What the tests write for an error. -/
def showE : Er String → String
  | .user v => v
  | .svelte c => "code " ++ c

/-- A shown tree. -/
partial def ht : HT → Json
  | .text s => .str s
  | .el tag kids => Json.mkObj [("el", .str tag), ("kids", Json.arr (kids.map ht).toArray)]

/-- An error. -/
def errJ : Er String → Json
  | .user v => Json.mkObj [("user", .str v)]
  | .svelte c => Json.mkObj [("code", .str c)]

/-- The steps of the boundary tasks that a program can observe: the calls of `onerror`, the values
    that `failed` gets. -/
def evJ : BEv (Er String) → Option Json
  | .onerror v _ => some (Json.arr #["onerror", .str (showE v)])
  | .failed v _ => some (Json.arr #["failed", .str (showE v)])
  | _ => none

/-- The result of a call. -/
def callJ : CallRes → Json
  | .notDefined => .null
  | .threw c => .str c
  | .user => .str "user"
  | .v4 => .str "v4"

/-- One more element between the last node of the content and the end marker of the root, which must be
    detected as a mismatch (hydrate.mismatch.trailing). -/
def damage (target : List DN) : List DN :=
  target.dropLast ++ .el 0 "del" [] :: target.drop (target.length - 1)

/-- A script without its `new` statements, which the generated tests run in the browser only. -/
def dropNew (ss : List (Stm String)) : List (Stm String) :=
  ss.filter fun | .construct _ => false | _ => true

/-- The template that the server renders. -/
partial def onServer : Tm String → Tm String
  | .text e => .text e
  | .el tag kids => .el tag (kids.map onServer)
  | .comp f ps es ss b this => .comp f ps es (dropNew ss) (b.map onServer) this
  | .boundary oe failed b => .boundary oe failed (b.map onServer)

/-- The subcommand's function. -/
def run (j : Json) : Except String Json := do
  let rj ← j.getObjVal? "root"
  let (f, es, ss) ← compOf rj
  let r : Root String := ⟨f, es, ss, ← ((opt (α := List Json) rj "body").getD []).mapM tm⟩
  let strs (k : String) : Option (List (String × String)) :=
    (opt (α := List (String × String)) j k)
  let tr (e : Er String) : Er String := .user ("T:" ++ showE e)
  let o : Opts String :=
    { props := (strs "props").getD [], context := strs "context",
      transformError := match opt (α := String) j "transform" with
        | some "value" => some fun e => .value (tr e)
        | some "fulfilled" => some fun e => .fulfilled (tr e)
        | _ => none }
  let env : Env String := ⟨"", 0⟩
  let objects (x : App String) : List (String × Obj) := ("return", x.ret) :: refs x
  let finish (x0 : App String) (ws : List String) (recovered : Bool) : Except String Json := do
    let (x, evs) := settle o showE x0
    let mut y := x
    let mut out : List Json := []
    for s in (opt (α := List Json) j "sets").getD [] do
      let [n, k, v] : List String ← fromJson? s | .error "an assignment has three texts"
      match (objects y).lookup n with
      | none => .error s!"no object {n}"
      | some obj =>
        y := setP y obj k v
        out := out ++ [Json.mkObj [("dom", Json.arr ((y.dom "" id).map ht).toArray),
          ("read", toJson (readP "" y obj k))]]
    pure (Json.mkObj [("warnings", toJson ws), ("recovered", toJson recovered),
      ("events", Json.arr (evs.filterMap evJ).toArray),
      ("objects", Json.arr ((objects x).map fun p => Json.mkObj [("name", .str p.1),
        ("exports", Json.arr ((p.2.props.filterMap fun q =>
          (readP "" x p.2 q.1).map fun v => Json.arr #[.str q.1, .str v])).toArray),
        ("calls", Json.arr (legacyNames.map fun m => callJ (p.2.call m)).toArray)]).toArray),
      ("dom", Json.arr ((x.dom "" id).map ht).toArray), ("after", Json.arr out.toArray)])
  let failed (e : Er String) (ws : List String) : Json :=
    Json.mkObj [("error", errJ e), ("warnings", toJson ws)]
  match ← j.getObjValAs? String "method" with
  | "mount" => match mountApp env o r {} with
    | .ok x => finish x [] false
    | .error e => pure (failed e [])
  | "new" => match construct env o r {} with
    | .threw e => pure (failed e [])
    | .instance_ x => finish x [] false
    | .implDefined => .error "new C() in production mode is implementation-defined"
  | "hydrate" => do
    let target ← match mountApp { env with attempt := 1000 } o
        { r with script := dropNew r.script, body := r.body.map onServer } {} with
      | .ok x => pure (server "" id x)
      | .error _ => .error "the server rendering fails"
    let target := if (opt j "damage").getD false then damage target else target
    match hydrate env o (opt j "recover") none r target {} with
    | .returned x ws ri => finish x ws ri.isSome
    | .threw e ws => pure (failed e ws)
  | m => .error s!"unknown method {m}"

/-- `hydrate-api` (sec-hydrate, sec-imperative-api-misuse). -/
def hydrateApi : SvelteCore.Command :=
  { name := "hydrate-api",
    summary := "mount or hydrate components with exports, context, boundaries and new (sec-hydrate, sec-imperative-api-misuse)",
    run := run }

end SvelteSSR.Pkg18SsrHydration06.Cmd
