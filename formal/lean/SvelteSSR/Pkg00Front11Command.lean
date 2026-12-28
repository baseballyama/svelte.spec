/-
  Annex D.7 (SvelteSSR), work package 00-front-11: the commands `whole-component` and
  `render-core` of `svelte-model`
  (conformance.runtime.client, conformance.profile.ssr, conformance.profile.hydration).

  Input: { "app": app, "ops": [op, ...] }, in the JSON form that Lean derives from `App` and `Op`.

  Output: { "body": html, "server": html, "client": trace, "hydrate": trace, "ended": bool }. `body` is the
  text of `render` with the markers of the model, and `server` the same without comments. `client` is the trace
  of `runClient`, and `hydrate` that of `runHydrate` on the nodes that the HTML parser makes of `body`. Each step
  of a trace has the side effects ("log") and the children of the target after it ("html", without comments).
  `ended` is false if a flush reached its bound. An error is reported if the machine does not cover the component
  (`App.ok`).

  The command `render-core` takes the input of `render` (`main`, `components`, `steps`), and gives the strings
  `body` and `head` that `render` returns for the first step (`Core.renderCore`), and the same without comments
  ("plainBody", "plainHead"); "covered" says whether the hypotheses of `Core.render_profile` hold.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteSSR.Exe
import SvelteSSR.Pkg00Front11
import SvelteSSR.Pkg00Front11Api

namespace SvelteSSR.Pkg00Front11.Cmd

open Lean SvelteSSR SvelteSSR.Pkg00Front23
open SvelteRender (Ns)

deriving instance FromJson for Val
deriving instance FromJson for Ns
deriving instance FromJson for Un
deriving instance FromJson for Exp
deriving instance FromJson for Act
deriving instance FromJson for Kind
deriving instance FromJson for Stmt

/-- The name of an element: a string is one of the HTML namespace. -/
instance : FromJson EName where
  fromJson? j := match j with
    | .str s => .ok s
    | _ => do pure ⟨← j.getObjValAs? Ns "ns", ← j.getObjValAs? String "name"⟩

/-- A string is a name of the source. -/
instance : FromJson TagName where
  fromJson? j := match j with
    | .str s => .ok (.lit s)
    | _ => match j.getObjVal? "name" with
      | .ok _ => TagName.lit <$> fromJson? j
      | .error _ => .ok (.item ((j.getObjValAs? Ns "ns").toOption.getD .html))

/-- A handler. -/
instance : FromJson (Hnd (List Act)) where
  fromJson? j := do pure ⟨← j.getObjValAs? String "type", (j.getObjValAs? Bool "cap").toOption.getD false, ← j.getObjValAs? (List Act) "fn"⟩

/-- The handlers of an element: nothing, a list of handlers, or the function of an `onclick`. -/
instance (priority := high) : FromJson (List (Hnd (List Act))) where
  fromJson? j := match j with
    | .null => .ok []
    | _ => match fromJson? (α := Array (Hnd (List Act))) j with
      | .ok hs => .ok hs.toList
      | .error _ => do pure [⟨"click", false, ← fromJson? (α := List Act) j⟩]

deriving instance FromJson for Target
deriving instance FromJson for Event

deriving instance FromJson for Tm
deriving instance FromJson for App
deriving instance FromJson for Op

/-- A value, as `console.log` gets it. -/
def val : Val → Json
  | .undef => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .list xs => .arr (xs.map fun n => Json.num (n : Nat)).toArray
  | .prom _ => .str "[object Promise]"

mutual
/-- The text content of a node. -/
def textN : DNode Unit → Str
  | .text d => d
  | .element _ _ _ _ cs => textL cs
  | _ => []

/-- The text content of nodes. -/
def textL : List (DNode Unit) → Str
  | [] => []
  | n :: ns => textN n ++ textL ns
end

/-- A side effect: the arguments of its call of `console.log`. -/
def ev : Ev → Json
  | .log _ l v => .arr #[.num l, val v]
  | .pre _ l => .arr #[.num l, .str "pre"]
  | .run _ l d => .arr #[.num l, .str (String.ofList (textL d))]
  | .stop _ l => .arr #[.num l, .str "stop"]

/-- A trace. -/
def trace (t : Trace) : Json :=
  .arr (t.map fun s => Json.mkObj
    [("log", .arr (s.1.map ev).toArray), ("html", .str (String.ofList (serList (stripList s.2))))]).toArray

/-- Whether every flush ended. -/
def ended : List Op → St → Bool
  | [], _ => true
  | o :: os, st =>
    (match o, st.tree with
      | .flush k, some n => (flushN k st.S n).2
      | _, _ => true) && ended os (o.run st).1

/-- Run a component. -/
def run (j : Json) : Except String Json := do
  let p ← (← j.getObjVal? "app") |> fromJson? (α := App)
  let ops ← (← j.getObjVal? "ops") |> fromJson? (α := List Op)
  unless p.ok do throw "not covered: the machine leaves out what this component does (App.ok)"
  let body := render SvelteSSR.Cmd.modelMarkers p
  let c := runClient p ops
  match runHydrate SvelteSSR.Cmd.modelMarkers p (parseHtml body) ops with
  | none => throw "hydration does not match the server output"
  | some h =>
    pure <| Json.mkObj
      [("body", .str (String.ofList body)),
       ("server", .str (String.ofList (serList (stripList (parseHtml (L := Unit) body))))),
       ("client", trace c.2), ("hydrate", trace h.2), ("ended", .bool (ended ops (mountApp p).1))]

/-- The command. -/
def command : SvelteCore.Command :=
  ⟨"whole-component", "a whole component: mount, events, flushes, unmount, server rendering and hydration on one trace", run⟩

/-- The markup without comments, as the HTML parser reads it. -/
def plainHtml (s : String) : Json := .str (String.ofList (serList (stripList (parseHtml (L := Unit) s.toList))))

/-- Whether the hypotheses of `Core.render_profile` hold for the first step. -/
def covered (lw : SvelteSSR.Cmd.Lowered) (sc : SvelteRender.Scope SvelteRender.Tiny.TV) : Bool :=
  match SvelteRender.mount (hoistP lw.prog) SvelteSSR.Cmd.tinyS.srv 0 lw.fuel [] sc (hoistF lw.body) with
  | .ok is =>
    let out : List (DNode Unit) := srvOfL SvelteSSR.Cmd.modelMarkers is
    tadmList (hoistF lw.body) && progAdmB (hoistP lw.prog) && SvelteRender.Inst.healthyL is &&
      wfList .html (rootOut SvelteSSR.Cmd.modelMarkers .root (dStripL out)) &&
      Pkg18SsrHydration02.topList (Core.titleLast (dHeadL SvelteSSR.Cmd.modelMarkers out))
  | .error _ => false

/-- `render` for a program of the core language. -/
def runCore (j : Json) : Except String Json := do
  let lw ← SvelteSSR.Cmd.lowerInput j
  let sc ← match lw.scopes with
    | sc :: _ => pure sc
    | [] => throw "no step"
  match Core.renderCore lw.prog SvelteSSR.Cmd.tinyS SvelteSSR.Cmd.modelMarkers lw.fuel sc lw.body with
  | .ok ⟨.ok r, .ok r'⟩ =>
    if r.head == r'.head && r.body == r'.body then
      pure <| Json.mkObj [("body", .str r.body), ("head", .str r.head), ("plainBody", plainHtml r.body),
        ("plainHead", plainHtml r.head), ("covered", .bool (covered lw sc))]
    else throw "reading and awaiting differ"
  | _ => throw "the component throws"

/-- The command. -/
def coreCommand : SvelteCore.Command :=
  ⟨"render-core", "the body and the head that render returns for a program of the core language", runCore⟩

end SvelteSSR.Pkg00Front11.Cmd
