/-
  Annex D.7 (SvelteSSR), work package 00-front-27: the hypotheses of the theorems can hold, and the machine does what packages 00-front-25 and
  00-front-26 left open.
-/
import SvelteSSR.Pkg00Front27Batch
import SvelteSSR.Pkg00Front27Hand
import SvelteSSR.Pkg00Front27Hydrate
import SvelteSSR.Pkg00Front27Command
import SvelteSSR.Pkg00Front27Same

namespace SvelteSSR.Pkg00Front27.Examples

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (Part HA)
open SvelteSSR.Pkg00Front26 (throwE)

/-- A text. -/
def tx (s : String) : Yz := .text (.lit (.str s))
/-- A number. -/
def nu (n : Nat) : Exp := .lit (.num n)

/-- `let x = $state(0)`; a button that adds 1 to `x`; a boundary with `<i onclick={() => { log(5, x); fail(8) }}>`, an input bound to `x`, and an
    exception if `x` is 1; its `failed` snippet has a button that calls `reset`; and an `{#await}`. -/
def app : AppZ where
  props := []
  script := [.state (nu 0), .eff .user 1 [.log 2 (.var 0)] true]
  body := [.el "b" [.on "click" false [.set 0 (.add (.var 0) (nu 1))]] [],
    .boundary [.el "i" [.on "click" false [.log 5 (.var 0), .fail 8]] [tx "in"], .ifb (.eq (.var 0) (nu 1)) [.text (throwE (nu 7))] []]
      (some [.log 3 (.var 1)]) true [.el "u" [.on "click" false [.set 2 (nu 1)]] [.text (.var 1)]] false [],
    .await (.lit (.prom 1)) [tx "wait"] [.text (.var 1)] [tx "bad"] true]

/-- What a step logs (without what the effects see), its HTML, and the outcome. -/
def shows (hy : Bool) (p : AppZ) (ops : List OpZ) : List (List Nat × String × Option Pkg00Front26.Halt) :=
  (runZ hy true p ops).2.map fun s => (s.s.evs.map fun | .log _ l _ | .pre _ l | .run _ l _ | .stop _ l => l, String.ofList (serList s.s.body), s.halt)

/-- A click on an element. -/
def click (i : Nat) : OpZ := .event ⟨.el i, "click", true⟩
/-- A flush. -/
def fl : OpZ := .flush 8

/-- The state after `mount`, a flush, a click on `<i>`, and one on `<b>`. -/
def z0 : StZ := (runZ false true app [fl, click 1, click 0]).1

-- `ReachedZ`, `settled_z`, `client_all_z`, `client_unmount_z`, `client_batches_z`: the flush returns, with the boundary in `failed`
example (ops : List OpZ) : ReachedZ false true app (runZ false true app ops).1 := reachedZ_ops _ .start
#guard (opZ fl z0).1.w.dead == false && (opZ fl z0).1.w.halt == none && (Pkg00Front26.flushE 8 8 z0.w).halt == none
-- `client_event_z`, `client_write_z`, `client_event_source_z`
#guard z0.w.dead == false && z0.w.halt == none && smallYL app.body
-- a handler that throws is not taken by the boundary around its element, and the machine goes on
#guard (fireZ (runZ false true app [fl]).1 ⟨.el 1, "click", true⟩).parts.any (·.err.isSome)
#guard (z0.y.body, z0.w.halt) == ((runZ false true app [fl]).1.y.body, none)
-- `client_mount_z`: the creation of a component without exceptions and `{#await}` has no event for a boundary
#guard !Pkg00Front26.loud (Pkg00Front22.inst (({ app with body := app.body.take 1 } : AppZ).prog false true).lower.tm [] [] .empty).evs
-- `client_batches_z`: the first batch throws nothing
#guard (Pkg00Front26.roundsE 8 { app.mount false true with t := (app.mount false true).t.map openM, seen := some (app.mount false true).prev }).1.halt == none
#guard Pkg00Front26.allCalm (Pkg00Front26.roundsE 8 { app.mount false true with t := (app.mount false true).t.map openM, seen := some (app.mount false true).prev }).2 (app.mount false true)
-- `hydrate_mount_z`, `hydrate_html_z`, `hydrate_settled_z`, `render_source_z`
#guard decide (ReadBackZ SvelteSSR.Cmd.modelMarkers true app)
#guard (match renderZ SvelteSSR.Cmd.modelMarkers true app with | .ok _ => true | .error _ => false)
#guard (match renderZ SvelteSSR.Cmd.modelMarkers true { app with body := [.text (throwE (nu 3))] } with | .ok _ => none | .error v => some v) == some (.num 3)

/-- `app` with a pending snippet, which the hydrated component shows first. -/
def pendApp : AppZ := { app with body := app.body.map fun
  | .boundary kids o hf f _ _ => .boundary kids o hf f true [tx "soon"]
  | t => t }

-- `hydrate_agrees_z`: the two runs start with other content, and after the same operations and a flush they have the same values, in the
-- boundary that failed too; with other operations they have not
#guard (startZ (pendApp.mount true true)).1.y.body != (startZ (pendApp.mount false true)).1.y.body
#guard Cmd.agrees true pendApp [fl, click 1, click 0, fl, .settle 1 true (.num 4), .micro 9, fl] (startZ (pendApp.mount true true)).1
  (startZ (pendApp.mount false true)).1 == [true, true, true]
#guard !agree true pendApp (runZ true true pendApp [fl, click 0, fl]).1.w.S (runZ false true pendApp [fl]).1.w.S

-- `value_ok`: an expression without the marks of the translation, in a scope of signals
#guard fields (.add (.var 0) (nu 1))
example : Plain [.get ([], 0), .lit (.num 1)] := by
  intro G c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  · rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · cases hc
example (S : Sto) : Pkg00Front26.RhoOk S [.get ([], 0)] [⟨0, none⟩] := by
  intro i x h
  match i, h with
  | 0, h => cases h; exact Pkg00Front26.tidy_none _ _

/-- A user effect copies `x` to the value that an `{#await}` waits for, and a second effect only logs. The then clause logs when it is created. -/
def eagerApp : AppZ where
  props := []
  script := [.state (nu 0), .state (nu 5), .eff .user 1 [.log 4 (.var 0), .set 1 (.add (nu 5) (.var 0))] false, .eff .user 2 [.log 3 (.var 0)] false]
  body := [.el "b" [.on "click" false [.set 0 (.add (.var 0) (nu 1))]] [],
    .await (.var 1) [tx "wait"] [.key (.var 2) [.comp [] [.log 9 (.var 2)] [.text (.var 2)]]] [] false]

-- the `{#await}` runs again before the next user effect (9 is before 2), and the document changes at the commit
#guard (runZ false true eagerApp [fl, click 0, fl]).2.getLast?.map (fun s => (s.s.evs.map fun | .log _ l _ | .pre _ l | .run _ l _ | .stop _ l => l,
  String.ofList (serList s.s.body))) == some ([1, 4, 9, 2, 3], "<b></b>6")

/-- Two effects change the second block and then the first one. The branches have an `onDestroy`. -/
def orderApp : AppZ where
  props := []
  script := [.state (nu 0), .state (nu 1), .state (nu 1), .eff .user 1 [.log 3 (.var 0), .set 2 (.cond (.var 0) (nu 0) (nu 1))] false,
    .eff .user 2 [.log 4 (.var 0), .set 1 (.cond (.var 0) (nu 0) (nu 1))] false]
  body := [.el "b" [.on "click" false [.set 0 (nu 1)]] [], .ifb (.var 1) [.comp [] [.eff .destroy 7 [] false] [tx "p"]] [],
    .ifb (.var 2) [.comp [] [.eff .destroy 8 [] false] [tx "q"]] []]

-- the commit tears the branches down in the order in which their blocks ran, which is not that of the document
#guard (shows false orderApp [fl, click 0, fl]).getLast?.map (·.1) == some [1, 3, 2, 4, 8, 7]

/-- An input with `autofocus` in a `fieldset` that is disabled, and one after it. -/
def focusApp (off : Bool) : AppZ where
  props := []
  script := []
  body := [.el "fieldset" [.attr (.attr "disabled" (.lit (.bool off)))] [.el "input" [.attr (.attr "autofocus" (.lit (.bool true)))] []], .el "input" [.attr (.attr "autofocus" (.lit (.bool true)))] []]

#guard [true, false].map (fun off => (runZ false true (focusApp off) [fl]).1.y.focused) == [some 2, some 1]

end SvelteSSR.Pkg00Front27.Examples
