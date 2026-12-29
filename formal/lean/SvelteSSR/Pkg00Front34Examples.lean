/-
  Annex D.7 (SvelteSSR), work package 00-front-34: the hypotheses of the theorems can hold, and where `hydrate` and `mount` differ
  (conformance.profile.hydration, await.hydrate.pending, svelte-boundary.hydrate.pending).
-/
import SvelteSSR.Pkg00Front27Examples
import SvelteSSR.Pkg00Front34Command

namespace SvelteSSR.Pkg00Front34.Examples

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11
open SvelteSSR.Pkg00Front27 (AppZ OpZ StepZ runZ renderZ)
open SvelteSSR.Pkg00Front27.Examples (tx nu click fl)
open SvelteSSR.Pkg00Front26 (throwE)
open SvelteSSR.Pkg00Front31 (BackZ)

/-- The markers of the executable; `modelMarkers_ok` is the hypothesis `M.OK`. -/
abbrev MM : Markers := SvelteSSR.Cmd.modelMarkers

/-- `let x = $state(0)`, `$effect(() => { log(2, x); return () => {} })`, a button that adds 1 to `x`, `extra`, and a boundary whose content throws if `x` is 1, with a `failed` snippet that has a
    button that calls `reset`. -/
def app (extra : List Pkg00Front27.Yz) : AppZ where
  props := [.num 5]
  script := [.state (nu 0), .eff .user 1 [.log 2 (.var 1)] true]
  body := .el "b" [.on "click" false [.set 1 (.add (.var 1) (nu 1))]] [.text (.var 1)] :: extra ++
    [.boundary [tx "in", .ifb (.eq (.var 1) (nu 1)) [.text (throwE (nu 7))] []] (some [.log 3 (.var 2)]) true [.el "u" [.on "click" false [.set 3 (nu 1)]] [.text (.var 2)]] false []]

/-- `{#if x === n}{#await promise 1}wait{:then v}{v}{/await}{/if}`. -/
def waits (n : Nat) : Pkg00Front27.Yz := .ifb (.eq (.var 1) (nu n)) [.await (.lit (.prom 1)) [tx "wait"] [.text (.var 2)] [] true] []

/-- What a step logs, its HTML and its outcome. -/
def shows (s : List StepZ) : List (List Nat × String × Option Pkg00Front26.Halt) :=
  s.map fun s => (s.s.evs.map fun | .log _ l _ | .pre _ l | .run _ l _ | .stop _ l => l, String.ofList (serList s.s.body), s.halt)

/-- `runH` on the output of `render`. -/
def hydrates (p : AppZ) (ops : List OpZ) : Option (List (List Nat × String × Option Pkg00Front26.Halt)) := match renderZ MM true p with
  | .ok s => (runH MM true p s.1 s.2 ops).map fun r => shows r.2
  | .error _ => none

/-- Operations. -/
def ops : List OpZ := [fl, click 0, fl, click 1, fl, .settle 1 true (nu 4 |> fun | .lit v => v | _ => .undef), .micro 9, .unmount]

-- `hydrate_is_mount_source`: its three conditions; the component has an exception, a handler and a `reset`
#guard (app []).reads true && (app []).free true && (match renderZ MM true (app []) with | .ok _ => true | _ => false)
#guard hydrates (app []) ops == some (shows (runZ false true (app []) ops).2) && (hydrates (app []) ops).any (·.length == 9)
-- `hydrate_is_mount` for a component that is not `free`: it creates an `{#await}` only after hydration
#guard !(app [waits 2]).free true && (app [waits 2]).calm true && (app [waits 2]).alike true && decide (BackZ MM true (app [waits 2]))
#guard hydrates (app [waits 2]) ([click 0, fl] ++ ops) == some (shows (runZ false true (app [waits 2]) ([click 0, fl] ++ ops)).2)
/-- `{#await x === 1 ? promise 1 : 7}wait{:then v}{v}{/await}` with a prop and a derived value around it: hydration creates the block with a value that is no thenable, and a click makes it wait. -/
def plain : AppZ := app [.await (.cond (.eq (.var 1) (nu 1)) (.lit (.prom 1)) (nu 7)) [tx "wait"] [.text (.var 2)] [] true]
-- `hydrate_is_mount` for an `{#await}` that is created while the component is hydrated, with a value that is no thenable: no difference is allowed, and there is none
#guard !plain.free true && plain.calm true && decide (BackZ MM true plain)
#guard hydrates plain ops == some (shows (runZ false true plain ops).2) && (hydrates plain ops).any fun l => l.any fun s => (s.2.1.splitOn "wait").length == 2
/-- `$effect(() => { log(4, x); if … })` as an effect with statements, which waits for the flush, and an element with `autofocus`. -/
def stated (pre : Bool) : AppZ := { plain with script := plain.script ++ [.prog pre [.log 4 (.var 1)] []], body := .el "input" [.attr (.attr "autofocus" (.lit (.bool true)))] [] :: plain.body }
-- effects with statements and an `autofocus` are allowed, also a `$effect.pre` behind which the component is created: hydration creates this content as `mount` does (package 00-front-37)
#guard (stated false).calm true && { stated false with body := (stated false).body.take 1 }.free true && { stated true with body := (stated true).body.take 2 }.free true
#guard let p := { stated true with body := (stated true).body.take 2 }; hydrates p ops == some (shows (runZ false true p ops).2)
-- an `{#await}` in this content is created by the function of the effect, so `calm` does not see that its value is no thenable; the run has no difference
#guard !(stated true).alike true
#guard hydrates (stated false) ops == some (shows (runZ false true (stated false) ops).2)
#guard (hydrates (stated true) ops).map (·.map (·.2)) == some ((shows (runZ false true (stated true) ops).2).map (·.2))
/-- **The hypothesis `alike` is needed**: an `{#await}` that is hydrated shows its pending clause at once (await.hydrate.pending), and `mount` shows nothing of it before the next `flushSync()` or a microtask;
    both show the same after it. -/
def early : AppZ := app [waits 0]
#guard !early.alike true && decide (BackZ MM true early)
#guard hydrates early ops != some (shows (runZ false true early ops).2) && (hydrates early ops).map (·.drop 1) == some ((shows (runZ false true early ops).2).drop 1)
/-- A pending snippet with an effect, and content with an effect: after `mount` the content is created at once, and the snippet never (svelte-boundary.hydrate.pending). So here the two also have other side effects. -/
def soon : AppZ := { app [] with body := [.boundary [.comp [] [.eff .user 8 [] true] [tx "in"]] none false [] true [.comp [] [.eff .user 9 [] true] [tx "soon"]]] }
#guard !soon.alike true && decide (BackZ MM true soon)
#guard hydrates soon [fl] != some (shows (runZ false true soon [fl]).2)

end SvelteSSR.Pkg00Front34.Examples
