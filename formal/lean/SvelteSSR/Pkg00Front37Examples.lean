/-
  Annex D.7 (SvelteSSR), work package 00-front-37: the hypotheses of the theorems can hold, and what the results say for some components
  (conformance.profile.hydration, conformance.runtime.client, api.hydrate.mismatch-recover, css.scope.mark).
-/
import SvelteSSR.Pkg00Front34Examples
import SvelteSSR.Pkg00Front37Command
import SvelteSSR.Pkg00Front37Head

namespace SvelteSSR.Pkg00Front37.Examples

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11
open SvelteSSR.Pkg00Front24 (NN)
open SvelteSSR.Pkg00Front27 (AppZ OpZ StepZ runZ renderZ Yz)
open SvelteSSR.Pkg00Front27.Examples (tx nu click fl)
open SvelteSSR.Pkg00Front28 (parseBody parseHead)
open SvelteSSR.Pkg00Front34.Examples (MM app plain stated early shows)

/-- The nodes of a target, numbered. -/
def nodes (t : List (DNode Unit)) : List NN := (Pkg00Front24.Cmd.numberL 0 t).1

/-- What `render(q)` leaves in the target and in the head. -/
def server (q : AppZ) : List NN × List (List NN) := match renderZ MM true q with
  | .ok s => (nodes (emptyL (parseBody s.1)), (headsOf MM (parseHead s.2)).map nodes)
  | .error _ => ([], [])

/-- `hydrate(p)` on a target, then the operations: what an attempt that was given up has logged, its warnings, whether it was, and the steps. -/
def hyd (p : AppZ) (t : List NN × List (List NN)) (ops : List OpZ) : Option (Option Nat × List String × Bool × List (List Nat × String × Option Pkg00Front26.Halt)) :=
  (runAnyZ MM true p t.1 t.2 ops).map fun r => (r.1.lost.map (·.length), r.1.left.warns, r.1.left.failed, shows r.2.2)

/-- What `mount` gives. -/
def mounts (p : AppZ) (ops : List OpZ) := shows (runZ false true p ops).2

/-- The conditions of `any_server` for the output of `q`. -/
def fits (p q : AppZ) : Bool :=
  let t := server q
  (p.prog true true).lower.clear.steady && (attempt MM true p t.1 t.2).halt.isNone &&
    decide (Pkg00Front24.plainL t.1 = Pkg00Front22.bodyNodes MM (q.prog true true).lower.clear) && decide (t.2.map Pkg00Front24.plainL = Pkg00Front22.headPieces MM (q.prog true true).lower.clear)

/-- `let x = $state(n)`, `$effect.pre(() => { x = x + 1 })` in its first run (`x` is read in `untrack`), then `{#if x === n + 1}<i>{x}</i>{:else}<u></u>{/if}`: the server has the `u`. -/
def turned (n : Nat) : AppZ where
  props := []
  script := [.state (nu n), .prog true [.set 0 (.add (.var 0) (nu 1))] []]
  body := [.ifb (.eq (.var 0) (nu (n + 1))) [.el "i" [] [.text (.var 0)]] [.el "u" [] []]]

/-- The component of package 00-front-34 with another first value. -/
def from' (n : Nat) (p : AppZ) : AppZ := { p with script := .state (nu n) :: p.script.drop 1 }

/-- The step that a run is in after `hydrate`, without the side effects of the attempt. -/
def same (p q : AppZ) (ops : List OpZ) : Bool := hyd p (server q) ops == some (some 0, [], false, mounts p ops)

/-- Operations. -/
def ops : List OpZ := [fl, click 0, fl, .settle 1 true (.num 4), .micro 9, .unmount]

-- `any_server`, `any_is_mount`: a `$effect.pre` changes what the server has rendered; the branch is repaired, nothing is given up, and all is as after `mount`
#guard fits (turned 0) (turned 0) && (turned 0).alike true && same (turned 0) (turned 0) [fl, .unmount]
#guard (renderZ MM true (turned 0)).toOption.any (fun s => ((String.ofList s.1).splitOn "<u>").length == 2) && (hyd (turned 0) (server (turned 0)) []).any fun r => r.2.2.2.any fun s => s.2.1 == "<i>1</i>"
-- another first value: `u` on both sides, or a branch that the server has and the client has not
#guard fits (turned 4) (turned 0) && same (turned 4) (turned 0) [fl, .unmount]

-- `any_render`: a boundary of the client takes an exception (`x` is 1) that the server did not have
#guard fits (from' 1 (app [])) (app []) && (app []).reads true && ((app []).prog true true).lower.bare && (from' 1 (app [])).alike true && same (from' 1 (app [])) (app []) ops
-- with this value on the server `render` throws, so there is no output
#guard !(renderZ MM true (from' 1 (app []))).toOption.isSome

-- `attempt`: the server has the `{:then}` clause and the client waits. The block is not claimed (`cuts`), so it is made as by `mount`: it shows its pending clause only at the flush, and not at once as a
-- block that is hydrated
#guard let t := server plain; !(cuts MM (clearN (Pkg00Front34.hydrated true (from' 1 plain)).t) t.1 t.2).isEmpty && fits (from' 1 plain) plain && !rough MM true (from' 1 plain) t.1 t.2
#guard (hyd (from' 1 plain) (server plain) [fl]).map (·.2.2.2) == some (mounts (from' 1 plain) [fl])
#guard hyd early (server early) [] != some (some 0, [], false, mounts early [])

-- `any_total`, `any_is_mount`: other HTML, an empty target and nodes after the content: the component is mounted, for all operations
#guard hyd (app []) (nodes (parseBody "<p>1</p>".toList), []) ops == some (some 0, [], true, mounts (app []) ops)
#guard hyd (app []) ([], []) ops == some (some 0, [], true, mounts (app []) ops)
/-- The output of `render` with an `hr` before the end marker. -/
def trailing (q : AppZ) : List NN × List (List NN) := let t := server q; (t.1.dropLast ++ nodes (parseBody "<hr>".toList) ++ t.1.drop (t.1.length - 1), t.2)
#guard hyd (app []) (trailing (app [])) ops == some (some 0, ["hydration_mismatch"], true, mounts (app []) ops)
-- the attempt has run the `$effect.pre` before it met the `hr`; how far the content behind the effect was made is not known
#guard hyd (turned 0) (trailing (turned 0)) [fl] == some (none, ["hydration_mismatch"], true, mounts (turned 0) [fl])
-- `any_refused`
#guard let t := trailing (app []); match hydrateZ MM false true (app []) t.1 t.2 with | .error (c, some [], ["hydration_mismatch"]) => c == "hydration_failed" | _ => false

/-- `let x = $state(n)`, `{#if x}<b></b>…{:else}<i></i><svelte:head><meta></svelte:head>{/if}`, where the first branch has the same head content if `both`. -/
def headed (both : Bool) (n : Nat) : AppZ where
  props := []
  script := [.state (nu n)]
  body := let h : Yz := .el Pkg00Front23.headTag [] [.el "meta" [] []]; [.ifb (.var 0) (.el "b" [] [] :: if both then [h] else []) [.el "i" [] [], h]]
/-- After the hydration of `headed both 1` on the output of `headed both 0`: whether it was given up, the number of contents of `<svelte:head>` without and with the removal, and whether the condition on values holds. -/
def heads (both : Bool) : Option (Bool × Nat × Nat × Bool) :=
  let t := server (headed both 0)
  match hydrateZ MM true true (headed both 1) t.1 t.2 with
  | .ok d => some (d.left.failed, d.left.heads.length, (headAfter (clearN d.w.t) d.left).length, Pkg00Front24.mendsN d.w.t)
  | .error _ => none
-- `any_head`: the block is repaired; the head content of the branch of the server is removed, also if the branch of the client has the same (tests 09-control-flow/if-hydration-mismatch-head and
-- 16-special-elements/head-hydrate-branch-mismatch)
#guard heads false == some (false, 1, 0, true)
#guard heads true == some (false, 2, 1, true)

/-- `<p class:on={x === 0}>{x}</p>{#if x}<p class="a">{x}</p>{:else}<i></i>{/if}`. -/
def styled : AppZ where
  props := []
  script := [.state (nu 0)]
  body := [.el "p" [.attr (.classDir "on" (.eq (.var 0) (nu 0)))] [.text (.var 0)], .ifb (.var 0) [.el "p" [.attr (.attr "class" (.lit (.str "a")))] [.text (.var 0)]] [.el "i" [] []]]
/-- The HTML of `mount` with the style sheet `css`. -/
def styledHtml (css : String) (p : AppZ) : List String := match Cmd.sheetOf css with
  | some sheet => (mounts (p.scoped "s" sheet) []).map (·.2.1)
  | none => []
-- `scope_items`, `scoped_class`: only the elements that a selector, or a part of one before a combinator, can match have the scope class, before the classes of directives
#guard styledHtml "p.on { top: 0 } b { top: 0 }" styled == ["<p class=\"s on\">0</p><i></i>"]
#guard styledHtml "p.a, p + i { top: 0 }" styled == ["<p class=\"s on\">0</p><i class=\"s\"></i>"]
#guard styledHtml "p.a, p + i { top: 0 }" (from' 2 styled) == ["<p class=\"s\">2</p><p class=\"a s\">2</p>"]

end SvelteSSR.Pkg00Front37.Examples
