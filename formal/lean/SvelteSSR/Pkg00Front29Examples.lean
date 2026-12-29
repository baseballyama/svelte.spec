/-
  Annex D.7 (SvelteSSR), work package 00-front-29: the hypotheses of the theorems can hold, and the constructs that this package adds to the machine.
-/
import SvelteSSR.Pkg00Front29
import SvelteSSR.Pkg00Front29Reads
import SvelteSSR.Pkg00Front29Waits
import SvelteSSR.Pkg00Front27Examples

namespace SvelteSSR.Pkg00Front29.Examples

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front26 SvelteSSR.Pkg00Front27 SvelteSSR.Pkg00Front27.Examples

/-- An `{#await}`. -/
def waitApp : AppZ := { props := [], script := [], body := [.await (.lit (.prom 1)) [tx "wait"] [.text (.var 0)] [tx "bad"] true] }

/-- A number as a value. -/
def nv (n : Nat) : Val := .num n

-- `promises_z`: a callback waits, it is queued, the run is over; the second settlement changes nothing
#guard (runZ false true waitApp [fl]).1.w.regs.length == 1 && (runZ false true waitApp [fl]).1.w.halt == none
#guard (runZ false true waitApp [fl, .settle 1 true (nv 4), .settle 1 false (nv 5)]).1.w.proms.lookup 1 == some (true, nv 4)
#guard (runZ false true waitApp [fl, .settle 1 true (nv 4)]).1.w.queue.any isCb
#guard (runZ false true waitApp [fl, .settle 1 true (nv 4), .micro 9]).1.w.runs.map (·.2.done) == [true]
  && (runZ false true waitApp [fl, .settle 1 true (nv 4), .micro 9]).1.w.halt == none

-- `waits_z`: the callback is registered, then queued (`waits_settled`), and no callback was lost
#guard (runZ false true waitApp [fl]).1.w.runs.map (fun x => (x.2.done, (runZ false true waitApp [fl]).1.w.regs.contains (1, x.1, x.2.id))) == [(false, true)]
#guard (runZ false true waitApp [fl, .settle 1 true (nv 4)]).1.w.runs.map (fun x => (x.2.done, (runZ false true waitApp [fl, .settle 1 true (nv 4)]).1.w.queue.any fun m => match m with
  | .cb 1 L i => L == x.1 && i == x.2.id
  | _ => false)) == [(false, true)]

/-- `{#if n === 0}{#await p}{/await}{/if}` and a button that changes `n`. -/
def leaveApp : AppZ := { props := [], script := [.state (nu 0)], body := [.el "b" [.on "click" false [.set 0 (nu 1)]] [], .ifb (.eq (.var 0) (nu 0)) waitApp.body []] }

-- `Lost`: the callback runs when the block is destroyed; its run stays without a callback, and is not over
#guard (runZ false true leaveApp [fl, click 0, fl, .settle 1 true (nv 4), .micro 9]).1.w.runs.map (·.2.done) == [false]
  && (runZ false true leaveApp [fl, click 0, fl, .settle 1 true (nv 4), .micro 9]).1.w.queue.isEmpty
  && (headsZ [fl, click 0, fl, .settle 1 true (nv 4), .micro 9] (startZ (leaveApp.mount false true)).1).any fun w => match w.queue with
    | .cb _ L _ :: _ => (w.awt L).isNone
    | _ => false

-- `eager_order`, `order_first`: two blocks re-run, the second one of the document first
#guard ((batchE 8 (runZ false true orderApp [fl, click 0]).1.w).cq.map (·.1)) == [[2], [1]] && (batchE 8 (runZ false true orderApp [fl, click 0]).1.w).cq.length == 2

/-- `$effect(() => { if (n === 1) { log(1, m) } $effect(() => { log(2, m); return () => log(3, m) }) })`. -/
def readApp : AppZ where
  props := []
  script := [.state (nu 0), .state (nu 0), .prog false [.ite (.eq (.var 0) (nu 1)) [.log 1 (.var 1)] [], .eff false [.log 2 (.var 1)] [.log 3 (.var 1)]] []]
  body := [.el "b" [.on "click" false [.set 0 (.add (.var 0) (nu 1))]] [], .el "i" [.on "click" false [.set 1 (.add (.var 1) (nu 1)), .log syncL (.lit .undef)]] [], .text (.var 1)]

/-- The number of dependencies of the outer effect (the nested one comes first in the tree). -/
def depCount (z : StZ) : Option Nat := (prgs z.w.t).getLast?.bind fun P => (z.w.t.ends.find? (·.spec.t = P.reader)).map (·.x.deps.length)

-- `track_deps`: the statement in the branch is a dependency only after a run that has evaluated it
#guard (depCount (runZ false true readApp [fl]).1).isSome
#guard ((depCount (runZ false true readApp [fl]).1).bind fun a => (depCount (runZ false true readApp [fl, click 0, fl]).1).map (a + 1 == ·)) == some true

-- `run_deps`: the effect in the tree is the one of its hypothesis, for the outer and for the nested effect
#guard (prgs (runZ false true readApp [fl]).1.w.t).length == 2 && (prgs (runZ false true readApp [fl]).1.w.t).all fun P =>
  ((runZ false true readApp [fl]).1.w.t.ends.find? (·.spec.t = P.reader)).any fun x => x.spec.k == .user &&
    reprStr x.spec.fn == reprStr (readsOf (sitesC P.c.1 (P.c.2 + (2 + P.nk)) P.code)) && (sitesC P.c.1 (P.c.2 + (2 + P.nk)) P.code).length != 0

-- `flushSync()` in a handler: the document has changed when the event is over, and nothing waits
#guard (runZ false true readApp [fl, click 1]).2.getLast?.map (fun s => String.ofList (serList s.s.body)) == some "<b></b><i></i>1"
#guard !(runZ false true readApp [fl, click 1]).1.w.batch

/-- `{#if n === 1}{throw 7}{/if}` in a boundary with `{#snippet failed(e, r)}<u onclick={() => { r(); flushSync(); n = 0; r(); }}>{/snippet}`. -/
def againApp : AppZ where
  props := []
  script := [.state (nu 1)]
  body := [.boundary [.ifb (.eq (.var 0) (nu 1)) [.text (SvelteSSR.Pkg00Front26.throwE (nu 7))] [], tx "in"] none true
    [.el "u" [.on "click" false [.set 2 (nu 1), .log syncL (.lit .undef), .set 0 (nu 0), .set 2 (nu 1)]] []] false []]

-- `resetH`: the content throws again in the `flushSync()`, and the second call of the same function creates nothing; a new event calls the new one
#guard (runZ false true againApp [fl, click 0]).2.getLast?.map (fun s => String.ofList (serList s.s.body)) == some "<u></u>" && (runZ false true againApp [fl, click 0]).1.noops == 1
#guard (runZ false true againApp [fl, click 0, fl, click 0]).2.getLast?.map (fun s => String.ofList (serList s.s.body)) == some "in"

end SvelteSSR.Pkg00Front29.Examples
