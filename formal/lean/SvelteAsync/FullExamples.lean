/-
  Annex D.9 (SvelteAsync), the extended model: `#guard` checks on small programs
  (sec-annex-d-async-full-examples).
-/
import SvelteAsync.FullExe

namespace SvelteAsync.Full.Examples

open SvelteAsync.Full
open SvelteReactivity (Graph)
open SvelteAsync (Rid)

/-- No synchronous derived. (sec-annex-d-async-full-examples) -/
def g0 : Graph Int := { fn := fun _ => .pure 0, eff := fun _ => .done, nEff := 0 }

/-- The request of an expression of the executable (sec-annex-d-async-full-examples). -/
def ex (e : FExpr) : KProg Int := e.prog .pure

/-- The started pending runs as (expression, request). (sec-annex-d-async-full-examples) -/
def pend (st : St Int) : List (Nat × Int) := (livePending st).map (fun r => (r.rid.expr, r.req))

/-- Settle the `k`-th started pending run with `answerF`. (sec-annex-d-async-full-examples) -/
def pick (A : App Int) (st : St Int) (k : Nat) : St Int := (applyF A st (.pick k)).1

/-- Settle the started pending runs at the given positions, in turn
  (sec-annex-d-async-full-examples). -/
def picks (A : App Int) (st : St Int) : List Nat → St Int
  | [] => st
  | k :: ks => picks A (pick A st k) ks

/-- An update created at time `t` (sec-ensurebatch, sec-annex-d-async-full-examples). -/
def upd (A : App Int) (st : St Int) (t : Nat) (ws : List (Nat × Int)) : St Int := step A st (.update t ws)

/-- The values that the DOM shows, `none` before the root content shows
  (sec-annex-d-async-full-examples). -/
def vals (A : App Int) (st : St Int) : Option (List (Option Int)) :=
  (dom A st).map (fun l => l.filterMap (fun t => match t with
    | .val v => some v
    | _ => none))

/-! ## Async deriveds and a chain of `await`s -/

/-- `let a = $derived(await q(0, s0))` in the script; template `{s0} {a} {await q(1, a + s0)}` and a
  boundary with a `pending` snippet containing `{await q(2, s0)}`.
  (sec-async-derived, sec-annex-d-async-full-examples) -/
def chain : App Int :=
  { g := g0, init := fun _ => 0, nA := 3,
    req := fun j => match j with
      | 0 => ex (.src 0)
      | 1 => ex (.add (.asy 0) (.src 0))
      | _ => ex (.src 0),
    nB := 2, snip := fun B => B == 1, pb := fun j => if j == 2 then 1 else 0,
    nb := fun j => if j == 2 then 1 else 0, rpar := fun _ => 0,
    tmpl := [.openE "p", .tag (ex (.src 0)), .tag (ex (.asy 0)), .aexp 1, .closeE,
             .openB 1, .aexp 2, .closeB] }

-- mounting: the async derived and the boundary's expression start at once; `q(1, ...)` waits for
-- the async derived (blocked), and nothing is shown (async.initial.root-waits)
#guard pend (init chain) = [(0, 0), (2, 0)]
#guard dom chain (init chain) = none
-- the async derived settles: `q(1, 1000)` starts
#guard pend (pick chain (init chain) 0) = [(2, 0), (1, 1000)]
-- the root content waits for `q(1, ...)`; the boundary settles first but its content cannot be
-- shown before the root content
#guard dom chain (picks chain (init chain) [0, 0]) = none
#guard vals chain (picks chain (init chain) [0, 0, 0]) = some [some 0, some 1000, some 3000, some 3000]

/-- After mounting. (sec-annex-d-async-full-examples) -/
def chain0 : St Int := picks chain (init chain) [0, 0, 0]

-- an update re-runs the async derived; its reader waits for it (blocked), and the batch waits for
-- both (async.derived.rerun); the DOM keeps the old values (async.batch.wait)
#guard pend (upd chain chain0 3 [(0, 5)]) = [(0, 5), (2, 5)]
#guard vals chain (upd chain chain0 3 [(0, 5)]) = some [some 0, some 1000, some 3000, some 3000]
#guard pend (picks chain (upd chain chain0 3 [(0, 5)]) [0]) = [(2, 5), (1, 1010)]
#guard vals chain (picks chain (upd chain chain0 3 [(0, 5)]) [0, 0, 0]) =
  some [some 5, some 1005, some 3010, some 3005]

/-! ## Nested boundaries -/

/-- Template `<p>{await q(0, s0)}</p>`, boundary 1 (with a `pending` snippet) with
  `{await q(1, s0)}` and, inside it, boundary 2 (with a `pending` snippet) with `{await q(2, s0)}`.
  (sec-async-pending, sec-annex-d-async-full-examples) -/
def nested : App Int :=
  { g := g0, init := fun _ => 0, nA := 3, req := fun _ => ex (.src 0),
    nB := 3, snip := fun B => B != 0, pb := fun j => j, nb := fun j => j,
    rpar := fun B => if B == 2 then 1 else 0,
    tmpl := [.openE "p", .aexp 0, .closeE, .openB 1, .aexp 1, .openB 2, .aexp 2, .closeB, .closeB] }

-- the root content shows as soon as its own work settles; the boundaries show their snippets
#guard dom nested (picks nested (init nested) [0]) =
  some [.openE "p", .val (some 1000), .closeE, .pend 1]
-- the outer boundary shows its content although the inner one is still pending
-- (async.pending.nearest)
#guard dom nested (picks nested (init nested) [0, 0]) =
  some [.openE "p", .val (some 1000), .closeE, .val (some 2000), .pend 2]
#guard dom nested (picks nested (init nested) [0, 0, 0]) =
  some [.openE "p", .val (some 1000), .closeE, .val (some 2000), .val (some 3000)]
-- `$effect.pending()` per boundary
#guard (List.range 3).map (pendingIn nested (init nested)) = [1, 1, 1]
-- once shown, a boundary does not show its snippet again for an update
-- (async.pending.not-for-updates)
#guard dom nested (upd nested (picks nested (init nested) [0, 0, 0]) 4 [(0, 1)]) =
  some [.openE "p", .val (some 1000), .closeE, .val (some 2000), .val (some 3000)]

-- an update while boundary 1 still shows its snippet: the root content is updated without
-- waiting for the work of boundary 1 (sec-addpendingwork, sec-createboundarycontent)
#guard dom nested (picks nested (upd nested (picks nested (init nested) [0]) 2 [(0, 7)]) [0]) =
  some [.openE "p", .val (some 1007), .closeE, .pend 1]

/-! ## Script steps -/

/-- `let a = $derived(await q(0, s0)); let b = $derived(await q(1, s1))` and `{a} {b}`: the second
  step starts only once the first has settled (async.script.sequential), and later the two
  deriveds are independent (async.derived.independent). -/
def steps : App Int :=
  { g := g0, init := fun _ => 0, nA := 2, req := fun j => if j == 0 then ex (.src 0) else ex (.src 1),
    gate := fun j => if j == 1 then [0] else [],
    tmpl := [.tag (ex (.asy 0)), .tag (ex (.asy 1))] }

#guard pend (init steps) = [(0, 0)]
#guard pend (pick steps (init steps) 0) = [(1, 0)]
#guard pend (upd steps (picks steps (init steps) [0, 0]) 3 [(0, 1), (1, 1)]) = [(0, 1), (1, 1)]

/-! ## `getAbortSignal()` and the immediate merge -/

/-- `{s0} {await q(0, s0, getAbortSignal())}`.
  (sec-getabortsignal, sec-annex-d-async-full-examples) -/
def sig1 : App Int :=
  { g := g0, init := fun _ => 0, nA := 1, req := fun _ => ex (.src 0), sig := fun _ => true,
    tmpl := [.tag (ex (.src 0)), .aexp 0] }

/-- After mounting, two updates of `s0`: the second batch replaces the run of the first, whose
  signal is aborted, and is merged into it at once (sec-commitbatch, step 3). -/
def sigSt : St Int := upd sig1 (upd sig1 (picks sig1 (init sig1) [0]) 2 [(0, 1)]) 3 [(0, 2)]

#guard sigSt.bs.length = 1
#guard pend sigSt = [(0, 2)]
-- the aborts: the mounted evaluation (replaced by the first batch) and the run of the first batch
#guard (sigSt.log.filter (fun e => match e with | .abort _ => true | _ => false)).eraseDups.length = 2
-- settling the replaced run changes nothing (async.abort.discard-outcome)
#guard vals sig1 (step sig1 sigSt (.resolve ⟨2, 0, 0⟩ 1001)) = some [some 0, some 1000]
#guard vals sig1 (pick sig1 sigSt 0) = some [some 2, some 1002]

/-- Without `getAbortSignal()`, each batch is committed in turn (async.batch.overlap). -/
def nosig : App Int := { sig1 with sig := fun _ => false }

/-- Two updates of `nosig` after the first value has settled (sec-annex-d-async-full-examples). -/
def nosigSt : St Int := upd nosig (upd nosig (picks nosig (init nosig) [0]) 2 [(0, 1)]) 3 [(0, 2)]

#guard nosigSt.bs.length = 2
#guard vals nosig (pick nosig nosigSt 0) = some [some 1, some 1001]

/-! ## Equal values of async deriveds -/

/-- `let a = $derived(await q(0, s0 * 0 + s0 ? ...))`: an async derived that settles to its committed
  value does not make its reader run again (async.derived.equal). -/
def eq1 : App Int :=
  { g := g0, init := fun _ => 0, nA := 2,
    req := fun j => if j == 0 then ex (.ite (.src 0) (.lit 0) (.lit 0)) else ex (.asy 0),
    tmpl := [.tag (ex (.src 0)), .tag (ex (.asy 0)), .aexp 1] }

/-- The state of `eq1` once mounting has settled (sec-annex-d-async-full-examples). -/
def eq0 : St Int := picks eq1 (init eq1) [0, 0]

#guard pend (upd eq1 eq0 3 [(0, 4)]) = [(0, 0)]
#guard pend (pick eq1 (upd eq1 eq0 3 [(0, 4)]) 0) = []
#guard vals eq1 (pick eq1 (upd eq1 eq0 3 [(0, 4)]) 0) = some [some 4, some 1000, some 3000]

/-! ## Server rendering and hydration -/

#guard ssrAwait nested answerF = [.openE "p", .val (some 1000), .closeE, .pend 1]
#guard ssrAwait chain answerF = [.openE "p", .val (some 0), .val (some 1000), .val (some 3000), .closeE, .pend 1]
#guard sval chain answerF 1 = 3000

end SvelteAsync.Full.Examples
