/-
  Annex D.7 (SvelteSSR), work package 00-front-26: the hypotheses of the theorems can hold, and the theorems tell machines apart.
-/
import SvelteSSR.Pkg00Front26Mean
import SvelteSSR.Pkg00Front26Keep
import SvelteSSR.Pkg00Front26Command

namespace SvelteSSR.Pkg00Front26.Examples

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

/-- A text. -/
def tx (s : String) : Yx := .text (.lit (.str s))

/-- `let x = $state(0)`, a button that adds 1 to `x`,
    `<svelte:boundary onerror={(e) => log(3, e)}>{#if x === 1}{throw 7}{/if}in{#snippet failed(e, reset)}` a button that calls `reset`, and `e`, and
    `{#await promise 1}wait{:then v}{v}{:catch w}bad{/await}`. -/
def app : AppY where
  props := []
  script := [.state (.lit (.num 0)), .eff .user 1 [.log 2 (.var 0)] true]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.add (.var 0) (.lit (.num 1)))]⟩] [] [],
    .boundary [.ifb (.eq (.var 0) (.lit (.num 1))) [.text (throwE (.lit (.num 7)))] [], tx "in"] (some [.log 3 (.var 1)]) true
      [.el "i" [] [⟨"click", false, [.set 2 (.lit (.num 1))]⟩] [] [.text (.var 1)]] false [],
    .await (.lit (.prom 1)) [tx "wait"] [.text (.var 1)] [tx "bad"] true]

/-- The labels that a step logs, its HTML, and the outcome. -/
def shows (r : List (List Ev × List (DNode Unit) × Option Halt)) : List (List Nat × String × Option Halt) := r.map fun s =>
  (s.1.map fun | .log _ l _ | .pre _ l | .run _ l _ | .stop _ l => l, String.ofList (serList (stripList s.2.1)), s.2.2)

/-- A flush. -/
def fl : OpE := .op (.flush 8)

-- the boundary takes the exception, `reset()` creates the content again, and the promise settles
#guard shows (runE [fl, .op (.click 0), fl, .settle 1 true (.num 4), .micro 8, .op (.click 0), .op (.click 1), fl, .op .unmount] (mountE false true app)).2 ==
  [([1, 2], "<b></b>inwait", none), ([], "<b></b>inwait", none), ([1, 1, 2, 3], "<b></b><i>7</i>wait", none), ([], "<b></b><i>7</i>wait", none),
   ([], "<b></b><i>7</i>4", none), ([], "<b></b><i>7</i>4", none), ([], "<b></b>in4", none), ([1, 1, 2], "<b></b>in4", none), ([1], "", none)]

/-- The state after `mount`, a flush and a click. -/
def clicked : W := (runE [fl, .op (.click 0)] (mountE false true app)).1

-- `client_finished`, `client_dom`, `client_unmountE`, `event_source`: a `flushSync()` in which a boundary takes an exception, and that returns
example : ReachedE false true app clicked := ⟨_, rfl⟩
#guard (flushSync 8 clicked).dead == false && (flushSync 8 clicked).halt == none
#guard (bnds (flushSync 8 clicked).t).map (fun b => ((flushSync 8 clicked).S.val (.get b.mode)).v) == [.num 2]
-- `event_source`: a click on the first button calls no `reset()`
#guard ((dispatch ⟨.el 0, "click", true⟩ ((flushSync 8 clicked).t.handlers [])).flatten.all fun
  | .set s _ => (bnds (flushSync 8 clicked).t).all (·.req != s)
  | _ => true)

-- `visit_keeps`: the variables of the `{#await}` and of the boundary are those of instances of the tree, and a visit waits after the click
#guard ((awts clicked.t).flatMap fun a => [a.val, a.st, a.ev]).length == 3 && ((bnds clicked.t).flatMap fun b => [b.mode, b.err, b.req]).length == 3
#guard ((awts clicked.t).flatMap (fun a => [a.val, a.st, a.ev]) ++ (bnds clicked.t).flatMap fun b => [b.mode, b.err, b.req]).all fun s =>
  (insts clicked.t).contains s.1
#guard (stp none clicked.S (resN true (clicked.t.map openM))).isSome

/-- The same component without the boundary: the exception leaves `flushSync()`. -/
def bareApp : AppY where
  props := []
  script := [.state (.lit (.num 0))]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.add (.var 0) (.lit (.num 1)))]⟩] [] [],
    .ifb (.eq (.var 0) (.lit (.num 1))) [.text (throwE (.lit (.num 7)))] []]

#guard (runE [fl, .op (.click 0), fl] (mountE false true bareApp)).1.halt == some (.threw (.num 7))

-- `throws_ok`: a scope with a variable that throws nothing and one that throws
example : RhoOk .empty [.lit (.num 1), .lit (.list [(Val.num 5).code])] [⟨0, none⟩, ⟨0, some 1⟩] := by
  intro i x h
  match i, h with
  | 0, h => cases h; exact tidy_none _ _
  | 1, h => cases h; intro e he; cases he; exact .inr ⟨.num 5, rfl⟩
example : evE .empty [.lit (.num 1), .lit (.list [(Val.num 5).code])] [⟨0, none⟩, ⟨0, some 1⟩] (.add (.var 0) (.var 1)) = .error (.num 5) := by
  simp [evE, thOf, Exp.close, pv, thrown, ofCode_code, bind, Except.bind]

/-- A boundary at a place. -/
def bnd (L : Path) (able : Bool) : Bnd := ⟨L, (L, 0), (L, 1), (L, 2), none, able⟩

-- `nearest_some`, `nearest_none`: the inner boundary cannot handle errors
example : (nearest none [0, 1, 2] [bnd [0] true, bnd [0, 1] false]).map (·.L) = some [0] := by decide
example : (nearest none [0, 1, 2] [bnd [0] true, bnd [0, 1] true]).map (·.L) = some [0, 1] := by decide
example : (nearest (some [0]) [0, 1, 2] [bnd [0] true]).isNone = true := by decide

-- `await_stale`, `await_gone`
example (w : W) : { w with runs := [([0], ⟨2, .prom 1, false⟩)] }.runs.lookup [0] = some ⟨2, .prom 1, false⟩ ∧ (2 : Nat) ≠ 1 := ⟨rfl, by decide⟩
example (w : W) : { w with dead := true }.awt [0] = none := rfl
-- `await_shown`, `boundary_shown`
example : (pv .empty ((Exp.var (0 + 1)).close [.lit .undef, .lit (.num 2)])).v = .num 2 := rfl
-- `batch_sees`: the first batch after `mount`, whose user effect throws nothing
#guard (roundsE 8 { mountE false true app with t := (mountE false true app).t.map openM }).1.halt == none
#guard allCalm (roundsE 8 { mountE false true app with t := (mountE false true app).t.map openM }).2 (mountE false true app)
-- `scan_ok`: an exception that a new boundary takes, with what comes after it in the boundary and outside
example : (scan bare [bnd [0] true] 3 [] [.log (some ([0, 1], 0)) guardL (.list [(Val.num 7).code]), .log (some ([0, 2], 0)) 5 .undef,
    .log (some ([3], 0)) 6 .undef]).2.1.map (fun x => (x.1.L, x.2)) = [([0], .num 7)] := by decide

/-- A component without exceptions, with a boundary that has a pending snippet and an `{#await}`. -/
def calm : AppY where
  props := []
  script := [.state (.lit (.num 0))]
  body := [.boundary [tx "in"] none false [] true [tx "pending"], .await (.lit (.prom 1)) [tx "wait"] [.text (.var 1)] [] false]

-- `hydrate_mount`, `render_source`
#guard decide (Pkg00Front22.ReadBack SvelteSSR.Cmd.modelMarkers (calm.lower true false))
#guard wfList .html (Pkg00Front22.outNodes SvelteSSR.Cmd.modelMarkers (calm.lower true false).lower)
#guard (match renderE SvelteSSR.Cmd.modelMarkers false calm with | .ok s => String.ofList (serList (stripList (parseHtml (L := Unit) s))) | .error _ => "") == "pendingwait"
#guard (match renderE SvelteSSR.Cmd.modelMarkers true ({ calm with body := [.text (throwE (.lit (.num 3)))] } : AppY) with | .ok _ => none | .error v => some v) == some (.num 3)
-- the server throws the exception of the text before the block, and the client the one of the block
#guard (match renderE SvelteSSR.Cmd.modelMarkers true ({ calm with body := [.text (throwE (.lit (.num 3))), .ifb (throwE (.lit (.num 4))) [] []] } : AppY) with
  | .ok _ => none
  | .error v => some v) == some (.num 3)
#guard (mountE false true { calm with body := [.text (throwE (.lit (.num 3))), .ifb (throwE (.lit (.num 4))) [] []] }).halt == some (.threw (.num 4))
-- after hydration the content replaces the pending snippet; `mount` shows no pending snippet, and the pending clause in a microtask
#guard shows (runE [fl] (mountE true false calm)).2 == [([], "inwait", none)]
#guard String.ofList (serList (stripList (mountE true false calm).dom)) == "pendingwait"
#guard String.ofList (serList (stripList (mountE false false calm).dom)) == "in"

end SvelteSSR.Pkg00Front26.Examples
