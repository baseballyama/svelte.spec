/-
  Annex D.7 (SvelteSSR), work package 00-front-32: the hypotheses of the theorems can hold, the statements are sharp, and the machine runs the cases that packages 00-front-26 to
  00-front-29 left open (conformance.runtime.client).
-/
import SvelteSSR.Pkg00Front32Title
import SvelteSSR.Pkg00Front27Examples

namespace SvelteSSR.Pkg00Front32.Examples

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (Part HA)
open SvelteSSR.Pkg00Front26 (throwE W Scope)
open SvelteSSR.Pkg00Front27 (Yz AppZ StmtZ Fx OpZ StZ runZ)
open SvelteSSR.Pkg00Front27.Examples (tx nu shows click fl)

set_option autoImplicit false

/-- `let n = $state(0)`; `$effect.pre` sets it to 1; `{#if n === 1}a{:else}b{/if}`, whose branches log when they are created. -/
def early : AppZ where
  props := []
  script := [.old (.state (nu 0)), .prog true [.log 1 (.var 0), .set 0 (nu 1)] []]
  body := [.ifb (.eq (.var 0) (nu 1)) [.comp [] [.old (.log 2 (nu 0))] [tx "a"]] [.comp [] [.old (.log 3 (nu 0))] [tx "b"]]]

-- the else branch is never created, in the mount and in the hydration; the function runs first, and once more
-- in the flush, because it has written what it reads
#guard (shows false early [fl]).map (fun x => (x.1.filter (· < 9), x.2.1)) == [([1, 2], "a"), ([1], "a")]
#guard ((shows true early [fl]).map fun x => x.2.1).getLast? == some "a"

/-- The signals with one variable, whose value is `v`. -/
def one (v : Val) : Sto := (Sto.empty.set (.get ([], 0)) ⟨v, none⟩).1

-- `rest_waits`, `rest_shown`: the variable is `undefined`, or a number that is not 0
example : Wf Sto.empty := wf_empty
#guard (Sto.empty.val (.get ([], 0))).v == .undef
example : (Exp.var 0).close [.get ([], 0)] = .get ([], 0) := rfl
#guard (pv (one (.num 1)) ((Exp.var 0).close [.get ([], 0)])).v == .num 1
-- for another value than the hypotheses allow the block shows its content: the translation compares with a value of its own
#guard (pv (one (.prom restP)) ((Exp.eq (.var 0) (.cond (.var 0) (.var 0) (.lit (.prom restP)))).close [.get ([], 0)])).v == .bool true

/-! ## Teardowns -/

/-- An effect with a teardown at `P`. -/
def fx (P : Path) (l : Nat) : ENd := ⟨{ k := .user, t := (P, 0), l := l, fn := [], td := true }, true, { st := .clean }⟩

/-- The scopes of a component and of a branch in it. -/
def two : List Scope := [([], none), ([0, 0], none)]

-- `outward_once`, `outward_inside`: an exception in the branch destroys its effect first, one next to it leaves the order of the tree
#guard (Pkg00Front26.outward two (some [0, 0, 1]) [fx [1] 1, fx [0, 0, 0] 2]).map (fun | .stop _ l => l | _ => 0) == [2, 1]
#guard (Pkg00Front26.outward two (some [2]) [fx [1] 1, fx [0, 0, 0] 2]).map (fun | .stop _ l => l | _ => 0) == [1, 2]
#guard level two [0, 0, 1] (fx [0, 0, 0] 2) == 2 && level two [0, 0, 1] (fx [1] 1) == 1

/-! ## The focus -/

/-- Three elements with `autofocus`: the first is disabled. -/
def focusing : AppZ where
  props := []
  script := [.old (.state (nu 1))]
  body := [.el "input" [.attr (.attr "disabled" (.lit (.bool true))), .attr (.attr "autofocus" (.lit (.bool true)))] [], .el "input" [.attr (.attr "id" (.lit (.str "x"))), .attr (.attr "autofocus" (.var 0))] [],
    .el "input" [.attr (.attr "autofocus" (.lit (.bool true)))] []]

/-- After the mount, and after the flush, which runs the tasks. -/
def f0 : W := (runZ false true focusing []).1.w
def f1 : W := (runZ false true focusing [fl]).1.w

-- `give_first`, `give_focus`: nothing has the focus after the mount, and then the second element has it
#guard f0.focus.isNone && f0.tasks.length > 1 && (f1.focus.map (·.1.1)).isSome && f1.focus == ((f0.tasks.filterMap fun | .focus k => some k | _ => none)[1]?)
#guard f0.rows.any fun r => Pkg00Front26.isOff r

/-! ## `<title>` -/

/-- A title whose expression throws. -/
def titled : AppZ where
  props := []
  script := []
  body := [tx "a", .el headTag [] [.title (throwE (nu 7))]]

-- `title_later`: the mount shows the component, and the exception comes from the effect in the next flush
#guard (shows false titled [fl]).map (fun x => (x.2.1, x.2.2)) == [("a", none), ("a", some (.threw (.num 7)))]
-- the guard that the server has
#guard (Pkg00Front26.er [] (throwE (nu 7))).isSome

/-- `{n === 0 ? throw 7 : n}` in a title, and a button that sets `n` to 0. -/
def named : AppZ where
  props := []
  script := [.old (.state (nu 1))]
  body := [.el "b" [.on "click" false [.set 0 (nu 0)]] [tx "a"], .el headTag [] [.title (.cond (.eq (.var 0) (nu 0)) (throwE (nu 7)) (.var 0))]]

-- `title_unset`: a title that throws at first is not set, and one that throws later keeps its value; the exception leaves the flush
#guard (runZ false true titled [fl]).1.title == none && (runZ false true named [fl]).1.title == some "1"
#guard (runZ false true named [fl, click 0, fl]).1.title == some "1" && (runZ false true named [fl, click 0, fl]).1.w.halt == some (.threw (.num 7))
-- its hypotheses hold for the effect of the title before its first run
#guard
  let w := (runZ false true titled []).1.w
  match w.t.ends.find? fun x => x.spec.l = Pkg00Front25.titleLabel with
  | some x => w.halt.isNone && (w.t.find x.spec).isSome && decide (x.spec.k = .user) && (Pkg00Front22.dec x.e x.x w.S).2 && (Pkg00Front26.asked x w.S).isNone && x.x.nx.isNone &&
      (Pkg00Front26.bnds w.t).isEmpty && (Pkg00Front26.er [] (throwE (nu 7))).isSome
  | none => false

end SvelteSSR.Pkg00Front32.Examples
