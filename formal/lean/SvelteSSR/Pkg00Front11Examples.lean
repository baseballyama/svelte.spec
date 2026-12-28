/-
  Annex D.7 (SvelteSSR), work package 00-front-11: the hypotheses of the theorems can hold, and the theorems
  fail for wrong output.
-/
import SvelteSSR.Pkg00Front11Command
import SvelteSSR.Pkg00Front11Server

namespace SvelteSSR.Pkg00Front11.Examples

open SvelteSSR

/-- `let { n } = $props(); $effect.pre(...); $effect(() => console.log(11, n)); onDestroy(...)` with a text. -/
def child : List Stmt × List Tm :=
  ([.eff .pre 10 [] true, .eff .user 11 [.log 12 (.var 0)] true, .eff .destroy 13 [] false],
    [.el "i" [("title", .var 0)] [] [.text (.cat (.lit (.str "n=")) (.var 0))]])

/-- A component with a state, a derived, effects, an if block, an each block and children. Only the handler
    writes. -/
def app : App where
  props := [.num 1]
  script := [.state (.var 0), .derived (.add (.var 1) (.lit (.num 1))), .log 1 (.var 2), .eff .user 2 [.log 3 (.var 1)] true,
    .eff .mount 4 [] true]
  body := [.el "div" [] [⟨"click", false, [.set 1 (.add (.var 1) (.lit (.num 1))), .log 5 (.var 1)]⟩] [.text (.var 1)],
    .ifb (.eq (.var 1) (.lit (.num 1))) [.comp [(.var 1, false)] child.1 child.2] [],
    .each true (.lit (.list [1, 2])) [.comp [(.var 3, false)] child.1 child.2]]

/-- `app` with an effect that writes the source that it logs. -/
def writer : App := { app with script := app.script ++ [.eff .user 6 [.set 1 (.lit (.num 7))] false], body := [] }

-- the hypotheses of `client_runs`, `server_html` and `hydrate_html`
example : app.tm.quiet = true := by decide
example : app.good = true := by decide +kernel
example : app.ok = true := by decide +kernel
/-- `writer` is outside of `client_runs`, but `client_batch`, `client_flush` and `hydrate_html` are about it. -/
example : writer.tm.quiet = false ∧ writer.ok = true := by decide +kernel

/-! ### Components that `App.ok` excludes

For each of them the machine gives another trace than the specification and the reference, although `client_runs`
is about the first two (their effects do not write). -/

/-- `let x = $state(1); let d = $derived(x === 1); $effect(() => console.log(2, d))` with a handler that reads `d`
    between two assignments: `x = 2; console.log(3, d); x = 1`. The version of `d` changes, its value does not. -/
def between : App where
  props := []
  script := [.state (.lit (.num 1)), .derived (.eq (.var 0) (.lit (.num 1))), .eff .user 1 [.log 2 (.var 1)] false]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.lit (.num 2)), .log 3 (.var 1), .set 0 (.lit (.num 1))]⟩] []]

/-- An effect that shows an array, and a handler that assigns another array with the same items. -/
def arrays : App where
  props := []
  script := [.state (.lit (.list [1])), .eff .user 1 [.log 2 (.var 0)] false]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.lit (.list [1]))]⟩] []]

/-- As `between`, with effects instead of a handler. -/
def betweenEffects : App where
  props := []
  script := [.state (.lit (.num 1)), .derived (.eq (.var 0) (.lit (.num 1))), .eff .user 1 [.log 2 (.var 1)] false,
    .eff .user 3 [.set 0 (.lit (.num 2))] false, .eff .user 4 [.log 5 (.var 1)] false,
    .eff .user 6 [.set 0 (.lit (.num 1))] false]
  body := []

/-- An effect that writes the condition of a block. -/
def eager : App where
  props := []
  script := [.state (.lit (.bool true)), .eff .user 1 [.set 0 (.lit (.bool false))] false]
  body := [.ifb (.var 0) [.text (.lit (.str "a"))] []]

example : between.tm.quiet = true ∧ between.ok = false := by decide +kernel
example : arrays.tm.quiet = true ∧ arrays.ok = false := by decide +kernel
example : betweenEffects.ok = false := by decide +kernel
example : eager.ok = false := by decide +kernel

example : Reach app ((Op.flush 3).run (mountApp app).1).1 := .op _ .mount
example : (mountApp app).1.tree.isSome = true := rfl
/-- A target with other nodes before the server output (`hydrate_runs`). -/
example : ∀ n ∈ [(.comment ['x'] : DNode Unit), .element .html "p".toList [] [] []],
    n ≠ .comment (Cmd.modelMarkers.opening .root) := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl <;> simp [Cmd.modelMarkers]
example : Cmd.modelMarkers.OK := Cmd.modelMarkers_ok

/-- The labels of the events of each step. -/
def labels (t : Trace) : List (List Nat) := t.map fun s => s.1.map fun
  | .log _ l _ | .pre _ l | .run _ l _ | .stop _ l => l

/-- `mount`, the first flush, a click on the `div`, its flush, `unmount`. -/
def ops : List Op := [.flush 3, .click 0, .flush 3, .unmount]

-- mount: the script, then the scripts of the children in document order; the first flush: the effects of the
-- children, then those of the parent; the update: the teardowns of the removed child, then the effect that reads
-- the state; `unmount`: the teardowns that are left, in tree order
#guard labels (runClient app ops).2 ==
  [[1, 10, 10, 10], [11, 12, 11, 12, 11, 12, 2, 3, 4], [5], [10, 11, 13, 2, 2, 3], [10, 11, 13, 10, 11, 13, 2, 4]]
#guard (runHydrate Cmd.modelMarkers app (parseHtml (render Cmd.modelMarkers app)) ops).map (labels ·.2) ==
  some (labels (runClient app ops).2)
-- not vacuous: hydration of the output for other props is refused by the model
#guard (runHydrate Cmd.modelMarkers app (parseHtml (render Cmd.modelMarkers { app with props := [.num 2] })) ops).isNone
#guard (flushN 9 (mountApp writer).1.S (inst writer.tm [] [] .empty).2.2).2

/-! ## `render` for the core language -/

open SvelteCore SvelteRender SvelteRender.Tiny SvelteSSR.Cmd

/-- An expression. -/
def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }

/-- `<svelte:head><title>{s}</title><meta name={s}></svelte:head><b>{s}</b>` -/
def core : Lowered where
  prog := { snippets := [], comps := [] }
  body := [.element .html "b" [] [.text [.expr (js "s")]],
    .element .html "svelte:head" [] [.element .html "title" [] [.text [.expr (js "s")]],
      .element .html "meta" [.attr "name" (.expr (js "s"))] []]]
  fuel := 8
  scopes := []

/-- The scope of its props. -/
def scope : Scope TV := [("s", .val (.str "a<b"))]

-- all hypotheses of `Core.render_profile` (with `tinyS_lawful` and `progAdmB_sound`)
#guard Pkg00Front11.Cmd.covered core scope
#guard match Core.renderCore core.prog tinyS modelMarkers core.fuel scope core.body with
  | .ok ⟨.ok r, _⟩ => r.body == "<!--[--><b>a&lt;b</b><!--]-->" &&
      r.head == "<!--[head--><meta name=\"a&lt;b\"><!--|--><!--]--><title>a&lt;b</title>"
  | _ => false

end SvelteSSR.Pkg00Front11.Examples
