/-
  Annex D.7 (SvelteSSR), work package 00-front-22: the hypotheses of the theorems can hold, for components that `App.ok`
  excluded, and the theorems tell machines apart.
-/
import SvelteSSR.Pkg00Front22Mount
import SvelteSSR.Pkg00Front22Command

namespace SvelteSSR.Pkg00Front22.Examples

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front23

/-- The label of an event. -/
def label : Ev → Nat
  | .log _ l _ | .pre _ l | .run _ l _ | .stop _ l => l

/-- The labels of the events of each step, and whether all flushes ended. -/
def labels (r : (St × Trace) × Bool) : List (List Nat) × Bool := (r.1.2.map fun s => s.1.map label, r.2)

/-- `mount`, the first flush, a click, its flush, `unmount`. -/
def ops : List Op := [.flush 5, .click 0, .flush 5, .unmount]

/-- `let x = $state(1), y = $state(0); $effect(() => { log(2, x); y = x }); $effect(() => log(4, x))`, a button that adds 1 to `x`
    and `{#if y === 2}` with a component that logs 5 in its script: a user effect writes a source of a block. -/
def eager : AppX where
  props := []
  script := [.state (.lit (.num 1)), .state (.lit (.num 0)), .eff .user 1 [.log 2 (.var 0), .set 1 (.var 0)] true,
    .eff .user 3 [.log 4 (.var 0)] true]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.add (.var 0) (.lit (.num 1)))]⟩] [] [],
    .ifb (.eq (.var 1) (.lit (.num 2))) [.comp [] [.log 5 (.lit (.num 0)), .eff .user 6 [] false] []] []]

example : eager.lower.ok = false := by decide +kernel
-- the script of the new branch (5) runs before the next user effect (3, 4), its effect (6) in the next batch
#guard labels (runClient eager.lower ops) == ([[], [1, 2, 3, 4], [], [1, 1, 2, 5, 3, 3, 4, 6], [1, 3]], true)

/-- `let x = $state(1), d = $derived(x + 1); $effect(() => log(2, d))` and a handler `x = 5; log(3, d); x = 1`. -/
def versions (read : Bool) : AppX where
  props := []
  script := [.state (.lit (.num 1)), .derived (.add (.var 0) (.lit (.num 1))), .eff .user 1 [.log 2 (.var 1)] false]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.lit (.num 5))] ++ (if read then [.log 3 (.var 1)] else []) ++ [.set 0 (.lit (.num 1))]⟩] [] []]

example : (versions true).lower.ok = false := by decide +kernel
-- the effect runs again for the value that it has seen, because the derived was read in between
#guard labels (runClient (versions true).lower ops) == ([[], [1, 2], [3], [1, 2], []], true)
#guard labels (runClient (versions false).lower ops) == ([[], [1, 2], [], [], []], true)

/-- `let a = $state.raw([1]), b = $state(a); $effect(() => log(2, a === b))` and a handler that assigns `[1]`, or `b`, to `a`. -/
def arrays (new : Bool) : AppX where
  props := []
  script := [.state (.lit (.list [1])), .state (.var 0), .eff .user 1 [.log 2 (.eq (.var 0) (.var 1))] false]
  body := [.el "b" [] [⟨"click", false, [.set 0 (if new then .lit (.list [1]) else .var 1)]⟩] [] []]

#guard labels (runClient (arrays true).lower ops) == ([[], [1, 2], [], [1, 2], []], true)
#guard labels (runClient (arrays false).lower ops) == ([[], [1, 2], [], [], []], true)

/-- `{#each xs as i}{#if i === 2}` with a component that logs 5: a block reads the item of an each block without keys. -/
def items : AppX where
  props := []
  script := [.state (.lit (.list [1])), .eff .user 1 [.log 2 (.var 0)] false]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.lit (.list [2, 1]))]⟩] [] [],
    .each false (.var 0) [.ifb (.eq (.var 1) (.lit (.num 2))) [.comp [] [.log 5 (.lit (.num 0))] []] []]]

example : items.lower.ok = false := by decide +kernel
#guard labels (runClient items.lower ops) == ([[], [1, 2], [], [5, 1, 2], []], true)

/-- Effects that write what others read: 1 reads `y`, 2 writes `y`, 3 reads `y` and 4 reads `x` and `y`. -/
def marks : AppX where
  props := []
  script := [.state (.lit (.num 1)), .state (.lit (.num 0)), .eff .user 1 [.log 0 (.var 1)] false,
    .eff .user 2 [.log 0 (.var 0), .set 1 (.var 0)] false, .eff .user 3 [.log 0 (.var 1)] false, .eff .user 4 [.log 0 (.var 0), .log 0 (.var 1)] false]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.add (.var 0) (.lit (.num 1)))]⟩] [] []]

-- after the click: 2 and 4 are dirty and run in the first batch; 1 and 3, which only the write of 2 marks, in the next one
#guard ((runClient marks.lower ops).1.2.getD 3 ([], [])).1.map label == [2, 0, 4, 0, 0, 1, 0, 3, 0]

/-- An effect that writes `z`, then `y`; `{#if y === 1}` with a component that logs 5 is before `{#if z === 1}` with one that logs 6. -/
def order : AppX where
  props := []
  script := [.state (.lit (.num 0)), .state (.lit (.num 0)), .state (.lit (.num 0)), .eff .user 1 [.set 2 (.var 0), .set 1 (.var 0), .log 0 (.var 0)] false]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.lit (.num 1))]⟩] [] [], .ifb (.eq (.var 1) (.lit (.num 1))) [.comp [] [.log 5 (.lit (.num 0))] []] [],
    .ifb (.eq (.var 2) (.lit (.num 1))) [.comp [] [.log 6 (.lit (.num 0))] []] []]

-- the blocks run again in the order of the writes
#guard labels (runClient order.lower ops) == ([[], [1, 0], [], [1, 0, 6, 5], []], true)

/-- `{#key x ? [1] : [1]}` with a component that logs 5. -/
def newKey : AppX where
  props := []
  script := [.state (.lit (.num 0))]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.add (.var 0) (.lit (.num 1)))]⟩] [] [],
    .key (.cond (.var 0) (.lit (.list [1])) (.lit (.list [1]))) [.comp [] [.log 5 (.lit (.num 0))] []]]

-- each run of the block makes another array, so the content is created again
#guard labels (runClient newKey.lower [.flush 5, .click 0, .flush 5, .click 0, .flush 5]) == ([[5], [], [], [5], [], [5]], true)

/-! ## The hypotheses -/

/-- The state of a component after `mount`. -/
def start (p : AppX) : M := ⟨(mountApp p.lower).1.S, (inst p.lower.tm [] [] .empty).n⟩

example (p : AppX) : Reached p.lower (mountApp p.lower).1 := ⟨[], rfl⟩
example (p : AppX) : (mountApp p.lower).1.tree = some (start p).t := rfl
-- `client_settled`, `client_batches`, `client_all`: a flush that runs effects and ends
example : (flush 5 5 (start eager)).2 = true ∧ (start eager).t.waits = true ∧ (batch 5 (start eager)).2 = true := by decide +kernel
example : (flush 5 5 (start items)).2 = true ∧ (start items).t.waits = true := by decide +kernel
-- `Inv` of `batch_ok`, `turn_ok`, `flush_ok`
example (p : AppX) : Inv true p.lower.tm (start p) := (reach_ok (p := p.lower) ⟨[], rfl⟩).2 _ rfl
-- `turn_ok`: an effect of the tree that is dirty, and one that is not
example : ((start eager).t.find ⟨([], 2), .user, 1, [.log 2 (.get ([], 0)), .set ([], 1) (.get ([], 0))], true⟩).isSome = true := by decide +kernel
example : (dec (.lit .undef) ⟨.dirty, none, [], false, none⟩ .empty).2 = true ∧ (dec (.lit .undef) ⟨.clean, none, [], false, none⟩ .empty).2 = false :=
  ⟨rfl, rfl⟩
-- `server_source`
example : wfList .html (outNodes SvelteSSR.Cmd.modelMarkers eager.lower) = true := by decide +kernel
example : wfList .html (outNodes SvelteSSR.Cmd.modelMarkers items.lower) = true := by decide +kernel
-- `hydrate_html`, `hydrate_settled`
example : ReadBack SvelteSSR.Cmd.modelMarkers eager := by decide +kernel
example : ReadBack SvelteSSR.Cmd.modelMarkers items := by decide +kernel
#guard (runHydrate SvelteSSR.Cmd.modelMarkers eager.lower (parseHtml (render SvelteSSR.Cmd.modelMarkers eager.lower)) ops).map labels ==
  some (labels (runClient eager.lower ops))

/-- A `<svelte:window>` with a handler for `key` that writes `x`, an effect that copies it to `y`, `<svelte:head>` with `y`, and `{@html x}`. -/
def whole : AppX where
  props := []
  script := [.state (.lit (.str "<i>1</i>")), .state (.lit (.num 0)), .eff .user 1 [.log 3 (.var 0), .set 1 (.var 0)] false]
  body := [.el ⟨.html, "<window>"⟩ [] [⟨"key", false, [.log 2 (.var 1), .set 0 (.lit (.str "<b>2</b>"))]⟩] [] [],
    .el ⟨.html, headTag⟩ [] [] [] [.el "meta" [.attr "content" (.var 1)] [] [] []], .el "p" [] [] [] [.html .html (.var 0)]]

/-- An event on the window between two flushes. -/
def keyOps : List Op := [.flush 5, .event ⟨.window, "key", false⟩, .flush 5]

-- `client_event`: an operation that fires an event; `hydrate_html` with a head
example : (Op.event ⟨.window, "key", false⟩).fires = some ⟨.window, "key", false⟩ := rfl
example : ReadBack SvelteSSR.Cmd.modelMarkers whole := by decide +kernel
example : headPieces SvelteSSR.Cmd.modelMarkers whole.lower ≠ [] := by decide +kernel
#guard labels (runClient whole.lower keyOps) == ([[], [1, 3], [2], [1, 3]], true)
#guard (hydrateOn SvelteSSR.Cmd.modelMarkers whole (render SvelteSSR.Cmd.modelMarkers whole.lower) (renderHead SvelteSSR.Cmd.modelMarkers whole.lower)
  keyOps).map labels == some (labels (runClient whole.lower keyOps))

/-! ## The theorems are not empty -/

/-- `Settled` refuses a tree that shows something else than the component. -/
example {S : Sto} {n : Nd} (h : n.dom = [.text ['z']]) : ¬ Settled (Tm.text (.lit (.num 1))) S n := fun k => by
  have := k.dom
  rw [h] at this
  exact absurd this (by simp [Alg.tm, seeA, Exp.close, pv, leaf, stripList, stripNode]; decide +kernel)

/-- `Acts` refuses a click that assigns nothing, one that assigns another variable too, and one that logs nothing. -/
example {S : Sto} {x : Src} (h : (S.val (.get x)).v = .num 0) : ¬ Acts S [.set x (.lit (.num 1))] [] S := fun k => by
  cases k with
  | set _ _ a _ _ k => cases k; rw [h] at a; simp [pv] at a

example {S S' : Sto} {x y : Src} (hy : y ≠ x) (h : S'.val (.get y) ≠ S.val (.get y)) : ¬ Acts S [.set x (.lit (.num 1))] [] S' := fun k => by
  cases k with
  | set _ _ _ _ b k => cases k; exact h (b y hy)

example {S S' : Sto} {l : Nat} {e : CE} : ¬ Acts S [.log l e] [] S' := fun k => by cases k

/-- It refuses an effect that has not run. -/
example {t : Tm} {S : Sto} {n : Nd} {x : ENd} (hx : x ∈ n.ends) (h : x.ran = false) : ¬ Settled t S n := fun k => by
  have := (k.ran x hx).1; rw [h] at this; cases this

/-- And one that has read another version than the current one. -/
example {t : Tm} {S : Sto} {n : Nd} {x : ENd} {d : CE × Nat} (hx : x ∈ n.ends) (hd : d ∈ x.x.deps) (h : S.ver d.1 ≠ d.2) : ¬ Settled t S n :=
  fun k => h ((k.ran x hx).2.1 d hd).1

end SvelteSSR.Pkg00Front22.Examples
