/-
  Annex D.7 (SvelteSSR), work package 00-front-24: the hypotheses of the theorems can hold, and the theorems tell machines and orders apart.
-/
import SvelteSSR.Pkg00Front24Reactions
import SvelteSSR.Pkg00Front24Command

namespace SvelteSSR.Pkg00Front24.Examples

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front24.Cmd
open SvelteSSR.Pkg00Front11 hiding Fresh HOut Made MadeOk Quiet Reach Same St Twin batch batch_ok bodyNodes claimBlk client_mount client_unmount domL flush_ok handlersL headPieces hyd hydKeys hydL hydTag hydrateApp hydrate_html hydrate_runs inst instL inst_ok inst_okL mountApp outNodes reach_ok render renderHead runClient runHydrate runOps server_html srv srvKeys srvL stopL turns used

set_option autoImplicit false

/-- The labels of the events of each step, and whether it threw. -/
def labels (r : StT × List Seen) : List (List Lab × Bool) := r.2.map fun s => (s.evs.map lab, s.threw)

/-! ## A flush that throws -/

/-- `let on = $state(0), y = $state(0); $effect(() => { log(2, on); log(3, y); y = on === 1 ? y + 1 : 0 })` and two buttons that set `on`. -/
def loop : AppX where
  props := []
  script := [.state (.lit (.num 0)), .state (.lit (.num 0)),
    .eff .user 1 [.log 2 (.var 0), .log 3 (.var 1), .set 1 (.cond (.eq (.var 0) (.lit (.num 1))) (.add (.var 1) (.lit (.num 1))) (.lit (.num 0)))] false]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.lit (.num 1))]⟩] [] [], .el "u" [] [⟨"click", false, [.set 0 (.lit (.num 0))]⟩] [] [], .text (.var 1)]

/-- The state of `loop` after a flush that threw. -/
def thrown : StT := (runClientT loop.lower [.flush 3, .click 0, .flush 3]).1

-- the hypotheses of `flush_throws`, `throw_flush`, `throw_rest` and `throw_wake`, and of `throw_settled` after the write
#guard labels (runClientT loop.lower [.flush 3, .click 0, .flush 3, .flush 3, .click 1, .flush 3]) ==
  [([], false), ([.run 1, .log 2, .log 3], false), ([], false), ([.run 1, .log 2, .log 3, .run 1, .log 2, .log 3, .run 1, .log 2, .log 3], true), ([], false), ([], false),
    ([.run 1, .log 2, .log 3, .run 1, .log 2, .log 3], false)]
#guard thrown.idle && wakes (.click 1) thrown.s && !(opRunT (.click 1) thrown).x.idle && !(opRunT (.flush 3) (opRunT (.click 1) thrown).x).threw

example : ReachedT loop.lower thrown := ⟨_, rfl⟩

/-- `loop` in a branch, below a component with an effect and a button of its own. Its variables come after the one of that component. -/
def branch : AppX where
  props := []
  script := [.state (.lit (.num 0)), .eff .user 5 [.log 6 (.var 0)] false]
  body := [.ifb (.lit (.bool true)) [.comp [] [.state (.lit (.num 0)), .state (.lit (.num 0)),
      .eff .user 1 [.log 2 (.var 1), .log 3 (.var 2), .set 2 (.cond (.eq (.var 1) (.lit (.num 1))) (.add (.var 2) (.lit (.num 1))) (.lit (.num 0)))] false]
      [.el "b" [] [⟨"click", false, [.set 1 (.lit (.num 1))]⟩] [] [], .el "u" [] [⟨"click", false, [.set 1 (.lit (.num 0))]⟩] [] [], .text (.var 2)]] [], .el "i" [] [⟨"click", false, [.set 0 (.add (.var 0) (.lit (.num 1)))]⟩] [] []]

/-- The state of `branch` when it is mounted. -/
def branch0 : StT := ⟨(Pkg00Front22.mountApp branch.lower).1, false⟩

-- the hypotheses of `round_enters` can hold and fail: a write outside of the branch leaves the effect that waits in it to the implementation
#guard openOps [.flush 3, .click 0, .flush 3, .click 2, .flush 3] branch0 [] false
#guard !openOps [.flush 3, .click 0, .flush 3, .click 1, .flush 3] branch0 [] false
#guard !openOps [.flush 3, .click 0, .flush 3, .click 1, .click 2, .flush 3, .click 2, .flush 3] branch0 [] false

/-! ## The order of eager blocks -/

/-- `eager-late-reader` of the generated tests: the first block reads `y` only after a click, so later than the second one. -/
def late : AppX where
  props := []
  script := [.state (.lit (.num 0)), .state (.lit (.num 0)), .state (.lit (.num 0)), .eff .user 1 [.log 2 (.var 0), .set 2 (.var 0)] false]
  body := [.el "b" [] [⟨"click", false, [.set 1 (.lit (.num 1))]⟩] [] [], .el "u" [] [⟨"click", false, [.set 0 (.lit (.num 1))]⟩] [] [],
    .ifb (.cond (.eq (.var 1) (.lit (.num 1))) (.eq (.var 2) (.lit (.num 1))) (.lit (.bool false))) [.comp [] [.log 80 (.lit (.num 0))] []] [],
    .ifb (.eq (.var 2) (.lit (.num 1))) [.comp [] [.log 81 (.lit (.num 0))] []] []]

#guard (labels (runClientT late.lower [.flush 3, .click 0, .flush 3, .click 1, .flush 3])).getLast? == some ([.run 1, .log 2, .log 81, .log 80], false)
#guard (labels (runClientT late.lower [.flush 3, .click 0, .click 1, .flush 3])).getLast? == some ([.run 1, .log 2, .log 81, .log 80], false)

/-! ## The order of the source -/

/-- A component with an effect that has a child with one, after another child. -/
def nested : Tm := .comp [] [.eff .user 1 [] false] [.comp [] [.eff .user 2 [] false] [], .comp [] [.eff .user 3 [] false] []]

/-- **`ordA` leaves one order only** for the effects of `nested`: the children in document order, then the parent (effect.order.component). So a
    machine that collected the parent first would not satisfy `round_order`. -/
example (E : List Lab) (C : List Nat) (h : (ordA.tm nested [] []).tr E C) : E = [] ∧ C = [2, 3, 1] := by
  obtain ⟨E1, E2, C', h1, ⟨_, _, _, _, rfl, rfl, ⟨F1, F2, D, f1, ⟨rfl, rfl⟩, rfl, rfl⟩, _, _, _, _, rfl, rfl, ⟨G1, G2, D', g1, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := h
  cases h1; cases f1; cases g1; exact ⟨rfl, rfl⟩

/-! ## The bound of recursive snippets -/

/-- A snippet that renders itself up to the depth `n`: `{#snippet tree(d)}<i>{d}{#if d === n}{:else}{@render tree(d + 1)}{/if}</i>{/snippet}`. -/
def tree (fuel : Nat) : AppX where
  props := []
  script := [.state (.lit (.num 1))]
  body := [.srec 1 [.el "i" [] [⟨"click", false, [.set 0 (.lit (.num 2))]⟩] [] [.text (.var 1), .ifb (.eq (.var 1) (.var 0)) [] [.render 0 [.add (.var 1) (.lit (.num 1))]]]]
    [.render 0 [.lit (.num 0)]]]
  fuel := fuel

-- the hypotheses of `settled_fuel` and `flush_fuel`, and that they can fail
#guard fitsOps [.flush 3, .click 0, .flush 3] ⟨(Pkg00Front22.mountApp (tree 4).lower).1, false⟩
#guard !fitsOps [.flush 3, .click 0, .flush 3] ⟨(Pkg00Front22.mountApp (tree 2).lower).1, false⟩

/-! ## Hydration with other values -/

/-- A text, two attributes and an `{@html}` tag that show the prop. -/
def values (v : Val) (raw : Bool) : AppX where
  props := [v]
  script := []
  body := [.el "b" [.attr "title" (.var 0)] [] [] [.text (.var 0)]] ++ if raw then [.el "img" [.attr "src" (.var 0)] [] [] [], .html .html (.var 0)] else []

/-- What hydration with the values of `p` leaves of the server output of `q`: the elements by their numbers, the text, and the warnings. -/
def onto (p q : AppX) : Option (List (Option Nat) × String × List String) := do
  let M := SvelteSSR.Cmd.modelMarkers
  let n ← (Pkg00Front22.mountApp p.lower).1.tree
  let o ← adoptRoot M n (numberL 0 (parseHtml (Pkg00Front22.render M q.lower))).1 []
  pure (elsL o.here, String.ofList (serList (stripList (plainL o.here))), o.warns)

-- `hydrate_dom`: the values of the client in the elements of the server; without `mendsN` they stay
#guard (onto (values (.num 1) false) (values (.num 2) false)).map (·.2) == some ("<b title=\"1\">1</b>", [])
#guard (onto (values (.num 1) true) (values (.num 2) true)).map (·.2) ==
  some ("<b title=\"1\">1</b><img src=\"2\">2", ["hydration_attribute_changed", "hydration_html_changed"])
#guard ((onto (values (.num 1) true) (values (.num 2) true)).map (·.1)).any (·.all Option.isSome)
#guard (Pkg00Front22.mountApp (values (.num 1) false).lower).1.tree.any mendsN && !(Pkg00Front22.mountApp (values (.num 1) true).lower).1.tree.any mendsN

-- the hypotheses of `hydrate_adopts` and `hydrate_page`
#guard decide (Pkg00Front22.ReadBack SvelteSSR.Cmd.modelMarkers (values (.num 1) true)) && decide (Pkg00Front22.ReadBack SvelteSSR.Cmd.modelMarkers (Pkg00Front23.page (tree 4)))
#guard let b := parseHtml (L := Unit) (Pkg00Front22.render SvelteSSR.Cmd.modelMarkers (values (.num 1) true).lower); plainL (numberL 0 b).1 == b

end SvelteSSR.Pkg00Front24.Examples
