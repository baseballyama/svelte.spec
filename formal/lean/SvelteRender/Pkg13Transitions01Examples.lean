/-
  Annex D.6 (SvelteRender), package 13-transitions-01: `else_animate_no_effect` is not vacuous. The
  machine runs the animate directive of the element of the each body, the same directive in the
  `{:else}` fragment does nothing, and `dropElseL` removes only the latter.
-/
import SvelteRender.Pkg13Transitions01Else

namespace SvelteRender.Pkg13Transitions01.Examples

open SvelteRender.MotionU

/-- One configuration, of 100 milliseconds, and one transition function that returns it. -/
def ctx : UCtx Rat :=
  { prog := [], cfgs := [⟨0, 100, fun t => t, true, true⟩], fns := [⟨false, false, [0]⟩],
    restoreAfterNested := false }

/-- `{#each v0 as x (x)}<e1 animate:a/>{:else}<e2 animate:a transition:f/><e3 animate:a/>{/each}`. -/
def prog : List ENode :=
  [.each 0 0 [.el 1 [] (some 0) none []]
    (some [.el 2 [⟨true, true, false, 1, none⟩] (some 0) none [], .el 3 [] (some 0) none []])]

/-- The items 1 and 2 are swapped, all items are removed, and an item is added while the transition
    of the `{:else}` fragment plays. -/
def steps : List (Step Rat) :=
  [.write [(0, [2, 1])], .frame 100, .write [(0, [])], .frame 150, .write [(0, [3])], .frame 400]

/-- The state after `steps`. -/
def final (p : List ENode) : UState Rat := run ctx p [(0, [1, 2]), (1, [0])] true steps

/-- The elements (template ids) for which an animation function has been called. -/
def animated (S : UState Rat) : List Nat :=
  S.log.filterMap (fun (iid, _, e) => match e with | .anim .. => some (infoOf S iid).1 | _ => none)

/-- The elements for which a transition function has been called. -/
def called (S : UState Rat) : List Nat :=
  S.log.filterMap (fun (iid, _, e) => match e with | .call .. => some (infoOf S iid).1 | _ => none)

-- the animate directive of the body runs for both items, those of the `{:else}` fragment never;
-- the transition directive of the `{:else}` fragment runs
#guard animated (final prog) == [1, 1]
#guard (called (final prog)).contains 2
-- `dropElseL` keeps the directive of the body
#guard animated (final (dropElseL prog)) == [1, 1]
-- without the directive in the body there is no animation: the machine reads that one
#guard animated (final [.each 0 0 [.el 1 [] none none []] none]) == []

/-- animate.else-fallback on the example. -/
example : final (dropElseL prog) = final prog := else_animate_no_effect ctx prog _ _ _

end SvelteRender.Pkg13Transitions01.Examples
