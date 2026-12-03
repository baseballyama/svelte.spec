/-
  Annex D.6 (SvelteRender), area render-motion: `#guard` checks of the machine of
  `MotionMachine.lean` on small templates (sec-annex-d-render-motion): reversal, local and global
  intros and outros, `in:` and `out:` directives, delays, and the values of `flip`.
-/
import SvelteRender.MotionMachine
import SvelteRender.MotionLib

namespace SvelteRender
namespace Motion
namespace Examples

/-- A configuration over the rationals with the linear easing (sec-transition-configuration). -/
def cfg (delay duration : Rat) (css tick : Bool) : Config Rat := ⟨delay, duration, fun t => t, css, tick⟩

/-- A `transition:` directive (transition.direction). -/
def bidi (g : Bool) (c : Nat) : TDir := ⟨true, true, g, c⟩
/-- An `in:` directive (transition.direction). -/
def inOnly (g : Bool) (c : Nat) : TDir := ⟨true, false, g, c⟩
/-- An `out:` directive (transition.direction). -/
def outOnly (g : Bool) (c : Nat) : TDir := ⟨false, true, g, c⟩

/-- `{#if v0}<p transition:t />{/if}` with a duration of 100 (sec-transition-directive). -/
def C1 : MCtx Rat := ⟨[.ifb 0 0 [.el 1 [bidi false 0] []]], [cfg 0 100 true true]⟩

/-- Shown at 0, hidden at 40: the outro starts from progress 2/5 and lasts 40
    (transition.reverse.intro-to-outro); the element stays until 80 (transition.outro.wait). -/
def r1 : MSt Rat := frame C1 (setVar C1 (frame C1 (setVar C1 (mount C1) 0 true) 40) 0 false) 79
#guard r1.els == [1]
#guard (frame C1 r1 80).els == []
#guard (r1.log.map (fun (_, t, e) => (t, match e with | .event n => n | .call => "call" | .tick _ => "tick"))) ==
  [(0, "call"), (0, "tick"), (0, "introstart"), (40, "tick"), (40, "outrostart"), (79, "tick")]
-- the configuration is reused by the reversed run (transition.fn.reuse): one call
#guard ((frame C1 r1 80).log.filter (fun (_, _, e) => match e with | .call => true | _ => false)).length == 1
-- no introend for the interrupted intro (transition.events.deactivated)
#guard !((frame C1 r1 80).log.any (fun (_, _, e) => match e with | .event n => n == "introend" | _ => false))

/-- Shown again at 60 during the outro: the element is kept, the intro starts from progress 1/5
    and ends at 140 (transition.reverse.outro-to-intro); the element is not inert any more. -/
def r2 : MSt Rat := setVar C1 (frame C1 (setVar C1 (frame C1 (setVar C1 (mount C1) 0 true) 40) 0 false) 60) 0 true
#guard r2.els == [1] && r2.inert == []
#guard (frame C1 (frame C1 r2 139) 140).log.getLast?.map (fun (_, t, e) => (t, match e with | .event n => n | _ => "")) == some (140, "introend")
#guard (frame C1 (frame C1 r2 200) 1000).els == [1]

/-- `{#if v0}<p transition:t />{#if v1}<span in:t />{/if}{/if}`, the inner local and the outer
    local: with v1 true, showing v0 creates the inner branch in its first run, so the local intro
    of the span does not play (transition.intro.local); `|global` makes it play
    (transition.intro.global). -/
def C2 (g : Bool) : MCtx Rat :=
  ⟨[.ifb 0 0 [.el 1 [bidi false 0] [], .ifb 1 1 [.el 2 [inOnly g 0] []]]], [cfg 0 100 false false]⟩
/-- The elements whose intro starts when v1 then v0 become true (transition.intro.local, transition.intro.global). -/
def introsOf2 (g : Bool) : List Nat :=
  ((setVar (C2 g) (setVar (C2 g) (mount (C2 g)) 1 true) 0 true).log.filter (fun (_, _, e) => match e with
    | .event n => n == "introstart" | _ => false)).map (·.1)
#guard introsOf2 false == [1]
#guard introsOf2 true == [1, 2]

/-- Removing the outer branch: a local outro of the inner block does not delay the removal
    (transition.outro.local), a global one does (transition.outro.global). -/
def C3 (g : Bool) : MCtx Rat :=
  ⟨[.ifb 0 0 [.ifb 1 1 [.el 2 [bidi g 0] []]]], [cfg 0 100 false false]⟩
/-- The elements left in the document right after the outer branch is removed (transition.outro.local, transition.outro.global). -/
def removedAt3 (g : Bool) : List Nat :=
  let C := C3 g
  let S := setVar C (frame C (setVar C (setVar C (mount C) 0 true) 1 true) 100) 0 false
  S.els
#guard removedAt3 false == []
#guard removedAt3 true == [2]

/-- `in:` does not delay the removal (transition.outro.in-only), and its intro keeps playing on a
    branch removed with an `out:` sibling (transition.inout.continue): here the branch has only the
    `in:` element and goes at once. -/
def C4 : MCtx Rat := ⟨[.ifb 0 0 [.el 1 [inOnly false 0] []]], [cfg 0 100 false false]⟩
#guard (setVar C4 (frame C4 (setVar C4 (mount C4) 0 true) 10) 0 false).els == []

/-- `out:` restarted: selecting the branch again during its outro aborts the outro and calls
    `tick(1, 0)` (transition.inout.restart, sec-resetrun), and no outroend follows. -/
def C5 : MCtx Rat := ⟨[.ifb 0 0 [.el 1 [outOnly false 0] []]], [cfg 0 100 true true]⟩
/-- Shown, hidden, and shown again 30 ms into the outro (transition.inout.restart). -/
def r5 : MSt Rat := setVar C5 (frame C5 (setVar C5 (setVar C5 (mount C5) 0 true) 0 false) 30) 0 true
#guard (r5.log.getLast?.map (fun (_, t, e) => (t, match e with | .tick p => p | _ => -1))) == some (30, 1)
#guard (frame C5 r5 1000).els == [1]
#guard !((frame C5 r5 1000).log.any (fun (_, _, e) => match e with | .event n => n == "outroend" | _ => false))

/-- A delay: the intro waits 50 with the styles of `css(0, 1)` and `tick(0, 1)`
    (transition.run.intro-initial-state), then starts (transition.run.delay). -/
def C6 : MCtx Rat := ⟨[.ifb 0 0 [.el 1 [bidi false 0] []]], [cfg 50 100 true true]⟩
#guard styledEls (setVar C6 (mount C6) 0 true) == [1]
#guard (startTimes (frame C6 (setVar C6 (mount C6) 0 true) 60) 1) == [50]

/-- `<p transition:t /><p transition:t|global />` at the top level of the component: with the
    intro option true (`mount`) both intros play, the local one too, since no scoping block
    encloses its element (transition.intro.local); with the intro option false (the default of
    `hydrate`) neither plays (transition.intro.mount-option, transition.intro.hydrate-option). -/
def C7 : MCtx Rat := ⟨[.el 1 [bidi false 0] [], .el 2 [bidi true 0] []], [cfg 0 100 true true]⟩
#guard (startTimes (mount C7 true) 1, startTimes (mount C7 true) 2) == ([0], [0])
#guard (mount C7 false).log.isEmpty
#guard ((frame C7 (mount C7 true) 100).log.filter (fun (_, _, e) => match e with
  | .event n => n == "introend" | _ => false)).map (·.1) == [1, 2]

/-- An `out:` outro aborted by reselection, then requested again: the configuration of the aborted
    outro is reused, so the transition function is called once (sec-transition-config-reuse;
    Annex E leaves a second call implementation-defined), and the second outro is recorded in
    `reuses`. -/
def C8 : MCtx Rat := ⟨[.ifb 0 0 [.el 1 [outOnly false 0] []]], [cfg 0 100 true true]⟩
/-- `out:` shown at 0, hidden at 0, shown again at 30 (the outro is aborted,
    transition.outro.resume), hidden again at 30 (sec-transition-config-reuse). -/
def r8 : MSt Rat := setVar C8 (setVar C8 (frame C8 (setVar C8 (setVar C8 (mount C8) 0 true) 0 false) 30) 0 true) 0 false
#guard (r8.log.filter (fun (_, _, e) => match e with | .call => true | _ => false)).length == 1
#guard r8.reuses == [(1, 30)]

/-- flip: an item that moved down by 20 starts translated by −20 and ends untranslated (sec-animate-flip). -/
def f1 : FlipIn Rat := ⟨⟨0, 0, 100, 10⟩, ⟨0, 20, 100, 10⟩, 50, 5, 100, 10, 1⟩
#guard flipDy f1 == -20 && flipDx f1 == 0 && flipTx f1 1 == (0, 1)

end Examples
end Motion
end SvelteRender
