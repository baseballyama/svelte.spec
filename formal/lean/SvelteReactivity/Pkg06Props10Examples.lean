/-
  Annex D.1, package 06-props-10: the hypotheses of the theorem of `Pkg06Props10.lean` can hold together.

  Clause references: sec-inspect-rune-server.
-/
import SvelteReactivity.Pkg06Props10
import SvelteReactivity.Pkg06Props09Examples

namespace SvelteReactivity.Pkg06Props10.Examples

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg06Props08 SvelteReactivity.Pkg06Props09
open SvelteReactivity.StateExt.Cmd (XP)
open SvelteReactivity.Pkg06Props08.Examples (Ix)
open SvelteReactivity.Pkg06Props09.Examples (U0 s0 write)

/-- `$inspect(x).with(cb)` in a server render in development mode. -/
def srv : Mode := ⟨true, true⟩

theorem evaluated : ∃ v, (evalI (U0 srv) .top Ix s0).1 = .ok v := by
  have h : isOk (evalI (U0 srv) .top Ix s0).1 = true := by decide +kernel
  revert h
  cases (evalI (U0 srv) .top Ix s0).1 with
  | ok v => exact fun _ => ⟨v, rfl⟩
  | error e => exact fun h => by cases h

/-- Two later writes to the inspected variable: no event. -/
example : ∃ l, (history (U0 srv) 4 [write 2, write 3] (evalI (U0 srv) .top Ix s0).2).w.trace =
    (evalI (U0 srv) .top Ix s0).2.w.trace ++ l ∧ ∀ e ∈ l, ¬ e.of 0 := by
  obtain ⟨v, hv⟩ := evaluated
  exact (server_with_once (U0 srv) rfl rfl .top Ix rfl s0 hv).2 4 _ (.tasks _ (.refl _))

end SvelteReactivity.Pkg06Props10.Examples
