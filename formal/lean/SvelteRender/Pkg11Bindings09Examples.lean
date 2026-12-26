/-
  Annex D.6 (SvelteRender), work package 11-bindings-09: the hypotheses of the theorems are satisfiable, on the definitions of the
  executable, and small runs that show the definitions at work.
-/
import SvelteRender.Pkg11Bindings09Command
import SvelteRender.Pkg11Bindings09Life

namespace SvelteRender.Pkg11Bindings09.Examples

open SvelteRender.Pkg11Bindings09.Cmd

/-- An assignment binding on an element whose insertion sets the rate to 1. -/
abbrev Y : Sys Val Val Lean.JsonNumber := sys 1 (fun v _ => v)

/-- `Tracks`, `Lawful`, and the hypothesis on the rate setter hold together. -/
example : Y.Tracks ∧ Lawful Y ∧ ∀ n el, (Y.host.setRate n el).rate = n :=
  ⟨sys_tracks _ _, sys_lawful _, fun _ _ => rfl⟩

/-- `Tracks` also holds for a setter that ignores the value, which is not `Lawful`. -/
example : (sys 1 (fun _ s => s)).Tracks ∧ ¬ Lawful (sys 1 (fun _ s => s)) := by
  refine ⟨sys_tracks _ _, fun h => ?_⟩
  have := h.putGet .null .undef
  cases this

/-- A state with a pending promise of `play()`: the bound value is false and the element is paused. -/
example : (run Y "paused" (.bool false) blank [.flush]).plays = 1 ∧ (run Y "paused" (.bool false) blank [.flush]).alive = true ∧
    (run Y "paused" (.bool false) blank [.flush]).due = false := by decide

/-- After the rejection the bound value is true, the reason is thrown again, and the next flush calls `pause()`, since the element of
    this host is still playing. -/
example : (run Y "paused" (.bool false) blank [.flush, .reject (.str "no"), .flush]).log =
    [.insert, .run (.bool false), .play, .set (.bool true), .raise (.str "no"), .run (.bool true), .pause] := by decide

/-- A frame is requested for a media element that plays, and the binding effect has nothing to do after a flush. -/
example : (run Y "currentTime" .undef blank [.flush]).raf = true ∧ (run Y "currentTime" .undef blank [.flush]).due = false ∧
    (run Y "currentTime" .undef blank [.flush, .frame]).raf = false := by decide

/-- The case of `current_time_tracks` in which the bound value is not a number: the program assigned undefined after a frame. -/
example : let st := run Y "currentTime" .undef blank [.flush, .frame, .prog (fun _ => .undef), .flush]
    st.due = false ∧ lastOf Act.time st.log = some st.el.time ∧ Y.js.toNum (Y.acc.get (step Y (kindOf "currentTime") st (.event "timeupdate")).s) = none := by
  decide

/-- The rate is written after the insertion. -/
example : (run Y "playbackRate" (.num 2) blank [.flush]).log =
    [.insert, .run (.num 2), .putRate 2, .set (.num 2)] := by decide

/-- A write before the insertion would be lost: the insertion resets the rate. -/
example : (Y.host.insert (Y.host.setRate 2 blank)).rate = 1 ∧ (replayE Y [.insert, .putRate 2] blank).rate = 2 := by decide

/-- A bound value whose ToNumber is NaN is replaced by the rate, and the first effect sees it. -/
example : (run Y "playbackRate" .undef blank [.flush]).log = [.insert, .run .undef, .set (.num 1), .run (.num 1)] := by decide

/-- A setter that stores another number: the second run of the first effect writes it. -/
example : (run (sys 1 (fun _ _ => .num 3)) "playbackRate" (.num 2) blank [.flush]).log =
    [.insert, .run (.num 2), .putRate 2, .set (.num 2), .run (.num 3), .putRate 3] := by decide

/-- `buffered` assigns again only when the ranges differ. -/
example : (run Y "buffered" .undef blank [.event "progress", .host (fun el => { el with ranges := fun _ => rangesOf [[0, 2]] }),
      .event "canplay", .event "progress", .event "timeupdate"]).log =
    [.set (.ranges 0 []), .set (.ranges 1 [⟨0, 2⟩])] := by decide

/-- Ranges that differ in the end of the second one only, and equal ones. -/
example : Differs [⟨0, 1⟩, ⟨2, 3⟩] (rangesOf [[0, 1], [2, 4]]) ∧ ¬ Differs [⟨0, 1⟩, ⟨2, 3⟩] (rangesOf [[0, 1], [2, 3]]) := by
  simp only [← differs_iff]; decide

/-- An element that is destroyed before the first flush is not observed and nothing is assigned. -/
example : let st := run Y "clientWidth" .undef blank [.destroy, .flush, .report "border-box" (fun _ => .null)]
    st.obs = [] ∧ st.log = [] := by decide

/-- The states of the theorems exist: a binding that is set up, before and after its first flush. -/
example : (∃ st, Reached Y "offsetWidth" .undef blank st ∧ st.alive = true ∧ st.inserted = false) ∧
    ∃ st, Reached Y "offsetWidth" .undef blank st ∧ st.alive = true ∧ st.inserted = true :=
  ⟨⟨_, ⟨[], rfl⟩, by decide, by decide⟩, ⟨_, ⟨[.flush], rfl⟩, by decide, by decide⟩⟩

/-- The hypothesis of `runs_only_on_change` holds although the host changes the element: the media is paused by the user without an event,
    and the flushes that follow do not call `play()` again. -/
example : let st := run Y "paused" (.bool false) blank []
    let xs : List (Step Val Val Lean.JsonNumber) := [.host (fun el => { el with paused := true }), .flush, .event "emptied", .flush]
    Unchanged Y (kindOf "paused") (step Y (kindOf "paused") st .flush) xs ∧
      (xs.foldl (step Y (kindOf "paused")) (step Y (kindOf "paused") st .flush)).log = [.insert, .run (.bool false), .play] := by
  refine ⟨⟨?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;> decide

/-- A `load` event after the destruction still assigns, a `seeked` event does not. -/
example : (run Y "naturalWidth" .undef blank [.flush, .destroy, .event "load"]).log =
      [.set (.raw .undef), .insert, .set (.raw .undef)] ∧
    (run Y "seeking" .undef blank [.flush, .destroy, .event "seeked"]).log = [.set (.raw .undef), .insert] := by decide

end SvelteRender.Pkg11Bindings09.Examples
