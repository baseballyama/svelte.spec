/-
  Annex D.9 (SvelteAsync), work package 92-annex-c-diagnostics-06: examples. The hypotheses of the theorems
  hold for programs of the executable, in every situation that the requirements speak of; and in async mode
  the same calls call their functions, so that the theorems are not true for want of calls.
-/
import SvelteAsync.Pkg92AnnexCDiagnostics06Exe

namespace SvelteAsync.Pkg92AnnexCDiagnostics06.Examples

/-- `fork(() => mark('fn'))`, whose exception is caught. -/
def aFork : Code Int := .fork (.mark "fn" (.done 0)) (fun _ => .done 0)

/-- `hydratable('k', () => (mark('fn'), 1))`, whose exception is caught. -/
def aHyd : Code Int := .hydratable "k" (.mark "fn" (.done 1)) (fun _ => .done 0)

/-- `p` and then nothing. -/
def at_ (pl : Place) (p : Code Int) : Code Int := .within pl p (fun _ => .done 0)

/-- `p` after a module was loaded. -/
def after (async : Bool) (p : Code Int) : Code Int := .load async (.done 0) (fun _ => p)

/-- The hypotheses of `fork_requires_async`, also after a module that was compiled without the option. -/
theorem fork_example : ∃ post, traceOf (cfg0 .client false) world0 (after false aFork) = [.load false] ++ .call 0 .fork false :: post ∧
    (.load true : Ev Int) ∉ [Ev.load false] := ⟨_, rfl, by simp⟩

/-- The hypotheses of `hydratable_requires_async` on the server and on the client, outside of a render and
  during one. -/
theorem hydratable_example (side : Side) (dev : Bool) :
    ∃ post, traceOf (cfg0 side dev) world0 aHyd = [] ++ .call 0 (.hydratable "k") false :: post := by
  cases side <;> cases dev <;> exact ⟨_, rfl⟩

theorem render_example (dev awaited : Bool) : ∃ post,
    traceOf (cfg0 .server dev) world0 (at_ (.render awaited) aHyd) = [] ++ .call 0 (.hydratable "k") true :: post := by
  cases dev <;> cases awaited <;> exact ⟨_, rfl⟩

theorem mount_example (dev : Bool) : ∃ post,
    traceOf (cfg0 .client dev) world0 (at_ .mount aHyd) = [] ++ .call 0 (.hydratable "k") true :: post := by
  cases dev <;> exact ⟨_, rfl⟩

theorem hydrate_example (dev : Bool) (tr : List (String × String)) : ∃ post,
    traceOf (cfg0 .client dev) world0 (at_ (.hydrate tr) aHyd) = [] ++ .call 0 (.hydratable "k") true :: post := by
  cases dev <;> exact ⟨_, rfl⟩

/-- The hypothesis of `required_only_then`. -/
theorem raised_example : traceOf (cfg0 .client false) world0 aFork =
    [.call 0 .fork false] ++ .raised 0 .asyncRequired :: [] := rfl

-- in async mode the functions run
#guard traceOf (cfg0 .client false) world0 (after true aFork) =
  [.load true, .call 0 .fork false, .enter 0, .mark "fn", .returned 0]
#guard traceOf (cfg0 .client false) world0 (after true aHyd) =
  [.load true, .call 0 (.hydratable "k") false, .enter 0, .mark "fn", .returned 0]
#guard traceOf (cfg0 .server false) world0 (after true (at_ (.render true) aHyd)) =
  [.load true, .call 0 (.hydratable "k") true, .enter 0, .mark "fn", .returned 0]
-- the later checks: an active effect, no current render, a key that was not transferred
#guard traceOf (cfg0 .client false) world0 (after true (at_ .effect aFork)) =
  [.load true, .call 0 .fork false, .raised 0 .timing]
#guard traceOf (cfg0 .server false) world0 (after true aHyd) =
  [.load true, .call 0 (.hydratable "k") false, .raised 0 .contextRequired]
#guard traceOf (cfg0 .client true) world0 (after true (at_ (.hydrate []) aHyd)) =
  [.load true, .call 0 (.hydratable "k") true, .raised 0 .missingRequired]
-- a transferred value and a second call of the server do not call the function
#guard traceOf (cfg0 .client true) world0 (after true (at_ (.hydrate [("k", "7")]) aHyd)) =
  [.load true, .call 0 (.hydratable "k") true, .returned 0]
#guard traceOf (cfg0 .server false) world0 (after true (at_ (.render true) (.hydratable "k" (.done 1) (fun _ => aHyd)))) =
  [.load true, .call 0 (.hydratable "k") true, .enter 0, .returned 0, .call 1 (.hydratable "k") true, .returned 1]
-- the server runtime's `fork` throws in both modes, and not for want of async mode
#guard traceOf (cfg0 .server false) world0 aFork = [.call 0 .fork false, .raised 0 .unavailable]
#guard traceOf (cfg0 .server false) world0 (after true aFork) = [.load true, .call 0 .fork false, .raised 0 .unavailable]
-- a module that a function loads: the calls after it are in async mode
#guard traceOf (cfg0 .client false) world0 (.hydratable "k" (.done 1) (fun _ => after true aHyd)) =
  [.call 0 (.hydratable "k") false, .raised 0 .asyncRequired, .load true, .call 1 (.hydratable "k") false, .enter 1,
    .mark "fn", .returned 1]

end SvelteAsync.Pkg92AnnexCDiagnostics06.Examples
