import SvelteCore
import SvelteAsync.Machine
import SvelteAsync.Examples
import SvelteAsync.Exe

/-!
  Annex D: the library SvelteAsync of the Lean models of the language, for asynchronous
  reactivity (chapter 08, sec-async): async expressions and deriveds (sec-async-expressions,
  sec-async-derived), top-level `await` in scripts, synchronized updates, pending state, abort
  signals, `fork`, and asynchronous server rendering.

  This root is a placeholder: the library does not model anything yet and provides no
  subcommand of `svelte-model`. Its modules go in `SvelteAsync/`, and this file imports each of
  them. JavaScript enters only through the oracles of `SvelteCore` (sec-annex-d-core-javascript).
-/

namespace SvelteAsync

/-- The subcommands of `svelte-model` that this library provides (sec-annex-d-core-executable):
    none yet. -/
def commands : List SvelteCore.Command := asyncCommands

end SvelteAsync
