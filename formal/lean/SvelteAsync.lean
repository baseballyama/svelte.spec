import SvelteCore
import SvelteAsync.Basic
import SvelteAsync.Machine
import SvelteAsync.Lemmas
import SvelteAsync.Invariants
import SvelteAsync.Theorems
import SvelteAsync.Fork
import SvelteAsync.Examples
import SvelteAsync.Exe
import SvelteAsync.Axioms

/-!
  Annex D.9 (sec-annex-d-async): the library SvelteAsync of the Lean models of the language, for
  asynchronous reactivity (chapter 08, sec-async): batches and their views, async expressions in
  the template (sec-async-expressions; async deriveds, sec-async-derived, are not modelled),
  synchronized updates and their commits (sec-async-batches), `$effect.pending()` (sec-async-effect-pending), abort signals
  (sec-async-abort-signal) and `fork()` (sec-async-fork), with proofs of the guarantees of
  sec-async-batches and sec-async-fork, and the subcommand `async` of `svelte-model`.

  The synchronous reactivity is taken from `SvelteReactivity` (the values of deriveds are
  `SvelteReactivity.trueVal`). JavaScript enters only as a parameter: the value type, the
  functions of deriveds and the requests of async expressions are arbitrary, and the outcomes of
  asynchronous operations are inputs of the machine (sec-annex-d-core-javascript).
-/

namespace SvelteAsync

/-- The subcommands of `svelte-model` that this library provides (sec-annex-d-core-executable):
    `async` (sec-annex-d-async-executable). -/
def commands : List SvelteCore.Command := asyncCommands

end SvelteAsync
