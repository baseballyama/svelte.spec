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
import SvelteAsync.FullExe
import SvelteAsync.FullExamples
import SvelteAsync.FullSSR
import SvelteAsync.FullTheorems
import SvelteAsync.AxiomsFull
import SvelteAsync.AxiomsExt
import SvelteAsync.IntExe
import SvelteAsync.AxiomsInt
import SvelteAsync.Row08Exe
import SvelteAsync.Row08Dom
import SvelteAsync.AxiomsRow08
import SvelteAsync.Row08bExe
import SvelteAsync.AxiomsRow08b
import SvelteAsync.Row08HandleExe
import SvelteAsync.Row08Discard
import SvelteAsync.AxiomsRow08Handle

/-!
  Annex D.9 (sec-annex-d-async): the library SvelteAsync of the Lean models of the language, for
  asynchronous reactivity (chapter 08, sec-async): batches and their views, async expressions in
  the template (sec-async-expressions; async deriveds, sec-async-derived, are modelled only by the
  extended model of the files `Full*.lean`, sec-annex-d-async-full),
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
    `async` (sec-annex-d-async-executable), `async-full` (sec-annex-d-async-full-executable), and
    `async-ext` and `async-eager` (sec-annex-d-async-ext-executable), `async-int`
    (sec-annex-d-async-int-executable), `async-row08` (sec-annex-d-async-row08) and `async-row08b`
    (sec-annex-d-async-row08-nest, sec-annex-d-async-row08-destroy), and `async-row08-handle`
    (sec-annex-d-async-row08-handle). -/
def commands : List SvelteCore.Command := asyncCommands ++ Full.fullCommands ++ extCommands ++ Full.Conn.intCommands ++
  Full.Row08.row08Commands ++ Full.Row08.row08bCommands ++ Full.Row08.row08HandleCommands

end SvelteAsync
