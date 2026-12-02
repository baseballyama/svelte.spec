/-
  Annex D.7: the library SvelteSSR of the Lean models of the language, for server rendering
  and hydration (chapter 18), with the subcommands `ssr` and `hydrate` of `svelte-model`.
  See spec/93-annex-d-formal/07-ssr.md (sec-annex-d-ssr).

  Files: `Basic` (DOM, names), `Serialize` (HTML serialization), `Parse` (the HTML parsing
  model), `RoundTrip` (parse ∘ serialize = id, escaping safety), `Template` (template subset,
  oracle, evaluation, server and client trees), `Hydrate` (hydration), `Theorems` (main
  theorems), `Exe` (the commands), `Examples` (build-time checks), `Axioms` (axiom audit).
-/
import SvelteCore
import SvelteSSR.Exe
import SvelteSSR.Examples
import SvelteSSR.Axioms

namespace SvelteSSR

/-- The subcommands of `svelte-model` that this library provides
    (sec-annex-d-core-executable): `ssr` and `hydrate` (sec-annex-d-ssr-executable). -/
def commands : List SvelteCore.Command := ssrCommands

end SvelteSSR
