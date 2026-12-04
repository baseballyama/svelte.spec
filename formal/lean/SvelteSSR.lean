/-
  Annex D.7: the library SvelteSSR of the Lean models of the language, for server rendering
  and hydration (chapter 18), with the subcommands `ssr` and `hydrate` of `svelte-model`.
  See spec/93-annex-d-formal/07-ssr.md (sec-annex-d-ssr).

  Files: `Basic` (DOM nodes, names, namespaces), `Serialize` (HTML serialization), `Parse` (the
  HTML parsing model, with SVG and MathML), `RoundTrip` (parse ∘ serialize = id), `Server`
  (server rendering of the core language of SvelteRender, markers, body and head),
  `ServerProofs` (the server output is the client's DOM), `Hydrate` (hydration over instances of
  SvelteRender), `HydrateProofs` (hydration adopts the server output), `Theorems` (end to end,
  updates after hydration, repairs), `Exe` (the commands), `Examples` (build-time checks),
  `Axioms` (axiom audit).
-/
import SvelteCore
import SvelteSSR.Exe
import SvelteSSR.Examples
import SvelteSSR.Axioms
import SvelteSSR.FullExe
import SvelteSSR.AxiomsFull
import SvelteSSR.AxiomsSsrExt
import SvelteSSR.AxiomsSsrInt
import SvelteSSR.AxiomsHydSer
import SvelteSSR.AxiomsRows1822
import SvelteSSR.AxiomsRows1822Store

namespace SvelteSSR

/-- The subcommands of `svelte-model` that this library provides
    (sec-annex-d-core-executable): `ssr` and `hydrate` (sec-annex-d-ssr-executable), and
    `ssr-head` (sec-annex-d-ssr-full-head). -/
def commands : List SvelteCore.Command := Cmd.ssrCommands ++ Head.Cmd.commands

end SvelteSSR
