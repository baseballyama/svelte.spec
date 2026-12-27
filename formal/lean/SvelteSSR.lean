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
import SvelteSSR.Pkg18SsrHydration06Audit
import SvelteSSR.Pkg18SsrHydration06Command
import SvelteSSR.Pkg18SsrHydration06Examples
import SvelteSSR.Pkg18SsrHydration06Axioms
import SvelteSSR.Pkg18SsrHydration01Digest
import SvelteSSR.Pkg18SsrHydration01Prefix
import SvelteSSR.Pkg18SsrHydration01
import SvelteSSR.Pkg18SsrHydration01Restrict
import SvelteSSR.Pkg18SsrHydration01First
import SvelteSSR.Pkg18SsrHydration01Perform
import SvelteSSR.Pkg18SsrHydration01Proofs
import SvelteSSR.Pkg18SsrHydration01Result
import SvelteSSR.Pkg18SsrHydration01Tiny
import SvelteSSR.Pkg18SsrHydration01Command
import SvelteSSR.Pkg18SsrHydration01Examples
import SvelteSSR.Pkg18SsrHydration01Axioms
import SvelteSSR.Pkg13Transitions02
import SvelteSSR.Pkg13Transitions02Examples
import SvelteSSR.Pkg13Transitions02Axioms
import SvelteSSR.Pkg18SsrHydration02
import SvelteSSR.Pkg18SsrHydration02Command
import SvelteSSR.Pkg18SsrHydration02Closed
import SvelteSSR.Pkg18SsrHydration02Trace
import SvelteSSR.Pkg18SsrHydration02Props
import SvelteSSR.Pkg18SsrHydration02Single
import SvelteSSR.Pkg18SsrHydration02Rerender
import SvelteSSR.Pkg18SsrHydration02Results
import SvelteSSR.Pkg18SsrHydration02Fresh
import SvelteSSR.Pkg18SsrHydration02Head
import SvelteSSR.Pkg18SsrHydration02Order
import SvelteSSR.Pkg18SsrHydration02HeadOrder
import SvelteSSR.Pkg18SsrHydration02Examples
import SvelteSSR.Pkg18SsrHydration02Axioms
import SvelteSSR.Pkg11Bindings04
import SvelteSSR.Pkg11Bindings04Start
import SvelteSSR.Pkg11Bindings04Tree
import SvelteSSR.Pkg11Bindings04Elements
import SvelteSSR.Pkg11Bindings04Reach
import SvelteSSR.Pkg11Bindings04Options
import SvelteSSR.Pkg11Bindings04Command
import SvelteSSR.Pkg11Bindings04Examples
import SvelteSSR.Pkg11Bindings04Axioms
import SvelteSSR.Pkg18SsrHydration03Command
import SvelteSSR.Pkg18SsrHydration03Examples
import SvelteSSR.Pkg18SsrHydration03Axioms
import SvelteSSR.Pkg18SsrHydration04Command
import SvelteSSR.Pkg18SsrHydration04Examples
import SvelteSSR.Pkg18SsrHydration04Axioms
import SvelteSSR.Pkg18SsrHydration05
import SvelteSSR.Pkg18SsrHydration05Proofs
import SvelteSSR.Pkg18SsrHydration05Attrs
import SvelteSSR.Pkg18SsrHydration05Reqs
import SvelteSSR.Pkg18SsrHydration05Command
import SvelteSSR.Pkg18SsrHydration05Examples
import SvelteSSR.Pkg18SsrHydration05Axioms
import SvelteSSR.Pkg92AnnexCDiagnostics05Command
import SvelteSSR.Pkg92AnnexCDiagnostics05Examples
import SvelteSSR.Pkg92AnnexCDiagnostics05Axioms
import SvelteSSR.Pkg10TemplateTags06
import SvelteSSR.Pkg10TemplateTags06Axioms
import SvelteSSR.Pkg09ControlFlow08Command
import SvelteSSR.Pkg09ControlFlow08Examples
import SvelteSSR.Pkg09ControlFlow08Axioms
import SvelteSSR.Pkg12Events07
import SvelteSSR.Pkg12Events07Server
import SvelteSSR.Pkg12Events07Output
import SvelteSSR.Pkg12Events07Hydrate
import SvelteSSR.Pkg12Events07Replay
import SvelteSSR.Pkg12Events07Command
import SvelteSSR.Pkg12Events07Examples
import SvelteSSR.Pkg12Events07Axioms
import SvelteSSR.Pkg16SpecialElements07Command
import SvelteSSR.Pkg16SpecialElements07Examples
import SvelteSSR.Pkg16SpecialElements07Axioms
import SvelteSSR.Pkg16SpecialElements09Server
import SvelteSSR.Pkg16SpecialElements09Axioms
import SvelteSSR.Pkg19CustomElements08Command
import SvelteSSR.Pkg19CustomElements08Examples
import SvelteSSR.Pkg19CustomElements08Axioms
import SvelteSSR.Pkg02Markup08Command
import SvelteSSR.Pkg02Markup08Examples
import SvelteSSR.Pkg02Markup08Axioms
import SvelteSSR.Pkg05DerivedEffects09
import SvelteSSR.Pkg05DerivedEffects09Effects
import SvelteSSR.Pkg05DerivedEffects09Value
import SvelteSSR.Pkg05DerivedEffects09Trace
import SvelteSSR.Pkg05DerivedEffects09Later
import SvelteSSR.Pkg05DerivedEffects09Reqs
import SvelteSSR.Pkg05DerivedEffects09Replay
import SvelteSSR.Pkg05DerivedEffects09Calls
import SvelteSSR.Pkg05DerivedEffects09Command
import SvelteSSR.Pkg05DerivedEffects09Examples
import SvelteSSR.Pkg05DerivedEffects09Axioms
import SvelteSSR.Pkg08Async09Command
import SvelteSSR.Pkg08Async09Examples
import SvelteSSR.Pkg08Async09Axioms
import SvelteSSR.Pkg09ControlFlow09Hydrate
import SvelteSSR.Pkg09ControlFlow09Examples
import SvelteSSR.Pkg09ControlFlow09Axioms
import SvelteSSR.Pkg02Markup09
import SvelteSSR.Pkg02Markup09Command
import SvelteSSR.Pkg02Markup09Examples
import SvelteSSR.Pkg02Markup09Axioms
import SvelteSSR.Pkg08Async10Command
import SvelteSSR.Pkg08Async10Examples
import SvelteSSR.Pkg08Async10Axioms
import SvelteSSR.Pkg00Front11Command
import SvelteSSR.Pkg00Front11Examples
import SvelteSSR.Pkg00Front11Axioms
import SvelteSSR.Pkg02Markup10
import SvelteSSR.Pkg02Markup10Command
import SvelteSSR.Pkg02Markup10Examples
import SvelteSSR.Pkg02Markup10Axioms
import SvelteSSR.Pkg06Props10
import SvelteSSR.Pkg06Props10Command
import SvelteSSR.Pkg06Props10Run
import SvelteSSR.Pkg06Props10Decl
import SvelteSSR.Pkg06Props10Ids
import SvelteSSR.Pkg06Props10Parse
import SvelteSSR.Pkg06Props10Back
import SvelteSSR.Pkg06Props10Inspect
import SvelteSSR.Pkg06Props10Client
import SvelteSSR.Pkg06Props10Examples
import SvelteSSR.Pkg06Props10Axioms
import SvelteSSR.Pkg07Reactivity10Command
import SvelteSSR.Pkg07Reactivity10Examples
import SvelteSSR.Pkg07Reactivity10Axioms
import SvelteSSR.Pkg10TemplateTags10
import SvelteSSR.Pkg10TemplateTags10Life
import SvelteSSR.Pkg10TemplateTags10Shows
import SvelteSSR.Pkg10TemplateTags10Reqs
import SvelteSSR.Pkg10TemplateTags10Hydrate
import SvelteSSR.Pkg10TemplateTags10Command
import SvelteSSR.Pkg10TemplateTags10Examples
import SvelteSSR.Pkg10TemplateTags10Axioms
import SvelteSSR.Pkg14ElementDirectives10Server
import SvelteSSR.Pkg14ElementDirectives10HydrateThm
import SvelteSSR.Pkg14ElementDirectives10Command
import SvelteSSR.Pkg14ElementDirectives10Examples
import SvelteSSR.Pkg14ElementDirectives10Axioms
import SvelteSSR.Pkg15Components11Command
import SvelteSSR.Pkg15Components11Axioms
import SvelteSSR.Pkg16SpecialElements10Command
import SvelteSSR.Pkg16SpecialElements10Examples
import SvelteSSR.Pkg16SpecialElements10Axioms
import SvelteSSR.Pkg02Markup11
import SvelteSSR.Pkg02Markup11Command
import SvelteSSR.Pkg02Markup11Examples
import SvelteSSR.Pkg02Markup11Axioms
import SvelteSSR.Pkg02Markup12
import SvelteSSR.Pkg02Markup12Command
import SvelteSSR.Pkg02Markup12Examples
import SvelteSSR.Pkg02Markup12Axioms
import SvelteSSR.Pkg04State12Command
import SvelteSSR.Pkg04State12Examples
import SvelteSSR.Pkg04State12Axioms

namespace SvelteSSR

/-- The subcommands of `svelte-model` that this library provides
    (sec-annex-d-core-executable): `ssr` and `hydrate` (sec-annex-d-ssr-executable), and
    `ssr-head` (sec-annex-d-ssr-full-head). -/
def commands : List SvelteCore.Command := Cmd.ssrCommands ++ Head.Cmd.commands

end SvelteSSR
