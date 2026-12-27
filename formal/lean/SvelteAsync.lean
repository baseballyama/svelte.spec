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
import SvelteAsync.Pkg08Async02Exe
import SvelteAsync.Pkg08Async02Examples
import SvelteAsync.AxiomsPkg08Async02
import SvelteAsync.Pkg08Async03Exe
import SvelteAsync.Pkg08Async03Examples
import SvelteAsync.AxiomsPkg08Async03
import SvelteAsync.Pkg08Async04Examples
import SvelteAsync.AxiomsPkg08Async04
import SvelteAsync.Pkg08Async05Examples
import SvelteAsync.AxiomsPkg08Async05
import SvelteAsync.Pkg08Async06Exe
import SvelteAsync.Pkg08Async06Examples
import SvelteAsync.AxiomsPkg08Async06
import SvelteAsync.Pkg08Async07Exe
import SvelteAsync.Pkg08Async07Examples
import SvelteAsync.AxiomsPkg08Async07
import SvelteAsync.Pkg92AnnexCDiagnostics06Exe
import SvelteAsync.Pkg92AnnexCDiagnostics06Examples
import SvelteAsync.Pkg92AnnexCDiagnostics06Axioms
import SvelteAsync.Pkg08Async08Exe
import SvelteAsync.Pkg08Async08Examples
import SvelteAsync.AxiomsPkg08Async08
import SvelteAsync.Pkg11Bindings11
import SvelteAsync.Pkg11Bindings11Thm
import SvelteAsync.Pkg11Bindings11Exe
import SvelteAsync.Pkg11Bindings11Examples
import SvelteAsync.Pkg11Bindings11Axioms
import SvelteAsync.Pkg04State12Thm
import SvelteAsync.Pkg04State12Exe
import SvelteAsync.Pkg04State12Examples
import SvelteAsync.Pkg04State12Axioms
import SvelteAsync.Pkg06Props12Exe
import SvelteAsync.Pkg06Props12Examples
import SvelteAsync.Pkg06Props12Axioms
import SvelteAsync.Pkg10TemplateTags12
import SvelteAsync.Pkg10TemplateTags12Inv
import SvelteAsync.Pkg10TemplateTags12Steps
import SvelteAsync.Pkg10TemplateTags12Reqs
import SvelteAsync.Pkg10TemplateTags12Exe
import SvelteAsync.Pkg10TemplateTags12Examples
import SvelteAsync.Pkg10TemplateTags12Axioms
import SvelteAsync.Pkg16SpecialElements12Exe
import SvelteAsync.Pkg16SpecialElements12Examples
import SvelteAsync.Pkg16SpecialElements12Axioms
import SvelteAsync.Pkg16SpecialElements13Exe
import SvelteAsync.Pkg16SpecialElements13Examples
import SvelteAsync.Pkg16SpecialElements13Axioms
import SvelteAsync.Pkg08Async11Exe
import SvelteAsync.Pkg08Async11Examples
import SvelteAsync.Pkg08Async11Axioms
import SvelteAsync.Pkg08Async12Exe
import SvelteAsync.Pkg08Async12Thm
import SvelteAsync.Pkg08Async12Examples
import SvelteAsync.Pkg08Async12Axioms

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
    (sec-annex-d-async-row08-handle), and `pkg-08-async-02`, `pkg-08-async-03`,
    `pkg-08-async-04`, `pkg-08-async-05`, `pkg-08-async-06`, `pkg-08-async-07`, `pkg-08-async-08`,
    `pkg-08-async-11`, `pkg-08-async-12`,
    `pkg-04-state-12`, `pkg-06-props-12`, `pkg-16-special-elements-12`, `pkg-16-special-elements-13`
    and `pkg-92-annex-c-diagnostics-06` (the work packages of these names), `declaration-tags-async` (package 10-template-tags-12) and `bindings-focus`
    (package 11-bindings-11). -/
def commands : List SvelteCore.Command := asyncCommands ++ Full.fullCommands ++ extCommands ++ Full.Conn.intCommands ++
  Full.Row08.row08Commands ++ Full.Row08.row08bCommands ++ Full.Row08.row08HandleCommands ++
  Full.Pkg08Async02.pkg08Async02Commands ++ Full.Pkg08Async03.pkg08Async03Commands ++
  Full.Pkg08Async04.pkg08Async04Commands ++ Full.Pkg08Async05.pkg08Async05Commands ++
  Full.Pkg08Async06.pkg08Async06Commands ++ Full.Pkg08Async07.pkg08Async07Commands ++
  Pkg08Async08.pkg08Async08Commands ++ Pkg04State12.pkg04State12Commands ++ Pkg06Props12.pkg06Props12Commands ++
  Pkg10TemplateTags12.Cmd.commands ++ Full.Pkg11Bindings11.commands ++ [Pkg16SpecialElements12.Exe.command, Pkg16SpecialElements13.Exe.command] ++
  [Pkg08Async11.Exe.command] ++ Pkg08Async12.Cmd.commands ++
  Pkg92AnnexCDiagnostics06.pkg92AnnexCDiagnostics06Commands

end SvelteAsync
