/-
  Annex D.1, package 07-reactivity-14: the command `svelte-model pkg-07-reactivity-14` (sec-annex-d-core-executable). It runs the
  same machine on the same programs as `svelte-model pkg-07-reactivity-13`; the format is described in
  `Pkg07Reactivity13Command.lean`. The generator of this package uses it for histories with exceptions.
-/
import SvelteReactivity.Pkg07Reactivity13Command

namespace SvelteReactivity.Pkg07Reactivity14.Cmd

/-- The command of the package 07-reactivity-14 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-07-reactivity-14",
     summary := "run a program of nested effects and root effects with exceptions that end flushes (Annex D.1, package 07-reactivity-14)",
     run := SvelteReactivity.Pkg07Reactivity13.Cmd.run }]

end SvelteReactivity.Pkg07Reactivity14.Cmd
