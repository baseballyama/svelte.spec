/-
  Annex D.3 (SvelteCore): subcommands of the command-line front end `svelte-model`.

  Each library of the models contributes a list of commands (`SvelteSyntax.commands`, ...);
  `Main.lean` dispatches on the first command-line argument, reads one JSON value from standard
  input, and writes one JSON value to standard output. See formal/lean/README.md and
  spec/93-annex-d-formal/03-core.md (sec-annex-d-core-executable).
-/
import Lean.Data.Json

namespace SvelteCore

/-- A subcommand of `svelte-model` (sec-annex-d-core-executable): its name, a one-line summary,
    and its function from the input JSON to the output JSON. An `error` result is reported as
    `{"error": message}` with exit status 1. -/
structure Command where
  name : String
  summary : String
  run : Lean.Json → Except String Lean.Json

/-- The subcommands planned for the libraries of the models, with the library expected to provide
    each (sec-annex-d-core-executable): `parse` (the grammar and tree construction,
    sec-component-syntax, sec-tree-construction), `check` (the early errors and warnings of the
    static semantics, sec-diagnostic-codes), `render` (client rendering, sec-instantiatefragment,
    sec-term-mount), `ssr` (server rendering, sec-term-server-rendering), `hydrate`
    (sec-term-hydration) and `css` (the scoping and pruning of the style sheet of a component
    given its template, sec-scoped-styles, sec-css-output). A planned command that no library provides yet is reported as not
    implemented. -/
def plannedCommands : List (String × String) :=
  [("parse", "SvelteSyntax"), ("check", "SvelteStatic"), ("render", "SvelteRender"),
   ("ssr", "SvelteSSR"), ("hydrate", "SvelteSSR"), ("css", "SvelteStyle")]

end SvelteCore
