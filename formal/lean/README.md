# Lean models (Annex D)

The Lean 4 project of the specification. It uses only the Lean core library (no Mathlib, no
other dependency); the toolchain is pinned in `lean-toolchain`.

```sh
lake build --wfail     # build every library and the executable; fail on any warning
lake env leanchecker   # re-check with the kernel checker
node ../../tools/check-lean-tests.js     # the generated tests of tests/suite/90-formal-* are up to date
node ../../tools/lean-check-diff.js --strict   # SvelteStatic against the conformance suite
```

Every library below is a default target of `lakefile.toml`, so `lake build` (and the `lean` job
of `.github/workflows/ci.yml`) builds and checks all of them.

| Library / target | Content | Documented in |
|---|---|---|
| `SvelteReactivity` | the reactivity machine of `spec/07-reactivity`, with proofs | `spec/93-annex-d-formal/01-lean.md` |
| `SvelteCore` | the shared contract: source positions (`Source`), JavaScript fragments (`Js`) and oracles (`Oracle`, `OracleTable`), scripts (`Script`), style sheets (`Css`), the abstract syntax of components (`Template`), the command registry (`Command`) | `spec/93-annex-d-formal/03-core.md` |
| `SvelteSyntax` | the grammar notation and Match as a relation, the generated grammar of the specification (`SvelteSyntax/Grammar.lean`, from `tools/gen-lean-grammar.js`), well-formedness, an interpreter proved sound and complete with a fuel proved to suffice; provides `parse` | `spec/93-annex-d-formal/04-syntax.md` |
| `SvelteStatic` | static semantics: scoping, mode, early errors, warnings; provides `check` | `spec/93-annex-d-formal/05-static.md` |
| `SvelteRender` | client runtime semantics, with proofs; provides `render` | `spec/93-annex-d-formal/06-render.md` |
| `SvelteSSR` | server rendering and hydration; provides `ssr` and `hydrate` | `spec/93-annex-d-formal/07-ssr.md` |
| `SvelteAsync` | asynchronous reactivity of `spec/08-async`: batches, async expressions, commits, forks, with proofs; command `async` | `spec/93-annex-d-formal/09-async.md` |
| `SvelteStyle` | styling of `spec/17-styling`: selectors and their matching, the selector analysis and PruneStyleSheet, effective selectors, possible renders of a template, with proofs (scoping preserves matching, `:global` escapes the scope, pruning is sound on a fragment); provides `css` | `spec/93-annex-d-formal/08-style.md` |
| `SvelteStdlib` | the standard library of `spec/20-stdlib-reactivity` and `spec/21-stdlib-motion`: SvelteMap, SvelteSet, SvelteDate, createSubscriber, stores, easing, Tween, Spring, with proofs; provides `store`, `map`, `date`, `easing`, `tween` and `spring` | `spec/93-annex-d-formal/10-stdlib.md` |
| `SvelteLegacy` | legacy mode of `spec/91-annex-b-legacy`: OrderReactiveStatements and flushes of reactive statements, legacy state, props, `on:` modifiers, component events, slots, with proofs; provides `legacy-reactive` and `legacy-on` | `spec/93-annex-d-formal/11-legacy.md` |
| `SvelteElements` | custom renderers (`spec/22-custom-renderers`): the renderer contract, renderer-generic programs, renderer independence, crossings; custom element hosts (`spec/19-custom-elements`): attributes, properties, reflection, lifecycle; with proofs; provides `elements` | `spec/93-annex-d-formal/12-elements.md` |
| `svelte-model` (`Main.lean`) | command-line front end | below |

Conventions for every library:

- `SvelteX.lean` is the root and imports every module of `SvelteX/`; the language libraries import
  `SvelteCore` and not `SvelteReactivity`.
- Every definition cites, in its doc comment, the spec clause ids (`sec-...`) and requirement ids
  it models. Simplifications are listed in Annex D.
- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `extern` in proofs. Every
  theorem is listed in the library's `Axioms.lean` with a `#guard_msgs in #print axioms` that
  allows only `propext`, `Classical.choice` and `Quot.sound` (see `SvelteCore/Axioms.lean`).
- JavaScript is never formalized and never axiomatized: it enters as the oracle structures
  `SvelteCore.JsSyntax` and `SvelteCore.JsOracle V H`, which are arguments of the models.

## `svelte-model`

```sh
.lake/build/bin/svelte-model commands            # list the commands as JSON
.lake/build/bin/svelte-model parse < input.json  # read one JSON value, write one JSON value
```

Each library exports `commands : List SvelteCore.Command`; `Main.lean` concatenates them and
dispatches on the first argument. Exit status: 0 on success, 1 for invalid JSON input or an
error reported by the command (`{"error": message}`), 2 for an unknown command, 3 for a planned
command (`SvelteCore.plannedCommands`) that no library provides yet. The JSON form of the
abstract syntax and of the syntax oracle table (`SvelteCore.SyntaxTable`) is the one derived by
`Lean.ToJson`/`Lean.FromJson`; `SvelteCore/Examples.lean` checks the round trip.
