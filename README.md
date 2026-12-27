# Svelte 5 Language Specification

A formal specification of the Svelte 5 component language and a conformance test suite for it, in the spirit of [ECMA-262](https://tc39.es/ecma262/) and [test262](https://github.com/tc39/test262).

- **Specification**: syntax (a machine-checked PEG grammar), static semantics (early errors and warnings with their codes) and runtime semantics (client, server, hydration), written as numbered clauses with ECMA-262 style algorithms.
- **Conformance suite**: tests that an independent compiler and runtime can run to check that they implement the specification. It passes against the reference implementation, the `svelte` version pinned in `package.json`.

> [!IMPORTANT]
> This is an unofficial, community-written draft. It is not published or endorsed by the Svelte team, and it is not part of the Svelte project. Where it disagrees with Svelte, the [Svelte documentation](https://svelte.dev/docs) and the behavior of the released `svelte` package are authoritative. Annex F lists cases where this draft considers the reference implementation to be wrong; these are proposals, not confirmed Svelte bugs.

Read it at https://baseballyama.github.io/svelte.spec/.

## Usage

Requires Node 26 and pnpm 10.

```sh
pnpm install
pnpm dev             # site at http://localhost:5173
pnpm build           # static site in site/build/ (BASE_PATH=/svelte.spec for GitHub Pages)
pnpm check:site      # format, lint and types of the site
pnpm test            # conformance suite against the reference implementation
pnpm test:grammar    # grammar well-formedness and differential test
pnpm coverage        # requirement coverage, writes site/src/lib/generated/coverage.json
```

## Layout

```
spec/            the normative text, one folder per chapter (mdsvex markdown)
grammar/         grammar extraction, checks and PEG interpreter
formal/          Lean models and an executable reference model
tests/           conformance harness, adapters and the suite
tools/           coverage checker
site/            the SvelteKit site that renders spec/
```

The site is compiled, formatted, linted and type checked by [rsvelte](https://github.com/baseballyama/rsvelte). It is a package of its own, because each rsvelte release needs one version of svelte, while the root package pins the reference version that the specification and the tests are about.

See [CONTRIBUTING.md](./CONTRIBUTING.md) for how to write spec text and tests.
