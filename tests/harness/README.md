# Conformance harness

This directory contains the runner for the Svelte 5 conformance suite in [`tests/suite`](../suite). It plays the role that `INTERPRETING.md` and a host harness play for test262: it defines how each test is run against an implementation and what counts as passing. Test authoring rules are in [CONTRIBUTING.md](../../CONTRIBUTING.md), section 6; this document is for people running the suite or plugging in another implementation.

## Running

```sh
pnpm test                                  # every test, reference implementation
pnpm test suite/09-control-flow            # filter by path substring (several filters allowed)
pnpm test _examples/runtime-transition -v  # one test, verbose (per-mode results and captured output)
pnpm test --adapter ./my-adapter.js        # another implementation
pnpm test --level diagnostic               # conformance level: language, diagnostic or reference (default)
pnpm test --bail                           # stop at the first failure
pnpm test --json report.json               # machine-readable results
pnpm test --workers 4                      # number of worker processes (default: CPUs - 1)
```

The exit code is non-zero when a test fails, when an expected failure passes at the reference level (stale entry), or when the expected-failures file names a test that does not exist.

## Conformance levels

The specification divides its requirements into three conformance levels (spec clause `sec-conformance-levels`): **language** (syntax, acceptance and rejection, runtime semantics), **diagnostic** (adds error and warning codes, and the conditions and counts of warnings with codes the specification defines) and **reference** (adds everything needed to match the reference implementation exactly, such as the absence of warnings with codes the specification does not define). Each level includes the ones before it. `--level <level>` runs the suite at a level; the default is `reference`, the level the reference implementation is checked at.

At a lower level the runner relaxes the assertions that belong to a higher level:

| assertion | `language` | `diagnostic` | `reference` |
|---|---|---|---|
| `compile-error`: `error.code` | compilation must fail; the code is not read (`errorCode` is not called) | the code must equal `error.code` | same |
| `warnings` (compile warnings, every kind) | not checked; compilation must still succeed | codes that are neither in the Annex C catalogue nor expected are dropped, then the multiset must equal `warnings` | the multiset must equal `warnings` |
| `runtimeError` | an error must be thrown or reported in the mode; the code is not read | the code must equal it | same |
| `runtimeWarnings`, and the default "no runtime warnings" of the client and hydrate modes | not checked | as for compile warnings | the multiset must equal it (see [Errors and warnings](#errors-and-warnings)) |
| HTML, `head`, `test()`, `testServer()`, empty target after unmount | checked | checked | checked |

The catalogue of codes defined by the specification is read from the rows of `spec/92-annex-c-diagnostics/*.md` that start with a code in code font (`` | `code` | ``).

A test can also declare `level: 'diagnostic'` or `level: 'reference'`: it is then not run (reported as skipped) below that level. Tests do so when the relaxations are not enough, for example when `test()` itself inspects `warnings` or error codes, or when the test exercises a requirement that the spec assigns to the reference level. `test()` and `testServer()` receive the current level as `level`, so a test may instead guard such assertions.

The expected-failures file is written for the reference level. At a lower level, a listed test that passes (because the failing assertion is relaxed) is counted as "expected failures passing at level ..." and does not fail the run.

`pnpm coverage` (`tools/coverage.js`) checks that every requirement of the spec has a test; see the header of that file.

## Plugging in an implementation

1. Install your runtime package somewhere and write an adapter module next to it, following [ADAPTER.md](./ADAPTER.md). The adapter supplies the compiler entry points and says how to read error and warning codes. The runtime is found by the package name the adapter declares; test files and compiled components import `svelte` / `svelte/*`, and the harness redirects those imports to your package.
2. Run `node tests/harness/run.js --adapter path/to/adapter.js`.
3. Optionally list known failures in `path/to/adapter.expected-failures.json` (see ADAPTER.md).

The harness needs only Node (v22.15+ for `module.registerHooks` and `stripTypeScriptTypes`; developed on v26) and `jsdom`.

## What a test is

A test is a directory under `tests/suite/` containing a `test.js` whose default export is `defineTest({...})` from `#harness` (`tests/harness/api.js`), the entry `main.svelte` (or `main.svelte.js` / `main.svelte.ts` for a module test), and any other files it imports. Test ids are directory paths relative to `tests/suite` (`09-control-flow/each-keyed`). Directories whose names start with `_` (like `_examples`) are run but are ignored by the coverage checker.

`defineTest` validates the definition: unknown fields, fields that do not apply to the kind, and malformed values are reported as a failure of the test.

## How each kind is run

Compile options passed to the adapter are the test's `compileOptions` plus `filename`, `generate` and `dev` (`dev` comes from `compileOptions.dev`, default `false`).

### `compile`, `compile-error`, `compile-warning`

Only the entry file is compiled, with `generate: 'client'`.

What follows describes the reference level; see [Conformance levels](#conformance-levels) for the relaxations at the other levels.

- `compile`: compilation must succeed. If `warnings` is given, the multiset of warning codes must equal it (order-insensitive; `[]` means no warnings).
- `compile-error`: compilation must throw, and `adapter.errorCode(thrown)` must equal `error.code`.
- `compile-warning`: compilation must succeed and the multiset of warning codes must equal `warnings`.

### `runtime` and `ssr`

All files of the test directory are compiled for the targets that the modes need (client for `client`/`hydrate`, server for `server`/`hydrate`) into `tests/.output/<test>/<prod|dev>/<client|server>/`, under their source file names:

| source | treatment |
|---|---|
| `*.svelte` | `adapter.compile` |
| `*.svelte.js` | `adapter.compileModule` |
| `*.svelte.ts` | type annotations removed by Node's `stripTypeScriptTypes` (strip mode: erasable syntax only), then `adapter.compileModule` |
| `test.js` (top level) | not copied |
| anything else (`.js`, `.json`, ...) | copied verbatim |

Because names are kept, relative imports between files need no rewriting. Output is reused while the sources, options and adapter identity are unchanged. If `warnings` is given on a runtime test, the warnings of all compiled files (client target, or server if there is no client mode) must equal it; otherwise compile warnings are ignored.

For a component test, each mode runs as follows. `props` is a fresh shallow copy of the test's `props` for each mode.

- **client**: the document is reset (`<main>` target, compiled CSS in the head, clock at 0). `mount(main, { target, props })`, then `flushSync()`. If `html` is given, `target.innerHTML` must equal it (`htmlEqual`). Then `test(ctx)` runs, followed by `flushSync()`. Finally `unmount(instance)` is awaited and the target must be empty (comments ignored).
- **server**: `render(main, { props })` from `<package>/server` (awaited when `compileOptions.experimental.async` is set). If `ssrHtml ?? html` is given, the body must equal it; if `head` is given, the head must equal it. Then `testServer({ html, head, assert, logs, warnings, props, mode })` runs if defined. `test()` is not called.
- **hydrate**: the server render is placed in the target (`target.innerHTML = body`, head appended to the document head); logs and warnings captured so far are discarded; then `hydrate(main, { target, props })` and everything as in client mode.

`kind: 'ssr'` runs only the server mode. Default modes for `runtime` are `['client', 'server', 'hydrate']`.

Module tests (entry `main.svelte.js` or `main.svelte.ts`) default to `['client', 'server']` (hydrate is not allowed): client mode imports the client-compiled module and calls `test(ctx)` with `ctx.module` set to its namespace; server mode imports the server-compiled module and calls `testServer({ module, ... })` if defined.

### The `test()` context

| name | value |
|---|---|
| `target` | the `<main>` mount target |
| `assert` | `node:assert/strict` plus `assert.htmlEqual(actual, expected, message?)` |
| `flushSync` | the runtime's `flushSync`, followed by any pending `onfinish` handlers of finished animations (see below). Prefer it to importing `flushSync` directly. |
| `tick` | the runtime's `tick` |
| `raf` | the fake clock: `raf.tick(ms)` and `raf.time` |
| `logs` | `console.log` calls made since the mount (an entry is the single argument, or the array of arguments) |
| `warnings` | runtime warning codes captured since the mount |
| `window`, `document` | the jsdom window and document |
| `mode` | `'client'` or `'hydrate'` |
| `props` | the props object passed to the component |
| `instance` | the value returned by `mount` / `hydrate` (the component's exports) |
| `module` | module tests only: the compiled module namespace |
| `level` | the conformance level the suite runs at (`'language'`, `'diagnostic'` or `'reference'`) |

`test()` may be async. Each mode has a timeout of `timeout` ms (default 5000) for `test()`, `testServer()` and async rendering; a worker process that stops responding (e.g. an infinite loop) is killed and the test fails.

Tests share a worker process with other tests of the same group (production or development, with or without `experimental.async`), so runtime state that a test leaves behind can change the outcome of a later test in the same worker. A test that leaves such state and cannot clean it up through the public API (for example a batch of the reference implementation that is never processed, Annex F `sec-annex-f-nested-flush-leak`) declares `isolate: true`; it then runs in a worker process of its own. So does a test that such state of the reference would affect and that cannot be protected otherwise, for example a compile test of a warning that the compiler can miss after an earlier compilation (Annex F `sec-annex-f-bidi`).

### Errors and warnings

As above, this is the reference level; lower levels relax these checks ([Conformance levels](#conformance-levels)).

- `runtimeError` (a code, or `{ client?, server?, hydrate? }`): an error must be thrown by mount/hydrate/render, by `test()`, or reported as uncaught (an error event on the window, an uncaught exception or an unhandled rejection) during the mode, and `adapter.errorCode` of the first such error must equal the code. Without `runtimeError`, any thrown or uncaught error fails the mode.
- `runtimeWarnings` (codes, order-insensitive multiset; or `{ client?, server?, hydrate? }`): the warning codes extracted with `adapter.warningCode` from all `console.warn` calls during the mode must equal it. An array applies to the client and hydrate modes (and to the server mode of `kind: 'ssr'`). If omitted, client and hydrate modes must emit no runtime warnings, and server-mode warnings are not checked.
- `console.warn` calls that are not Svelte warnings, `console.error`, `console.info` and `console.debug` are captured and printed with failures (and always with `--verbose`).

## DOM environment

Each worker process creates one jsdom window and exposes its properties as globals (`window`, `document`, `Node`, `HTMLElement`, every `*Event` class, `EventTarget`, `AbortController`, `navigator`, ...). Node's own timers, `queueMicrotask`, `URL`, `fetch`, `crypto` and `console` are kept. Before every mode, `document.head` and `document.body` are reset and the target is a fresh `<main>`. `globalThis.__svelte` is deleted.

**Clock.** `requestAnimationFrame`, `cancelAnimationFrame` and `performance.now()` are fake. Time starts at 0 for every mode and only moves with `raf.tick(ms)`, which:

1. sets the clock to `ms` (absolute, not a delta);
2. calls `flushSync` (as in the table above);
3. advances every running Web Animation;
4. runs the animation frame callbacks that were queued before this tick;
5. calls `flushSync` again.

`setTimeout` and friends are real timers and are not affected by the fake clock.

**Web Animations.** `Element.prototype.animate` and `getAnimations` are polyfilled. An animation applies its interpolated keyframes as inline styles on the element (numbers in matching positions are interpolated linearly, other values switch at the midpoint), finishes when the clock passes `delay + duration`, then clears the styles unless `fill` is `forwards` or `both`, and calls `onfinish`. If `onfinish` is assigned to an animation that has already finished (for example a zero-duration animation), the handler runs at the next `flushSync()` passed to the test, `raf.tick()`, or microtask, whichever comes first. `cancel()`, `finish()`, `pause()` and `play()` are supported.

**HTML comparison** (`assert.htmlEqual` and the harness's `html`/`ssrHtml`/`head` checks) parses both strings in jsdom and normalizes them: comments removed (this hides hydration markers), whitespace runs collapsed to a single space, element content trimmed, whitespace-only text between elements turned into a line break, attributes sorted, text directly inside SVG elements other than `text`/`tspan` dropped, scoping classes removed (via `adapter.isScopingClass`), and empty `style` attributes dropped (the polyfill leaves them behind; browsers do not). The normalization is adapted from Svelte's own test suite (MIT).

## Process model

Runtime state of an implementation is global (and `development` vs `production` is decided by export conditions at module resolution time), so tests are grouped by `dev`, and each group is split across worker processes (`worker.js`). Within a worker, tests run one after another. The client and server builds are loaded side by side in the same process, as separate module graphs (`hooks.js`).

Consequences:

- A test can leak global state (a timer, a listener on `window`) into later tests in the same worker. Clean up in `test()`.
- Server rendering runs in a process where `window` and `document` exist. Components that test `typeof window` during server rendering cannot be tested faithfully.
- Module-level state of a test's own files is shared between that test's modes (the client module graph is imported once per worker).

## Limitations

- Plain `.ts` helper files are copied and loaded through Node's built-in type stripping, so only erasable TypeScript syntax works in them; `.svelte.ts` modules have the same restriction. Components with `<script lang="ts">` are handled by the compiler and have no such restriction.
- A test may only import files inside its own directory (and the runtime package). Shared helper directories are not supported.
- Compile kinds compile only the entry file and only with `generate: 'client'`.
- jsdom does no layout: sizes, `getBoundingClientRect`, `ResizeObserver`-based bindings and similar features need explicit stubbing in the test.
- jsdom does not compute styles from transitions; transitions are observed through the inline styles applied by the polyfill.

## Files

| file | purpose |
|---|---|
| `api.js` | `defineTest`, `validateTest` and `LEVELS` (the `#harness` import) |
| `adapter.js` | adapter typedefs and `loadAdapter` |
| `run.js` | CLI: discovery, filtering, levels, worker scheduling, expected failures, reporting |
| `worker.js` | runs tests in one process: compile, mount/render/hydrate, capture, checks |
| `compile.js` | compiles a test directory into `tests/.output`, with content-hash caching |
| `hooks.js` | Node module hooks: client/server graphs, export conditions, `svelte` → `packageName` |
| `dom.js` | jsdom globals, fake clock, Web Animations polyfill |
| `html.js` | HTML normalization and `htmlEqual` |
