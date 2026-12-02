# Adapter interface

An adapter connects an implementation of Svelte 5 (a compiler plus a runtime package) to the conformance harness. It is an ES module whose default export is an object with the members below. The JSDoc types live in [`adapter.js`](./adapter.js); the reference adapter is [`../adapters/reference.js`](../adapters/reference.js).

```js
/** @type {import('svelte-spec/tests/harness/adapter.js').Adapter} */
export default {
	name: 'my-svelte',
	version: '0.1.0', // optional, shown in reports and part of the compile cache key
	packageName: 'my-svelte-runtime',
	compile(source, options) { ... },
	compileModule(source, options) { ... },
	errorCode(error) { ... },
	warningCode(args) { ... },
	isScopingClass(name) { ... } // optional
};
```

## `name: string`

Human readable name, printed in the summary line.

## `packageName: string`

The npm package that provides the runtime. It must expose the public modules of Svelte under the same subpaths (`.`, `/server`, `/store`, `/reactivity`, `/reactivity/window`, `/motion`, `/transition`, `/animate`, `/easing`, `/events`, `/attachments`, `/legacy`) plus whatever internal subpaths its compiler output imports. It is resolved from the directory of the adapter module, so install it next to the adapter.

Bare imports of `svelte` and `svelte/*` made by test files and by compiled output are redirected to this package: `svelte/store` becomes `<packageName>/store`. Imports made from inside the package itself are resolved normally.

Export conditions:

| graph | conditions added to Node's defaults |
|---|---|
| client (mount, hydrate, `test()`) | `browser`, and `development` (dev tests) or `production` |
| server (`render`, `testServer()`) | `development` (dev tests) or `production` |

The client and server graphs are separate module instances, even for files shared by both (see `hooks.js`).

## `compile(source, options) → CompileResult | Promise<CompileResult>`

Compiles one `.svelte` component.

- `options.filename`: absolute path of the source file.
- `options.generate`: `'client'` or `'server'`.
- `options.dev`: boolean.
- every other property comes from the test's `compileOptions` (documented Svelte compile options: `runes`, `namespace`, `css`, `customElement`, `experimental`, `preserveWhitespace`, ...).

Returns `{ js, css, warnings }`:

- `js`: an ES module whose default export is the component, as accepted by `mount`, `hydrate` and `render` of the runtime package. Relative imports of other `.svelte` files must keep their specifier (`./Child.svelte`): the harness writes each compiled file under its source file name.
- `css`: the component's CSS when it is emitted separately (the reference's default `css: 'external'`), or `null`. The harness injects it into the document head for client and hydrate runs.
- `warnings`: array of `{ code }`. Only the codes are normative.

A component that is rejected MUST make `compile` throw; `errorCode(thrown)` must return the error code.

`<script lang="ts">` is handled by `compile` itself: the harness passes TypeScript sources unchanged.

## `compileModule(source, options) → CompileResult | Promise<CompileResult>`

Compiles a `.svelte.js` module (or a `.svelte.ts` module after the harness has removed its type annotations with Node's `stripTypeScriptTypes`). `options` has `filename`, `generate`, `dev` and, if the test sets them, `experimental` and `rootDir`. `css` is ignored.

## Conformance levels

An implementation is run at one of three conformance levels (`--level`, see [README.md](./README.md#conformance-levels)). What the adapter must provide does not change, but how much of it the harness reads does:

- at `language`, `errorCode` and `warningCode` results and the `warnings` of a compile result are not compared with anything (`errorCode` is not even called), so an implementation without diagnostic codes can return `undefined` from both and `[]` as `warnings`;
- at `diagnostic`, codes are compared, and compile or runtime warnings whose codes the specification does not define (not in Annex C) are ignored, so an implementation can report warnings of its own under its own codes;
- at `reference` (the default), every code is compared and no warning other than the expected ones is allowed.

## `errorCode(error) → string | undefined`

Returns the Svelte error code carried by a thrown value, or `undefined` if it is not a Svelte error. It is called for errors thrown by `compile` / `compileModule`, and for runtime errors thrown by `mount`, `hydrate`, `render`, `flushSync`, event handlers, effects, and so on.

The reference implementation: compile errors have a `code` property; runtime errors have the message `"<code>\n<message>\nhttps://svelte.dev/e/<code>"` in development and `"https://svelte.dev/e/<code>"` in production.

## `warningCode(args) → string | undefined`

Called with the argument list of every `console.warn` call made during a runtime test. Returns the runtime warning code if the call is a Svelte runtime warning, otherwise `undefined` (the call is then kept as diagnostic output only).

The reference implementation: `console.warn("%c[svelte] <code>\n%c<message>\nhttps://svelte.dev/e/<code>", bold, normal)` in development and `console.warn("https://svelte.dev/e/<code>")` in production.

## `isScopingClass(name) → boolean` (optional)

CSS scoping class names are implementation-defined. When provided, `assert.htmlEqual` and the harness's own HTML comparisons remove every class for which this returns `true` from `class` attributes before comparing, and drop the attribute if nothing is left. The reference returns `true` for `/^svelte-[a-z0-9]+$/`.

## Expected failures

If a file named like the adapter with the suffix `.expected-failures.json` exists next to it (`my-adapter.js` → `my-adapter.expected-failures.json`), the runner reads it as an array of `{ "test": string, "reason": string }`. `test` is a test id (`09-control-flow/each-keyed`, matching every mode) or a test id and mode (`09-control-flow/each-keyed [hydrate]`). Listed failures are reported as XFAIL and do not fail the run; a listed test that passes, or an entry naming a test that does not exist, fails the run so that the list stays accurate. Entries are written for the reference level: below it, a listed test that passes is reported but does not fail the run, since the assertion the entry is about may be relaxed.
