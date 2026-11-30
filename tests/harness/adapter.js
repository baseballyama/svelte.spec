/**
 * The adapter interface: how an implementation of Svelte 5 plugs into the conformance harness.
 * See tests/harness/ADAPTER.md for prose documentation.
 */
import { pathToFileURL } from 'node:url';
import path from 'node:path';

/**
 * @typedef {object} CompileResult
 * @property {string} js generated JavaScript module source (ESM). Bare imports of `svelte` and
 *   `svelte/*` are resolved by the harness to the adapter's `packageName`.
 * @property {string | null} css generated CSS for the component, if emitted separately, else null
 * @property {Array<{ code: string }>} warnings compile warnings (only `code` is normative)
 */

/**
 * @typedef {object} CompileOptions
 * @property {string} filename absolute path of the source file
 * @property {'client' | 'server'} generate
 * @property {boolean} dev
 * The remaining properties are the test's `compileOptions` (documented Svelte compile options).
 */

/**
 * @typedef {object} Adapter
 * @property {string} name human readable name of the implementation
 * @property {string} packageName npm package that provides the runtime (`svelte`, `svelte/server`,
 *   `svelte/store`, ...). Must be resolvable from the adapter module's location.
 * @property {(source: string, options: CompileOptions & Record<string, any>) => CompileResult | Promise<CompileResult>} compile
 *   compiles a `.svelte` component. Throws on a compile error; `errorCode(thrown)` yields its code.
 * @property {(source: string, options: { filename: string, generate: 'client' | 'server', dev: boolean, [key: string]: any }) => CompileResult | Promise<CompileResult>} compileModule
 *   compiles a `.svelte.js` module (TypeScript of `.svelte.ts` modules is stripped by the harness first).
 * @property {(error: unknown) => string | undefined} errorCode
 *   extracts the Svelte error code from a thrown compile or runtime error
 * @property {(args: unknown[]) => string | undefined} warningCode
 *   extracts a runtime warning code from the arguments of a `console.warn` call, or undefined if the
 *   call is not a Svelte warning
 * @property {(className: string) => boolean} [isScopingClass]
 *   optional: returns true for CSS scoping class names the implementation adds to elements (these
 *   are implementation-defined and removed before HTML comparison)
 * @property {string} [version] optional version string shown in reports
 */

const REQUIRED = /** @type {const} */ ([
	['name', 'string'],
	['packageName', 'string'],
	['compile', 'function'],
	['compileModule', 'function'],
	['errorCode', 'function'],
	['warningCode', 'function']
]);

/**
 * Loads and validates an adapter module.
 * @param {string} file path to the adapter module
 * @returns {Promise<{ adapter: Adapter, url: string }>}
 */
export async function loadAdapter(file) {
	const url = pathToFileURL(path.resolve(file)).href;
	const mod = await import(url);
	/** @type {Adapter} */
	const adapter = mod.default;
	if (!adapter || typeof adapter !== 'object') {
		throw new Error(`Adapter ${file} must default-export an object`);
	}
	for (const [key, type] of REQUIRED) {
		if (typeof adapter[key] !== type) {
			throw new Error(`Adapter ${file}: "${key}" must be a ${type}`);
		}
	}
	if (adapter.isScopingClass !== undefined && typeof adapter.isScopingClass !== 'function') {
		throw new Error(`Adapter ${file}: "isScopingClass" must be a function`);
	}
	return { adapter, url };
}
