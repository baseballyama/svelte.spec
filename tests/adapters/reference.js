/**
 * Conformance adapter for the reference implementation: `svelte` as installed in node_modules
 * (pinned in package.json).
 */
import { compile, compileModule, VERSION } from 'svelte/compiler';

const CODE = /^[a-z][a-z0-9_]*$/;
const URL_CODE = /https:\/\/svelte\.dev\/e\/([a-z][a-z0-9_]*)/;

/** @type {import('../harness/adapter.js').Adapter} */
export default {
	name: 'svelte (reference)',
	version: VERSION,
	packageName: 'svelte',

	compile(source, options) {
		const result = compile(source, options);
		return {
			js: result.js.code,
			css: result.css?.code ?? null,
			warnings: result.warnings.map((w) => ({ code: w.code }))
		};
	},

	compileModule(source, options) {
		const result = compileModule(source, options);
		return {
			js: result.js.code,
			css: null,
			warnings: result.warnings.map((w) => ({ code: w.code }))
		};
	},

	errorCode(error) {
		if (!error || typeof error !== 'object') return undefined;
		const e = /** @type {any} */ (error);

		// compile errors carry the code as a property
		if (typeof e.code === 'string' && CODE.test(e.code)) return e.code;

		if (typeof e.message !== 'string') return undefined;

		// runtime errors, dev: "code\nmessage\nhttps://svelte.dev/e/code"
		// runtime errors, prod: "https://svelte.dev/e/code"
		const match = URL_CODE.exec(e.message);
		if (match) return match[1];

		const first = e.message.split('\n')[0];
		if (e.name === 'Svelte error' && CODE.test(first)) return first;

		return undefined;
	},

	warningCode(args) {
		const [first] = args;
		if (typeof first !== 'string') return undefined;
		// dev: console.warn("%c[svelte] code\n%cmessage\nhttps://svelte.dev/e/code", bold, normal)
		const dev = /^%c\[svelte\] ([a-z][a-z0-9_]*)/.exec(first);
		if (dev) return dev[1];
		// prod: console.warn("https://svelte.dev/e/code")
		const prod = /^https:\/\/svelte\.dev\/e\/([a-z][a-z0-9_]*)$/.exec(first);
		if (prod) return prod[1];
		return undefined;
	},

	isScopingClass(name) {
		return /^svelte-[a-z0-9]+$/.test(name);
	}
};
