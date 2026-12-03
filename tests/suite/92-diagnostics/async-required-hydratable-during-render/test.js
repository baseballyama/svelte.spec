import { defineTest } from '#harness';
import { spawnSync } from 'node:child_process';

/**
 * Runs `body` in a fresh Node process and reports whether it threw and whether `mark()` was
 * called. A fresh process is needed because async mode is a property of the whole runtime
 * instance, and other tests in this worker may have loaded components compiled with
 * `experimental.async`.
 *
 * In the child, `svelte` and `svelte/*` resolve to the package of the implementation under test
 * (found from `runtime`, a module of that package) through its own `exports`, with the import
 * condition and the given extra conditions, and `.svelte` files load as ES modules. When `dom` is
 * given (the URL of jsdom), the globals of a jsdom window are installed first. `body` is the body
 * of an async function of `(svelte, mark)`.
 * @param {{ runtime: string, conditions: string[], body: string, dom?: string }} options
 * @returns {{ error: (Error & { code?: unknown }) | null, called: boolean }}
 */
function run_in_fresh_runtime({ runtime, conditions, body, dom }) {
	const file = new URL(runtime);
	file.search = '';
	const script = `
		import { registerHooks } from 'node:module';
		import { existsSync, readFileSync } from 'node:fs';
		import { dirname, join } from 'node:path';
		import { fileURLToPath, pathToFileURL } from 'node:url';
		let dir = dirname(fileURLToPath(process.argv[1]));
		let pkg;
		for (;;) {
			const candidate = join(dir, 'package.json');
			if (existsSync(candidate)) {
				const json = JSON.parse(readFileSync(candidate, 'utf-8'));
				if (json.name && json.exports) { pkg = { url: pathToFileURL(candidate).href, name: json.name }; break; }
			}
			if (dirname(dir) === dir) throw new Error('package not found');
			dir = dirname(dir);
		}
		registerHooks({
			resolve(specifier, context, next) {
				if (specifier === 'svelte' || specifier.startsWith('svelte/')) {
					return next(pkg.name + specifier.slice(6), { ...context, parentURL: pkg.url });
				}
				return next(specifier, context);
			},
			load(url, context, next) {
				if (url.startsWith('file:') && new URL(url).pathname.endsWith('.svelte')) {
					return next(url, { ...context, format: 'module' });
				}
				return next(url, context);
			}
		});
		const dom = process.argv[2];
		if (dom) {
			const { JSDOM } = await import(dom);
			const { window } = new JSDOM('<!doctype html><html><head></head><body><main></main></body></html>');
			for (const key of Object.getOwnPropertyNames(window)) {
				if (!(key in globalThis)) globalThis[key] = window[key];
			}
			globalThis.window = window;
			globalThis.document = window.document;
		}
		let called = false;
		const mark = () => { called = true; };
		let error = null;
		try {
			const svelte = await import('svelte');
			await (async (svelte, mark) => { ${body} })(svelte, mark);
		} catch (e) {
			error = { name: e?.name, message: e?.message, code: e?.code };
		}
		console.log(JSON.stringify({ error, called }));
	`;
	const child = spawnSync(
		process.execPath,
		[...conditions.map((c) => `--conditions=${c}`), '--input-type=module', '-e', script, file.href, dom ?? ''],
		{ encoding: 'utf-8' }
	);
	if (child.status !== 0) throw new Error(`child process failed: ${child.stderr}`);
	const result = JSON.parse(child.stdout.trim().split('\n').pop() ?? 'null');
	if (result.error === null) return { error: null, called: result.called };
	const error = Object.assign(new Error(result.error.message), { name: result.error.name });
	if (result.error.code !== undefined) Object.assign(error, { code: result.error.code });
	return { error, called: result.called };
}

/**
 * Throws the error of the call, so that the harness compares its code with `runtimeError`, if
 * the call threw before calling its function. Otherwise returns normally, which fails the test
 * (an error is expected); an `AssertionError` would not, as below the diagnostic level any thrown
 * error satisfies `runtimeError`.
 * @param {{ error: Error | null, called: boolean }} result
 */
function rethrow(result) {
	if (result.called) {
		console.error('the function was called before the error was thrown');
		return;
	}
	if (result.error) throw result.error;
}

export default defineTest({
	spec: ['diag.experimental_async_required.hydratable'],
	description:
		'During a render, hydratable() throws experimental_async_required when the runtime is not in async mode: a component compiled without experimental.async calls it while being mounted (client runtime, with a jsdom document) and while being server-rendered, before its function is called; each render runs in a fresh process',
	kind: 'runtime',
	runtimeError: 'experimental_async_required',
	test({ module }) {
		const body = `
			globalThis.__mark = mark;
			const { default: Child } = await import(${JSON.stringify(module.component)});
			svelte.mount(Child, { target: document.querySelector('main') });
		`;
		rethrow(run_in_fresh_runtime({ runtime: module.runtime, conditions: ['browser', 'production'], body, dom: import.meta.resolve('jsdom') }));
	},
	testServer({ module }) {
		const body = `
			globalThis.__mark = mark;
			const { default: Child } = await import(${JSON.stringify(module.component)});
			const { render } = await import('svelte/server');
			render(Child).body;
		`;
		rethrow(run_in_fresh_runtime({ runtime: module.runtime, conditions: ['production'], body }));
	}
});
