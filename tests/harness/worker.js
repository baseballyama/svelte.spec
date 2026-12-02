/**
 * Worker process: runs a list of tests sequentially for one `dev` setting.
 *
 * Protocol (IPC with run.js):
 *   parent -> worker  { type: 'run', adapter, dev, verbose, level, tests: [{ id, dir }] }
 *   worker -> parent  { type: 'start', id }
 *                     { type: 'result', id, results: ModeResult[], output: string[] }
 *                     { type: 'done' }
 */
import path from 'node:path';
import fs from 'node:fs';
import { pathToFileURL, fileURLToPath } from 'node:url';
import { format } from 'node:util';
import assert_strict from 'node:assert/strict';
import { loadAdapter } from './adapter.js';
import { installHooks, withGraph } from './hooks.js';
import { setupDom, resetDocument, raf } from './dom.js';
import { htmlEqual, setScopingClassPredicate } from './html.js';
import { ONCE_PER_PROCESS, compileDir, compileFile, fileKind } from './compile.js';
import { validateTest } from './api.js';

const HARNESS_DIR = path.dirname(fileURLToPath(import.meta.url));
const TESTS_ROOT = path.resolve(HARNESS_DIR, '..');
const OUTPUT_ROOT = path.join(TESTS_ROOT, '.output');
const CATALOGUE_DIR = path.join(TESTS_ROOT, '..', 'spec', '92-annex-c-diagnostics');
const DEFAULT_TIMEOUT = 5000;

/**
 * @typedef {object} ModeResult
 * @property {string} mode
 * @property {'pass' | 'fail'} status
 * @property {string} [error]
 * @property {number} duration
 */

/**
 * Per-test capture sink. `null` between tests.
 * @type {null | { logs: any[], warnings: string[], errors: unknown[], output: string[] }}
 */
let sink = null;

const original_console = {
	log: console.log,
	warn: console.warn,
	error: console.error,
	info: console.info,
	debug: console.debug
};

/** @param {unknown} error */
function record_uncaught(error) {
	if (sink) sink.errors.push(error);
	else original_console.error('Uncaught error outside of a test:', error);
}

process.on('uncaughtException', record_uncaught);
process.on('unhandledRejection', record_uncaught);

/**
 * @param {unknown} error
 * @returns {string}
 */
function describe_error(error) {
	if (error instanceof Error) {
		const stack = error.stack ?? `${error.name}: ${error.message}`;
		// keep the message and the first frames that point into tests or output
		const lines = stack.split('\n');
		const head = [];
		let frames = 0;
		for (const line of lines) {
			if (/^\s+at /.test(line)) {
				// harness and Node internals are noise for test authors
				if (line.includes(HARNESS_DIR) || line.includes('node:internal')) continue;
				if (frames++ >= 6) break;
			}
			head.push(line.replace(/\?svelte-graph=(client|server)/g, ''));
		}
		return head.join('\n');
	}
	return format(error);
}

/**
 * The conformance level the suite runs at (spec clause sec-conformance-levels). Set from the
 * `run` message.
 * @type {'language' | 'diagnostic' | 'reference'}
 */
let level = 'reference';

/**
 * The codes this document defines: every table row of Annex C that starts with a code in code
 * font (`` | `code` | ``). Loaded on first use.
 * @type {Set<string> | null}
 */
let defined_codes = null;

/** @returns {Set<string>} */
function get_defined_codes() {
	if (!defined_codes) {
		defined_codes = new Set();
		for (const file of fs.readdirSync(CATALOGUE_DIR)) {
			if (!file.endsWith('.md')) continue;
			for (const m of fs.readFileSync(path.join(CATALOGUE_DIR, file), 'utf-8').matchAll(/^\| `([a-z][a-z0-9_]*)` \|/gm)) {
				defined_codes.add(m[1]);
			}
		}
		if (defined_codes.size === 0) throw new Error(`no diagnostic codes found in ${CATALOGUE_DIR}`);
	}
	return defined_codes;
}

/**
 * Compares diagnostic codes as the current level requires. At the language level codes are not
 * checked at all (callers do not call this). At the diagnostic level, codes that this document
 * does not define (implementation-specific warnings) are ignored, and the remaining multiset must
 * equal the expected one. At the reference level the multisets must be equal.
 * @param {string[]} actual
 * @param {string[]} expected
 * @param {string} what
 */
function assert_codes(actual, expected, what) {
	if (what === 'compile warnings') {
		// Annex E: whether these warnings are emitted for every compilation or only once per
		// compiler instance is implementation-defined. An expected one that this worker's compiler
		// already emitted for an earlier compilation is therefore not required again.
		const missing_once = expected.filter((c) => ONCE_PER_PROCESS.has(c) && !actual.includes(c) && seen_warnings.has(c));
		for (const c of actual) seen_warnings.add(c);
		expected = expected.filter((c) => !missing_once.includes(c));
	}
	const a = [...actual].sort();
	const e = [...expected].sort();
	if (level === 'diagnostic') {
		const defined = get_defined_codes();
		const relevant = a.filter((c) => defined.has(c) || e.includes(c));
		assert_strict.deepEqual(
			relevant,
			e,
			`${what}: expected [${e.join(', ')}] but got [${relevant.join(', ')}]` +
				(relevant.length < a.length ? ` (and codes not defined by the specification, ignored at the diagnostic level: ${a.filter((c) => !relevant.includes(c)).join(', ')})` : '')
		);
		return;
	}
	assert_strict.deepEqual(a, e, `${what}: expected [${e.join(', ')}] but got [${a.join(', ')}]`);
}

/** The warnings of ONCE_PER_PROCESS (see compile.js) that the compiler of this worker has emitted */
/** @type {Set<string>} */
const seen_warnings = new Set();

/**
 * @template T
 * @param {Promise<T> | T} promise
 * @param {number} ms
 * @param {string} what
 * @returns {Promise<T>}
 */
async function with_timeout(promise, ms, what) {
	/** @type {NodeJS.Timeout | undefined} */
	let timer;
	try {
		return await Promise.race([
			promise,
			new Promise((_, reject) => {
				timer = setTimeout(() => reject(new Error(`${what} timed out after ${ms}ms`)), ms);
			})
		]);
	} finally {
		clearTimeout(timer);
	}
}

const wait_macrotask = () => new Promise((resolve) => setImmediate(resolve));

/**
 * @param {string} dir
 * @returns {string | null}
 */
function find_entry(dir) {
	for (const name of ['main.svelte', 'main.svelte.js', 'main.svelte.ts']) {
		if (fs.existsSync(path.join(dir, name))) return name;
	}
	return null;
}

/**
 * @param {Record<string, any> | undefined} value
 * @param {string} mode
 * @param {(v: any) => boolean} is_simple
 */
function for_mode(value, mode, is_simple) {
	if (value === undefined) return undefined;
	if (is_simple(value)) return value;
	return value[mode];
}

async function main() {
	/** @type {any} */
	const message = await new Promise((resolve) => process.once('message', resolve));
	if (message.type !== 'run') throw new Error('unexpected message');

	const { adapter, url: adapterUrl } = await loadAdapter(message.adapter);
	const dev = !!message.dev;
	const verbose = !!message.verbose;
	level = message.level ?? 'reference';
	const check_codes = level !== 'language';

	installHooks({ adapterUrl, packageName: adapter.packageName, dev, testsRoot: TESTS_ROOT });

	const adapter_stat = fs.statSync(fileURLToPath(adapterUrl));
	const adapterKey = `${adapter.name}\0${adapter.version ?? ''}\0${adapterUrl}\0${adapter_stat.mtimeMs}`;

	if (adapter.isScopingClass) setScopingClassPredicate(adapter.isScopingClass);

	const window = setupDom({
		onError: record_uncaught,
		onJsdomError: (e) => sink?.output.push(`[jsdom] ${describe_error(e)}`)
	});

	/** @type {any} */
	let client_runtime = null;
	/** @type {any} */
	let server_runtime = null;

	const get_client = async () => {
		if (!client_runtime) {
			client_runtime = await import('spec-graph:client:svelte');
			raf.runtimeFlush = (fn) => client_runtime.flushSync(fn);
		}
		return client_runtime;
	};
	const get_server = async () => {
		if (!server_runtime) server_runtime = await import('spec-graph:server:svelte/server');
		return server_runtime;
	};

	const assert = Object.assign(Object.create(null), assert_strict, { htmlEqual });

	/**
	 * Installs console capture for the current sink.
	 */
	const capture_console = () => {
		console.log = (...args) => {
			sink?.logs.push(args.length === 1 ? args[0] : args);
		};
		console.warn = (...args) => {
			const code = adapter.warningCode(args);
			if (code !== undefined) sink?.warnings.push(code);
			else sink?.output.push(`[console.warn] ${format(...args)}`);
		};
		console.error = (...args) => {
			sink?.output.push(`[console.error] ${format(...args)}`);
		};
		console.info = (...args) => sink?.output.push(`[console.info] ${format(...args)}`);
		console.debug = (...args) => sink?.output.push(`[console.debug] ${format(...args)}`);
	};
	const restore_console = () => Object.assign(console, original_console);

	/**
	 * @param {{ id: string, dir: string }} entry
	 * @returns {Promise<{ results: ModeResult[], output: string[] }>}
	 */
	async function run_test({ id, dir }) {
		/** @type {ModeResult[]} */
		const results = [];
		/** @type {string[]} */
		const output = [];

		const t0 = performance_now();
		/** @type {any} */
		let def;
		try {
			def = (await import(withGraph(pathToFileURL(path.join(dir, 'test.js')).href, 'client'))).default;
			const problems = validateTest(def);
			if (problems.length) throw new Error(`Invalid test definition:\n  - ${problems.join('\n  - ')}`);
		} catch (error) {
			results.push({ mode: 'load', status: 'fail', error: describe_error(error), duration: 0 });
			return { results, output };
		}

		const compileOptions = { ...(def.compileOptions ?? {}) };
		delete compileOptions.dev;
		const timeout = def.timeout ?? DEFAULT_TIMEOUT;
		const entry = find_entry(dir);

		if (!entry) {
			results.push({
				mode: def.kind,
				status: 'fail',
				error: 'test directory has no main.svelte / main.svelte.js / main.svelte.ts',
				duration: 0
			});
			return { results, output };
		}

		// ---- compile kinds -------------------------------------------------------------
		if (def.kind === 'compile' || def.kind === 'compile-error' || def.kind === 'compile-warning') {
			const abs = path.join(dir, entry);
			const source = fs.readFileSync(abs, 'utf-8');
			let status = /** @type {'pass' | 'fail'} */ ('pass');
			let error;
			try {
				/** @type {import('./adapter.js').CompileResult | null} */
				let result = null;
				/** @type {unknown} */
				let thrown = null;
				try {
					result = await compileFile(adapter, abs, source, 'client', dev, compileOptions);
				} catch (e) {
					thrown = e;
					// a compilation that fails does not report its warnings, but has emitted them
					for (const [code, option] of ONCE_PER_PROCESS) if (option in compileOptions) seen_warnings.add(code);
				}

				if (def.kind === 'compile-error') {
					if (!thrown) {
						assert_strict.fail(
							`expected compile error "${def.error.code}" but compilation succeeded` +
								(result?.warnings.length ? ` (warnings: ${result.warnings.map((w) => w.code).join(', ')})` : '')
						);
					}
					// language level: the rejection is required, its code is not
					const code = check_codes ? adapter.errorCode(thrown) : def.error.code;
					if (code !== def.error.code) {
						assert_strict.fail(
							`expected compile error "${def.error.code}" but got ${
								code ? `"${code}"` : 'an error without a code'
							}: ${/** @type {any} */ (thrown)?.message ?? thrown}`
						);
					}
				} else {
					if (thrown) {
						const code = adapter.errorCode(thrown);
						assert_strict.fail(
							`expected successful compilation but got compile error${code ? ` "${code}"` : ''}: ${
								/** @type {any} */ (thrown)?.message ?? thrown
							}`
						);
					}
					const codes = /** @type {import('./adapter.js').CompileResult} */ (result).warnings.map((w) => w.code);
					for (const c of codes) seen_warnings.add(c);
					if (def.warnings !== undefined && check_codes) assert_codes(codes, def.warnings, 'compile warnings');
				}
			} catch (e) {
				status = 'fail';
				error = describe_error(e);
			}
			results.push({ mode: def.kind, status, error, duration: elapsed(t0) });
			return { results, output };
		}

		// ---- runtime / ssr --------------------------------------------------------------
		const is_module = entry !== 'main.svelte';
		/** @type {string[]} */
		const modes =
			def.kind === 'ssr' ? ['server'] : (def.modes ?? (is_module ? ['client', 'server'] : ['client', 'server', 'hydrate']));

		if (is_module && modes.includes('hydrate')) {
			results.push({
				mode: 'hydrate',
				status: 'fail',
				error: 'hydrate mode is meaningless for module tests (main.svelte.js); remove it from modes',
				duration: 0
			});
			return { results, output };
		}

		/** @type {Array<'client' | 'server'>} */
		const targets = [];
		if (modes.includes('client') || modes.includes('hydrate')) targets.push('client');
		if (modes.includes('server') || modes.includes('hydrate')) targets.push('server');

		/** @type {import('./compile.js').CompiledDir} */
		let compiled;
		try {
			compiled = await compileDir({
				adapter,
				adapterKey,
				dir,
				outDir: path.join(OUTPUT_ROOT, id, dev ? 'dev' : 'prod'),
				dev,
				compileOptions,
				targets
			});
			for (const t of targets) for (const w of compiled.warnings[t] ?? []) seen_warnings.add(w.code);
			if (def.warnings !== undefined && check_codes) {
				const t = targets.includes('client') ? 'client' : 'server';
				assert_codes(
					compiled.warnings[t].map((w) => w.code),
					def.warnings,
					'compile warnings'
				);
			}
		} catch (e) {
			results.push({ mode: 'compile', status: 'fail', error: describe_error(e), duration: elapsed(t0) });
			return { results, output };
		}

		const entry_url = (/** @type {'client' | 'server'} */ target) =>
			withGraph(pathToFileURL(path.join(compiled.dirs[target], entry)).href, target);

		for (const mode of modes) {
			const m0 = performance_now();
			sink = { logs: [], warnings: [], errors: [], output };
			capture_console();
			let status = /** @type {'pass' | 'fail'} */ ('pass');
			/** @type {string | undefined} */
			let error;

			const expected_error = for_mode(def.runtimeError, mode, (v) => typeof v === 'string');
			/** @type {string[] | undefined} */
			let expected_warnings;
			if (Array.isArray(def.runtimeWarnings)) {
				expected_warnings = mode === 'server' && def.kind !== 'ssr' ? undefined : def.runtimeWarnings;
			} else if (def.runtimeWarnings) {
				expected_warnings = def.runtimeWarnings[mode];
			} else {
				expected_warnings = mode === 'server' ? undefined : [];
			}
			if (!check_codes) expected_warnings = undefined;

			/** @type {unknown} */
			let thrown = null;
			let target = /** @type {HTMLElement} */ (/** @type {unknown} */ (null));
			let expect_empty_after_unmount = false;

			try {
				delete (/** @type {any} */ (globalThis).__svelte);
				target = resetDocument(mode === 'server' ? '' : compiled.css.client);
				const props = { ...(def.props ?? {}) };

				if (mode === 'server') {
					const server = await get_server();
					const mod = await import(entry_url('server'));
					if (is_module) {
						if (def.testServer) {
							await with_timeout(
								def.testServer({ module: mod, assert, logs: sink.logs, warnings: sink.warnings, props, mode, level, html: '', head: '' }),
								timeout,
								'testServer()'
							);
						}
					} else {
						let rendered = server.render(mod.default, { props });
						if (compileOptions.experimental?.async) rendered = await with_timeout(rendered, timeout, 'render()');
						const body = rendered.body;
						const head = rendered.head;
						const expected = def.ssrHtml ?? def.html;
						if (expected !== undefined) htmlEqual(body, expected, 'server-rendered body');
						if (def.head !== undefined) htmlEqual(head, def.head, 'server-rendered head');
						if (def.testServer) {
							await with_timeout(
								def.testServer({ html: body, head, assert, logs: sink.logs, warnings: sink.warnings, props, mode, level }),
								timeout,
								'testServer()'
							);
						}
					}
				} else {
					const client = await get_client();
					const mod = await import(entry_url('client'));

					if (mode === 'hydrate') {
						const server = await get_server();
						const smod = await import(entry_url('server'));
						let rendered = server.render(smod.default, { props: { ...(def.props ?? {}) } });
						if (compileOptions.experimental?.async) rendered = await with_timeout(rendered, timeout, 'render()');
						target.innerHTML = rendered.body;
						if (rendered.head) document.head.insertAdjacentHTML('beforeend', rendered.head);
						sink.logs.length = 0;
						sink.warnings.length = 0;
					}

					/** @type {any} */
					let instance = null;
					try {
						if (!is_module) {
							instance =
								mode === 'hydrate'
									? client.hydrate(mod.default, { target, props })
									: client.mount(mod.default, { target, props });
							raf.flush();
							if (def.html !== undefined) htmlEqual(target.innerHTML, def.html, 'initial html');
						}

						if (def.test) {
							await with_timeout(
								def.test({
									target,
									assert,
									flushSync: raf.flush,
									tick: client.tick,
									raf,
									logs: sink.logs,
									warnings: sink.warnings,
									window,
									document: window.document,
									mode,
									props,
									instance,
									module: is_module ? mod : undefined,
									level
								}),
								timeout,
								'test()'
							);
							raf.flush();
						}
					} catch (e) {
						thrown = e;
					} finally {
						if (instance) {
							try {
								await client.unmount(instance);
								expect_empty_after_unmount = true;
							} catch (e) {
								thrown ??= e;
							}
						}
					}
				}
			} catch (e) {
				thrown ??= e;
			}

			// let pending microtasks / rejections surface
			await wait_macrotask();

			try {
				const uncaught = sink.errors;
				if (expected_error !== undefined) {
					const actual = thrown ?? uncaught[0];
					if (!actual) {
						assert_strict.fail(`expected runtime error "${expected_error}" but none was thrown`);
					}
					// language level: an error is required, its code is not
					const code = check_codes ? adapter.errorCode(actual) : expected_error;
					if (code !== expected_error) {
						const e = new Error(
							`expected runtime error "${expected_error}" but got ${code ? `"${code}"` : 'an error without a code'}:\n${describe_error(actual)}`
						);
						throw e;
					}
				} else {
					if (thrown) throw thrown;
					if (uncaught.length > 0) {
						throw new Error(
							`uncaught error during the test:\n${uncaught.map(describe_error).join('\n---\n')}`
						);
					}
					if (expect_empty_after_unmount && target.innerHTML.replace(/<!--.*?-->/gs, '').trim() !== '') {
						assert_strict.fail(
							`expected the target to be empty after unmount, got: ${target.innerHTML}`
						);
					}
				}

				if (expected_warnings !== undefined) {
					assert_codes(sink.warnings, expected_warnings, 'runtime warnings');
				}
			} catch (e) {
				status = 'fail';
				error = describe_error(e);
			}

			restore_console();
			sink = null;
			results.push({ mode, status, error, duration: elapsed(m0) });
		}

		return { results, output };
	}

	for (const test of message.tests) {
		process.send?.({ type: 'start', id: test.id });
		let res;
		try {
			res = await run_test(test);
		} catch (e) {
			restore_console();
			sink = null;
			res = { results: [{ mode: 'harness', status: 'fail', error: describe_error(e), duration: 0 }], output: [] };
		}
		process.send?.({ type: 'result', id: test.id, results: res.results, output: verbose || res.results.some((r) => r.status === 'fail') ? res.output : [] });
	}

	process.send?.({ type: 'done' });
	// let the IPC channel drain, then exit (pending timers in user code must not keep us alive)
	setTimeout(() => process.exit(0), 10).unref?.();
	process.disconnect?.();
}

// performance.now is replaced by the fake clock, keep a real timer for durations
const real_now = globalThis.performance.now.bind(globalThis.performance);
function performance_now() {
	return real_now();
}
/** @param {number} start */
function elapsed(start) {
	return Math.round((real_now() - start) * 100) / 100;
}

main().catch((e) => {
	original_console.error(e);
	process.exit(2);
});
