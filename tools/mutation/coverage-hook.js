/**
 * Loaded by tests/adapters/mutant.js inside a harness worker when SVELTE_MUTATION_COVERAGE is set.
 *
 * The `svelte` package of the worker is instrumented (mutate.js `instrument`): every probe sets
 * `globalThis.__svelte_mutation_coverage[i] = 1`. This hook watches the IPC messages the worker
 * sends to its parent (`start` / `result`, see tests/harness/worker.js) to attribute the probes
 * set while a test runs to that test, and appends one line per test to
 * `${SVELTE_MUTATION_COVERAGE_OUT}.${pid}.jsonl`: `{ id, hits }`, where `hits` is a base64 bit set.
 *
 * Probes set while modules are evaluated are recorded once as `{ static: true, hits }`: the hook
 * imports every module of the package (listed in SVELTE_MUTATION_MODULES) before the first test,
 * so code that runs at module evaluation is attributed to no test. Mutants of that code are run
 * against the whole suite.
 */
import fs from 'node:fs';
import { pathToFileURL } from 'node:url';

const KEY = '__svelte_mutation_coverage';

/** @param {Uint8Array} arr */
function pack(arr) {
	const bits = Buffer.alloc(Math.ceil(arr.length / 8));
	for (let i = 0; i < arr.length; i++) if (arr[i]) bits[i >> 3] |= 1 << (i & 7);
	return bits.toString('base64');
}

export async function install() {
	const total = Number(process.env.SVELTE_MUTATION_PROBES);
	const out = `${process.env.SVELTE_MUTATION_COVERAGE_OUT}.${process.pid}.jsonl`;
	/** @type {any} */
	const g = globalThis;
	g[KEY] ??= new Uint8Array(total);

	const modules = JSON.parse(fs.readFileSync(/** @type {string} */ (process.env.SVELTE_MUTATION_MODULES), 'utf-8'));
	for (const file of modules) {
		try {
			await import(pathToFileURL(file).href);
		} catch {
			// some client modules cannot be evaluated outside a DOM; their top-level code still ran
		}
	}
	fs.appendFileSync(out, JSON.stringify({ static: true, hits: pack(g[KEY]) }) + '\n');
	g[KEY].fill(0);

	const send = process.send?.bind(process);
	if (!send) return;
	process.send = /** @type {any} */ (
		(/** @type {any} */ message, /** @type {any[]} */ ...rest) => {
			if (message?.type === 'start') {
				g[KEY].fill(0);
			} else if (message?.type === 'result') {
				fs.appendFileSync(out, JSON.stringify({ id: message.id, hits: pack(g[KEY]) }) + '\n');
				g[KEY].fill(0);
			}
			return send(message, ...rest);
		}
	);
}
