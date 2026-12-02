/**
 * Conformance adapter used by the mutation testing of the suite (tools/mutation/run.js).
 *
 * It is the reference adapter (`./reference.js`), unchanged, with two additions controlled by
 * environment variables that only tools/mutation sets:
 *
 * - `SVELTE_MUTATION_COMPILER_KEY`: appended to `version`, so that compiled output cached in
 *   tests/.output by one mutant of the compiler is never reused for another one.
 * - `SVELTE_MUTATION_COVERAGE`: absolute path of tools/mutation/coverage-hook.js; when set, the
 *   hook records which coverage probes of an instrumented `svelte` package each test executes.
 *
 * tools/mutation copies tests/ into a scratch directory next to a mutated copy of the `svelte`
 * package, where `svelte` (and therefore this adapter) resolves to the mutant. Run from this
 * repository without those variables, it behaves exactly like the reference adapter.
 */
import reference from './reference.js';

const key = process.env.SVELTE_MUTATION_COMPILER_KEY;

if (process.env.SVELTE_MUTATION_COVERAGE) {
	const hook = await import(process.env.SVELTE_MUTATION_COVERAGE);
	await hook.install();
}

/** @type {import('../harness/adapter.js').Adapter} */
export default {
	...reference,
	name: 'svelte (mutant)',
	version: key ? `${reference.version}+${key}` : reference.version
};
